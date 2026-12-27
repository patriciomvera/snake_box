import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s38565 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211535) (lf 936849886958714892) (lf 90117)) (node (lf 123708011454623) (lf 100062672109575) (lf 1044942878038360132) (lf 123708011454623)) (node (lf 35738356244535) (lf 1035922479812231212) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558297154224275530) (lf 1035944470044786772) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 1663115) (lf 3244351) (lf 882786897133862932) (lf 1663115)) (node (lf 127005875298467) (lf 981902375571374166) (lf 127005875298467) (lf 127005875298467)) (node (lf 46734143692867) (lf 981883682330198068) (lf 46734143692867) (lf 46734143692867)) (node (lf 7047258181) (lf 134702523744288) (lf 7047258181) (lf 7047258181))) (node (node (lf 7748434236364146507923) (lf 3359079) (lf 6051252716781923729434) (lf 7748434236364146507923)) (node (lf 11879702699) (lf 8043591149838238384156) (lf 11879702699) (lf 11879702699)) (node (lf 120410416455883) (lf 8412634134196832010298) (lf 120410416455883) (lf 120410416455883)) (node (lf 58830516477995) (lf 891800691847462920) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 120409073885339) (lf 85770967580700) (lf 891800693458386976) (lf 120409073885339)) (node (lf 105015777091735) (lf 85769424027676) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008921229322190992) (lf 981901273039798344) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130743) (lf 5534689831825006821388) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1597573) (lf 3162395) (lf 6493929535256949604372) (lf 1597573)) (node (lf 6644080675) (lf 102262098051083) (lf 8560181070686570725444) (lf 6644080675)) (node (lf 12819325087) (lf 8264979113515059462196) (lf 12819325087) (lf 12819325087)) (node (lf 15101304989) (lf 117655261233238) (lf 15101304989) (lf 15101304989))) (node (node (lf 7527046286980775231620) (lf 3260743) (lf 7305604289999667413014) (lf 7527046286980775231620)) (node (lf 127555698294950) (lf 119854284357639) (lf 127555698294950) (lf 127555698294950)) (node (lf 954875284410613892) (lf 837769593363054646) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029942616103) (lf 792710503452475400) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 117108525670547) (lf 3506547) (lf 765696605356900378) (lf 117108525670547)) (node (lf 1369155863667154990) (lf 8412553052910864777244) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 114912724082885) (lf 9150566947541339553850) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856897071) (lf 891803990382395400) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1279039888305586188) (lf 963864887317676076) (lf 828759099599880230) (lf 1279039888305586188)) (node (lf 106115288719541) (lf 7527109346167288709164) (lf 106115288719541) (lf 106115288719541)) (node (lf 14698602707) (lf 1117018059967332424) (lf 14698602707) (lf 14698602707)) (node (lf 9445854497302812360888) (lf 5903633720499123699724) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 720657310548230164) (lf 1409392645)) (node (lf 55528894275619) (lf 126452897726536) (lf 55528894275619) (lf 55528894275619)) (node (lf 141300197744817) (lf 918833285130944564) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332689952801) (lf 1026943867457142880) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695883) (lf 3260753) (lf 828753600967917590) (lf 1695883)) (node (lf 26941055131661) (lf 125353654616164) (lf 26941055131661) (lf 26941055131661)) (node (lf 127007486173379) (lf 8412670160794827784246) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143526567) (lf 891794094777597960) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10256632915856606773254) (lf 112159246352395) (lf 828752502127362080) (lf 10256632915856606773254)) (node (lf 12550840499) (lf 1035913683047874588) (lf 12550840499) (lf 12550840499)) (node (lf 5436465223) (lf 918839884214009920) (lf 5436465223) (lf 5436465223)) (node (lf 7583965233) (lf 909823886718533640) (lf 7583965233) (lf 7583965233))) (node (node (lf 8117414157133615939724) (lf 1116987274916986924) (lf 8560181054193896308774) (lf 8117414157133615939724)) (node (lf 2039993) (lf 94565114118188) (lf 2039993) (lf 2039993)) (node (lf 14295802005) (lf 981896876067078220) (lf 14295802005) (lf 14295802005)) (node (lf 2105537) (lf 7305604284502109274124) (lf 2105537) (lf 2105537)))) (node (node (node (lf 581639) (lf 3244337) (lf 7305676346494193844244) (lf 581639)) (node (lf 125906229502117) (lf 112159515082828) (lf 125906229502117) (lf 125906229502117)) (node (lf 5033746499) (lf 7896161325630509187124) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 134700106678280) (lf 7181492323) (lf 7181492323))) (node (node (lf 1543675923) (lf 3539291) (lf 936849887629803542) (lf 1543675923)) (node (lf 846773498580123812) (lf 136348770959472) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 57729259970569) (lf 1026920777712959542) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 1044917583901540360) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1515671) (lf 954848891969896476) (lf 828759099197227040) (lf 1515671)) (node (lf 103915996881045) (lf 8412679153700431380508) (lf 103915996881045) (lf 103915996881045)) (node (lf 1071971074416656582) (lf 9150566950839874437184) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1859763) (lf 1044939574134423560) (lf 1859763) (lf 1859763))) (node (node (lf 12819112095) (lf 1035926879402246196) (lf 891813893100847152) (lf 12819112095)) (node (lf 855787295844221082) (lf 963864885371519020) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14430036119) (lf 9150548947436481200212) (lf 14430036119) (lf 14430036119)) (node (lf 3514795) (lf 7305658327697637818380) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286727) (lf 3326223) (lf 7305766414088694906892) (lf 286727)) (node (lf 106113677893777) (lf 100063074762763) (lf 1044943977549987910) (lf 106113677893777)) (node (lf 35738356211743) (lf 7084369478396991160372) (lf 35738356211743) (lf 35738356211743)) (node (lf 120410684874907) (lf 8412697199984778100822) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 9887797112474035109892) (lf 3408193) (lf 891794096388620308) (lf 9887797112474035109892)) (node (lf 15637733541) (lf 117654858416139) (lf 15637733541) (lf 15637733541)) (node (lf 55531042086981) (lf 1008905280094470196) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134550210374361710628) (lf 134703463465030) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 29139004465157) (lf 3391851) (lf 7231844337501482516506) (lf 29139004465157)) (node (lf 11745452199) (lf 810733702350274588) (lf 11745452199) (lf 11745452199)) (node (lf 927853687049044106) (lf 8265096210403906191418) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 876621) (lf 1044923081459761160) (lf 876621) (lf 876621))) (node (node (lf 8043492070650799079562) (lf 1116978477548142603) (lf 8781695102167609573408) (lf 8043492070650799079562)) (node (lf 105015642841239) (lf 7527082324569524437036) (lf 105015642841239) (lf 105015642841239)) (node (lf 123159329734800) (lf 116555346772040) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577781975) (lf 6124985642184786214924) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1204363) (lf 3326235) (lf 7674521155976508391444) (lf 1204363)) (node (lf 6644129827) (lf 954868683179196480) (lf 1044942872669569092) (lf 6644129827)) (node (lf 1581121) (lf 837768494254080052) (lf 1581121) (lf 1581121)) (node (lf 53332690034775) (lf 1008926170412744794) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 385031) (lf 3457353) (lf 6493974572352735019030) (lf 385031)) (node (lf 58827831894059) (lf 1035951068658057312) (lf 58827831894059) (lf 58827831894059)) (node (lf 1026937276964839556) (lf 864791191127326774) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 108203214782563847118798886) (lf 909804095508938760) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14295474325) (lf 3408249) (lf 891813891624452122) (lf 14295474325)) (node (lf 12953460909) (lf 864776895194464284) (lf 12953460909) (lf 12953460909)) (node (lf 112713566560397) (lf 8486529196882861523002) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143666798638) (lf 1044926379994693640) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 86322065875085) (lf 1008900880973791243) (lf 891813892429758502) (lf 86322065875085)) (node (lf 12953526455) (lf 837764095804915756) (lf 12953526455) (lf 12953526455)) (node (lf 14698569875) (lf 7517061192) (lf 14698569875) (lf 14698569875)) (node (lf 2007229) (lf 6493929530858903093260) (lf 2007229) (lf 2007229)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 6493992585651732906004) (lf 4630683653)) (node (lf 11611185315) (lf 9329049672) (lf 11611185315) (lf 11611185315)) (node (lf 141300197695665) (lf 1008905279020531764) (lf 141300197695665) (lf 141300197695665)) (node (lf 193520556703776) (lf 1117015860944126048) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1433759) (lf 3391829) (lf 747680007824130070) (lf 1433759)) (node (lf 3288703013) (lf 126452897808486) (lf 3288703013) (lf 3288703013)) (node (lf 1035941177349128326) (lf 8412679167994082541622) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143297191) (lf 1044916484389896200) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 84023517546408279781031942) (lf 126452897726475) (lf 7674584212968361459744) (lf 84023517546408279781031942)) (node (lf 12282388643) (lf 7822338307344378200092) (lf 12282388643) (lf 12282388643)) (node (lf 6375989323) (lf 8412670166292385923136) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 104465953177608) (lf 974899) (lf 974899))) (node (node (lf 2214846491) (lf 98960878764043) (lf 1071947978162028582) (lf 2214846491)) (node (lf 1414164371814629418) (lf 8265060173910305767468) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232641470535) (lf 1008918474234003532) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162371) (lf 828750301761896460) (lf 3162371) (lf 3162371)))) (node (node (node (lf 145136138895364) (lf 3391797) (lf 7453277320681902964756) (lf 145136138895364)) (node (lf 1368103) (lf 981901273039798283) (lf 1368103) (lf 1368103)) (node (lf 13356277955) (lf 8486457135990288580660) (lf 13356277955) (lf 13356277955)) (node (lf 7181459491) (lf 16443179016) (lf 7181459491) (lf 7181459491))) (node (node (lf 3422740499) (lf 3277151) (lf 7305793441184017317910) (lf 3422740499)) (node (lf 846773498580074636) (lf 7895981168451274506268) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12101532530700077023240) (lf 1035927977370370102) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 66528037642313) (lf 101165404733448) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1515681) (lf 963856087935844363) (lf 891813892027105312) (lf 1515681)) (node (lf 9002857884217955877012) (lf 9150548916650155622428) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62128917192783) (lf 9150593972437638709312) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007269) (lf 107758448312328) (lf 2007269) (lf 2007269))) (node (node (lf 1318945) (lf 98965375500340) (lf 7674728336952530599984) (lf 1318945)) (node (lf 12953559227) (lf 8412697176895033917484) (lf 12953559227) (lf 12953559227)) (node (lf 15101255893) (lf 981901274113589332) (lf 15101255893) (lf 15101255893)) (node (lf 3211529) (lf 828755799320117260) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286739) (lf 3277077) (lf 8560181039900245147660) (lf 286739)) (node (lf 15100813457) (lf 102259413696523) (lf 1071971072872398928) (lf 15100813457)) (node (lf 11732412989545260630046) (lf 8264961099116549947444) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 990912328639266970) (lf 8412724221582542372950) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 112711552868493) (lf 3547567) (lf 8560199058696801173524) (lf 112711552868493)) (node (lf 12416589989) (lf 1117010364392734806) (lf 12416589989) (lf 12416589989)) (node (lf 117111747289283) (lf 1026919678603984948) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474179749) (lf 1103496271203270726) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10182836931262867980292) (lf 3309935) (lf 6272640667264605274138) (lf 10182836931262867980292)) (node (lf 16040452263) (lf 8412535038512355262492) (lf 16040452263) (lf 16040452263)) (node (lf 44535388921925) (lf 954865383100809274) (lf 44535388921925) (lf 44535388921925)) (node (lf 925741) (lf 855774093314916360) (lf 925741) (lf 925741))) (node (node (lf 1286173) (lf 837764098019508268) (lf 7674638258362913259556) (lf 1286173)) (node (lf 135802505322647) (lf 9150395803058917769260) (lf 135802505322647) (lf 135802505322647)) (node (lf 5704933443) (lf 119853881704520) (lf 5704933443) (lf 5704933443)) (node (lf 206716307161192) (lf 7010429357724455305228) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1597587) (lf 3490077) (lf 7231817312605183361044) (lf 1597587)) (node (lf 15235063971) (lf 105562445267008) (lf 1044943972181196870) (lf 15235063971)) (node (lf 175926222913568) (lf 7896071253637961613364) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690001951) (lf 1026940568922259546) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 9961593105864873558022) (lf 3244363) (lf 7674566193072293806102) (lf 9961593105864873558022)) (node (lf 102816082665643) (lf 123152819290123) (lf 102816082665643) (lf 102816082665643)) (node (lf 56629748359235) (lf 100062672257078) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108608643239) (lf 675621309442588680) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 99516339626117) (lf 3506553) (lf 7674728324857902694426) (lf 99516339626117)) (node (lf 864788446912544912) (lf 8412580074508629049372) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121509793800333) (lf 1035930176393625658) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 891806189405683720) (lf 16040911023) (lf 16040911023))) (node (node (lf 88521223348365) (lf 94567060553772) (lf 1044936279760633894) (lf 88521223348365)) (node (lf 16711622839) (lf 8043645201829859950636) (lf 16711622839) (lf 16711622839)) (node (lf 186922681647172) (lf 8412670172889455689804) (lf 186922681647172) (lf 186922681647172)) (node (lf 16577847487) (lf 7453160222693544607756) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 738671709057744916) (lf 11074183301)) (node (lf 125906229436579) (lf 1008918476045942860) (lf 125906229436579) (lf 125906229436579)) (node (lf 9445602264933595545760) (lf 98963563282484) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 17248821457) (lf 125351842627684) (lf 17248821457) (lf 17248821457))) (node (node (lf 10805715085) (lf 3539285) (lf 7231916392896497319958) (lf 10805715085)) (node (lf 103915728511147) (lf 9060614250) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535120453701) (lf 8412697182392592056374) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076843046387410583718) (lf 747680004065902600) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14429708439) (lf 810733698323546123) (lf 828753601639006240) (lf 14429708439)) (node (lf 6863008549520194945170) (lf 9150503880653881835548) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7449862223) (lf 8265105220901695832128) (lf 7449862223) (lf 7449862223)) (node (lf 1666396739890462770) (lf 114361557975048) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2080595991) (lf 963869285364187188) (lf 891813892698193962) (lf 2080595991)) (node (lf 105016045559979) (lf 9150503889449974857772) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232641372183) (lf 1035940071595622476) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 720652912501719052) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1138699) (lf 3359031) (lf 882806691967041556) (lf 1138699)) (node (lf 10847144907794593103878) (lf 1026937269984591883) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13624729795) (lf 8412679166894570913844) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 16442441736) (lf 15369789603) (lf 15369789603))) (node (node (lf 10403094675) (lf 3408225) (lf 7453376400973216923670) (lf 10403094675)) (node (lf 4228259887) (lf 774704904928591900) (lf 4228259887) (lf 4228259887)) (node (lf 50033081278531) (lf 7822284280641524072506) (lf 50033081278531) (lf 50033081278531)) (node (lf 16712016103) (lf 936833390257324040) (lf 16712016103) (lf 16712016103))) (node (node (lf 50031738724379) (lf 1008892084880637963) (lf 7305766425083811184672) (lf 50031738724379)) (node (lf 34638307581975) (lf 8412724189696705167388) (lf 34638307581975) (lf 34638307581975)) (node (lf 62128917192777) (lf 9150611986836148224064) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147495) (lf 108857959956488) (lf 8121147495) (lf 8121147495))) (node (node (lf 1297071879269629980) (lf 98965375549492) (lf 8560226095687728234544) (lf 1297071879269629980)) (node (lf 12953559221) (lf 8412724198492798189612) (lf 12953559221) (lf 12953559221)) (node (lf 2040023) (lf 8486511196778003169364) (lf 2040023) (lf 2040023)) (node (lf 3326217) (lf 7010555458514021908492) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3227927) (lf 8781695091172493295628) (lf 1106053)) (node (lf 1335331) (lf 1008908580172857402) (lf 7674737351848366751806) (lf 1335331)) (node (lf 12953575599) (lf 819754095744565300) (lf 12953575599) (lf 12953575599)) (node (lf 14832853197) (lf 1026938370301657174) (lf 14832853197) (lf 14832853197))) (node (node (lf 112711552966797) (lf 3227973) (lf 5903651740395191353366) (lf 112711552966797)) (node (lf 101166882275492) (lf 1008926172627337306) (lf 101166882275492) (lf 101166882275492)) (node (lf 117111747289221) (lf 98963563561012) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099004218327990436) (lf 720652908340805640) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10537312403) (lf 3359091) (lf 828755800259641370) (lf 10537312403)) (node (lf 62126769446959) (lf 7084387479601361141788) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436448837) (lf 963872582355566650) (lf 5436448837) (lf 5436448837)) (node (lf 1957999) (lf 792724797103849480) (lf 1957999) (lf 1957999))) (node (node (lf 18143888187405) (lf 918828891312324652) (lf 7674737337554715590692) (lf 18143888187405)) (node (lf 9076653869361651925142) (lf 8412535047308448284716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430150867) (lf 1117015860944044104) (lf 14430150867) (lf 14430150867)) (node (lf 16712130793) (lf 7674512144379207122956) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 872488965) (lf 3244321) (lf 6125039689778361270292) (lf 872488965)) (node (lf 12013887651) (lf 1116998269764829248) (lf 1071984262045827166) (lf 12013887651)) (node (lf 106115691389105) (lf 8486367063997741006900) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913153249393756454942) (lf 119854284488794) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1433745) (lf 3359055) (lf 6493992586751244533782) (lf 1433745)) (node (lf 837765199746654346) (lf 125353654567012) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 98530627489893313900199942) (lf 918834386655871030) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288199) (lf 747678904554258440) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7822230220957683957892) (lf 3416479) (lf 8560181047596826542106) (lf 7822230220957683957892)) (node (lf 3557187619) (lf 9150449837458353291292) (lf 3557187619) (lf 3557187619)) (node (lf 990904631520952460) (lf 981890277923422272) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856913457) (lf 101166881308680) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 121506572181645) (lf 94565516541963) (lf 882796792738512934) (lf 121506572181645)) (node (lf 16711622837) (lf 9150449846254446313516) (lf 16711622837) (lf 16711622837)) (node (lf 186922681532436) (lf 963882477557563468) (lf 186922681532436) (lf 186922681532436)) (node (lf 17181819070) (lf 6125012663782550487052) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 1105927) (lf 3244331) (lf 7305658332095684329492) (lf 1105927)) (node (lf 12148056197) (lf 112157300195339) (lf 12148056197) (lf 12148056197)) (node (lf 1597507) (lf 8412634130898297126964) (lf 1597507) (lf 1597507)) (node (lf 1153045214430625952) (lf 1117019159479009382) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 14027071633) (lf 3359067) (lf 855785094336987158) (lf 14027071633)) (node (lf 103915460059277) (lf 136347495776267) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535120453641) (lf 1008906379203444790) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755045) (lf 891795194289242120) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7896026205551422750854) (lf 85766739034123) (lf 8560036935707285307424) (lf 7896026205551422750854)) (node (lf 1387137825643986964) (lf 8486457122796149047324) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16040730831) (lf 8265123235300205346880) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 882809985133166600) (lf 2023651) (lf 2023651))) (node (node (lf 6375596055) (lf 1008905281637974068) (lf 7674737340853250474026) (lf 6375596055)) (node (lf 105015911276699) (lf 954857686116761644) (lf 105015911276699) (lf 105015911276699)) (node (lf 12618104419007622332438) (lf 1117004865827897420) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326211) (lf 7010501415318493364236) (lf 3326211) (lf 3326211)))) (node (node (node (lf 614411) (lf 3440955) (lf 7305766418486741418004) (lf 614411)) (node (lf 15503515811) (lf 116555749425159) (lf 15503515811) (lf 15503515811)) (node (lf 15235375299) (lf 8265123228703135580212) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 1103489670777962516) (lf 1876069) (lf 1876069))) (node (node (lf 12013723795) (lf 3539297) (lf 7674755344256643710998) (lf 12013723795)) (node (lf 7449468971) (lf 6862999529118679597084) (lf 7449468971) (lf 7449468971)) (node (lf 99740291179273090748661770) (lf 954865381221662778) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181459531) (lf 792721498568917000) (lf 7181459531) (lf 7181459531))) (node (node (lf 85232590957989897410068490) (lf 1026906486276390940) (lf 882793494203629600) (lf 85232590957989897410068490)) (node (lf 11437512780695877238806) (lf 1026906484061798428) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12396716473473078771784) (lf 1116998268758130752) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7986798647) (lf 1044946171204288520) (lf 7986798647) (lf 7986798647))) (node (node (lf 1297089473536073756) (lf 963870384875814966) (lf 891820490707484740) (lf 1297089473536073756)) (node (lf 12685058205) (lf 1026915280154820652) (lf 12685058205) (lf 12685058205)) (node (lf 136354475983060) (lf 8486529211176512684116) (lf 136354475983060) (lf 136354475983060)) (node (lf 3260685) (lf 855785093665898508) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155653) (lf 3244303) (lf 101164465766412) (lf 155653)) (node (lf 10805813393) (lf 100062672109579) (lf 909835988728627270) (lf 10805813393)) (node (lf 35738356244527) (lf 94565517049900) (lf 35738356244527) (lf 35738356244527)) (node (lf 1558297154224275482) (lf 116555749605460) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 1155085) (lf 3309887) (lf 8560172037099036901396) (lf 1155085)) (node (lf 8486322024707295297670) (lf 981902372551442443) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 9150566944242804670516) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1103490771094913056) (lf 7047258149) (lf 7047258149))) (node (node (lf 1220629) (lf 3457383) (lf 6125039693076896153626) (lf 1220629)) (node (lf 11879702695) (lf 8412526031313100505116) (lf 11879702695) (lf 11879702695)) (node (lf 120410282221763) (lf 918836585679126586) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355938164155175485482) (lf 909815090625380360) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 120409073901723) (lf 85769423388683) (lf 8560181050895361425440) (lf 120409073901723)) (node (lf 101717107859607) (lf 1116978477548781596) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912791199888) (lf 1008922871206674504) (lf 114912791199888) (lf 114912791199888)) (node (lf 2023655) (lf 5682263784414951669772) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1204359) (lf 3195163) (lf 828744804740546580) (lf 1204359)) (node (lf 2886000675) (lf 102263910432826) (lf 7674755369545411149892) (lf 2886000675)) (node (lf 12819292335) (lf 8412553066105004310580) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 1117010363385987158) (lf 14832804045) (lf 14832804045))) (node (node (lf 253963) (lf 3293511) (lf 693636812295585814) (lf 253963)) (node (lf 127555698294948) (lf 119854284357643) (lf 127555698294948) (lf 127555698294948)) (node (lf 1026932878448541828) (lf 837769593765707830) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273252903) (lf 101164465094664) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 117110136283283) (lf 3539315) (lf 828759098794573850) (lf 117110136283283)) (node (lf 11879702701) (lf 837755299711893532) (lf 11879702701) (lf 11879702701)) (node (lf 121510062301387) (lf 1008908578226700346) (lf 121510062301387) (lf 121510062301387)) (node (lf 61030076833839) (lf 909818389160312840) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 88521223397525) (lf 963864887586111532) (lf 7305703377987562766374) (lf 88521223397525)) (node (lf 12416639157) (lf 7822257251347178405932) (lf 12416639157) (lf 12416639157)) (node (lf 14430134467) (lf 126450951569480) (lf 14430134467) (lf 14430134467)) (node (lf 2105565) (lf 6051207673089068548108) (lf 2105565) (lf 2105565)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 8560009907512451268628) (lf 2483134469)) (node (lf 55528894341157) (lf 126453166161992) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744801) (lf 954862082686779444) (lf 141300197744801) (lf 141300197744801)) (node (lf 193520556818512) (lf 1026943867859796064) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1302663) (lf 3293521) (lf 7231871356900223533078) (lf 1302663)) (node (lf 3288703019) (lf 1117018060974129252) (lf 3288703019) (lf 3288703019)) (node (lf 127008023044291) (lf 954863183674900534) (lf 127008023044291) (lf 127008023044291)) (node (lf 127008828350631) (lf 909808493555515400) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10256777031044682629126) (lf 116557292929035) (lf 7010501426313609642016) (lf 10256777031044682629126)) (node (lf 12148170915) (lf 85769021095964) (lf 12148170915) (lf 12148170915)) (node (lf 6376005711) (lf 918839884616663104) (lf 6376005711) (lf 6376005711)) (node (lf 62129454063665) (lf 936845484885409800) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8117414155484147122316) (lf 837768490630152203) (lf 936839988267057190) (lf 8117414155484147122316)) (node (lf 1531963) (lf 94565516771372) (lf 1531963) (lf 1531963)) (node (lf 121510330671253) (lf 981896876469731404) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018081) (lf 8781343810401557757964) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1237127) (lf 3260721) (lf 828759098391920660) (lf 1237127)) (node (lf 125905692565637) (lf 1117004865827602443) (lf 125905692565637) (lf 125905692565637)) (node (lf 5570617411) (lf 8043735278220454035508) (lf 5570617411) (lf 5570617411)) (node (lf 6913024067) (lf 134700240912392) (lf 6913024067) (lf 6913024067))) (node (node (lf 1812111379) (lf 3162463) (lf 101165136855062) (lf 1812111379)) (node (lf 792728653582860428) (lf 6862963500321660567580) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 57729796874249) (lf 1026920778115612726) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642341) (lf 720660604922314760) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12416458901) (lf 954848888546885643) (lf 7305703374689027883040) (lf 12416458901)) (node (lf 9002857885867424759972) (lf 8486466129995403804700) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1712209) (lf 8486511185782886891584) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 891820483057057800) (lf 1728691) (lf 1728691))) (node (node (lf 10671579287) (lf 98963160465415) (lf 936849889374634032) (lf 10671579287)) (node (lf 855787295844155546) (lf 963864885774172204) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16577650839) (lf 8265123246295321624660) (lf 16577650839) (lf 16577650839)) (node (lf 3547567) (lf 7453232280287582666764) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3178773) (lf 8560172032700990390284) (lf 155659)) (node (lf 123705863938193) (lf 1116992772206690358) (lf 936859785516154954) (lf 123705863938193)) (node (lf 34638576148527) (lf 7822239241346715402292) (lf 34638576148527) (lf 34638576148527)) (node (lf 120960977617098) (lf 981902373625217110) (lf 120960977617098) (lf 120960977617098))) (node (node (lf 9887797121270128132100) (lf 3440961) (lf 8560181044298291658772) (lf 9887797121270128132100)) (node (lf 12416589991) (lf 117657073172566) (lf 12416589991) (lf 12416589991)) (node (lf 97926090784102505085681668) (lf 9150593965840568942644) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474425541) (lf 16443179102) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 46731190509573) (lf 3162479) (lf 7305631313796454940698) (lf 46731190509573)) (node (lf 12819226795) (lf 9150395794262824747036) (lf 12819226795) (lf 12819226795)) (node (lf 981897982156300426) (lf 8412670162993851039802) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 876589) (lf 765702099425329160) (lf 876589) (lf 876589))) (node (node (lf 8043618172539944263818) (lf 810742494416699403) (lf 828753601907441700) (lf 8043618172539944263818)) (node (lf 100617327796375) (lf 8412526040109193527340) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728595) (lf 116555749425224) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 6272559594774731063308) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335435) (lf 3375389) (lf 8559964871516177481748) (lf 1335435)) (node (lf 11208532131) (lf 954868679756480523) (lf 909835982688829510) (lf 11208532131)) (node (lf 35738356162593) (lf 9150422829054728552500) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034767) (lf 1008926170815397978) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 385055) (lf 3490121) (lf 7010483406417541988374) (lf 385055)) (node (lf 90067113590792198824411146) (lf 123154362876000) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1630279) (lf 864791191529979958) (lf 1630279) (lf 1630279)) (node (lf 108203214755541699262988326) (lf 936825693675814920) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 12147925125) (lf 3424633) (lf 936849887898239002) (lf 12147925125)) (node (lf 11879686289) (lf 7822284264148849655836) (lf 11879686289) (lf 11879686289)) (node (lf 121510062301381) (lf 1026922976736215098) (lf 121510062301381) (lf 121510062301381)) (node (lf 13503521126143398363182) (lf 792726996127137800) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 103914386186389) (lf 1008900883859898412) (lf 909828290939273254) (lf 103914386186389)) (node (lf 136902151184567) (lf 837764096207568940) (lf 136902151184567) (lf 136902151184567)) (node (lf 8043744303020015894674) (lf 136347495776328) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1810621) (lf 828744804203675660) (lf 1810621) (lf 1810621)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 828752501322055700) (lf 10000375941)) (node (lf 12148056227) (lf 954875276826345483) (lf 12148056227) (lf 12148056227)) (node (lf 141300197630113) (lf 1026919677798449204) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101305041) (lf 1117015860944175200) (lf 15101305041) (lf 15101305041))) (node (node (lf 1695903) (lf 3424597) (lf 6494019608349008805910) (lf 1695903)) (node (lf 3288702989) (lf 126451354222603) (lf 3288702989) (lf 3288702989)) (node (lf 1035945575395639430) (lf 8486466144289054965814) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805189808295) (lf 693636807732150280) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12282159251) (lf 9060614155) (lf 8560027928508030550048) (lf 12282159251)) (node (lf 12282388627) (lf 8486421093999130017820) (lf 12282388627) (lf 12282388627)) (node (lf 7449731147) (lf 954868681233039424) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 107764488110088) (lf 811091) (lf 811091))) (node (node (lf 2214846487) (lf 918833285130780683) (lf 7305703380186586021930) (lf 2214846487)) (node (lf 1414164371814629402) (lf 8412634126500250615852) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232641470487) (lf 9150593979034708475980) (lf 52232641470487) (lf 52232641470487)) (node (lf 3187075) (lf 7231844329804901122060) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188989884648439812) (lf 3424565) (lf 7674638249566820237332) (lf 1188989884648439812)) (node (lf 30239724199971) (lf 981901276328181844) (lf 30239724199971) (lf 30239724199971)) (node (lf 13624713411) (lf 954862084163272756) (lf 13624713411) (lf 13624713411)) (node (lf 106993846205060452603936802) (lf 134703328296968) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 5570224147) (lf 3318163) (lf 7674728322658879438870) (lf 5570224147)) (node (lf 1433647) (lf 8043555121041219354652) (lf 1433647) (lf 1433647)) (node (lf 12101532530700077006856) (lf 100063075188790) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 13282160193960349040712) (lf 882790193923571720) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 101165808402580) (lf 963856091493089308) (lf 936849888300892192) (lf 101165808402580)) (node (lf 9002857885867424645268) (lf 8265123215508996046876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395977) (lf 8486529200181396406336) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007253) (lf 1044942872669356040) (lf 2007253) (lf 2007253))) (node (node (lf 35736342749213) (lf 98963563118599) (lf 882802290296651824) (lf 35736342749213)) (node (lf 12685107381) (lf 981879283881033772) (lf 12685107381) (lf 12685107381)) (node (lf 16711868629) (lf 981901274516242516) (lf 16711868629) (lf 16711868629)) (node (lf 3227913) (lf 7305676342096147333132) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548883) (lf 3293461) (lf 936825694615896076) (lf 548883)) (node (lf 15101075617) (lf 954865381221548043) (lf 7305793463174249873470) (lf 15101075617)) (node (lf 106115691405495) (lf 8412535051706494795828) (lf 106115691405495) (lf 106115691405495)) (node (lf 120410617757850) (lf 1008923971792142422) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 95118293049477) (lf 3457347) (lf 936830092662407188) (lf 95118293049477)) (node (lf 15637815461) (lf 1117010363385823243) (lf 15637815461) (lf 15637815461)) (node (lf 125907840311491) (lf 9150611980239078457396) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099005867797004484) (lf 666609712007053320) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 10182981046450943836164) (lf 3342703) (lf 828753601236353050) (lf 10182981046450943836164)) (node (lf 16040583343) (lf 8486322014807327686684) (lf 16040583343) (lf 16040583343)) (node (lf 44535388921869) (lf 9150539925943575281722) (lf 44535388921869) (lf 44535388921869)) (node (lf 827469) (lf 882795691481792520) (lf 827469) (lf 827469))) (node (node (lf 18143888236565) (lf 864785690750451723) (lf 891813892295540772) (lf 18143888236565)) (node (lf 135801968320663) (lf 7527091331768779194412) (lf 135801968320663) (lf 135801968320663)) (node (lf 5704933395) (lf 119854284357704) (lf 5704933395) (lf 5704933395)) (node (lf 206716307161192) (lf 7231790286609372577804) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1597603) (lf 3522845) (lf 7305604288900155785236) (lf 1597603)) (node (lf 11476983971) (lf 105562176880704) (lf 1071965570348073030) (lf 11476983971)) (node (lf 106115691421881) (lf 8043645206227906461748) (lf 106115691421881) (lf 106115691421881)) (node (lf 52232909938767) (lf 1026940569324912730) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1187979) (lf 3260747) (lf 720658410059857942) (lf 1187979)) (node (lf 102815948431523) (lf 1117015861950873696) (lf 102815948431523) (lf 102815948431523)) (node (lf 47834058006599) (lf 100063074910262) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726957799) (lf 693635708220506120) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 117108525670533) (lf 3539321) (lf 7453376403172240179226) (lf 117108525670533)) (node (lf 1466419) (lf 8486367050803601473564) (lf 1466419) (lf 1466419)) (node (lf 990906280989769924) (lf 102262098444346) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 131407076245678) (lf 909820588183601160) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 103914654638221) (lf 94565113888779) (lf 1071957877524906022) (lf 103914654638221)) (node (lf 12953526453) (lf 8412580083304722071596) (lf 12953526453) (lf 12953526453)) (node (lf 186922681647124) (lf 954875278302806092) (lf 186922681647124) (lf 186922681647124)) (node (lf 17181884654) (lf 7674521151578461880332) (lf 17181884654) (lf 17181884654)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 6494001592850987663380) (lf 13221666949)) (node (lf 12148121765) (lf 1026932871938015239) (lf 12148121765) (lf 12148121765)) (node (lf 9445602264933595480224) (lf 7822338320538517733428) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15101206689) (lf 1117018059967381604) (lf 15101206689) (lf 15101206689))) (node (node (lf 11879456909) (lf 3359063) (lf 7305703369191469744150) (lf 11879456909)) (node (lf 97318390292621) (lf 7517061131) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259987013) (lf 981884781439172662) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870067985174806694) (lf 792716001010696200) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14429905047) (lf 837755296490422283) (lf 7231871362397781671968) (lf 14429905047)) (node (lf 1482805) (lf 8043735265026314502172) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465414) (lf 8412679173491640680512) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023669) (lf 12348801032) (lf 2023669) (lf 2023669))) (node (node (lf 4228112411) (lf 963869282075574283) (lf 909828291207708714) (lf 4228112411)) (node (lf 105016045559963) (lf 8265096202707324796972) (lf 105016045559963) (lf 105016045559963)) (node (lf 65427317907479) (lf 1035940071998275660) (lf 65427317907479) (lf 65427317907479)) (node (lf 3260675) (lf 8560009903114404757516) (lf 3260675) (lf 3260675)))) (node (node (node (lf 106507) (lf 3522871) (lf 891813891221798932) (lf 106507)) (node (lf 10847144912193109417990) (lf 1035944471588290644) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14161600707) (lf 963869283418030132) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 134705744510984) (lf 15504007363) (lf 15504007363))) (node (node (lf 12013707411) (lf 3440993) (lf 7674737329858134196246) (lf 12013707411)) (node (lf 7449485359) (lf 774704905331245084) (lf 7449485359) (lf 7449485359)) (node (lf 58829174300739) (lf 8043645209526441345082) (lf 58829174300739) (lf 58829174300739)) (node (lf 16712016101) (lf 738678302235164680) (lf 16712016101) (lf 16712016101))) (node (node (lf 50031738740763) (lf 1008892087766876188) (lf 8560145022098342395936) (lf 50031738740763)) (node (lf 65424633159703) (lf 8486511165991677591580) (lf 65424633159703) (lf 65424633159703)) (node (lf 12396644407632502292552) (lf 1035933474928508992) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8121147479) (lf 1044943972181000200) (lf 8121147479) (lf 8121147479))) (node (node (lf 1297089471455674396) (lf 1116991671687872523) (lf 891817192172601406) (lf 1297089471455674396)) (node (lf 12953559213) (lf 1008900881645305900) (lf 12953559213) (lf 12953559213)) (node (lf 1843413) (lf 1008922871877861460) (lf 1843413) (lf 1843413)) (node (lf 3178765) (lf 7231916387398939181068) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3277079) (lf 5903633724897170210836) (lf 1138821)) (node (lf 2617548835) (lf 1026922976333217803) (lf 8560181067388035842110) (lf 2617548835)) (node (lf 12953575583) (lf 7084387492795500675124) (lf 12953575583) (lf 12953575583)) (node (lf 14832853149) (lf 9150611998930776129622) (lf 14832853149) (lf 14832853149))) (node (node (lf 6346382602072256233604) (lf 3162439) (lf 6272586621870053474326) (lf 6346382602072256233604)) (node (lf 1044936280432230564) (lf 1026940568519524363) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125907840311429) (lf 1116991671688314932) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099005867796758692) (lf 738667307118723080) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 12147925139) (lf 3391859) (lf 7305676349792728727578) (lf 12147925139)) (node (lf 62126769446957) (lf 7527109337371195686940) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388872717) (lf 9150548933142830039098) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929895) (lf 101166210138120) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1279039888305635348) (lf 954857688062918700) (lf 8560181053094384680996) (lf 1279039888305635348)) (node (lf 9076626847213796245654) (lf 819749697295401004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698586323) (lf 1035953265466703944) (lf 14698586323) (lf 14698586323)) (node (lf 17249018089) (lf 666609716973174796) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1409359877) (lf 3277089) (lf 828750302298767380) (lf 1409359877)) (node (lf 15235113123) (lf 119855827861576) (lf 15235113123) (lf 15235113123)) (node (lf 106115691389089) (lf 864790091615698996) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913153249393488019486) (lf 1117012562409242714) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1695889) (lf 3178833) (lf 7305649325995941199894) (lf 1695889)) (node (lf 837765199679471754) (lf 125351842578439) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 98531217785703672605851654) (lf 918834387058524214) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288167) (lf 792714901499052040) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1237015) (lf 3383707) (lf 6125057710773940551712) (lf 1237015)) (node (lf 3959873587) (lf 954848888547246108) (lf 3959873587) (lf 3959873587)) (node (lf 990906280989720716) (lf 1008911876090298432) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129856716849) (lf 855780690384781320) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6936696433977169445004) (lf 94567329038380) (lf 7453376409769309945894) (lf 6936696433977169445004)) (node (lf 1581241) (lf 918828887084433452) (lf 1581241) (lf 1581241)) (node (lf 14295916741) (lf 963882477960216652) (lf 14295916741) (lf 14295916741)) (node (lf 16510730430) (lf 6272586616372495335436) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 73735) (lf 3309867) (lf 7674593213570546450452) (lf 73735)) (node (lf 15369412773) (lf 112159515033676) (lf 15369412773) (lf 15369412773)) (node (lf 4765294659) (lf 8486421107193269551156) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 1117019159479058534) (lf 1859683) (lf 1859683))) (node (node (lf 14027202705) (lf 3391835) (lf 882806692101259286) (lf 14027202705)) (node (lf 97318390243469) (lf 136348770959466) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 1008906379606097974) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498697) (lf 909809593067159560) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805764245) (lf 918820094950866972) (lf 7010528447911373914144) (lf 10805764245)) (node (lf 169328347742228) (lf 954848890023739420) (lf 169328347742228) (lf 169328347742228)) (node (lf 13893198023) (lf 8412697187890150195264) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 891817184522125320) (lf 2023635) (lf 2023635))) (node (node (lf 6375858207) (lf 1026919677798285319) (lf 8560181056392919564330) (lf 6375858207)) (node (lf 105015911211163) (lf 954857686519414828) (lf 105015911211163) (lf 105015911211163)) (node (lf 14430134471) (lf 8412679184486756958292) (lf 14430134471) (lf 14430134471)) (node (lf 3350935) (lf 7674584201973245181964) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155211) (lf 3506491) (lf 8560145015501272629268) (lf 1155211)) (node (lf 12282355879) (lf 116557293158484) (lf 12282355879) (lf 12282355879)) (node (lf 8338874188302428700867) (lf 8412697181293080428596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7047258211) (lf 1103490770289606676) (lf 7047258211) (lf 7047258211))) (node (node (lf 14161207443) (lf 3309923) (lf 936831192174034966) (lf 14161207443)) (node (lf 4228243495) (lf 7084360458003596869660) (lf 4228243495) (lf 4228243495)) (node (lf 99740291233317385855918090) (lf 102262098165818) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7181459499) (lf 101165807435784) (lf 7181459499) (lf 7181459499))) (node (node (lf 120407194837147) (lf 1035913685531148316) (lf 8560172043696106668064) (lf 120407194837147)) (node (lf 105015777091763) (lf 1026906484464451612) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573325) (lf 112157300195400) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986667575) (lf 114355518177288) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805829789) (lf 981884780365135883) (lf 909834889216999492) (lf 10805829789)) (node (lf 12684992669) (lf 1026915280557473836) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 1026937270387376212) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 882806691430170636) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 286725) (lf 3260687) (lf 1044936278015803404) (lf 286725)) (node (lf 12953329821) (lf 100064887128118) (lf 936857586492899398) (lf 12953329821)) (node (lf 35738356244511) (lf 1116987273641803820) (lf 35738356244511) (lf 35738356244511)) (node (lf 1558295504352788506) (lf 1117009263874359380) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 42334217805837) (lf 3350935) (lf 7453376399873705295892) (lf 42334217805837)) (node (lf 11879637157) (lf 1008923973335646294) (lf 11879637157) (lf 11879637157)) (node (lf 55530505183301) (lf 8412724202890844700724) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 134702523777060) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 46731190509587) (lf 3228009) (lf 6272613645666841002010) (lf 46731190509587)) (node (lf 12819243183) (lf 8486313007608072929308) (lf 12819243183) (lf 12819243183)) (node (lf 120410416439491) (lf 918836586081779770) (lf 120410416439491) (lf 120410416439491)) (node (lf 925803) (lf 936836688792256520) (lf 925803) (lf 925803))) (node (node (lf 120409073868947) (lf 85771236016156) (lf 7674755349754201849888) (lf 120409073868947)) (node (lf 135802102669479) (lf 1116978477548830748) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008921229322190992) (lf 1026937269984591944) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023639) (lf 5903624713299868942348) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1335431) (lf 3244315) (lf 7231799298206673846292) (lf 1335431)) (node (lf 3422871587) (lf 1116994970222805003) (lf 936856480941473860) (lf 3422871587)) (node (lf 12819292319) (lf 8486340042399976734772) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 1117010363386036310) (lf 14832803997) (lf 14832803997))) (node (node (lf 385035) (lf 3342663) (lf 6051252714582900473878) (lf 385035)) (node (lf 1400875) (lf 119856096477274) (lf 1400875) (lf 1400875)) (node (lf 1026937276495052932) (lf 7822284278442500816950) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029808136231) (lf 882782497342062600) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10537312389) (lf 3252619) (lf 7305703371390492999706) (lf 10537312389)) (node (lf 106114751783085) (lf 837755300114546716) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724082829) (lf 1008908578629353530) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503521126143666995278) (lf 936839987327189000) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 88521223397517) (lf 981879286095626284) (lf 855785095410728998) (lf 88521223397517)) (node (lf 12416639157) (lf 8264979109117012951084) (lf 12416639157) (lf 12416639157)) (node (lf 14430134419) (lf 126451354222664) (lf 14430134419) (lf 14430134419)) (node (lf 2105533) (lf 6124994649384040972300) (lf 2105533) (lf 2105533)))) (node (node (node (lf 4630618117) (lf 3260709) (lf 6125057704176870785044) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 9060565064) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115557171377) (lf 963869282075738164) (lf 106115557171377) (lf 106115557171377)) (node (lf 193520556818464) (lf 9150612004428334268512) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1433735) (lf 3342673) (lf 7305658333195195957270) (lf 1433735)) (node (lf 24741897609229) (lf 1117018059967332363) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023109831) (lf 954863184077553718) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941383) (lf 936830091722391560) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10256777044238822162438) (lf 117656804573195) (lf 7231862355198526914592) (lf 10256777044238822162438)) (node (lf 12148170899) (lf 85769423749148) (lf 12148170899) (lf 12148170899)) (node (lf 7449747535) (lf 8043735284817523802176) (lf 7449747535) (lf 7449747535)) (node (lf 13577312605488242360368) (lf 1044931877552914440) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 8117414157133615890572) (lf 864790088797028363) (lf 8560226090190170095654) (lf 8117414157133615890572)) (node (lf 34638576115755) (lf 1116987273641525292) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003002017000365523092) (lf 9150566957436944203852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018049) (lf 6125039685380314759180) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1368199) (lf 3309873) (lf 7231916391796985692180) (lf 1368199)) (node (lf 125906229436549) (lf 963886877550231636) (lf 125906229436549) (lf 125906229436549)) (node (lf 6644359235) (lf 8265096207105371308084) (lf 6644359235) (lf 6644359235)) (node (lf 6913024035) (lf 134701314785288) (lf 6913024035) (lf 6913024035))) (node (node (lf 3422724115) (lf 3211615) (lf 1044936278686892054) (lf 3422724115)) (node (lf 846773498580123788) (lf 7527046286976412385308) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12101532530700077023300) (lf 9150611981338590085174) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 62129454227529) (lf 747682203089190920) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1319061) (lf 954848892238331932) (lf 8560081971703559094304) (lf 1319061)) (node (lf 9002857885867424759956) (lf 963856089278496796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750412361) (lf 1008911876761583680) (lf 53331750412361) (lf 53331750412361)) (node (lf 1108019663920054450) (lf 909834881834975240) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12819095707) (lf 98965107064884) (lf 101166881685552) (lf 12819095707)) (node (lf 846779546229620890) (lf 9150548925446248644652) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 118211661586583) (lf 8412697198885266473044) (lf 118211661586583) (lf 118211661586583)) (node (lf 3383707) (lf 747674510265991180) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 3195157) (lf 7674737324360576057356) (lf 286731)) (node (lf 123708011454621) (lf 864793387331960843) (lf 114361558089808) (lf 123708011454621)) (node (lf 96111964126363120197550110) (lf 7896026217641687826484) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 120960977617050) (lf 981902374027870294) (lf 120960977617050) (lf 120960977617050))) (node (node (lf 95118293082253) (lf 3506497) (lf 7674755343157132083220) (lf 95118293082253)) (node (lf 15637815463) (lf 117656804786262) (lf 15637815463) (lf 15637815463)) (node (lf 97926681079912863791333380) (lf 8486529193584326639668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474425509) (lf 134705745166440) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 46732801187861) (lf 3244399) (lf 8560009910810986151962) (lf 46732801187861)) (node (lf 16040452267) (lf 7822239228152575868956) (lf 16040452267) (lf 16040452267)) (node (lf 981897982089117834) (lf 8486457139288823463994) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 925797) (lf 792723697592205320) (lf 925797) (lf 925797))) (node (node (lf 8043618171440365453450) (lf 819749699509993516) (lf 7305658340891777351716) (lf 8043618171440365453450)) (node (lf 105015642742935) (lf 810742498040643628) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839167571) (lf 117654858416200) (lf 5839167571) (lf 5839167571)) (node (lf 16577650871) (lf 6493920523659648335884) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597579) (lf 3391773) (lf 6125012668180596998164) (lf 1597579)) (node (lf 11476967587) (lf 1008911878707740736) (lf 8560199086184591867974) (lf 11476967587)) (node (lf 175926223028272) (lf 864790089333997620) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690034719) (lf 9150593986731289870426) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 647199) (lf 3162443) (lf 7231844335302459260950) (lf 647199)) (node (lf 90068884478223274941366282) (lf 123152416636939) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 43435608825923) (lf 954863182198407222) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407277777123) (lf 76972122275848) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14295408773) (lf 3449251) (lf 101165405290522) (lf 14295408773)) (node (lf 106114751766673) (lf 8043645193033766928412) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724033677) (lf 1026922977138868282) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503516619794991923246) (lf 101166478606344) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 103914386186381) (lf 1026915282100977708) (lf 936849888703545382) (lf 103914386186381)) (node (lf 1515703) (lf 9150422824656682041388) (lf 1515703) (lf 1515703)) (node (lf 1744981) (lf 136347495825480) (lf 1744981) (lf 1744981)) (node (lf 140753864720572) (lf 7231799293808627335180) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 11074117765) (lf 3227943) (lf 7305649324896429572116) (lf 11074117765)) (node (lf 15369281699) (lf 981896874993221643) (lf 15369281699) (lf 15369281699)) (node (lf 7121298999747529801888) (lf 1035926877187407924) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101304993) (lf 1035953266137808996) (lf 15101304993) (lf 15101304993))) (node (node (lf 1695919) (lf 3473749) (lf 7305676347593705472022) (lf 1695919)) (node (lf 3020201997) (lf 126453166243942) (lf 3020201997) (lf 3020201997)) (node (lf 1035945575865442438) (lf 963870382929657910) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9076870068535266394310) (lf 720658405899026440) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14429642899) (lf 774704900767711243) (lf 6272640670563140157472) (lf 14429642899)) (node (lf 12550824099) (lf 918820093004709916) (lf 12550824099) (lf 12550824099)) (node (lf 6375989319) (lf 954868681635692608) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 108863999754248) (lf 811059) (lf 811059))) (node (node (lf 4228128799) (lf 954862086109429812) (lf 855785095679164458) (lf 4228128799)) (node (lf 1414164371814563866) (lf 918828889097732140) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 47834326425623) (lf 1026932872340865100) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195139) (lf 7305631306099873546252) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1188989884648439812) (lf 3506485) (lf 8560081965106489327636) (lf 1188989884648439812)) (node (lf 56628540203047) (lf 1008922873824018516) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161584323) (lf 954862084565925940) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 134703462531080) (lf 15504023779) (lf 15504023779))) (node (node (lf 5570256915) (lf 3342687) (lf 882787996645490710) (lf 5570256915)) (node (lf 3288719403) (lf 8412490002516081475612) (lf 3288719403) (lf 3288719403)) (node (lf 1663051) (lf 1116992771199942710) (lf 1663051) (lf 1663051)) (node (lf 136904835916005) (lf 891797393312530440) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1269787) (lf 981870486713761803) (lf 101165807943712) (lf 1269787)) (node (lf 1499191) (lf 981870487788011548) (lf 1499191) (lf 1499191)) (node (lf 62127843418185) (lf 1026926275271098432) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007221) (lf 909835981346619400) (lf 2007221) (lf 2007221))) (node (node (lf 53330676293663) (lf 98965107114036) (lf 8560181059691454447664) (lf 53330676293663)) (node (lf 12685107373) (lf 981879284283686956) (lf 12685107373) (lf 12685107373)) (node (lf 1761493) (lf 9150566961834990714964) (lf 1761493) (lf 1761493)) (node (lf 3260681) (lf 7453250294686092181516) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548899) (lf 3162391) (lf 8560226075896518934540) (lf 548899)) (node (lf 123708011454609) (lf 963872580610506763) (lf 8560172060188781084734) (lf 123708011454609)) (node (lf 12953575611) (lf 8486322028001467220020) (lf 12953575611) (lf 12953575611)) (node (lf 15101305051) (lf 8486529212276024311894) (lf 15101305051) (lf 15101305051))) (node (node (lf 112710479093893) (lf 3178821) (lf 8560226080294565445652) (lf 112710479093893)) (node (lf 15637880997) (lf 1008926172358901850) (lf 15637880997) (lf 15637880997)) (node (lf 125908377182403) (lf 1035926877456089140) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099005867797004452) (lf 675616911396012040) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 10182981059645553156114) (lf 3457393) (lf 7305658335394219212826) (lf 10182981059645553156114)) (node (lf 1450033) (lf 819740901202378780) (lf 1450033) (lf 1450033)) (node (lf 42336231399437) (lf 8412679170193105797178) (lf 42336231399437) (lf 42336231399437)) (node (lf 827437) (lf 909817289648668680) (lf 827437) (lf 827437))) (node (node (lf 18143888236557) (lf 864785695783780396) (lf 936849888569327652) (lf 18143888236557)) (node (lf 7010591510958326464662) (lf 8043600165833586163756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107619411) (lf 1026943867054456904) (lf 6107619411) (lf 6107619411)) (node (lf 25233924214) (lf 7305577262904345001996) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 7158066364012550996100) (lf 3178785) (lf 693635712783958036) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 105560632983563) (lf 8781695123058330501190) (lf 12013854883)) (node (lf 106115691421873) (lf 8265006135112823734324) (lf 106115691421873) (lf 106115691421873)) (node (lf 105784551419033653416149022) (lf 9150612001129799385178) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1187975) (lf 3342667) (lf 8560009908611962896406) (lf 1187975)) (node (lf 6862972516324592599178) (lf 1117015860944044043) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 56630151028807) (lf 8043699250522946633782) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407277777095) (lf 720657306387382280) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 117110136348821) (lf 3187075) (lf 7674737332057157451802) (lf 117110136348821)) (node (lf 3691421747) (lf 864776897476165660) (lf 3691421747) (lf 3691421747)) (node (lf 936861435992506508) (lf 1116994970223198266) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584211025) (lf 936842186350477320) (lf 7584211025) (lf 7584211025))) (node (node (lf 121506840682637) (lf 94567328989228) (lf 7305766428382346068006) (lf 121506840682637)) (node (lf 12953526453) (lf 864785693569187884) (lf 12953526453) (lf 12953526453)) (node (lf 1531270608053633044) (lf 954875278705459276) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140753999085758) (lf 675616916227932172) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 13221798021) (lf 3162411) (lf 828753600833699860) (lf 13221798021)) (node (lf 11611185285) (lf 1026932871938015243) (lf 11611185285) (lf 11611185285)) (node (lf 9445602264933327044768) (lf 7896125296833490157620) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 17248821409) (lf 1117018059967430756) (lf 17248821409) (lf 17248821409))) (node (node (lf 14026940557) (lf 3424599) (lf 7674638250666331865110) (lf 14026940557)) (node (lf 103915460059301) (lf 9329049706) (lf 103915460059301) (lf 103915460059301)) (node (lf 40136939708425) (lf 981884781841825846) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 101165136265224) (lf 1908841) (lf 1908841))) (node (node (lf 118209782145171) (lf 864776894657298443) (lf 7305658338692754096160) (lf 118209782145171)) (node (lf 169328347856932) (lf 8265096193911231774748) (lf 169328347856932) (lf 169328347856932)) (node (lf 14027448523) (lf 963875880487796800) (lf 14027448523) (lf 14027448523)) (node (lf 2007251) (lf 127555697704968) (lf 2007251) (lf 2007251))) (node (node (lf 6375596059) (lf 981883683873701940) (lf 101166479032362) (lf 6375596059)) (node (lf 103916399583387) (lf 8412670155297269645356) (lf 103916399583387) (lf 103916399583387)) (node (lf 65426780905495) (lf 112157703094348) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293443) (lf 8781370831999322030092) (lf 3293443) (lf 3293443)))) (node (node (node (lf 221195) (lf 3359035) (lf 936849887495585812) (lf 221195)) (node (lf 88859811120685952352403462) (lf 116555346771979) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15235342531) (lf 963869283820683316) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 1103463281961631756) (lf 15504007331) (lf 15504007331))) (node (node (lf 14161191059) (lf 3490145) (lf 891795195900248086) (lf 14161191059)) (node (lf 3154468903) (lf 9150359765465805717532) (lf 3154468903) (lf 3154468903)) (node (lf 58829979639883) (lf 8265006138411358617658) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355080093924) (lf 747685501624123400) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 85231410240267290920763402) (lf 1026906483658555399) (lf 7305793446681575456800) (lf 85231410240267290920763402)) (node (lf 11437512784544503578662) (lf 1008892085552283676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12396716465226540220488) (lf 105560633327680) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8121147447) (lf 936859778536783880) (lf 8121147447) (lf 8121147447))) (node (node (lf 10625756967207516225564) (lf 918834384642424843) (lf 936853188446388286) (lf 10625756967207516225564)) (node (lf 12953559197) (lf 1008900882047959084) (lf 12953559197) (lf 12953559197)) (node (lf 2040021) (lf 1008922872280514644) (lf 2040021) (lf 2040021)) (node (lf 3195149) (lf 7305703363693911605260) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3293463) (lf 6051207677487115059220) (lf 1204357)) (node (lf 2885984291) (lf 102261695397899) (lf 7674737355146901635140) (lf 2885984291)) (node (lf 12819325111) (lf 7822257255745224917044) (lf 12819325111) (lf 12819325111)) (node (lf 15101305045) (lf 1035945569153761366) (lf 15101305045) (lf 15101305045))) (node (node (lf 7526974222789667537028) (lf 3211591) (lf 828747003898052630) (lf 7526974222789667537028)) (node (lf 127555161342116) (lf 1035947770123173978) (lf 127555161342116) (lf 127555161342116)) (node (lf 125908377182341) (lf 1116991671688364084) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 747674506507681800) (lf 1892455) (lf 1892455))) (node (node (lf 14295408787) (lf 3424627) (lf 7453250302382673575962) (lf 14295408787)) (node (lf 1369129474381430828) (lf 7822257242551085383708) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5436448781) (lf 8412697184591615311930) (lf 5436448781) (lf 5436448781)) (node (lf 62129856929871) (lf 855775192826560520) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1279039888305635340) (lf 954857684640038923) (lf 8560226089090658467876) (lf 1279039888305635340)) (node (lf 9076653869361651826838) (lf 819749697698054188) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916739) (lf 125351439925320) (lf 14295916739) (lf 14295916739)) (node (lf 141303956185273) (lf 8559955859918876213260) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 2483101701) (lf 3326241) (lf 7231844334202947633172) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 119852807815179) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 141300197744825) (lf 864790092018352180) (lf 141300197744825) (lf 141300197744825)) (node (lf 12913148743045081579550) (lf 1117012562409291866) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1302667) (lf 3211601) (lf 7674584207470803320854) (lf 1302667)) (node (lf 1417261) (lf 125353386180708) (lf 1417261) (lf 1417261)) (node (lf 98531217821735768226848774) (lf 8043735279319965663286) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608413863) (lf 101165002031112) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 47832446984211) (lf 100064618266635) (lf 6272631663363885400096) (lf 47832446984211)) (node (lf 3691405347) (lf 1008892084880998428) (lf 3691405347) (lf 3691405347)) (node (lf 1695823) (lf 105560633049152) (lf 1695823) (lf 1695823)) (node (lf 7584161873) (lf 882802288551657480) (lf 7584161873) (lf 7584161873))) (node (node (lf 8117288054694580748428) (lf 1116987274648551468) (lf 7674737338654227218470) (lf 8117288054694580748428)) (node (lf 16711688377) (lf 1026915279751938092) (lf 16711688377) (lf 16711688377)) (node (lf 14295916693) (lf 9150548943038434689100) (lf 14295916693) (lf 14295916693)) (node (lf 2105593) (lf 828747003226963980) (lf 2105593) (lf 2105593)))) (node (node (node (lf 188423) (lf 3178801) (lf 8560036929110215540756) (lf 188423)) (node (lf 15369281669) (lf 112159246647372) (lf 15369281669) (lf 15369281669)) (node (lf 5033730115) (lf 918833287144243252) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 136347495825514) (lf 6913040483) (lf 6913040483))) (node (node (lf 936845490254913676) (lf 3440987) (lf 891813891356016662) (lf 936845490254913676)) (node (lf 103915728511117) (lf 136348502524016) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874309) (lf 9150593966940080570422) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642343) (lf 936831191234035720) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1237141) (lf 918820090991050763) (lf 7305676353091263610912) (lf 1237141)) (node (lf 99517816152213) (lf 954848890426392604) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040714443) (lf 981890278997311552) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 909831583300042760) (lf 2023603) (lf 2023603))) (node (node (lf 10805829787) (lf 1026919677798285323) (lf 855785096081817648) (lf 10805829787)) (node (lf 102816351084699) (lf 9150539918246993887276) (lf 102816351084699) (lf 102816351084699)) (node (lf 14430134423) (lf 963886875604074580) (lf 14430134423) (lf 14430134423)) (node (lf 3449251) (lf 828753600296828940) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1269899) (lf 3522875) (lf 7305793440084505690132) (lf 1269899)) (node (lf 15503581351) (lf 116555749425163) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 8486484157588052852788) (lf 1613893) (lf 1613893)) (node (lf 6778806341) (lf 1103489670912180246) (lf 6778806341) (lf 6778806341))) (node (node (lf 12013756563) (lf 3391845) (lf 8560226081394077073430) (lf 12013756563)) (node (lf 7449468967) (lf 810733699665920028) (lf 7449468967) (lf 7449468967)) (node (lf 99740291233317385788735498) (lf 1116994970222919738) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 855771894291628040) (lf 7181262891) (lf 7181262891))) (node (node (lf 102814874558611) (lf 85769020735499) (lf 7453376406470775062560) (lf 102814874558611)) (node (lf 101717107957927) (lf 9150611967044938924060) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085556881) (lf 112157702848584) (lf 123709085556881) (lf 123709085556881)) (node (lf 2040055) (lf 1044949469739221000) (lf 2040055) (lf 2040055))) (node (node (lf 123705863954589) (lf 1008906381149601846) (lf 936856486981271620) (lf 123705863954589)) (node (lf 7084401006900703232156) (lf 9150611975841031946284) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 52232909905995) (lf 1026937270790029396) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326221) (lf 891813890684928012) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 548869) (lf 3293455) (lf 1071957875780075532) (lf 548869)) (node (lf 15100813469) (lf 100064618741814) (lf 108863999950918) (lf 15100813469)) (node (lf 35738356211759) (lf 1116987273641852972) (lf 35738356211759) (lf 35738356211759)) (node (lf 121510733373595) (lf 1117009263874408532) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 9887652997285959254020) (lf 3375425) (lf 7674737328758622568468) (lf 9887652997285959254020)) (node (lf 12416508069) (lf 1008923970718318603) (lf 12416508069) (lf 12416508069)) (node (lf 55531042054213) (lf 1008905279691817012) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778560549) (lf 134702523793446) (lf 6778560549) (lf 6778560549))) (node (node (lf 46732801122323) (lf 3309929) (lf 828750302701420570) (lf 46732801122323)) (node (lf 16040468655) (lf 810733701947621404) (lf 16040468655) (lf 16040468655)) (node (lf 8043708269824413548682) (lf 7896161328929044070458) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 876645) (lf 87967238717448) (lf 876645) (lf 876645))) (node (node (lf 6862900449933387776138) (lf 1116978478555529244) (lf 8560226086891635212320) (lf 6862900449933387776138)) (node (lf 105015642841255) (lf 7084360466799689891884) (lf 105015642841255) (lf 105015642841255)) (node (lf 123159329751184) (lf 1035944469373550664) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023607) (lf 6051198665889813790732) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1597575) (lf 3277083) (lf 7305586274501646270484) (lf 1597575)) (node (lf 6644097059) (lf 105557948629003) (lf 8560226106682844512324) (lf 6644097059)) (node (lf 7084410014100092207262) (lf 837768493851426868) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832738461) (lf 8412724223781565628506) (lf 14832738461) (lf 14832738461))) (node (node (lf 647179) (lf 3408201) (lf 6125039690877872898070) (lf 647179)) (node (lf 58827831877675) (lf 1026943869403299936) (lf 58827831877675) (lf 58827831877675)) (node (lf 8412670172895966150788) (lf 8412580088802280210486) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798918) (lf 891789696731021320) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12147990677) (lf 3375481) (lf 855785094605422618) (lf 12147990677)) (node (lf 12953460911) (lf 9150422815860589019164) (lf 12953460911) (lf 12953460911)) (node (lf 121509793849541) (lf 9150593969139103825978) (lf 121509793849541) (lf 121509793849541)) (node (lf 110620845065368920025317422) (lf 91265773649928) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 103914654638235) (lf 1008900883591462956) (lf 882806693175001126) (lf 103914654638235)) (node (lf 12953526455) (lf 8412553061706957799468) (lf 12953526455) (lf 12953526455)) (node (lf 14698569923) (lf 1117019159478976584) (lf 14698569923) (lf 14698569923)) (node (lf 2007261) (lf 6272568601973985820684) (lf 2007261) (lf 2007261)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 6272631656766815633428) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 9060614216) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115557105825) (lf 981883680853655604) (lf 106115557105825) (lf 106115557105825)) (node (lf 1585320401457250336) (lf 123152819372128) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1695879) (lf 3375445) (lf 7674593214670058078230) (lf 1695879)) (node (lf 26941055082509) (lf 126450951569419) (lf 26941055082509) (lf 26941055082509)) (node (lf 963883583311200390) (lf 9150539923744552026166) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 135805726941351) (lf 81370168852488) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10256777044239291965446) (lf 123154362793995) (lf 7305649331493499338784) (lf 10256777044239291965446)) (node (lf 12550856883) (lf 1116978477548503068) (lf 12550856883) (lf 12550856883)) (node (lf 5302214727) (lf 8265096213702441074752) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 1071953475719790600) (lf 974931) (lf 974931))) (node (node (lf 1302559) (lf 864790093830291508) (lf 1044926379995152422) (lf 1302559)) (node (lf 34638576050203) (lf 7822338316140471222316) (lf 34638576050203) (lf 34638576050203)) (node (lf 1761367) (lf 1008918473831350348) (lf 1761367) (lf 1761367)) (node (lf 17248821441) (lf 6493974566855176880140) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1630343) (lf 3375413) (lf 7305703368091958116372) (lf 1630343)) (node (lf 8412526040113556504708) (lf 963886874261880843) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97322144410151951708749891) (lf 8412670159695316156468) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7181459523) (lf 134701985955848) (lf 7181459523) (lf 7181459523))) (node (node (lf 1812127763) (lf 3244383) (lf 855766398881218582) (lf 1812127763)) (node (lf 846771849111306380) (lf 7822194192156302082076) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12101532526851584983048) (lf 1035927976967716918) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 66527500738633) (lf 765696601867108360) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1515669) (lf 963856091224653852) (lf 882806692772347936) (lf 1515669)) (node (lf 9002839869819446395028) (lf 963856089681149980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62127843434569) (lf 1008911877164236864) (lf 62127843434569) (lf 62127843434569)) (node (lf 2040053) (lf 936856480001851400) (lf 2040053) (lf 2040053))) (node (node (lf 12819095703) (lf 98963160465419) (lf 7305766433879904206896) (lf 12819095703)) (node (lf 855786745484361882) (lf 8265123224305089069100) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1108003719927611542) (lf 8486484175180238897236) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178761) (lf 8560036924712169029644) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548875) (lf 3227925) (lf 891789698342109196) (lf 548875)) (node (lf 12953329809) (lf 864793392365174842) (lf 1044949475108126800) (lf 12953329809)) (node (lf 11732417495893935505438) (lf 8043600170231632674868) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 120960977551514) (lf 9150566962934502342742) (lf 120960977551514) (lf 120960977551514))) (node (node (lf 112710479126669) (lf 3522881) (lf 909808494898135060) (lf 112710479126669)) (node (lf 15637880999) (lf 117657073221718) (lf 15637880999) (lf 15637880999)) (node (lf 97926681115941660810297348) (lf 1026919678201331764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 125909316706469) (lf 1103490773510832196) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 46732801122309) (lf 3285391) (lf 7305649328194964455450) (lf 46732801122309)) (node (lf 12819226791) (lf 8264961085922410414108) (lf 12819226791) (lf 12819226791)) (node (lf 1679437) (lf 954865382698156090) (lf 1679437) (lf 1679437)) (node (lf 925773) (lf 101166075904008) (lf 925773) (lf 925773))) (node (node (lf 8043618172539877081226) (lf 837764092583575559) (lf 7010555471708161441828) (lf 8043618172539877081226)) (node (lf 135802505322663) (lf 810742498443296812) (lf 135802505322663) (lf 135802505322663)) (node (lf 6107603027) (lf 117655261069384) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 828743704692031500) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335443) (lf 3440925) (lf 828747003763834900) (lf 1335443)) (node (lf 12013838499) (lf 105560230330379) (lf 8560226107782356140102) (lf 12013838499)) (node (lf 175926223028256) (lf 7822284277342989189172) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690001999) (lf 8486529214475047567450) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 647215) (lf 3195211) (lf 7305631311597431685142) (lf 647215)) (node (lf 90068884532267569981440010) (lf 123154362925152) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 47833655337027) (lf 1035927976699035702) (lf 47833655337027) (lf 47833655337027)) (node (lf 128108608643271) (lf 1044912086343319560) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14295670933) (lf 3473785) (lf 7305793443383040573466) (lf 14295670933)) (node (lf 12953460881) (lf 8265006121918684200988) (lf 12953460881) (lf 12953460881)) (node (lf 121510062301325) (lf 9150611983537613340730) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911055) (lf 882798990016725000) (lf 16040911055) (lf 16040911055))) (node (node (lf 121506572230797) (lf 94565113888775) (lf 101166210596902) (lf 121506572230797)) (node (lf 16711622839) (lf 7527136367765052981292) (lf 16711622839) (lf 16711622839)) (node (lf 46734814781461) (lf 8265096220299510841420) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248936127) (lf 7305586270103599759372) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 13221601413) (lf 3260711) (lf 7674584206371291693076) (lf 13221601413)) (node (lf 125905692565667) (lf 1008918475777507404) (lf 125905692565667) (lf 125905692565667)) (node (lf 9445602264933595545776) (lf 98963160629300) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123709890896033) (lf 9150621013826612281444) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7600842271574581133446) (lf 3490133) (lf 7674611229068567592982) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 1117019160485757030) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486466157489704943750) (lf 963870383332311094) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394278) (lf 738672804676943880) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12282224791) (lf 774704907143184412) (lf 6494001599448057430048) (lf 12282224791)) (node (lf 12550824083) (lf 918820093407363100) (lf 12550824083) (lf 12550824083)) (node (lf 7449731143) (lf 9150539929242110165056) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 111063023042568) (lf 679987) (lf 679987))) (node (node (lf 6375612447) (lf 954862082686615563) (lf 882806693443436586) (lf 6375612447)) (node (lf 1414162721943142426) (lf 918828889500385324) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 65427317907527) (lf 1026932872743518284) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227907) (lf 7674566187574735667212) (lf 3227907) (lf 3227907)))) (node (node (node (lf 145140366778374) (lf 3522869) (lf 855785094202769428) (lf 145140366778374)) (node (lf 10846928735012479320070) (lf 1008922874092453972) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15235326147) (lf 8265105214304626065460) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 134703730999304) (lf 15369789635) (lf 15369789635))) (node (node (lf 10134659219) (lf 3375457) (lf 8560172038198548529174) (lf 10134659219)) (node (lf 3288719399) (lf 8486276978811053899804) (lf 3288719399) (lf 3288719399)) (node (lf 58829979623499) (lf 1116992771199991862) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257893) (lf 909811792090447880) (lf 15638257893) (lf 15638257893))) (node (node (lf 32437539397651) (lf 1008892087498440732) (lf 1044936279357980704) (lf 32437539397651)) (node (lf 30239992635415) (lf 981870488190664732) (lf 30239992635415) (lf 30239992635415)) (node (lf 62128917192781) (lf 1026926275673751616) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023543) (lf 936857579513495560) (lf 2023543) (lf 2023543))) (node (node (lf 53330676293661) (lf 98963563118603) (lf 7674755358550294872112) (lf 53330676293661)) (node (lf 12685107357) (lf 9150566939844758159404) (lf 12685107357) (lf 12685107357)) (node (lf 1843415) (lf 8412724220483030745172) (lf 1843415) (lf 1843415)) (node (lf 3293449) (lf 828759097855049740) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211543) (lf 1044912086343991308) (lf 77978150488493595035746308)) (node (lf 8265006124671624773776) (lf 981886979388424203) (lf 7453376422963449479230) (lf 8265006124671624773776)) (node (lf 12953575607) (lf 819754095341912116) (lf 12953575607) (lf 12953575607)) (node (lf 14832853205) (lf 1026938369899003990) (lf 14832853205) (lf 14832853205))) (node (node (lf 112711552835717) (lf 3195205) (lf 1044916484390502420) (lf 112711552835717)) (node (lf 15637881009) (lf 1008926169741606923) (lf 15637881009) (lf 15637881009)) (node (lf 125908377247941) (lf 1035926877858742324) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003056068993060733092) (lf 693631310173929480) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10182981059645083369476) (lf 3482023) (lf 6494019610548032061466) (lf 10182981059645083369476)) (node (lf 35737416622125) (lf 819740901605031964) (lf 35737416622125) (lf 35737416622125)) (node (lf 5167996941) (lf 963872581952913466) (lf 5167996941) (lf 5167996941)) (node (lf 630829) (lf 765703198936973320) (lf 630829) (lf 630829))) (node (node (lf 15944730714125) (lf 94562832187403) (lf 101166076379172) (lf 15944730714125)) (node (lf 9076653869361651925158) (lf 8264961094718503436332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839151171) (lf 123152819290184) (lf 5839151171) (lf 5839151171)) (node (lf 25233924200) (lf 7453151215494289850380) (lf 25233924200) (lf 25233924200)))) (node (node (node (lf 1089541) (lf 3211553) (lf 8559982885914686996500) (lf 1089541)) (node (lf 15235080355) (lf 1116998268757737479) (lf 8560226109981379395658) (lf 15235080355)) (node (lf 106115691421857) (lf 8412580087702768582708) (lf 106115691421857) (lf 106115691421857)) (node (lf 12913153249393756520478) (lf 1035947768579670106) (lf 12913153249393756520478) (lf 12913153249393756520478))) (node (node (lf 1302673) (lf 3457357) (lf 6272631657866327261206) (lf 1302673)) (node (lf 783720904639398026) (lf 125351439925259) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 56630687899719) (lf 8412634131997808754742) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777063) (lf 738671705165299720) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 117110136283269) (lf 3219847) (lf 891797394923503642) (lf 117110136283269)) (node (lf 3959857203) (lf 864776897878818844) (lf 3959857203) (lf 3959857203)) (node (lf 990906280989769868) (lf 1116994970223247418) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129856913489) (lf 1044928579017981960) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 103914386137229) (lf 94567060602924) (lf 7305793449980110340134) (lf 103914386137229)) (node (lf 1515701) (lf 864785693971841068) (lf 1515701) (lf 1515701)) (node (lf 1531270608053633044) (lf 9150539935839179931724) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17181884606) (lf 8559964867118130970636) (lf 17181884606) (lf 17181884606)))) (node (node (node (lf 882795696851353733) (lf 3195179) (lf 7231871355800711905300) (lf 882795696851353733)) (node (lf 15369347237) (lf 1026932874555457612) (lf 15369347237) (lf 15369347237)) (node (lf 9445602263833815416992) (lf 8265060178308352278580) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345375905) (lf 126451354255462) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 11879587985) (lf 3490135) (lf 8560081966206000955414) (lf 11879587985)) (node (lf 95119232770189) (lf 136348502524010) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874311) (lf 8412724203990356328502) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454243941) (lf 882787994900283400) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 118209782210711) (lf 85770967253020) (lf 7674593220167616217120) (lf 118209782210711)) (node (lf 169328347856916) (lf 8412670146501176623132) (lf 169328347856916) (lf 169328347856916)) (node (lf 14027448519) (lf 963875880890449984) (lf 14027448519) (lf 14027448519)) (node (lf 2007219) (lf 130854232637448) (lf 2007219) (lf 2007219))) (node (node (lf 4228112407) (lf 981883680853491723) (lf 7453376411968333201450) (lf 4228112407)) (node (lf 105015911276715) (lf 8486457131592242069548) (lf 105015911276715) (lf 105015911276715)) (node (lf 12618104422856248672326) (lf 1117004865827848268) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3318163) (lf 6125057699778824273932) (lf 3318163) (lf 3318163)))) (node (node (node (lf 352267) (lf 3391803) (lf 1044936278552674324) (lf 352267)) (node (lf 12282290339) (lf 116557561544788) (lf 12282290339) (lf 12282290339)) (node (lf 14161633475) (lf 9150548929844295155764) (lf 14161633475) (lf 14161633475)) (node (lf 1035953273856082082) (lf 1103490769752735756) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 10403111059) (lf 3514795) (lf 8560181045397803286550) (lf 10403111059)) (node (lf 4228243499) (lf 6715425576528734748700) (lf 4228243499) (lf 4228243499)) (node (lf 99739700883462732043010058) (lf 9150449853951027707962) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960491) (lf 765699900402040840) (lf 7449960491) (lf 7449960491))) (node (node (lf 85232590831888008332066826) (lf 1026906483658555403) (lf 7674728328156437577760) (lf 85232590831888008332066826)) (node (lf 11437512784544503578646) (lf 8486529180390187106332) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12396716473473078771788) (lf 1116998268758081600) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7986798679) (lf 111056983244808) (lf 7986798679) (lf 7986798679))) (node (node (lf 1297089473536073758) (lf 954863182198259723) (lf 104465953439806) (lf 1297089473536073758)) (node (lf 12685058221) (lf 8486529189186280128556) (lf 12685058221) (lf 12685058221)) (node (lf 2040033) (lf 9150593983432754987092) (lf 2040033) (lf 2040033)) (node (lf 3244301) (lf 792710506539778060) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3326231) (lf 6124994653782087483412) (lf 1335429)) (node (lf 3422855203) (lf 102262098051079) (lf 891820484667686980) (lf 3422855203)) (node (lf 12819325103) (lf 8043618184630142189620) (lf 12819325103) (lf 12819325103)) (node (lf 15101305037) (lf 1035945569556414550) (lf 15101305037) (lf 15101305037))) (node (node (lf 7527046280383705464964) (lf 3227975) (lf 7231817313704694988822) (lf 7527046280383705464964)) (node (lf 127555698213028) (lf 119853881704459) (lf 127555698213028) (lf 127555698213028)) (node (lf 1026937276964839618) (lf 8412553067204515938358) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61029942616135) (lf 765688905285599240) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 99516339626131) (lf 3473779) (lf 7674611231267590848538) (lf 99516339626131)) (node (lf 1369155862660497452) (lf 8043618171436002656284) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 12248998395249496195084) (lf 981886980865081402) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129856897103) (lf 882796790993436680) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1279038238836817932) (lf 954857688331354156) (lf 828755801064947750) (lf 1279038238836817932)) (node (lf 9076653868811560468630) (lf 9150404810258172526636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916691) (lf 125351842578504) (lf 14295916691) (lf 14295916691)) (node (lf 16712016057) (lf 8781316788803793485836) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 7305631310497920057364) (lf 4630585349)) (node (lf 1351717) (lf 125353386082376) (lf 1351717) (lf 1351717)) (node (lf 106115691323553) (lf 9150449850652492824628) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 8486529217773582450784) (lf 1843297) (lf 1843297))) (node (node (lf 1433739) (lf 3244369) (lf 738672808569372694) (lf 1433739)) (node (lf 26941055131685) (lf 125351842578443) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217821735768159698950) (lf 8265096208204882935862) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 882786895388639240) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 47832447049751) (lf 105562176487435) (lf 6493992592248802672672) (lf 47832447049751)) (node (lf 12282405043) (lf 1026906483658915868) (lf 12282405043) (lf 12282405043)) (node (lf 5436465227) (lf 8265060184905422045248) (lf 5436465227) (lf 5436465227)) (node (lf 7584161841) (lf 891809487940616200) (lf 7584161841) (lf 7584161841))) (node (node (lf 8117414157133615939732) (lf 1116987273641295883) (lf 891803991993270310) (lf 8117414157133615939732)) (node (lf 16711688377) (lf 1035922479140896812) (lf 16711688377) (lf 16711688377)) (node (lf 14832804037) (lf 8412697194487219961932) (lf 14832804037) (lf 14832804037)) (node (lf 2105569) (lf 7231817308207136849932) (lf 2105569) (lf 2105569)))) (node (node (node (lf 319495) (lf 3211569) (lf 6494019607249497178132) (lf 319495)) (node (lf 99517413499013) (lf 112157702848523) (lf 99517413499013) (lf 99517413499013)) (node (lf 6644342851) (lf 918833287546896436) (lf 6644342851) (lf 6644342851)) (node (lf 7181475939) (lf 134699569741832) (lf 7181475939) (lf 7181475939))) (node (node (lf 1204243) (lf 3490139) (lf 909828289865531414) (lf 1204243)) (node (lf 103915460010125) (lf 136347495825419) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535120437257) (lf 8486529194683838267446) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243913) (lf 82469680496648) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1319063) (lf 954848888546885639) (lf 8560054950105794822176) (lf 1319063)) (node (lf 103916265447573) (lf 9150539909450900865052) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040714439) (lf 981890279399964736) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 936853181466918920) (lf 1859795) (lf 1859795))) (node (node (lf 10805829783) (lf 1026919680415924276) (lf 882806693846089776) (lf 10805829783)) (node (lf 855787295844221098) (lf 8265105209906579554348) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16577650887) (lf 963886876006727764) (lf 16577650887) (lf 16577650887)) (node (lf 3482023) (lf 7231871351402665394188) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1400971) (lf 3162431) (lf 7674728321559367811092) (lf 1400971)) (node (lf 15503646887) (lf 1117009263874179083) (lf 15503646887) (lf 15503646887)) (node (lf 42336097181763) (lf 981883681927544884) (lf 42336097181763) (lf 42336097181763)) (node (lf 6778806309) (lf 1103490770692259866) (lf 6778806309) (lf 6778806309))) (node (node (lf 14161240211) (lf 3457381) (lf 1044917583902130198) (lf 14161240211)) (node (lf 7449600047) (lf 7822230220953321111580) (lf 7449600047) (lf 7449600047)) (node (lf 113813212455107) (lf 8265060181606887161914) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076604459) (lf 882793492458504200) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 120407060603027) (lf 85771235967004) (lf 7674737335355692335136) (lf 120407060603027)) (node (lf 105015777091751) (lf 1035913683719208988) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159329751244) (lf 1117004865827602504) (lf 123159329751244) (lf 123159329751244)) (node (lf 16712130791) (lf 127550328913928) (lf 16712130791) (lf 16712130791))) (node (node (lf 15100813471) (lf 1008906378532012043) (lf 107764488323140) (lf 15100813471)) (node (lf 1564735) (lf 1035922479409578028) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 9150611997831264501844) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 909828289194442764) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p38565 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e9e02d8068a74b1f9c9bc531ba63602c29d1c2f525e54e8606d939ca73f143c2c248af926e22ba9cec07f0602033a285c0810a1501b602d80b10ffe24d43f3806d000a4bda003c05b000d4c76058931d0285001e00384b88a1b0204286539b80ca0c0c067539989be15ca9cac1d300ea4e529cbc37126054e56073837126794e169c2850ca72700e40455391a67e21629c7c5470fa14e2e29f805b08c24e2a9c6c05b2717136425d53898a9a1a8c3e85387917615d29c2c027019d001e003806a90132024058538380b6050a27ec6ff09f949963209264a7034cfc45f47d189b6016c3e8537f8ffe02c297bd2f704e1246e49c891b0ea11fee04387fb10a14df63298586a6ef016c9bb537ba67e2182037d31100dd4de602d806ea6ef00f4034537585de4c0a9b9c05b26254d2e02d934aa6e310ac190536f8c8215e2981c05b265223ac428826f00220014981532980b61fbc40e9328a6374c6c139530581624c140fb536d90322092985c01701624c2c3e6485b91d6216a9b5c0cd0b0d22664928898914b2214452489f913e02c2400c80101614996058857924ca1ffa9b4d35908614d9e9a081f0a6cb016c043806b26c74cfc3fb536181ce05029afc5950c52180a155c077055521de49c8876a6bb016c0e581f10282206441c535b918a22143fe47fb91d61fea999c07b01a60b6c99953599256222a3ebc7d711894d5e47587d4922b02c448a806a8fc31f8446753558b12191246dc93911b54b1e40c885890eb4b1c43a492b925a24aa403c8070161232649c88c8a6a70cdc1ab5351875a0e5a3f2c42d0fca21d29a7d2d906a94d3619b8354a697138401f806ca69321bc448893324914d1e437889112661e52406c80d126e1fa29a2c337079621d449d89270f254d0e2ac80cea6770cdc99d4857855a02c4985885690ab24d442a484d924a21329a0c839267f24943f5533580be4cd299ec05d01624c740a4533b86aa4afc1e55339927621d299bd2d90f25217e42b885f063d4cd601d8068a5b74b6c3c947f5926e1fd2978d2f1063d4cce026809aa66324dc42b531ba6362132996c20d08ad4c5e02f932c913f1ffc49a87f290930b1c18f47db914a1f5e05887db10111f2e42488510f961f5c3f388a3262d200e40180b08fa302c43ff88030f961f443f3889f262f4c5c036532f924a227a996c22304e14cae23085d1097d4ca6034800302814c9e043831d264b1fd442fc93710bd4c8e04093218aaa033a98fd31d01614c6698c80b09033249440c531d90324c6e4928802a6332014940814090cb1f5c4325317800e12ea40ac93510294c5602e803d262701a4988c0b1122b24543f34827921e209a97fd2ff10914c3e0e88140a61b24d44244823926e208a44dc93511354c2e49b88009167209c48788b2a61320d40f95307909224d441a5305922a20d20c5c07d0315206e40d890f109d4c0e0a080692603205497fc9350fcd4bf641b92fb926e203297ac07f25e94be63eb8850921324e448452f790a202c43eb8806a5eb0c2c15c418f80fa063a979c22304dd063e07b818ea5e302c442e8915926a1ffa3efc7df12294bbe3828c06a5db01f40c748738ae21ba494f47e38fc621ca95fd2bf10e94bae11a82370ec94ba62d992e7919e1e543f0c7e112614b960a9839aa5c7023c29d52e18ee21b843c852df82e2066a96ec8cf066e1f844368356a5674acc43a52db86ae4b664948869927221a296bc9290f294b463b692d08fbb24ac3ee888b08594b562c685b2a5a71ddc25b85d6a5a30cfc1b252cf8e9e0d5a966c2310069221e0f786448fcb1f9444352cb919616ca964c8f50fc2223421752c78fca221c21752c5885e0ddc4438871927621c2961c8c9127223c2960c1ef085d4aee1f592ba90d721ac21787dd11154afe49d8866a5770edc95d52bd866a0d5a95dc76b068204bc1b2491d923a1d4295cc82f119724b446548d991b224ec41552b78efa1ed295ac93b11b14ace49d8926a563175c46388d39276234a957c6770ec94ab641792ab925a21aa33bc02f006219da954c23b061a0ada953c3f50f594a9618582b4a5470c2415b52a18c46125c299529f8f22190c2c4c92b125a23ca2bfc57f01761622349c7690d254a763de87a0a53716342d85299803a00c42505297845e08b41f2529587c20f9403f822d06160ada16ac22d05aa0ad2949c41507c1195e2388656a52302042ad84710a194a3e3b683b307e20d8a946c31f109224d442e528b87da0f9243fc93510fd4a263e0928787e61eb2942c06709921e24263528391424a06487881aa4ff132493ec6af0d721d9293dc3eb06820d8a93cc0c1018e00d2118c22f04621d9293bc0670ab6131a93acc0707da34da939c61f0a6d49c629f857691c724d4471526f8c3e14ea936c0b50186085a935cbb907da33da934c0c9042d499e06b8330a4cb24d445d46578102156c283464f8cae193c3d652638eda096c34d52618aae497e03384690991497613282510069496e3aa92598c4e0fec3d652578c4e1eb292ac30d0571494e11982b491fb24e447e52518eaa493e30f87aca49b1b2491f524b8ee61e52924c7750f29491e2ce859f006949163ca874906a9490e921870b04b63262921c25704b62e3a920c33b08020f2291fc23306120a0a91ec6290b2a18026e5c56d0ae2372a91dc4b709c9) (ReplayFast.packedGroup 6 0x1434235926ea8ab118426d9446a8a720543f954518332021a206c2f108561032a27c2f10856201c441840ca89b1454022889ea89718840e25449807e1354a23c4bb288b4eb40355443860e51062ac8732a87f168430553fb83c603dc0c353a38e6e1a7c3935345810e4fec0f9490588560734034466383ae0dc40a04117a68a0bd4111805b00ee00ec99a80e10fce1fa43e4930d10aa4bec9d19317055e1de41b783710cc64cec1e5811710f21644482543d8b421854305543b808a146c0455439830e062c07f860a90bf0afc10e885e90a3214413841b383661eb2a1bc03d00d550cea198924a86b1afc3628764a8671c3c2b9543185ba1eb2a17c6250f5950b61828330a8571e1c3d9542988ea11cc3b2542787f20d8a97fd2ff04e15096329857ea8470dc407093a310360502225d37f0941111e22584470f5950862ab84c89ef30a5c7bc541f8c5207caa0ec21b26ee4bfc137541b8eb21e82a0cc33f06c5505e2a188f6a82b018c0f380ce888b11143d654138f0a50463df87b6a81f00e426f851b281b01ac9b18088a8170c1c1985409857a0cc2984c81526114ede03193b6a80f03342c054058bf605e2a01c6230f59500606982db06614c6e10e82ad263609129ffc45b09714d9e0f3806326cd4ff60f9808927f71fd441b53f9a6fe1292233c46711254fde40787f6a7bf163c9ef53f5a70215ca9f9d34103e54fc628d8088a7df0db421353ed80724e9a9f5c557098d4fa62ab8580a7cf0b7c3d6443d887a1eb29f2c2ef0d421ce49468270a7c717440a453e191ee4c229c3c8f7270d4f7e43e8750a7bb064409c536d82864db40bb53cba796109a3e9c11310221f4a9edc2bd013d4f661e18426a7af0f0c0ba53d58462099a9e9d33f00d54f462af925ea79f1a4415053cd8fb2219a9e5c3130f654f262af80ce90bf0bb442f82aca78f22ec2b953c58366026a9e1c04727831c3412253b98d2212929d9c815261d4e561e18429084d4e4e99387f6a71f4cfc9bc538d8392064c01d8068a71311a42525383a6024e9a9bfc46f08da1d929bac1d511ed4dc69d39301261d4dbe3df93658f0a1eca9a2c2ed007a0afc10e82ad26572164993d33f274d4c6e4218858a62b010c1639314873b17842634395872a1d741ce531580e64c9a3fdc0730ff5227e039889ea5ef017c97b527f80be4c6a49dc775268924e6033927e926f01e49c7493585de4e223edc5470fb51f2e03087ca925b072c98a49258a864dba491c2f126e113f603c84fc92430bec9ca491f8a924caa48ec07326c924660e593b8922f019c9d9491383964e0a488c1cb26e9243e2a0938c921701cc9c9406b80b601aa0bac07502e909be02f826e811701cc04542ad80ee0ab20bbc07502ed05e603a81788977018425d408780e6021a27cc07909f112e603084b8897f018425f44bd80c212f213ac05f04e909ce02f8272829301740a4414380ba050a0a2c05d0289051e02e8146828301740a044f780f213da27dc07909f502260398088855f01dc1574905925a247246ac92d11a920b649c882c8f9f24943e74903924a2412421c9251085203e492880e91ef24d49bf47c9926a1f22456c9351215224649a88ac911f2244447487d912221f2437c89110dd20ce448883291eb23dc47a48df91ee237a46bc8f711ad233e47b88ce915723dc455483191ee20c2233c91708cd240648b8902916f245c45b48a9922e22a247fc91711fd1f6649d87d88aa724ec2a948ed92762402442c885122523ae44288ec918b2214462466b91d619aa483c8eb122123ee4758906908f23ac42348e9921e23a241dc90f10751f3649b87cc912f24dc44b4841926e21023a8c9230ea122e649087509127247c3a847d992321d42335c8fb0cd5154e45c855288cf224c23340178fb2005a3eac7d5002d1f4e3e980168f9f1f3c00b47cd8f9a005a3e4c7c9002d01a602d8068a747017c9d1530f81ce017498753bf83924efa9d5c55727554aa603f92a8a54701fc95152a580fe4a9294ec76725390b5603f82d48a0f020428340a180f6028204fc07b013d1a563b4869486cf1db41b343698eda0da2926c0652499142604085088507019414142bb80fe0aea15ac07f05690ade03f82b6857301fc15c525380fe494a264c067099105660318158813b01ec04e409b80f6026a34dc7690d351a5e3b486968d331da434c45c58ed617121b2c76d06c90dae3b6836a86c71db41b147a18ece1e820c4c07d0311061e03e8186831b01f40c644cb80ce132a266c0670999131e03384c6a4f71db493d527788e249da91fc065247d4d9e189934280d34d9c03453bf80ea038c0c981748fd714b42c141bd8fd62494430831d0e220c820ddc1bd0f5606ea9dec3f705c14d86178842b06391ffe0e9805f06e24d82058c0b10a8619043ff8935106a22ec0fb831b0aed133e03384cea77703642c1488391d6220a22ac7a30f56113a226c4550f4a113245ac88511694bce3f98821926a20823fdc2ef25e60b043fd535780e60b1c021808690a3005c9ab8850a77303840a044a78062129a9dbc1df019d4ed60a58100a4ab01fc92a427180be09c2058c5430161201640280b0a767036c2ab80ce913f227c0454811921e20429d8c73b0ae94ebe1b89318a75b226c3f347db80b601e43ed938a913b208c44e53ab80ca1af426653a98006)) (q (ReplayFast.packedGroup 6 0x1e42ac9c78d0ec94a1e3e39286aaef054c3c691d4a9ef1d1c3a49592a98f188432c54b1874a53da97fc787082e561a8eac5a10c1653342f351d383c254628cbc3bd13812b5634a869300aa531a552c34502460da254cc3fb01320b92253c01d094d29be78d91a709aa46a2535d19f23561bfc8d94a058efe27063e287a0935712dc90249a393461ab24d2c07b00fe098417349a380f601fc194825305c52646129836a931b4bfc03546ad93221ab42fb898d13451ab64c686ad13472b544e0494f87e20d8a356c6ad129e17c45454999935614d24a7c70b0be2268a356c6ad129d25ce040807d0c36183a356c3f50b8e0eec3e28767018202fc03d802d005200ac03e82050376070409381290c360d442d5877d0f661d943d086ad0e65259602293f0929f1df42fa83bb23a601f44a7896514de55dc535494f877628148e9894f0f8a1e8419d808100f616344d28aa512e62a640b889990f6e0ffc4d583cb0a6a21e423e94b0954b18a455249ab818202cc2c349a580f6400c03f91d505820b148f28293232d253e03e89ab129e2694abbc1710c5244b28e9d1d328be568c4cc945f818202cc040807b2aed474e30c95a30c32266252dc21308ad26ee45c88cf0b61267e313853693331c5c52d498d93760eec4c695a5133e0cec3ba8998a05f40ec81781951f1d26d630a959c9333020403f87951252567c4cc945f123626d437c86fb23a5517e040807d0b16163ca2f89a4ab4b56944c655a7925221a49a955a5ab4a01ec03e95a7129e0fd409481c2ab4f562c4d28171249224a446d85f30bda26ac9af89a2ab4b188cad1d59f133156869a38356ab3f1c244da559b87ea01ec03e959aa6934d241ab518f8e56241c4034ff1858a0afc7f84fd99fb20b048c7559d810201f4307559b8c4208340e055998daa1a5252dc70b14b5565e2c785b2ab17020403e86172b15565643688cf25a9564e2d9959186ae563e43788d0ab1b01ec03f82e4ab17166c308558980f601fc1734ae195b61c1457055878f821edaac2c6ad0ec955f61fb957c95ab1c445704aa58e222a924ddc9bb0e222b52a2ac54728a9560e3c287b6940b28144c655818e0a1c3c52d46138b42184aabfc9bb15aa1c444da49bb8e0a1c2c4dd4ac195821c343838ad495832ae43828ac0aafb094c173557b87fe1edaabcc77506ee1e543f18932a9571db4a554a058e162812abbc5870a6d55d601c806b2ae74d8c485557180f601f43108207038155be3f085b2a9cb0fcca724a238f56115a4c8c9910e22288aab6d301028155ae027809e859b21a4166835aaad308e411d8764aacf18a446d88f10c89559603b82ed100d558ea6583fb0139558602f821b0f91557e073931caabb1424286861929b1556e03c854911ed556617d81db1005555e095836aaaab034c169809eaaa70794aa8c3db030d553e06b954d83c2033aaa5c55f099955262ab8582aa8f0c04167822d056955168b491e123e60784182843f084d550e37386e31b49550636e86e10db2367aa4ec5a1293954fe02a93f8aa7b144c2888f92aa771f7c4975539a90a4922a9bd445097154d62af87b2aa6703640688f98aa63150426c9445097954be23a87b30d7e1322a96c6ff10bd54ae01c8513011154a62ff84f6a89b0b04a2655278d920a0aa92c7c30f59548e0e880e702e954861828426aa3f4e042ba551d911e2382a8dc6ff0e51546603f830b019d545e07080e71f05545607e92ecaa271f343f45511911210baa87c03b274d4c7602e931ca7234e44155550d8582542e11182aaaa13015401a55078f7e1ecaa82c6732a071e2c3b25501865a0fcc04882e4a9ff0bb410e82bf055953f60459325063d53ee2f094f983c603dc0ac54cd8ab6533298fc1cb263e051aa7bc33f07f20d92a7ac1e507b60c2c21354f387b64a92a78c5e9094153be069809ea9db4aac44554eb8c4e02640e254e98b061962a73c1e90c8953961948456a9c7049c1b254e184a60d8aa6fc12f076a0d92a6ec7c50f59536e30e87aca9b3168430654d781e2061aa6ac58d033e4ae42d954d3905a23c2a68c47d0b61533e06a8584a99b11c426444a981320ba224fc49f004212a2a65c0d5013d53260278529298f11ac25054c58ec21a62a61c34107c953062cd85c4a97f09841b454bd876a0daaa5dc181038552e60a994b78f1a179aa5ac78d073152ce1f8825b06d552c646585b0a95f1d7c34a869300aa11b425054ad849a00d2a55c3f10f5952a619f8366a94f125c34c54a590f24aac9a954a38f1a054c1cc54a18c365272a4fc8f10c8552760c0860ca93719c401a52cb80ea01e4a35858f25962372a4cc8f111e6232449585b30e8e1e52a4bd49106ad525609985c4a92719c43378034a9231d243ca548f8b6616c4081847d038a14ec0f485630c9152362cd860aa9171d6c30554898ed21eb2a43c3ed0f5952169ac842e8417082c0fe80cea90704d41b4548186261cca565c10d033d2b1e5658705158d51fe1ff842ea8fb4ce4415547b866e0f3aa3cc22d056d51de194844ea8eb01d4039947383de0672a38d35f11ba51be4958794a8db1574399546b8b1e1812a34c7850f75228e02f88a3265e4be4a33c803001a09c2a32c0790a9623daa31c07b01a2033aa30c7ab0a65517e30c8610a8bb11a4263545b8d52224e4808892a8b3013c04e54578a16) (q (ReplayFast.packedGroup 6 0x136c84b8ec709b250c476384d509b239e281ac6ef094939e673c90932102194c32586512082591428785212c86423c81a854708c258a42fd860b09ee16ec4589181267e4ddc8285645818e02d42c156438a1e14b47cd8a33832a28ca232c0651d720bbc14b8eba844b089c11287d888c71a9417e8803265e12fc009846508c64cf41b9836f2c831e443ec8926ac7f05a475a563d8fc21e42b1dc68b2c732a9c3838aaaac6f161c76251bf8c7e46fab1ac4d31ecd58ce3368694915722ac49854e785f64e5a8dfd4e702ce46fab05c587212957ee434835aa9cf04f4a18d5f32125413e14a904ea7ef0a5c8354e79804e00643b58769094a39e29dcd205263f13548fe51bf827a57cc9065181804e00649dc5137801e12fa885c1b70135252e0618023003206acade83eb027104f6033813d240e04f4033806321ea04f40b3806712964222807d327116128ce01c93930111252e5198a3f0ad604f44a585f90b5a05a426f80c3016a019c0118019007603848c0921f0b7616fc830900f221606440c9809d226e14a43058188a217019403391bf0076044c40887ed266941860cc93f69f833f0488581971f993f060cc81931f8129ee40a81409467171c4a584df027a15940338063004e00640b385ed1466129453d4a339466171c26f806700c629eeb0790e902d200ec0708a7b22e928ce2e384e300ce018c51990f7211605a401d80e114f6460a519c5c700ce01940318169146643148aa90590076038453dd38312252976298943094671a44033806321ea19e42e380671466297415e8a7b00ce1f9c3f488151082050c001801101c209148264a5d80ce29743f38a7ba6ee543c8264a5d80ce016401288150286051c00580e101ce0dc447b903320f20bd4a799060946705a403381cb2301281e1b882fb263d252e09e87d380ce3dc22c8c0990a7504f62b28571147e135c26c84d115ba1e5c49489271262232443888f5027a29ec94d85b90b62191408187470e9e164c2c881e904821f4c0318ede8fa7252c0e5931d0286207c45284bf07760eb45198a0704da57ea120c06302d504f6b0594e70ad615c452e85ad2c1628fc56e84d109b2018c2f68169151a3da424b83bb076e0a5c1d68a3313da281c09e8ed3066a55e42158ecc827b15c451f83ad140e0eec51984af15ba135c3cb8933111e24a443484d900ca04f477a8371085d04f62b8894b00b22af41dd83b7075a28cc4f68a0703de0cd409e835706aa011c12087d2ac63086caf6562f957a1c544db562d88c213dab15c1d12abd58a606180230312574497656278b1e16c446392b52672180c0c993bf03e2100c1e4562590d20d52ad3d5a70f2d58467718eb51d2606547594ee3ac223a640cb8ee2ac2306640c98e96a9cf13642688f4b0b821b542b88a3f15ba1e5c49888f500c6539c0b553f781124fdc08955f780e601e44a08ea30a523d3a520d31d0bda251251fca412c321e7c51f85f500ce009c00c96111e9a57dcb065611804e006426c84d12c21588eb068f4c946728b42b88a32947f58643798a3eac43019c7a684d71ea9587e0338ec909ae3b02961d2c30b71511e00a8005288d587603380631dc2135c76c561b80ce3c2426b8f00ac330f0494ec77d2539585e0f4816aac130fbcb045615807e01ac24688970fd1584e2c692d2ac2357dc7a5560f80ce583c26c84df20f9583e0338ec109a23afa51fca3f0e1a291ab06c4d909be47e24e0c78107562702b05c0672c1648c42718f70ac17136426b8f7ea8934ddc3f3826d11ed48e622d9448a46709d440d8148a39348cc8e391bf0d3e4722919d23924621a8491952398d461a9491c54eb87f653aab04c61b030206fab03c86906ad58161ab92ab11e52036089880d274d580e30d87acac030194031841d068e0e7aaffc2612bfb53141b14a418bea0f0452055fb880e0dd2afcc06700ca57d633686d09483031c3be80b5004e006494e95f50b0e2904afbc6f3094929067a88067240a031c06291fd09aa1bc452086a50e664842afac0c7016a01942c391ac91df190c46988eeabe7031c05a8586abe3031c01385230c0e141a003c7ed11421364003440d839a1032af7d301028d57b617792f68f971f2c13852c583a2074c96255eb8ebe1d8c11e55e985760adcaf3c34727e30fb41f052f383aa065c2ff93f125e6575aaf2c61b0389578e17e8270abc315cc9e9d3d3117d577e93c84c8abbb157c26455db8a5257662358506abaf038c0cb8176abab1e1c3da55d38136027cae8c3ef24ad573e2ff8178ab9b01dc03a8f3507b63bc2ae5c05d03b2201a23cc4790ec9572611982b6ab8f03ec2f28158ab8b075c0a455c38c321404a1f55c183a2039c0c9936cab7f52143cb55bd8356535aaddc709197556e66ea87171805085610a857d0cb1374e3848dd2ab6f1c246da55b587f60704a2580f125d956ce3848b4e951f17bc54755af9ba61c4c72655ad8aba11e42844a8f8f7e1dc43b987750ede333c5468a8f1c3e56b470687b70f66108c212872f019e388430a87730e1236ec2be82110cb156b63b887731c3e1dd466795af084610945478a8d0f7e1dbc3d9872f2b5956c610594c6ab5756ac43d55af8ede5042ad6c0cf1c421c246dd857d1c4217ec3858be30122515c93955ab91be180aad4c8d9033956961f487acab471e0c3d9559f8ee2) (ReplayFast.packedGroup 6 0x143c80d81d9052e1744032805900e6407429082952042414c824901f26ee5124af75021807201cc03280591d224e9c82287e9058e1fd4045501f80b241a4824891f275a4dda80ed04f20d5406e28780631d6240a426d852d0ca640ac7c0901b039e407414b9020a03b018c758803909b640ac032901f00b24f7414a901c88931ebc0588a6d00c611242e895f3205111263d78a6d01621534123806500c6413426d90852be640a482d81d908923e64294908d052e41ac872c07900b23a42224d5f30a1e413c9fb444588921112827c03900ca416c02c93dd209d421606380b52c15413606380b52c6d1ebe53680b10a9a091c03184d909ae3ac476485d10f5e410682084648faf1f5c2bb504180e601e474985291d85119623280631d62076402c965110111ebe320963e8163091c53680670f5e439484380b10c8205a481f40b180ce3b04271908b2c521e7c031902703b2150c032905900b202c4aed8803267e213482086f50d3a0a54138821b2099410634896168163019c76084e3211658a42a18063204e009c00c8169207e02c425190410d22251c496904c8163019c03190271d8258a40ec80590a1e18640588f950a524214305955b0b361f9c8c09617a6ee4132058c06700c6409c760962903b2150c02c80730072227c0589616ac530194033905905de585e14b9066abb7031c033807300f23e54aed9084a1cb059c12350df854e490254ec7e10f2d2a0603380630ebe1d642f347af848e29b4af981670c96019c55586510f5a194c0138019207e1ebc763494b87de06223d7c0671d82018c81381d90c7e030c28785210a5a42147ca80790a9200e451990330f5e50e40c893fc8f5f019c031902700ca416406280b500b20f0c1f483ed07a60cc483c906706e2513a123caab018e02d40338027003258a412387af0942143c2968a8120e63ff42c380671e9a194c32891690f5a252c51991289503091c01380190f5e12842909629155629b40318a9d1d7a3b547a785d12be619443d6894b0bde3ba430785ff15012a7653682470f5e031c05a806309b62a7487285d12cae161a54ed61709b6091c01380190f5e128429084a52c522aac53680632be61944b2b87ad096e17444a590df213a183c2ff86ef1539595e23e85ef0bee29948408a90ac2f091c06380b500c6161c329816a8f5f091c06380b50b821ebc9be903a8f5f018cb0b424780ce091c2e08ebd20e6136483a424794da01940318059048e15343d790751ea243848d684db03b21744907918102ca46548b5803d274e1f9c44d8815028e244c0058013289212fa3d7ca6d048e58a426c84d72c423af40b28efb0c821ebcb2ac7bf0cb11ebe0b28efb00c63b542e881d9004e0064250850f2bee153455587af0f5a252c77480e70286594e40f965191d618ea3d7c0631daa019478d80590f362acc2318a071eae1ebc7a4424794da019c839920502ca45a432080671e9a091c8b45629955629b4033802700321e8c2df84a10c3e14ac30c85272c52594cb289073240a480c89485ff02ca2a543209168aca7009c00c85bf09421e8c55586192c52149c295861f1ea23af47a78ee90bfe059454a86411df5594601380190b7e12843d18aab0c3258a429386270a561eac536806700c6008c26c84db20ea4384905912b241e04e42e885ff23020d8c54087630eba179ab27c7e10b6159360f78648a753153402c81d90ba22514748c2ef11ee4c743f393a89d1f3a4426f8e8eac9719042e88a84ac93088c97b531785ea4c5a51ccadd063628e2b23c2c72726242ab21c61f094158ee776963987da061aa18c2c725e14f76177821b058e4f72885c0b50032442a9eec89f011612d43fb9347909a09c278bc06505de0bb478b4e79818a009415e82b51cf23a6c15f8e9ea3d71dd48dfd337257939e616082c71e152aae01380190ed61da42524a6d94da39e40b38f52954f06041a383e094db39e453684d500ce2aaa536ca6d154e39e2123c0270032129433c806700ca018c01184d909c6437490491a9039646048c9803d04364ddc3f487ed108220ec12381f306a64f72847d34726a540d68ba84d922ed2a9e553816702ca45b2553c067154e2aae0b39206954f1364553864b0ca217cc5555003852e47aa555caab02ce47fa555c0270032129425087690a1e14b43d68167129644b45199002954f059c9064a6da37e28fc559908f154e2aa425b86e10ee22a143c8892911922aac26a85ed14d92aae73c8167237e28fc5598aa715521b843b88791125223248478e792be63d442688f4b0b8229b62dc8a6c954f39e48df908f154e1bbcb1c4aa7954e28fc559816728623d52553c0c7016a136426d8aa702ce161c9074aa7804e006455385c120692a9e26c80c7016a019c2c381672771197e23e86d50ed624a449788a92c7613ac3b28333155e2aac48d856d0cbe293c24b8aa6a10342043cb508fac8639e484780c7016a019c0b3960d0b0e4ee2b21ce7900ce059c7a654318dd22aba847d1bf1cf2423c2e08a3f004e0064252894700ce0194031805902ce17e40b28f4d235243742e3916909c6072c904918123264ddc3f386ef102a2abc55481470ace5122847ce792be6423a849c92910d24af2847c06702ce4812844c56d155d42064949051919216e2820d60f004e0064763c5f3094139e603390891d8e)))) (q (q (ReplayFast.packedGroup 6 0x3982567c63f00ce018c76c81cb01c2050c40c8839103e23ac061802303e606440c98eed031217ec7b885430c69159e03380631db202c47a6822502d23c040e580e10286206441c95f31ede2b240f981910332159c7534ac98c8204f22b3c06700c63b640e580e102862074432928100ca3c8405a80590032026c15e8acf1e622b2416985710ace3cfc4a382ef10092b3e03380631db2072c0708143103220e440b933100ca3c84061802300ee0bd4111931d055615941e181f3030e064c7764ac9816a006404d82bd00ca019c79082d31e7e0bbc18f4ac38332022255ec0b500320b5c04d4a8180ee088c3e64a3980820222505c78d073d26f640788249157030c01181a707a6061a274c02700321874b21422580ce13a47b782251e9a02c406380c3016a009c01180190be605a44de88ab0c2a187c3108f7103121284283809d1dda3d8c7b68ea700924bca4dec7bf044922ae05880671e9a089431f8f010fa639b43d647d380ce018c76c81cb01c2019479080c5018601643e981f3107220dc40c88231232198c1b68f5b0866109c1e183d3277e3bb23e9c06703323a9c06180b500ce008c00c8191032658ec04d45d383324ff2274c22509d217dc0338f730fa61b9c37086e9157a174c56447d380ce3dcc56e86df0dca2b3c56185d38f0657e2274c4e90449172e020906089d31b5403385631e9a13a4454892f0f2e0eb4033879f0ca202d406385830c3e018c76c80651e4239b450583711eb60a5c79f87ad018a030c219842714720fb44de4225818e02d42c3822486bf1a4c123c75f0b8908960338f4d0782019c7b780b11e9a018c76c81691e021f4c32089470a86172c2e981cb0b8e019479081030bf22acc1af847d09ba39ec3c88927044a2abc2b68a4f0c4617143af82470dea1a7414b95ed1e7d0d7e55786e90f2222ac27340b1818e02d41af858701610d8635182ef114612fc00780152bd902c61b080b100ce2a047a68f4b09a23d42540c0b106c22a02752c0671dfe3c142688f009cf7019c73d8f631ede13747b94e7b88ca3dac2688f7c94db134479247fd9d56134475244499e7a13447a1435f86c202c4033835f08921ff478081631d811ff63fe8ebf02c63bfa4d0c2971df11ff63fe865302ce3ad23fec4d11342058c782444986be0d8405880671e9a3d2c77d84d10ca63d421afc4490c7e0d840588a6d00ce073c1af8e691d7a3d347a5854d09a23d443258e7b0ffa3a8c730910b036e0fdc82147fd8ffa031c05a8059004601cc022880905f60bd42c18f491e5a143c0448191032a554c7744e7b80ce3d340318ed50ba21534b28435f86c2019c1af81671d81398632887ac86bf02c41b08e6106bd39e603380650f121b42730c64b15012a360318ed709a23b72232c4d72c690d7e058836108ca29b4224835f0f5a1944540c1671343583c762446582ce39821afc06308ca0d7c0b38eb088cb134c540435f86be0a54546435f8ba207a43d587a50cb215340e7863f016a006454689a12ac61494232835f036e410a232cec300f21192546c1671d9126864d0829702ce3aea4d0c2ef151a2684540c1671d7d2686061802313420fec1f683f72086061c7498eb300e6557a4d0c9a1150217a434c899b090e26b2546ce7907d60fbc8218eb7058e3a4a224c36100ca3c6c0b38eb886c3019c032844906c246a40b3905886c32a3401f84e1089229b40618067205240dc31f864b0ca6194482081cf1cf641cc74487ad204e410c1b0927b07ee56f48859021225206547fe5043804600642f981389cf7019c73d81672115409e0c890209cf71944325863f018a030c033806302ce39ec81396290f5a410c826829720ce2444810939720f20db40c8842707d64112826ce7b088a10cc833902520f1411603380b50032026c7ca8063204e58a41fe9021272e065483c83d32065410e0338063204e58a473d80c501864a1c1f6829720ce24449cb836d084e41e2820c067207e059c8b45037abe640a654684df0892019c9028167210d40961b88910a0434fcc9d3501f8fce4e9a80dc2c701152a3603380b1089247e40b3907c88c719b4349444989b6136426a8a6d0162031c05a80670892406c9dc858700ca469c2e881d90a9a01642f785f7151a25149d48a9108c61e5ca9d8744a03729b405884d509b2136c224806502ce415c841901b0bde0a5c9d49064a03b0a5c8f4501babe641fa519c63511d6207a224c06321b6059c8124247852a1a62058c0c7016a009c00c80b1089212842e082472036136426d8a332129406e01380190942170406380b52c3e3b14519c5f30b01091e0138019089212842e080b1048e29b406380b500c617cc2f681690b0228cc7588eb52c963b12519c06500c61364814905b27524fda224c24702ce11223d7c063039e076476644498a1e29b4058854d048e2aac06280c3016a019402c87af0892187c80d81d90ba2407480f84db212a4174290852d0ca619448488f9d20861eb403c8a331d22281c81b906d20f60f4c222833129d650e280fc5d103b218fc2a6806500b23b1475c8ec90a421a8c761891f114223a431d501d94da02c412387af0892406c2e8863f0a9a41041238a6d01621ebc224901b0ba207642a68065052e407480f852d0a52416c83590e52119407e03280591f323e247c685211f2e01e4748501d8a9a) (q (ReplayFast.packedGroup 6 0x18c857806522aa00ec0c88fc106e645c42b3c1d729cd0dce01180c3030e0f0c033955322ba0dcc1628291228d0dce032806722aa088c17a932b0555045e058806700c6039485780e100ca45548b482250186008c99a82ef0fce215440a866322e2045c0c883731f9a3f04aa9818722ba0f0ca86437381620894072806722d2045c0c8806522aa4cd43f788650fd22104177803b016a006404d809d057a0c7c1b9918308cf138c270917f0a5a45d21b9c06500ce45541b98295228d0dce15e821b2781045e0338063215e0384081806522aa4cd43f388150cc645c43f4884125f61fd401d81130b5a045c8bf837322ea13842418481230602247e68295228e558403c89410a4a45f21b9c067004e0064250850f0a5a02247e6411780ca019c8aa80c5016a009c00c80250ac6137c27190352306460425084a5228e143c33c821b011209147e682bd057e14c404d915d056a53cc1f781be81cb02c4112803b00ce01940318567022e119c1b980ab015a072c0e690dd218a43cc86984df09c6165c99a90e921ee1f9c3f487ed0fe21e7c98692fb108220ec46281f90ffe16b4089801101ca09bcabc85f315651ffe031806700ca431401380192302128425290bb0a1e19e410d8577063609121b9c225016200ec033806500c61ffc90291bd21e603841b993348fff0894058803b0b2e4082279c5ad0225119e08b8225016200ec033806308ce165c2798e7721b913ce2338597044a138c08b80b1007639dc27945978c7e2b22279c06700c60a5c87b4467822e159c11280b100ce4814031806721e6072c070803b274e0dce81087e70fd218fc40a92fb1226044c2e385ad078217e20f5c1cb01c200ec3f387e90fda205497d883b1226044c0f985c70b5a18fc51f85f8822f159c11280b1018602d4033806500c6008c00c81910332064c08b91bd21e6403489a81cb0136061c15e83c303d64ccc169919923b24ddc10d82f5272107ae01180c3030e0f0c031806721e601948de8a2d266a4e5c3f3921910aa554ca8591d8822f02c40cc8191044a019c05a806500c6016400c84df09c6276408b90dd218a3ebc87490f7013a026c29482bd052e43c48698a2d00f214fc99a87e70fde23dc43281eb0639045e0118191018602c411284df09c627640c381990ffe019c05a80650032045c8d48fe1236e470404e809b052e14a48d191bb00f214fc1b98abd07b646348da82f112590dce14b829505c1045e0e580b101c20644011822509be138c4ec8193033200ec033805912de3ff480882971fea28b499a8911272e1f9c3f4837306de402440a955312263fac03b8117150223dc2cb84f30cce119a4b7c7ff0ace08940588103016a018c00c809d013627f499982d302d6138c26f80671d1e3ac429482971cfe466c8ed807912dd3ac627184df00ce0a5c9104e8f80ce150c29f8e7f0a52487a73fc067052e48b24fece7f145a02d400c809d0186008c0c4861909be019c2948e8f243e1eb4320854313fa1efc4a34e7f945a030c01181cb030e019c73f89fd0a8614fc9154e7f80ee01e48eb83db272e485a516c06700460bbc17d82f523ce554c8e549fd839600ec02c931293b3064c0c88067016a0194031805900323f0488a9129214244bc89c809d039614a4899829700f214fc89289a7a66a0bbc98847ff8ace1e943d586590ffd25be17a892c8fff159c11280b100760314061806700ca090473f87ff010606644d38e77159246f489a83bb075a4e9c9b887e706e2208490c93d92a4524ee564896e8fff159c1208e7f044a02c401d80c50186019c032806300b24e9c3f387ed102a208441d8eb1127646f487991351232064ca91938d0ffe0db41e18429084e486249dc225016200ec9d387e71042019c03184e315920eec1db83ad078228b44ec89fd15660cd449d90a12af207240718193080205d249dc03b274e1f9c40a80b500ce019400c80e1039640840c88193013644541f6866312762862758c567048239fc0588067134e3f0480681cb159207ca73fc22500ce019473689a7039639fc8068fe109c6404414b8ff512220db41dd8ea705de4e5c8044ea7818a030c1e98426848302c408182409cff02c40cc8e6d134e072c112803b0186019c03280231cee2b248de8e7f030e0f541e991d924320bd49cb4e7f80ca019c8de81cb018a030c01283ef07f60fd415a91d905ea4e5c98193ef243139de0e59020934f02c4033806321ba43cc7d78ac9134d39b606180b5004600640d696390135269e062806700c600940cc896f07de0fec15a89a7219a0b0416290d3052242ea2b3c06700c6159c0e581cf21e9159e06380b50ace161a56ec03b264d1f4e9b193348acf0894058803b0fa6159a567c64b1cc11f4e99388388acf18fc11280b10186019c0328063004607cc0c881990ace3f847e08faf030e1f4c1e983d52012508c7f547d3818606440118067016208942b38fc1031218540cc80671cee39822b3c1930322030c05a80230032027430f852d0a4a159c3e98189016a006404e85250c3e2b3c3aa860a959f02d400c809d0c3e39823e9c0671cfe39822b3c0b50322006404d81930076030c033806500c6016401182d905be0fb40c39133221e446c8979115214211749bb80e115021fa2112c06701623d3411281691e02159c5678f6f0c9618fc0338e6d0fa6) (ReplayFast.packedGroup 6 0xb741f681871dc6261c4b389810ba21ba47bf421f8ed24a1a0f5c24102d2039405884d503d6087c2fe80650fd6454c07093350fce205423f91788bfb087c0f580e509b61354058803b048205a403285fd22b2454c7e2829513f244ec28782972c8e453a2fec21f01ca02c401d824101c217f426d816900b20a5c7e989d90522452a2fec21f03d6090407280b10bfa27e4287816901c2278499a87e7102a11fc4068fd093f3031c05a802700323b1c2c0480da66a1fa43fa803b101a022a4f0c4db0076038402c8fc722ca276414a913e901b0af407093350fce205433187e90fea136c01d8059004600944ec8089058206440cb880d052a44348b994f322bd20368a1913d2aa644022fec21f01ca136c26a80b1007609040b480e100b245ec7e589d9052a451210fc1eb01ca136c26a80b10482031c05a8059043e28b42c381cb0076038401380190c7e17cc40685fd0942143c2e9938308fe405c14b8ff68bfb072c07085fd103220e40f9819920160a5c7f9480d8fd64e0c2fec47f200648a210fc1eb01ca136c26a80b10076038403295f30be617bc2fb821f270611fc3f591b8843f18fc0e580b101c20394032821f1fbe46e40cc930908fd087e31f81cb01620384072806500b2009c00c84a10a1e1484326880d2302174c7f18fe51fae151c23085d108fe2a4440b881f0f2e22bc3e688a5125213dc110821f123e17f43b8891a901b03847f391c71586514c23f464d80e601e47f144f393f2044a0f5c0e5016200ec12081690c9a27840f584f3274e136403280e10fce205423f91c289e7135426c803b00b228b4520880d274e40744068059145a136401d80e10fce1fa440a92fb122613cc2578529052e47bc8c880792ac1203626d84d909aa00ec0708059244e46749d3821b0fce1fa440688150a52244c91b84af00f21f32520c059145a136426d8295052247c2516c1cb01c24cd417787e7267e20549868913096e12cca3341eb89b2136c51681eb052a40520f5c03b03d528b626d84d9007603840328059148228b48e289d92339290626c8fdb26ee1f9c40a847f202528b63cf803b01c206649d387e70fd2205497d89130226171c4fcc5ad0bf107ae9d3819903d5276603989d893c3135426c84db00760384033806500b240d48ab918713c23f3c03982952292276610d89d926ee12bca8949e193c20a548a449e180ca455c01d805904362034294918500f21184a89933493b3086c03993770fce20549869561028612c405582708c9b136426a8169018e030c01380230c9a185430f84e90c4206242839177244a44c491185d10bfe57024e8ca65096e29ca49ec9d1096e2782326c1692ca9111e47a864886e710c432488f51119090607280b100c6193476a80e106e63d4426885412c423d2c51681d90ba2290479c893d1592143c55e864d0162018c76a80e106e63d44072854109a23d2c51681d90ba2290479c89d9102e4bec3fa82412c42019478d8e69018a02d402c89f923023c3c10d87cd08c23d3c2938529088e3a8ca04808a93f3018c76a80e100ca3c6c06180b50b5a044c0c885f3042e10fc2f683951e920dc44fc4ac98c9a02c40318ed501c20dcc7a880e50a8213447a58a2d03b217445208f3913b2205c97d82412c4239a401380190942128c2d685bf0d22111c7878047022606442f9926c957b276440b92fb0c9a03941b98f5109a23d2c05880631daa038403980012bee3a8c28784f29483018c76a80651e36009c00c82ef263a2904afb850f094128b63268f5293b3193407280b100c63b54070847f1ea524f602382931e1d22ae020807301c2072c56187f70fe620643e788f704d60502423c81902851fae06380b50fd5204e3298580901b02d401380190946027c2798679057a204c42382448c9b02c401d93a70fce205407284d90162018c1b990e101c211fc906437386e6090223fc1d9044b17440a140e5818e02d4033822501ca11fc326960d10191936112806708fe039406380b50c9a4824271880da6fa4812326c0b1044a00ec80f847f0162018c03390dd01c203941b99205101a481c0ec8543127a0ffc32a864d1d1207a405a8019102a20840a0836d13b255141e187ad11560fbc1f691290136548c0cb8ffc93b3019c03291a900b2009418a82ef13b12036112847f00ce02c4072806321ba0dcc90280e100ca46a402c8025240e07642a1893d101a478417793350fce276647b807700e601d48e88ffd22520a6416b94f2901b11fc11280b100c6019c86e80e1007603941b99205240e07642a1893d018602d421f8217032227640a185c7145a16b44064a2d804e006425289fd8de617e24ecc22508fe019c058803b00c64374070881725024bec3f6811326ee16b48c09192927b018c03390dd00ca46a402c839523e60bec1b8893d263113ce05a802700320274250819109e525be16380868fff07640a0447f82d20392233c31b08610dce06380b526f9045e08b84df09c248ba08bd21d09c64882072c2250162019c0729169022e458c1b987ff05ba119c23f80671d06031c05a84e322fe2b3c2c0446780ce119a3ffc067016a006404f846788ce11fe14b918286e7019c03190af01c201948aa803b00b2009c00c8fcd00e60dcc56e87f70112143c148914726ee086c3f487cd25f611fc08991750b5a12821b9c0671f9a))) (q (ReplayFast.packedGroup 6 0x1e7c2fc85bb09ae2a1455984b70baa17343c88aa90f06197a2dfc0b101ca09040f584490ba613cc2cb8a85096e17442ea85cd147e17e484480e5016209040f584490ba613cc26b8597147e2acc3c88933111e24a446d88770b7616fc55489470396150407080590ff220343eb87410bf9203651f8ab30f220bbc17e89411e8e1acc32f47f98162039412081eb0892174c2798597149e251c26b816901c2040c02c83150bfa1e0c3fc893b29d620323fcc2f505f6064c1e6860314322a54b008611052e0eec7b094f51e6d17f60e5854113b24c640fb8371085913ce0b480e100ca01640138019127e01cc02085fd1eea3c94782854708c2072c0cc88ab0a1e12842d685f30bea044c279880b102a1f2413589188bfb24fc555847d02d227e428785fd008201cc070806500b2252477a8f191e46072c0cc8ac30a8e118483087f70fe61fe440788190f9e208444888f71076044423f833909ee0bb4b13494980b222ac77c8f0305de151c23089e100b222ac020808300e6038401193190ffa0dc43fa8a811dfa022477b81912aa63b8a455c04100e603840e588ab158524fe0b480e100ca24fc3f58ea91d323a7403c85471292259c7504949955617f249fc16901c201947ba8f251e0a151c23081cb12923d0c49f8143103e229425f86a3052e3df24a4cf750a8e01e40328f2501c20bbc4b0893f8ba23dea2e9ca6d089224fc0f5824102d202c407080e500ca01642878529129226044ad85d31e4a3c140e58199147222ae3fb87f510321ff40a180af095e22aa2e9c0b1008207ac1208169052e586c0e585970ba5256e0f5824112b603924c0c07312b73aac26b82971d5d25262248529127e07ac120816901ca009c00c895b00e63aac74c84d70b2e3abc4a385f30bde12944a284b70dde25224adc4490a52143c49f81eb048205a407280b112b63c1477c8e990a82586c4c089e183b23c1a4c0c04100ca3bd41778059113e0b1c520495b889214a4287893f03d602c407080e500ca256c7558e9d1d4215044b3c2ef12c21744756495b839607ac05880e101ca019402c8041033228e42e987f50b2e1ff479282ef1e8524fe29089f8889307ac12080b101ca259c224895b2be605a449f8a6501c218fc4f0845b009229b40e5850f0a4a26042a685d31d592606032805913023c644558ea09303072c07080650ba63a744c08eac93c3072c0328f1f1e7a3da417789e094db031c013850894cb03840328ef51df20bbc78381d913c315344c3c5d12639256e07281eb089224fc4b3824102d202c4070806500b2256c4c3854708c2278478f8eff1e7a3d6417781cb275d2786070806500b2012426989e11dea3c2477e8663102e1f3410d8a41852a3bca4f0c4d300920384032805913c23cec78c8f450cc6205c3e6821b052a3c324f0c4d30092038403289e11e3a0bc44b08a2d8ba23c9a4f0c1cb01c20164177880326321f3c1b8821b1ec20a54788498780ca01647818f231e823d740e582ef085627640fb863f2be5256e07281eb089224fc4b3824102d202c407080c500ca0164012895b1e063c8c7b28f410396116c02482ef0ffa208c3fa87cd1502086c7998f15130e53cc15a8eef0786064ca914987857a0b5ca288ea885ab0f4416a495b848203940f5844912ce02c406280c30a8e261c219895b14821ea43d280b500320fb4ae9495b8f5624fc0b480e1018e02d403285390b0217cc4ad8f1f1e7a3da417785d11dfe25860e5931c92b71eac29c843312b60eb4753495b82063b8c0dd89610906256a4c3c0e503d6112449f89670162151c07080652be62b3c7388e651cce26060ec85d105de4c724a0c0651e8a0bbc794493f927e0f5403c80c7016a25042928e6f12872b3c2c3494187aa031c05a8581128217cc5678943090639aa49fc3d500ea01e403980c7016a397c74b8ea92be239842c343d580ea01cc03b80c50186008c012893f1d2e3a7c1ea82b507f6061a49fc07500f202d400c8e6d2ac6149477747fd902e261c400444981ca07ac4c0896708920bbc12081691d4a072c05880e100b21ff44f0859703ee27641dd893e93c3260417781691d4a072c07080c3004627843318371103a20644418839081a07c41e181910326061c77849e19ece012422d81691d4a26047af83bb0396038402c893f13b207c453689e11e6a2a0440047fd83d603943fe854113c11ff60f5896701ca112412081691d4a10ac2148a2d0ffa260417781cb0162030c05a80590046006453284d10b2e3d6455e81f30322064c04d8eeb057a061caa983c31e5e088c564c2ab10b6559255ec1cb01c2016441c89d9103201dc03a89191e5e3bac539c36d29e929960b48ea5085626041778e7b0f3e072c07080591ece3d7c22d804914ca27644008a811e6a29b40f9863f09e529b601181910326554c7784a658852031406195cd14830eb421344f381c24c7447b85c7101613ca516c0e503d626044b3844905de09040b48ea5039602c4070805900e601040cc89d903e6165c7b3845b13c223dc455880b0906044a4f0c54d1ef5276641c8835103223dc4c3c4b30285259e0f5824101ca02c44b382971cf526060328a6d1e3d259e14b89670bfb0a5c0b480c7016a161c32586510bde17dc2fe49679ce6134c735480d818a02d41dd83308bfb031406180b5004611143d6833107f6) (q (ReplayFast.packedGroup 6 0x17caac4a4f8a9e4e8a3a8c7730ea117562b185d49483010c80d446589b6119251cc1d52b9d1b6636c9542945b0c14aa74a298082514227ec54b09f9247e030891e923b00e448e495b8c36256a49fc617127d0f5629f83d494330fe4a71405981a60162503c04115851646313859093f30fc4a6f49e18622549a4ecc0d52ac5274630d949c939b0ecca5949a787d24a4a48cc7c112310b5618582d4934b0fdc4d249a1824e52c24cdc7bd256d2606184925292df251c50d49678d4a1f2a4adc1810c1d25260c0860d0ec60f924a3c07500ee51ea4a2c75d07bd1f863f0924a92830834a63493f830213a249dc6f3127524f61a3839692770ef494e4919882e5752459c0d1278922ae3b086d090a31d8c1cd4843a60201aa406c03b12091ff61a083eb07c11fe615f93608fd7157418687328f97511c3e547e380a204e23eec7d30fba1c3c3868dcc8fbb1f4c72887131ba91f4e38287090e0e373a3d7cbd90e22380a3a8c58d0bb1197e37286df0dd2393a2eac4d9022d174e1f282cf252917366258d85021a2cfa2dfc6d70dca1b8c6d345979b4255046cd44f384360bec13744e98b361832258c76526fe12be33a8034888b11a49f543d588ba144427b431b8d6a5772120c2332545089ea158426827b0fdcaff40e584560a0a058c20507ea1f04228405985a6013c04d40198d4a578a00bc063002e0904072813d003201640b48ecc80b3031c05a858709b2018c0b490b0803304f40318017048203940588065063600ec26c80190a1e0164af990c71f661f4c56140598032031c05a858709b61364031806500b212bc86390fd0a520a5c87c90d500f2151c17793350fce23dc0e790fa8033136c26c803b00c6031c05a8065004e00642c084af218e43f425186790d220a5c85e90d504364ddc3f487f51082089c12293db1f650d8631381c48637005c031813d048257cc76e961d0b2e0a5c7698741155d089e0cc896e827b005c12080e5016204f411384d506362b3c0318aab1cf90c6e26d8653018a030c0328063063602ac1ea81c9039a073c87f90a321ce432414a83d30866109c1b090be87ab02ac03180c50186019485390b521660a540ea81db214a426485583d30866109c1b0c36d28390c6e26d84d50076194c031806500b20c6c85690a7216a42cc3f582970a9a3e84854807305de4c4a18dc4db09aa01940318059063659141b090ed218643bc7d6854d052e39b4868909f05de4cd403a931086c3018c03280590fd614847db8fa51f6a3ec414b854d00f2269c7d4431b807618fc0cc9020844f04f43298063002e03940588e631d9a3b7c3d78acf06360f541138e948637153403180b500321facab18e6d1dae143c2928ecb08b63b6c07181930bfe13dc4598176844f018c00b813d01ca09043298edf0f5e1534766864b0c7e02c4020819906363b8411382bd2689089e00b806300ca3b4407286a30a9a398c12080c5016a089c76796311da611141984227802e018c0328ed101ca1a8c2a6824100b20a44769836105de57b42e785c9100a49fc19e82270ea220ec3f181f508560dda18dc06300ca3b4402c82971da60bbc40087f512de0a54767413d80c6005c2588edd04820394257813d016107e63fb8843048904f6b0e863f00c6009c00c81690be617bc76684a50942460433c850f1d9e04f414b8ed2827b018c0328ed10436011c2a082ef03f24c3409e84e883f3018c0328ed10436011c05a80190fe620d441f88bb158609142bb8e95057a0c6c04d819103f113a602c930d04e21a7425b89d1128a1f241db8107127912c60728017095e018c12080b1018a01940138019004a00ec26c84db21fa431c2f984a5230219e485e821b26ee1fa44208245057a0a5c86a82bf056e433a257c063151a135426c90ea8893188c2e2426b834a02720f5c58f0b6104f62588270802f0394058824103d611242e984f309ae15040b48065002e3bd47918f290b2e01e409e82971e3104f603281691dea072c0708023027a050c98e881905e23c5c41c8f1d03e606440c995531dc904f60328a2c802f02c4072824103d611242e984f302d2038402c813d0be6005c781961b0b7e01e42309181052e12dc7798ef9008e086c1778850802f11240138019027a17cc250850f0162039412081eb0ba613cc2fb85ef0c7e135c2a080e10cbe12bc2e885cd002e09ac27480791eed13a60e5854100b21d043eb426b8162039412081eb0892174c27981cb09ae1504070805904d601e43fe89d9263222bc0fb81f306e213dc0c9842d2a3a180a135cf791e81005e07280b101c209040f584490ba613cc2a084d7027a17bc2fb8027003217cc250865f0b9a175425781cb09d218fc555847d00b2029417d82ef0fba207c41e891903e609ac00b810b02120edc4e647dd81ca143c31f84d70a8223142bb87dd0e0a2b5a3eec791125224cc464888f0e2210b42d8899b250e28a232fc1cb0c7e01644a28a910cbe050a09ec0e5016209040f584490ba613cc26b854102d2038402c813d0b8e17c42df81cb0b2e050c4a38ab30cbf2064503931d10720bbc0fb85fd8fba1e5a2dfc54101c23c0cb0d8079052e3be417789e1263904f607280b1048207ac22485d309e615040b480e10b7e3c0cb0d80790bfa04f40ec85d1263a0bbc4d045fd889209040b481eb016203942e984f32c36) (ReplayFast.packedGroup 6 0x43ae14a816a87c30f841f1807f069943a61f7834d006a05f4833434d869a0d3c01a50e780fa01ec0e150e58ce208f283fc93f20fd269e4d390d2a1bb1054228507f8c4a41fc86dc1290b8941fe84387630ebe0fbca53907f25293d7e7af8538a19f1554286507f8b3a189483f850d254214e406a8586a0ff189403e875f294e031c8678539012a41fa86ac11325fa07ca869c7c1082a1eda868c7630eb610741cc50cf80fa189409485c50ebe529c2cf859d0a1a155483494aca19b11ac28450c98ed20d343388764a18f125c843d0870e121c2c3828bcea18b15bc2b58da897d72fac861ce390e162fb25f5c70517d542fe821870b25dd42f63828dc2a1771c2c3828b9ca1671c445cd500d8f164032858d0a920f94076349901d0d353b4e3368ed297931c2c3848bc8a15f1b4436790ad8abe131a855c7692ba142a6385870517e9429e0b68604a14b1bc43d050a38de22812850c347083a0f8284fc347083a0f7a84cc8890861424e6ba8711176942463888b80a1131bcc94e5087ab721c3c3888bcca08739743888c04a0131ef48044d9da0861b8c3748d9ca08739443738da89b9b0fa46e687c120852fae3888beaa10b4214386871117f14216728871518053d9e7b3835aa0ff0934923507d97e61c44723507b8096026a83ccdc70e2e2fca836c78b0cea1d92835c04b01a6026a834c623012a126429d506787ca0f8418582b69d7f07bc75f50658ce2093434a5061875a24f265bc709196d41763c584b0a0b70d1c1f35015862a4052707c58d1c1d416631392e29eeb3dd43c85057890e16c2829c0550949413e19a891b25ad24f613f893ca09b034404d50458ba23e6a821c41512894106ac885b887571e041d58396a06f12dc37090368843060c210860d0eb61eda81bd0370f2923b64768926a06f24bc48086a6a06b0cd43bc87d8a0531a6c34a849b2935409e81390290e2a37ea814c70b204f2f543838bd8a03b1d8494a501b8f160e6a76ec58d1dba4af2576caed202f1c1c80b4aed95da2de27d9cfb32491405e38a8af095db1c2c576500b810606825f8c70b17e1323e8058b8d0e2a323a80ac1e90861404e1d787a0a01b09fc9a8500b8e0e1c2c5c550098efa1eca801c33506a9252630d83ef129111e623b847897131c2c3848b889fef15740674ff587d20d1c20983e0927b1e2c49e4ff382063b8a7f8c75b0c193fae5c6871718b93f960868ee29fc7018c2f34fdb866a3f6a7f0c7090e0e36c27efc31505c13b8ea7b8ee29f8f3f1c6b64fdb847e0d527ecc5a9030a18324d3c75d134d3f5e2aa85089fa7020c1744fd1883a3f3e3c387b69f9b4b3c2db4fc78e2635027dbc4710ab614227dac25705c125164a287b69f670cd49a74fb194fa1c1453a4faf8e0a260a7d6cacb28fa251a7d2c705157d3e8608692ca9ef72b4c3838abe9ef30434a6a4f778f0a1d927bac92911b648f27b8c5550b0d327e9a98357066a327a7b6cecb0f293da60be81c29ecf4b643cb4f658dc61b9c5a24f5f8a1a155429d4f5d823a4ed27a3c6e30dca36aa7a2c70d1ae93d0e311849929293d061f98eb49e7f3cfc38387051b3d3cfe6d4870d1b393cf60f78f3b8ae21922736ce6d15293cde0f78f35880254e2799c7bd1b092916382801714893bd606480cb1de93cc646d949e9e5f05b4a3d4f298b1e3c9e04c83fb1e4b3c143cb4f238e0e38ca790c7051c793c1e1fd80991ccd009e0138f069e3f1d9ca924f1d8b4600d278cc70d1c713c5e9b487949e2b1c1c71a4f1183f6033a783c0c70a193be620e8ef89e0b189c4948931119223d4a474f038f7e568a780c7c10f653bfe33087712c813bf63828dea9df31e1c3dd4ef78aba0c3477a423b847608b434a4ef5857600cc2864ef38e0a3812778c6dd2b3d3bbe19a93cd25793bb637487909dd70e64772c1e301ee0622771c7951dbf24a443488c915553b76ac785b29db711f434c4ed981b2161a76bc23f1dab4d3c3cb4ed38dde1a4a6e6c4151b993b460f781a09cdf1bcc7374ecf8dda118a733c3291ccd3b363838c909d9757ec4944ec1821a3b02763c035069e3b162d287649d8716940aa94b69d8307bc95e94ed08613afe21893590f253aa62c68ea89d771d4c3d64ea58b1a3a9275cd2e70b713ade3828d2c818b009406282ba9b9b1f046e64eb58ece53722c4c6490b121e5a759c7051a993ac625b86a69d5f121c94d4ead9a661c346954eab8e1a34ca754c10d1d493a9e37786949cdb1c1c7364da79b4e35d2752c77325d13a763868e209d33424c9244e9789363a5613186989d1f2e140868e069d1307740674e83a5564af273fc49b0a7534963828d249cfb1c146364e7b8e0a355a739c2570d3139c63828c3c9cdf095c34d4e6d8e0a3952735c2570d29399e12b82e892af005c4ab4e658e1a380a731c1ef033539860f7864929a6066a72fcac3170136866d08d749c9f08cc18482ba9b9b1ee43db87830fd5369e3868d6c9b431c1c6b74d9b817202dc15d802f030d36163be87b6992707bc6bc4b3f95862aa256ec7070e0a35ba56bc32b05d12b0e382870716f52af638287071c852ace3838b70955f1c143838dfc95574b3c2d94aa996f21c345c04a959cba1c347294a9199261c1c64d4a8d951a323c3828c90951b1c343838c98950b1884ada4a818bbe54ba3fdc05f0ff529b67f88fd894cb))))) (q (q (q (ReplayFast.packedGroup 6 0xaea9b1c07b010214e29acc07d010218429a7d4cd284214ca99ac399050e0e7a995c5490bfe58b28dac5e323694c9e0a5839aa6231d6c3ae8100a5fb125c3495225869a00d408c817d0b4a4892979c66d25df1e2c13f90aea5d319bc24a8692a5cf1a6c34a866f09414b96338824d04ee0d2411e52e38ec21d641cc52d984ee08f296bc169053d4b3e41187e8a5971b1c3b252b787ea0834a2552a38f161b428e3c34d238d4a4e2cd859f25d949b6312812921cd471e3129247238e00d2929c671049e1a5211dc23b057549160ee92eca46f05fc08c81c2a45b07840dd522b806a05f41f05225829a040289ac78d22692ebe3848baea4470afc2165221892a16742e2521f8e2e1c2c6a04ec58f123b1290ec07d00fe0f9290cc7a50389479604091e4a42f178c8f848958eb622528b8c17f22e147c62d09592a27f02dc89f51ef80aa1a4a8f4c34106c9479e0f292eca3cb11ac01a51db81c2050a8ecc30b057511de23b850690d721ac1aa51d78ba258aa8a2d2ed037d383e8a28e0f1bd9472e0bd860ca38f04841f791c582fa04040af81bea3871e2c2f18764a37b11a48ce51bb873646e607d8764a36f135c2718f4ca36b1e34762411f823e00d28cec343068a00d22f1c349233917762f185dd0ec9468e0a6816aa2e716848b9519d869600d28cdcee10ba23dca86bd0d70ba247b2748c05f1d2145b68d78f5323ca438c488916ca33315ac3245197954a0da41a18034a327069407b816aa3231e342d2834b0ec946363c692e4a30f02644cf518582a60e528c0c12706d545fea5c85f8a2fb0d443b2517982ae52da8bbc0f301ea1d92788c2031e2145d63138538a2e7186c3054a858416033c0468a84a2e316a4306516598be15ac628516387f6026412b82e6a2bf169c284515d8e761f5a8abc2770735455628895e0a2a711a42654bc98aba2f228a7c6db1cb5452e2c7858d1c1945263e394aaa28f42ac1b14eb18e363ac28a2c58f0b2a378289cc57d0af6033a897c6f9209d446e3c48765095f19cc25751018922171287ec3bb08a143a63868deaa157092c12c803497fb2ff43858e52a1474d6c2b950858e2a1c343838c02a10322443f9507f8e2a1c1c6024ac985da2b22827c775209d22e63bd833511712fc65f88e40a0fb201447486349e4b02541b04bc981024e12568c3bd214500960128a3fa10a1c14385870717f5275624381ea936f157423c850c9363019c9e4479d8daa58622d1c6290c89009ea1484ce804b44e42d18181004a009c51f912f004b421c2d1818107de0d0494a927b20ce00944d890ab17921e7485f49b187de168c0c0911b0f1e009c1a0929520ce009484383ef06820da40818bc90d321b5423e90808b4741fc3d78beb136e41f42d1908721561ef485f45a3936e168c4d8871115a1168e2c789b707de421c85587bd004e0d0488091330ed22f244ea86d51e4a4a54128816d21d2450c2d190a99c421c445f049b7a0fe1ebc5f589b721513c961a083690d32040c87e49b787de421c85587bd004e0d048809133217e1c1438589b71792275436a8f25252a049c1b44f2587de26dc2c783410ed205b40be914317c6168c92e836903523c928a1c77328e144be8978b88a27f032c2c0513d8f061ed22d1c5a31eed28661da8a18a26b168c3b24bc987de0d045e4817d226a44044ea86930d2a124c92e5135826209941b4512f86a6009c892c6f32c3140761e087a09de31bcc8cb4a3f947e1bcc31383ef203a126ca2f8ef0a1fb11f489250f589064a6a44ac5a1215d12363e48895091943ce1d494a2a0f31e148694feba1ea181245bc8b711993f8e3ba92e703d52e265c48fea9417054c5054e79803e00cc2504bc9a2364a5434a4a3b8ed219b4a814027804e421a4f6cbc920f12756338866f21d1009e85f8a3b2272189c87e802729b244cc1f7911b28be1da47f186d50d263bc423e84931cf227544f64fe3947644e431390fd004e536489983ef2236517c3b48fe308fa124c4ea912e9fc7009c1f7911b0d324a5419990f2947728ec36a8fe3217d28ee89c862721fa009ca6c913307de446ca2f8693092628ea7f1d13921fa009c31394d922660fbc88d945f0ed23f8c34c847d092644f27f1c23f252a0ccc76a4ef187de446c349869509264a5c87440c789261a62013c62728be43f43c28769030244cc013847d09263f8c89c80c71476275485f89ed8b62233c498912f0daa1a54778824d13da43a24eac58b0b1e3ddc4ea834c947742fc23e8769227a1b5434a823f049a43a400b91350b1e28ea063c6ef2bf2031c34a513da25e162c2c78f77069a005c51d5139a0fe1ebe3d787050e162f6a7f1c7850ebe19b47f151358b622344467886f12624912013c1812266189ca2f90fd0ed2009c87f90e90cde168c34c8f7706661a4c36a90bf21e708fc76a90f29cff189c04a8e7ea267189c010809509363d7a898c7051b1144beb278796a24b2a742da511b8ec219c48334fe382fa01f486495df1fc643a288ace2b221f1c14714510d869a0f7a885cdf50e0a37ca880c07d0056419a063c24d21d1009e05a80c7004e161c29950ff8ce2093434c50fd8bf241fe863907ea1f715bc2b88c409e634d7c3148f30a1f3157480450f582da269a879d2430e0a43c63888b8c9de33bc4877c6e9189943b664c86e9189d312662486e91911) (ReplayFast.packedGroup 6 0x13548bd566f81fa061ab36c3b107293dae26c84d11ed54fce56a849ea1cf007c01984a4a06707bc96f4acd826a439a521cac12afe40cc36a8acd14921b749f98a42959b40cc36a86e10dd24fcc56650e787f21894873566b84b63a9a308c08100fe01f41f183e70f561d8c30852b3a4924acc920557d80f601fcabe56698c46125c9b15667847e3a9ab32c62127715606ac08a60acc7020403d8536acc301ec03f87a505cd412616282c12091268e78589a2acbf1d743b086cca0671e745704fc1847e0b8a08bc6d509b6045a786c07f00fa0d1c9454ea1832e3f1274fcfc120653a6e74f8f0d1d360afc7504f0d85820b14786565d817e02f4356842691571d7445546859f0e1a147c9565b80fe01f420e905aacb31ef48095657832a07caa61c5c109491b463c586d0a8ef0fcca3b46d184fe1b443b083969e5701fc03e83ed07c53c2e03f807d07d6530a44ec91f113a28e274fce9f1e160b1c7955655a99a508429b4351806600c41a8565184a64602123c623092e091ca5340c585ce0ba4062939cac9f169c305564b825253aa886c3ed2c8e0acc8865647806a06141f04e95893a3a52b22c2e701a60272b21c671049e529ab20c1cf00d158fe13486a8988b31d42b88c44ac4b03840ec814291fb23f4b12874d0d114cde3ba9337200558ee0b88c1ca75b4eb4a7655cf8a4a0354ae756398e1a377a6eec7051bb9360e6c1810d167958de2969458ac6b1fd404453bf8eea4efab15c7071c0958a61d38396ac4f10547994fdf8802490421682a51fbd50be3b583fb285d588608195a6ac3f1f041f9841728ed24f620e893cac3b55a415b40a1809602828dad1b50069404e3c09012a0bb178c82e4eb18dbe3ac2b0dc33906ad07d632081f4ac2f016c1768804a62b10ac1789314a6f74dec9bb4f5d8b360d1c0c28f5ca8e31daca38529f8ee618a494f4087833201040438717140d435607081cb21a957fe30a8621031157e63d582e4a5634a6c2c692b0abef57fcafb95f8ac1f03c407a860cac1718942e25601874650629e2c07f061a4f12affc1992bf13ee60cc81931f71259e2a78966a2130c3415d50398aae13323f2d24108021f927e5c7c1271a1eda7dfcfbf032e064c7e54fbf9f7e06648845033a0663e52816d02d1f1140ce81f8195206540b68168195207157e67e481931f7957de0cb910683f3010c16381f91481218e41d8862896b018425a88f6abe7039c0a155f181ce05daaf7c3f50381578eab482b4a12b425426c908aa12f425c2e8908aabb717ec0c455d38d2255029bdd37b0639573e2aa8582a60b0bc49824bbd8e221c345de55cd81f60562adec555219956e65e280851afd56d619d83ca9f7701dc03a8fbaab2700cc018835126fd56462908582aadf4ccc169823caac719b43768694aac3156c23884ceaabf228c25d8015801e005497b47278e221c2c3934ea78cda3a9a396c5510e590de602e805f06f1556630a860caa9f04bc1b547e18fc24a6aaa2d52f0bc64632aa1c53f0ae9550602a8266a8370ee412d954106c61e94a0d8694aa831d8434a446f876e11baa9dd19d006a046c1b2553787d60da2a97c67309861b42237c25b20ca498c34a836708de014c08d8034aa4f18d40bb882311c9224e44986a6aa4b0fc4a9243a187424b42a92c3a12831547602a91e4a99f1494a6755138bfe444a990c1dd00fa036499041b583ba061a0d9c1b50365245602d8914aa1b1af492f550b8076038c0c98177259e01aaa81c07f0612033aa76c54708c212e2a71c0e3039205da221c443086e1eb29f1c1d927c55386a5c888889d3185c27448a79192229aa6fc7c12b495376aca9352a6ab4d5492554db8daa0a7a956d2bd255a066aa6ac75b2941534e20094aca97321dca5654b3821a4af2953c61b254d52c69bc8f1aa95b0cdc1e545d78b1a175a9a0c1f1268201aaa55c61b1d69489e26a9226a93f4d54970549d821a16e2a4dc5a10bcd525611f8f66a91f0cdc3ec54859e361a947a654718c2e1eb2a33d56f0f21514619d840106e9513e1238698a8930c34ab495e89ccf0fcc73340078a82001a86ec7c121b945d604c9174a3030fe48c049418f8e25026c2c7bd1b09511e30a94d8a2e3186c8b851e987d647a298cc05d26314b160e492c4a8570734a2754238396476aa0ec4df007e01aaa04c84f0fda4e9c0028270a133001c26c92811226004c0019536859b01d4b1542cb85960b3484c4325865a0c9406753f78f7e185432c4d858efa1ecc1898d84a7e7095cb1953db87ee53829ecc7830e621ed29e4d4430f71339e2fb8ced19ce1efc32585f30bde330c6588ccd0ee64f24494886919d64f643888b9b27b62b3ca4383fb19422c549eec10d26a54f6e3b4870d19c14f666758c170eda1c445cd93cd87ee1eb29d7c0530941339e67387bf275e19629e4c7910dd233aa673cce70bee33b29e2c0d92685339e673941104260ffc6758ca903d210bc445892b0f2e1ba465853c1a55a4d4a673cceb0efa33b41098ca90f06339c3b78753275e07a43df86dd0f2624a44998869111e119c5cd87ad07f6521c1fb8b151942305c9a9810d0be6330a9dfd4850f254ee63df87aca75f187c9d4ccb927471c3c67553978a02182a9c8c7bf29b54e3620d8419019d43761f490dca70b4e1472e870f1bad4e1638287091bb14da617482e7064a)) (q (ReplayFast.packedGroup 6 0xbbc7c881e103ce0794b6b8f851f023e0c2c395170bfe18fc0bc87e503ed4a1623884cf1f12032c0648e75299a49dc942869d26c23e4c01f84e100d61f9c98693171f164a44aae85a103064deeab482baa6c314847db51d3819602dc7cd85491f2e474c27095911f25474e7cd854d1f2a474c3f385491f2e11c40358037007e3e4c93b852129e244fa8e9d30d1042205405784cf1f12474c34e931704e209cc7c5821900224d847c083711f2207847c28f9b122615242e392771f2d4d860e380cb0192078c7c18f9b0a923e5c23882bb0a1a0f0ca0251d39f3627862a48633a99a3e5a267d6cb01923e3c1438e931f0e5b643f78865099e3e443198f8103be3e143fc93611f160af4ae446339f1e133c7c882f11d265b643f788651f364cfc02d96d1050e3e1cb6d8821102a474c9bd8f9f1f0a07743199517063a11fc15f8f95249a3e2a267d6db102a5b440e381e703ca08947c095171f2a474c0a18f9f099e2782319c1c703be07740f096cf1f023e0ca8b8f91080e10040a1807502f218cc4014225838e079c0f28f812a2e08947cd56db8fce3a4cb6cd6d91f3a5b3614496ccadb35b4406580c926964de49bb8f9309b63e1c7ca80e50d9251747cf85e123a63e02b68d3b12da23e1ab67c1df03ba5b3ab68ce93007a0db49d387e7102a5b5c7c783831f024dc4b6856d783ce0794b67d6cf1f015b561478f88ada715447cd56c18ba212f28e9d1d32d815b467c181dd26f63e12b60ce931f220bfc9bd8f8503ba3e0c7cd85512d815b2e1458f8ca3a73e6c2a881e51f0601d40e380cb1d26474cb65537b85164deab67d30f1f054dee0648f8d1d263e4421582f127623e1c9bd82bd057e57247c556cda6ee3e1a145c28b1f1d5b0603a81c72d824dcab65d1d72d963e528e9c0cb016e030c17c82ff05e63e2c7c88f8d23a6079c145816aad9701d416693730b8e00fca2e8f92ad93016c17e86a12d8f4bdc80fc8f7000a407ab61c2fd0a7a1caa267c4cf0d925b0a267c5c70066133cb61d0451f29133e2af84ce804f0be47cf82ed1f1a1a1401356b189b602bc17584612d861a7414180e5005e3e1c01e806b0fce226c25c85c72d625b160f38158ad875154b60c03d2d514ede06b93b6ad7f0a347c656bd8622157c39956bb9f1a5ae614b8f8ead6f1384b5ac4c908d23e4a919c3130636157c01680ce873b3e7c39d85450d3a0bac06685c7073a3e0402e81d704ea3e241848f8b2aca241c395427583ae01741b8923310064cf4426801104e948ce005800d24650e76261839cad6701dc11195ecad5f1cec9c356ad83960734a98cf810d8f0e347c846859d26087411f86c91f2a1adc7ce869d017600f426d806b28aa1f9c3f487ef1f2e1b1c42088651f1a0bb415f8245063e1a143a1846b1f32148428446c781b63e6436385410a8a3e543648f9e8d8f035c7c280db1f3202dc01e869d00ee39d4b568f952a62171cb5782f705f23e447cf86c10d8e46e4b58d0451f0146e61c6815901f246e2b57c05b125a23dc7c081c9039a3e0c7c8838d29f15ab606b8f8500b601dc3648f9f05f258c447b438f843a0bd4138402781b63e64a848e9301b63e6406b8f852d5a3e240e5803d00ee02ec05c8e752d623e54b57828306da4e9c49687e705ee20547c88147070e0e3c2e38026ad63035c7c28e9301b63e648229098ad5f3a4c06d8f9901ae3e14b568f89046a08dc01980bb1cea4a2c26756ad80ee0bd4a84892ca72b0bb415f937b272a0aaab49c5c70ba25a4ab4bc1cf1f0a5a5c74952658a864992b55c3db1c9d5aa67c782871f0d5a9e0088270ad4b0f0cb51c191030d5a860e682f111ed5a7e03b82f7100554262a18f9aa7430bbc17a8f8d27423e2a9bfd37f2a115a760328e7526ee4e9c7c38037045600fc01a937f1f255a6e7c783831f015a661c68f88ad2f5a3401e806b0fce226c5278f9f0aba3e6c7cb94ed0ba25a560af8f80a86f54cc749968d286d5a4e0ac8f80ad230044137568f8e8615e2b46c4d91d255a2e15f831ead130dfc7c75687a4ee3e52167c0bb06160b3c198564980ee5922b42cf8b2d0753d47c15631839e3e6a93fc27324fe4c34000901eab7b3a4c4b3c2fd09b2259a9f2cf93254b1484ade50678e721a8416a807700ea00347c58f8327ca0f6c18582bd05710b56177805f25ee58c4978821904463e1c15e8f8b05aa53cc95283d720cd2636000800d13195a0603c853f00d924369bc8e92920759f47c047278e760bccb40831f0d3e1504481890d0e4d240e39d82f32d020c7c34f84d712061c5437556818d3e0bcc39d854110ba22b43954a4f9f1a0bcc26c89671f12293c9d8c2871f1d293e7c696811f3a136417985411f0e00f403587e70fe222b44628a4f0e124ec2b40c2f309b2259c7c4967f851e3e3ab3ec1611f1d59eea5294acacf30f441fd92a4ab0b1accac2408d87f602340e255438252535a817d5f7205d4a2e2ef85db0ec942e607282a29f530fb49454fa39f460b1415f8fa89f473e8c16090b89a9f353c59c810d187d4f4e2f194b4a397186c8e5508d8c4e14ca53bca77211a14547cc4a778a3614447cb497fa7a6550a422c97f14ee04344f4481190222112b3bc04b027159d60298138aa871444aa1567385fa01b2a0fc1d12502209c41d8143283e05daa8dc2f92a3559c600984b8a5174a2c0f283dea2f7) (q (ReplayFast.packedGroup 6 0x74403a80231f2a017405286b71f3a02a43f388f7059b15347cd4149a622597c366875f0201008eb3e8f8100ba029473a82cd0d3a51240118f890d921af47cf8f9d02923e0c03a81d1100e241c1458f8d0e721caa0a4c0fd01fe1a12011d67d1f025724018802900460074b3e8f8102920dc47c880a5059a1a74a24945506da01b47c782d51f1a10e4213834d2c923e2ca7a8f83020201d42d292f704363e1c16784c685ab59f47c08e93059a1a7405280df00620b542af94092502501216ac0a528920b3434e96491f1659f47c0814906e23e44a2a836d1f3e419c7ce8ec705aa0c8403a84292d053b1e16686b90d5e3e7c018801d004600a40178e750e763e649f58ec705750c8616a8321001a4d1c4305455861659247c554499d2602b429e82cd0d3a59f47c080a501be00c426385c702864a04a048f890d925b4c7cf54058286171c26342cd80620b3426453a1814a48fc7c5807712290b36b3e8f81014a037c29e855b1f363e5c0ec8079263a00c42e384ca829305247cd967d1f0214f40ec80df014a156c7cb8079263105267498031098e16942e384c92cfa3e0406f8f9b03b20524940869d2cfa3e040528e7528123e2434286c901fa3e7c7c1855105994b2ea868f9ca50701ac002826e94730a2c7c4489d86e209ba365c3c314711b0e28685090c321832360c15f1f091a1636186cb0ec9174e1448f8681533a4c26d9378814b02940548f9f05e65b2a07dc685029102a605282eb01be00bc05485590abe15747cc8f951f363e5c2e9828306da5a3407d8f810ba24f8c342d28329d903ee01780a505d6174c1418e7501ee03ec1c9838d1f225124a0245d38e5e02a605282eb004600a4017806d019e02a415d8f8b0e661a14b5440a980520bac01180a50062007473a834d01521ccc1e8c6c1259502a601883c3014a0bac06f802f01f616a407f8f810a1a3e0c7cb80a90d3a1b247ca889d1f3502a6141841d2bd2416a052c2eb01be00c400e802300523e2417e82fb05de0bd47cf8f911f1a3e2c4428f99014a28b47c28e9301520f0c1a683db07a23e0c2e98f870e6600f47cd87b10c824e842d4850d1f2e4ddc9678a38a7431a740578e750eca50d4ac28f951f3a1364a2a95e11f2e143cad652658b8e51747ca40a99f120bac17a8f8b005e0aea052cf8905ea3e2c175802f05760bf47cf855d1f2e157c7ca84611f36008c17a8f8b05de3e3417d8f910152029406f8031003a00a41e1834d07b60f447c18a39104a174c7c3821b0f9e00f4749488585fa3e7c03685592741214e0e79264871f1a8417e827110a62214b6142318d3a00bc0368e752bda3e040ac95c70f1255a411892eb1f163e1c7c48e932ce60e3aaf6c69d2bda09e47c455edab92086417e95ed00ee3e2c1168f871d265a661389673a61a1f9c9bb55ed85fa151410c92f6ab9307647cd555f80ba017cb4c8f80aabb072c06f80032a2e5a8c034540585ee3e2a9fac1d700ba1f9c00588f705f60bc4b658f88a6871a74364890f1f294a1601e8921850a3e1a3f2c54505fe200a267c3072685030e03b82bf25e101b6749806d01863e644908f95099e3e2406584df09c63e4c7ce925f28ba1a7435a85c70bc23e6c7cf8f81044a0bf413a82cd1f2207947c1406d81863e64a848e93099e3e2403680750002002c7c181e303ca3e047c888430cc501b63f28f8501863e640368f9d1f364de43f888c514ef1cf4492406d8fca3e140618f9912423e542678f8901964a147cf86b524be3e4c03682f51f161fac7cd941d14ee19049fa426d918a15ca036c26d099e3e240e3806ca50b09b42678f89038e59ca3f2c26d099e3e240e381dd03c23a4c7c18f9100ea0bec036426d9d261a744908f95038e032c13684c9299a11a47cb8f9300f24a12136c4cf1f120bec1368f910fca5b5a942c03f122924860618f9912423e040ef8f850a82078c7c18075038e133c7c4805f03ce3e4417d88f711763e6c3208e9309b215cc287880511d2032c31c85fb0bfe3e5c48a95d9007e3e4a8e9c4d127fd248682280c31f3224847c2854121323a4a490c0c31f3215042678f8903ba07847c18f9b1f22174449049e18bde161a061c0c31d2508962a691d31f29030e2678f8900be071c0618f9d13c23e440f081e703ca3e147c08f832a2e3e6c03a92851f2a474c112928112263e3c2e38297088a3e347c982ef26c300fc989422581863e744f08f911f3607949428f9523a63e0c03a84cf1f12017c0e387ed26ee3e1c1128804a3a715442a48f9f23a63e5a112c4cf1f120bbc112528593c23e440f28f8300ea3e6c0f38f812a2e030c7ce84cf1f12071c2a685d108fe3a449408f8d0fda4ddc94249e181863e744f096baa3a711c418d49e1a3a63e040ef8f85038e032c05b842b13c207dc31f858693c3474c7c081e31f0601d47cd84cf1f120bec02f81c7106a20ec47b94090a9a1a744f08f94a5234df47c2528585263e1a8e9c4cf1f12071ca73422585263e32061d1d3099e3e240e380c31f2a1a8c26d955f05f63e4411287e5a6024de2061d2851f2e01e42678f891f36474c0e380cb018602f473a96c91f3e1f949a59377274e3e4c7c38037000a517423492610f12176c34e86bf0eca4bdcaf6834d05ea3e34aa38f8a8fcb01e42678f8900be071c06580b70fce1fb499f88151042556c41d8a6505ea) (ReplayFast.packedGroup 6 0xf415f821d00d61f9c3f7885510ca53fc15584bd063a101438e88f681f7030c1848f8b06223e7c1188e932cfe3e7439c93b11f0e217c25e86ff10c23e5c99f92a526963e4a05fc22b1d26030c1848f8b06223e7c06680bf00ca008c7cb86ff059e4d2c7c98055006a11a47ca84db0d3e09f46d140c380ca01b40618f9926463e5c1c780fb1f290e3e0618f9900ca01b42ab80cf005a290c7ce86bd284103ee7cd80c31f3208c474980fb09b63e740b08f9f078a0bcc749805b28ca1f9cb6640fb8a8e01e40618f9900ca08c474980fb1f3a05847cf82f3071e245401e85d2871f3a4c0ed8f9107a24e9207dc2311d2601b452180cf0ab23e7c34f82f3078a24da061c06504620c54749806d2cfe3e7452184e3019e0e3c2068f950e4e3e7c061855d05063e6c7cb836d078e5a6c2e880fb29da000c45287f105090e3e7498f9d0462008c03684bb1f2a1b242ad84c51f3e3e6c7cb827f04f205641c7839289771a7474984e304621c9c7cf855d097512f6176968a871f07647c0423184623e32142c4d900d508c63668a390462290c03686a10d463e7c7ca8307136108c611880671d263e5426d80631f023e6c2a686b12d8108c62e48f9f148601b41188f89071e4e740678f8b060a01dc98b8f91109a5b4c5328f9a84631b1c2e48f9f148601b49cd82311f2a0a1425e8f86846314f41818a43004601b448b855b09823e647cd8f970d0a00dc93c828104611a1603c8e930606290c03689171f32138c39b805b1cea01ac4bf87ef0fe24cfc7c988fb118a1bac49285750cf23e14287849f0b761a140af8f8103b224543f282f91f223e2c21f838707ae109a363c6c7147112f674984db007a14f4011806d00d61f9c44d8f9b097a5b04b4d96928d8f17247cf8e9300da0bf41c7939d1f164c5c98687e70d8e3e542a785ce8d8f3a4cb5b8e9300d600fcb5a438f85fa290c749806d019a14f42e78f95122e156c7cc8f9b1f2e1cdc2719681071e07540ed82231f063e447c583db2a8e086c7c345cf89b61f2a2e4ca431d2601b40a483071f32033c271855f0aba3e5425dcf97271622943f8890c87070e0c0c340a99f2a3e2417780610a7a008c03695bd1f3e15747cb8f9b00f21184b4683c5100e23dc40192f90fce4cbc25c969306da02a21e2c1cf03b25a547c240c3862a3e7c2ae8f971f365a3423080790432018429e802300da09a411582331f0e3e2c17682bf2d2e030c403880315921d0c42d932f29fe12e425d87012d26173c2e485d128b63e041e286c6881b3e343a1855f0ab63e7c7cb840d045608cc7c3952d1f1510362ad8f971f36157c7cf802305060f1c749839389c60e4a1e3c1d903b654c21c9c05b00f20bcc29e96af122a54f401b846924f10e0e1e1840c846b5ab40f4836d1f1a008c03696891f2210ac1c982351f1e0e0c1c2837d1f025a74aae956c87273e447c5807d1f06416c1e38a0f075a113211ad6ad06da008c1e18347081a2204441933f26525a741c98f80844b08d41c5828282c33e743668f8d1f1e05841478f89052a3a4c7c380b90ab2089448fc69d0e65228e3f580791f2d089610d82ef2d3105867c78f9d2daa3e743668f8d1f1e0a547498f87007a0bbc4508f850ab2008c2c3863f1f3608940e781611f02409449690211f2201dc03a81911f16554c7c148a181b215649be47d188d20c6a366d6b91f391aee0b48f8e8d63136c45088a525021fc423f800300d50f4642a86b107a23e2a358c54b2d7e08cc03c8023062a1ac4144923f071a557c7c088f703a23e0caa994f32cf20ba2358c89b00da39d434e86bd0d621aec7ca8461097e171c8dc8f81123e3e6a1e8c6ff07a25afa267d2ed1f050f46a7f85d2859f01b403295031f161f9c4568a43019e4e6c1888f8d1f3e1ce42a5951a850f073caad414981b6133a07fd4e71f11029618883131f1240947c8402380463e5416680a51f3502a69418e92814b02a47c18287014a0db401782cf1f120c3c1418e7501fe03f41e883211f1601dc0a44321a9ea1f04ad140a5859e3e24143967d1f0207640118f950ba202a47c180a501be4cf403b96ab1f150a1e7c8832100463e5406f967d1f020a1c9f1881f114a20641678f8903b217440548f8301fa0174052802f267a5a7c0078f8b097e0c2434e82830f0e0e62190c28700463e5406f967d1f024f8c40f88a5059e3e240ec85d1014a0c8425c800f26790a1e1678f892cfa3e040ec80231f2a1744052836d1f1e0a1c1908e931f0e00f403587f127422454452869d226d0c861478f9d09b63a4a16ac6a500290b3eb3e8f8103b2008c7ca85d101523e0c0528031005e00543528f9f029201dc03c8f8b1f2e0c342ae82bb030a14320a4d67d1f0202940ec80231f2a174406f931c802b228c00a84be815302a47cf967d1f02074403a80231f2a0174052814910122294167855d0ab23e5c7cd8f9908c21744b4684b8859f008c7ca967d1f023e6c2e881d1014a01d402e8149101223ac018863d0bf617fc2868f968153008c7ca854f01523e24b3e8f8103a201d402e80a5100e4be400c901f1d2502a60a4967d1f02074403a80231f2a02940548f9f1f1e0a3c7ce8e930d3e1f42054c0752cfa3e040e880a500ba02a40a488052502037c017831105060db40a0414980460b347ca40a982da59f401180a92cfe0522054d67d1f02)))) (q (q (ReplayFast.packedGroup 6 0x3e62037c005015a59f47c08e9306da01bc9818f8880df0db41668f95015a59f47c080151d264ec47c395091f3254cc06d8f8526ee030c99482350fce545c4328815028e171c9d58f9d00de3e7c364954a80df0054a848f9901b63e34a998f850e72248cb558f90801b0d04a9b400581520012005c21d2729001600680051f12002cb3e8f811d26016c9898037000600fc01e93191f263e1c1b680be801759f47c0801501723a4c011806d1cea01dc03c8075014600040058f8b1f2e3e0c9d3823307b6554c3f394f325da20543038141011a110c9f7400580de3e340528429037a3a4c9d380a900020012052c00d2cfa3e0405295c9000b01bc7c6967d1f02005405d8e9300b623dc40193131d221f9c42680050b8e4de413884b70d3a13347ca40a5acfa3e04749807700ea028c7c58f8314e64c0a037c00d2cfa3e0400a8e9301ae3e140e593031f1e0db421c806f00ee01d4b42406facfa3e0400a80d71f0a072c06d8f9901763a4c02d88f726261f9c001803f26f24c747c984d924c90036b3e8f811d263e440eb80ff2d963a4cb3e8f811f22075c07f806f2cfa3e047c881d71d26016c00688f70fce003c7c980a5006e00f47c380bf8456005405c80b501663a4c01182830d3a00d48f284691f2e0a247ca89371f390296b3e8f811f22075c749805b001a4c4a007ce93007e0292006cf912cfa3e04000800d001e3e1c05287e7261a22749d88f88814b4e9c749400f80f23e5c005967d1f023e4400a80a51f0a003c7c4837109e6213c98692810fce5714a1b85c72d0d003e00a8f9100de02947c295331d2601dc7c5800f000248fc34e8f8f051e3e743a184e300d61f9c44d88ad26861cac7cf40a59d2601d47c180012cfa3e040eb802300da10ac482937703221f9c0c3887f0786103a037d67d1f023e440eb8015016a3a4c011836d00de3e24052807700f2002c7c58f97046602fc7c9951d1f0e030e0a0930126ed02fe052800b00020db4b3e8f8103ae005474980bf1f1a036c7cc84df2ada01aa05fc0a500ea3e0c005836d2cfa3e040eb80151d26008c03680bf2a663e14215814126ba20740c88883070502fe1b6967d1f0229ec74987e7283902961b6967d1f02075c749805b11ee200c3f38835103202fc052941d1f2502feb3e8f8103ae0054749805b004601b47cc953301b63e147c6930f085650ac7c196a503e10296b3e8f8103ae3a4c02d801511ee1f9c05d80b50166008c73a8563051603747c7837d070a02947c3803d286e24547ca84e325950296115937e80df59f47c08f9103ae539c74940638c8218ea00ac0a900c63e6403780151f2a08c405f8f8905de3a4c0528f93007e137c48a898d00f21a7431940a5802a3e5423480a51f1601fc0318f99002a3e54033823100da030c2649519019e131c7c8830d0739030e00a8f950ab63e5c03c817309961a740614173846202fc7c482ef1d26016c03780151f2a156c7cb807900c63e642af8f9f0e764bc415e80cd014a3e2c73a85db0bbe5872052c0631f3201bc00a8f95046202fc7c482ef1d26016c03b96492aca200c34e8907267e50747c98469299a57747cb8f9f0dfe1cec394406380de00547ca8067046202fc7c482ef1d26016c036855700c6058452180cf061a3e2c03b80a51006592499f869d269649847c940a580c600547ca80670aae01b40b08a43019e0c4c0524063802a3e5474981730d3a49847c9803f201e00547ca855702e61a74264845900c63e5c7cf806d00ce09d405295191f161bfc03780231cea13f427c85fb0a1e4fa47cd81cf03aa3e147c1864f034e06220b9c0631f2e3e7c00a8f950aae01b40338275014a54647c586ff017e3e24111806f04620bbc011931710964cc445782af0786160c28784fb0bf605cc267427580c63e5c03c80c3046202fc7c482ef00c63e5c03c8e9300b601bc00a8f950d3a49849b08f92818701bc11880bf1f120bbc749805b2d8d02960618f9080c700547ca94cd0d3a02fc00a8f950462018c7c8806f1f120bbc93b85c704ea17847c04063802a3e54238855700de019c11880bf1f1201b4a8c8f8b27d6533434e96b30bc2018a037d67d1f0214f400a8f9500ce08c4749806d2da63e7c7cd85430a923e647cb9323014a4a4200ac015015a59f403740fb8aaa564200ac015015358c47c2815f00c757247c04015817e3e240318f99015208c41778e93004601b403780150b8e05641b6927e81531a940544015859a018c7cc8231017e3e24177801505aa02a635181611f3d01be0318f99046202fc7c482ef1d2601bc34e80a91f3e058416685ce815308c405f8f891f020bbc2a7904505a901be11880bf1f120bbc749805b00de3e7c352854f158e5b1a037c0631f3208c405f8f891d2605843518ac7126a3e6a031c4ab046202fc7c482ef1d2601b44b380a909b215047cf87cb0d3a03ec7c5807f061a033c0318f812b92228c03740fb817e3e24749823112ce3e7c25580a901f63e44189827d2b923e04a0a807d1f060724360427d817e3e2403b85411d26136411882ef00df016c03740fb817e3e2403b85411d26136411882ef00b601bc061c1d7120502fe11883151d26030c1888f9f01f63e6405f8a4f1f2902feb3f80c306223e7c11880fb1f320c3c7c883091f160bac7498f9d09c60afc13e8f87299a02fa15fc07700b6) (q (ReplayFast.packedGroup 6 0x82461d884f18d6567c49888f5125e22a449488c9189e17e42b8864903de26c42dc85b109d600ec2c98110936324b442e8c9b10ae321c1048c3b109e31acacf8c4f0ae21c445c6893111ea19240f78b0712521dc443985c71192120c62e94eb0206565c31e493790ae321c1048c3b10ba326c496959f126223d432487710e823c5a1b9c1ef06e524b642e90ed1935213e42e8c9b21da213c2f68c72909f213c42e8c9b0ee61e4449888f5125a2c1c42e8c9b0f2224c447a8857190e24dc3888649171a07a4b25493790ae259c643492d90ae321c1048c3b03de259c324485d8f7a217247dc4971cdd217654686f30efa4072104c8fb10ba326c3b389370c4e18645838c7f0412589c6134209841231cc42b8c87193205c44b38f3090bb2174496498d8eb6434a49bc937193124b61048c730ee6215c6438c9918fe18a44398c4e90bb326442e8c5d0c322a343888769125925fe30c9288925b4a245c6420987761e143e088fb125a2c1c64c89e513d2561c20c841b0412033cae187b3179215648c390f084130fd4197820908ad252e31383f51d6924b664c884f1932252c49492ff182e24b42f88c9a92cf15c4627494b8f0a326443b8a8d0ed21c445c692890c3231fc3e092ff21a61edc60b8c2707fe1b0249bd28921e124b63ba892c926b08b4884492d9dda313a491c2810479248613d827f0e65243630f93b892071e1c8508347083a3baa47dc85d18b922b693b8532914719b4a5348578f7e215a44ec06f171122163b4924e9103187ca43487f840e531a42ec70f1931215e42b885d0bee326a42ec85d182e4bfc3c38c3b0f6e1ecc1ff8313084a32644f289e921da56fc0f486592272213a430cc950e222a340378b8c90bb1dd464c85ef0be6313c8768c7318d63bb42c6892910ee232487a8c5d0e222a3442e9467171a1da461d948724b2309c583885f880256d40c9953890bb32643888a8d043e2e3242dc559004d215e64c861f109f1c3c62e484ba826009c9b7439d849a0e723fcc65d0db61a9a3f7c3f306523ed23e5c10d03351ce62b8923a8e6f186428184930a711cae2ac85868e5301dc42b472780a6530a32fc65f1f463e9a38ec35128510d6619b83588e031bcc4e046ff85321bae18782828c3b187478f46d98f361eb2360c1712b69083e10786c08d9b0cec48d46c78c3255da360c32f08ad1af62c6877328cd1aee2a090988d63072c0f946a38ed23a5c90b46a18f061a7e39787b28d2f019c8de46858c16063232fc0831f4642dc16390ca8c6700e402180451e25181ea1484c68ba700bc0198e79205212922e7cc4b091331042448c428b931bc480945c38a76186428685348b7f1f1cad245998f061eda2cbd3cb0f6d0b1689d8fc5058a45322b6c5492a51153e0e0804b037d13f6a2294ec89e702cc05e8216899f03d478e44bd87724f6a25dd49304c21a62255c0f10311103e07881dd0311103606883f9809602721e8d429099508ae13087ab04560f1ea628368874b31146374005800a197c1d286e70dc239321d2c65f074a39521e2c753250d0e9633c865f229d0e861db9180873b524c34b4393abfe4ee21c7c26500190e162098ff501ee0e9c1cc43838b321674977437d87ee46741b443678932112218fc3f129790c261f8952500a20e8216ac33f074a04ac1b342cf87f606fa166c33f074a463215fc3f7297d0abe1fb82532c010a4617182e90f560fb477b853684eb09d488787730e0a17bc705428b92960f7a13ec7051b2109d65478e2a80cb020403283111fed09066e187131c6508d603982ed05824bc2119c7f30fce2174485806b0ada0c7a118c10d25ba16e2115c495093a170c8cb41bd8eda4f320b9c49701fd05861fc94828283349469140ff8c4a436a05fc23f294d02d612f813706d102be01a92470922582a056c7a30a6602a629c80d5013502963b08759072d01be12b8ea680db150c0ed88f6804f0c4caa6402387ea114a00ac7a32431003e0f2922c80171494a6580211fad00162cb86d90b7e36b2001c00300163e240028f9105e25b2a002c00b1f120a2c007836d00163e2474986bb000602bc00a8f8d01ba0bcc17680051f3e3e2c7ca8161247e5ac434e8f9724724f92007c00b1f1259f47c08e930d76000c00a802300da009c7c680dd05e60bb417880051f3e3e2c7c88f9502c208cc26d9379001e1f9c9d98f82804f002c7c480032cfa3e0400a806f1f16009c490406f80de3e440058f892cfa3e0474986bb002a008c0368233001e3e0c942937080df002c7c4967d1f023a4c00180af01564a149d387e727ea29ea007c3db2aa653cc976861b0119002e7c78003002a02d44428f9905de3e3474986bb1f0a002c7c393770fe2231414b8f9d09c629dc7cd400b80060bbc1488f8c800b000c1788f9105da3e2c1798f9f05de3e24b44924c8007005400280032a1254ca001c005001e3e5c7c282cd1f2a59f47c08e9300163e2400187e7102a4c3493b94cd0b8e1a74b538912801f15247cd40039f0a002c7c4967d1f023a4c052801501ba00141668f95274e003c0018f9324c2111434e85c728124a04489400bad523a4c0528f8d00de005405c806d26ee1f9c3f7885510ca02a47c587f900163e42054c7ef10ca02947c6806f000a0b347ca923f249a1af47cf8f9d0e720c7c15e8240814b001400a80db2a12) (ReplayFast.packedGroup 6 0x18ac2b284ad0aa524ae3d28af891bf18ec78f85ed022a1e940f788df197a36043c6892b15f355ecadf492b8dd237aa46fc2290c7607bc08485ed022a1e9415e817110ca0ffc46f892b0c0232b2495c1ef02e2219420186e70dd224ac9a6886d10d220c447a888928e64664a7e8430925707bc0b8886507fe1e94495879512c31dbc3db492b83de0cdc4948931126620b443b88f5111e51cc1e79199086208740fc48df83de0cdc3cb8ed5125224cc11f882d10ee223ca3983cf0862020c7c7463b8bda08a42f78f1f07f618ec46f8de302e22d5246fc5ef0bda0fec6c18f1f04520cdc0868b6b0b1e237c3cb8929119207ac76a847d047e1a1c5b8869916ea19b477f8b7291bf1b9c3708b7100de2dca31dc5ef0bda0fec6c18f1f045204542e387a50c760ffc46f810d0c022c3a46fc2290b8e3c7c2f785ed07f6360c31d83ff022a32fc439c78d10e518ee15e933b295a219443c887b125620c446f87970f2a4b84341874704ea180c30281cf0a9218ec47288eb0fea20f451481f3159637c40378dee90e71e943db4865a9c210ba300c78d0f6d08a62f682288b1315c4374858889eb51fc3db422987ee0fb41fd8f8507ee0fb41fd87051f01045630083f307da0fdc1fd8115045217bc3d28865021a13d461048658b5a3c7c1f683fb0f1e0fdc58f8af91fc6163c7d9847d0d0e413c11f8e29103b196c34c460187da0fec08a86010bda2c72300c3f307da0fdc1fd8115045217bc3d285ed1a1213d60f7953906eb0ffcac142299632306c08685ed19e104561f983f70bde045427a83751e3e0cec3ba87950e0a24a44938877119221c41bc8601020a04340858c351866271461681710b1e07ac43995b5079e1b3422f862b0c5a102c114930a8c030fec1f98b3489eb0dd41f981150bda3e9a1bacf1f07e60fec08a877507ee0dd427a8b2d15f6163c7d9904f0f2a08fc33f865b12522cc446494d10d3113d60868c3c86eb0fcc08a85ed1a99045619d87750b8e0af4200901f249254e4abc8929124e24cc070942310ee236c438888f102e207492095b506ea10b499892fb10ca01dc0c995c105ea088c4b082ad09ea1804382858f2d163ecc08a501f8b8e100419d92492a7255e44948933039e0384a118877111e206492095b5085a20e403b82ed032657044b0862b03e5403e03d82e29fef1c145c14f8f854a3e3a7e2c7050e12317a7ddc70502213ed60188021027105563b0875f02aa04027d3c7051a953e8e0b88f87821a3e1a7cfd5ab2b693e7602a86912711218e124825500690c7618e886303ed3e6e94c96749f331abc92f488b885e222444588691256525a7cbd59702e2231c4679339126252441e54f95a5ba565a7c9cee319e13e4668886dd1a193e3e18a82e29f1b1004ada4d3f9a7e120c69d4f8b8e1a317a773cdb30e0a36d237bc6f70559244688b91052222426c4888ee69ed7121c1184c85990a2c0c0f78c369d271c343828e929e3f3c7c1fd83ed1ed53e263838eaa9ed71e342d087ab0f521e949b294d90f6e3bb4211860b0aba4fec7b594b69e3f0fb41f987ab0f4a3c7ca6c4f87a7821f2a7c2cf831a213e067c081109f072c940868c2899b71c1466d4f81964604346874e839d0620ba7b5c6bf0e653c8e671870719d53c7e3c287b703ca165a78ec28d1c9e0b8a78ac2fb05ee467a649ce4b19262e12789c2ed26353bde23e82309ddb1684a6c87850f6e3ddc0f2966e9d6b1e1475a91d49dd72cc40868d489d8f2dec6488dfd1fca395275ad3fb29b13a4e5bc81111ca63a467f28dfa9ceb05b43064e299846342c5908fe51a5d1d5e3ae87570ec64dea6c8cf6516f5363e07c96c4993303f40c6406780ce17b426390ad1932007c3ae8f01190e1eea692cf151c75326e3828d8e9933019c2f684c7018231fc26590ad0eba1d8c78087bb2b46321c3d183670b8a12743ee4c959e4638e2643c0cb019a03041a685e3084d31fe08e812d006931ce3838e2898df052c82e4c6b8392595a42dc0d910b50e161a5838498bb0724a854c4f8396051a625c4d71ed53116281964e988301dcb0b48958ebe225261dc5472c59309e06d872a878b187c1e24c178a82474a5e4c6c92d7902d61fb80b4971b036ca054b078c464402564c615272d29ee1db965094ef0e9cb0f4a73807201aa532c7892a5d293e2aa94ce9473064ca7142158c3e0852350c7bf0d4128ce30b948c881b06c4206440f8346103a507c0731f75063e0f1818e93d31bcca0d49e781aa58da4f2c3ef2455278e2a691d693630d2c8dd496787e64da249bc773206d22562d38894925b03c48c94861869241b210ac7c7042921762ab93ba90af28cc8ed4851a4ee111429b484fa1720a82426c0d128b109ae068826a901f014496647df8bda53223a5c1d12be51d1645287f1274d198e40c884d2d22198a220c04f08d614a42514435886a11043d6471f8eb62142321c1db231d164eb1192048223044464c42098c8618042b184ed2119044643082091876215c643893703d2164c0f6811110ae321c1048c3b10ba326c496959f125e1f7c18c872112ce1d122c9c857190e082461d885d1936213c635892d126e1c3c62e81ef160e567c49888f5125e24043b885690e3e1c443218b8d0a9a0fec04c86a70e963c12275c58d1e0904464f189e7100a23a4401880f10ba326c4968857190e))) (q (ReplayFast.packedGroup 6 0x4f74114886719ba4ce40f64115822a00242f88f1f028b3c8471d4115828a0bdc0f780090be20fb415e8171022a23244788cfd0c9215c493a4115822a0f2c119c10d2b2d05161e58115021a0bdc0f780091e3e17c41f687cb105e4aac465959727ba348208ac2f703de002478f85f107da17b46f68d1302e20fb41fd8f1f001217c41f982f71a2605141d6880b02a60db41e585ef0b8e1e9415e8865220e42742028403022a085c06880d9028e0cac7748fbd225620548918039046505160a28cc686b317341ab42f7879600242f78f1f07f60fb41f987ab05ee33d46ac8b2f1ad205c42f58d4727ba04342c7886710da4ad441888cf28d62b2c2db84ed010611f429c8d3e85ef3c7c1f983fb079600241f682f71ac22cb467985eb1a8a0d646ad8f6b1a710d6617b8f1f07e60fb41fd80091ac217ac6a28cf3165a0f2c77b8e6e85ef00241f982f71af20fcc004827505ef0bdc1f985eb1f4e0fcc17b85eb1a990bde1e5800907f60fdc1f982bd05ee17c4935817116710bde2f8858f0b5a49ac51b8d4f09ea565ca56947b118e234417b92b510de180ca3583590c5618b437e821d0e511736ac79596879717c41e5455382e23e321e5c3f707e617bc3d280091e3e320c64587850f6e0ffc1fd8b0b187e07bca8883f707da30ac1fd8b0b02e221dc46d83cb079a1d3c30286fd022113d643c83759196565a13ac7051aed08a695e92bf1f19074e2f68df6828b100443a8f8c80130024114410f8f0a11a4a9a84c8801305140048337021e3c7c3d2935310ce4ce41ba84f503a64b6c3b7827502e255ec1e541d383a61ba43d28f1f021e0514004837509ea4d4c4339339256a17bc847874704ea05c4a3d86050dfa391a27ad35310d22224960908f07fe25821bac145021e00249a9886f1266074c3c783fb0bda3b8c3cb92e10dce2d6403785cc83a717b40a2810f001208a49a9886d1062074c78f83fb09ea40cc1ba44f5821e05141fd8ee30aa50dd63d28ee326a621a44448b5306ea4b021e4c0831f8108a678f83f307f60514004810f0f4a17b4771935310ce4ce46a28b2b045205c40f6c78d03d908a69a9886d119e0cdcacb93491949074e0a28009066e043c78f81d3079205c411443c98bde0fec59e422984ea56820fcc153075a52d20e9c145021e00249a9886726720cdc1e583ff0f4a560a0cdc2f114824c94424400987da17bc0a0819b0bda043c0a283fb07da3b8c0048b1c833717b41f68145021e0fcc7c9400983de00242188f1711121d24b03400983de222c1ff87a5045200244b08f6c80131cfc0f7888b05e21a0c1e487950e920d5c436883111ea066c0d09475110e19240e985430a3a50c400481f8879324a4498882d10d223d40d0961b0c9214740fc422983de222c17883ed057a1e5c7b38929126220b447a819b0342221c32481d30086150c3a0851d143e227a0a2c10f0bde3c7c1fb83ed07e61e940a282291842306c60f83c90bda30721e4c1ef2b2e2344447878509e908a62f78f1f07ee043c1148c790bda31941e488c72b2d0f263d583f71e3e17bc0878145045217b43008c7918ca05c495a946b09da0f24494882d033e020c28b853918ad180663c8c650b1e11f42db88cf12620f266248796845317b40a28f1f07ee0fcc1e48c3303de043c63194990c921e14114892a879305141fb83f3021e1e941e481ef0f0a1edc1ff8f970c010f2696f882f1062232c4469597079218062f68c2e879310bc1ff84010bda180460542298e7a32020a2c3f707f62c241fb8fba822b0784ac1410f8f92054c1fb810f0f1a3c7c1fd8229022a171c1f683f3075a202c41f81e9079221544398171028921ce62386e70dc231ec0378c7c90ab05140b8892b1865051684e8ee901c2051401d93828793043c1fb87c90f1a0fec1f98afb15fa0f24495483f8f920eb40a9810302d5202e64c818b03ca528a3e4c3f7021e04543e48c130e1a30623e4c10f022a0fdc1fd8af707e617bc6048c1103de1e14495806f182a1b7460c410f8bda043a0f6d57b2959043e1f9810f03da12b67598d4a83db0fcc78f83fb021e0434596858f03da08a419b84ad047e1f2436a8797125223240f5847d0d3219b459a8eff16651f2634d96330d2a11f4599865b0ee226ea256c10d04524d344378933095a1e5a0f6c10f1e3e0fec1f987c90b5a04347758b2d0b1e07b459447c98bda0fcc0878d490e1a353237bd5b71c05154e5ae870516b508863868e5e83db1b9c54e9056821f07b4086810f1e3e0fec5b68f1f07f60882278cb6d04431c145b7410f87f607b40868957021e041c08185ed04520cdc08a878f0b1e12b43cb8ed5125208fc43b88c9128e07ac23e868709e2120424182210aa6173431dc66d0d3117361fd83f71d263b1a110c797047e24a41fd82bd0ee2246c32d82210d3225d43e4883f0489154e78f83fb07da1eac589897b16ee2d2c34c875f0cde19c49a78f5f22f2025c0c58155006913c61fd83f70b9a1a645a1866d1dfe2d02256c5ed07920fec1fb8f65168a173436e806f16810f261fd86e90dc22dfc0378d9083db17b41fd88df167607b43748b5c83db18ec3cb8933111e24a443b8229066e3b5402389271e3e0fec2f6811511be2c343c689631676257c5a982bd125607b443983ff295a0f2421680e3043a0bb4089880b10aa1f2447b86f709e2) (q (ReplayFast.packedGroup 6 0x180241fc17f107d18063c780052132324484c838304fe290c36a83ad213638647be9185231a080c30088ab0abe009a84dc3ad04fe1b54925892910d2269c696934d047e0a7a84bc12100693df613f878b14861b540a98f7d024a05aa7c7c121002d0e0e1c189a718df1e3c0024383870617165618b7887071e3c00290991c86425c83387dd075a188c3b586d50706218413f878b148617b47c78c4518fe4bbc2e283670ec231bc1cd50998dd23cfa84bc2af147d0b5612c82d49b2b36543748e42a0cf2dec6fe8fe519212fde3888bf69f1f34b470c90671c65133e267811b1f1d423e1dd8a5a8cfb189c33e508da57a04427cfc5951f3d30fe1098c3e8383026431381c0a0ff223c7de40238f8e0834011506d821a4b6a52dc7c714b532963138ca4873f3b941cf4939a85224e2833c17122854186ad48604a0bb105c48c83a90292113282dc3bb28ed26b609789aca0930c8c19580cea08b188c3b58765136e16ec2995037817249a2815c7b903c2089a814c5f3042d3ffe8148fff0a2614447fd4fffa3f6146c7ff5029a002482c28a91fca043105cb2e8e6ea03f1ccc3dc5015a3ce504234fc7850d3d404e97695ee9fef08fc7de4fcba0064af411f8fc182063ef27a1c77d0f7a40246c28dcd0b2d26462118990815f3d0c0574fbda9d640542544fa7a4aa4bd43dd4c7d87f631f2007c0150b2e003c3db43838ebe0e0a0f6c75f0ec607b27cbcf930416033c06a944a9b9b032c3994a37931a37343054017802e28da58fc017163d260600b898092eb005c4ba4a1f802e287a407c017101d218e00b886298ff005c63f4c6f802e31ba643c017190d212e00b884a90b7005c42d422b802e08aa1bec01706f912ee00b84ba8ba7005c2e944cf802e133a7c9c0172b6112be00b84ae9f1f005c88d4f7d802e5512351c0170d453dae00b92329ecb005c9914f47802e4dfa790c0172a39052600b8148804f005c01340af802e02ba78fc01727a53c4600b910c9def005c8e14eeb802e591a758c01729253a4e00b8fca9d13005c9e24325802e0c92737c017271938b600b932088df005c2374df7802e54ea4f2c01713c937c600b92249bdf005c7884de3802e471a6e7c01723c936ae00b919c9b4b005c89c45e3802e178a542c0171509367600b90aa869b005c1a643e1802e0f826c1c017205112c600b84b09b03005c9ce4d69802e5462516c0171459358600b94628417005c1054d59802e4972067c017019d00d600b80349a9f005c9234d49883a504a69fc341076e4f6a0fcc347083a07e2479c5a31a7e23ca6a2c7070e1a36a269fc77328dd34e61d689029a4f55648af860e99fb522ca834cf3a12e40aa678c3f529551a06a1c860e8cfb005c04c94eb0b2245d499081c28cf71dcc2c6833b0cfa19ec34089ba8cfb1dcc2c6879112522324366867d2535337600b87830d423f2a663c12729d532fe3b6833f0c0d32f61ff94ac995b0aec884830b0f6932961fd809922ea070c27690a699330fcc19483e702ca115a5decbbd0e1a1c545e14bbd977a367a645c3b30652094c15148b3809e22ca63ec09905cd31e61f9845698c70d3c0a6884898af0edc93d4c4b82060032624c7532771311e1f794ba934f1074830439384224fda0c2c017228d060e869875307d2269c0c28183072530fe1dd844c92934b24324439d802e0e72098c017129252841598974823f005c098811e985f00bc1599244985719847584c2188b6122a60ec3b507e21f1c1098450983709841744c158c3e4522605c3bb05312ff61f8816517f930261028bfd8f82115a5fdc7c707ea4cb20b0c13502c21d8cb054b739df63d4c3208f5096d71dac9c84b558c2e5302553c3ef154d291e39987b2948b10049119240802f005c5228a4689530fec2544b538f7e44f259cc401085d2cce0e781f293f31d941ee95e2935b0eec4fc831f16660f9c1a28b39215658bc386871113592cf65fd87171b9d2cee0b88f30967327e43b18b070fb9083e1dd820e8bab17547be9227245d2cce1f8812f076a4b444d14b3186161d5a2eac5d518963dca597c12f165b0ed41f3435f892e188c1af490b8a26242a595ce4f05c12ca66ce8e531e8e397258fc07d1d11173e2e78c670906316258cd005033245ba589c11505d12c3eb1984a4961b3c042134b0b9b4a1c146d14afd8e0a36aa3a4c6410e912bee1f683de953b14fc289857326b6022a51bd2470b89287e89a91b493c701d44f149918f7e4f624c0c76512eb16a42d3803492c333bc6bc84011a6d257ead98b8092af151439d8578925746248c186a522b1246e3f196750d31237e379901285eb14c4a2c40dd84220372156c0b70172089c3dc422384460bd4156488b94724b3ca874875a3363dfa439c06b14e600ec00143e787ee2642145c28b07cd21964c092f5072d21562ae85089093061441fc5a902011f2603a93748e9314fc14393c68e8f07941ec966e8e7f02dc06585868e7b1daca014729839e076485a46cfa092000a341c1bb2bca063a315c07705da200a301c0db0b0d18063ae87610d9d17ae04c8f5e8b6f41fc5fe44f5a536229c27243cb87f62e141fd8ff685ef1e1ca08422988464f620f6c6070da5074e1a593b4822b17c41fd8009022a2e1400485f107f63fdc08ac5ef00123c7c2f882f707960fb408a8d2703a638b40b887a5021a) (ReplayFast.packedGroup 6 0x53ac5df4b0b80122c2a761c3fb1d853b9e0048caf066a37c20aacd9500121b5437386e90dc2393464b8e570ed2494c12b8e6b0d36196c337847d02a937c6086904082ab040467483350eea38045218abf13761e542c6858f1252387c71b88c90c3616e40818ee702aa37c40498c469dcf0af415492891ae53b0e25482e901264b9a6cac68f1b0f1b840048da296832d0436e8b44995f040465786dd1965338e6c386dd1b152afe89e8e0080132afc03780091e7d327e1288d4e9777167c6ac446588ca2eec3848bc088cb1c2c38b8d7a801300242f98464837b338c924892910ee21a43df81bd290e32446968c9f1e6a064ca694d9182222e3c61e82a71851322e3a39410957f421c36a8009147e19b497e446588ca01bc36a8465001219b497e90868743096c1d04abb84b6553a232c6e90dce1a740808e5119c6365451f82bd08ca35bc1548d2d249224cc447892910d20af455d8abf1a7e324480192bd047e040c5978b7b18973ef43ee4b2fa49224cc447893111ea1dd496081ef080e102478b86490aca4bc2154d2491266223c49388710eea10049599451085a0aa4946931688cb002437486e7065204046718775165e32443ca892910d23f6c1dd86d50545045e08b84651ec613747b7443da36e3d4426d920480130024037843d0d1d2ca63b4890c90ff40540bd85969017504c10a8e6e8d1f44ec3828711178110f621e86e9047e002408092431f6633ac3858b9c887b10f4004446f83d63202004c1010f1e002479f86e70dd22ca470c8dfd19c611bc6b79249125224cc43b88c9111e28fc2678c9107ee094c7ef8d2d18964b52237cf3f0dd21b9c36a87c1077628fc64583f30652115c102906687070434aca42a7854e4aca004cf3f0dd21b9c080878f148628fc5948dfd0d1e3cfc37486e70202338c0048a43070611bc53d8d2d1ade364479a81ef0bde390a347cce300123244267846f1add133e19a877524923f947d995a112662dec11f8103111e3ef43e9446f8f82416c107869f1cdd0e0e1db876d068249ec8f4824b04b2133a0aacd310dc233ea080c38302aa290c36a846f25d209741268d4f0f0e1da489b85e318fe0402237c38302aa445c24b843d177d04060a58765266a04043478425083a2d5407f818a82ab0e0c237815488c70feca4443998cb2531c3d582f505cd05561c1815510160e642318bbe8733097412b83ad0f0e1da4521890d10fe1a3c24985e3226e1d940a5917721a20e640b58417040e0ff243fc769121a1efc86d83ad0f0e290c36a86930ec23ac40a58aa7073209ec20b841d1f21202e1c181550f7e436c1d684630f0e290c36a95990ebe1d843378ee704f61edc20b841d071a202c8578ec3019e1ecc2ac855d177e1efc43f861f22021964a1c8165020142be3df90db0ed2290c36a915f121a3e466d2887f07f93b9e1d694da82ab1e3c0aa85f89d870cac151446387061b543c3827f02aa374c2314def81a60fe237bcee70e1e1bda0e2cdef0389374e33695f508d242ba6e8c0351d6244d2532cfc502210556532838302aa11bc8774da397fe368a626c497177f287c37086dd2299287e6e88dd31cad05562f681549017445c1c141559d860e0c3b48a4302aa095c12e824d0d1e287c89c85e282ab054c1d68ec3070629941a9878714861b54891849b09261b1c88086951e3e2a9c20e8e4f177e31f4405815502063b8c7c883372b421dc470086e91899448e1c186d52245457e1d693af02d60a7c151827b24cd448e0a983ad0f0e1da434a92e7295e4b8c029804f082e108c20e816b05464dec933800905cd3b0e1c186d50d36095c84383830daa1a6c3498a650cde290c89b87871d8657749a787a30f6529961c187690cda464436a827f14ca448a877d15f0dba43ba8afcc510dc2325a231c3830daa118a8a6d14d1b5145662cf9136a29f1c2c5c74e1d8e0a38728a6c7091af945264ba860aa28f096cb004bff8e0a1c445ff4dd18e0a1c3c6e844ef98be04442778c80a27b3f945bf4bbfa27a1b743748bbea27b368c370913b9b521c2c5e151398926421a89bc25d049a00d2891ca430daa3a9c832825d0069446e2bd8658a22f1b5434d51118cde19c40914da39cae1c2c600443d8cda5662219c43308792efe6d1870b177d4436090960a829f053c1ca4b4b83de4662577caef0e2e2d2a626cb411b0e3f94626446f94861b5419f846ea21316ec3b2510789261a4a880ca430daa360e34d84931b050d7e974849706be1a4c3388c7ea1e3508429a50ed8176032c10b50db8f0e10943db50cb8b1a523a85cd57b258142de30a87aca16b007404f454f8a9e027caf750ab8b42472a853d17327f6184a84dc76b0b361d9277bc76b1a9e3bda84cc423019d04de08a82e6824704dc0914f9588d242b208fc11f038902be09480ae9efb155c303438387061b9c79f4cbf8e0e380a637c7071c412256108802687070e0c2f7878f112a0012091c1230069225684c889507061e3c3508c6f0be63b1a637c78b075a09fc5538a430daa0b5465f84af25452a9e1a59326912b31bc52183832132386413f89a11922225471989910d42082c4d385f31a5a37f47ca8103147e53ac3ee489587061efc3c586d528223f4444a83ff1a5a492caac892902da52e2455c7051bf514163058ac9128214147eb4601883a2a9a1c1c3831342)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21a495e8103099e4cdc11f82471022002499b87750f2624a443492bd008e249c438833506f224cc447893111ea20b4382870b0e122d045a78dc9027e221c96081ef0c5e18a42038dc309d2227c6c348118eea08240048793125221a495e8103099e4cdc11f82470b5a19e40c882a70dcf1dd40048793125221a495e810311b61c143849087168237245308d050262370c2ca912f24790a9e99b87750f2624a443492bd008e0cd4493887110ee0a9c2008f8d25660ddc073821d048a204408944cf97762cdc3838705099e1b9a5ddca8d0eea082400487931266223c4948869266e4af411f8103189628fa59bc5f3147e2a343ba820900121e4c494892710e20cd41bc82bd105a2cdc79f8705157a2a94561413f881204fc1bb4b378eea1e4c49488691266223c7e587d2954b51d459742bfa5aa11f408182bf0d3108265db82091cf5097e130825f001a040c4cac11b0b7211f425d4209954a08243ba80090f2224a44ca88c90e0a353496a8103166d0afe3b082be932b04bc4ca4baf892e2d524cac0b50e162ebc4ca822b892e40845838bbb089102d611589a504c202d415f9221093a36aa552c0090eea08243c88d53125e240479f8da118560aa45524b87825e2cde1db83e6841308240048add138e1dd43c8892f12022cdc6168c3d211e1c440378b86966f1dd43c8892910d24af48018103047e091c0b049c79ce21dd43c9892910d21c1459b94b31a99082656e83a10411190e2498daa8b6b44dc753420984122b7400486430b6a2edc10394eb02c116d63ba8791124e234c4978901125223244348103024a046495e8c31138e30b42c68eb10b6a11f41b786930dde30e2321c5f31d650826104877500121e44494886915ba190c6a38d510b1a30cc0128cf50d9a19846b19107074230d2619cd510eea1e4469d892711a624bc480836f00de358a321c00904123acc38281611aae16347938bb684132b74094820902c2125c1238135047e190a104c0090eea1e4449888f51252236c0948161092e091c07f813516aa08fc2c58fb3186630c43148208a273044408191be996f1c1c65b5135847e040c1235123956251d44c15117848e529c090c13302423ac2888c5911b9e461a886d5c106ed2f365f9919917992ebe3858baea20f599c8014bb78e0a1c2c5db510389aa3d52880ce651bf50dbe2c6877506dd1d4638295ba86070c0c141436f8cc23bfc25b86ab06de1d420b0c70502c143be5cd871119d5425e3128699289e43fc3378133212d437e5f190df1a3143463888e50a15f1c3c6bd4d538e0e354a847cc31187230ac61e5021a94e59a48888246954b1c1c6b540b587ee2a9425d86990ec202d2540d08f15013b9e4da8ee6840318541004c8b882a4082087c10f22a5174e01585d280c7150c03149ad87e226b2566c75d191504d65668134a11f1e14a9a4c458c323112833c7bf21b53dbe337910696630f5c5984d8f8712363a583c59d160d3cae073941e83cf079c8dc4f2383aa549a2e9c01f0ba53bae0e7941680c7073c03146118c223baa0fac1cf03e908ae4d2822a8977269425d4f119e563c42615c77718552bb6791870d1edd2aee900920909a2483a4d6c3b3157626b20f6c75b03d90aa63b6869d201601bc1fb8253055e29ec1db8d3f07ce040c5769051121a0af48338e5f1b423c8c3ba82a90f2a1c1c0f78e46a0cf1c343828d2b16f235b46708f371c8141461db8d3f04a60ca49de902d9c9e0a6256bc09115ad3dfe914923109aa3dfa7b0d21b1ec2135490a4fb98f121d847dc8daaa04f025c173c2e905ce405619182ba837b06f45bd4c8b8ec6322caac4aed95da402eb358a3e8e5f1cbc7494fdb89d2334a7dcc4c30da53e4612c805306d506161db8dab030932961068621256e03c4af74c4788fa3292098c61b188e024c09844cf9ca235bc6fe84cf19210aa67288d6f055234b27b7c70519c13d8e1949086830b37dc0178184853b0fc451f8d3f04a60ca414e4c9f8f4a0b820b0c7091a8504d609a81612c16099464f4ee78d421efc78187311f253b0e16d94ee8f2b1e5478b8929062a20b480582e89d732c5c5c08af3166e437c592431f84b204ac18f4ea19b861c2471c4d9580de421a6c3c16d0339338e2c68b669997040c5aa4caf995e1c2c5794caf8f5e1c2c0868e9917392e665cc8cc488a74f242294ca387e60ca48474c4d8ab22c325dfd41329024dba5cccfe5162d2d066dd87091c412cae19a8ca295db01bc3ee4a4383ce1eda445c5ff11150a76595829c84bf097c095800c909340b47dc8ea122051ba630c84208dcf2bb48138fe5191d1b763b886dc8dc31d7c8868eb0869f0d3c42446439f6630d2100c2010cb105562a886428247048c5cc87071735048e385871519c100263c78a430daa00240aa80050dc232bc3ba8d9524a639ac93187610cde11f415f810302463ae467146e180121e3c00281550202290c36a86e90dc233a46c392531cd6498c3b0866f08fa0afc9248103024624a48288e008dbb1dcc3ba8cca82ab002436a81550dba3cfc3738257189a1a6a585c3fb23891b9e34786dd80121b8437486e71c9a055436a8d8704ae1a6c24b8a1e82ab002436a8d9502aa3cfc8778ce304ae1a6c23e8ee716823b0c18a832916161b7469e80091e7e095c36a869b08fa3b9c5a08caf0eea3c5c74c81e90206) (ReplayFast.packedGroup 6 0x20b46fa8b5d18da07bc99b92c11d7e08fc1ff831505d2020c04b819d041305b49f8820907c10da615f8135022a00341b4838f824e06f21b4c161001a002409a82bf0bda04541b489d10c4e1dd43c98933111e24a44348fcb10ee53640b68f8d0e0a30a21b4c00916521dd43c98933111e24a44348fcb1cfa1c141b4437dab2e07ac0818c4686d332247948c80857f003409a811502c20da41be82bf0eda243437342bf86fa0da40b08009026a17bc15f437d86fa34fc1c743c78216022a1c7c3690eea00243c9892910d22b0ca598a8c86fb04d42f68aae86d300340b08a7b00121dd43c98933111e24a44348fcb151909960f78b3881db21dc2008f8d1e6a072443b877506763e34132837701da163c9b6434f8eea1e4c499888f125221dc6328d09099e4cda15fc1150eea1e4c499888f125221dc3c785ed0e0e38a42008fdf277e08fc99b8c8482c32edc09a800d02c2045456e8251934a06f4095811b0976124c0c241bd84c20da40de82098ec2031a0e2c103025626520dec261134a0da41be87611d2d05feacb81eb020611f41e34161976e04d400485ed138e04d40068add02c205d608a8b2882c304d40068add0bda002475980c50e0a0582062c62728be02643b481152156570c2d0873713a21e14a6c80c522e202e49bd81c5101e31f20b0cd671e52357a062c099022a570c4e8817f0b0e031473f824f2221003609a85ef210e05849248933111e24a44648877026a1dd408a8175037a1f4c13080b51fbe1c14384820904a207bc3ca8103001a3412128cdaf157e33fa104cb1b157e2d220dec175169e17b409a417594f63f14004813502c205d42f68115249224cc4478929119221dc4939337047e3f7c37b8709037a1e24336869908fa4a6473c81eb217a1da42d089d122f906f63828a1f1a0a198481a89d10b1e370a0bac1350bda04540b092491266223c494887710d200247f087090e0e316419a9337257a08fc0238103020e3f7c3838a5314aa295c0c892491252236c493877504a204c46df858f0fb2199c33486f90f9e51ac41292c502e9047e1308115024e0da43b08699068646044d285ed0c3650fc23594c902d2047a09fc207198d02d609780b4826b2b8c0de82bf0df604d409f876d0eea082400487931252232443b90870c3e1c2c38287af2afe2f8c579929b25aa11f4081885f17560fac1a08abf071e1eb494a80ad02da53e4276898f069e140c6ac4ae3837a28fa55ec85f25a906f637d8135027e08240de877500121e4c494887707ee24cc44782611fbe232455e8b290ded2af613082a7157e1c1468c41bd827e0afc37d876d04121f7430f87070e0a06f24c7c77500121e4c49488db0f5e51ac5f542518e0e094243fc7bf10fd1bee09a813f0412002415f86fb157a2cdc3ba8793126223d4494882d0e0a1c2c5738ae315d207bc44394751e6a56fc78b86490a86263c204840725e12ba63858bdf17462e92571c70b15c62ba45d1c58d04c92b9e5d18ae71e6e2f4a59bc209027e0afc37d8ae584b6315a55fcf0b001a040c095811b0b723ac476d4abd8eea1e4c499888f1252232443b83f704c23f7c69f87051a223464153c261054d1bee51f8d3f0dcf1c1c3828ac3157a3cdc69644cf847e3f7a132c77504c90afe09f83a1057d0dbe249849b00690afe09f8a7b147d0a9e15f929a84cb4acc37d86cc84a31c2468041358be604fc09782a7026a4084b348623092e09441328016826b082409f82a7026a04bc05a836f0e161c244f68ae51e6e2e821b7d2bb027d04d609780b5218e04d2153c13f170e28fa09fc2a71862133c153813f00de1dd40048793125e24041b7870518650dbe6308c6d18d230ac62142a7966e133c55f86e7027e08240049337047e0a9c3d78ea71fca0dba153c2a71fca01bc1b7c7050eea1e4c49388d3125e24045b38b4506de2dfa153c06f0cf20a9c616c3ed16510a9e3ba8793125221a495e892f120221dc153885f1f0a343467c8c2b1a0d2cde55f86e7099e2cdc6168705163a3642619c7750f26249c469892f120231d4628836f192d30b626786e7157e2eee1fd8b28966f1b9c2678abf027e08243ba80090f2624a44348933111e3f2c5dd8b1d87de2ca255fcfc5157e04fc59b42a7854e2c7255fc6e7099e209e84386210ed20fec9dc46e7827e082400486e7185a2afc4138c318e0a453a413c50f057a1c143ba8793126223d449488c9105a27ac5848c8918ea31b44f781ef110e4b5494d8f352b7e192447985430c6201240828407100a227c413817928e52afe616813f099e08240048abf165f1c146574abf8eea1e4c4948927105a1c1489182bd0eea21c419a837900de2afc3309035165e3f946714b2f96ba37d45978d8a985b1b9c09f8009185a30c401287051b2130c63828c8918ea31b42c68f26985b1b9c09f8775041200243c98933111e24a44348fcb004a2eee3ba80090f2624a443b87050e161ebc86f8bab0b1a4acc37d904e8dcf04fc3738b4f9f8a2cde38287090dee3f945a746e7a10e0fec2678775041200243c98933111e24a443b82571fbe1b9c7e2413f8be604fc2678775041200243c9893111ea24a44168fc50c46125c59b87051612322463a88870c5232042cd8b550206204259bcfc5092e59a409480ff048e2c1c8ac48119cea398a09fc5f30eea082400487931252)) (q (ReplayFast.packedGroup 6 0x5c40c98beb25aa511c5f04135826a011e06280b5001a1dd40048111066a011c08f93370f264b6c11f89290206091c43481610e221ebca598b8082c32bc40868bd8808f003408880b501da031433c8009023e424c0238b1d0261047e05a908681db02d40068161023e03143ba800902de1e4c494893310ee223c57281751a4603b45f941758eea00243c98933111e05d43888b8103de3cd4699417597520994578412facd204ba0b7c0b5001a424a097c12f0455058608f81358742031208fc11f001a02d40888009018a19e4849804702632ea43888d32808f1dd43c9892910d2400c499888f10ee2914023411f801a02d406281110eea00243c9833525b6040c4948869200608fc012811f126223d4098871705921c4409a8247170252cc75f8df2826b00244f68ebf169904c65f98af11fca07bc5ec8247179a119208fcbb5166a3f946a58247243d03b62009241058610b2062ca3f016b00343ba8009023e04c41fb80c504c202d40de8d3f0206046c09584bb08fa03b43c98929126621dc464888f1fbe16e468740ed816a00246a5963d0389031608f8131018a0fdc3b6890c818b04c406282bd001a03b409a8b8702c21dd400487931266223c49388711252232443b81751be6348c19d84011f1a4904a288377085e4b140b782230326216496a884682eb00240f793bf08023ab20b0c77500121e4c4938871125221dc5bc8b5b16460cec2008f8d2482514433d8377258a039c11192c7028504d669f8131823e031415e800d0eea00240888335026a19e40b0813125b605d40238c2d1f01011e3ba87931266223c4948877266e0cd496d804708024904789842c82eb1dd4006800902621e4c499888f125220b40889337047e0cd496d811f026a05840ba810d1be64b0475f83ff08020c5468783ed05d2020c04b820928e505d63ba800d001204c43c9892710e224a4464887702224cdc11f8335018a4b6c08f813502c22d6c0ba8b2308023e3479a82a70dce44320bac00d018a047c088813502c22d6c19a80090eea4b6c3c98929119221140819337047e0a9c3738b65099e2db2098c00d023e0444062813502c20cd43ba800902622cd20b0c3350eea002496d91351f6504d60068111066a03143ba80091b4e4b6c09a8aa9021a440209acaa90be61dd40048793126223d408881351c8207bc75f86490e82394209ac009066a1dd43c9892710e20de4494882d057a1c3479f8aa51c8d04c68368d4a823f00343ba8009026a1e4c494893310ee2324447811f07ee2e1c3ee82611fbe04c46d98abf1a0504c60068775026a00243c98929023e1f7443b83f71266223c1308fdf0e1e34cc69f811f8eea00243c9892910d20034088813102c2003406281310eea00243c9892910d2047c08841318be604c20b0d4b30ded047e08f870f170104c609a800d018a1dd40048793126223d40988b4d1b8e07bc75f86490e823752098c70f1702391c3ba80090f2624c447a81ef233236a208fcb4d296636ca062c00d0eea00241fd80c50f2624a4499886910ee223c128811f0c4e02647e581c3022205b40de8f8d1d5a53ac0b491e8823f047c1fd81750fb9047e00680c50eea00243c989291266223c464887707f604c42f687dd02c236cc08f8111266e08fc7ef86e71a0627446e0411f8bda36cc1fd8261023e05fc6e0416194f61c3c3ee8131001a03143ba80090f2624a4499888f10ee0fec0889337047e3f7c0b086e71a66274471c41618bda1bda098c7dd02c20314006877500121e4c494886904a224cc44788c910ee0fec12f8111266e08fc7ef86e7054e345c7058a8b02610a9e2c686672535097e3ba80090f2624cc4478929119221dc130825f054e3f7c68b42518206049c8464161818a00343ee86f70eea00243c98933111e24a443b83fb025202d40889337047e3f7c0b08dc71b7237546bd8d030ae224fc94f8dc082c30fec93680090e1e2d047238d33218a04c494f8e38818b00343ba8009018a081c1288135801a35043878d74818b00340048d75026a17b46a58d650eea1e443878d4107f60264782870d1ada163c0628d5c826b00343ba80091aaa04d46b2820702c2094609f913929d505860068d55026a35941fd816102eb1da4b324161801a3f1a09ac00d1aea28c41fd877500121e443878d410c4e02642758d4b025203b4085c247092e590c082c263002d03b66d3800d826a17bc0768105001a1dd40b080090f2624cc447892910ee042c572870b0e0a3ae45d5826517e9042e076800d026a17b4382870b165e2e3a076c1350bde04d42f6800d02c2171c3d78705004a06443ba80090f26249c43889290e1603b45d54105947e00360068135022a0afc1288009026a058415f800d06d205d42f68115020a1c14085833d19122c2479b8c28867b1dd43c98933111e24a443b8869266e4af411f8fdf1f05042e3ba87931266223c1a78b5d04ca3442082c70507c21dd43c98933111e24c447a8929119220b4493850f0b8e448c37d8c8913d62c2444381ef085e192420484070a8620249c388eb0c7a163cacb8fe302160414240930b0cd20cf43ec46fb8eea1e4c4948869266e4af4a59823f0206261437384cf16dd1b9e2c78fe30ccf413c23e881c899f1e142d0861918c650fc8648503006a025c24d805687c317b408a87050eea1e4c499888f1252) (q (ReplayFast.packedGroup 6 0x402a0dec1270f120ecc1f8836b129e1d8c23341a1824e17c40d083b306ee0cfc093878d0eda50a4184952507e2092c0de95df005211d21bbc1a1024e1e3419f83090afe0fc43b69147055e06f437a89ad08960dda0dec12704fe0b320d0c1bd034111d63b6928b08ea37da0d0cf630341119e0ae85e688cb253c14f834305050ed624f83b4834315fc1d989ad08ca119c4e68f3f093e1bd40d044678766120412d86f5109e0a84187846689030ecc4a7829906861bac233c165089911964d189ad0afe0ecc09383f108ca0dac1b289cd04b2127c79f8dab098608aa232c3b317f9114e7c88696887b1abc945442d9d3e584426a8fbf000610b40ca9030885b40f426a903e827b00c42524127827a10b43e28126885b04f421687c7024d10b64d685f88823155c2c344098abe3c02132cdad1afe15bc6cc4127840a049c13244079cde114a09ec9ad02790d4e1a98f1a87c33c2c35643b584563cfa1c9c2c31e7d0e3e311853886ef045c5de4353a35213648d6429d80a61292132c3b507e20ddc2284261a3c2477c26a8f38827f27a451f413d827a0ecc09f85f7183a328c1329525251e0a7c1a182610dd5099609e825b0539098615490be827f17e409e89e9053904f61d983f1027a54944d1831f030a0994651813f078e421a09fc38f04c104f62148353027a096c1c7813e84c30d4c09e8429027d04f61da826107e20e4c4a79419068604f415482a3053e0c9c14143c7892657f209ec261071e0ed41f883b90f8e296c60a813d210d0ee63c785f88727096c130829d071f1e3c15486f486f3155c301412b86d604ac93d876d023e306c170809d01724dea1bbc3651b1e05aa1b4c5312bf10d3e01d803900050cf615086eb089d045e08b85d486771bfc22741a183420cec27184dd1e950cee7aa84df24010b0e21e82c28457164c115931f1ea10b0e7aa920f09b2482215fd54b20110a9e30a8d2684c3099438285f70e0e39543e383f1076a296c09e870b180d04f61da83f1027a098408f832d29120bd473c927b12cd09960de85f884bf15ac6ec42518c063b6422b422bac1a13447a5422380f6020429a413f827e04420e2c3070e6504fe09f83b5037a0714104d0bf023e4e120e2ca95037b27a41da87c5193228fa0d0d20f1ea213848fe417f890613d209fc13f1aed05be3bf83b9214904fe7a289e91ad904be25b84f48247186ca444109acd2125c370410591da1e4a076c2472cd2125c31192211ebe013400b9643013602ec06a850d254102fe83387870c2a02fca8386810aba142469380c58062061a05fc41d05ed02d63c3950680db419c35089911b4a0e4c0674047988a178a006c0b5001a05bc65c8047018a02fc8774047801a02d40768b15008e04442f98fe51985011e00680b5195203b458a8cd903de05fc023806d025e330c0048797125224cc464888f020a2e6c2338cea820b0fdc0e281bc80db011c0bf800d016a32a40768b1519b207bc00481111fca330c2f68497023a333411f88f31ece332c6694047801a048c00680b519b232a40768b1503de05fc67080470212330c28782bd03de280450180090f2e56fc494893112660ffc41688c911ea223c32486450862150c0ed82f100da20243f988bb11d604140b687fd19421c340b885751d5e18f2084ccd9001217b4666877319621e4449888f50c9215c4675404782fe143c00680b519b203b458a8ca902221c547f28cc303de280450180090f2e56fc4948931126620b447a888f0c92221c218854303b60bc440087f5008e04242f6889f199a51cc479816d1fb503b600680b501da33ac0bf81a1027e42ca0d0c00d016a03b467585f3198605fc103811121663fcca75417f816a00349d440ed801a02d467590b3018a02d400680ed199a05bc65c8115071e02d4006816f197233640768ccd0bda330c654800902221e5c7938ee312661d3c081888f1fee3b52076c00d016a336400487730f2205bc65c8ceb018a42cc1fd809901da13ac661416f801a4e8c05ac16f016902fe1db811e816b02d406280bf001a42ec1fb8b290ea102d6006817f016a1c1458b8cc5199e3aa460c40b5817e02d4062800d177642ea0bfc5f3017d05d618887b482df17bc05f411dacd2091ca53811d025a3ac208fc3f7037a2694130813d06c604ac32140bf801a002405a80bf018a42ec09783f7037a040c08d812b097611f43cb89290e0a23242dc8cc4820b07bc73183c7033902fe0068cdb023e00343828c190012003405a80bf0e0a32ac0828b98826b05c420841058f2e24cc447892910d233140828c18823f003485d41059e4e3b8c3a781031fee0d5205fc00d016a0314b3484970c460024385811f18222e5cb218105020604740968f671d6202fa08fc00d018a1c1485d8009001a1e5c494882d016a59a424b85ed0c46590c076811f020a040c08e812d026a3ac46069495294d0416082944e826b1dccb3486230206047409685bd1d62529c11f8f6d15ee07bc40888f3181d047e0068caa81db125c311812922ea16449108b55219d03160068aec816b00343a840478f2e24a44168f6714820682006c00d016a0314076804702de047c09a817515ca04bc2f7877500121e4c49488c910ee1c443d78b811a662af47104175825e1dd400487931266223c49488c910ee2bc45ec8ae5175210047c6842f02da) (ReplayFast.packedGroup 6 0xb9a052c29701490d1633d80090f2e24c447a85b90f0e17ac15b83450d3219c4337869f2b021a5c63f84548d3f1c3c384895f1c8e35d40f786690c910d1633d8a1f210e00243cb892f11521a7c2dc87870bd60adc3b4847d093a125437086e72b02178c34b87a5068a393c2dd935108464dea34bc933111e1a5c382895f1a8642e46e446e78e1e1c245a08669247636a2370c41d07da3c4469c46c1893a12542f191088aa7012c2a9469f8bda17aa34bc933111e371c6a090b916991a0e63f8b548cf717cc2f5461187da107430889028bd702b400485ea8c7b1654a4745af8b5e523a2f5c6f714ca153e321863d12bd142e102845682431d7c090960a88ab1e8ca27439fa16a0e7a227c20d0c420fd42a74413a2ee246a15bcf63056d029634c869b051a0292206c16b02a617e21d3c34912450ade3b482b7074e18949449086874f0adc2dc908707e60b8428583f305d2104c1d38455089a2134206944e856f0adc3c7844f0bf116fe20991d8889f16e4227908707e60b84285ce4f074e0a62227c347082643ca15bc5b90b7e0ada1cfc20d0c42329480942b78bd616e43b4869b0d321d843ac8671056e421c1f982e11c9e4764b1442b78f8e0fa42098385056e142c1cf828f089d17ae2dc85eb0b7f0fd42df45eb8f8e16e42f590868b7f0ea452d42b7868e0fa42df8ff5056e57fa2f5c3a707e60ba44268456859b17ac1664669a18a391a333c34d0c4a353c01a85c11615191e0568b888c8b1a7c749446f88de31b2321c10d29ee3b7c3c8463d8e0a1c3c5a645eb8e221c3c5c945d597b652cc57945b9801a421c3f7806f065248fc6054593aae64fb218ec2f108560c722bace011bbe12dc6c54553868a0fe405c82ba873f0e7c9f8450b8f8e42da27fd0bb21dd02166db808517b912f60ec8856867b0cf45d0870f17550fde212909887cf36942119410876f15643dc43a39f52062219fc33f1b6a1c5c5ed433f8e221c3c5e3433d8e2e1c4468242d5aad232b2166cb9d0e2e32ea157c10301db2ebc076425997ca02146de4253ab2e1eba104c16927ed05be20d8186827f1f0406480cb0836407a08fcbd10e1e301a08dc6270bd502b6056811b0f7a05ba08dc0ad023608240378e6c80db26d403680be815b047c0568341097a04fa056c11f015a0abc09f40ad823e02b47a141859b4a49ca095c5a11eed047e08f8d3f023616dc572811f823e29ec104411f876e04ac08d80ad0eda082415783f727b60f9c19981032afa2434129811f04b2061462282cd0e1a396c7038cef1c7a0b5432e877927bd0b366b88d2f16fa38d472282cd28fa40ca104c11b041216da16acb851a6e258467786c11c790b366978ce50aa638d2104c3b702360822128c3151fa506866c287328257068412883b7210e1f741fb812a84a70fdc129954e850715743d9417585061bac0ba42a988022eb212dd25525ea1ed208dc0ad02360abc006411b855228fc12d9087067a451c3d583a329520b3434c90ff26c619bc16a811b00690b3651f825b067a0e8ca54908724f60cfc3c388650236124c0299021228e1eaca13876d059a13fcabf8eb089ff1e1c3b285ab08f6517c96c8034859b096c1d194a90236451c3d582cd04ee00d493c8bbf28bd0a1601e828489bb0bb44f144d39ff23f747d585671d45133e36790468977157434043978f0e108c13d839689031dcc3b88e1488f70bdc83380b50c2a108ca36868088eb2e9c3888d2c87bf0ffc3d187b6856f032415b83de88cf00349c244658e1a35aa229c00d1cd90f968e580ce87bf0f7c0f283e48897033414143eb8eda0fac56743f1812e00d21f0cafd1b590e861d08f60878f419418143b396c212dc5bb43a187423d6426d9212874313842698f5a87272fc438a870d17e90de68768ed886d73dc429c436592e625d4306431f9df60c7c8b341a194f60e840d04363804200cc04089810a1504ae12c8253023e0d149ed83430eba1d8c80a812a868b5914170425984b2555a181c2a306060a7a132cdcb04c90cf6056800c864f1c4c3868cba863f13548b44309819202dc198425195ca34fc0d0424b83b244b20d0c1a10e221c3c3868bca83432cf43898715179d049e27f847a815b049c4d080ac824f414409380ad07660fc460441518ae2191a093c127143202b2093c3e103420d741a08345015a0ecc09383f1064e0cbc12c820502d6054434180cf1d86570c313914483430ecc8c080ad815a17bc09340ad824e17c405682af034106f603d80811331068605683f1228e28fa056c1bd135a06841d983f106120d8c18f94cd04a2092c1b5836508a614d402683f107660d941a189cd165a1bd40564251a99a155c93082510b0e1e8c06a8538849753341d983f10902096c129824b04b21bd49c480ad815a0cf218fc1a106120c7c1b1c07f00f63c2c35695f928bd0c260de89ad03420ecc1f8837906c60c241b5836526660d14229853508e23672184c1a1135a06f41bc8363063e0c221b1c01b00f6020478586ad0a6a26949c44309a99a0c9c194906b0612096c12c93890a6a1cfc48b4309a99a0ecc1f8894f0612114c878431f837a049c1d983f1063e0d8c125825908e90c7e09381bd09860c7c6d541bd8342268c0de831f07e20614184825304b628fa1bbc6f507250c261d983f106d612041e383270dea11920dec1bd04a6)))) (q (q (ReplayFast.packedGroup 6 0x124c3378e72965b3ff43528fdc965700346bb8ced080234d2591c587230d2c762c7810d1ddd09460f7888f106610c41288ed0963720bc41892ab111a0fbc1ad4b17847e223c7e0483f9cb21c1472d434b8aba14d2057c129015e0d2c41f4b158d22127a585c705215d0b9630f87bf0eaa1ea43a9860d2a0e1edc0f283130ffa36940488d9b27ee035c1724afd815a044257bc45d0a2a15b4840808895e332343868c968d9f16ec25244cf8d9e133a576c0350bc6455a572c5ff1e45292637a800520ed240e4818b90856f0fd43b487c124ad031e0638ae7001236b2063cae71b5a02b462880c719f60cdc76b8ae7015a0adc69e8c511e7e2b945a28dad1492127434791171b163b8c3cb810320fe24ca1f7c2c90861031e15b8f3f15ca2d145738dad14922bb424e800d07de2ca420e90a1213e18040be9133018e0acc0124aed95ca2d141f78f3f0ed259945728b4515ce02b46288dad047e4cdc65986011b260fbc84f822d214205f40b683471e7e29246cb914315ba09743b48dd0856f3cfc3b48ae7015a31445728b451b5a1f041fa9257056e08fc97f8af0818f3ac406389e495cb2b945738dad15da19d46be87130e2e367c12b8bc295db2b9c6d68af71b16190c5738dad15ee04045768cb295ef2b9c6d68009032235146cf8ae71b5a03b40818f6715eb08fc08e4af1a66e32ca576cd8b021a2b9c74c8dac95d31dfc3d04ae7a24a3cfa572c0ad18a119f646488690cf92b8e3de88de95bb326c6c649918d42419c4c880ce9587098c12780348fff03843ff434f869e4e9a55fc06100f2151c40142b9804a0ae255ecf4f1ea617fc7744aa9845a02b41334aa58776539254ad2772072454c299436f817202dc213405786de015a545c6b52a9529ee29f851127310f661ec951487ab22441ea4a65902a226c2e8854d2ce211fa291c5230f59296e0f08f3294af3df432c4a5588f23f5a09ec01d0279294e05c9406860b0c144cd4a459ffa3a8c26a8ffa9463016c0308f4c944741cc75e84d520e117263de85c8943f309c8044a19aa961eca501cefb0b263f22061c36d1d7a412c061902294030d2c9574093812627b624b869a93d3091c04949e38f46288a4e8c02f003a099a4e6d1a90a9a46ba3d0c6ed0f4102a6054857e938f0acc87243a785660e9a360c6c10bf106860d0900880af015c34c468d9d621a3481344c1a4a600d41318d82824f130409349ad8ebe3a546a749a58c323d024d1c59115ae0daa360c7870ed21a2c36049998ece26624d0cb3b1bc926663de9258809b026c00e804d1b0525d6ab084cb08e6182a140c28112e92656026904c931f1bbc9794985823a12724c0c6ef0cda3dbc9774069807e01a2090c68b024125ce5db909280af015c75849678f8a11440af966c92bf124c24d85e2929f0fb4850493f97060434702492daace4d7a491c16d1979240e5ee810d15e923b63508a8486d70dac2bf46cf80061b3c163905e913f05c4a5645bf85ca0ba411685be82af055c78f48718a021a023fcc4870ff121962438c5290bf127c08b47f9896e1ddc94d88cd12021fe43d94859883a1eda29cc58d0eee26ea132d27710a214e212fc2651c96097c6d6483f829620fa42bc27f2035213e0c9935e8ff31c643fc43e7a0ce1e1c1f340dd8afa024419580dc908f006c01684a526c5211633c870d1b4104b604b812d0932015a413c425029d1ff630f93591592033a03fc07f201d1f4e9c093788087010c9fe47cf86c200323e3c24904aa3e3c43144399eaa164c8024361801210e2058c2050c4e0264af7807d07ea1f0405890dd0836496c22b8361272e0c92282c75b0a090d8631383f506c257bc08c91e6826704cc79247958c4e06fc94984488a171f04194850a88730c9c102843884971e54125909c8f2b07440ea90e288731e54193844f0f8e10e43e0862707ea10a40c887ad1d1a3a041498e691d0a00f403481cf1d151f1e3e0850b064d1e5619383f50f8243f2285c3f50776142a227c6790fb90e7e227839f25d91e363838ce68f133f9c3529010864f00340568707064e42143c486230ed64a223c4c1110cf21c343b6ce5f1fca380a3a8caf10c862f623a0cbdb0c862bca371c70d0e2a2e3a193c679015a186c3898675047e0c9c3718fb319750c9e30d8675047e4cdc1934687866e2caa2fec3ff0bf9154e2a982e68cfb04341ad86871f9919d624e87dc8c371a7c648870f18b10d9630d836486e30fec33e402b803e00aa17dc37105f50e9e33a83a684031f1c100472fa136411237dc7830e5d0e7605693d482ab0bfc0aa402b80560e72156c7bf0559198e1448f1c85f70bec33140c5818a3f5a375c7851e011b9e7f88f0087cb566c310850507c91a7e3898f8a8d2f0bcc8ae45eb86a211e224ecd95012511563ac8aa71d610d1630d9576814b373c8a440938b720d14843809307f649b484b849d092a02942f187870ed216ec3b286711d620b9c2dd85c1276a0eb449640a587f6427c159866681270d1484383fb0b721a5c34c90ff0ebe1d8404985eb05ce11541d68119125a4ed2049c6990cde43fc34d83fb083a596c4f28093014a0ba234bc345210e0fec34b85b90f1e39e434f82e701261284234846d22fd1a7e1a3841d075a528c2fc4697904e0d1233dc7bf0f665104a6345eb805601ec173445587f61a643388eb10126) (q (ReplayFast.packedGroup 6 0xfb43b480c3093611f473587590cb627b408d80ad203a043c004800d075a1e5c9048929119205340638575029e2d9c25b8b7e829f4a6ca4e8c74829b00343cb892f120224a446489270cb605343b9929b029e3434634948f0b2a11ec6f3414f896e44c20a6c65b029a25ac5b28b6308aa1c6c3b8963e829b23246ee949d1f75043e08a915307da1eac23e82bd107e0f2c1f0810f02ae11f477984b70dbe16342d884f5119a158c45489010cb2139c6158165029e4252087d2751c0e327471283370a71037612b807f017a0454735875913da40742fc40bd84ae01fc34d87690f5a14c492982e7017a0c5444280c3093639ac3ac89ed1ede046c056850f057a037480e86e1021e09d438281111c9233b47028ec11705043e7038d79193a33bc5c28ec11c950376004800d075a10e2061c3f3065202f203fc25700de00a43ac867101860fcc73383292b12025c03f8eb1070a0eec19d40c3818600a43388759195a043c3db868b00de0c4c39980cb0aba1564a3080dc821f00a43ac87b281bb19c43ac82572b121a341708297051a2a9ca9040c384ae047437980290d1619bc338876907da521c4428ad70c3217e41f68761243a1d643af8a810f6e1ecc2f39367136e05341f8853480ff19c43f791d920b500a612b869901ba02443b48029017a529c061811500fe1bcc08785f902d207fc14c80cf06220c3c3dc410f8ed2095c34c8029017a1bcc06e852d01220b64a538115021d055e0fd8de0821f0e642fc40dd8186095c34c806f0ed200a405e87ab05c6043c0b1816901ba1964290860b0eb605f206ec16304ae1a640378769005202f408a915302ae1bcc061810f02d2059c06e850f031603240e041fb9a3608c463b41c185c648fc1f683f3057a003415d8733107e0f2c01787b923ce584474f88490b261a940018fc303263f520c5c2e300fe35a4067830d0f7105f63db830b148d058e037825700520b8c0ab923f0531055e12b802905c61a643b480bd07da0eb4816410f84ae1a643b48029017a0454a5389fc81871da412b8699005202f41f68115294e1bcc08d80c30cc6043c2fc80bd07da032c06683f3084e1eac03f8da510e20a443dc410f875a0a62061c2570d3214b42948769005202f416c94a7019602ec037811522a60fb43d5849308fa3a5c37986d5023617e44388561073207a40b4816502be0fb4065818b019a0fcc03f80ad0496043c1ff8c87084e1ec4576876501be162c06181570f2e56fc49488c90b6212b20abc1370e0a053e49f8110826f3a3c64e410f87da0fcc3db8787001a043c595870512c1043e8f990d9239a449c8fb84dd23b902f63d6853105d100a612b86990926529c74b86f30ed20c8c0b1817d0052030406580bd14ba17e408a81370f5a14ac087928b0ac1043e1a68756817b1da40c282dd249d00a60be828d052e095c34c8493015a529c08d806f0a1e0af426480bd209200a4ac4891b0f56598ca2f807b00fa194c596902f12f502f603782570d32124c264810f02fa0a3414b8329294e3a5c379850f057a1da40a785f9022a1eb429880bd001a2cb441f40bd817a055a0a7c769249e0b74087817d051a0a5c19486f300de143c15e8b2d107e053c006410f82fa0a3414b82570d320ca424994a70de601bc28782bd0ed2043c26481c103c2436c006883f03f6187c32c852d165907ee28782bd0bf204543d6853116590706087817d06460ca412b90492b120fb4113410f82fa058c14682970652095c34c84931d2e01bc3b48c870382043c3c3839a821f032c1918329021d0706065817d02c60a3414b82570d320c8c19486f300de1da40e0810f884e043ca43852b0ac1070674b82570d32124c1948c87019603041958323294e02b408d8769072226c448d92792ade061410b840c82fb095c34c849302c60cac14b83230652529c74b86f3015a046c3b4817d0f6207ec06080cb190e07043b282170bf216942ee891b02d507ee191806f0e6505f612b81630646529c379806f0ed205f40e287b701821e142fc81c18c3e4ee416e818482fb0c8c0378dcc82c701bc0b1855d0389058e3b482570d32149ca4384930f660c8c19487b90eb6089c06581e50d85046e3b4925922c605f408d94eb07f60704078807d01321da40b18ac309261cdc8ba847907ba3bd4a8a4163823653ac1fd81c101e201f40fd91331d62058a0fdc4a906020fec08d81c100fa53ac0788d83222e05f404c8769030205ec9bd85a10c1206144fe417d82360fec0e0807d0eb6095c254817d02f607ec280904883f7189c305417da2c60fec08d81c100fa53ac07887591d2e095c0b1c699092600d415992ed016e032c77a91870ca22c8a08dc1fb0406046c73f816504ae0fec31380990386267c63e84a91b02140461782e702fa444208dcb2f0236026431383fb04ae1bccac4925309820b9c08c8f6882372cbc08d82070c4e080c04c83fb02c6070c313945f1e0e026412b83ad18fa12a41b594f506020a5c24d823b24a6279208dc2070c4e517c597820301322cd408d891709520a341b5895f231a1b0259ac2070c4e517c04c83fb24a6130408c81c302fa095c17349179e0e0034103862728be2cbc0fd80990a1e0af408d8c7d09520c0448b828d00de20fc7448b2d965a3d5c2c99006965b52142c98b2c8237026431383fb0d222b0c91b811a965f) (ReplayFast.packedGroup 6 0x73c04391ad0c8207cc8d781cf010e46b43208543106a238c31c41ed810e46b48d785430002055406980d11e3646848a8805b0c820a5c18b91a5085607d40f68834862f073c6c785c70c6a0c2e475883d03e50a5e04391ad235e03448a8864121821ac414b88388603317488942a580021d843ae876301723a1c15e82c113f2467a148c191015a04e2142c0870a3a46b2125c4ab222508d62b780c683db0ffc21596a1089a289a000c087235a02ec05b80b91d0e46bc2a180010c8245446b080d71e363f748d0817d235208d41258285151613340f6927c850b177c2ed89388497055404391ad236229cc3a1951e846b00040be91a9016e02e405d8087235a46bc32091511ac23f7428785131f6e46aa0bec0b7017202ec04391ad235e19048a88d611fba08d48d5817d016e02e405d8087235a19048a88d611fba035c8d0824b016e02e405d8087235a19048a88d611fba3c6c0aa9574846b021c8d6864122a2035c8d080b7017202ec6b08fdd1e36150c0aa84610a2608d448587f70fe64cbc44894ed0c5213da11ac0b9049500068d7800101563f720bec087235a02ec287851b02f902ae78d8087235a150c0aa805d117e14742b9405d82aa09d2000c05d235201848d78155010e46b406980d12342454400091ab00f202ac8d982f30e76214a055d1ab1e36021c8d691af02aa08d405591a6846b150c01f9154815746ac0689151039e034c8d08f1b010e46b405d80b90156467c176891f0fb502ae02791ab01a2454406991a1010e46b4055823505ae4f3c55442359e360a148c540ab839e018404391ad0a8605543f387ed0fe20a1c41d88c50af20c640fb400181a6468404391ad0a86055400087e70fe2226c46280ab0ae6255c22c850f10aa46ca000c0d122a2073c06991a100c2021c8d6854302aa02ec74380010ae65a3c4ab850f236246cc148919f0c5608d499780aa852356b442a87eb0d660d8a11ac0bb08b605f686691a68157055404391ad01a646844ab91b30a8615cc28795ad01a245440e78f1b017602dc74384b9121e171c2e8869d21821fac8cf8c4111d218e42fd84770a0e1d94018878702b1000606891511e36021c8d681550002034c8d080bb1d0e0bc417991a5236602ac28495ad0f620d8a055cf1b010e0a448d6405d810e46b48d7854300ba08d48d5847101563f740698f1b23420bcc0be91b3117e215499f82918a520a42055d1af00ba02ac78d4275a67e29ca055c235235602ac04391ad0a86055405d82a50fce1fc447188c50ae6143c28d865704ea469a173c19522250a960aa8a72846b021c8d68543046a22fc14bd33f02aa52c2148d41d234d08d60aa8087235a15cc28985111fba469c06991a105e608d202ec087235a46bc2a1815500ba3f7406980d11e36468414889572d1e05f48d991b123561f4453d91a685233c6c8a88087235a0554000417d82aa021c8d685730a1e05f2000c05b117e22ec99f8eeb000201aa0bec65702aa021c8d68e8712ae5a3c8d991b10d6a56b4095956080bb021c8d691af0a86055405d807302fa430402e81d911ee202445d88eb0ae6143c28d8513234e46ac32b82758bf618d42e3945c82fb021c8d691af0a86055405d80b9016605f48a893b71e36468401c806b2bc21fc428d88c5234e255c11ad68f23661f448d8417d80e6021c8d691af0a8605f42e3823503863baa125c2bd058e0b048c59479233d08d60aa8087235a02ec45d85730a3651748d3417da35e073c0398087235a150c0aa81c311ee41f445d85fb0ae6143c289817c8387016c78d4155810e46b40aa91b109c63c6a0bec657235505560e180870176055435a817c82ab070c04391ad017602cc74391b30a8a46bc12591a724be11a4a2e8f990d3a10f435c85c70bc2430402e81d902aa468406980d71fba4544039864104e641542e0805322ee3ee411a9675234a064417f93e084e706649849422846b02dc05c80b3069a178c5864155816e02e405981551fba013c1a685e3161a51a20aac087235a46cc39d91af03b201742a2807302aa46945988235233d092e04391ad03e3137c78d41c3810e0d4a0c5c087235a02ec2878513219a46aa043c0d51fba3c6c9f6818b23663c6c06c915101aa3f7406d91a1017602e40598e870fce1fa499f87f503e2070404390550496070c8d384e123621ad439941c38b82498423484450fa2014c36286bf161e176c0e1424b9e36016c01c8073235229bc4e684db0b82014cb50862b236246948cf824b231629049ab850f0322065494c95532225092e58a86910a1e2aa415e808a83e3092c8d581f1235d092e06d80d51fba03648a8818b2366021c82a824b08e20c6c15041f181b245440e080db234203547ee8f1b010e41543f6883b0fce016c05b828705e20bb48d2919f04e607c40c88195222603c4aa8427381b6468478d80d51fba0c5c28b8592810f1fa43fa8086849746a43f391af04772994101c15d218107fe5398f1a83f70f6c8cf41c3a2ee203a0e0c1cf235d062e06d91a105e63c6c06a8fdd007201cc06c9151235e15440e7937282fb3c6c8d6835309be497c8d341638ece1ef4ae8415783e64c1c139414f8ed2495a0a6c1c3054a3cba087c3370f2e569c76a8b171265037612b849c818712a449a8a98817b3dbc89b8d8280ff037412b807f0d3601bc05e811522a6))) (q (ReplayFast.packedGroup 6 0x39c7ee81b10352454488981c90232469c0a191ad03e620e499f815ba83a3c6a0a1c0e71fba06dc0d1411981ce3f740db805d02b6039c7ee81b122a206a488981c90322017431f81f310724cfc08c8f1b06a64de208ccf1b01ce3f740d891510352444c0e4805d0c7e06440f98839267e4de40738fdd036245440d491130392017431f8191235a07cc41d84e3236217047ce818a81cf017431081910c7e020c08c91a71e36050c8a880e703720d4c23485c1275e17bc42841b994e61fb48d7883b1665039e07391130356068e02e815b9d0e2b3a073c14322a23c6c01c8119234e01740c8863f18d620e441b88190fea022428785c1275e46bc0ae8469218246a4073847e828704648d38053032201740d181fd041a444c0a1815b2181051e2f083528287194c07381d11e36016c03991ad037220540a381430a8214fc2e38155235106e68d68f1b00721fcc3f3952b011229cc8d5850f06a611aca789276828f074440a882111ee4c3ca9182eb08160db41e184272349046602e815d2182011423e81910c7e000478d940f235a194c8a886b1107220dc99f87f514e60224537850f2a9103aea29874a81d34e3c78d40d18002143c28d83f91fb90176074814701a2046402e40d181a2469c000850f07f23f7428d80eb2359017602e85f11e3603448d3877d1e7e1ef433c87a12c2a286422d91a8828f3c6c02e80d1234e06440a391ad0372503c7ee41b983e206440db81a90372444c03a81c9018e3a1c78d805b007e50749a087e70fda10a441d81f30ad223dc17583192342500436c829e828f00040e59113028e07b43f388910afe161c52791af0aae46ac8d4850f265507b606891a71e3600fc08c806a828f03448d38f1b007e06440a341cb81a2469c78d803f032206a40a3cfdd01d602243fb933f023229ca075c0010a1e145489f8a531eca46aa02ec0d1234e017478d803f02ca45440ae90c10bf2171c081811900d61f9c3f48815112e313c489801301d63cfc33c9615091e143c2d9857f119e46b4498924904bd046606891a7000207c4537841123590346068805d023200042fc85870ab24022068c05d023203441a98ae70bf1046606891a90b8e3c6c08c816502ba454486086bb0afe46b208cc5c701a246a478d8119235a057486080ab01d305948a840ab9e3614b47ee8521235602ac26d854708c2193428781ed097e4fb40e587e7096a20544488913028e13e407480eb0ef21984391945a83db3c6c01c87448233171c06891a902ca454435d820281a3014c02e8e87271211a4250850f01a2444c08c81d5005e037c07980ef218205e43368ec522ee1dfc2fc417983a211a4a6684cb09924f448d585c7019a14f48d7874b0bfe205c41188af02f213ec1e182bb14d503d607a80f308d23a1c345927d03da45da0eac0ad2ce9046602e805308d21284313945f023207520f6c5df0995075602e8053271211a401a8eb100ba014c9c4819101a2444c743815d02ca46bc78d90c122a23cac0c58f9d045e4a2c8a985f90efe374a0c5c7ed26ee462a068c05d00a64e2403e80f11d6211a425080d10c4e06a42da965481a3014c9c480ad1235017602e91ad01a201748d685c1234e07c42d685ed1e3600fca0e87e9112e308424591a908ba055693b91aa81a3170428c91a680bb01742bf40aba75a29ca02ec50f02ca45442d680010b823c6c8d3805d082229ba02ec03f00d61f9c3f48815112e308424591a908b2004c2ab84c70b8e178448990c080a3057c860400181563f7478d805b01a646848d7805d22a2073c04391ad0c8201442a1800102aa02dc0be919f01a20af49bc831d0fce1fb43f891a5107623141ec81f7124a444c18c87c882fb016c0e78543271e18aa068c0ab1fba3c6c02d80d3234246bc02e9151039e021c8d686410a8600043b0875d0ec602e47438239056a27e41eb9113234a01d42159304815746bc02e9151010e46b4320854302aa0a142b988bd0fea02ac04480391e3502ae055905500ba454402880b70322065412540ab810e46b48d7805d22a219042a181550082066414b91a70316428c044405da35e000405d80b70172358406b8fdd234202ac82a805d104a034415e82c1054a467c88981d504720ad40cb80e327ad034602e87f7016e02e405d8d611fba3c6c01c8051010e46b4a1d890b0116469c8d5850f2bb1017605b80b9017635847ee805d1e3502ae02891af081e444c0ea8001016e02e405d8d611fba01cc78d803901ae468404391ad235e150c0aa891505e20bb4050d1a51662467a028c5fb015605f488980a11fba06540cb915120aa035c06880510531034600085fb015605f488980a11fba065c82a80f309d20a42050c0010ec617ec0be860d0c321eac27491130156064406891510326415407980a12cee0d741a083430aa505f60558191010e46b48d78543000202dc07e8747030e46941ee81db233e05f47ee80d301a23c6c8d0915118821904215883b03ed05f600080ab032203f405b818707ba467c03b8747234a3c548d781db1e36021c8d691af0a86055401c8914815705540f68fdd03ea454478d80ab02fa057c86082752be20c5c889427584ea209218bc0d723423c6c0aa82a5123905f60be91a9235e00040ea81d903b6444c86091a5071253ea055c1ed1fba02ac8d742978a36428c4b241f5a35e) (q (ReplayFast.packedGroup 6 0x3c6c01d81152226078c07a85fb031e4dcc03e800105d6033c2ac91b305fe0be40fd91a481eb050c8d48f1b0072415406f80072356543c3f387ed112220ec61d80f50a1e15fa0a1c5e10889045678d803920aa001c8d5888b235d03c622291a881bf00e482a81910332279c7ee40638a2a172a028c03920aa06640be401380d63c6a008c04b1e35001e0038051235d001e0098fdd0022454401c9055033205f400391a7009204542878f1b14de5032028c01122a2073c0098fdd007241540cc817d0aaa000493b85c70bc203ac860881704e61fd431f80f10b01004e0288525235a00448a891af01be46a400985c701d6207c47580628027014429291ad002245448d786410a86143c009814281bf014429291ad000e469c26885410022454428791af0c82050a044cc5d1e350146008915100a246b400391a7235e150c3208f1b09be1f4ca194013800e469c268801280a3004408a9150802300040088fdd00a21554292881280a346b4044801300a2027400391a71e3650743f388150315027601c905501c20142044c007234e02243f3815a8113171c00391a71136205460b91a901d646ba008c0110b8e020c0398007234e00e482a80011e3602240cb9113013a156c23885e1163e46bc86082eb01d603840ec9281263a1fb42a8934b23660c6c8d8409d9e36171c00391a7007246a453788730fce226c4e693fe81133c6c01c9055000e469c024800102fa1554329808914de4e7ca06408982fa004401c9055000e469c024885d0a1e46bc044945301d50046003801124ee29ba008c039000e41540089113032e3c6c8d38049281a143c0aa401180e600e482a815f218203848d781d9002238b41759277235227344c3401182be43048d7803920aa038400391a7235a0044009d27723510046268854108fe174440f88a527fd001e01c905500223f7400392772352004c0be819922a23c6c1a988730fce057c8608a65235d004602780010a520274ab5846b094250bc00891ad0aaa19442c04011800214a4ab5804f013a11ac25084410cf216b401c90551e3600ec0c887df24ee46a415e808109b201ac3f492fb1082044c06f8011158609148c5418d807241540ef81e3060245420bed1ad007241540208f1b02fa46ac9c9952a82fb3c6c0c691ad00724154020800724ee0d4c0be41a38ad608d20c6d1ad234e503c78d417d8a3a5032033c4690bf216ec033876481d700e482a85c70bc2589486040078b8e00e482a800701d617848d790c103b2476c94087ed03fd001e00391ad00271554290811527764542003cf1b02fa46bc009800722a1004e01c9055033219040dc40078b8e46a40be803920aa010403585410fce226c25c801300a2001c940818b88fe46ba0bec56306a503ae8d780eb0ab649dc000817d0cae17ec0c580fb2359062e2e3803920aa00042a185e1218212f4320856b028e45447ee81a528b105f693b85c70ab6143c2908529235a3f742a1814702f31784860414780e600e482a800101c2076498e91db05d6205c58f87f5140e4542075cf1b24ee171c01c90550076444c0bc850f0a4214a40a38fdd2182065c075808882f3533423592770002195ca2384e927d2128424f91ad00aa558c24e825e82ab00e482a9113032e3c6c00091a7281e46b42aa8812823300e482a9423102e1fd428b8a06822b3c6c2aa803920aa000407987ed107604540c881991fba02740108508822b1554000858501eb18fc0e081f281e700e4a87905481e300e482a850f0a4a281c7ee40ef81c21744b29847e81a317fcaeb405d80ba11a48a986a1098d02ae28785130942013c7ee405da34e18fc8d68f1b02aa012ea0e938114f500e6073805d1d0e02ac0258039234e014c2e0846903aa4e249d780f30c3e0994b2a866d1d8900e6068805d1e36012c7ee80390c7e03bc8d6865322a246bc0e780f12356152422e851501ea444c08c81f702f204544584179885246ac07384f70bf612ac0f291a508560c248d041199072045699f93ec81eb065457b40ef81de3c6a068c0d1235603c6055805d0bde49da068c0f1235a0af402e80e71e36012c7ee8039015618fc29f8a9d01a2138c8d391b100a617040ea80f5271103c615e805d01ce3c6c0258fdd007202ac31f8e870ca6192c3289151235e073c9a28acf290e065408a911324ee4fac07884730d09012e000805d01ce3c6c743907b07f204648c5803d009646b43298525159e45448d791ab05ba0b640e7854900f246848cf82ed26e5012e02e800101ce0fe430f80ab0ac6012c2f485c11159012e78d804b234e03be0688543235d012e08c800101ce0fe4287804b015611a40ea84a5005e037c07780f12182444c0bc80f5161d046602e800101ce0fe430f907b01563c6c743933305ae0b7c9f391a1233e2b3c8d78655235a150c8a880d102fa469c27185c11f3a46c2055c05d1e3618fc8d480ab235a0d4c2a080d1234e170408c850f028715cc07488be823303448d380e700ba18fc0009459275e3f742358a7323561fc4289826c815746a402e80e71e36194c3259151235e04648d3805313ce17047ee815d0bde17dc86085d115ba02ac26d93af25323e6c73c91b1005a029458a83eb0cea06341738b68823346bc78d91a909aa00fc035823b0fcd0346073805d0c7e0344a0e93812731039e02e863f0322) (ReplayFast.packedGroup 6 0x31f201cc771020a1aa2009c0330042099a008c20b000f541c189941080033c6c009801122a2000402891a7000e137c8d6855726f9001e8d780070072415478d803b0026210c0754007800e46b4025801122a200049be4007800e46ac02891a708ba3c6c26f85111a8a5852025c051234e3c6c00980072356155c8d691af09be50740258add0fce18a41ea4051802611a402885c7098e42b48a9801122a202740af8013235e3c6c2e38445235a46cc29e869d0072415401d8007235601e486081d900ba01648d082f326e501768d98007235601e48cf8a6b05f2572c483872c80b346bc86081d91e3646cc06580cd00b600448a88007235601e401c905500b21f9c99f881510421f943ff91a506da10fc19084270d96444a02cc0f31e35014601c90551e3600ec0098051235e4e0c075405180b2004c0288e8722a61ae435786f100cd016602c801300a201743e8936e80bb01740094059802600042ab85831d0e000400980611fba11142ab8007235601443e891b30a9600448a8803920aa143c2958059218217948d7860b0b0e18fc32780632226069c772406381c6065c57240598002004c0308fdd0aae001c8d580510fa246cc2a591af1e3600e482a803b03b2051c8ed9113102e065cb1a4051802600448a88007235600e482a800100a246b42ab844500b243040308fdd10ba46bc287854903b203ac0a388172226208c06840618a5a552202cc143002501468d88f1b0026138c56e81791e3646c4271803920aa00ec03587e7102a476c0ec91ae802700448a8815f2352001c8d5803920aa3c6c01d805109fa014401c9055002643040708007235646a423085470022454403c8353114246cc8d781d908fe205c40f88af114a13e425f87232639014686091a90ba246ba009d0c1002646b42878011284a4542009c50f000e46ac00891510a2614447ee91a7009e213413581912226074401c905501c2001c8d58013102e208c0bb85ff235d004e01c905501c2062c8d44011800246bc0e78013235a01443208fdd0022469c02c850f28b206440f9883901be46bc0e78013235a19040288fdd0022469c00080590a1e51640c881f310722064027809f00f607a400391ab0072415423480ab0946189451982cf00c24304a1185c700de454a030c18f01ee0d343338ac3138d01660e191af002646b43208007235615240e780790072415402c8749100620049f087d710324cc40c8819322260d4c0098011234e46b423480612182018c39a91b280c3000400980511fba00448d3804f01360af403d80f71dca4fec01a8f1107860f6c10c82ab233d016600891a700b2430403080df011246cc17980a12341037e009835301d1022623485e12159018600980511fba00448d3804f00f646bc8d68641039e001c8d5803920aa000441c88bf03e607dc938819103260c6404d82f52226468416982db01ee3b9405295eb0c15016600980511fba00448d3804f235e46b432081cf0072415400080612342022405091b300c6205c40c8841107207cc0c8809b00b24ccc15e919f231608749e14063807241540708011234e018c8d740a185d6004c0288fdd0022469c02780011d0e0bfc17c91a5233e55541698531086a0cc2044c03920aa038400891a7002601447ee91af235a190400391ab0a92073c2bb88bf1186230440c89071076508c23f81f30b8e46a40c8945d22a601642af869d236629ac3924061807241540708011234e46bc00991ad0c82001c8d58549039e01e434b91b300c215dc45f881900c7508c23f85c71f2a46a2030c03920aa038400891a7235e004c8d68641039e1d0c18c91b103ee1f4441c91a9103211fa008c007235646bc00991ad0c820042009c0a101be469c8d78007235600e482a80131fba145450387f303860a1a009c0df00c246a4537801280c3018400380011d0e155c4f080628027028401c905501be469c02491af039e001c8d58abf267e004a031d3eb08e6008401885572a9214bc4a187a5035a03d2030c061000e46ac06f91a708ba46bc01c9055222617fc51c8829116a15b4241808880c300e482a80df234e01248d780072356018488980e3032617fc078811280c3018403190c10c9618fc050803920aa037c8d38049000e46ac8d78549039e01e478d805b27c2200c0c8933f1dca01aca1e860b14de169c9f5406380c2192c328863f014200e482a80df234e012400391ab235e15240e7807900023a1c07090d500c64c740c88fdd0b8e17448d493eb0062008423980f58d0a521c04d40618142001c8d580df234e117401c9055009246bc2a481cf00f200042bf85870a1e155c8d4806110062264537848a81e326f451c40a19e3603c42e380df234e3a1c07a84e114de46c42ab84cd0d6a1ae48d9860705fe0be405040f581be03c42e382eb0072469c8d781e9000204548d4855727d600b406780f502d5045617580072356152491c869d288246cc39080c681eb001c8d581e32a260632078c03920aa037c8d38049000e46ac07890c11e3603d48d48a6f09f903d617580010aae17849f584cd15ba00b427094152362469435a82ff236503c601c905528463c6c94087ed01e5037e07a90c1007241548d780f12846206441c80df0d6218fc00391ab02323f74296857e81e3171c2e880f081eb001c8d591af0a92073c03c803920aa))))) (q (q (q (ReplayFast.packedGroup 6 0x12cc2a89234816f18542aa855919f9022605b806727ee1efc08a857b000e1d6c3a99559159e02243dc81e507a6535a044c06727ee045430a857b015a02dcb0794430e660c442f981670111045605b806727ee045408bd5070ab2001a08ad3f70c2a1d6c30580ad020b03dc7eb4007800e1ccca8340f78be63ed205bc7bf0c2a02dc3ad955903563aea05bc067000e19ea044c7e30531019e03382f7016a1efc7e89067136a185410384bb1129019e03380891e66008c22940898422019c4da8089004e216c2af85f704120dda044c1e100ce022420f936f2a0e1d6caac86150c16558480480670be6081c0da8653016d03c609b87111205031629084a6816f3cfc37a813d022d02269b786152a0e1d6c30595612012008c3df902b0ffa3d94a6a90291e7e1bd442f40678ed2008c3df861500ce183c30581dd0eb61edc2cb83d3216d019e01187bf00ce4024a8387b90eb60784aac800d042202243fe93848113081c05687bf019a107c0da80310a1203c459440298d2600a41fe40678aba1ccc3f5855d0f7e185400383130eb61d74aac806708c62bec0da803100fe1422033c55d136a02e442580070eb65564a7c8d8500460034ab087590eba0c4418987eb00ce142486680310042027c9dd80890302082411584d32b722d1a044c7690f7e06d40d3960280cf02b401189b50c2a140c59481a707fa3f640448067254a029689b869881132654459869880cf26d430a926f0936029412690e48047084c04480f703061efc30a93f70046019c37387b90836322c10a80c480cf008c9fb80890306185403380b7042a0314153406780ce022407b8c8b187d019e9fb89b501b6052466e813e80474fdc3df8105004650443dc830701b6019a089d17b230504169fb80f70112322c4da841907ea1efc20d8f9701b604d2044c0f725fe060c3df8615019a02ec065810527ee15542bd83b70ab2022434041058f7e032c0c18615041a1a042ae82830f721d4c22140f783061efc30a810501ee044c30581150aaa084c9fb411581ee26d408c811481ef04143df83f325fe060c4da894102f603dc20c81331f2e0c9409ac16717f504ce30a8505189904660c1861505ca4a2208ac6150f7e060c08281130c160fcc2848031030e06d405b820119ba101a089c75b0b5205bc3db410587e61efc30a95590c1e1b9c2d3925110a903de3df8023076e0c9207ac1910f7e18541e5925b1d762b248e580071b4a3e4a079d4a7093903c603f83fc81d70f24a3940e98ef62c72062c0c52871038e7fe9203146245a490391d123c247e42a481cf289903863db8d8f0ec9037e0b383ad001d03768f7869481a319bc34c405d96be2da45a8805d02fd02c68f691c121ee460c90d90251ee502be3d4876481430fb41748c9f012e0acc01a4089961a0e7c033c75b07c900560048111011230a40358c6d00ce32042c78fc5013a0054584817101421e4c494887711b651ac37e86f9079a1b341ff8fcf183102863ba8a8f18324bfc05040ab82360372044c11101122a340558c310f8201fa055c06b00121e5c49488db011231b40338c810b1e13bc7f5408981120286004800d187a32247e2809d16121e1c00a8062811330c41f68a8d0ed224347e24067951a019c044849c80cf019c00681110c322a343b492891861019e00481110c322a343b4809d161230c40338c89002a1e1c94480631879019e08880090f2e02746188933111e18645468769250e30f417b806728fd022612b8b8880d701ac5c48089192201ac06e40898d3e01ae546809d0be603b40888b0900d6322408180090c461dac4f887730f2224a4416870b171e590c4d68089190220449448c3c81131dcc004929f1eea158c27692a080cf2c24214801513e207a40f78c890c3e19641f3800c802b1e8c3df87c1191230f4033808902021e5c4948931105a23d400a8b09110e01ac3148c810b3620441578a8c802b019c04481010f0e0052033c067013b0444546811b1861019e3df8c6d0f8230f4644850f13d627bc58481ef013a31d43b9924b0b1a1f849aa8f171252249c49889330c5e18c446488d311ea223c2d9964d085e0bc44029387001a4a04268836d00cd02763d187c10f7e322404e89f1287e140c088800d151a30c4351866d0d8d027661e8b0903de27ac4f78c81001a0db408087972b7e24a44988933105a232447a888f08de5934443843108fa158c2a1862d05e214ec4038083110604d40ce40898f82003200ac7bf19120054035c5ed18e900563e0800d0f8230f43d287a300d60ffc212841d2b7e07a40948015037e1e540b68529228628cc640406b8f4a1e8c4f8806b03d204cc0948b07037e178c0b691431902166c84d80af046e4d42035c8f319020444766859b02e5018e0f78af880c310741a3828a80bb2da425b8b4680b31c34455870d147e017405680610202016438687051c2e02b4382806302210126024845f0f9a1f54246866b102e12dc03340638e1a28fc02e80ad00c2040c3828ea900c62de2033c7ff0bb1018e08087730f261c1438683fb013213aca7582071c8101866098cc119923aa47528b112496040c1fd809909d653ac1038cd680b33b8c02c405d80ba0db4006405d947e1c1438680ad00c20174748811080c30eec058405d8e1a171202cc6bd18e101462c7837c8097189c1fd8099029a) (ReplayFast.packedGroup 6 0x4ae4093413580ea01cc43d88310e2a2b2c7788a7082671df438a8ef112ed04be3b387c1254e04bc4a689a512ba1c3c4c1412f8bea01d40398133033e04bc4174133821a26744d28a4b0e1e29f2097c8cb25564af41ab874f0b664bfc4fb41278efa17c48698a1325aa2852092c70d010d047e04c836b0b21046612b8b12822f0d6c08a4105820a00d208acfbb010d044e853949a821739b49c2811b217d0416117822d07464a5a07dc0b926d503d6252804f05d103c6348953e8067132c2668033089503be51687b681cf1b5c36d80c681c71ad480440df860e0c1206ac055073903269a68140818b1c1471d40bf909e168a05bc3f30e7902c60f7810d01624b54468888f106621bc218842f1da2066c1ad40b58b9a4af2058cb4b09064b0a052c46d0d9d02363398126810b032c042400facd2003a045d66906bd022630c9396805700bc0154087802a3272042c0cd189901b608681712af659ea033c25111a101966c48fe516850176080879680af08fc0818ea713d1014612b807f09390116321910a8083232446d8050806f1ef43be88588063105c1d540299f763222011c769251100767dd801480231e7c83a400f8c46042a003c00f000e008c008806d0019004600880071e061cc43df85990d4226d400e955903ca3694014401d801e17dc0118011003a001c78187bf0b321a843c189b50c2a1d540188037290e49441e5889500da4fdc2cb81e50c1e149481740378bee42fa018c5a10eaa00440078acd003a17dc05680071e061cc43df85990f06008c4da861502d2082452b8da5084207943078525254a148c1fe83e1085a0f2a008c00f0bee008c05f8466801f007400387bf0b321a843c18023136a45c40089609001e1d8caac887f06f60e240b5400f803a001c3c189b50d420044b048ee7004600c401b83e70a4a003a01bc031000e3b9c00e8f030e621efc2cc86a10f0626d41538a5503ca1ea47cb4031803a001c3c189b50d420044b048ee722e2064478187310f7e16640118615146650f4307860b03ca21fc3aa80cf029236941b6808d01aa295c97a8031093e3cfc13f80df000209845228a2305de010407187fb239e13547964031800e26d430a91710c16169c2da401d815a001c3df85990f06008c4da86152c1e00740188a330c1e182c0f2804512b6165c0b3815d024a00da022d6750fc618ea018c00702ca4fdc9528ed3003b007430a80070f7e16643c1802302ca4fdc018860f0c1607943aa859707a62b3a018c00702ca4fdc79f8167136a17bc01187bf003a00342fb80ad1e061cc43c1869d0c7e49dcae792a500621d543b1860914aa143c6d286e90a46071c022819101ea04945c68365043209e418f826101ce0bbc0f9930704e1011600683fd057a0f2c18f8a45032a164c7744031815a001c78187310f7e16643c18023136a55640f285971b4a5284082401d800e3c0c39886a10d3a26d430a863f06da419c4c8801d0062194c6d280bf1e7e06442f9849f0bde059c0ae8125006e182c93b831f04c22484043916d05de073c0ab403785021c7a018c7bf000e16643508f03136a00a644a93f6803b035c06d93f6800f17dc00e806727ee02dc00380c90e65001e01489b5003a019c9fb81490c2a17bc4ba80890be6008c2fd8007006e1d6c3a987870f62182caac95cf29f2015c79f80050dea01742be8acf0a4200340328045074220fc05883ed00622caa02ec63f093e0e847bf81db00ba422c8f6918320223dcc0cc880c80bb153431c88e7267e0d3c76480ef1dc1015e0a485ef015a015c73580450afa2b5202bc7eb02d60a5434c86d52b9e158c23e85210cea20fc02b805d168d015e33a82e301e219d41718003099e0464042812f178900de033811727ed001e03393f7016e001a014c06727ee02dc01480078eb2001a014c01d136a0224033960922e206449fb81490c2a17bc4ba85f3004618fc2fd802905ee50440ac875b0eba182c3f595cf28960fec04586f502d6573c14a828f047a1a646e78057006e16e4052811f1d36197c5368e7722b50296052865f1d36159c73b82c4814b2e7c1548bb88117573ca2583fb0322052431f80450afa4fcc56a8f3f000a0e847bf81db011618dc679887521ae00ec48281128117239c475933f107a0d3c0f98f08808b05242f7806501f6003441f86931e7e001482180b100631c1c25b8e1a805300744da808900ce58249fb81490bde02dc01187bf0f620c4c0678f9701aa1ea401480df0542079c0b54029ac1245c437a80df02d603840f385a7226e0a6200ec7bf0046541c3ad86150c161d6403393f7016e02244da801d22e25824156802929d203ec28180a480531efc3dc80232a0e1d6caac81e50112019c00e9609044e0c3c05a819126de53e430a860b2ac2402431f85fb1e7e003441f86f5000a472449587290616045200ec067011217cc3df87b9016a008ca83875b2ab207949b794f90c2a182cab09009015a4fdc2fd8133044e061c187801d006200a479f80c50116011429289d88117185462440458c7e0ff415e800d1fae20fc28786f5000a47244958729022a23943fa81351452022c0229082826b1e2480c4029804604cc15680670c2a541c3ad860b0eb21d4c05693f7016e1efca7480fb00522b3a099c7bf0f72541c3ad95590c2a0f4c75d411984b22da208ac6390c6e)) (q (ReplayFast.packedGroup 6 0x534494890910ee20b4056800b014e10a40068073004e1c1403c87190e161c24aea89b914be1efc06e407381461da40a6892911b621dc41680a700e61c4438289b307da04fc9dc8aad28ea1c3c097897c80e702b40538ad30e1601cc4dc83ed0e122dac52f80dd8236448a03cc07900ee050a051cfa5156d01c60a6892910ee02b400580a70852003403880a301ba107409a802702a628ec09189850b3e1674561812702ad048e00580a70852003420e80ad0246001c1dc800a82a7053449480ad0016029c214800d01ba1074051878f02aa048c00385f881bb002c0a6892910ee02b40538429001a054c06e8347026a1bbc1d686d080e7002c0538429001a01d403c807314fa2b4c4f7870b28d62b2c4a389b91546260c51081812bcd055e38589b882a7002c0538429001a054c8068155801605344948877015a00240538429001a01d403b8333068e04d44c2823f1daa0f3c4e141538016028c0a689290f1e17e400580a7085200343c380ad000e2d4c09186c9068e4d4206ec00b014e10a4806800c81470534494800b014e10a4006878702a603741a3841d141617b4051949b17923be2051c8db00ea01e4051946b1f61037600580a7085200340a9814d125221dc05681350bda1da400580a708520034336919102aa01c43c380ad00e601dc09185a1293647c426184c50bc6037435a936528d21e8c212842306f62cc40bc860b019e061c7f48fb7149e532482c4155815a001c6a485e90245029e053814d80161e5c004800a828f02b408a40a782e6029c0a38f7a826b25bc4ee412391b621dc03a8079024605344a38134829b236c43b8a13128e048a0a3c0ad125221a441692ff13de28240b7800b00ea01cc80192bd047e040c24e811b048e260c5658a7c828719843814135a8d6285a091c07500f2048a053c173014e04d209fc8db027e2a7c30c8154827f01d403c946b0c0a165453a85ed151104d6382800b06c22adc093870515fa24a4416807500e61c3c097897d1596067c0818a75001e2962097c11b14b1049e38287111365048e4e7946b13ad029e97f8172804f04444a38a1c8017048c013800b02ed009e013800b02b604fc4d49475106623e40f789b91e76265a013c711015a27bc09f8ab102b6049ca3a882f2556009c1ad810d025d009e0ad9475106222340f783ee8017049c2fa813f015a009c005812300ea01e403980a713ae27144a88029028e163c0f79060814f04d409f8127004e048c05385f1006e050c0868fa1029a285a053c135027e009c09180a702ae050e534910b1456050c46c947482af01d40398acb1f4220bc4fd92ab296504d609f80270016048c03a807912aa25b44b1946b11c220cc4be87052245028e54f87051545009e01381270016048c056800712a227140ab8028804f028c093812300ea01cc09a817b0f7a009c50683ed28e228ac565810d1d05009e09a8027024e055ea3a81ef10622234099c157085d009e093800702f604d403a8073026621b441880268267001ca59813282f7028c09380070f7a05ec0a08fd113fd05ee09385f5024e04d4051812302f628345099475021a20bc46592d50be228520bdc1270f7a1d9ca4386191fa227d43878a08826b028c093800b12a61ef41f694710016001c4b881270f7a028c4a9876700f201cc4b194870c322574053896912b243d4241856b0269028e051815b80163ebc4be40a3824e17d4051807500e602b400380291f5a442a051c0a3024e01d403b947510564ce41e6815787fe3cca0a3c0ad139d028e093800b024601d40398955015a028c4e240a78be2049a051c94710f620c456585f51455009e56581328017049c09185f70016051c012400b828e1d9c0c880a7014601c403a8077015a1df43de815721f2056c79990091b0a096c507912102f20dbc2f58027220a002c286911f0bf61904185863882f3109403880cf06da01d403b8a0f22323584069838106fe24420bbc9930e2228d20b9ca350e0a28ba0b7c9b90e162b4a0adc7bd0efa051c12d815b00e601dc7998d8503ca109c1d78fe882af051c3de877d00ea01e403b815704b644720abc14702ae056e3de8767035a06bc3d641578f7a1df403c807300ee096c7f641479332051a0aac70f14b1051e0a3870f0e122b4a0a3ca5f0e0a2962091c123027f17dc0934123824604fc09380ad028d0536a528946828f01d403985f10bea051c4eb8a83147a29a42c69627142e251c43c887b119620c482b90f515962a6c52682b712d9051e2fa83bf0be21f140a188e110fa051c4a396270299051e0a188dd11aa232c4e989c9139e165431490572c26051c4ee414d8286237446a88cb14262854508858f0c52415cb098a1b028f2ba4563414380ea01e4a35923d14cd04fe0918ab5152e17c4543859500ea01e405686050052238443e89472c4e050209ac8b70a3d04ce2fa910a825f17d453e412795be1c1456c412380ea01cc056812713e604bc512894710f620c409189891596067c53f810316aa04cc3b58617251226fa099c715158a1c5c24b8a628247048c562870715b1048e1fa87c1024504be3e080ad07d2263483c8a93025e52844c4412f93e601d403994711ef229fa093c0ad024e04bc4c589a513961c3c4f7412f815a1c444f74127825e33c4099877d00ea01ccb1385f5026a251c509810d1596) (q (ReplayFast.packedGroup 6 0x1ca048c675047e02b4048892900ba030a048c675047e21a408940518bde1efc02887dd01d203cc07280910c3e1efc3c7809b143219640b4837681d303cc1f380e58c3e211a048c6a10f7e08a483380071322369404894570309036602c8ec680e708fc03940c3a66e0b32053c0a71c79026e3be878701e61e0c41f80f50186039400387851c1e026c3b7875301b20424092890d079604340748eef0f1903a66728e1b01d238d2092c77d0f0e03cc07a85b6821303cc0568a9081b31e1c07980d881eb1df43c1883f01ea3974330877d01ca001c3c28e25015a021c04d8783107e383c3c38cef206a231c45c88d7066a1dbc3ac80c7096e14e496a85d908fa040c09b813b0d261a6410390ea81eb039438880d90e0a1efc3be807f1809026e3be80f51c0e026c3888bdc8137039408487bf00a21df407287bf0212381c03f809a82131df407a962b1bfd03d63c380f3800a0032072c77d0f0a17e206cc77d2709030e32e86611ca502e66768e23127e3b72054c049000a4e1204dc70f1b6d01263be8ef10fb9008e4e086b71231001600287c100a24bfc0958109210e00143568049004501365f581eb0f5d01263e088850c3e202ca0984372235008e0248005210e008c07a87690212013405d80c325420adc05687c1024a026c23e9461041d01360248005210e04ac08486ad00460adc05680f50ed21f0437580a92542013423e8645013700240d887711b4501368438005056e0124011876901ea0424356812b0dd602a402685350136008418d83bb04561a3a054c55d018501367b7804d0696170a024c12b00921cac375404982121ab409580f5000a421c15b80ad01b204c4079804901521bbc05e83bb234502a60c78131004603d40028769021202ec06180d9065e421c05c82b70f821edc07280a908660a5429586928153097415089e30d2202a20c7c00501ea02ec05c87c11d4e291a098c0f50f82001405d80b90cda291a095c109000a421c15b92ff0256047409840f38ed202b407980ed049a45dc2de917c826300240568131024b599c0da41238c8607ac5b74109a1a603d605680230f0e00243b78791125223243ac8005035a2fac07a823f020603cc12940f59252232400487870eb2001405681ad210e08fc15b82470d3211f40d74005947e142c0024089915637f2002c005024a28fa002c0ad147e02243e083f30e7a03d448c8361036e1e3c00281230dd60422091cb7b002a190c6fe408981ea246404440f5947e03d453b808881eb28fc1948a3f03720fccac680f50ab2036476c83c51d2503d651f8a77036e02b407a954b0abe5334aee925f0f0a14cc3d3871c81eb06dc51f87c107e61cf40dc878f000a063c09183f31e7e02b43d8843b1d1a03d455d41b9947e1f0455240f5ab26414c07a408986c202b4044418f831e06de5608a3f0f820fcc10786fb2b45063e3c786f4818702b42f5850c811319d411f861b1f66030a011c18f036e022401187dc818732dc67040898f821864944959d0eaa1d4c044860d0f6e3c04737832d2a02030c6cd41b7804628fa0c7c7c107d2105409289450f720c34a3c86750c3228da095c23f0369044e0c78b888047008c003878f0bf21da43e092ff20f24d94ac1841b022606dc30c82b71d6a19b477641138f0a45cc30981132cde2a0409541b78f0a1da405685eb10a906d605681ac82631e3c36e87911252249c43481b108fa06b43d781151b4606d411f881d026106d638587050baa42ea098c131035642a20d8c791125223240d7c78f0f5e04540d7949d0e1642420d7c78f0f5e0454a4e87510e0a2bca0d6c78f022a3ecc27f4023930a06b4011869116aa059c0b281af0836550c27441af852611320d6c6170ed2537a011c6170046022c84341ab8eee432a0d4c40302f503260648028834f04742fc40638f0e040403141a5ac16488433341219c3a387a049c093024203ca0cfc3b1154d034624a80d0833b562c341419b8dc62e2c38880148317062c1a387690f161bbc13f898f285257d20ccc9ad049e0e9a0cbc54f0ded062e4c0818a831b1c2c699418b831601744948869031a127411f934d1a0a1c14681418d831601744948869093a08fc9a6818d11921c3c6888d1921ea031a0c9c61f043d06360c5866d01e601bc0c986230319064e02e892910d208fc0c7d34d067906360c5805d125221a433680f3047e0d6c081866d24421bbc977418b815a260444e40498ed2104a005c00b0091060e00593728303002c47b417d8016200a0bdc00b25e105e69009103241105de87d916482e71224242886482df07947994149829240220adc3832965055e05891251c6502c638680b10bee38aa058c70d015a32040aa85f51bd6054c33c871517da09044cc8b6f016217c470641558e1a357c0568c8125fe335419a81530bea37ac2438ad11c6e19743bc85f1229626ea0a9c27d018d05367f28dea82872fb438a8e32827f1c1c71c41358f7e0142097c0b901762a12093c70d01b9049620a81238f82416a084c73d00b103763828e30814f1c445f740a38e1a1c445f4407984ae261203bc49d2266042407940758f8a5392039cfb3059901c6aca835a8097040c02540278f1e0492005c00b0e0e2b4c386800b8016029c214800d00ea01dc056814d125221dc03883ff083a009c38283cd144101c60518071158e) (ReplayFast.packedGroup 6 0x3bf46f44009807202b400691150026357c6408b6f1542347c0f781571c7a3f946f5801d047e19d400481431c660af4193805d0bda24cc706888f26aa4b0421886310c5e06a2004c0092c42091a00ec337269a21ac43784011266017466a4013807203a488a80ad00262c040f7800d183e054c2c48571190602c43de8c7b003a100446f8c0e803b02b458081ef1291004e0069115018607bc38681530ae21624009864911e221a48928d1d27ba17d404440139c6a34843888bef0e1e3714026857103de4d4c223886c801b0034009801d224a389a00ecc73002702b406b811109e20314006803902ae03640f7801310d252cc2fa91250039035e06b800c81b305548928d5a812302c404840d78e0a055a062c0c519aa1c1466940c787da2bec1f1833302da03ac1aa400d807203140068144818b031c06281571c79031606380370189031e01c805d125224c447a800b02a6031c4a7816d01ae039406c80e98e0a3572072c05d125224c447a800b02a6031c4a7816d221e035a06cc15300ba24c447a85710e0a19240f78b6c81af20b401c8d5f1c562dbc71c8e6316961c1c0818dc3001e38ca063d0c302a6017449888f500721c445d88be71e7a2baa061c70516d902be037888080734bfc01c409d8136434a026c103021a003c6f64039809a00e400280c4809b00e40268e3d064e38ca026c0391c7a027466a8b6f001201340a6409d815a320201cc5f7085202b401c81550123449463d40398be200e40488e0d19aa056c5b7409181221c148928e30807317d401c8dea812317d48748045090e1c345b78df1066a3352039c7071e310056383801480df1da43b3876b001639b2032c50f140d016606b821680af040c1b8404595ce0f840228f3f026a1a3a026d33700ae47aa022c68f1e7e0f8405680c70e0a0114658805d125221a4585811b168601346c485ed001e040c08b823f034d0116056811100124cdc8f58b0b047e040c08d8247168601346c440398f8a1d9c49d87110e1e1c3401c8db117aa49645ab40398be21df4869910b12763cfc38685710e221c3c6858ddb17aa36c44d289a0803b1c344554015802a399433c8f3f003a026c3868ad10f82395c3fc85f11c410076005870d1cb900567328679001639b438680ad022219e472f8da11c8e19f40f78013911204ca005c0f300ba24cc447893111ea0114009800b000a005488584ad003a1c145ad81ef1e76362200ed10b0012380c7008b5d14f21c2c3b881ef25823afc17880c7293e19240ed854302f500563c7800b01e600240228013015a014400e801517022dfc7718661032e17e45bf8771015a005402e89291192249c0fc86c7164a16bc091401d80a2002c009870516ea03cc3c7800b015a004c02e8051003a1c141d6893111ea3b8c0818039168501460568059009b3f947dd40458f1e02b408a8013008a031c3828064808b002c00280f3009a0174499888f126223d4004801300a201147f284ad03de221c96084310c92076c17885650ae229e4701870b02f50146004805117022d6c771871100de0582028c7050e1601bc3a0404d80263cfc079800900ba24c447a804d00e61714002800b015a004c3c780451fca01442564073815a0072030c70d197d013600980ad0099009e056802680a307bc32485711d8d01363c7870d0e0e1db408a4013802603ca020cbdb0e2a37f2009c0410156004a020c7dd015a0014009804d0c0201744948f3f00821c3465f88c913aa04fa020c0ad000a004c026860100ba24a40288705155e010471940519bf60104718404d82021e3c3ee804d022a01443828d2b021e35b2028c1011ade043c696404d8fba04043c78115108a1c1c386810f1a65004e51f800b004a1e3c02e8929028e24c447a886921621ebc771810300264d3411f804d1d4e01441d6868f007315c401c864880a3300c19b805d124e04046d186611dfe06ac2c78be3068a2fb2026c05d125221a43c78005001600940a38013269a25cc3d78ee3020624cc44782c908620eb401cc1e90819004e00987110319004e5d587051751002e009800b01e6040431087bf08c61e3c79f83ad07f655c431087bf08c6026c01c8e8d24b2127c7e887bf0bde419c003812f132228640bc4039a0ce18843df8463000e1bd4114893d11d9002e07987bf1fa202b4009800b013a2e22005ca3f0cf202b402e892711a624a4464886906da001c028850f00720184382871117521ebc4d79353020e163c2f7818b17c22f045ff804d0ee606ac9698665001501860038bea807302b451f803900a301744948869093a08fc0894039947e1da483380130f7e00e4a09936f084655fc6d28f93298e15740d9899e807300e40c68baa807328fc0038a8f00ba24a4434934d047e24a446489270f5e01348a5847d103a523a009c03901e61efc0028051015a004c4428fd107f901660568fe5002900e62f780f300ba24a400980ad00a201640cd8039202e1c5433e8bda80731e3c06c40138026014432340138cea08fc02887bf000e026c048807300ba419c6a4841d12521ed4434835b002600e4086833e80270d1c04d80ad13a2004c03081890b564aa405790a08073014433a823f00e60174494886906aa1d3404d87bf012210743da8719068e3524080818b15de00e4134935080e7014403986748123014433a80910202)))) (q (q (ReplayFast.packedGroup 6 0xa8a012c0f3075a012c03c878f004a1bd414d4025801603cc1d68623001e17b40258a95006a01e40808045000e1e3c37a802524124b5c2e0812507662c64524404b801601e4079805d125221a40808005015a001c13f8ac100960ccc02b85e3160e0eb4081815d05320d5c1ca83150bfa30da02bc12d0015012e005812d001603cc311803504fe1e2c1d685f320362a9ca2f815d095e2c1c14c8ef7047a0b4439e403580f2002c0799661006a126424885e300961e2c13f80a5018a0eb4553404b8016188c2f68a95006a01e415e878f0dea011e0798101008a143c00783ad0586279c21c4035801e1e9409a800b0bda188c056803524ee14cc9f58557160e03dc2c34035806a1e9409a8047001603cc06e844904fe59841d68c7f104e0a640469048808f002c079827f0f161d7c3b186d30e5e156406b8586806b01e400585ed0c461e3c54a86f5004b03cc0808045075a05e2007c00b0be600943858047014203cc02e892910ee21a400280ad000e003c01a8c3700962eca01ac047001e28fc01280a1001603cc08080ad021e1c14035400f808e001c02b8025008e001c75b800b01e616b4003800e804b001402380070142002c0128491093203cc08080ad1ada044455c808f17f2043c6958de3049200d2047c047000e4342012c0970142002c0798625012603fc04c808f044641a46a782772bd6002c07f875b004a3e9a047c093012e0284005862526c6026407f80f3015602540478d4f04ee57ac2c380cd057102ae00580ff0c4a02842ce859b1ebd02661fd80991345025e04980a1001618949b180970f8e167407f4097847e011c00380f300ba24a443480ad004a025a023c00b0142011c12e824d092e04a400b40a18fba02ac843409788ea4d3464740938be6002a03cc079001501de9a68f8506b5015e0128ba6808f01dc24e88a32b16024a013c05d124e234c497890102020db425b92d30d4e1aac2ec82fd04de206c3ff4007889e002c00390850f9e3c341f6810100ba24a4013804708fa23f411f805709221cf4050859f0cf2269c3c3812280af0c5484280070f9e3c34080805d1252009c023847d11fa08fc01a87070bda19e43868e5f1c4229dc3b988450be63afc72340358c4600d425440478c46421400387cf008e001c01387cf00ba24a4842809709522a6411f82b100ae57ea04bc623210a001c1f687cf1e1a009c02e8929016208fcafd8103160e2d542248f5f0b3e025c08240b1a10a001c1f686230f9e17b41a38f0d020219e43c782e905c2025c1598d4f002e018e63f80450162059c54a80618dea05e2023c3ed008e0b4c84f4047871e14ec2aa80d70c0500d61f68c7d056600d42c880d701b6047a01ac4910069001e01387cf00ba24a443b8869210a1c1c003804b1d55001e00386790441001e38380270f9e017449480070bda19f473240078e0e3a7400387cf00ba24a4013887710d2421433c87071d56012c11040078e1a001c3838d32800f1c1c3e7805d125221a4013935302064d3411f8101066e1c343b980610c32249c842867f0fb2162c9ac8005108a002c3c3800706ce011c72383ad1d7e018c1cb83150212327a030c0270f9e01744948869124e00247c4934d00c219fc09d406180c21c342f68c6e80c31f3c02e89290012232402289d500c1005e3119363002d04fe305800882771dcc31e413595ae19d2099c06d001102fe1658b1b1da100de086967a801f1c1400740358932199a007c00f006a37f42f68e19008a02fc7268661006e395449b87191df102fe3ee85f30bea390c2f68e191caa02fc004914302da253a05fc3470b360374058819d093210747884035806a00dc043c00b1c0d00d612b80d1026617b42fa84cb008a261408e85f3075a389441f825f0afe26aa007ce511c06003c15992e4801f00d400788fb020602b472e808715ea04d201ac1330bda0fb401a861d1cae388402284b7068e1e040898dd50afe19a41d79204806b17b47108f0d1cba02b4043849d00ba08fc13189291262236c47a8135020604ec5c085f31c8e02fc00486171eba488401a413b935a18940d241359d960172099cf0d068e066451d4067847e019a098c715011104be5c7810d17b504ae6ab87051aa9012e9a69353047e012a093c007001101be037897e81ab01bc06a40f180de03c2070c06f01c104960378a5c824701bc500411b80de0b52089c06f07a10426037937a820f01bc7a340f580de50d2075c06f2b2503a6037925881cb01bc9fc40dd80de218206cc06f290d035e0378ace818b01bc25840c380de4baa058c06f2a09029e03793e6814701bc944409180de1d92039c619001101960b8967a809b2e2c3888c9080731fd4032401d84560112006c7c507ea053a004c0ad00120244006400980e600242fa800c801300340ab801d02a6003400491250bee58642f88e271bca1b543788e090ae238bc76e84b7020613d40bf847d1b7e36141b880a2803b00740268cd500121c445ca811b0071014636f8044809b007466840398e1e32d200ec0391c6600e4004801d17da046c750403981ba2b8c006401d857a2faa006c14500122fac055812719290026004801d0bee0034053401d801a002400e87c302890076006801d1a4a003471e870f00fe371200ec5f70011004e2438044801b13c400980510019004e2f98008801b) (q (ReplayFast.packedGroup 6 0x3e8c01b807d07fe036a004c093010e0014013800f000e020c031806100a2015c004816d129e02d401a40099cc60dd44174005800a009c049800f000e020c0308073002e012c028807d001205b495681f90069005e1e18016801f009c05681150126001c0308087000a026c04b87c120f201b4025400580d6003c3858093010e01bc02e800700ae018404580790142018c0568115000a4b5403380708143024c0038087001e1c2c02e8a77006a02b408a80051db9022e049800700de024c04380ad022a0014a6e406b801e1c2c049805d000e0184028804b024e024c04380ad01361efc036811480a31efc0574047a536229c02840178bde022c04d802500e60284004813f001e05b49fd85e7299a005c051887b10621c1402b80610106398c0314017808e012c00b814100d602dc73040a3804a01cc050800902da52b41ff87bb0d6a03d407e80bd0015026600489230f6d0146058805101ad025e03980a2812b03ac55e80c7240e44a42ff920280ab596434880550f0202543b085f501c90256b2c8691051201542fb878101a21d8c06a80950132414c2f1862328bd02561f980970129026624896590d220a2404c80d106923c843c083b10ec603541a380ad0bee1ef44cc811b0be259d4afc853706f203840b540d1acb21a4402a8781014a024205fc0dd017e03447a840dd81ba3d52079c0ed20e103268fe8f5101924812023c017021a011a075c0eb241503b675e80c920e503ae90685ff22550376063920e81b750442f9809a80130284004404589ce011206bc4e50089034626b80448193135402240c789b20112062c4df0089030e2718044817f136c02240b989c2011205bc571008902c625b804481571b9402240098c1a0022054c60f001102862d0800881331e040cf409787e616fa04ac3a912cd024e382800e811f02b407584a4811b030c0ba4005800a04da045c00515c1020e0028e8e80fb00146494079800a49d2037c0051c4901ae0028cf680c700146bc4061800a2e1202ec005180d015e0028e4a8097001469b4047800a344a01ac00519dd005e0028b26801f00140078d77002e34d401a8e05015a0444003907925fe02e201ac005002e34d40078d770f820fa439e80a8802f005c2f68005002e1e140078d770f8202b40888007170638140998005004e003c6bb806f2709009e00290be802f001472e8005002e003c6bb87c10e221c3c60280b71bad005e0028017015a044400380b91c09005e002800f25fe35da007c0051cda00140568111001e005c20e8347006a4fc40b680071706009c72481ef008e381449f87cb105e4aac4658aaa808f00140078017083a0d1c01a93f102da001c5c180271c9207bc2f68e23008e24b40044047800a00d472e8027008d005e002800f009639243df8e5d0e1e005c6eb404b800a001c5c180ad0222012c49f81ef00ae02fc6024057800a02b408880071706012c736893f19da3814a59886d10623b440418ec1062a046405c404b800a02b40888ced066a001c5c180271c9207bc01a85ed1c4639740058047001218a43878dd701da0114081960502a1011e00280ad0222003c1f68007170639240f78adb008a15c41b989490c920c541ff88f1105a21a412b80c701a20ba41598683009e3c4201ac0052085009e00287bf001e4e140028017815e42fa007c0050016003c72487bf217e01fc9c2400f800a34d40568111000e2e0c0f7800f1c0a24fc04d93dd1f463e1ca6e8869001205b4711888929b20f7c217400f800a002c0038b831a6a10a40568111001e2cac00280ad0222001c5c18d350016003c1ff8017004b00149c2401781da0474045815d0512059c1ca400f800a07bc19b886b15ea4e12005c0051cd9001e085800581e60014007800b130a001a007c0070016125c87f805d125221a4056878f047e097400b8103022d00160029086800f28fc002c0050cea095c3ee4005804a09541248257001603cc08085ed0c461e3c01a8d4f000a0d1c003800f02da011c2e08062800f002c0798005068e00d42f983ad004a095c11f805d125221a42f68045015a001c0148e1106b60d543b981030e9a1d3c19c8b07004e218c71f814b10ad003e0258005004a095c005800f01e609241d68255047e01744948869105a015c0818b070c21012e0028035001617cc0128257047e03cc02e892911b621a400785ed015a001c5818b7116c20d6c9af810300122c1c7ae8862800b00d400585f3001e03cc2f6802504ae09241d68255047e01744948869008a0af405680070192012c5838017008e178c23e816d27f6215c0028b03269a2c82002c007090202b402e892910d20324499888f126223d449788a9105a040402b8005269a0d5468a8d290e9a1d3c19c8026800b0014003800f015a276c61b8c85184631c464684312b7e192439c82f1080a15940bd4057800a02b4003835b1cc630da025c00b01e601744948869105a003c00280ad000e040c63f835b188a30dc5818c2320660022023c02504aa092400580351a9e03cc58381d310c500d600585f301e60eb40128257047e01744948869001e0014056800700fa01ec4bc89df06b613ccafb4025801604b4005862301e617b40258a9500f20af4012827700ae005c01a828d008d015e00580f3075a0404022878f0b82018201ac0f300f20eb4025878f0dea) (ReplayFast.packedGroup 6 0x642f885f5015a3d44150879b0f321bc437984cd003a2c5407890e720a655042878351057a03642c985312001003e0028021003217c42fa82931ea2483c00780b923fa454c234801720a5009e00680050a7a032c06680190be217d405691e3004e47d4213877d0f7a4a7489286f11432007458a90e72ba603c406c83d706d1009e010800105de017c013818102fa1f9c17d90e102ba3d44a879074804f075c0e68023a1c2057c8b54021800a00641449618803300143be87bd0be24a743788a19224a008c8ca8021043609a42fa8f510532007401e849f027a00342878f51241648149d387e7261a224400c8c3b242207143db80bb019650b4074804a8047001401082690be217d404092770efa1ef494e912521f23d4414c801d01de1104235916b20021c9c00f90748043000400291950bea3d4402d80210f361e6414686f10de6478c9bb87e70fd21fd4011801d093e143c5209001009e0294072808d070e1eda011c0050be2552c93b803302264844905827b044a0e1c179946521c2075c8fa4021800a3d442f885f52cb2483c00780b9006647f43bf9563093e4e2480e804f0f46099200fc00500761bcc9d3849f00721fa200ac00d000a12b402b910b03de00542e3802101121c34b0c83c10de2007a010d1250009007e15f85750e2a45a4389903721da296c6b08f4d0b263ff200ac005002a449400285f11bb500560289638801b00141de800c80231c3466f400d800a2b44002929d0de600142f88047009200440068015003d003600680ad004a0434098812e802b00940088021015a00544e887e2803f001415f8021001a011c0248025013a02b400f807710da233c839857501da527200fc0050be2011c0248011003e08fc00a8022803f00340568025021a04bc1218088802b001415f85f7004a005401080ad1f6a059414e80c90afe1cfc0de814920ba009c00f802f0271008e00285f7004a0afc00a8049008e0274006907501da3af407990730afe14b42ba850f000608c42c982431a590056002929d0de600540d1802b0046009402480110081008e0028049001a011c94e86d5004a027408694f7009a1d343a78333066e1a1c2d989190062233438c8269004624043548d30809b00140068047021a0124012809d253a37c41ab801310ce21b499c88cf2b2e4b5403986f3000a1df400687c51a5a026470c402b800a00340238049004a36d4086809d1a0a53742f88dba8023005401581a3002100ae002802b000a1df4ac383ff00c201240068025013a4bfc343804d06b101860268049008e009404e800d1a2236d40328096809b0014024800d008e0054012809d0efa00840568f85021a17c46ef8db525fe561c04b8cc507fe05c43148f9e802300140248047002a009404e877d004202b40088f852b0e0ffc026807500090046002806107e6011c012809d253a1df401087c500c631e4228841b002245aca6b912b032a400403d8def024a0c9420480c880c701840b29074809300140068047002a00943be87c51de202dc03194e503d20124324809711e2232438682330111018e002877d1de228fa030c0050bee15fc7a0852b037a4bfc002877d2b0e106c012809d0bee1f140a480851db231e2026c005001a07a40248649012e23c443b889e808f010c0108b3e808742240024015800a17dc0108043002a2dd2021c015008501163bc871b0cc202c44494043800a17dc3be80211de22aca00ac005002a17dc012809d02820034885877d0f8a01b4015c0970091005600285f700424a7400a86f317e1005600280250bee0052010c205004100a63798004804300141fa87c508ae0084149805c804300141fa87c508ae0ca4002802515a2008437987010606174c0154021800a1f142f8802900ae15fc56883f508ae00840c880250852127c00e95611ffe010c0228ffb22ce47fc3199640808b031402240439ea63c3c77d8b731d46073c02140459ea24834022916a80430014069809f2ad6008456880570afe00742f884ca808b073c034402992960012006c00d00a202b40148c550e1e31d2014c005015a17dc014800d02ee2b440128045009a317c629804718b5013600280ad0bee00a40d1804515a200943878c6d192e4a6c05888cd11521e7406b4045800a449400680ad004a05cc2e7400d815a04443828005015a0114088800d1d9901160028ad1000a013402280ad0f8a018403f8c9080c3001401280510bee02740568029009a025c0308045016e018c582812116763092031c00500a217dc0568029012e1f14031807f18e1018e05b86290eee02c447785d680c30014026804500a202b40128aff18c2319c0c98c6d1e8200a403980b71e620274b1d404d800a01143be8ef1015a013202bc5f7000901163868005077e01743788005015a0efc2fb8029004a31b4009805118ea16342d888cd120222a447f8057192e1ddc058865d2562011435386ab0d1218bc318803d05fa060a02ed29d0009015e00280ad0daa039c0558a05192d01462f880048097576c04a4037a02e2dea01aca1f0009009e37f844c801f02fc0079208804b17d40024017800a1dfc3768dd31d9d003e0619204801738443868e1280131bc4002c00b004e00142f68009004a095c0d340098be60012003c0730151001601281470126003c0038061010e0014004804b02e2))) (q (ReplayFast.packedGroup 5 0x2401e801114860574003800f001a015c0778005006a4124067800101a606ec8178037016e0e4a008c04900220024030800708461cca008c009000e01044908394800f012c007800b004a127c00380490ab2017402380cb01763dac0258094801f002c012813d093e00fc004806f008e107400781868007002c02e800300223d2400f8ff88023004c40680111e1d004e005805d1e72007c7f74011901a4c547514003a0de412c001903b262a418a007c0e9147d0036005801b005a010c01284a48017015c005807b010202cc06081bd0b0e00047ff8a51016e2982005c05100ba002c036805e8017002c02c80bb00c9002e004801d001a002c1fb400d807e3f3c004400b8ab20122004c05d0012002c01f803b1486003402881592b9a03e433b8090801b003412b8ea700520f1a006c05d005228fa005c043004a015c006805900a2002c00780008017002c0d180b7015a0e946678ddf1c3236ec19a871500262f8c6f8806716cd003602c800d00ae003e07d94410091003602c85c700be0034012803b015a05ac029801c801b009402c85c700be015c006857f076900362e380250022016402f800f01623d34031803f0076015c056850f00d201ac02a805b001a00746b090e71ffa05d42c98299057a5502008c063007e00ec026400f801e016402b801900a2048400a801119d100660568af0802b009401f80151c7e37e47268edd021a02dc5bb80010afe019c5fb40158032004c70087110029006619a8715002a41040818018802b442c7008bd7016e00042bf80e90029006638a8335253637c4468888f10de400c11f870d16fe30047de95ae801f003c0288032801f006402c8021001e008a010c02500ba1b5405680310b1a00840178027066a011401c40218b1a02b432e80130e1a4a6c0159035118d0066010870d00310166004805c802b00545ac405380a604f409c849f00d2023a006c00d00b1001606f800480df05bc002406d81c60012035c00d06f101a60b1800480cf2664002406583420012031ca5b000901862e4800480bf0afc002405b801a43b202ac00d206d01360068596809743e40024049a0120012023cf33000901064cd8004807f1ef4002403d8f02001201dc77d000900e60068d6c806700340954031801a12b2017c00d1add00ae0068c3c804f003461b4023801a35ca010c00d194d00660068caa802f0f04002400f801a1192000c005015a17d400c80170002003cb2c80c90f361bcc58a90e72a82015429880a680033d44002800f23c6008400082ef002e00642f885f52cb21bc47ce84cd23fa14f4906803f030607640e78022802f001400780270042) (q (ReplayFast.packedGroup 1 0x127c2878009007a000414c838b071a0394027815f205e000c8a08fc914060b1c8b04005801200f4008800b004a04f4873800d020e0e240234001807e) (ReplayFast.packedGroup 0 0x2e01740148005001600440ae800f004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38565 : (runProg 6 (evenMask 217) (s38565,get4 s38565 0) p38565).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h54 h64 h68 h76 h84 h100 h108 h111 h117 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38565 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3384,(R Z6996 u28 28),(R u1 Z4 1)⟩,⟨Z794,(R Z4353 u117 117),(R Z7746 u28 28),Z794⟩,⟨Z1554,(R Z5304 u120 120),Z1554,Z1554⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5780 u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3609,(R Z7149 u111 111),(R u71 (R u65 Z233 65) 71)⟩,⟨Z958,Z4590,Z958,Z958⟩,⟨Z1714,(R Z5394 u120 120),Z1714,Z1714⟩,⟨(R u54 Z2572 54),(R Z6310 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨Z436,Z3784,Z7293,Z436⟩,⟨(R u71 Z1158 71),Z4944,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1899,Z5536,Z1899,Z1899⟩,⟨Z2738,(R Z6786 u68 68),Z2738,Z2738⟩⟩,⟨⟨Z635,(R Z4110 u120 120),(R Z7471 u111 111),Z635⟩,⟨Z1373,(R (R Z5051 u117 117) u120 120),Z1373,Z1373⟩,⟨(R Z2078 u100 100),(R Z5664 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3048 121),Z6884,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3441,Z7042,(R u65 Z23 65)⟩,⟨(R u1 Z821 1),(R Z4411 u120 120),Z7801,(R u1 Z821 1)⟩,⟨(R u127 Z1595 127),Z5333,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2390 126),(R (R Z5811 u117 117) u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z298,Z3647,Z7181,Z298⟩,⟨(R u84 (R Z1021 u68 68) 84),(R Z4637 u120 120),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨(R Z1760 u100 100),(R Z5427 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2620,(R Z6720 u68 68),Z2620,Z2620⟩⟩,⟨⟨Z473,Z3840,(R Z7340 u111 111),Z473⟩,⟨(R (R Z1207 u8 8) u20 20),Z4973,(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨Z1951,Z5564,Z1951,Z1951⟩,⟨Z2832,(R Z6811 u68 68),Z2832,Z2832⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4218,(R Z7578 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨Z1421,Z5224,Z1421,Z1421⟩,⟨(R u121 Z2121 121),(R Z5696 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3119,Z6902,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R Z7079 u111 111),(R u1 Z40 1)⟩,⟨Z873,(R Z4494 u100 100),Z873,Z873⟩,⟨Z1641,(R Z5352 u100 100),Z1641,Z1641⟩,⟨Z2463,(R Z5839 u117 117),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z326 71),Z3692,(R Z7217 u28 28),(R u71 Z326 71)⟩,⟨Z1079,(R Z4684 u120 120),Z1079,Z1079⟩,⟨Z1803,Z5467,Z1803,Z1803⟩,⟨Z2652,(R Z6741 u68 68),Z2652,Z2652⟩⟩,⟨⟨(R Z514 u12 12),Z3931,(R Z7401 u28 28),(R Z514 u12 12)⟩,⟨(R u121 Z1268 121),(R Z4997 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1984 7),(R Z5604 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u54 Z2894 54),(R Z6833 u68 68),(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z702,Z4248,Z7616,Z702⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5254 u100 100) u117 117),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u108 Z2177 108),(R Z5728 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6925,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3547,Z7111,(R u7 (R u1 Z101 1) 7)⟩,⟨Z908,(R Z4544 u120 120),Z908,Z908⟩,⟨(R u1 Z1672 1),Z5373,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),(R Z5958 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u1 Z389 1),Z3741,(R Z7252 u28 28),(R u1 Z389 1)⟩,⟨(R Z1124 u118 118),(R Z4724 u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1834,(R Z5495 u117 117),Z1834,Z1834⟩,⟨Z2674,(R Z6762 u68 68),Z2674,Z2674⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4082,(R Z7434 u28 28),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1331,Z5023,Z1331,Z1331⟩,⟨(R Z2024 u111 111),Z5630,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2962 121),(R Z6854 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4294,(R Z7690 u28 28),(R u71 Z739 71)⟩,⟨(R Z1496 u125 125),(R Z5281 u117 117),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 Z2224 108),Z5759,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3337,Z6964,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3390,Z7002,(R u1 Z10 1)⟩,⟨Z798,(R Z4359 u120 120),(R Z7752 u28 28),Z798⟩,⟨Z1559,Z5314,Z1559,Z1559⟩,⟨Z2339,Z5790,Z2339,Z2339⟩⟩,⟨⟨(R Z269 u8 8),Z3615,(R Z7155 u111 111),(R Z269 u8 8)⟩,⟨(R u84 Z1000 84),(R Z4607 u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1729,(R Z5400 u120 120),Z1729,Z1729⟩,⟨(R Z2584 u58 58),(R Z6542 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z457,Z3803,Z7299,Z457⟩,⟨(R u71 Z1167 71),(R Z4949 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1920 u117 117),Z5544,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6791 u68 68),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z647,Z4115,Z7488,Z647⟩,⟨Z1379,Z5197,Z1379,Z1379⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z5668 u100 100) u117 117),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u121 Z3058 121),Z6888,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3449,Z7048,(R u65 Z28 65)⟩,⟨(R u1 Z830 1),Z4430,(R Z7815 u111 111),(R u1 Z830 1)⟩,⟨Z1606,(R Z5337 u120 120),Z1606,Z1606⟩,⟨Z2402,(R Z5819 u117 117),Z2402,Z2402⟩⟩,⟨⟨(R u7 Z312 7),Z3656,Z7191,(R u7 Z312 7)⟩,⟨Z1038,Z4654,Z1038,Z1038⟩,⟨(R Z1764 u100 100),(R Z5439 u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2635,(R Z6725 u68 68),Z2635,Z2635⟩⟩,⟨⟨(R u76 Z479 76),Z3859,(R Z7355 u28 28),(R u76 Z479 76)⟩,⟨(R u84 Z1219 84),(R Z4979 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1957,Z5572,Z1957,Z1957⟩,⟨(R Z2849 u63 63),(R Z6816 u68 68),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z683,Z4227,(R Z7590 u28 28),Z683⟩,⟨(R u76 Z1426 76),(R Z5231 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2128 121),(R (R (R Z5702 u100 100) u117 117) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3206 126),Z6906,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,Z7084,(R u1 Z44 1)⟩,⟨(R u84 Z891 84),(R (R Z4504 u100 100) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1650,(R Z5356 u100 100),Z1650,Z1650⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5848 u117 117),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z3708,(R Z7224 u111 111),(R u71 Z330 71)⟩,⟨(R u54 Z1089 54),(R Z4698 u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1814 u100 100),Z5475,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2658,(R Z6746 u68 68),Z2658,Z2658⟩⟩,⟨⟨Z519,Z3955,Z7406,Z519⟩,⟨(R u121 Z1276 121),Z5002,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1992 7),Z5611,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),(R (R Z6839 u28 28) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4267 u100 100),(R Z7631 u111 111),(R u7 Z707 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5261,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2200,(R Z5735 u120 120),Z2200,Z2200⟩,⟨Z3317,(R Z6936 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3564,Z7122,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z917,Z4559,Z917,Z917⟩,⟨(R u65 Z1689 65),Z5377,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2525 57),(R (R Z5990 u28 28) u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u1 Z401 1),Z3754,Z7265,(R u1 Z401 1)⟩,⟨(R Z1128 u118 118),Z4928,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1843 u44 44),(R Z5500 u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2683,(R (R Z6769 u28 28) u68 68),Z2683,Z2683⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4087,(R Z7446 u28 28),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1339,Z5027,Z1339,Z1339⟩,⟨Z2038,Z5636,Z2038,Z2038⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6860 u68 68) u111 111),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z758,(R Z4300 u117 117),Z7707,Z758⟩,⟨(R u126 Z1530 126),Z5286,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u108 Z2269 108),(R Z5764 u117 117),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3352,(R Z6972 u28 28),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3417,Z7020,(R u1 Z15 1)⟩,⟨(R u76 Z802 76),(R Z4375 u100 100),(R Z7762 u28 28),(R u76 Z802 76)⟩,⟨(R Z1579 u63 63),Z5320,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2346 u125 125),Z5796,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z289,Z3620,Z7161,Z289⟩,⟨(R u84 Z1007 84),Z4614,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1743,(R Z5405 u120 120),Z1743,Z1743⟩,⟨Z2602,Z6634,Z2602,Z2602⟩⟩,⟨⟨(R Z461 u12 12),Z3824,Z7320,(R Z461 u12 12)⟩,⟨(R u71 Z1174 71),Z4960,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1925,(R Z5548 u120 120),Z1925,Z1925⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z6797 u68 68),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z652,Z4200,Z7517,Z652⟩,⟨Z1386,Z5206,Z1386,Z1386⟩,⟨(R u57 Z2091 57),(R (R Z5683 u100 100) u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6892,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,Z7060,(R u65 Z32 65)⟩,⟨(R u65 Z847 65),(R Z4456 u117 117),(R Z7830 u111 111),(R u65 Z847 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5343,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2408,(R Z5824 u117 117),Z2408,Z2408⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z3665,Z7197,(R (R u7 Z317 7) u8 8)⟩,⟨Z1051,(R Z4663 u120 120),Z1051,Z1051⟩,⟨Z1768,(R (R Z5450 u100 100) u117 117),Z1768,Z1768⟩,⟨Z2643,(R Z6731 u68 68),Z2643,Z2643⟩⟩,⟨⟨Z483,Z3863,Z7372,Z483⟩,⟨(R Z1232 u120 120),Z4985,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1968,(R Z5578 u120 120),Z1968,Z1968⟩,⟨(R u127 Z2869 127),(R Z6822 u68 68),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z689,(R Z4238 u117 117),(R Z7595 u28 28),Z689⟩,⟨(R u76 Z1430 76),Z5239,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5711,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u127 Z3255 127),Z6911,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R Z7092 u111 111),(R u65 Z69 65)⟩,⟨Z899,Z4528,Z899,Z899⟩,⟨Z1655,(R (R Z5360 u100 100) u120 120),Z1655,Z1655⟩,⟨(R u108 Z2497 108),(R (R Z5857 u117 117) u120 120),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u71 Z362 71),Z3715,Z7240,(R u71 Z362 71)⟩,⟨Z1104,(R (R Z4710 u117 117) u120 120),Z1104,Z1104⟩,⟨Z1819,Z5482,Z1819,Z1819⟩,⟨Z2663,(R Z6751 u68 68),Z2663,Z2663⟩⟩,⟨⟨(R u76 Z526 76),Z4059,(R Z7413 u28 28),(R u76 Z526 76)⟩,⟨Z1282,Z5010,Z1282,Z1282⟩,⟨(R u7 Z1997 7),Z5618,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6843 u28 28) u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z716 7),Z4278,(R Z7645 u28 28),(R u7 Z716 7)⟩,⟨Z1475,Z5266,Z1475,Z1475⟩,⟨Z2207,(R Z5743 u117 117),Z2207,Z2207⟩,⟨Z3322,(R Z6943 u111 111),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z194,Z3572,(R Z7129 u28 28),Z194⟩,⟨(R Z940 u20 20),Z4567,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1698 65),Z5384,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),(R (R Z6018 u68 68) u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3759,Z7272,(R u65 Z418 65)⟩,⟨(R u7 Z1137 7),(R Z4933 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1882,Z5511,Z1882,Z1882⟩,⟨(R u84 Z2701 84),(R Z6774 u68 68),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z609,Z4095,Z7454,Z609⟩,⟨Z1358,Z5036,Z1358,Z1358⟩,⟨Z2047,Z5641,Z2047,Z2047⟩,⟨(R u57 Z3020 57),(R (R Z6866 u68 68) u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R Z4304 u120 120),Z7725,(R (R Z779 u8 8) u12 12)⟩,⟨(R u126 Z1539 126),Z5292,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5769,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3359,Z6983,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3425,Z7036,(R u65 Z19 65)⟩,⟨Z811,Z4394,Z7777,Z811⟩,⟨(R u127 Z1588 127),(R Z5324 u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2382 126),(R Z5804 u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z293,Z3635,Z7173,Z293⟩,⟨(R u84 (R Z1017 u68 68) 84),Z4624,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1756,(R (R Z5412 u117 117) u120 120),Z1756,Z1756⟩,⟨(R Z2611 u118 118),(R Z6716 u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u76 Z467 76),Z3833,(R Z7333 u28 28),(R u76 Z467 76)⟩,⟨Z1191,Z4966,Z1191,Z1191⟩,⟨(R u54 Z1936 54),(R Z5556 u120 120),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2825,(R Z6807 u68 68),Z2825,Z2825⟩⟩,⟨⟨Z663,Z4212,Z7547,Z663⟩,⟨Z1390,Z5216,Z1390,Z1390⟩,⟨(R u121 Z2112 121),(R Z5691 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u108 Z3105 108),Z6896,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3471,Z7069,(R u1 Z36 1)⟩,⟨(R u65 Z854 65),Z4462,(R Z7852 u111 111),(R u65 Z854 65)⟩,⟨Z1637,Z5347,Z1637,Z1637⟩,⟨(R Z2425 u63 63),(R (R Z5832 u117 117) u120 120),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),Z3680,Z7204,(R u71 Z321 71)⟩,⟨(R Z1073 u117 117),(R Z4680 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1787,(R Z5460 u117 117),Z1787,Z1787⟩,⟨Z2647,(R Z6735 u68 68),Z2647,Z2647⟩⟩,⟨⟨Z491,Z3875,Z7381,Z491⟩,⟨(R u57 Z1244 57),Z4989,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z1975 u118 118),(R Z5590 u100 100),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2885,(R (R Z6829 u28 28) u68 68),Z2885,Z2885⟩⟩,⟨⟨Z696,(R Z4243 u120 120),(R Z7609 u111 111),Z696⟩,⟨(R u84 Z1435 84),Z5245,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5721 u117 117),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),Z6919,(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3521,Z7100,Z88⟩,⟨(R u84 Z904 84),(R Z4539 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1659,Z5367,Z1659,Z1659⟩,⟨(R Z2504 u111 111),(R Z5864 u117 117),(R Z2504 u111 111),(R Z2504 u111 111)⟩⟩,⟨⟨(R u71 Z369 71),Z3733,(R Z7248 u28 28),(R u71 Z369 71)⟩,⟨Z1110,(R Z4715 u117 117),Z1110,Z1110⟩,⟨Z1825,(R Z5490 u117 117),Z1825,Z1825⟩,⟨Z2668,(R Z6757 u68 68),Z2668,Z2668⟩⟩,⟨⟨Z545,(R Z4075 u100 100),Z7421,Z545⟩,⟨(R (R Z1312 u28 28) u58 58),Z5016,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u71 Z2013 71),Z5625,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),(R Z6848 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4286,Z7668,(R u7 Z723 7)⟩,⟨Z1485,(R Z5273 u117 117),Z1485,Z1485⟩,⟨(R Z2213 u44 44),(R Z5750 u120 120),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3327,Z6950,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3593,Z7138,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z947 84),(R Z4577 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1704 65),Z5390,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z6138,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z427 65),Z3764,Z7278,(R u65 Z427 65)⟩,⟨(R u7 Z1145 7),Z4938,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1894,(R Z5522 u100 100),Z1894,Z1894⟩,⟨(R u54 Z2725 54),(R Z6782 u68 68),(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨Z625,Z4100,(R Z7465 u111 111),Z625⟩,⟨(R Z1365 u28 28),(R Z5043 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2055 u8 8),(R Z5650 u120 120),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u57 Z3033 57),(R Z6872 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),Z4334,(R Z7741 u28 28),(R (R Z784 u8 8) u12 12)⟩,⟨(R u126 Z1545 126),(R Z5299 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5774,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3376,(R Z6992 u28 28),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,(R (R Z6998 u28 28) u111 111),(R u1 Z5 1)⟩,⟨(R u76 Z795 76),(R Z4355 u117 117),(R Z7748 u28 28),(R u76 Z795 76)⟩,⟨Z1555,(R (R Z5307 u117 117) u120 120),Z1555,Z1555⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5783 u117 117) u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨Z247,Z3611,Z7150,Z247⟩,⟨Z969,Z4591,Z969,Z969⟩,⟨Z1723,Z5395,Z1723,Z1723⟩,⟨(R u54 Z2573 54),Z6322,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z440,Z3789,Z7294,Z440⟩,⟨(R u71 Z1161 71),Z4946,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1902,(R Z5538 u117 117),Z1902,Z1902⟩,⟨(R Z2745 u61 61),(R Z6787 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z641,(R Z4111 u120 120),Z7472,Z641⟩,⟨Z1375,(R Z5052 u117 117),Z1375,Z1375⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5665 u100 100),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6885,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3443,(R Z7043 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R Z4412 u120 120),Z7803,(R u1 Z823 1)⟩,⟨(R u127 Z1597 127),Z5334,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2391 126),(R Z5812 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z308 7),Z3649,(R Z7185 u111 111),(R u7 Z308 7)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R Z4639 u120 120),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨(R Z1761 u100 100),(R Z5428 u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2623,(R (R Z6721 u28 28) u68 68),Z2623,Z2623⟩⟩,⟨⟨Z476,Z3841,(R Z7343 u28 28),Z476⟩,⟨(R u84 Z1209 84),(R Z4975 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1952,(R Z5568 u117 117),Z1952,Z1952⟩,⟨Z2838,(R Z6812 u68 68),Z2838,Z2838⟩⟩,⟨⟨Z679,Z4220,Z7581,Z679⟩,⟨(R u84 Z1422 84),Z5225,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2123 121),(R (R Z5698 u100 100) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3202 126),Z6903,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,Z7080,(R u1 Z41 1)⟩,⟨Z882,(R Z4496 u100 100),Z882,Z882⟩,⟨Z1642,(R Z5353 u100 100),Z1642,Z1642⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5840 u120 120),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z3694,Z7219,(R u71 Z327 71)⟩,⟨(R u54 Z1080 54),Z4686,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1805,(R Z5469 u117 117),Z1805,Z1805⟩,⟨Z2655,(R Z6742 u68 68),Z2655,Z2655⟩⟩,⟨⟨(R Z515 u12 12),Z3935,Z7402,(R Z515 u12 12)⟩,⟨(R u121 Z1270 121),(R (R Z4998 u100 100) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1986 7),(R Z5605 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2897,(R Z6834 u68 68),Z2897,Z2897⟩⟩,⟨⟨Z703,Z4259,(R Z7624 u111 111),Z703⟩,⟨Z1447,(R (R Z5255 u100 100) u120 120),Z1447,Z1447⟩,⟨Z2180,(R Z5729 u120 120),Z2180,Z2180⟩,⟨(R u126 Z3302 126),Z6931,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3548,(R Z7118 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,Z4547,Z909,Z909⟩,⟨(R u1 Z1674 1),Z5374,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2521 57),(R Z5962 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u1 Z392 1),Z3750,(R (R Z7254 u28 28) u111 111),(R u1 Z392 1)⟩,⟨(R Z1125 u118 118),Z4923,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1837,(R Z5496 u120 120),Z1837,Z1837⟩,⟨Z2677,(R Z6764 u68 68),Z2677,Z2677⟩⟩,⟨⟨(R u76 Z584 76),Z4083,Z7437,(R u76 Z584 76)⟩,⟨Z1336,Z5024,Z1336,Z1336⟩,⟨Z2030,Z5633,Z2030,Z2030⟩,⟨(R u121 Z2963 121),(R Z6856 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4297 u117 117),(R Z7692 u28 28),(R u71 Z742 71)⟩,⟨(R Z1497 u125 125),(R Z5282 u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 Z2225 108),Z5761,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3339,Z6965,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,Z7014,(R u1 Z12 1)⟩,⟨Z799,Z4362,(R Z7754 u28 28),Z799⟩,⟨Z1564,Z5317,Z1564,Z1564⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z5792 u117 117),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩⟩,⟨⟨(R Z270 u8 8),Z3616,Z7156,(R Z270 u8 8)⟩,⟨(R u84 Z1001 84),(R Z4608 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1734,Z5401,Z1734,Z1734⟩,⟨Z2589,(R (R Z6558 u28 28) u111 111),Z2589,Z2589⟩⟩,⟨⟨Z458,Z3818,Z7300,Z458⟩,⟨(R u71 Z1169 71),Z4950,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1921 u117 117),Z5545,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6794 u68 68),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z649,Z4191,(R Z7491 u28 28),Z649⟩,⟨Z1381,Z5202,Z1381,Z1381⟩,⟨Z2083,(R (R Z5669 u100 100) u120 120),Z2083,Z2083⟩,⟨(R u121 Z3059 121),Z6889,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3451,Z7051,(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z4431,(R Z7820 u111 111),(R u65 Z840 65)⟩,⟨Z1614,Z5338,Z1614,Z1614⟩,⟨Z2403,(R Z5820 u120 120),Z2403,Z2403⟩⟩,⟨⟨(R u7 Z314 7),Z3658,Z7193,(R u7 Z314 7)⟩,⟨Z1044,(R Z4658 u117 117),Z1044,Z1044⟩,⟨Z1765,(R Z5440 u120 120),Z1765,Z1765⟩,⟨Z2637,(R Z6726 u68 68),Z2637,Z2637⟩⟩,⟨⟨(R u76 Z480 76),Z3860,(R Z7357 u28 28),(R u76 Z480 76)⟩,⟨(R u84 Z1220 84),Z4981,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1961,(R Z5573 u117 117),Z1961,Z1961⟩,⟨(R Z2850 u63 63),(R Z6818 u68 68),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z684,Z4228,(R Z7591 u28 28),Z684⟩,⟨Z1427,(R Z5232 u120 120),Z1427,Z1427⟩,⟨Z2131,(R (R Z5703 u100 100) u117 117),Z2131,Z2131⟩,⟨(R u126 Z3209 126),(R Z6907 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,(R Z7085 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z892 84),Z4515,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1652,(R Z5357 u100 100),Z1652,Z1652⟩,⟨(R u108 Z2491 108),(R Z5850 u120 120),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u71 Z331 71),Z3710,Z7227,(R u71 Z331 71)⟩,⟨(R u54 Z1092 54),(R Z4699 u120 120),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z1815 u100 100),Z5476,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2659,(R Z6748 u68 68),Z2659,Z2659⟩⟩,⟨⟨(R u76 Z522 76),(R Z3963 u120 120),Z7409,(R u76 Z522 76)⟩,⟨(R u121 Z1277 121),Z5007,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1993 7),(R Z5613 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),(R (R Z6840 u28 28) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4271,Z7636,(R u7 Z710 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5262,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2202,Z5736,Z2202,Z2202⟩,⟨Z3318,Z6938,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3566,Z7123,(R (R Z163 u8 8) u12 12)⟩,⟨Z928,Z4560,Z928,Z928⟩,⟨(R u65 Z1692 65),(R Z5378 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2530,(R Z5998 u68 68),Z2530,Z2530⟩⟩,⟨⟨(R u1 Z402 1),Z3756,Z7267,(R u1 Z402 1)⟩,⟨Z1129,Z4929,Z1129,Z1129⟩,⟨(R Z1844 u44 44),(R (R Z5503 u117 117) u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2689 u20 20),(R Z6771 u68 68),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4088,(R Z7448 u28 28),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1340,Z5029,Z1340,Z1340⟩,⟨Z2041,Z5638,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6861 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z761,(R Z4301 u120 120),(R Z7709 u111 111),Z761⟩,⟨(R u126 Z1533 126),(R Z5288 u117 117),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u108 Z2271 108),(R Z5765 u120 120),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3353,Z6975,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3418,(R Z7028 u111 111),(R u1 Z16 1)⟩,⟨(R u76 Z803 76),Z4383,Z7769,(R u76 Z803 76)⟩,⟨Z1580,Z5321,Z1580,Z1580⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z5799 u120 120),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩⟩,⟨⟨Z290,Z3627,(R Z7164 u111 111),Z290⟩,⟨(R u84 Z1009 84),Z4615,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1744,Z5406,Z1744,Z1744⟩,⟨(R Z2607 u118 118),(R Z6713 u68 68),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R Z462 u12 12),Z3825,(R Z7322 u28 28),(R Z462 u12 12)⟩,⟨(R u71 Z1175 71),Z4961,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1928,Z5549,Z1928,Z1928⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6798 u68 68),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z653,Z4203,(R Z7524 u28 28),Z653⟩,⟨Z1387,Z5211,Z1387,Z1387⟩,⟨(R u57 Z2093 57),(R (R Z5684 u100 100) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6893,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3458,Z7061,(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R Z4458 u120 120),(R Z7831 u111 111),(R u65 Z849 65)⟩,⟨Z1633,Z5344,Z1633,Z1633⟩,⟨Z2412,(R Z5825 u120 120),Z2412,Z2412⟩⟩,⟨⟨(R u71 Z318 71),Z3666,(R Z7199 u111 111),(R u71 Z318 71)⟩,⟨Z1054,Z4666,Z1054,Z1054⟩,⟨Z1770,(R (R Z5451 u100 100) u120 120),Z1770,Z1770⟩,⟨Z2644,(R Z6732 u68 68),Z2644,Z2644⟩⟩,⟨⟨Z484,Z3864,Z7377,Z484⟩,⟨Z1235,Z4986,Z1235,Z1235⟩,⟨(R Z1971 u118 118),(R (R Z5581 u117 117) u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6823 u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z692,(R Z4239 u117 117),(R Z7596 u28 28),Z692⟩,⟨(R u84 Z1431 84),Z5241,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5713 u117 117),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),Z6912,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,Z7096,(R u65 Z70 65)⟩,⟨(R u84 Z901 84),Z4529,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1656,Z5363,Z1656,Z1656⟩,⟨(R u108 Z2498 108),(R Z5858 u117 117),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u71 Z363 71),Z3716,Z7241,(R u71 Z363 71)⟩,⟨Z1105,(R (R Z4711 u117 117) u120 120),Z1105,Z1105⟩,⟨Z1821,(R Z5484 u117 117),Z1821,Z1821⟩,⟨Z2665,(R Z6753 u68 68),Z2665,Z2665⟩⟩,⟨⟨(R u76 Z529 76),Z4067,Z7415,(R u76 Z529 76)⟩,⟨Z1288,Z5013,Z1288,Z1288⟩,⟨Z1998,Z5619,Z1998,Z1998⟩,⟨(R u121 Z2949 121),(R (R (R Z6845 u28 28) u68 68) u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4279,(R Z7646 u28 28),(R u7 Z719 7)⟩,⟨Z1476,Z5270,Z1476,Z1476⟩,⟨Z2208,(R Z5744 u120 120),Z2208,Z2208⟩,⟨Z3323,Z6944,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3579,(R Z7130 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z942 u20 20),Z4570,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1700 65),(R Z5386 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),(R Z6022 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3760,Z7273,(R u65 Z421 65)⟩,⟨(R u7 Z1139 7),(R Z4934 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1883,Z5513,Z1883,Z1883⟩,⟨(R u84 Z2707 84),(R Z6779 u68 68),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z615,Z4096,Z7459,Z615⟩,⟨Z1361,Z5037,Z1361,Z1361⟩,⟨(R Z2052 u8 8),(R Z5644 u120 120),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u57 Z3021 57),(R Z6867 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z4307,(R Z7734 u28 28),(R (R Z780 u8 8) u12 12)⟩,⟨(R u126 Z1541 126),(R Z5294 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5770 u117 117),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3372,Z6984,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3427,Z7038,(R u65 Z20 65)⟩,⟨(R u1 Z814 1),Z4399,Z7780,(R u1 Z814 1)⟩,⟨(R u127 Z1589 127),Z5327,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2384 126),Z5805,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z294,Z3642,Z7176,Z294⟩,⟨(R u84 Z1018 84),Z4627,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1757,(R Z5413 u117 117),Z1757,Z1757⟩,⟨(R Z2612 u118 118),(R Z6717 u68 68),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u76 Z469 76),Z3835,Z7336,(R u76 Z469 76)⟩,⟨Z1197,Z4968,Z1197,Z1197⟩,⟨Z1937,Z5557,Z1937,Z1937⟩,⟨Z2826,(R (R Z6808 u28 28) u68 68),Z2826,Z2826⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4214,Z7550,(R (R Z675 u30 30) u46 46)⟩,⟨Z1391,(R Z5218 u117 117),Z1391,Z1391⟩,⟨(R u121 Z2115 121),(R Z5693 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u108 Z3114 108),(R Z6898 u111 111),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3472,(R Z7072 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),(R Z4482 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1638,(R Z5348 u117 117),Z1638,Z1638⟩,⟨(R Z2426 u63 63),(R Z5833 u117 117),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z322 71),Z3689,Z7208,(R u71 Z322 71)⟩,⟨(R Z1075 u117 117),(R Z4681 u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1788,(R Z5461 u120 120),Z1788,Z1788⟩,⟨Z2648,(R Z6737 u68 68),Z2648,Z2648⟩⟩,⟨⟨Z493,Z3881,Z7398,Z493⟩,⟨(R u57 Z1248 57),(R Z4992 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1976 u118 118),(R Z5591 u100 100),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2888,(R Z6830 u68 68),Z2888,Z2888⟩⟩,⟨⟨Z699,(R Z4244 u120 120),Z7612,Z699⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5247 u100 100),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u108 Z2164 108),(R Z5722 u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z6920,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3524,Z7102,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z905 84),(R Z4540 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u1 Z1663 1),Z5368,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,(R Z5866 u120 120),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z370 71),Z3735,(R Z7249 u28 28),(R u71 Z370 71)⟩,⟨Z1114,(R Z4716 u117 117),Z1114,Z1114⟩,⟨Z1828,(R Z5491 u120 120),Z1828,Z1828⟩,⟨Z2669,(R Z6758 u68 68),Z2669,Z2669⟩⟩,⟨⟨(R u76 Z573 76),Z4078,Z7425,(R u76 Z573 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5017 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2016 71),Z5626,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),(R Z6849 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4289,Z7671,(R u7 Z725 7)⟩,⟨Z1487,(R Z5274 u120 120),Z1487,Z1487⟩,⟨(R u108 Z2217 108),Z5755,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3328,Z6954,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3595,Z7143,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z948 84),(R Z4578 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1706,Z5391,Z1706,Z1706⟩,⟨(R u54 Z2561 54),Z6142,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u65 Z428 65),Z3773,(R Z7284 u111 111),(R u65 Z428 65)⟩,⟨(R u7 Z1146 7),Z4939,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1895,(R (R Z5529 u100 100) u120 120),Z1895,Z1895⟩,⟨(R u54 Z2726 54),(R (R Z6783 u28 28) u68 68),(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨Z629,Z4104,Z7466,Z629⟩,⟨Z1368,(R Z5044 u120 120),Z1368,Z1368⟩,⟨Z2058,(R (R Z5659 u100 100) u117 117),Z2058,Z2058⟩,⟨(R u57 Z3034 57),(R (R Z6875 u68 68) u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z785 76),Z4339,(R Z7742 u28 28),(R u76 Z785 76)⟩,⟨(R u126 Z1546 126),(R Z5300 u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2295,(R Z5775 u117 117),Z2295,Z2295⟩,⟨Z3378,(R Z6993 u28 28),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3386,(R Z6999 u28 28),(R u1 Z6 1)⟩,⟨(R u76 Z796 76),(R Z4356 u117 117),(R Z7749 u28 28),(R u76 Z796 76)⟩,⟨Z1556,(R Z5308 u117 117),Z1556,Z1556⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5784 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z267,Z3613,Z7152,Z267⟩,⟨(R u84 Z997 84),Z4594,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1724,Z5397,Z1724,Z1724⟩,⟨Z2576,(R Z6362 u28 28),Z2576,Z2576⟩⟩,⟨⟨Z447,Z3795,Z7295,Z447⟩,⟨(R u71 Z1163 71),Z4947,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1908,(R Z5539 u120 120),Z1908,Z1908⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z6788 u68 68),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨Z644,(R Z4112 u120 120),Z7474,Z644⟩,⟨Z1376,(R Z5054 u120 120),Z1376,Z1376⟩,⟨(R Z2080 u120 120),(R Z5666 u100 100),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6886,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3445,Z7045,(R u65 Z26 65)⟩,⟨(R u1 Z825 1),Z4415,(R Z7809 u111 111),(R u1 Z825 1)⟩,⟨(R u127 Z1598 127),Z5335,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2393 126),(R Z5814 u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 Z309 7),Z3651,Z7188,(R u7 Z309 7)⟩,⟨Z1023,(R Z4640 u120 120),Z1023,Z1023⟩,⟨(R Z1762 u100 100),Z5433,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2632,(R Z6723 u68 68),Z2632,Z2632⟩⟩,⟨⟨(R u76 Z477 76),Z3854,Z7346,(R u76 Z477 76)⟩,⟨Z1210,(R Z4976 u120 120),Z1210,Z1210⟩,⟨Z1954,(R Z5569 u120 120),Z1954,Z1954⟩,⟨(R Z2846 u63 63),(R Z6813 u68 68),(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨Z680,Z4224,(R Z7588 u28 28),Z680⟩,⟨(R u76 Z1423 76),Z5228,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u121 Z2125 121),(R (R Z5699 u100 100) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3203 126),Z6904,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3493,Z7082,(R u1 Z42 1)⟩,⟨(R Z887 u20 20),(R (R Z4498 u100 100) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1643,(R Z5354 u100 100),Z1643,Z1643⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5841,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z3696,Z7220,(R u71 Z328 71)⟩,⟨Z1082,Z4687,Z1082,Z1082⟩,⟨Z1808,(R Z5470 u120 120),Z1808,Z1808⟩,⟨Z2656,(R Z6743 u68 68),Z2656,Z2656⟩⟩,⟨⟨(R Z517 u12 12),Z3939,Z7403,(R Z517 u12 12)⟩,⟨(R u121 Z1271 121),(R (R Z4999 u100 100) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1987 7),Z5609,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2903 u64 64),(R Z6837 u68 68),(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z704,Z4263,Z7625,Z704⟩,⟨Z1458,(R Z5256 u100 100),Z1458,Z1458⟩,⟨Z2187,Z5730,Z2187,Z2187⟩,⟨(R u126 Z3303 126),Z6933,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3550,Z7120,(R u71 (R u65 Z126 65) 71)⟩,⟨Z910,Z4554,Z910,Z910⟩,⟨(R u1 Z1675 1),Z5375,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2522 57),(R Z5978 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u1 Z395 1),Z3752,(R Z7255 u28 28),(R u1 Z395 1)⟩,⟨(R Z1126 u118 118),Z4926,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1839 u44 44),Z5497,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2678,(R Z6766 u68 68),Z2678,Z2678⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4084,Z7442,(R u108 (R u76 Z585 76) 108)⟩,⟨Z1337,(R Z5025 u117 117),Z1337,Z1337⟩,⟨Z2035,(R Z5634 u117 117),Z2035,Z2035⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6857 u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4298 u117 117),(R (R Z7694 u28 28) u111 111),(R u71 Z745 71)⟩,⟨(R Z1498 u125 125),Z5283,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2230,Z5762,Z2230,Z2230⟩,⟨Z3341,(R Z6968 u111 111),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3413,Z7017,(R u1 Z13 1)⟩,⟨Z800,Z4371,(R (R Z7760 u28 28) u111 111),Z800⟩,⟨Z1574,Z5318,Z1574,Z1574⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z5793 u120 120),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩⟩,⟨⟨Z287,Z3618,Z7158,Z287⟩,⟨(R u84 Z1003 84),(R Z4610 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1735,Z5403,Z1735,Z1735⟩,⟨Z2590,(R Z6562 u28 28),Z2590,Z2590⟩⟩,⟨⟨Z459,Z3821,Z7305,Z459⟩,⟨(R u71 Z1171 71),Z4956,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1923 u117 117),Z5546,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z6795 u68 68),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z650,Z4196,Z7494,Z650⟩,⟨Z1384,(R Z5204 u117 117),Z1384,Z1384⟩,⟨(R u57 Z2086 57),(R (R Z5676 u100 100) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3060 121),Z6890,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3452,Z7055,(R u65 Z30 65)⟩,⟨(R u65 Z843 65),Z4442,Z7821,(R u65 Z843 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5340 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2405,Z5821,Z2405,Z2405⟩⟩,⟨⟨(R u7 Z315 7),Z3661,Z7194,(R u7 Z315 7)⟩,⟨Z1046,(R Z4659 u117 117),Z1046,Z1046⟩,⟨Z1766,(R Z5444 u100 100),Z1766,Z1766⟩,⟨Z2640,(R (R Z6728 u68 68) u111 111),Z2640,Z2640⟩⟩,⟨⟨(R u76 Z481 76),Z3861,(R (R Z7359 u28 28) u111 111),(R u76 Z481 76)⟩,⟨Z1222,Z4983,Z1222,Z1222⟩,⟨Z1963,(R Z5574 u120 120),Z1963,Z1963⟩,⟨(R Z2851 u63 63),(R (R Z6819 u28 28) u68 68),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z686,Z4230,(R Z7592 u28 28),Z686⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5233,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2136,(R (R Z5705 u100 100) u120 120),Z2136,Z2136⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6909,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3501,Z7088,(R u65 Z67 65)⟩,⟨(R u84 Z894 84),Z4523,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1653,(R Z5358 u100 100),Z1653,Z1653⟩,⟨(R u108 Z2493 108),(R Z5854 u120 120),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u71 Z332 71),Z3712,Z7231,(R u71 Z332 71)⟩,⟨(R u54 Z1095 54),(R Z4700 u120 120),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z1816 u100 100),(R Z5477 u117 117),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2660,(R Z6749 u68 68),Z2660,Z2660⟩⟩,⟨⟨(R u76 Z523 76),Z4055,Z7411,(R u76 Z523 76)⟩,⟨(R u121 Z1279 121),(R Z5008 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1995 7),(R Z5614 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),(R (R Z6841 u28 28) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4274,(R Z7643 u28 28),(R u7 Z713 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5264 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2204,(R Z5739 u117 117),Z2204,Z2204⟩,⟨Z3319,Z6939,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3569,Z7126,(R (R Z164 u8 8) u20 20)⟩,⟨Z935,Z4562,Z935,Z935⟩,⟨(R u65 Z1694 65),(R Z5379 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),(R Z6002 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u1 Z405 1),Z3757,(R Z7269 u111 111),(R u1 Z405 1)⟩,⟨(R u7 Z1132 7),Z4931,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1871,(R Z5504 u117 117),Z1871,Z1871⟩,⟨Z2694,(R Z6772 u68 68),Z2694,Z2694⟩⟩,⟨⟨Z599,Z4091,(R (R Z7450 u28 28) u111 111),Z599⟩,⟨Z1341,(R Z5032 u117 117),Z1341,Z1341⟩,⟨Z2042,(R Z5639 u117 117),Z2042,Z2042⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6863 u68 68),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z768,(R Z4302 u120 120),Z7716,Z768⟩,⟨(R u126 Z1535 126),(R Z5289 u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5766,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3355,Z6976,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3422,Z7029,(R u1 Z17 1)⟩,⟨Z804,Z4387,Z7774,Z804⟩,⟨(R u127 Z1583 127),Z5322,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 Z2377 126),Z5802,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z291,Z3632,Z7165,Z291⟩,⟨(R u84 Z1011 84),Z4622,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1746,(R Z5408 u117 117),Z1746,Z1746⟩,⟨(R Z2608 u118 118),(R Z6714 u68 68),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R Z463 u12 12),Z3829,Z7325,(R Z463 u12 12)⟩,⟨Z1182,(R Z4962 u117 117),Z1182,Z1182⟩,⟨Z1931,Z5553,Z1931,Z1931⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6800 u68 68),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z654,Z4204,(R Z7526 u28 28),Z654⟩,⟨Z1388,Z5214,Z1388,Z1388⟩,⟨(R u57 Z2095 57),(R Z5687 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6894,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3469,(R Z7065 u111 111),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),(R Z4459 u120 120),Z7832,(R u65 Z851 65)⟩,⟨Z1634,Z5345,Z1634,Z1634⟩,⟨Z2423,Z5826,Z2423,Z2423⟩⟩,⟨⟨(R u71 Z319 71),Z3670,Z7200,(R u71 Z319 71)⟩,⟨Z1070,Z4667,Z1070,Z1070⟩,⟨Z1771,Z5456,Z1771,Z1771⟩,⟨Z2645,(R Z6733 u68 68),Z2645,Z2645⟩⟩,⟨⟨Z485,Z3866,Z7378,Z485⟩,⟨(R u57 Z1239 57),(R Z4987 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1973 u118 118),(R Z5582 u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u54 Z2881 54),(R Z6824 u68 68),(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨Z693,(R Z4240 u117 117),Z7598,Z693⟩,⟨(R u76 Z1432 76),(R Z5243 u117 117),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5714 u120 120),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z6914 u111 111),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3517,(R Z7097 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z902 84),Z4531,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1657,Z5364,Z1657,Z1657⟩,⟨(R u108 Z2499 108),(R Z5860 u120 120),(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R u71 Z364 71),Z3719,Z7243,(R u71 Z364 71)⟩,⟨Z1107,(R (R Z4712 u117 117) u120 120),Z1107,Z1107⟩,⟨Z1822,(R Z5485 u120 120),Z1822,Z1822⟩,⟨Z2666,(R (R Z6754 u28 28) u68 68),Z2666,Z2666⟩⟩,⟨⟨Z535,Z4071,Z7416,Z535⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5014,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2007 71),(R Z5621 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2952 121),(R (R Z6846 u28 28) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4282,(R (R Z7649 u28 28) u111 111),(R u7 Z720 7)⟩,⟨Z1481,Z5271,Z1481,Z1481⟩,⟨Z2209,(R (R Z5747 u117 117) u120 120),Z2209,Z2209⟩,⟨Z3325,Z6945,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3589,(R Z7132 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,(R Z4575 u117 117),Z943,Z943⟩,⟨(R u65 Z1701 65),(R Z5387 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z6030,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3762,(R Z7275 u111 111),(R u65 Z422 65)⟩,⟨(R u7 Z1141 7),Z4935,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1885,Z5514,Z1885,Z1885⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6780 u68 68),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z620,Z4097,Z7461,Z620⟩,⟨(R Z1363 u28 28),(R Z5038 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2053 u8 8),(R (R Z5647 u117 117) u120 120),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u57 Z3022 57),(R Z6869 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z782 u8 8),Z4327,(R Z7736 u28 28),(R Z782 u8 8)⟩,⟨(R u126 Z1542 126),(R Z5295 u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5771 u120 120),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3373,Z6985,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3428,Z7039,(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R Z4407 u117 117),Z7798,(R u1 Z817 1)⟩,⟨(R u127 Z1592 127),Z5330,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2386 126),(R Z5807 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z295,Z3644,(R Z7178 u28 28),Z295⟩,⟨(R u84 (R Z1019 u68 68) 84),Z4630,(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z1758,(R Z5415 u120 120),Z1758,Z1758⟩,⟨Z2613,(R Z6718 u68 68),Z2613,Z2613⟩⟩,⟨⟨(R u76 Z470 76),Z3837,Z7337,(R u76 Z470 76)⟩,⟨(R (R Z1203 u8 8) u20 20),Z4969,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R u54 Z1940 54),Z5560,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2828,(R Z6809 u68 68),Z2828,Z2828⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4215,Z7559,(R (R Z676 u30 30) u46 46)⟩,⟨Z1392,(R Z5219 u120 120),Z1392,Z1392⟩,⟨(R u121 Z2117 121),(R (R Z5694 u100 100) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3115,Z6899,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3475,Z7074,(R u1 Z38 1)⟩,⟨Z859,(R Z4483 u100 100),Z859,Z859⟩,⟨Z1639,(R Z5349 u120 120),Z1639,Z1639⟩,⟨(R Z2427 u63 63),(R Z5835 u120 120),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 Z324 71),Z3690,Z7210,(R u71 Z324 71)⟩,⟨Z1076,(R Z4682 u120 120),Z1076,Z1076⟩,⟨Z1790,Z5465,Z1790,Z1790⟩,⟨Z2649,(R (R Z6738 u28 28) u68 68),Z2649,Z2649⟩⟩,⟨⟨Z509,Z3915,Z7399,Z509⟩,⟨(R u57 Z1250 57),(R Z4995 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1977,(R (R Z5595 u100 100) u120 120),Z1977,Z1977⟩,⟨(R u54 Z2890 54),(R Z6831 u68 68),(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z700,Z4246,Z7613,Z700⟩,⟨(R u84 Z1438 84),(R Z5252 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 Z2166 108),Z5723,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6922 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3545,Z7105,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z906 84),(R Z4542 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u1 Z1666 1),(R Z5369 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),(R (R Z5869 u117 117) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z386 u68 68),Z3737,(R Z7250 u28 28),(R Z386 u68 68)⟩,⟨Z1116,(R Z4722 u120 120),Z1116,Z1116⟩,⟨Z1830,Z5492,Z1830,Z1830⟩,⟨Z2671,(R Z6759 u68 68),Z2671,Z2671⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4079,Z7427,(R u108 (R u76 Z576 76) 108)⟩,⟨Z1322,(R Z5018 u120 120),Z1322,Z1322⟩,⟨(R u71 Z2019 71),(R Z5628 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R Z6850 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4291,(R Z7688 u28 28),(R u71 Z733 71)⟩,⟨Z1490,Z5275,Z1490,Z1490⟩,⟨(R u108 Z2219 108),(R Z5757 u117 117),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3333,(R Z6961 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3596,Z7145,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z950 84),(R Z4579 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1712,Z5392,Z1712,Z1712⟩,⟨(R u54 Z2566 54),Z6202,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u65 Z430 65),Z3776,Z7285,(R u65 Z430 65)⟩,⟨(R u7 Z1148 7),(R Z4940 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1897,(R Z5530 u100 100),Z1897,Z1897⟩,⟨(R u54 Z2729 54),(R Z6784 u68 68),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z631,(R Z4107 u117 117),Z7468,Z631⟩,⟨Z1369,Z5045,Z1369,Z1369⟩,⟨Z2071,(R (R Z5660 u100 100) u120 120),Z2071,Z2071⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6876 u68 68),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z788,Z4342,(R Z7743 u28 28),Z788⟩,⟨Z1547,Z5301,Z1547,Z1547⟩,⟨Z2306,(R Z5776 u120 120),Z2306,Z2306⟩,⟨Z3380,(R Z6994 u28 28),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3388,(R Z7000 u28 28),(R u1 Z7 1)⟩,⟨(R u76 Z797 76),(R Z4358 u120 120),(R (R Z7751 u28 28) u111 111),(R u76 Z797 76)⟩,⟨Z1558,(R Z5310 u120 120),Z1558,Z1558⟩,⟨Z2330,(R Z5786 u120 120),Z2330,Z2330⟩⟩,⟨⟨(R Z268 u8 8),Z3614,Z7153,(R Z268 u8 8)⟩,⟨(R u84 Z998 84),Z4595,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1726,(R Z5399 u117 117),Z1726,Z1726⟩,⟨(R u54 Z2579 54),(R Z6410 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z450,Z3799,(R Z7297 u28 28),Z450⟩,⟨(R u71 Z1165 71),(R Z4948 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1919,Z5542,Z1919,Z1919⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R Z6790 u68 68) u111 111),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z646,Z4114,Z7481,Z646⟩,⟨Z1378,Z5195,Z1378,Z1378⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5667 u100 100),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6887,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3446,Z7046,(R u65 Z27 65)⟩,⟨(R u1 Z827 1),(R Z4423 u100 100),Z7810,(R u1 Z827 1)⟩,⟨Z1600,(R Z5336 u117 117),Z1600,Z1600⟩,⟨(R u126 Z2394 126),Z5817,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 Z310 7),Z3653,Z7189,(R u7 Z310 7)⟩,⟨Z1032,Z4650,Z1032,Z1032⟩,⟨Z1763,Z5437,Z1763,Z1763⟩,⟨Z2634,(R Z6724 u68 68),Z2634,Z2634⟩⟩,⟨⟨(R u76 Z478 76),Z3858,(R Z7353 u28 28),(R u76 Z478 76)⟩,⟨(R u84 Z1213 84),Z4977,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1955,Z5570,Z1955,Z1955⟩,⟨Z2848,(R (R Z6815 u68 68) u111 111),Z2848,Z2848⟩⟩,⟨⟨Z681,Z4226,(R Z7589 u28 28),Z681⟩,⟨(R u84 Z1425 84),Z5229,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2126 121),(R Z5700 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3205 126),Z6905,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,Z7083,(R u1 Z43 1)⟩,⟨(R Z888 u20 20),(R (R Z4502 u100 100) u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1646,(R Z5355 u100 100),Z1646,Z1646⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z5847 u117 117) u120 120),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z3707,Z7222,(R u71 Z329 71)⟩,⟨Z1088,(R Z4695 u117 117),Z1088,Z1088⟩,⟨(R Z1813 u100 100),Z5471,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2657,(R (R Z6745 u68 68) u111 111),Z2657,Z2657⟩⟩,⟨⟨(R Z518 u12 12),Z3947,Z7404,(R Z518 u12 12)⟩,⟨(R u121 Z1274 121),(R Z5000 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1990 7),Z5610,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),(R Z6838 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z705,Z4264,(R Z7630 u111 111),Z705⟩,⟨Z1461,Z5258,Z1461,Z1461⟩,⟨Z2189,(R Z5734 u117 117),Z2189,Z2189⟩,⟨(R u126 Z3306 126),Z6935,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3563,Z7121,(R u71 (R u65 Z127 65) 71)⟩,⟨Z915,Z4555,Z915,Z915⟩,⟨Z1680,Z5376,Z1680,Z1680⟩,⟨(R u57 Z2524 57),(R Z5986 u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u1 Z398 1),Z3753,(R Z7262 u111 111),(R u1 Z398 1)⟩,⟨(R Z1127 u118 118),Z4927,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1842 u44 44),(R Z5499 u117 117),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2680,(R Z6767 u68 68),Z2680,Z2680⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4086,(R Z7445 u28 28),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1338,(R Z5026 u120 120),Z1338,Z1338⟩,⟨Z2036,(R Z5635 u120 120),Z2036,Z2036⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6858 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4299 u117 117),Z7698,(R u71 Z748 71)⟩,⟨(R Z1499 u125 125),Z5285,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2241 u111 111),Z5763,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3351,Z6969,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3415,(R Z7019 u111 111),(R u1 Z14 1)⟩,⟨(R u76 Z801 76),Z4372,(R Z7761 u28 28),(R u76 Z801 76)⟩,⟨(R Z1577 u63 63),Z5319,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2345 u111 111) u125 125),Z5794,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩⟩,⟨⟨Z288,Z3619,(R Z7160 u111 111),Z288⟩,⟨(R u84 Z1005 84),(R Z4612 u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1736,(R Z5404 u117 117),Z1736,Z1736⟩,⟨Z2596,Z6602,Z2596,Z2596⟩⟩,⟨⟨Z460,Z3823,Z7313,Z460⟩,⟨(R u71 Z1172 71),Z4959,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1924,(R Z5547 u117 117),Z1924,Z1924⟩,⟨(R u62 (R u54 Z2786 54) 62),(R (R Z6796 u28 28) u68 68),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z651,Z4197,Z7513,Z651⟩,⟨Z1385,(R Z5205 u120 120),Z1385,Z1385⟩,⟨(R u57 Z2089 57),(R (R Z5677 u100 100) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,(R Z6891 u28 28),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,(R Z7058 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R Z4455 u117 117),Z7825,(R u65 Z845 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5342,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2406,Z5823,Z2406,Z2406⟩⟩,⟨⟨(R u7 Z316 7),Z3663,Z7195,(R u7 Z316 7)⟩,⟨Z1049,(R Z4662 u120 120),Z1049,Z1049⟩,⟨Z1767,(R Z5449 u100 100),Z1767,Z1767⟩,⟨Z2642,(R Z6729 u68 68),Z2642,Z2642⟩⟩,⟨⟨(R u76 Z482 76),Z3862,Z7370,(R u76 Z482 76)⟩,⟨(R u84 Z1225 84),Z4984,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1965,Z5575,Z1965,Z1965⟩,⟨(R u127 Z2868 127),(R Z6821 u68 68),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z687,(R Z4237 u117 117),(R (R Z7594 u28 28) u111 111),Z687⟩,⟨(R u84 Z1429 84),Z5236,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2145,Z5710,Z2145,Z2145⟩,⟨(R u127 Z3246 127),Z6910,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3503,Z7090,(R u65 Z68 65)⟩,⟨Z897,Z4526,Z897,Z897⟩,⟨Z1654,(R (R Z5359 u100 100) u117 117),Z1654,Z1654⟩,⟨Z2495,Z5855,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z333 71),Z3713,Z7233,(R u71 Z333 71)⟩,⟨Z1103,Z4702,Z1103,Z1103⟩,⟨Z1817,(R Z5478 u120 120),Z1817,Z1817⟩,⟨Z2661,(R Z6750 u68 68),Z2661,Z2661⟩⟩,⟨⟨(R u76 Z525 76),Z4056,Z7412,(R u76 Z525 76)⟩,⟨(R u121 Z1280 121),(R Z5009 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1996 7),Z5615,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),(R (R Z6842 u28 28) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4275,(R Z7644 u28 28),(R u7 Z714 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5265 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2206,(R Z5740 u120 120),Z2206,Z2206⟩,⟨Z3321,Z6941,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3570,(R Z7128 u28 28),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R Z938 u20 20),Z4564,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1695 65),Z5383,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),(R Z6006 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3758,Z7270,(R u65 Z415 65)⟩,⟨(R u7 Z1135 7),Z4932,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1879,(R Z5506 u120 120),Z1879,Z1879⟩,⟨(R u84 Z2696 84),(R Z6773 u68 68),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z605,Z4094,(R Z7451 u28 28),Z605⟩,⟨Z1355,(R Z5033 u120 120),Z1355,Z1355⟩,⟨Z2044,(R Z5640 u120 120),Z2044,Z2044⟩,⟨Z3018,(R Z6864 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z774,(R Z4303 u120 120),Z7718,Z774⟩,⟨(R u126 Z1536 126),Z5290,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5768,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3357,(R Z6982 u28 28),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3424,(R Z7034 u111 111),(R u1 Z18 1)⟩,⟨Z808,Z4391,Z7776,Z808⟩,⟨(R u127 Z1586 127),(R Z5323 u117 117),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2380 126),(R Z5803 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z292,Z3633,(R Z7170 u111 111),Z292⟩,⟨(R u84 Z1014 84),Z4623,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1755,(R Z5409 u120 120),Z1755,Z1755⟩,⟨Z2610,(R Z6715 u68 68),Z2610,Z2610⟩⟩,⟨⟨(R Z464 u12 12),Z3830,Z7332,(R Z464 u12 12)⟩,⟨Z1184,(R Z4963 u120 120),Z1184,Z1184⟩,⟨(R u54 Z1934 54),(R Z5555 u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6806 u68 68),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z657,(R Z4207 u100 100),(R (R Z7528 u28 28) u111 111),Z657⟩,⟨Z1389,Z5215,Z1389,Z1389⟩,⟨(R u57 Z2097 57),(R (R Z5690 u100 100) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6895,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3470,Z7066,Z35⟩,⟨(R u65 Z853 65),Z4461,Z7835,(R u65 Z853 65)⟩,⟨Z1635,Z5346,Z1635,Z1635⟩,⟨(R Z2424 u63 63),(R Z5829 u120 120),(R Z2424 u63 63),(R Z2424 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),Z3675,Z7203,(R u71 Z320 71)⟩,⟨(R Z1072 u117 117),(R Z4679 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1773,Z5458,Z1773,Z1773⟩,⟨Z2646,(R Z6734 u68 68),Z2646,Z2646⟩⟩,⟨⟨Z486,Z3868,(R Z7380 u111 111),Z486⟩,⟨(R u57 Z1242 57),(R Z4988 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1974 u118 118),(R Z5584 u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2884,(R Z6827 u68 68),Z2884,Z2884⟩⟩,⟨⟨Z695,(R Z4242 u120 120),Z7605,Z695⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5244 u120 120),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5715,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z6915,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3519,Z7099,(R Z87 u68 68)⟩,⟨(R u84 Z903 84),Z4532,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1658,Z5366,Z1658,Z1658⟩,⟨Z2500,(R (R Z5863 u117 117) u120 120),Z2500,Z2500⟩⟩,⟨⟨(R u71 Z368 71),Z3722,Z7246,(R u71 Z368 71)⟩,⟨Z1108,(R Z4714 u117 117),Z1108,Z1108⟩,⟨Z1824,Z5488,Z1824,Z1824⟩,⟨Z2667,(R Z6756 u68 68),Z2667,Z2667⟩⟩,⟨⟨Z538,(R Z4074 u100 100),Z7418,Z538⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5015,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2010 71),(R Z5622 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2953 121),(R (R Z6847 u28 28) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4283,Z7667,(R u7 Z722 7)⟩,⟨Z1484,Z5272,Z1484,Z1484⟩,⟨(R Z2210 u44 44),(R Z5748 u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3326,Z6946,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3591,(R Z7135 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z945 84),(R Z4576 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1703 65),Z5388,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2556 u117 117),Z6074,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3763,Z7276,(R u65 Z424 65)⟩,⟨(R u7 Z1143 7),Z4937,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1893,Z5519,Z1893,Z1893⟩,⟨(R u54 Z2723 54),(R Z6781 u68 68),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z621,Z4099,Z7463,Z621⟩,⟨(R Z1364 u28 28),Z5042,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2054 u8 8),(R Z5648 u117 117),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u57 Z3032 57),(R (R Z6871 u68 68) u111 111),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z4331,(R (R Z7738 u28 28) u111 111),(R (R Z783 u8 8) u12 12)⟩,⟨(R u126 Z1544 126),Z5298,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5772,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3375,(R Z6989 u111 111),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3430,Z7040,(R u65 Z22 65)⟩,⟨(R u1 Z819 1),(R Z4409 u120 120),(R Z7800 u111 111),(R u1 Z819 1)⟩,⟨(R u127 Z1594 127),Z5332,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2388 126),(R Z5808 u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z296,Z3645,Z7180,Z296⟩,⟨(R u84 (R Z1020 u68 68) 84),(R Z4635 u117 117),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨(R Z1759 u100 100),Z5425,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2619,(R Z6719 u68 68),Z2619,Z2619⟩⟩,⟨⟨Z472,Z3839,Z7338,Z472⟩,⟨(R (R Z1205 u8 8) u20 20),Z4971,(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨(R Z1946 u46 46),(R Z5563 u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2831,(R Z6810 u68 68),Z2831,Z2831⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4216,(R Z7568 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨Z1393,Z5220,Z1393,Z1393⟩,⟨(R u121 Z2119 121),(R (R Z5695 u100 100) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u108 Z3117 108),Z6900,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,Z7075,(R u1 Z39 1)⟩,⟨Z864,(R Z4490 u100 100),Z864,Z864⟩,⟨Z1640,Z5350,Z1640,Z1640⟩,⟨Z2454,Z5838,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z325 71),Z3691,(R Z7212 u111 111),(R u71 Z325 71)⟩,⟨Z1077,(R Z4683 u120 120),Z1077,Z1077⟩,⟨Z1791,Z5466,Z1791,Z1791⟩,⟨Z2651,(R Z6740 u68 68),Z2651,Z2651⟩⟩,⟨⟨Z512,Z3923,Z7400,Z512⟩,⟨(R u121 Z1265 121),(R Z4996 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1981 7),Z5601,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u54 Z2891 54),(R Z6832 u68 68),(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨Z701,Z4247,(R Z7615 u111 111),Z701⟩,⟨(R u76 Z1439 76),(R Z5253 u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u108 Z2173 108),Z5726,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6924,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3546,Z7107,(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,(R Z4543 u120 120),Z907,Z907⟩,⟨(R u1 Z1669 1),(R Z5370 u120 120),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2512 57),(R Z5954 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z387,Z3739,(R Z7251 u28 28),Z387⟩,⟨Z1119,(R Z4723 u120 120),Z1119,Z1119⟩,⟨Z1831,Z5494,Z1831,Z1831⟩,⟨Z2672,(R (R Z6761 u68 68) u111 111),Z2672,Z2672⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4081,Z7432,(R u108 (R u76 Z579 76) 108)⟩,⟨Z1326,Z5019,Z1326,Z1326⟩,⟨(R u71 Z2022 71),(R Z5629 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R Z6851 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4292,(R Z7689 u28 28),(R u71 Z736 71)⟩,⟨(R Z1495 u125 125),Z5278,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 Z2223 108),(R Z5758 u120 120),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3335,Z6963,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3606,Z7147,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z952 84),Z4583,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1713,(R Z5393 u117 117),Z1713,Z1713⟩,⟨(R u54 Z2567 54),Z6266,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u65 Z431 65),Z3780,(R Z7290 u111 111),(R u65 Z431 65)⟩,⟨(R u7 Z1149 7),Z4942,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1898,Z5535,Z1898,Z1898⟩,⟨Z2735,(R Z6785 u68 68),Z2735,Z2735⟩⟩,⟨⟨Z632,(R Z4108 u117 117),Z7469,Z632⟩,⟨Z1372,(R Z5048 u120 120),Z1372,Z1372⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5661 u100 100),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u121 Z3046 121),(R (R Z6881 u68 68) u111 111),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z791 76),Z4343,(R (R Z7745 u28 28) u111 111),(R u76 Z791 76)⟩,⟨Z1553,(R Z5303 u117 117),Z1553,Z1553⟩,⟨Z2310,Z5777,Z2310,Z2310⟩,⟨Z3382,(R Z6995 u28 28),Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38565 ok38565)
