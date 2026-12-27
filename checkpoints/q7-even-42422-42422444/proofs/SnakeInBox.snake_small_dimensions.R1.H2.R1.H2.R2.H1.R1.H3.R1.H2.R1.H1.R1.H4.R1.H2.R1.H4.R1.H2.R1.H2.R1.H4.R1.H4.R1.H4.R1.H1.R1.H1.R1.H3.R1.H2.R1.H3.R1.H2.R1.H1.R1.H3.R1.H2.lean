import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s34340 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 819738704393715736) (lf 1071965575314260038) (lf 155653)) (node (lf 87046201075363972919787536) (lf 1144008871808647212) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 141300197744825) (lf 9371954915616207143002) (lf 141300197744825) (lf 141300197744825)) (node (lf 630829) (lf 7010429357724455305228) (lf 630829) (lf 630829))) (node (node (lf 106507) (lf 981890277923356679) (lf 106507) (lf 106507)) (node (lf 12416491657) (lf 98963160858676) (lf 12416491657) (lf 12416491657)) (node (lf 1477220814650114056) (lf 1130491477332590612) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2056413) (lf 6272613642368306118676) (lf 2056413) (lf 2056413))) (node (node (lf 1812111379) (lf 9060679782) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 8043699256020504772672) (lf 16040583343) (lf 16040583343)) (node (lf 12396576851988690042896) (lf 138001058660388) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3490077) (lf 855766398881218582) (lf 3490077) (lf 3490077))) (node (node (lf 1261021641035644936) (lf 1008889886529028120) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 135802505322663) (lf 139646433280072) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832804045) (lf 1130514570432561222) (lf 14832804045) (lf 14832804045)) (node (lf 3342667) (lf 114359947362336) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597575) (lf 864785695783780396) (lf 130855037943876) (lf 1597575)) (node (lf 2885984291) (lf 7527136372163099492404) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 8053899364) (lf 5033746499) (lf 5033746499)) (node (lf 16040730801) (lf 6272613637970259607564) (lf 16040730801) (lf 16040730801))) (node (node (lf 918813498284261508) (lf 6711476231) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 783720904639398026) (lf 100062269603894) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982156300426) (lf 1130491477466808342) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1153061709118619886) (lf 7453232284685629177876) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 5704425491) (lf 7527082313574408159256) (lf 5704425491) (lf 5704425491)) (node (lf 1450157) (lf 9371927879724791709760) (lf 1450157) (lf 1450157)) (node (lf 14295916739) (lf 1130514568285077542) (lf 14295916739) (lf 14295916739)) (node (lf 3195179) (lf 6272631660065350516762) (lf 3195179) (lf 3195179))) (node (node (lf 828750302635262088) (lf 810742498040643628) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953526425) (lf 1008918473831350348) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664186910) (lf 16443621486) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3211615) (lf 114360215797796) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4630683653) (lf 864790093830291508) (lf 4630683653) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 1144013269854912564) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55530236715013) (lf 1130496974085505032) (lf 55530236715013) (lf 55530236715013)) (node (lf 2023635) (lf 855785093665898508) (lf 2023635) (lf 2023635))) (node (node (lf 1695883) (lf 1008923970718318603) (lf 1695883) (lf 1695883)) (node (lf 103915728511147) (lf 963870382527004726) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510062301381) (lf 1130491477735243802) (lf 121510062301381) (lf 121510062301381)) (node (lf 3260675) (lf 891813891221798932) (lf 3260675) (lf 3260675))) (node (node (lf 954846693886673028) (lf 864774698452910104) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12148170915) (lf 112156897542216) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269653364884) (lf 1130534359763107882) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3408183) (lf 909828290133966874) (lf 3408183) (lf 3408183))) (node (node (lf 156132798791692) (lf 981879282807144492) (lf 156132798791692) (lf 156132798791692)) (node (lf 8523358271) (lf 9371927890719907987540) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214430625952) (lf 87970057289736) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3342703) (lf 882806693443436586) (lf 3342703) (lf 3342703)))) (node (node (node (lf 319495) (lf 918834388870463542) (lf 319495) (lf 319495)) (node (lf 12282290339) (lf 8043744285419708792884) (lf 12282290339) (lf 12282290339)) (node (lf 56630687948871) (lf 1130493675819008012) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523800679) (lf 6124994653782087483412) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288604689) (lf 123154362826848) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 1144014369366769718) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 1130494776672829472) (lf 7449731147) (lf 7449731147)) (node (lf 3162383) (lf 7305604289999667413014) (lf 3162383) (lf 3162383))) (node (node (lf 100615985504407) (lf 8043735262827291246616) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424759956) (lf 117655797940296) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 2007224) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3522881) (lf 91270202834976) (lf 3522881) (lf 3522881))) (node (node (lf 12819095707) (lf 963864885103083564) (lf 12819095707) (lf 12819095707)) (node (lf 864796144030826654) (lf 9371927891819419615318) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 65427854647335) (lf 7453376393276635529224) (lf 65427854647335) (lf 65427854647335)) (node (lf 3219847) (lf 107763951239216) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286731) (lf 954846693215076376) (lf 114361558089808) (lf 286731)) (node (lf 106113677861009) (lf 7084369478396991160372) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115288670369) (lf 119853881802842) (lf 106115288670369) (lf 106115288670369)) (node (lf 61030076833839) (lf 8781316788803793485836) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1155211) (lf 105562445217856) (lf 1155211) (lf 1155211)) (node (lf 1515697) (lf 98964100399156) (lf 1515697) (lf 1515697)) (node (lf 50032947060803) (lf 1103475377126588436) (lf 50032947060803) (lf 50032947060803)) (node (lf 2105533) (lf 7305631310497920057364) (lf 2105533) (lf 2105533))) (node (node (lf 10134659219) (lf 139647037456490) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132681342992) (lf 954868680830386240) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101206735) (lf 1130514568150859812) (lf 15101206735) (lf 15101206735)) (node (lf 3277089) (lf 114359276273686) (lf 3277089) (lf 3277089))) (node (node (lf 88520954929289) (lf 83570937593880) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076626847213796245654) (lf 954875278302806092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 138001997611078) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375445) (lf 7305676355290286866468) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335443) (lf 981879286095626284) (lf 13556760650) (lf 1335443)) (node (lf 11476967587) (lf 864790091213045812) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 139646433427556) (lf 15235326147) (lf 15235326147)) (node (lf 140753461969072) (lf 7453205258689818394636) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 139271) (lf 9060565064) (lf 139271) (lf 139271)) (node (lf 1417261) (lf 7896125297933001785398) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 1130500273559961622) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105599) (lf 828755799856988180) (lf 2105599) (lf 2105599))) (node (node (lf 46732801155093) (lf 810731502655930392) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460881) (lf 105559962189888) (lf 12953460881) (lf 12953460881)) (node (lf 14430134419) (lf 137999850127398) (lf 14430134419) (lf 14430134419)) (node (lf 3178801) (lf 7305658335394219212826) (lf 3178801) (lf 3178801))) (node (node (lf 6107160603) (lf 819749696892747820) (lf 6107160603) (lf 6107160603)) (node (lf 172627486720042) (lf 1144026463994675276) (lf 172627486720042) (lf 172627486720042)) (node (lf 1843297) (lf 7453115184498247565320) (lf 1843297) (lf 1843297)) (node (lf 3342687) (lf 96768163708966) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074084997) (lf 981883684142137396) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499043) (lf 8265060178308352278580) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289283) (lf 1130511267736879112) (lf 117111747289283) (lf 117111747289283)) (node (lf 2056371) (lf 936849886958714892) (lf 2056371) (lf 2056371))) (node (node (lf 1433759) (lf 117657073172566) (lf 1433759) (lf 1433759)) (node (lf 97318390243469) (lf 8265123229802647207990) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769924) (lf 1130500273828397082) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3514795) (lf 7453367392674450538516) (lf 3514795) (lf 3514795))) (node (node (lf 954862087250813060) (lf 981868287690866712) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 819754100241744018) (lf 1144026463994478664) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1761367) (lf 1103490772168654896) (lf 1761367) (lf 1761367)) (node (lf 3391803) (lf 7305793443383040573466) (lf 3391803) (lf 3391803))) (node (node (lf 4228128799) (lf 94566053642284) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956079) (lf 9371954912317672259668) (lf 69823350956079) (lf 69823350956079)) (node (lf 6913040483) (lf 7453250292487068925960) (lf 6913040483) (lf 6913040483)) (node (lf 3424627) (lf 7453376411968333201450) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1368199) (lf 100062269456391) (lf 1368199) (lf 1368199)) (node (lf 12416508069) (lf 8265123228703135580212) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821735768159698950) (lf 138001058463756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798647) (lf 7305586274501646270484) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715085) (lf 123154362990688) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 1144014369366818870) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 1130507970812559392) (lf 14027448523) (lf 14027448523)) (node (lf 3293455) (lf 828750302432985110) (lf 3293455) (lf 3293455))) (node (node (lf 118209782210711) (lf 954846691940007960) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 119853881704520) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 1130511271360757822) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162439) (lf 7305703374689027883040) (lf 3162439) (lf 3162439))) (node (node (lf 2214846489) (lf 981879283881033772) (lf 2214846489) (lf 2214846489)) (node (lf 9371810785588483047582) (lf 117654590095446) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7449960547) (lf 909801897828368392) (lf 7449960547) (lf 7449960547)) (node (lf 3408255) (lf 114361021104176) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008889888743620632) (lf 107764890763326) (lf 77978150488493595035746308)) (node (lf 864779649745617040) (lf 8043600170231632674868) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 9445602264933595545776) (lf 1144034160576233562) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13503516619794991923246) (lf 5903651734897633214476) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1155085) (lf 105561169854471) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 1144013269855305780) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 134702523645972) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1153058959936684220) (lf 6272631656766815633428) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10403111059) (lf 774702703623634968) (lf 10403111059) (lf 10403111059)) (node (lf 1369129474381414416) (lf 8043744292016778559552) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1008921229322190992) (lf 1130534359360454692) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3309861) (lf 6125039693076896153626) (lf 3309861) (lf 3309861))) (node (node (lf 101715631349909) (lf 1143997876692402200) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416639157) (lf 963882477154910284) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701903) (lf 16845979722) (lf 69825498701903) (lf 69825498701903)) (node (lf 3539285) (lf 96768029491236) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1089541) (lf 94567060553772) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 9371810779537410097204) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 1130480481410842632) (lf 14161633475) (lf 14161633475)) (node (lf 679987) (lf 7305658327697637818380) (lf 679987) (lf 679987))) (node (node (lf 81605370723245044590002182) (lf 981901276328181844) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 918834386655871030) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996941) (lf 1103490770423824406) (lf 5167996941) (lf 5167996941)) (node (lf 2105537) (lf 93468420816916) (lf 2105537) (lf 2105537))) (node (node (lf 99516071190675) (lf 7084369463003828371480) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 105560230641728) (lf 1466419) (lf 1466419)) (node (lf 186922681647172) (lf 1130507971483648042) (lf 186922681647172) (lf 186922681647172)) (node (lf 3309873) (lf 7010528444612839030810) (lf 3309873) (lf 3309873))) (node (node (lf 981871590588432522) (lf 7527136367765052981292) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953559221) (lf 963886875201421396) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457250336) (lf 81372987424776) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3514795) (lf 7453376409769309945894) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 98965375451188) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 9371864822732938641460) (lf 99517413499013) (lf 99517413499013)) (node (lf 112163408068740) (lf 16442785800) (lf 112163408068740) (lf 112163408068740)) (node (lf 9224480056518695862450) (lf 104463000387596) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187857) (lf 119856096378970) (lf 1187857) (lf 1187857)) (node (lf 792728653582860428) (lf 981884782378696758) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280989720716) (lf 1130512368456482842) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3211529) (lf 111060607123476) (lf 3211529) (lf 3211529))) (node (node (lf 47832447000599) (lf 1143997876692123672) (lf 47832447000599) (lf 47832447000599)) (node (lf 1387137825643986964) (lf 116555346772040) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12618104422856248672326) (lf 16443113520) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162431) (lf 108861986488346) (lf 3162431) (lf 3162431))) (node (node (lf 6375596059) (lf 918828889097732140) (lf 6375596059) (lf 6375596059)) (node (lf 96114251527134608588390430) (lf 116556286476372) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6778806341) (lf 909828288926007304) (lf 6778806341) (lf 6778806341)) (node (lf 3375481) (lf 909820589526040618) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9739988966106397196292) (lf 100064618692662) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637129) (lf 981883682867068980) (lf 11879637129) (lf 11879637129)) (node (lf 117661100425350) (lf 1130512367516958732) (lf 117661100425350) (lf 117661100425350)) (node (lf 16577650871) (lf 6051225691885624573972) (lf 16577650871) (lf 16577650871))) (node (node (lf 11879456905) (lf 9329000548) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 963875879145504832) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 1130517866417356832) (lf 16040714443) (lf 16040714443)) (node (lf 3227927) (lf 90170020102166) (lf 3227927) (lf 3227927))) (node (node (lf 7896026205551489900678) (lf 963853890255241240) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11437512784544503578646) (lf 123152416637000) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1126020867820175514) (lf 16443228222) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3342663) (lf 891813892027105312) (lf 3342663) (lf 3342663))) (node (node (lf 4362346521) (lf 1008900881376870444) (lf 4362346521) (lf 4362346521)) (node (lf 175926223028272) (lf 117654858547286) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181459499) (lf 5534689831825006821388) (lf 7181459499) (lf 7181459499)) (node (lf 83571943604235) (lf 891820490707484740) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 1335429) (lf 83571944390680) (lf 12751454270) (lf 1335429)) (node (lf 8265006124671624741008) (lf 819754095341912116) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602263833815416992) (lf 1144037459110953056) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139654017433774) (lf 7010456379322219577356) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 112709673787525) (lf 1144019867797536832) (lf 112709673787525) (lf 112709673787525)) (node (lf 7181033515) (lf 864791191127326774) (lf 7181033515) (lf 7181033515)) (node (lf 120410416455883) (lf 16442884116) (lf 120410416455883) (lf 120410416455883)) (node (lf 1720444884563640414) (lf 6272640663966070390804) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14161240211) (lf 774702705905336344) (lf 14161240211) (lf 14161240211)) (node (lf 1450159) (lf 981890278594658368) (lf 1450159) (lf 1450159)) (node (lf 6107619411) (lf 1130507971215212582) (lf 6107619411) (lf 6107619411)) (node (lf 3260711) (lf 7010483408616565243930) (lf 3260711) (lf 3260711))) (node (node (lf 720660063086346376) (lf 7527082324569524437036) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12416639129) (lf 981896876067078220) (lf 12416639129) (lf 12416639129)) (node (lf 69825364451407) (lf 138002668699728) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391835) (lf 108862657576996) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630585349) (lf 1144008872681259052) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 981883680853655604) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530236715075) (lf 1130488177992351752) (lf 55530236715075) (lf 55530236715075)) (node (lf 2007251) (lf 7453250294686092181516) (lf 2007251) (lf 2007251))) (node (node (lf 1433745) (lf 116557293076564) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 954863183272247350) (lf 3288703013) (lf 3288703013)) (node (lf 121510062301387) (lf 16442900502) (lf 121510062301387) (lf 121510062301387)) (node (lf 3195139) (lf 7453277320681902964756) (lf 3195139) (lf 3195139))) (node (node (lf 117108257235077) (lf 9371765728147973521432) (lf 117108257235077) (lf 117108257235077)) (node (lf 450611) (lf 954875276826345544) (lf 450611) (lf 450611)) (node (lf 186922681532436) (lf 1130514568553513002) (lf 186922681532436) (lf 186922681532436)) (node (lf 3424565) (lf 7305703371390492999706) (lf 3424565) (lf 3424565))) (node (node (lf 2214764557) (lf 9371810775139363586092) (lf 2214764557) (lf 2214764557)) (node (lf 1564735) (lf 981901273710936148) (lf 1564735) (lf 1564735)) (node (lf 141302345375905) (lf 7453178234893030866952) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162479) (lf 114360350015526) (lf 3162479) (lf 3162479)))) (node (node (node (lf 7231862348606289805445) (lf 98965107179572) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10846928735012479320070) (lf 954862083894837300) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56629748359235) (lf 1130484879725854732) (lf 56629748359235) (lf 56629748359235)) (node (lf 8523817079) (lf 9396011020) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957261) (lf 119856096542810) (lf 5435957261) (lf 5435957261)) (node (lf 1433647) (lf 1008906380142968886) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 16845586458) (lf 6376005711) (lf 6376005711)) (node (lf 3178765) (lf 130851816718356) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279848181766) (lf 918817893578801176) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 99517816152213) (lf 1008923970718318664) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211594469526) (lf 138001461477438) (lf 118211594469526) (lf 118211594469526)) (node (lf 3375425) (lf 828752502127362080) (lf 3375425) (lf 3375425))) (node (node (lf 10805829787) (lf 954857686116761644) (lf 10805829787) (lf 10805829787)) (node (lf 140200686117039) (lf 981902373222563926) (lf 140200686117039) (lf 140200686117039)) (node (lf 61029808365639) (lf 1071957875511640072) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473785) (lf 909828291610361904) (lf 3473785) (lf 3473785)))) (node (node (node (lf 10268778629) (lf 100064887242806) (lf 10268778629) (lf 10268778629)) (node (lf 1368201) (lf 1008905279691817012) (lf 1368201) (lf 1368201)) (node (lf 40136939708425) (lf 137998105296908) (lf 40136939708425) (lf 40136939708425)) (node (lf 3080313) (lf 7010456383720266088468) (lf 3080313) (lf 3080313))) (node (node (lf 14027202705) (lf 139647305891940) (lf 14027202705) (lf 14027202705)) (node (lf 12819226795) (lf 105561169920064) (lf 12819226795) (lf 12819226795)) (node (lf 53331750412361) (lf 1130534359092019232) (lf 53331750412361) (lf 53331750412361)) (node (lf 3490073) (lf 7305703369191469744150) (lf 3490073) (lf 3490073))) (node (node (lf 13745439023113) (lf 981868288764755992) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091735) (lf 7114358856) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853205) (lf 1130517868833275972) (lf 14832853205) (lf 14832853205)) (node (lf 3162443) (lf 1071957877122252832) (lf 3162443) (lf 3162443))) (node (node (lf 6510092321) (lf 94565114347564) (lf 6510092321) (lf 6510092321)) (node (lf 106115691421881) (lf 1008926170010091610) (lf 106115691421881) (lf 106115691421881)) (node (lf 876621) (lf 6124985642184786214924) (lf 876621) (lf 876621)) (node (lf 9060679691) (lf 107764488323140) (lf 9060679691) (lf 9060679691)))))) (node (node (node (node (node (lf 286725) (lf 864774695634010119) (lf 936859785516154954) (lf 286725)) (node (lf 106113677910169) (lf 94566053920812) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691323553) (lf 119853881786458) (lf 106115691323553) (lf 106115691323553)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999))) (node (node (lf 221195) (lf 981890281211904064) (lf 221195) (lf 221195)) (node (lf 1515685) (lf 98964100382772) (lf 1515685) (lf 1515685)) (node (lf 1477224663142137864) (lf 1130493676355878932) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2056381) (lf 6493974571253223391252) (lf 2056381) (lf 2056381))) (node (node (lf 1812127763) (lf 9329115238) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 8265060184905422045248) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396644407632502292496) (lf 1130507971080994852) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3522845) (lf 107762206408726) (lf 3522845) (lf 3522845))) (node (node (lf 88520954929301) (lf 1008889887468552216) (lf 88520954929301) (lf 88520954929301)) (node (lf 7010591510958326464662) (lf 8053932104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008927827197329612) (lf 1130517868967493702) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3178833) (lf 7305658340891777351716) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204363) (lf 918828891312324652) (lf 114362497499206) (lf 1204363)) (node (lf 2886000675) (lf 7822284277342989189172) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 139646433280100) (lf 13356277955) (lf 13356277955)) (node (lf 2105553) (lf 828750301761896460) (lf 2105553) (lf 2105553))) (node (node (lf 7527046280383705464964) (lf 9060515912) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95669055742090) (lf 100062672257078) (lf 95669055742090) (lf 95669055742090)) (node (lf 981896882577490058) (lf 1130493676490096662) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9445881521099734106302) (lf 91269397528596) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 46732801122323) (lf 8043591147639215128600) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751766673) (lf 1008911876358930496) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 1130517866820010022) (lf 14295916691) (lf 14295916691)) (node (lf 3244331) (lf 828752501724708890) (lf 3244331) (lf 3244331))) (node (node (lf 1269787) (lf 810742498980167724) (lf 1269787) (lf 1269787)) (node (lf 864792845495992472) (lf 9371954907919625748556) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 105785658228184424664121374) (lf 16846274670) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244383) (lf 11006623780) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630814725) (lf 954862086109429812) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 7822338320538517733428) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042086981) (lf 1130500272620437512) (lf 55531042086981) (lf 55531042086981)) (node (lf 2023603) (lf 882806691430170636) (lf 2023603) (lf 2023603))) (node (node (lf 1302663) (lf 117657073123414) (lf 1302663) (lf 1302663)) (node (lf 97318390292621) (lf 963870382661222454) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 1130493676758532122) (lf 114912724033677) (lf 114912724033677)) (node (lf 3293443) (lf 936849887495585812) (lf 3293443) (lf 3293443))) (node (node (lf 954862087250813074) (lf 864774699392434200) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12148170899) (lf 112157031759944) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 138001058758704) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3424567) (lf 12349292570) (lf 3424567) (lf 3424567))) (node (node (lf 1302559) (lf 1008900880974020652) (lf 1302559) (lf 1302559)) (node (lf 35738356211759) (lf 1008922871475208276) (lf 35738356211759) (lf 35738356211759)) (node (lf 140752589553824) (lf 7453223270889304653832) (lf 140752589553824) (lf 140752589553824)) (node (lf 3482023) (lf 909828291207708714) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 954863185621057590) (lf 581639) (lf 581639)) (node (lf 12282355879) (lf 963869283015376948) (lf 12282355879) (lf 12282355879)) (node (lf 98530627489893313900199942) (lf 1130494775330652172) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523800663) (lf 6272568606372032331796) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436088337) (lf 123154631262304) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 100062672502838) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1130496975696117792) (lf 6375989319) (lf 6375989319)) (node (lf 3211535) (lf 7453178242589612261398) (lf 3211535) (lf 3211535))) (node (node (lf 118208171548823) (lf 954846690597830680) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002839869819446395028) (lf 1144031961552699464) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 2056376) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 828755800662294560) (lf 3547567) (lf 3547567))) (node (node (lf 12819095703) (lf 963864885371519020) (lf 12819095703) (lf 12819095703)) (node (lf 1144019871287656622) (lf 1008923970986836054) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 13208400242012121219142) (lf 108860778528776) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3416479) (lf 7453376415266868084784) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 963853892201398296) (lf 1071971072872398928) (lf 286739)) (node (lf 123705863905425) (lf 7527091336166825705524) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197695649) (lf 1144034160576086106) (lf 141300197695649) (lf 141300197695649)) (node (lf 69826438324303) (lf 5682272791614206427148) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1269899) (lf 105560230330375) (lf 1269899) (lf 1269899)) (node (lf 1450121) (lf 1144013269855158324) (lf 1450121) (lf 1450121)) (node (lf 58829979623499) (lf 1130496974890811412) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007261) (lf 7453205263087864905748) (lf 2007261) (lf 2007261))) (node (node (lf 10403094675) (lf 139647305891946) (lf 10403094675) (lf 10403094675)) (node (lf 1369129474381430828) (lf 954868681233039424) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101206733) (lf 1130517866685792292) (lf 15101206733) (lf 15101206733)) (node (lf 3178789) (lf 10067099670) (lf 3178789) (lf 3178789))) (node (node (lf 101715631349911) (lf 1143997876692353048) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653869361651826838) (lf 954875279242330188) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690001999) (lf 1130534361642156102) (lf 53332690001999) (lf 53332690001999)) (node (lf 3391829) (lf 7453250307880231714852) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597587) (lf 94564711235595) (lf 130855440597066) (lf 1597587)) (node (lf 12013838499) (lf 864790091347263540) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 8053932134) (lf 13624729795) (lf 13624729795)) (node (lf 974931) (lf 87970325725196) (lf 974931) (lf 974931))) (node (node (lf 647185) (lf 112159514984524) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 8043699250522946633782) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448843) (lf 138001058545686) (lf 5436448843) (lf 5436448843)) (node (lf 17249067233) (lf 7010528441314304147476) (lf 17249067233) (lf 17249067233))) (node (node (lf 3556941829) (lf 810731502924365848) (lf 3556941829) (lf 3556941829)) (node (lf 1581233) (lf 105560230625344) (lf 1581233) (lf 1581233)) (node (lf 14698569923) (lf 1130534359494672422) (lf 14698569923) (lf 14698569923)) (node (lf 3211569) (lf 91269800181786) (lf 3211569) (lf 3211569))) (node (node (lf 86871821664394) (lf 819749697295401004) (lf 86871821664394) (lf 86871821664394)) (node (lf 172627486720026) (lf 1144026463994691660) (lf 172627486720026) (lf 172627486720026)) (node (lf 53332689952801) (lf 76974940848136) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408225) (lf 891813892429758502) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221568645) (lf 1008905281906409524) (lf 13221568645) (lf 13221568645)) (node (lf 12148121765) (lf 918833286741590068) (lf 12148121765) (lf 12148121765)) (node (lf 117111747289221) (lf 1130512367248523272) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859795) (lf 12349177868) (lf 1859795) (lf 1859795))) (node (node (lf 1695903) (lf 117656804851798) (lf 1695903) (lf 1695903)) (node (lf 103915728511117) (lf 981884781036519478) (lf 103915728511117) (lf 103915728511117)) (node (lf 936861435992506508) (lf 138001058578458) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3547567) (lf 107762072190996) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 83569595187224) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 981901273039798344) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 1130512369932877872) (lf 52232641470535) (lf 52232641470535)) (node (lf 3440955) (lf 107762474844186) (lf 3440955) (lf 3440955))) (node (node (lf 6375612447) (lf 7822338316140471222316) (lf 6375612447) (lf 6375612447)) (node (lf 8523341879) (lf 116555346903124) (lf 8523341879) (lf 8523341879)) (node (lf 7181475939) (lf 96766150443016) (lf 7181475939) (lf 7181475939)) (node (lf 3506547) (lf 108863060230186) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1630343) (lf 100062269456395) (lf 1630343) (lf 1630343)) (node (lf 11208532105) (lf 981883681524891700) (lf 11208532105) (lf 11208532105)) (node (lf 118211393151171) (lf 1130507969470382092) (lf 118211393151171) (lf 118211393151171)) (node (lf 7986667575) (lf 7453160227091591118868) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456909) (lf 1144037459715145824) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 1144014369366933558) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 1130511269347491872) (lf 14027448519) (lf 14027448519)) (node (lf 3326223) (lf 7305631311597431685142) (lf 3326223) (lf 3326223))) (node (node (lf 6715326495144419672198) (lf 9371900836136794882072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 30239992635415) (lf 119854821228616) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765570287405265141786) (lf 1130512370872401982) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211591) (lf 96767761055776) (lf 3211591) (lf 3211591))) (node (node (lf 6509830175) (lf 981879284820557868) (lf 6509830175) (lf 6509830175)) (node (lf 1144019320927797406) (lf 117654858530902) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7449960523) (lf 114358336749576) (lf 7449960523) (lf 7449960523)) (node (lf 3441023) (lf 11811930160) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1106053) (lf 83571944226840) (lf 108864402407486) (lf 1106053)) (node (lf 1008894837821472912) (lf 8264961099116549947444) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 9445602264933595545760) (lf 123152148234336) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13503584176538181550126) (lf 6051225687487578062860) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5167751181) (lf 105562176946240) (lf 5167751181) (lf 5167751181)) (node (lf 3154485291) (lf 864791188845625398) (lf 3154485291) (lf 3154485291)) (node (lf 99740291179273090748661770) (lf 1130507970007253012) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2089087) (lf 6493992585651732906004) (lf 2089087) (lf 2089087))) (node (node (lf 12013723795) (lf 7527046284777389129752) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 963875880085143616) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 1130496976098770982) (lf 1728595) (lf 1728595)) (node (lf 3162407) (lf 6272613645666841002010) (lf 3162407) (lf 3162407))) (node (node (lf 101715094446217) (lf 1143997876692516888) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 963882477557563468) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825498701855) (lf 138002266046538) (lf 69825498701855) (lf 69825498701855)) (node (lf 3359063) (lf 12349374500) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 94567328989228) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 918833285130944564) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 1103463281693196296) (lf 15235375299) (lf 15235375299)) (node (lf 1666396739890462770) (lf 91268860657676) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187979) (lf 1008922873824018516) (lf 1187979) (lf 1187979)) (node (lf 3020251173) (lf 9371864823832450269238) (lf 3020251173) (lf 3020251173)) (node (lf 44535388872717) (lf 1130512368188047382) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248821441) (lf 7010555462912068419604) (lf 17248821441) (lf 17248821441))) (node (node (lf 117108257235091) (lf 819738701776470040) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421747) (lf 105561170198592) (lf 3691421747) (lf 3691421747)) (node (lf 186922681647124) (lf 1130511270018580522) (lf 186922681647124) (lf 186922681647124)) (node (lf 3326257) (lf 7453250302382673575962) (lf 3326257) (lf 3326257))) (node (node (lf 2214813717) (lf 8043645201829859950636) (lf 2214813717) (lf 2214813717)) (node (lf 12953559213) (lf 963886875604074580) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457250336) (lf 828744803935240200) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3539297) (lf 108862791794726) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074183301) (lf 98965107032116) (lf 11074183301) (lf 11074183301)) (node (lf 810742502000967812) (lf 8043735278220454035508) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 116561454579844) (lf 16845438984) (lf 116561454579844) (lf 116561454579844)) (node (lf 2007253) (lf 108861046964236) (lf 2007253) (lf 2007253))) (node (node (lf 1140957193) (lf 119855827959898) (lf 1140957193) (lf 1140957193)) (node (lf 846773498580123788) (lf 9371927874227233570870) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1695823) (lf 1103492969715548186) (lf 1695823) (lf 1695823)) (node (lf 3227913) (lf 8781559987581718446100) (lf 3227913) (lf 3227913))) (node (node (lf 84022336846697872777953286) (lf 7822338305145354944536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 169328347742228) (lf 116556286296136) (lf 169328347742228) (lf 169328347742228)) (node (lf 12618104419007622332438) (lf 16845766704) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3244351) (lf 7674755346455666966554) (lf 3244351) (lf 3244351))) (node (node (lf 4228112407) (lf 918828890037256236) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372719) (lf 1144030862041235540) (lf 106115691372719) (lf 106115691372719)) (node (lf 6778806309) (lf 936849886690279432) (lf 6778806309) (lf 6778806309)) (node (lf 3408249) (lf 8781559999676346351658) (lf 3408249) (lf 3408249)))) (node (node (node (lf 79791760533807327459983364) (lf 100062672109579) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450151) (lf 9371927873127721943092) (lf 1450151) (lf 1450151)) (node (lf 117661570228358) (lf 1130514566540247052) (lf 117661570228358) (lf 117661570228358)) (node (lf 25233924214) (lf 6272586620770541846548) (lf 25233924214) (lf 25233924214))) (node (node (lf 14026940553) (lf 9060679780) (lf 14026940553) (lf 14026940553)) (node (lf 12819243183) (lf 981890277923422272) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 16442982432) (lf 16040714439) (lf 16040714439)) (node (lf 3277079) (lf 91269531746326) (lf 3277079) (lf 3277079))) (node (node (lf 7896026205551422750854) (lf 9371909843336049639448) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512780695877238806) (lf 123153356161096) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224362949183415074970) (lf 16845881406) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3424585) (lf 909828290536620064) (lf 3424585) (lf 3424585))) (node (node (lf 6509830169) (lf 1008900881645305900) (lf 6509830169) (lf 6509830169)) (node (lf 175926223028256) (lf 1144031961552830550) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181262891) (lf 5682263784414951669772) (lf 7181262891) (lf 7181262891)) (node (lf 100064618266635) (lf 909834889216999492) (lf 100064618266635) (lf 100064618266635))))) (node (node (node (node (lf 1597573) (lf 83572212826136) (lf 108864805060676) (lf 1597573)) (node (lf 1008911880453030032) (lf 819754096281436212) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1597507) (lf 123153356243040) (lf 1597507) (lf 1597507)) (node (lf 2105583) (lf 7305604284502109274124) (lf 2105583) (lf 2105583))) (node (node (lf 112711552868493) (lf 117653516124167) (lf 112711552868493) (lf 112711552868493)) (node (lf 7181000739) (lf 864791192066850870) (lf 7181000739) (lf 7181000739)) (node (lf 120410282221763) (lf 137998642167828) (lf 120410282221763) (lf 120410282221763)) (node (lf 1720444884563640382) (lf 6494001592850987663380) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7748434236364146507923) (lf 774702706844860440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 981890278728876096) (lf 12953460911) (lf 12953460911)) (node (lf 5839151171) (lf 1130511269750145062) (lf 5839151171) (lf 5839151171)) (node (lf 3309863) (lf 7305631313796454940698) (lf 3309863) (lf 3309863))) (node (node (lf 828750302635278484) (lf 7822230229749414133804) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526453) (lf 981896877006602316) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451359) (lf 1130534362313244752) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440987) (lf 7674755351953225105444) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483134469) (lf 819754097288069172) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 98962757976116) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 1130491476527284232) (lf 46734412161093) (lf 46734412161093)) (node (lf 2007219) (lf 93467883945996) (lf 2007219) (lf 2007219))) (node (node (lf 1695889) (lf 116557561544788) (lf 1695889) (lf 1695889)) (node (lf 3288702989) (lf 954863183674900534) (lf 3288702989) (lf 3288702989)) (node (lf 114912724082829) (lf 16845553686) (lf 114912724082829) (lf 114912724082829)) (node (lf 3219847) (lf 96766955749396) (lf 3219847) (lf 3219847))) (node (node (lf 117110136316053) (lf 7822284261949826400280) (lf 117110136316053) (lf 117110136316053)) (node (lf 417827) (lf 963882476215304264) (lf 417827) (lf 417827)) (node (lf 117112149942421) (lf 1130517867088445482) (lf 117112149942421) (lf 117112149942421)) (node (lf 3506485) (lf 96767358402586) (lf 3506485) (lf 3506485))) (node (node (lf 156132798840852) (lf 918828887084433452) (lf 156132798840852) (lf 156132798840852)) (node (lf 4362592311) (lf 981901273845153876) (lf 4362592311) (lf 4362592311)) (node (lf 140752589652176) (lf 84671522357256) (lf 140752589652176) (lf 140752589652176)) (node (lf 3244399) (lf 11140841510) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1105927) (lf 98965375615028) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 954862084163272756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630151028807) (lf 1130485979237498892) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121147495) (lf 130851279847436) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731785) (lf 1144034160575987719) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 100062404050998) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 137999044821018) (lf 7449747535) (lf 7449747535)) (node (lf 3195149) (lf 6272586621870053474326) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546408279781031942) (lf 918817893981454360) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103916265447573) (lf 117654455763016) (lf 103916265447573) (lf 103916265447573)) (node (lf 135254360342678) (lf 138001998348358) (lf 135254360342678) (lf 135254360342678)) (node (lf 3408193) (lf 7453223284083444187168) (lf 3408193) (lf 3408193))) (node (node (lf 10805829783) (lf 9371900847131911159852) (lf 10805829783) (lf 10805829783)) (node (lf 140200686117023) (lf 981902373356781654) (lf 140200686117023) (lf 140200686117023)) (node (lf 56631493189671) (lf 104462731952136) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506553) (lf 12349472816) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10268844169) (lf 1144014369366392843) (lf 10268844169) (lf 10268844169)) (node (lf 12416589989) (lf 1008905280631341108) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453641) (lf 1130534357749841932) (lf 44535120453641) (lf 44535120453641)) (node (lf 2089211) (lf 7453178241490100633620) (lf 2089211) (lf 2089211))) (node (node (lf 7674638256168252833928) (lf 7114375175) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 1144019866924679232) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 1130494776941264932) (lf 53331750395977) (lf 53331750395977)) (node (lf 3375389) (lf 96767089967126) (lf 3375389) (lf 3375389))) (node (node (lf 18143619768329) (lf 981868289704280088) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107859607) (lf 8053882952) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853197) (lf 16443277380) (lf 14832853197) (lf 14832853197)) (node (lf 3195211) (lf 107762877497376) (lf 3195211) (lf 3195211))) (node (node (lf 35736342700049) (lf 94566053871660) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691421857) (lf 1008926170144309338) (lf 106115691421857) (lf 106115691421857)) (node (lf 876589) (lf 6272559594774731063308) (lf 876589) (lf 876589)) (node (lf 774702708119928856) (lf 936857586492899398) (lf 774702708119928856) (lf 774702708119928856)))))) (node (node (node (node (node (lf 548869) (lf 918817896196046872) (lf 13557497930) (lf 548869)) (node (lf 123705863954585) (lf 1144008871808679980) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744801) (lf 119854821310554) (lf 141300197744801) (lf 141300197744801)) (node (lf 69826438324327) (lf 7453151215494289850380) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 352267) (lf 1008911878976176192) (lf 352267) (lf 352267)) (node (lf 1351817) (lf 1144013269855141940) (lf 1351817) (lf 1351817)) (node (lf 1663051) (lf 1103473178103300116) (lf 1663051) (lf 1663051)) (node (lf 2105589) (lf 828750302298767380) (lf 2105589) (lf 2105589))) (node (node (lf 3422740499) (lf 8053932043) (lf 3422740499) (lf 3422740499)) (node (lf 1450033) (lf 918839883811356736) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502259728) (lf 1130511269615927332) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3178785) (lf 108861718052886) (lf 3178785) (lf 3178785))) (node (node (lf 84122774184073) (lf 9371954879332323426328) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925158) (lf 139646433312840) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 16443293766) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244369) (lf 91270471270436) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335435) (lf 954857684640038919) (lf 13288325190) (lf 1335435)) (node (lf 3422871587) (lf 8043645206227906461748) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 8053932132) (lf 13624713411) (lf 13624713411)) (node (lf 2105521) (lf 7010483400919983849484) (lf 2105521) (lf 2105521))) (node (node (lf 918828891648401546) (lf 6711476235) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 94569476931722) (lf 1144014369366540342) (lf 94569476931722) (lf 94569476931722)) (node (lf 981897982089117834) (lf 1130494776001740822) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1153061709118619838) (lf 8781397857995132813332) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 3556974613) (lf 8264952076524132401176) (lf 3556974613) (lf 3556974613)) (node (lf 12953460909) (lf 1008911876761583680) (lf 12953460909) (lf 12953460909)) (node (lf 14698602707) (lf 16443031590) (lf 14698602707) (lf 14698602707)) (node (lf 3309867) (lf 7453223280784909303834) (lf 3309867) (lf 3309867))) (node (node (lf 221203) (lf 9371756731943835041836) (lf 221203) (lf 221203)) (node (lf 4228276267) (lf 112157300392012) (lf 4228276267) (lf 4228276267)) (node (lf 105785658228184424395685918) (lf 138004682096734) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277151) (lf 7453250308979743342630) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9463472261) (lf 954862086377865268) (lf 9463472261) (lf 9463472261)) (node (lf 11611185315) (lf 7896125296833490157620) (lf 11611185315) (lf 11611185315)) (node (lf 97926090784102505085681668) (lf 138001058430984) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2056419) (lf 891813890684928012) (lf 2056419) (lf 2056419))) (node (node (lf 1433735) (lf 117656804704342) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 963870382929657910) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 1130494776270176282) (lf 121510062301325) (lf 121510062301325)) (node (lf 3318163) (lf 12349243412) (lf 3318163) (lf 3318163))) (node (node (lf 7822230218758660702340) (lf 9371810764144247308312) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388643) (lf 112157300195400) (lf 12282388643) (lf 12282388643)) (node (lf 9003002017000365523092) (lf 1130507971886301232) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3522871) (lf 104463939911706) (lf 3522871) (lf 3522871))) (node (node (lf 2214846491) (lf 94564711465004) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211743) (lf 1008922871877861460) (lf 35738356211743) (lf 35738356211743)) (node (lf 1153045214430625952) (lf 90169080578056) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3359091) (lf 12349423658) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122439) (lf 981884783653765174) (lf 1122439) (lf 1122439)) (node (lf 819750800901554310) (lf 963869283418030132) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217785703672605851654) (lf 1130496974353940492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523800631) (lf 828744804740546580) (lf 8523800631) (lf 8523800631))) (node (node (lf 5436219409) (lf 123154362843232) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 1144014369366786102) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1130500274231050272) (lf 7449731143) (lf 7449731143)) (node (lf 3244303) (lf 84672461881366) (lf 3244303) (lf 3244303))) (node (node (lf 118209782161559) (lf 954846690732048408) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857884217955877012) (lf 1008926169741606984) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232909840411) (lf 16845832286) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178821) (lf 7453250305681208459296) (lf 3178821) (lf 3178821))) (node (node (lf 855771900802187414) (lf 981879283478380588) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1144019871287656606) (lf 1008923971389489238) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 13208400242012121219110) (lf 7674755336560062316552) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359103) (lf 108863462883376) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548883) (lf 981868290979348504) (lf 1507422) (lf 548883)) (node (lf 123708011454617) (lf 7822239241346715402292) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197630113) (lf 119854821359706) (lf 141300197630113) (lf 141300197630113)) (node (lf 69826438324271) (lf 7305586270103599759372) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1400971) (lf 105560230330379) (lf 1400971) (lf 1400971)) (node (lf 1515657) (lf 98964100431924) (lf 1515657) (lf 1515657)) (node (lf 58829979639883) (lf 1103478675661520916) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007229) (lf 87970862596116) (lf 2007229) (lf 2007229))) (node (node (lf 12013707411) (lf 139647037456504) (lf 12013707411) (lf 12013707411)) (node (lf 1369121227842879504) (lf 954868682172563520) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027432081) (lf 16443015204) (lf 14027432081) (lf 14027432081)) (node (lf 3195173) (lf 130851950936086) (lf 3195173) (lf 3195173))) (node (node (lf 101715094462601) (lf 83569998086168) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653868811560468630) (lf 9371900864724097204300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701911) (lf 1130517869235929162) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424597) (lf 828759099465662500) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597603) (lf 94567328940076) (lf 13959413840) (lf 1597603)) (node (lf 15235063971) (lf 864790091615698996) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 139646433427558) (lf 14161600707) (lf 14161600707)) (node (lf 974899) (lf 7453223273088327909388) (lf 974899) (lf 974899))) (node (node (lf 647175) (lf 112159515033676) (lf 647175) (lf 647175)) (node (lf 26941055131661) (lf 918834386253217846) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 1130507970141470742) (lf 44535388921869) (lf 44535388921869)) (node (lf 17249067201) (lf 7231889370199221420052) (lf 17249067201) (lf 17249067201))) (node (node (lf 5704425477) (lf 810731503863889944) (lf 5704425477) (lf 5704425477)) (node (lf 1450129) (lf 105561170149440) (lf 1450129) (lf 1450129)) (node (lf 14698569875) (lf 1130500274902138922) (lf 14698569875) (lf 14698569875)) (node (lf 3244337) (lf 6494019610548032061466) (lf 3244337) (lf 3244337))) (node (node (lf 119857371897994) (lf 9371765739143089799212) (lf 119857371897994) (lf 119857371897994)) (node (lf 172627486654490) (lf 112158239965260) (lf 172627486654490) (lf 172627486654490)) (node (lf 193520556818512) (lf 828743704423596040) (lf 193520556818512) (lf 193520556818512)) (node (lf 3440993) (lf 12349390886) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000375941) (lf 98962757812231) (lf 10000375941) (lf 10000375941)) (node (lf 11611185285) (lf 918833287144243252) (lf 11611185285) (lf 11611185285)) (node (lf 116561924366530) (lf 1130514566271811592) (lf 116561924366530) (lf 116561924366530)) (node (lf 1859763) (lf 101164465766412) (lf 1859763) (lf 1859763))) (node (node (lf 1695919) (lf 117657073287254) (lf 1695919) (lf 1695919)) (node (lf 103915460010125) (lf 981884781170737206) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989769868) (lf 1130507970409906202) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3383707) (lf 8781532965983954173972) (lf 3383707) (lf 3383707))) (node (node (lf 30238247673875) (lf 83569997840408) (lf 30238247673875) (lf 30238247673875)) (node (lf 169328347856932) (lf 1008922871206674504) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641470487) (lf 1130514568956166192) (lf 52232641470487) (lf 52232641470487)) (node (lf 3506491) (lf 7453376403172240179226) (lf 3506491) (lf 3506491))) (node (node (lf 2080595991) (lf 8043699245025388494892) (lf 2080595991) (lf 2080595991)) (node (lf 8523341871) (lf 116556286427220) (lf 8523341871) (lf 8523341871)) (node (lf 7181492323) (lf 882806691161735176) (lf 7181492323) (lf 7181492323)) (node (lf 3539315) (lf 7674755355251759988778) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1122313) (lf 100064887078966) (lf 1122313) (lf 1122313)) (node (lf 1368229) (lf 981883681659109428) (lf 1368229) (lf 1368229)) (node (lf 963883583311200390) (lf 1130511268005314572) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 17114783959) (lf 82473304375316) (lf 17114783959) (lf 17114783959))) (node (node (lf 14026940557) (lf 6845923339) (lf 14026940557) (lf 14026940557)) (node (lf 7449600047) (lf 918839882200711232) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 1130512368859136032) (lf 16040730831) (lf 16040730831)) (node (lf 3162391) (lf 87970996813846) (lf 3162391) (lf 3162391))) (node (node (lf 7895918115861830975622) (lf 8043744270026546003992) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307581975) (lf 1144034160575987784) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126020867820241098) (lf 1130514569895690302) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3227975) (lf 855785095008075808) (lf 3227975) (lf 3227975))) (node (node (lf 53330676293663) (lf 9371927868729675431980) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 117655798054998) (lf 1581121) (lf 1581121)) (node (lf 7449960491) (lf 9127575560) (lf 7449960491) (lf 7449960491)) (node (lf 3506559) (lf 130853695766576) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138821) (lf 83572212662296) (lf 111063425695806) (lf 1138821)) (node (lf 1008911880453079192) (lf 819754094939258932) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933595480224) (lf 123152416669792) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 17114718415) (lf 6272586616372495335436) (lf 17114718415) (lf 17114718415))) (node (node (lf 81000834017446539126980612) (lf 105562445381696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3020251171) (lf 8043645207327418089526) (lf 3020251171) (lf 3020251171)) (node (lf 99740291233317385855918090) (lf 1103489670777962516) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826975096895) (lf 7305649324896429572116) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14161207443) (lf 7822194189957278826520) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 963875880487796800) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 1130500274633703462) (lf 5839167571) (lf 5839167571)) (node (lf 3211559) (lf 6493974574551758274586) (lf 3211559) (lf 3211559))) (node (node (lf 101715631349897) (lf 7084360466799689891884) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526455) (lf 9371909871923351961676) (lf 12953526455) (lf 12953526455)) (node (lf 52232909938767) (lf 1130534361910591562) (lf 52232909938767) (lf 52232909938767)) (node (lf 3490135) (lf 7305766427282834440228) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409359877) (lf 94567329103916) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 954862082686779444) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 1130484879457419272) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2023669) (lf 6494019602851450667020) (lf 2023669) (lf 2023669))) (node (node (lf 1187975) (lf 116554944118791) (lf 1187975) (lf 1187975)) (node (lf 3020251149) (lf 8043735279319965663286) (lf 3020251149) (lf 3020251149)) (node (lf 5436448781) (lf 1130514567211335702) (lf 5436448781) (lf 5436448781)) (node (lf 3162371) (lf 7231916391796985692180) (lf 3162371) (lf 3162371))) (node (node (lf 117110136283283) (lf 819738702179123224) (lf 117110136283283) (lf 117110136283283)) (node (lf 434227) (lf 1144019866924957760) (lf 434227) (lf 434227)) (node (lf 1531270608053633044) (lf 1130512369530224682) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3375413) (lf 93468823470106) (lf 3375413) (lf 3375413))) (node (node (lf 2214813709) (lf 864785693166534700) (lf 2214813709) (lf 2214813709)) (node (lf 12685058221) (lf 9371909876321398472788) (lf 12685058221) (lf 12685058221)) (node (lf 193520556703776) (lf 7453160220494521352200) (lf 193520556703776) (lf 193520556703776)) (node (lf 3391845) (lf 8781541983078813581350) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221666949) (lf 98965107064884) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 8265096207105371308084) (lf 1368103) (lf 1368103)) (node (lf 116561924366468) (lf 137997836861448) (lf 116561924366468) (lf 116561924366468)) (node (lf 2007221) (lf 111060070252556) (lf 2007221) (lf 2007221))) (node (node (lf 2214731789) (lf 119853881704455) (lf 2214731789) (lf 2214731789)) (node (lf 846771849111306380) (lf 1008906378800791606) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465227) (lf 1130514567479771162) (lf 5436465227) (lf 5436465227)) (node (lf 3260681) (lf 114359142055956) (lf 3260681) (lf 3260681))) (node (node (lf 84023517438318590189256710) (lf 8043699234030272217112) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973740181) (lf 1144030862041055304) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 138000521216048) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277119) (lf 111061009776666) (lf 3277119) (lf 3277119))) (node (node (lf 6375596055) (lf 9371864818334892130348) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372703) (lf 1144030862041350228) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778560549) (lf 12349145096) (lf 6778560549) (lf 6778560549)) (node (lf 3424633) (lf 11409276970) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9740205138888510980100) (lf 100064887128118) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416508041) (lf 1008905279289163828) (lf 12416508041) (lf 12416508041)) (node (lf 963883583311200390) (lf 1130517865075179532) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 25233924214) (lf 6493947549655459119124) (lf 25233924214) (lf 25233924214))) (node (node (lf 11879587985) (lf 8053882891) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 105559827742784) (lf 16040468655) (lf 16040468655)) (node (lf 1071971074416656582) (lf 16845635616) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 3293463) (lf 7453250300183650320406) (lf 3293463) (lf 3293463))) (node (node (lf 1253401) (lf 8265123213309972791320) (lf 1253401) (lf 1253401)) (node (lf 101717107957911) (lf 1144037459110920264) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126020317460381850) (lf 138001460740158) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3457353) (lf 936849888300892192) (lf 3457353) (lf 3457353))) (node (node (lf 4362346513) (lf 1008900882584829996) (lf 4362346513) (lf 4362346513)) (node (lf 1441187619047604256) (lf 117655798104150) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61030076604459) (lf 5903624713299868942348) (lf 61030076604459) (lf 61030076604459)) (node (lf 117656804573195) (lf 936856486981271620) (lf 117656804573195) (lf 117656804573195))))) (node (node (node (node (lf 1204359) (lf 810742500255236140) (lf 114362363281476) (lf 1204359)) (node (lf 1335331) (lf 9371765743541136310324) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 1144037459111116896) (lf 4765294659) (lf 4765294659)) (node (lf 1958097) (lf 7453178237092054122508) (lf 1958097) (lf 1958097))) (node (node (lf 112711552835717) (lf 117653516124171) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884478223274941366282) (lf 918834384642572342) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 1130534358286712852) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1720444884563509310) (lf 7231871355800711905300) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1220629) (lf 7084360455804573614104) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 981890278997311552) (lf 12953460909) (lf 12953460909)) (node (lf 14430150867) (lf 1103490771497566246) (lf 14430150867) (lf 14430150867)) (node (lf 3326247) (lf 7453205266386399789082) (lf 3326247) (lf 3326247))) (node (node (lf 828746454143238280) (lf 8043591158634331406380) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 9371927886321861476428) (lf 106115288703129) (lf 106115288703129)) (node (lf 69825364418639) (lf 2007134) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490139) (lf 111061680865316) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 819754097556504628) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275619) (lf 98963160629300) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530505183301) (lf 1130493675550572552) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056439) (lf 7305703363693911605260) (lf 2056439) (lf 2056439))) (node (node (lf 1302667) (lf 116557561659476) (lf 1302667) (lf 1302667)) (node (lf 3020201997) (lf 954863184614424630) (lf 3020201997) (lf 3020201997)) (node (lf 112713566560397) (lf 137998776385558) (lf 112713566560397) (lf 112713566560397)) (node (lf 3227907) (lf 8781442893991406600212) (lf 3227907) (lf 3227907))) (node (node (lf 117110136283269) (lf 8043645190834743672856) (lf 117110136283269) (lf 117110136283269)) (node (lf 417811) (lf 981896874993221704) (lf 417811) (lf 417811)) (node (lf 121510330671253) (lf 16845717546) (lf 121510330671253) (lf 121510330671253)) (node (lf 3522869) (lf 855785094605422618) (lf 3522869) (lf 3522869))) (node (node (lf 156132798840844) (lf 954857684640268332) (lf 156132798840844) (lf 156132798840844)) (node (lf 4362592303) (lf 981901274113589332) (lf 4362592303) (lf 4362592303)) (node (lf 123709823778976) (lf 828750301493461000) (lf 123709823778976) (lf 123709823778976)) (node (lf 3285391) (lf 130853024677926) (lf 3285391) (lf 3285391)))) (node (node (node (lf 73735) (lf 864791188308672523) (lf 73735) (lf 73735)) (node (lf 10847144912193109417990) (lf 954862085102796852) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630687899719) (lf 1130488178260787212) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121147479) (lf 5682272796012252938260) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473609) (lf 1144034161180262490) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 100062672486454) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 1130534358689366042) (lf 5302214727) (lf 5302214727)) (node (lf 3244301) (lf 828747003898052630) (lf 3244301) (lf 3244301))) (node (node (lf 100615582834835) (lf 918817894920978456) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973625493) (lf 117654589980744) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108003719927611542) (lf 138002266783818) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3440961) (lf 90170691190816) (lf 3440961) (lf 3440961))) (node (node (lf 12819112095) (lf 8043744281021662281772) (lf 12819112095) (lf 12819112095)) (node (lf 140200551833775) (lf 981902373625217110) (lf 140200551833775) (lf 140200551833775)) (node (lf 65428391780423) (lf 7453367386077380771848) (lf 65428391780423) (lf 65428391780423)) (node (lf 3539321) (lf 101166881685552) (lf 3539321) (lf 3539321)))) (node (node (node (lf 684626317392527492) (lf 1144014370239397942) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879620745) (lf 9371954894725486215220) (lf 11879620745) (lf 11879620745)) (node (lf 44535120437257) (lf 1130485979774369812) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056411) (lf 84672327663636) (lf 2056411) (lf 2056411))) (node (node (lf 1204243) (lf 7114375179) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 7822338327135587500096) (lf 12819226791) (lf 12819226791)) (node (lf 53331750363153) (lf 1130496975964553252) (lf 53331750363153) (lf 53331750363153)) (node (lf 3391773) (lf 12349259798) (lf 3391773) (lf 3391773))) (node (node (lf 18143619751945) (lf 9371927857734559154200) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841255) (lf 139646433263688) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305045) (lf 138001863393348) (lf 15101305045) (lf 15101305045)) (node (lf 3244363) (lf 108862389141536) (lf 3244363) (lf 3244363))) (node (node (lf 53330676293657) (lf 1144008871808630828) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691389105) (lf 1008926170412744794) (lf 106115691389105) (lf 106115691389105)) (node (lf 827469) (lf 6493920523659648335884) (lf 827469) (lf 827469)) (node (lf 810731504870522904) (lf 13289062470) (lf 810731504870522904) (lf 810731504870522904)))))) (node (node (node (node (node (lf 286727) (lf 954846692946640920) (lf 13960151120) (lf 286727)) (node (lf 123708011454623) (lf 1144008871808794668) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557171361) (lf 1144034160576069722) (lf 106115557171361) (lf 106115557171361)) (node (lf 61030076833871) (lf 81373255860236) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 614411) (lf 105559827677195) (lf 614411) (lf 614411)) (node (lf 12416589961) (lf 98963160875060) (lf 12416589961) (lf 12416589961)) (node (lf 50033081294923) (lf 1130494775867523092) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105565) (lf 7010483405318030360596) (lf 2105565) (lf 2105565))) (node (node (lf 5570224147) (lf 9329115242) (lf 5570224147) (lf 5570224147)) (node (lf 35737416605713) (lf 918839884214009920) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448525) (lf 1130512369127571492) (lf 14027448525) (lf 14027448525)) (node (lf 3244321) (lf 111060741341206) (lf 3244321) (lf 3244321))) (node (node (lf 101715094462613) (lf 83569998069784) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925142) (lf 954875277900152908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034767) (lf 16845946950) (lf 53332690034767) (lf 53332690034767)) (node (lf 3342673) (lf 828755800930730020) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597579) (lf 954857688331354156) (lf 130855172161606) (lf 1597579)) (node (lf 11208532131) (lf 8265006135112823734324) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 139646433312868) (lf 14161584323) (lf 14161584323)) (node (lf 1712305) (lf 7305631306099873546252) (lf 1712305) (lf 1712305))) (node (node (lf 918828891447050372) (lf 7114129415) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 95668988559498) (lf 7822338321638029361206) (lf 95668988559498) (lf 95668988559498)) (node (lf 1679437) (lf 1130496975025029142) (lf 1679437) (lf 1679437)) (node (lf 1153061709118554302) (lf 6494019607249497178132) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 5704458261) (lf 810731502521712664) (lf 5704458261) (lf 5704458261)) (node (lf 11879686289) (lf 1008911877701107776) (lf 11879686289) (lf 11879686289)) (node (lf 14430134467) (lf 16845684774) (lf 14430134467) (lf 14430134467)) (node (lf 3326251) (lf 6272640667264605274138) (lf 3326251) (lf 3326251))) (node (node (lf 745499) (lf 819749695013699628) (lf 745499) (lf 745499)) (node (lf 4228210715) (lf 112158239916108) (lf 4228210715) (lf 4228210715)) (node (lf 105785658223678075989245982) (lf 828739306377019400) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3318163) (lf 7305703377987562766374) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 963869285364187188) (lf 10000343173) (lf 10000343173)) (node (lf 12148056227) (lf 8043699249423435006004) (lf 12148056227) (lf 12148056227)) (node (lf 97926681079912863791333380) (lf 1130507969201946632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056403) (lf 909828289194442764) (lf 2056403) (lf 2056403))) (node (node (lf 1695879) (lf 117654858416135) (lf 1695879) (lf 1695879)) (node (lf 103915460059277) (lf 9371909859828724056118) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 1130496975293464602) (lf 121509793800333) (lf 121509793800333)) (node (lf 3449251) (lf 104463537258516) (lf 3449251) (lf 3449251))) (node (node (lf 954862087049461892) (lf 918817891968155672) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12282388627) (lf 112158239719496) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653250196) (lf 1130511270421233712) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3359035) (lf 855768597904474138) (lf 3359035) (lf 3359035))) (node (node (lf 2214846487) (lf 94565114118188) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956087) (lf 1008922872817385556) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859683) (lf 91268592222216) (lf 1859683) (lf 1859683)) (node (lf 3391859) (lf 104465013653546) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1237127) (lf 1008906381418037302) (lf 1237127) (lf 1237127)) (node (lf 11879637157) (lf 963869284357554228) (lf 11879637157) (lf 11879637157)) (node (lf 98531217821735768226848774) (lf 1130500272888872972) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7986798679) (lf 7010438369321756573716) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731940489) (lf 123154362876000) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 100063612059702) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 138001058627616) (lf 7449862223) (lf 7449862223)) (node (lf 3260687) (lf 693636812295585814) (lf 3260687) (lf 3260687))) (node (node (lf 118209782145171) (lf 954846691000483864) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424645268) (lf 119853479051336) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558297154224275482) (lf 138004682702958) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227973) (lf 828759099197227040) (lf 3227973) (lf 3227973))) (node (node (lf 1318945) (lf 981879283612598316) (lf 1318945) (lf 1318945)) (node (lf 1144019871287591070) (lf 1008923972329013334) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 13208400238163494748198) (lf 111059801817096) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3383707) (lf 111062486171696) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 1008889888475185176) (lf 15973417070) (lf 548899)) (node (lf 123708011454609) (lf 7896026217641687826484) (lf 123708011454609) (lf 123708011454609)) (node (lf 7121298999747529801888) (lf 1144034160576118874) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 69826438291535) (lf 82472767504396) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1663115) (lf 105562445267008) (lf 1663115) (lf 1663115)) (node (lf 828759099600830600) (lf 1144013269855191092) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829979607107) (lf 1130500273425743892) (lf 58829979607107) (lf 58829979607107)) (node (lf 1810621) (lf 8781370836397368541204) (lf 1810621) (lf 1810621))) (node (node (lf 14161191059) (lf 6641602569237720039448) (lf 14161191059) (lf 14161191059)) (node (lf 1369129474381430800) (lf 9371900858127027437632) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 15101206673) (lf 137999715909668) (lf 15101206673) (lf 15101206673)) (node (lf 3227941) (lf 6051252716781923729434) (lf 3227941) (lf 3227941))) (node (node (lf 88520954912905) (lf 83570937643032) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288719541) (lf 8043744298613848326220) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690001951) (lf 16443326538) (lf 53332690001951) (lf 53332690001951)) (node (lf 3490133) (lf 7305703376888051138596) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7158066364012550996100) (lf 94567328956460) (lf 15972810846) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 864790092555223092) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 139646433427562) (lf 15235342531) (lf 15235342531)) (node (lf 811059) (lf 90169349013516) (lf 811059) (lf 811059))) (node (node (lf 385055) (lf 963886877550231636) (lf 385055) (lf 385055)) (node (lf 3288703019) (lf 918834386387435574) (lf 3288703019) (lf 3288703019)) (node (lf 42336231399437) (lf 1130511268676403222) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105569) (lf 7453250299084138692628) (lf 2105569) (lf 2105569))) (node (node (lf 5704687637) (lf 9371756720948718764056) (lf 5704687637) (lf 5704687637)) (node (lf 12953460881) (lf 1144019866924908608) (lf 12953460881) (lf 12953460881)) (node (lf 1744981) (lf 138001058709546) (lf 1744981) (lf 1744981)) (node (lf 3260721) (lf 828755800259641370) (lf 3260721) (lf 3260721))) (node (node (lf 119857170497674) (lf 864785691287486508) (lf 119857170497674) (lf 119857170497674)) (node (lf 172626681348122) (lf 1144026463994724428) (lf 172626681348122) (lf 172626681348122)) (node (lf 193520556818464) (lf 7453151213295266594824) (lf 193520556818464) (lf 193520556818464)) (node (lf 3490145) (lf 107763280150566) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074117765) (lf 98962757812235) (lf 11074117765) (lf 11074117765)) (node (lf 12148056197) (lf 918833288083767348) (lf 12148056197) (lf 12148056197)) (node (lf 954875284410613892) (lf 1130517864806744072) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1728691) (lf 7305766414088694906892) (lf 1728691) (lf 1728691))) (node (node (lf 7600842271574581133446) (lf 1008926172627337306) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 846773498580123812) (lf 981884781439172662) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990904631520952460) (lf 1130511268944838682) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3178761) (lf 108861583835156) (lf 3178761) (lf 3178761))) (node (node (lf 30238650343447) (lf 83570937364504) (lf 30238650343447) (lf 30238650343447)) (node (lf 169328347856916) (lf 116554944118856) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232641372183) (lf 1130517867491098672) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522875) (lf 7674737332057157451802) (lf 3522875) (lf 3522875))) (node (node (lf 4228112411) (lf 918828888695078956) (lf 4228112411) (lf 4228112411)) (node (lf 8523341855) (lf 1144030862041186388) (lf 8523341855) (lf 8523341855)) (node (lf 15235301538) (lf 891813890416492552) (lf 15235301538) (lf 15235301538)) (node (lf 3252619) (lf 111062083518506) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40133852209157) (lf 100062672109575) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416589991) (lf 981883681927544884) (lf 12416589991) (lf 12416589991)) (node (lf 113263053914246) (lf 1103490769752735756) (lf 113263053914246) (lf 113263053914246)) (node (lf 17114783927) (lf 8781325800401094754324) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805715081) (lf 9328967780) (lf 10805715081) (lf 10805715081)) (node (lf 11879702699) (lf 954868679756546112) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 1130514567882424352) (lf 13893198023) (lf 13893198023)) (node (lf 3211543) (lf 7305649325995941199894) (lf 3211543) (lf 3211543))) (node (node (lf 7896026202252887867526) (lf 8265105198911463276568) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437512784544503578662) (lf 123152013983816) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1126020867820241050) (lf 1130517868430622782) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3293511) (lf 882806692772347936) (lf 3293511) (lf 3293511))) (node (node (lf 2214797329) (lf 1008900881242652716) (lf 2214797329) (lf 2214797329)) (node (lf 35738356162593) (lf 1144031961552814166) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181459531) (lf 130851011411976) (lf 7181459531) (lf 7181459531)) (node (lf 3539327) (lf 12752191550) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204357) (lf 83571944243224) (lf 114361960628286) (lf 1204357)) (node (lf 1008911880453079184) (lf 819754095073476660) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602264933327044768) (lf 123153356193888) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 17114718383) (lf 828747003226963980) (lf 17114718383) (lf 17114718383))) (node (node (lf 95117487743109) (lf 1144019866924613643) (lf 95117487743109) (lf 95117487743109)) (node (lf 7181017131) (lf 864791190724673590) (lf 7181017131) (lf 7181017131)) (node (lf 99740291233317385788735498) (lf 1130517865612050452) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438225983) (lf 7453223277486374420500) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013756563) (lf 774702705502683160) (lf 12013756563) (lf 12013756563)) (node (lf 12953460911) (lf 8265123235300205346880) (lf 12953460911) (lf 12953460911)) (node (lf 6107603027) (lf 138001058676774) (lf 6107603027) (lf 6107603027)) (node (lf 3227943) (lf 828750302701420570) (lf 3227943) (lf 3227943))) (node (node (lf 6789122479188201341064) (lf 810742495758942252) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288719513) (lf 981896875664425036) (lf 106115288719513) (lf 106115288719513)) (node (lf 69825364451415) (lf 16443375696) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359067) (lf 104464611000356) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483101701) (lf 1144008871808172039) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 963869282075738164) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 1130485978969063432) (lf 1613893) (lf 1613893)) (node (lf 2056437) (lf 828755799320117260) (lf 2056437) (lf 2056437))) (node (node (lf 1302673) (lf 116557561495636) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 8265096208204882935862) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 1130517865746268182) (lf 114912724082885) (lf 114912724082885)) (node (lf 3187075) (lf 7305703368091958116372) (lf 3187075) (lf 3187075))) (node (node (lf 99516071190661) (lf 819738703118647320) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557187603) (lf 1144019866925072448) (lf 3557187603) (lf 3557187603)) (node (lf 1531270608053633044) (lf 1103492970789290026) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3391797) (lf 828759098794573850) (lf 3391797) (lf 3391797))) (node (node (lf 1812111373) (lf 864785693569187884) (lf 1812111373) (lf 1812111373)) (node (lf 105565801316524) (lf 8265123246295321624660) (lf 105565801316524) (lf 105565801316524)) (node (lf 123709890896033) (lf 82472499068936) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457383) (lf 111061815083046) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221798021) (lf 98965375500340) (lf 13221798021) (lf 13221798021)) (node (lf 56628540203047) (lf 954862083760619572) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 1130534357481406472) (lf 1630279) (lf 1630279)) (node (lf 2023543) (lf 114358605185036) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 119856096428122) (lf 3288473613) (lf 3288473613)) (node (lf 846773498580074636) (lf 1008906379203444790) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465223) (lf 1130517866014703642) (lf 5436465223) (lf 5436465223)) (node (lf 3293449) (lf 9932881940) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546404981246148614) (lf 8265060162915189489688) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103915996995733) (lf 981902372551442504) (lf 103915996995733) (lf 103915996995733)) (node (lf 135254360342726) (lf 1130534360165761072) (lf 135254360342726) (lf 135254360342726)) (node (lf 3350935) (lf 10335535130) (lf 3350935) (lf 3350935))) (node (node (lf 6375858207) (lf 954857685714108460) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117047) (lf 8265123247394833252438) (lf 140200686117047) (lf 140200686117047)) (node (lf 1603336999258325028) (lf 101164197330952) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3449251) (lf 891813893100847152) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205143287027277830) (lf 100064618807350) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1515687) (lf 1008905279423381556) (lf 1515687) (lf 1515687)) (node (lf 44535120453701) (lf 16442818572) (lf 44535120453701) (lf 44535120453701)) (node (lf 25233924214) (lf 828747003763834900) (lf 25233924214) (lf 25233924214))) (node (node (lf 14027071633) (lf 9329115236) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 105560230395968) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 137999447474208) (lf 1712209) (lf 1712209)) (node (lf 3326231) (lf 93468555034646) (lf 3326231) (lf 3326231))) (node (node (lf 18143619768341) (lf 981868288362102808) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091751) (lf 6845923400) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305051) (lf 1130534361105285182) (lf 15101305051) (lf 15101305051)) (node (lf 3490121) (lf 12349341728) (lf 3490121) (lf 3490121))) (node (node (lf 6509830161) (lf 94564845912108) (lf 6509830161) (lf 6509830161)) (node (lf 175926222913568) (lf 1144031961552863318) (lf 175926222913568) (lf 175926222913568)) (node (lf 876645) (lf 6051198665889813790732) (lf 876645) (lf 876645)) (node (lf 123154362793995) (lf 13154844740) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 1335431) (lf 819749699509993516) (lf 13154107460) (lf 1335431)) (node (lf 2617548835) (lf 864790089333997620) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 7114375268) (lf 5033730115) (lf 5033730115)) (node (lf 1958065) (lf 84671790792716) (lf 1958065) (lf 1958065))) (node (node (lf 774698310208405636) (lf 123154362794056) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 783720904639398026) (lf 1008906378532159542) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 927853687049044106) (lf 1130488178931875862) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 140204310388927) (lf 7305658332095684329492) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3556941843) (lf 810731500642664472) (lf 3556941843) (lf 3556941843)) (node (lf 11879686289) (lf 981890279936835648) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 1130512369261789222) (lf 14698586323) (lf 14698586323)) (node (lf 3162411) (lf 87971265249306) (lf 3162411) (lf 3162411))) (node (node (lf 828750302635278472) (lf 810742497637990444) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622745) (lf 1008918473428697164) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 2056286) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3539291) (lf 909817290991157284) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483200005) (lf 864790093561856052) (lf 2483200005) (lf 2483200005)) (node (lf 55528894341157) (lf 98964100153396) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 1130494775062216712) (lf 55531042054213) (lf 55531042054213)) (node (lf 2023651) (lf 96766418878476) (lf 2023651) (lf 2023651))) (node (node (lf 1433739) (lf 1008923973335646294) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 8043744286519220420662) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849485) (lf 1130534358420930582) (lf 121509793849485) (lf 121509793849485)) (node (lf 3252619) (lf 882806691967041556) (lf 3252619) (lf 3252619))) (node (node (lf 810731505810817156) (lf 864774698050256920) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282405043) (lf 1008918473160097864) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 138000118562858) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3359031) (lf 891813891624452122) (lf 3359031) (lf 3359031))) (node (node (lf 156132396138508) (lf 963864884029227052) (lf 156132396138508) (lf 156132396138508)) (node (lf 4362592287) (lf 981901275053113428) (lf 4362592287) (lf 4362592287)) (node (lf 140752589652128) (lf 7453205256490795139080) (lf 140752589652128) (lf 140752589652128)) (node (lf 3309935) (lf 828759099868315690) (lf 3309935) (lf 3309935)))) (node (node (node (lf 188423) (lf 864791193341919286) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 9371900851529957670964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687883331) (lf 1130491476795719692) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121147447) (lf 5903633724897170210836) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 1144034161448697946) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 100063612010550) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 1130493677161185312) (lf 6375989323) (lf 6375989323)) (node (lf 3293453) (lf 7010456384819777716246) (lf 3293453) (lf 3293453))) (node (node (lf 118207768879251) (lf 9371864807339775852568) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759972) (lf 117654858416200) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135254360244374) (lf 138002669437008) (lf 135254360244374) (lf 135254360244374)) (node (lf 3506497) (lf 7305658338692754096160) (lf 3506497) (lf 3506497))) (node (node (lf 10671579287) (lf 963864884968865836) (lf 10671579287) (lf 10671579287)) (node (lf 140200551833759) (lf 981902374564741206) (lf 140200551833759) (lf 140200551833759)) (node (lf 61029808136231) (lf 107761266884616) (lf 61029808136231) (lf 61029808136231)) (node (lf 3187075) (lf 7305793455477668479024) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1138699) (lf 963875882433953856) (lf 1138699) (lf 1138699)) (node (lf 1450149) (lf 98962892423220) (lf 1450149) (lf 1450149)) (node (lf 1477224663142154308) (lf 1130488178797658132) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2105595) (lf 6051252713483388846100) (lf 2105595) (lf 2105595))) (node (node (lf 1543675923) (lf 9329000550) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 7896125303430559924288) (lf 16040452263) (lf 16040452263)) (node (lf 101553310987325458780586000) (lf 1130500274499485732) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3440925) (lf 104463671476246) (lf 3440925) (lf 3440925))) (node (node (lf 1261025489527685140) (lf 1008889886126374936) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 105015642742935) (lf 7114375240) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305037) (lf 1130534361507938372) (lf 15101305037) (lf 15101305037)) (node (lf 3293515) (lf 111061412429856) (lf 3293515) (lf 3293515))) (node (node (lf 53330676293649) (lf 94565114363948) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691389089) (lf 1008926171352268890) (lf 106115691389089) (lf 106115691389089)) (node (lf 827437) (lf 828743704692031500) (lf 827437) (lf 827437)) (node (lf 810731505138958360) (lf 108863999950918) (lf 810731505138958360) (lf 810731505138958360)))))))
set_option maxRecDepth 524288 in
private def p34340 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf8c1f583ed03c602b48bf914318be316c6309151186145fe6728cff188645446545143810a0ab406b8006815b19f405684e109ce13948a1917d89de36228a7c0a9225e440417e8da30cf634bc1bb914f07d545ee3788152a2f3139c69f517781fa040c88e8cc6a2eb01c40008152a2e71b6c8b8c7e10e5545be27480cea2db459c0585163a2c602c28b5c7cf0de145a62a78caaa2cf1bc48b2c7cf0dc9458e373906302a502a613680a8a2c31b14398515ba28e336c0ea8c9ea28f07340e88cbc8c8b0014232400785c219f418490f50e52001c02f80630d6e329c659871f09de0a742fa8cb4886b020c0428cc6845b039406e8c4e81530bf4044914100d2368c341867b0c92191c167914701520f9c1f583ed06ee0dfc8a280cf21fe456408d915b1a5e32ac6a18ccb05ce073404184d30112191c322805f21ea039406e8d5f188a011427484eb014608b42618434a2bb45748af82ab19920734654515f998e0734653515d99460734661515b9a86455e8ab8d00a2b302248775157855634ba8aac7df0dd902a634182fd0112450416780b703c207740548cc319be02240d9809f009a320a054cda305fa02248a0914f05ce02140ee81e3038602a46728ca91aaa139c8a88c4304ea350a8a8c05f006e036c0bd914980e243ce05890f30d9d02a66d182fd011245048a3914f044207740f081e30386032c34182cf00d20aac054837704c902a68a880890cfa02a407080e5229233c48848ceea2a7153c0ad515185ce02148a887290d6e1b846558d6500be139c058515185ce0c328a7c1dd03c2078c0e18d2d198e329c69f8ce305c2020c02f84e701c202c437086b70e5234bc170867b06ee45361f1914b87da0c3a8a4c2e7010a19f427085f513d20a7439086bb0dc602c40708cc10aca33da8a3c68305fa19fc33d826107c60fac0ee827708314516341867f0cf602dc07490e09a0b341461e84791a0d450e17380851a9a34246778d930556038427390f4a28308bc153513f8cf60ff489ec37707c541c68388308a277155c0b6513985ba018433d80b121ea1b941f686bf07c61c5c1b48258a26f43ec1f6836907c5443e8878712a26b07340a95133861241c412c51318fbe1c4a897c683225b0b4c16b808d05f244a2895c2d7225308a415351278fbe1da2892c7e10dc5448e0ee867b05e6100c1f35107a20e1ba2871c6830cfe19ec87150e98c9218f40338069071243a2890c6b70d9e01c288fc67b03ba0ffc1f3511d83c2429a88dc04f013d4466084816aa22f096488ac6f30f7a1c62889c15300e24446376910f8fbe1b3a886c32b083144060469100a21701140c4807ca21312ec250510784b24416362871aa2071c6c05886c50dd143de33e90f6a2030be415150ff8cfa43f604581aca1f7088c12c50f98cfa06b287bc111036143d618480b10e5243ce3ef86e0a1e30c2439486b70dc202c48768da4a1df013404f50ed8cfa138c26f90eb9b1613bc6ca50e98cf6030c06283eaa1cf19ec872c0b701720faa871c0b901e2438620c83e6a14f19f481fc08b03610f9632c903e87c70f9406483e28e8b19ec180861901960f9a365c6cb0e8908ce8538746846308c41198650a1bf14cc3c786770d931b243ed50dda16a436e36687e4a1b307cc2d750d7875618c42b350d582ca0e22869c65b0ce543460d381baa19f1e3c19a86c90e760d3a866c6590d39425e84b8746a1970d3c864c7d30e6f1f8c39b50c38caa430a363c7d50d8e1d741f846cd8d9a1f4433b50c78d6e1e0c28050c58a2a14ca2a8c66708ba1542861c33f06c1430608e834ea17f18c41a750bd8cb219da85dc22b005d1d663668758a1731e3429950b78a2e159a85ac6650d3942ce0fe83f2a1631b343ac83f2a15f0fcc1b887590e7f1f9c39f50ad8f161f8c3d550ab83f20fca854c5190acd1ce639c83f30d8e1d72853c7e70e694296199834ea14715ec34850a182a20dc23e4c7c90c65427e2868628a13b1bfc3c6c7d70f191e5e3cb87e70df51be636486f8a1371e2484cc7e70f2d425e3f387d0a12b143c2e247438d8e1d0c1b847938fce1e4a849d08d0ca1424637f908f8fae1ce218dc32f0636033a846c0290056173a845c673211316b4843c7d50fae1eb2842c5150a61420e00b802b089d4206046822920ff0be4150507b8d0e1a3c2be907aa0fb1a1c347857f20f7085410981dd082141e61ac810d027d13be04784ef0856129283bc65507360ec41af5075821204fa839c30d20e31c4c837c7df0e511d463ef8750a0db19ec356906b87661a42834c0bb0196084a833c06b08dd419603280ef031e01f2831c7bd0de508b606080c7005d08ae115822d0ca1418603584ef08dd11b603584ef08d9417e07781db0312084282ec63f0c96156a82dc0ef03b60624109505983220d740a45057830641560848140a0a715fc2685051816a086e0618216842b086c05b82148abf032410b42498262092401745598abe19042ac45b98b7216dc348504f989a159462a504da0961562822c08f084a4112825c4eb209301ac211846ea08f0194079807ca08b12dc274849ca08713ac236429f845e0a7a3dac7e30f6941062bf86908ad716642b584e10d3140fe33a869b0fa240f63f387e4a077197433b50398cbe19da81bc5210a4600ba81ac33907760ea2819c22f05ee0992818c45d08fd) (ReplayFast.packedGroup 6 0x354c0498d1b1a2617d465286830cf6453467083ff07c60e641c8828d050630fc1678cfb055628145018919134219640bc9199866a432e8658674a29b368c0548d5301263294270808722170b84873c1c7051a0a0c61f915119f5346e652805f09c2021c170808d05f20a8c15382a90052447466281cd11aa3384604c0e12301235633d86490c7a077488f838907d5024e0548c0901250a6e69085df1b01024e0f190f71b46354c17080a90cfe19f421a809311aa0a6c690808f20b618a436284e9208a318c2508d1b055a00f4253830d22e6025236dc7e10db528060548d531402416e07280d71a461b146314a019b4602a433e84ef1a3e13948c98d5305c219fc500830d0e521adc8a689e913c244ba500c2ab19f60a0c68b429b9b4602a40f190f70536235447d8093086a354c33e905b09de28041558d090506357282dcda30bbe088c0308d5305c219ec6c0905b21ce181e6d185df1aa619f433d86070c0a02b4362912f18e227b406b81a92271416e6d185df1aa619fc15689e118e123ee33e8cc519aa177c2778cd091ab078c87b8cd91b46024c2fa81e321ee10d414d8d530152442c69484e105c21a0433f867d0c8e18dc0e885650c52300c5b488d51a3e412c68d843f11f5235633e8b6911aa108422e84970ef61aec37187a10162167c07080dd0b52338482d8c3ea29b1b8438f829d044206a467d80b1050a037461f510b9b46024c0f190f7086a354c157822300c217d4170867b21cf0a7438f87210d6e1aec394871521f60da41f183ed061523ee29f8bbc8127078c87b84350536368c6a982e1015219f433d8d13198e01842ef8d3509de439c69c8d3f09c207442b280b10dc21b8c37286b70d761afc394877b0e2e23ec049825921c30da48a64093855219f42ef8d3509de34e4270867f0cf6003c10f8497092233f4302809311be319431480ed223523ee03084e105c2460214dc1e321ee368c6a982e1015219f414d84ef11f630246898d3f198e34e4273808721ce018469f867b03a2438405890f50dca0fb435f83e30e2e0da412e50e780ce034407080dd01ae338c620910b18c943860f18d3f0aca074404380610552438405880d101ba035c620910918c94386154808700c219ec37186e50d761afc3bd871704ba096c1b4800f21ce0fac24880bf094e024c0528c649813023417c82a3233244bc0f180670d0619fc33d804501ce0a14146807d059e062417c90e091f7078c14d90f71b46354c17080a911f628042fa9191198a30246945191810a0184111918d22cb0a7489dc7150fc21c82604cda30152354c14d81e311f628042fa867d0aca3022500c08503c619f427790f700ce33546908d9303a2088c273913901a2038406e80d719de31348858c7293cf459438b48fba1ee0b844f384e10bea18443dd86bf0e2e23ec69489f180c2463247dc67d11f630248c685651989279e15682ab0552021433e84ef21ee0b846398cd51a4234246c98061231a013c27381d10e2e1afc37280b101ca363441cc08901da027a14dcd5323460abc14d91a3010a02a48c981e321ee368c6a982e10cfe20e46628223231a1c5435d8721053a17d466a89e18d8a18a241cc67f0c52468c41c829b0152464c6d18d530d8a1a0c14882cf05c219f414289e10bea069c60449e19a4231348c680dd20e520e614d91a303c643dc6d1867f0cfa279c4ff85f50c521b140d38cd48537468c04280a92326078c87b8da31aa60b8433f867d225e278489d8a01055a035c4f389ff23220a6c0668629034e20e46628cc113e207ac89c4a01810a318c62e8c5f231a03840e29102907319f441c89e713fe17d428581a7094233524f0c1e31aa6368c50089e12277139c2728d889403019c323863d01a2037406b8c31031201f400b913a93c344bc8d180a91aa6368c8c981e321ee0b8433e867b0c8e18f48cf82ad13ce28042ab89e10b2e367a8cfc08518c6317463c919f23194646170867d2322279a8d3c6e10fbe1b628d2c0510145468e8d180a91a7a466604682f90546466489751a383c6019c341867f0cf6468c04682f905460a9c1f383eb225e00641bc80e700fa062420c51a38152464c6d18d5305c21a0c68980ad01e60a141678cfd043e096c38986b70e52442463291a181ae0adc18651098112011404f476f8066191403a825b0d9e003c35b876908c91b1627491088c8b1c4c38d86b70d8a1b3c3b78644a33f1c5c0e8919d8d7e466e37280b0a33302240f1867b05f20a8c1f582c506f20a3a322c64500e9465e17c8d2ea323078c87b867b07ce0fac1f68369061e1ca435b86e10e2602c412e9190a32b4584186519380c2018c68f5191835233128c7c21d054d4636111825aa213022433e9108a3170ffc10851898d0619fc33d86490c7a0e2420c83e2a30f106c23751858bbe11928c1c06104b243ec10e8d2d05f20a9a8a7c67d09c213946a684ef1a9543de04590f6815319ec17e80a903860fac1bf81c321fe456a056c67f0c5102a66d1914f015244bc88082fd00d219ec05681dd223e0f9c1f5837f1a8631a41f682ad2286134c26d84e71072033c07b8d98907319ec41c88330c0a20ba056c6830cfe19ec056841907c60dfc6a182e7010a31a415680d71aca32ac273805f230302c437086b722ff1ca418640ad85ce0214897910105fa19ec134837704ea)) (q (ReplayFast.packedGroup 6 0x32828a1c29d0162449439051398fbe1c7a636cc6d23463192885c67d09de46b4659803321cf05ec03850e18cfa34e42778d34a0b7023417c82a3054e0aa410e91389b0f018487d825d0bbe34d24f3c9e721f535e63e787169a37037406b8c3098db0adc1568cfc98d31f3c3694c4980c2467a35fc67d09c2139435dcd2109de347a303c05f0162459c0ad40938152368c33e867b1aa60b840498d1b0c0e3484652905b011e13bc02f8d1f09ca312435d8d13010a31a41f1836918da338488f80cd094a00ac88e8cc5039a040c05886e50d7e1bc40ad854f1a5131b604284e5221531a630380a91a3634846d18d530126312435d8d13010a19f42778d1f09ca329417083ff21ce3382624c67d09de347c2728ca500be416c170867b0c9218f41c4918907c6077446a83ed05f245346898085140302c437086b78d6e1ca418746078126368c6a980a90cfa19ec324863d0c0e0e248c483e311aa02fc06682f914021294015911d197610d433e84ef07da01841708d2f1ab6332c11184e50bbe073412d91430e2e31a435f86c50dca357c07280b09403181c68d8d5c8c0f0a0c30347bb869a08cc1d5476f8fce1d1a35dc08f0cfa19ec17c82a7005a1294065864587ce0e541f546079a36024c6d18d5305c219f4146860709de32d46848c4d043e037401b8645061a018433d87290e5a1adc35f87130da60964038836902f60f8c1ff8cee8c8b0aa415591011a71181e1468d1b1b46354c170867f0c0e34246838a0109ca177c3148c3d1a0e018433e86c5208a3184682876e8c0f346c6c8821f1b46354c0498d1b0f7602a435d867f0cfa023c32285df0c5213dc27491ad094a020415b802b0c0e447447d46459aa6280410f80611b460b8412d86451b0d280606e80d7045a1b1461846459b46139438986b70db2023c6a9867d0c8a02b436284e9208a30c42508c4901020adc01e8a008c8b1c4c35b86d90d9e023c33e80370c8a01c423d847902f631b46788d79223e109406684a498db023c33e86c509d2411463684a101020adc500c4a701291eee03082e10cfa32d46518c371966087c06e84e50bbe096c322847b08f232dc8228cae8d77346c0498da31aa60b84054867d0cf6192431e919707c60e243dd86bb194a32d427782831966328c2ef82ab23211aee0548d530126346c8cb87bb010a18f4324867b07c60e241b48da30cfa017c8db808f0d7646a488f80cd094a00ac500911d19891aee054863d0cfa368c6a98d1b0cf6465c1f183690c92024c1c487bb00be46dc2778291010a0b8411190fb0e2a1aec390829d055646a4146828303ba341c61e90ff09ca03748ae90e0a36f02141708d21044643ec38a86bb0e420a7415582831a111eee6d1867b236e1eec69c8d21011a0be415182a711aa0f9c154821d19de070c0f080e123751eee02f867b07c60da46d182e10cfa13bc8de82f91a2634d427285df04ba1c5c35f87bb0c2146f633e84ef011e19ec323863d07ce032c2528561005a0a9c8df8d12a36f19f433d8cb5194e023c17c82a707ce00b406584a4a32f346c04980a90cfa19ec8db9197196a329c04791c0a32f46dc68d80931aa602a46d1867d0cf646f404791971a26470617c82a711aa00b48c484a5072a467606583eaa32f192431e919d0712465c8e0519d8cfa13bc047805f05c246d41ca83ff2382033417c84a51a6a338c015841b09ca177c07081c7223a2b8c4c6815108d21db421a919ca38319f4277808f0cf6191c31e83eb019612942b0802d054e46fe69a8d3f0bbe153c5f851bd9a72348404682f905460a9c46a82a900520874677911d01c2071c8ddccd5010644e42738d92a36f346c8db8d5d0152024c8db918911aa033405f83ed1b46354c33e84a50056447433e84ef052219fc31484f70d8a456c8dd91ad1b12139c8a151bb852213948a18c68a36f0ffc8d451ad8cfa023c27784a118e212ec6c151a9810a346c0498da31aa60b84054867d235234846528ce109de439c2728d1ea353354c146915f0506021468d80931b460b8433e91370556328c68491b709de071c68384e521c1457e07080dd1875346e6a98d632352038406e8d1b07fe46b268dcd1b22be088c6d185f500c2021c6a982e10cf60f8c1b490fb0e2a1aec39091b9855e0a728d4cda322be17d48d48d631a3613840438d5305c243840e181cd226e0aac14190ff198546de1418cdea26f088c030867b053a1c7c39086b70d761ca438a9137061146d633d83a107320f8a870c06105c219ec05886e10dca1adc35f87290e2e438487d51b3869a46c68648674a2bf46a46b18da309c2021c6a982e122be44048d88ce323660a3462051b3838e45441418cfca363358c33d81dd223e0ffc05c83e3073208428d7c1e121fd457e6b18d1b00c2368c27080870126354c1708683055246bc1678281188203748c081c321fe457a8d7d12f01120aa48d48d631a36368c27080870126354c05482f9054e2354014821d223a46ac89c80e101ba46b61468c3aa357071c0e68cc0a353358c68d8da309c2021c0498d53015246a4653808d05f20a8c15388d5055200a410e8ca1223a038464f81c5227146a604382e10bea088c1468283186e328c06e82ab053a45c639091710619468e1558c60a0cb011c8324d1b8152346c68b519f806a01c28a6c1cd21fe331268dcda30152) (ReplayFast.packedGroup 6 0x28141e0832b136d475650283cb1355474e33d91d307760f2c59a51d38cf62ba41e08a98a39f0a248e747598eb21d1a8e7d0f70c9218f433d8387239e0c7450291d31355473e324863d070e19ec8e78a99166a474e1e58d58a39f192431e83870cf635641e083bb15d125e60f08978a39b099c1c251c3a1920d328d7ccdd235b1a5c66d510b8a1618a218bc1e3071106c618b91af0361429e33d897986560f9a0d8c1b119950cee331858d0d3906c618b91bf0552440419d81b10e8e1f9c39a867d0cf619148da911f06f2070c0f08cc1193e331c21a8cdb0526474c61c817b132224d44bc83910b3224ac8a89076862f0c5c8538d4505120c5c6ac50a786760c5c66690f7195a0aa419e8d31052606c43a387e70e6a0aac8e58c9301fe442c83bc33506990cee18b82a906d20cec209833d1a620a4c1b4841305520cf4698808521ee32b46ac907705560ac46a28287188e43fc06581c303b235d4674915109be138c26c91ad1ad90cf6045833ca0ef356404582a91a0609ec6a291cd18d60ab469882290549104e33d91bf074b07841f5433b86720da418b81b10e8e1f9c39a82a90cf6333488091bf07c60fac66381e303ba327c6608ccb236a0e6c1fe91d3199230e4155817b069a24aa18bc2a90d0619ec33f83b9074a0c5c1b483cb0776242c4848b350676331c15282a3005208bc06482ef198a10441b683a102d6327a19dc67b12160ee41548649239e41dc547833b067b0a9415180290192429a19dc67b23ba33f218bc3a5077206c43a387e70fa20aa434186490c7a19fc20983c106760cf404590f7070e2a642088317054634ba19ec2a9198e477c046833c88270e941dc82a90cf6242c8ea90f7198e477c19ec21d05490cee33d833b072a2cd485e8b32867719ec57490bd15cd06c6324863d067a0ee41d283af06760ce419a91df21ee47541e091e1036209a48e1838d153106c687b808b0d0618dc33e86490c7a19fc1c38a991432104c1b081d9021606c28f0c6490c7a47848e19077070e28628f0c6830c6e19245168a9907220d7a8efc2a90cfa19fc663808d054a0a8c00c802d045208bc05c80cd05b20bbc17d84a5198633146648cdd19aa0adc0308259010e138462e871b01461e9c253877f0926107c66784c30c510e9614983a523be47841e091e51996474c134827b18723314664805d01ba1ade87d86b70e25479666182ab1992478e1448ccaa3c30ee433d8ae923c2330c1558cc90512192431e82730709477e1d2867b07960eec59a91df23c30a0c66551df8c9219ec6619077151e477611f8c26874b0ee4341867b0cfe0e941e583bb166a43fc0ec91db865610528e7c6830cfe476404586830cfa19fc13d91dc874b43dc04583a507721a0c33e86490c7a19fc8ea83c1239e476c134827b071a2a648eec415035b07640d651dba1ee1a0c324863d0cfe476a8e7d0f70d06192431e867f239e476e1c38a9923b30cac20851cf8c92473c1c890771531473e87b91d5239e28645738659236608fc56e51d7a3a210528e7c6490c7a473a8eac6490c7a19ec5748387239f09dc1c6433d87560eb419e8339066a0a4c885d10b239e46bc61c8ccb23a70a1c1408cc90556330a8e7c2a9188e473c8d58c6aa39f0ac41568d0304fa3512885d10b199a473c67491d183b243fa8e7d0f7195a036c0bd91cea1ef077c87b51cfa38e017415480710d9e1f7c38990fb1a32473463582b1055a340c1338d44a39b022c33e81ad035e02dc00b809ea397022c8e4c67d2389471e045867d006a324c8e2c10b035d442e02e80850cf646fc8d791c507ce032c0e181e303ba327c66d8cc101b605ec0a986ed0de61f7c3de86cf0dce02c427184df09b2442c66a51c59996470e1ca839b1431470604581e1035946fe18082f3012546ee19c83cb0755456607491588fcb1f9c3f290cca32f0eac366c6cd0e8d456e66385f519a9438e05b80ef21c5413e8278c388353134c27884ed035243d40728d991b1a159466b41a98352166c66d40aba32e0c14341867b0cfe024c18080ab07c60fac0ee8418815744048cb830b060a024c18090e90c9218f433d83690712078c1f383ed015613cc30c40aba1ee10d48bb919322b6034405580d701ca46ec8de80c109e213b41168d2318ea335c6cc8d8d1b0643ec02280a30842159438d84a70f4e1dfc24851bd8cf618628ddcc651a7602248dbc4ed019d45de16d82dd1a25456e8c990f706121cb43e7871722b645dc87d8d16a2ef464c6898259043e0a1467e515b86121cb43e787170da6464c21a915b21f609646208d35000601d430e847b1a75456e8c98cc51a3e456c30e8d22a2b7135c8c081d11a510c2e182809306021a0c33d867f0e8a0fb420c81dd07d60da41bf86190c3a13cc1368279045a0c2c188872d0f9e1af4378915305b6456a8a9c05f1a7e34d48bb81d522a5456e02f83010cf6186427984f1010a467c8ad81d5223a362462a8d0f1b2603f4110803708420042185c22d194e0b6c1858cb719661cb46518c3708f6018c3e780370da601d235dc4e309be1aea1bcc67b03c60de41f551ab81ce4422877c0b7017a43ba8cbd19723530c0433d86452347032c30c46458cf619128c4c06703c646228cfc67b0c32134c87a5197860a024a8c4c37902d545760ca83ff01de08423ddc3350f7545368d58c9f038a))) (q (q (ReplayFast.packedGroup 6 0x324c0ec90f7038602f433e920305d226b487c817b238a3202889c0c9017a43ec12c918f19c526b602e91750f4e1c6c12c800b0006444a004cc9303b2070c06480bd00ba480c17489ad001233dc0bd91750f4e1c6c87d8259231e34fa8bac05d0dae1bd48ba49ada4060ba464981d90386032402e80db01a6317c8e582c31902338c0bc80ff21f644540a94009a4060ba464981c30196032402e867b135a1ef4373871904b2002405892078c3247fe27390ec935b480c64990f703c2192431e8255071a068c0d481d923fe481c190867b067a26b414b8ce2a40f076406580c90cf61a5c902c61919f1480e64981e103b2070c05e805d0cfa471c67480db02f603f603886cf0fbe1bb407e52018cfa19ec1e08ad2a3ff1bcc8fa51fd8d2e0f428fdc0b107a21b9c3de8754a3f3338c15f8cdea3eb070c05e805d0cfa05ec07ec15301fa06ba649cc9303b2078487b805d0d0619ec33f8ca1195a036c17491f5082a47ac1f791f70796225a8fbd0f703b232840f08cad07de32f48f781c31401448689086e0a3eb43dc65e91ef03c232b417481d91942036c0e1805d019247cc05886e10fbe1b3c8e58c7d006a05f403851f3810a020465391f18586316a8f7c67d09be138c65a84ef1965324e0ec81e1019202f402e867d06da471c67480db02f601c436787df0dc21bb464982e31a6247261538029035d324e0f081d919d205ec06d8d750386017433e91c9192603fc0aa854f1ad613bc6b6808723db137c05851c9817a47228f5cd4506da32a2892c0110162449435c47258f4e1c928f4ccff1a5a479e0469128a3cb479466e42bf84520afa8f2c3a71a811d9e3e78766a3c30bbc68951df821246223b8c7570ee10b0e04482c30545469e8d380b0a3bb1b8c05851d781b6474467051d59a5a473e1d38d44a27b19ec89e51af811a33d215fc08d057e0a9287cc17921f1320e0d3897698b300cc01a8c8318b20b2464751ad98d21b728d4c10302a5459628c85850acd45162c28c18a2830f041f851378d060b5c16a82ef054d44762618d988e931f8c3a450f982fa3282858c7a70dbd0b2604480eb0592446a837c30b0eb933d611782f7054d330e65d892b024e296a65dc125025e259a63fc7a70d8530263de86e692f332ec67a817b18a51b26364878e9217421c2d748718cf60ff41f147d58fd21e663f187988f1745ac3914747a1621d1a185c7d70fa9097637480b083631f8c3c541ad866a0d3a0d4c67d036225e41858871035243dc12e8d45195a017c0d68ce901c2071c60480c9019635d44858d31054e45040168d19094a0b746b6808709be4602485c67b121618646bb490b89ce242a604c87121f1242e16d8085181106b6438867d035924261348d58911b0a9c698425da1ee1a0c33f825d23ae474a12ec8710d06192431e838d070e098c8a08269072a0b3c30741a98616333412e81a90e3f0fb48e941a983620c2c666825d111a25e466482df0d0619fc8e984110352331c21a890b059e3314140822318720a7406e871f20de0c220d4c67f0d0625e41858ccd04ba474c20883a1073606a406480c50d0218dc33d864705ee0bec6628cdd235a2a3c4c88ae906da327c0b58109121231fa12ec1a912f233241858ccd05be06c4324863d06d2098c6628385072a0e441cc825d05220bec66e867b198646b459a4cc38d0218dc33d864707822a3c4c88335075e1d1c3f38735069e0474484c1290a822f4a307c67b140a0f044db425d80c2331c21a822322ca43ea0d4c30b199a25e40d886830cfe2424662825d0352104420a83950c1d242666688710d0619ec33f91411216242450283c1136e0e5420849098d062422485cccd0d062234484c2cf04d2332a446c67b23a906a60d8897910e20c2c341867f04aa09741f68411072a0e840d448718d06023404482d31065183e33e867b03b6081c64f8cdb06da2ba4567858915ad06a6030897919920c2c66682df036219f433d860f10e22ba44398acf0b321c4c3ef87290612034406781a9235d183e4bc830b199a06c4341867b07960db45028909193e05ac01482a705060b3a209c0e90421097612e8cc108260c2c6628979199233340d886490c7a474c1c283990c1e0344108460fa3a60da416f867b0c1e0f0448590730b3301842cc460f80c2223c184872d0f9e1c5c2ccd0fb04b2463c663425d8616331403089791992333416f81b10cf607241f780e1111a2cd418490f507961cb426987cf0e2e09748de860f19b9104e18585990826076c6604599999a192431e838d23a5104e0e18cc500c225e4664830b199a0b7c0d8867d0cf60fbc070888d163a2cd487a859919b50c2e4bc80930e8a25e40d8841319920c2c66282dd00c202ac8978089012646fc341867b0cfe0fb48d490e9228a10640ee83eb019e0da427884ed19aa335c04380e5226e0c24663872d054e1f3c10e86458e2e0962185c0ab225e02248df868322820c2c13482ce882746fc324863d011643dc20981e1223a19140148389054e0c2c6a14979836219ec8e791bf12f206c48e7867b19860f8c1fe8cca99870cac0d891cf224633048df86490c7a19ec1f381e3193e330c1c491b5050e30e40bd83211231330e8df867b07ce336c0f18c9f038602f48918cc104ce09c43a29141198630e46d18cc7086a139c1739150a39f0c848e78ccd0cf6) (ReplayFast.packedGroup 6 0x1cc405886070dca002c3e786448e6319f427780090192037406980df1992317466b82c322b6188466e4707834e4802113c0fd0296002406580c9017a19f4324863d198a338446a838d1a3234a411386bb0aca3484252802d054e0e9c68946bb87764802113c0fd19c234a435d80c90296235468c86490c7a0e340048cc50106070c06580bd00ba19f41138d13054e0a8c01682a9094a34842b286ed064a345406e90e68ddb19f433d8a9507962c82113c0fd19c203240a588d51a3200241d38cc481fb45d489080fd0dda089c1b488711a2d1bb689080cb019219ec30c809281fb05ec06d805d238e03f438387090f9e1ef436986f10e5e01c40bd81c300ba00040aa85490196030c3768d550a9e11cc6a546ed81b6326a07ed1c702f6036c0e1805d040203f437687df0d9e1ca40388031006600e464d8d550b561cc264dc2dd061d1cc605b80bd18ce351c6828d4e81fb070c06d817b040243bc33f867b01fa0da41f1868303ce471c20c8009016e02f402e8cd90106040c0da8c9b02aa1cb439891b50f9e1e9c6aa8c791a1e1b4c37482dd009e02840388077016200e427c911d1af943be33f867b01fa0da41f1868303ce471c20c817b01b600240e180c9017a017487c86cf0da61f7c3e786ed0e0e1cb41008c9b19920b7418482a905560a8c6634c9b8386040c0d981b502aa46d46aa8c7919360b7418482a921dd46d633e867b0b0a16348da897ca38f03f41b488711ac543e602e90f8a2f731a439651758cf60fb4113836907c6448600481e702960792446c0c9017a0874111888c9a0b130c050422782f6036c00481c300ba03f4662808323521bb437987df0f7a1b3c37382270162341467d90f9806e01c2682c0db016e02f402e8071006200cc63182c9013e34541629176844f032c064867b0d7e186469540fd81fa05ec06d80090386032c064867b135a0bac30c8cdc81fb070c67c80fd02f6036c02e91a90dda1f7c367822718ce00cc0384cf982f6036c16e89ac844f01740bd81c323521bb43ef86cf01b6032c064867b044e26b403882eb006e1864460cd41057e3442113c17b0386036c17189ac81fb01740bd81c301fa46a437687df0d9e05ec06d81c30196032402e867b135a01c416e82e305d600dc8f482c321f103f60bd80db0012070c06489ad05ba0b8c66482c3198d002606480bd0cfa002407e8d051a5103f68ba81d921ee032c064867b235e4724113920701f9089e340867d0c7a19fc32380850102021c6718c651a72438427786c50a9e15842e08d3b0b56230207ed1af044e45d40ec81e10386017407e8d3119c6036c0bd912101621b9467c87cf000245ea890d1af0196032433d82ed21f318646a04cf9a2ea07648d78ce302f6036c89040fda2ea076487b80fd21f205ec64040fd99f2089c8ba81e10386017407e8001238e054c172916c81fb33e41139175038602f402e867d01f933e60ec806d01b6457c0698cf919c9475e17282db1a89448602e91209903472c6404cf9834606a40ec80db01be33c462f86c519f233ba8e4d1af044e45d40ec81e1038601746ba8cf71a7e036c04282e5239202c437287cf0de247d28e4c0cb017a19f48e492031b25089e8ba800903b207840e180cb0192030c05e867d06d2089c6948d7519ee46bc69f8d65010a0b941348d0f22a247248f98d92a393032c064867b09c218646d242278012032405e867d044e341668291c91a25439e16f90f49a0b002468286bb22ea0764670817b03c234648eb81c300ba021417291489a0b00d48e58c868d7719f435d42278196032433d920722ea07640f0805d1a0a1da43ef86cf044e00dc90790e719d1483e11380371a0a1da43ef86cf235e45d40ec805d241e338c873c0db21cd48461768d40a41f34143b687cf0dca07640e1805d00da021417292110162036c8af826f19c933e62fa862119f1089e682876d0f9e1b940ec81e1038601741138269241a340c66f808505ca483a113cd050eda1f3c37291af03b207840e18d2f044e02149088d02844f0da406480c3044d484602e82e519ce483e06d80b0a4130fbc1875203894a00ac0d74d0586d245d406480c3240648246828227844e0992682c0cb017a0174036867d1a1213bc2528d07083610942a78d0508c548368d78d2f04d233f2904c1e106d2480c90591af241209dc697520b8196032406180bd0cfa47cc6b65209810a45d40ec81c305ca454413b8ce6a40746bc8ba81a3035207640f081c3010e480c2fa8d3119c60bb4697826922a233f2901c369240648226b3cd1104d2359a904c0cb0192030c33d82650c32089c6885203810e46bc8ba81d903c2070c06580c90cf618646bb8cf91a820b948a851758012068c0d490f7194a46bc653917506d2480c65a85f510ba32fa901c0cb0192030c05e867d23e712940168264a38b11e42325175a1ee32f48f781e1195a002465291af194e0b940ec8ca101b6070c02e808501621b9c3de875510ba32fc34b83d107de32ac1378ca8992716ac282485d819603248de400983b2078487b81c3019201746498009194232b465e80db05d247bc42e91f301621b943e78717019202f487d8259231e329a42ed0f703c2002465682e903b2328406d8c930c9218f412a838d00ba1a0c33f841519520fbc42e91f680130764036800922ea036c8af8ce4a2eb)) (q (ReplayFast.packedGroup 6 0x9a46b247538196032433d92070012002c8d784350386017442e80a910e202c43a986e10fbe1ca4904890890e3475c16f8d308ea702c48c086e10fbe1ca49048d310556340a005c0cb019219ec30c800a8e63032405e821d04461cc20f2c67d09be138c6b684ef1ad5002e00581e303ca1c6638c82eb05da346238ccd2b05d235da0f2c1e50016076c0f180090386032c06480bd00ba1a0c33e867f0e3234ac66e8d771b4a43b404180b10dca1f3c38b87531a820a9c016821d094a36542b2825906d21aec8ed86ec8ea700241d38cdc8e33079400581e300121c646948d7519b61d4c680476989ca1d968be8d928ea7002466d80830386032c06480c3017a017433e82a7005a08742528d9309c20b242ef846f1b111c660f2800b03b6078c0e1805d0d0619f433d867f09ce1da420a875310e2020c05886e50f9e1db43b2871919c234646908d150d2e225a446c3ef16411c6638c867f0d06078c0ed8415019202f433e867b043a087c44682a723d21a5c6718d39112f0fbc2b28b208e33139c0e1805d010602c437287cf0e2e1b843ef87290cfe1a0c0f181db082a09641b488fb0d2e225c38c8cef0aca1aea47dc0c9017a34c46a282a305520c3244bc6970e320fbc44b86ba8e33020c273867d0cf62c8438c88978aca3532438c67f0d06002c0f181db082a139c00481c30cf633146668cc119921a5c1f788970e311d4e00581e303b61da42738009038602143a98cc5199a330466483ef0e311da627381e50012070c06580bd00ba19f43b481a9198a21c421a8cc722b602c42fa84ef094a1b9447d8cd1083610943e78ccf0eda4712438c0090386032c06480c3017a017415382c3005a087462e80810592177c2378cd08ed3139c0f2800b03b6078c0e180c9018602f402e808301621b8437286e70fbe1f3c3de86cf0eda1c5c3d287530eca1da46708ce919de338c8fc86970aca0a9c87c85a70052444c0ba854906d205ba3b4c4e703ca070c02e808301621b943e7876d0ea61d9437387bd0f4a1b843ef86cf0016078c06488710d2e1da42b28d39058623560da8c7290e3032469882c3036a31aa3b4c1e50386168c69e80c905860afc0f981b521f231823b2c0cb019202f402e867d090a1294016841b084a0a9c6998d130ed243823a9c4e703ca070c02e808301621b943e787170eda1b8c3f0877b0e42002c0ed81e3019602f433e875309de129420d8765084a1b14438897911aa06d46384979836a318a46ac05d10f7177c8c6487180ba33846768ceb0ed3177c8e24765817a032c33e800b03c6076c27381c300ba020c05886e30fc21c843bd8753094a106c27786e50f9e1db43b28ce119e233b423d91848ecb002c05e867d0196078c27381c300ba020c05886e30fc21c843bd87530942129c27786e10fbe1e0c1d38d6f1ad616ac23d84fe8ea7020c27383a71a3222346b685650b3b17d42ce46e9874e33a20f2c00b03b6078c00480c901b603740698cc119d2339462f82c301fb0e9c671400b801600240e180c9017a017464f8ca5197a020c0f291ef01fa329c153802d10ba32fc17586e90592037406991f119511ba606580c30c7a191c2ef8cb30ab611d2164d10304b503f600580cb019219ec07e800b194a0b8c65e91ef03ca002464f80830386032402e867d0cf60b2465a85650bea303c34b8cad11aa328406d80b10dc61f84390877b0b3b0a743008494859307940048c9f0106070c06580bd00ba19f427784a1094a32cc253802b0036106c21285df195e00e423c84650ed21dac3b687df0fc21f3c3b286b90dca111400880b10a5e040406d8c7d194232ac113c1910281079606480bd043a088c1538ca681fb186465f400b8c9218f40a58227001603f41dc836d071a25e454a859d01a60ee40a5800903ca21ec081836d05d2032405e805d074e1ba412c821d043e0a9c8f48cfd05923192374c1c30cfa1c6c38b87a70f9e1bd43a9815b07a216342cb86ed040e2b222cec36d12f2040c04182e90772052c00481c300ba079443d8871043e096438d87170f4e1f3c37486f50ea602c40ad859d07a121ee1dc800903ca359443d8d54952b089c00580fd06da25e402e80dd10ba2a546d2808305d2326c680c3a71a7d326e0e180cb019202f433e82a7054600b415484a521ea13846c94a9580ba0ba41b680dd10ba25e404180090386032405e8a950d2e139c8fd4a95a1e2479415482a292f30ba400481c3019202f466d85990e261c5c3ef87cf0e521d4c1e8869719ba187c66480dd061d21c606483a723d221c443dc409034e1bb2438cd2f057e340207ec0fd1ae51f1e2fa8d308e330bac02e80dd140116561558c6b2236340a07ec0c9029603f400488d51982165406580c90cf6339c1fe871924091cc61538ce28e33180c049400b81fa052c00480c900161c6466688d519811c6600583ed0b2a35ca383c7e30f8e18ca379c3210545165611380fd0296032433d88d507c60da42ca82dd05c6339467183212201165602e814b038601b42ca400b844e052c00486490c7a0ee41b6838d2402002c0d38cda8c8b42c438d459592f246a437987bd0e32444a005c71f06da48041748707078200240e180c9017a017433d887b0016153c2ca8cd10e6202c437287cf0e2e1662005c67b10f6052c00481c300ba19f431e8647158e15842778cd509be) (q (ReplayFast.packedGroup 6 0x13cc6c08d1f05d202c437086e30fbe1f8436c877b09ea124400283a71a6a0b0c1518c710552025227ac4ad18e20b0c252c3a71a690a6e0d3808300ba19f433d84d708f613d48d28719053635d468c8da303a2177c0588c0b0dc21b943ef87cf0f061db4282858d18b10a6e27a91a50e3211ec26b81a70106068c003805d0cfa192431e81cf01621b9437387cf0f7a1db43d28c590a92317c07a829b011e1294010802b019e0bbc657817302da062c1c2429b8dca1f3c3b686e30fc21dec22b84d7034e020c64391071b460a6c2ef84910ed212b468982c318c5321e33e867b0842117c6c98d950d2e302a62fc05d09ae11ec8d286e50f9e1db462c86e10fbe1e0c367867d18c2317c04784a1094e140262fc4f70cfe1a042e0847b09ae317c88385df1a52324c6704c61874e230262fc1a700ba19f4002842108be01cc67781f317f5316622b846308ce106c21091ef0536365227ac47b09ae069c041805d0cfa19ec27a8d751a32074430f8da30e32177c0588c0b0dc21b943ef87cf0f061db4282858d08cd13fe63582c31a6113d623d84d708ae13dc1828083000e01740e7861f0e3213d405886e10dca1f7c3e786cf0f061db427f85491ace316462f8175030601cc0028035220e32742ef8c8698bf031c060867d02da47e401585a918bd3166063800700ba192431e8c6102e605b41c28175030e01cc01b8c589acf020c0e7805d01621b9c3de87a5019a03040d381a3195e359c87782a70a9e08748c68ca489ff1b943e7876d0dc21f7c3c186cf0176030423d84d7000e017433e846308ce106c00284a300e6129c0ba83a709fe23042d481f30bbe084c67051f98176031c324863d02e20864204838498c30334060802902120a9c1d38c60a2cf02c48b38154a3eb19ec8f9c3010c31472605886e10dca1f7c3e786cf0eda4724231514d834619ec0e2914d19d247c61bf83eaa3df19f48f4c08f094943a687480ce98eb31d41618d3aa34b19ec8d251c78cf6471a8edc05d2393001403a4d07811a1b943e787170dc21f7c39486cf05da001c02e8d4b23920aa41528029043a08a412c8d0706d20db487c8cb302ea05aa8e4c2ed0619463602e918c91831b943e787170dc21f7c3678d41011a33d469583b90e32001c02e88c105de087c87c82a704b205d400f802906d20db40b58cbea38f0bfc30c51c586da26b28dcd1b91b0234d426a8c9b1b0546e626e84d71a72326c6c651b585be0ba468a51a585ea186207ecda501fa0b9c272808300ba088c8c6c5df05910b0e17782c281fb34a407e80a8a30b46bc680517d811a0bb48c082a9054a08a415c8d0e98fb0ab463e4c5f98be128a63ecc7d22b545e6047867d09d203e4873d0e7094945d61398628a2b700cc04a51218a9205c288ec05d21f5446e6348722a207135402e84212205441e02e910388f61192878c2a9234943be02e8cf5054e34a411482e90012343a876c0dd01a6319a875c4ed0c31439e01080cea163441c0584cc9811a0bec153802d0cfa13c4252400b80ba34e46c6808d19ea0bec06f800a993713b44bcc67b0dd30bec30c400b854e11ec690822905d23424004c0b1006e326a003c009000e037406980df0016332462e8cd70d8a18844bc400b80161ba40ee8d7d874e35ca005c00b1aef46bc69e4d679b4a153c65f4d478c8e18f422b85610cfa19ec6988ca71a7e35042a7869717c1341669f8c651a7615943628d388dd3001c06e80db00163394374913f19cd1ba600380db001646bc3748ce28dd71bac0584cfd997a159465a471f8e3e0b9417391bd1aed1c7e8d78d31237a1c7a35ec7cf0d79333e38f8cce99d719f48754cdda1c2159469f4ccf9a620b9c6bb460f894a183c2128d68995f47941d38ca71a7e1a5c2a785a699371b843ef86cf00e931f625384a098c3338c0d98c8a98bf129c27f4007801609cc0034ac980ba00c403a4a958a9e32d24bcc00b235e0024484c1a922b633723b4c5f5092d1c7e17292108c1f1b843ef86cf00ba00e423c807481fb44fc6b24007800e002c13b8d42800f032c064867b0c32183c004800b235e10d40e1805d015221c4484871f001646bc05488710c1e00244bc8769000e03f4660476989c21da2003c009001646bc0ed8007194e0e9c64f40078012002c8d78435015221c40e1805d01621c7c37087df0e521b3c0ed89790d06001c697920d04d200dc167830900e231b40bc91591915001e004800b235e10d40e183a703520a5c00349798012002c8d78435038601746a08da521da02c437087df0e52359c15583088e3f002c8d780a910e2183c004805d12f2479402e80090016183c05491af10e225e438f85ed15291da633e84e70ed12a5621a81c319c6331c8bc81db0162329c69f86e502061f3c37885eb21c2153c1dd815a8e3f10d40e1867d0cf606a438f8369074e338c8bc81db194e34fc08186070d2e153c607856521c126e62778d9292f346bc21a81c3121333a46668d771a6235d40ed81e5195a02c408186e30fc21c843bd89090bea159424b800f237124260e181e50cfa35b490584ef06d235ac3a9c54f0c0d183e0f3800b235e1a0c33f875310ba02a420a88710c1e09b4167489782f646a2307c009001646bc21a81c300ba35d469e860f0556225a307c67b07de0e9c30790f51372182c66e48fb8dc202c244bc00b1a1e) (ReplayFast.packedGroup 6 0x237c30588d688cf134c26b84db09aa471c67540fd85360bc400384ab08ce0a6c17891af00d2069c041800700ba19f433d80fd0c1e448c1f5836906fe1c2c8de8da30e3e0b9c05886e50f9e1bc444b80f922f2033c04488d70bea2354677471f800e34ec67180f9019e02240da8c648e17020c02e870b0e3e0b9c05886e50f9e1bc444b84eb190d225e02e8cf1112e32da307c0fd08ce0a6c17891af00d2069c00387c7237a183c8c283a718c1183e6b78da301f245e430780ce98c319f433d8d411a6234ec34b80f911be033a3e3c70b074e35bc2758d6a8e3f18346cd84eb1b151c2e69d84eb1a69183627684f31b0503f6233829b05e246bc0d380070cf61c7c1f5913f06d20dfc3858da30f8e03f422b863d0c8e158430647c78e3e0a6c003867b05e20fac1bf8467235e069c041805d196e329c8bc82e7196a02c46388c590dc51836041867d0cf6040c2a78bdd17c21834303471f88ce0a6c17891af034e020c003805d0e3e46f466780b10dc61f843bd8c61192e020c02e829b235e0bc438f91bd199e1f1a38fc71f193923062768d988e3f119c14d82f1235e069c041800700ba1c7c66780b10dc61f843bd88c118c334c46b78da322f231c46b648c1810601743e3c0b1074e119c14d82f1235e069c003867d0cf6230469d869722f2303c2f58d388e3f13b46b783a71a75119e14d82f1000e119c255c1cf229a448c46e446789560a6c003867b05e20fac1bf8369227e448c23391af18f6471c6d144ab853612ac8c28d748c1f13d46b644ab81060174233829b05e2183c38f80b10dc61f843bd91af034e19f43e38c610955183e3078c9d9aea325e8c2829a8c1f119c14d91af034e020c02e867d0f8e333c05886e30fc21dec6308d311b4631c46b6808f0c1d3186233829b05e246bc03481a70346001c33e867b18c203d406788df0d2e4792630c6e70f7a1e9414d91af034e318434b85a3074e16ac67147c785360bc48de846785360bc48d780070cf61f1c1dc912307d644fc8a6836906fe119c5648c7b1b45321e659889719d931ee041805d1a5e0b9c05886e50f9e1bc465591a902f6339a564c4f31ab5119e3e3829b000e19ec17883eb06fe0ee4891914d227e46bc5648da308ce03f2638c4210ed126e6231800d0842056c65a40fd81fa34fa233c47b08ae069c041805d0c7a191c4dc856105ce02c437287cf0eda45a433e867b08cd2b263e3829b227e359432387c70536001c33d82f107d60dfc31e84570ac213dc891867f0d0217041dc914d235e069c041805d0cfa26e456480b105322f5e6078bfd0b1a2f72564c4f10f8e0a6c003867b05e20fac1bf83b92246453402e86e50f9e1bc45648cef196a05ec081854f02a92b2637287cf0eda1b8c3f0877b0dc21f7c367847b0f8e0a6c003867b05e20fac1bf83e7017603040d3808300ba108423184910a9e129c2568ac918b60c9405149b98c8e18f422b856109ee19fc34085c10cfa338c65385ab0a9e2f5a255cd311ad6368c2778d6d0bea12ac24a446797ba119c3028be0894b12946b548dd839e07446ba47c78f8e0a6c8d78d2f074e35623e3c26f05351c2e3108d5e85370a6c1798007214d0ff6003867b05e60f9c1fe912319cd141617190fa89eb19f404687c711ad0a6e14d84f50c4e35ba27ac1a7000e13d4269867d0a0a47fc6d284e509c226e463d450589a6469227ac29b034e001c33e867b0a0a469427a8d291a4634ac34b80f911ba237c06783a723c113d60e7808300ba0a6c28291a50e3202c437387bd0f4a1c2c64383a700d6001c6388d991a7e03e427a4c7180d6073c0d388d398be1524239470b834e001c33e867b18f631842ef88d318160e9c34b8c711a7d14160e7829b0106017406080cd0c3e1c6405886e10fbe1b3c3858c9d0a0a13ac1d38d3b18ea0afc15382a30066342c00c8029043a0aa487c824102ea0d2c092813f192d327669381cf0106017405886e50f9e1c5c06680c1034e19f433d8c870bbe302c1d383cb0d2e34fc8c7825e990f073c041805d18c202c262cc7e10ef513d604682ef019d128604784a08537069c041805d0cfa0a6c27a8c93190e35d46b581d100d613bc6b691a50e32368c05886e30fc21dec8c38c58992719f426c84d50ec9321e27a829b034e001c8d28c7b074e01ac0038c711a7931ee33e867b1b12362c34b88dd074e34d4638c2ef18c70234151859d864e033a27ac29b034e020c02e867d0182033426984f51aea35ac0e884ef09e635b438c8da301621b8437187df0fc21b64390877b18b200140078c630b3a34c2631c2c3054631ac15484ad012931663b484911a6212b41618c6a89eb134c14d81a70106017433e81cf09ea1c6405886e30dce1f843de877b0f4a14142778c5918c2318c1d384f70d0219f433d8c710d2e168c27d8491173a438416184cc98e3364c69f8491058612b463c4c63853601740d384f509a6020c0e787190162318428286e70f7a1e94063841b18c615242384c63839e134c62f8d9e98b319f427786e30fc21dec0d3867b18b231c4631869716d9318e0e784d3019a03040d3808318c531c637187e10ef6134c05d80c1034e020c6758491094e12a42568d7f18f601440504c63a1de364c3b48d3e98bf1a5c2d34c598dc21f7c36791da8a0b033406083a70de634d227ac1cf09a60334060808309e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1384057429b87de1bb2057c67d0ec902b61cc8384801f453c6ab400b8006001400590e109be34fa005c4e31a7d00162698978800703f40028093000a002c00180070cf60c041f5800f05b602b487583690106348c1bf91c7196e18344608103039a1d4a056c00b001e0b6c003867b000a0c041f5836907ce0fb403bc05d0d6d003e00283010016000c30e80070cf60fac1b483e707da017469d808d19ea44041538d230552087416e9132800b002c00180fd034e020c02e867d11ba00148d7887101621b8c3f087210ef601dc05680af074e35bc6d18d6b09de35b427a85f50ed2125400784a7053a0aa41568c6b01da0292057c0ad00ee000c46e808300ba002c07e8005235e21c405886e30fc21dec37087df0db2069c33e80af1ade368c6388d6d011e1b142748c7d18d502be1d380ad80ee000c46e808300ba002c07e8005235e21c405886e70f7a1e946988d2f015a1f1c69a80af00d211ca057cd41034e152462f8d00815b00148d78d3100ee350446e808300ba002c07e887101621b9c3de87a500d2069c0d180070d0619fc05686bb0dda10546578d010316448462f40ada35e0dec6a340778006001433d82ff00ee0e9c8758d6e80ef0bfc8d7867b21d634ea002c00311ba069c041805d0cfa01dc38c80b10dc61f843bd80af000a0e9c6b78d6b1b4613bc6b68769083e412c6b440059ae602bc00188dd0106017403b871901621b9c3de87a5034e00146958d1f1a4601ac27588d31a51001605788dd0106017403b87190162002c07e80ad0536023400280c5019a368c6839181055211bc01682a4853702bc03b800b000603f40d380070d0619f433d867f0606350469a87c700d6340434b88df019e03dc20a888d19c500160468005001502be46e808300ba01dc38c80b10dca1f3c38b80af074e346443d8da2815f01dc38c88dd0016020c02e80af1a3234c46d1808d0bbe0b2410e82a505524602057cd27034e01dc46e808300ba1c6405886e50f9e1c5c37087df0e52002c057808d23020c3c15486bb054a0da410e8258815f115c33e867b1a82361c2ef83cb181500161538005054501de03b861d00060e9c6b740778c3a002c0018d231a7635bc174808d05f60a9c15181cf000b08741548004801703f400580930016000c07e8d4f0cf613b48f9400b800603f46a7808300ba35140e780af1aae0bb405886e70f7a1e940058d4b09d601ac6a28d57039e069c4698d54801703f405781a7001646bc03b40af81fa000c6a78c9b00ef02bc69640038006135c649400389ee03f433f80030c510016041805d01621b943e78717034e43d412c83690d75000e00280070cf6000c18083eb00ee471c1bb8ac880ef03f403b91f5000e19ec18083eb06d2020c02e84f31a3e362416e81d120b602c44f38d3480ef352c27991f48007001400191af238e13cc252400391ba001403b829b0106017433d80031a3225e416e8d310c3202fc05c918105520ab42ca4003874e001403b82df053625e469a800300d611f423784231a650a6e0d3808300ba030406684f311ba347c6b582e901621b8437287df0f9e1ca438b9181061e0aa435d82a306d243ec69a407781fa352c279897923a9001627b80fd0cfe0014314400b8cfa19ec6a28d151aae3554004c6970bbe302a002c0090cf647cc00491c711ba002423d80fd0106001c02e867b0016475c05886e10dca1f7c3e786cf0eda1c5c1d38d1921f601d403b8369000a05d430c8463018a15240a88171195902be07e91ce801703f400580af236a0b7468c40af8016002423d867b0dd2000e041805d01621b943e787170dc21f7c39486cf1a2634c403a800304b20eec187400b81fa35146968cc90015002627b80fd0cfe18a400480cd000e19ec05788dd23e2451a057c4f1001246bc066847b08ae03f40d3800700ba19f431e867b0c8e02bc1f383eb07da0da41bb837f0ac20a6c18882db05e20a645ee431188f603f4041805d01621b943e7876d0de226e41788d6506f22a52178cd550a9e32a214dc4571a7e34e4653842122a6153c37b877108c502be6be8d77001313dc07e867f0c52033407e800700ba19ec00480af03a223746948d5507ce0fac1f6836905361adc69f429b819a030415382a3043a0aa48994009819a03f4041800700ba19ec00483eb06d20a6c6948d5505ba02c44f382f0853703f414d8291062245dc1718d1486230a6c003867b019a00241f5836907ce0fb4278847b01fa020c02e80b10dca1f3c3b6871706220de488e8d2086f3020c02e80b10dc61f843bd81a70842125c14b919e8623033402e8d4d0842118c6a1854f06f232a214dc0cd000e19ec00483e707da030423d80fd0106017414d82a7054608a415482f108ce0b7467d803700ea1b4c3e7872d0621119e07e8d5285e3033406080070cf60f9c1f6829b05460aa402e80b10dca1f3c38b90f5000e19ec06683eb06d203048c18d14853701746968d1305ba2802004c4f1019a030423d80fd0106017414d8d3d054e08a40058d191a8a340c16e8008801713dc07e81a7010601748da800b0162108437187e10ef6125c2fc8490853713c405d80c108f603f4041805d23ae02c437087df0f0614041d384a71ada351425684a9230231ac8788d6881fb069c003867d0cf60a6c03482f101fa134c23391bd23fe368c6cc80f9019e) (ReplayFast.packedGroup 6 0x96e072918081c719fc34180f9082a001433e825b08ce0fbc14d8d2b0d7e34a42b2888101c5119e2528cf6853719fc34184150536038403084e10cfe1a0c20a80e309c201840e7808322f90a6e0708061236a073c0418da523fe159405883fd05361b941b487cf0e2e0a0412c821f1a21096e001867d0cf6315c61d904f18aa0fbc34b8b20801f19fc34184150006310c68a8ce5001e355c03080e31aa907ee030825a831b0234341912b0545038e8da81cf010619f4324863d0cf6159434b83fd015e2c841c6818d12fa07f40fd85a3016230243d240058006038c002822d989a0a346ae40e385de0bec33d91a2800b1a0c07c82ef011a0bec15182a704520b5c07180e9003e46d40e78083000a033c27684f3232612ac116828d08ce0ff2116c2fb011a0a8c154822d230112ae00184ab1885038e17782fb011a0a8c15480f9236a073c04180e31a423534677806107de038400290f481c703e417782fb0cf6468c341808d05f60a8c153822905ae007c15480050cfe1a0c20a91b5039e020c27f859501ce033c27684f32326020c0e791b501c61b843ef8729094a33dc07092088b2b000c61f8c3b22be01841f790f489ff000c340867d0cf619fc6218ce51aaa039c2b280cf09da17046a785ab162e0f0460044f58192468a21ac0e509b202c2177c3a71a790a1e14382ee86f71b9c058428781f20a1c1bd83a7086912ae6aa84a58aca0a341fe4435808a024407980650cfe1a0c20a84f70c9218f46968ce31a0a0a6c1fe838d031a01f21bdc3a718ca06d467142ef81f20a1c177837b074e011407780651a7e15941fe819500f90dee34084cd074e0dea1fec6830c9218f433f8385082202ba1bdc68305a619f4324863d0cf634b46328d3f1a76159425689cd173a31b41e58281070a2aaa177c0f90d0619fc20a83a705dd0c46154910881c7038c6a78cf11b3203848f640e389aa02c407280e319c90bbe33f86810b8219f46968ce31a7e34ec1f785650b562c5a143c003074e310207cc0f9017a0324143885d0de62422143c2870c9218f4177838d0c3e0a2c181c0030cfa19ec61f8c3718ae413c62a836d07f90bbe07c81db0516000c61d83a718820b0c0da8c30850f000c24b40f9a3c6000c24b8083050e0c4404682ef054e007c15182a905860afc0e7830301f20a2c001837b189903e607c84eb019d0dee0018c5709c230fc030837a86070a1c1458009800619f433d8c3f18ae312c827800918a90a1e188808d05de0a9c16180030d02192431e86470c42133421a84f30606336c6688ccd19aa30e46628cd718ba0a1c256838d193e15841b6854f15510c0e188843509e61a041618621099a023417782a70522000c33e863d0c8e0c0c6238d6d1ade13fc6ba8d6b050e12b42b28cad0ac211be2a78b8e886b023417782a7003e318a181c08306061884188808d05de0a8c15482a705860afc1489193237210d4143846f1a4232d46c08d8d18e6364c174836d0206153c06c860688df18f4324838d2326020c1618621011a0bbc153821d05460aa415f846f020612942b2831d015d12966cc8d891a1e31e4210803b095a036404a80110d7a1b72237c681099a19f433d8cfd196e316c2568b9d07962aaa21ac00306f63132143c029003e192431e8647050e0e142ab817286f7000c61f8c4f187a30c4174803b095a03641bbd1a701290c46188830391ba0c0c666431180060dec4848311074e125a188c37b1212192431e8311071a34c469c8d13194e35041b6837708ae19f433d8d3f19ba0ff634b8ad286ef350469a83770bd62b8a1bdc3fd06f633521fec31107fa188417a86490c7a0e3400186810cfa31046988d391a26329c03280f106da10d427980cf011221d443284cd0916218221acca70cfa18f43238d350ac234fc2a78565157d0c46237831112120ff614583fc8623469418880030c7a191c2798435094a30e221ac4f30622000c31e8647095610d42528c548957000c31e8647189a12962ab84aa886b134c18880f508de10d42b284a50fc21e841fe8189095615242cf85a906560862255c18900ce192431e8171050e0e12252c56509e6134c06080f50c421a0433f877b07fa06241d38d6f1ad6108424884a7095a31ac02280a3063a16ec10c43fd80060e9c62343118c420c442528cd71982038c1fe91a4894b4694310846f06220ff41d38d6f01c633a2237c00318820a1c697431186220b941718d1886230c4469843fd886a000c69e832b07fa11bc61c8287199511be001846f092f0a2c623446f86d2000c057904f050e3574233c5651ac90ff626984f3232602c437287cf0e2e030417a83fd0b3233121fec4d309e6464c05886e50f9e1c5c324863d07fa0e1487d8d191a4234a42b280ae87fb0e9c0018287188d0de61bc8cbe86f7331c2f981a8800f475c4388d2c8007001c87f800319b10de62fa8ca686ef35042ef8d1286230ba4689430383a6075c65e90f719b503f605890c70dc1000e003800301a2036c06e80df01fa0c0c8768ce51a9e0224049830109da447c874430381fa000c06d83fc81fb000c06e80fd1aa5079618c80ce81fb000c06e80d301be189c6a78d6f074e31d2005c18b0421000e07e800b0126002c00184d323e9002e001800b03ca35d2005c3a700150bc610885be815f1aec376400b8006002c8ff8da509ca)) (q (ReplayFast.packedGroup 6 0x1d5626b91068ea702048ad474f85c6464239ec05320b101d602e807480e30174038407380ba01ca12cc06104b102560408094853b021414e446580c61192249c0870925118e031846288d3018c234425f80c2097a0adc05f02b5055602f815482af017c0ab415980be05620a9c05f02a512460438490892b021c24a47318fae1f22390c7d70ee51bf63f186fc8e1f1f3c387471f8fbe23ea35ac7df0d691c6e3ef87b88e331f7c3bc47178ec61d82389c7630e9d1c463b1873c8e071d8c381470d8f621eba385c7b10f391c263d887948e0b1ec43c747018f621dda379c7b10e011bc63e187b68ddb1f0c3ba46bf8fce1afa374c7570f811b9e3ab87a88dcb1d5c3c346e38f4e1efa370c7a70e211b4e3de87a48d8b1ef438446b98fc21ae2361c7e10e1918ce3e686328d831f2c31946bf8f8a18ca008c6c300211af636080108d731ae400846b58d6a0042282c0610a091aee081805f22691ade0ee915c8d4f023483f46a580a641e2351c06b20851276047849c814f022405340a38112028a1b1c65506c50d9632a8364893f023c24f44a3811e128a132c06904c90a9e04682a68543023415042a3811a0a8a14fc08d053d0a9604682a48d4319ec35346378cf61a8a310c67b0d41183e33d86a48a83194c2a0456f8cfa15ba2b8c67d0ae115ce33e85728adb19f42b6416b80ce05aa0b8c06702e105ce033817281430224050409f8112027a052c089014905be033816e82db019c0b645478ca6151a2a1c6530a8514fe329853e8a8b194c2a243618caa0d821b3c65506cd0d7e32a835e8357022c0d541af811606ba2bac67d0ae911c6035847088e701ac239460d830e477a236c42b08d9182e03490328b47000c62a45998006314a2cac003189913fe0018c4a8957000c62144a58006310224bc0031875123e0018c36891b000c61844758006311a233c301236d10d603381db031605aa20bcdaf036e36a2207c1db00ce060c88c43fd8da61f3c396830e87a30374624437981d2022404f821106f20ecc167437981d20224050809f0426084416686b320810cf61da82ce8607102c34842c3855a0aac71642bf81ae018410f82b720e6096214dc02d04a509d621a84d90b561b843ef87830a0508b60358474831b0e9c7e740f98d0e1a3c20840e3882e1a2420740b18b1a2772057c7570f0100160c680051ab9001e87d829720e1001600391d10009001e0c68d59000a0a6c0c682ef010e068c324863d21ee0e1c0d4867f0d061044057848d016246bc135800701c6001c6a18ce703a6017c07083ef22ae43d2071c08721ee328465483d107de038a058c0050346192431e90f7031a0e1c0d4867f05361a0c20880af091a021c04582bf058646d407c90ff0192070c1168d4304ea339c89480e107de43d405886e5052e1f3c64586f1062109d68e58004845b43dc6508ca901c247da0c6c00523a2001414d818d0006313413a8d210502342410f8d6d236a43dc65a805f06da096438987df0e5235340d181a919de03841f78309052e0aa419e8d38831b0a341bc40f98cfe1a0c20a90f7057e192431e838d06f2021c0d181a9236a02bc246848f09160f4487f80c9016e03e46708cdf06da1cc4889871b0f4e1b0c64080ff060503e60e991b521ee0afc0c691cb07fa03841f780f8831b08b40c6846707de31b487a446798ce33fc69682b100760dda209c259002231fc38d43fd857e34546478cff23d6087c88b831087a343dc6508ca91946072407083ef21ea0aa4155833d194d0de600186830cfe311c62191d105be10541e840e3a35e018c4458cb301c60de21e8c08721ee000c621915f186e30ec02f81d307de472c61a80ff02ee315426f80b10dc21b943ef87cf0e0a1bc4100815302aa0da42c280ae862303fc0bb81528537000c14d826f04e23112181c03f00210a6e00291d105350b0e1618caa85df000c622429b8006125c00290f70c9218f41c6828b05350b0e1b68d16857f017c0308ca48537068c0d490f7000619f433d8c3f189a30ec61b806105d2021c0e4836d0c3e315c27085f518820cf415f82c3055230f461880d500760ddc2458ad30d2e3152002c003000a0a6c61c827519950a6e002800305360e9c6bb8004858b076c067429b988e09d46ac428782ba046a116c0e101aa319a07cc31121e9038e27991c6800b0014007cccb00060a3461c40098096411a002c0050006311c1468d58800b000c1168009001e001407c80030536038c177828718aa0a346b2428789c246d40e786490c7a159434b83fd015e0e340ed818b051a020c209867d0cf6236c0c68d1b017202c410c86e70b521ef43d285a281c735540718565050e0ff214dc0030c9218f462b8da50aca02bc82f838c801303e400186830cfe1044004828d1899002633f80f90d061044007800500060bbc004828d187d002614d83ed00c20f4414680030012413c62a8697072a0c0c0c581db0cf619f44be806b011a000c34186810c6e1924323816b005204241528c350a820b145e08365025229ca1e8c4e1050e46d40e78083031a0314064828d0006413c62a8d1b0d2e02c437387bd0eaa1e941e88c5f06d21524181818b02e10a6e001828d18ad0a1e0468003188603bc0ca8281050e0064022913705490a1e0018c4300fb019403e40e3874e34b2007cd9101f2001414380e3001d) (q (ReplayFast.packedGroup 6 0x167618a859c986f079c2df4c358c2e033a618c677181341bc1f94c018a1616ea5eec12f037d2e3e0f381bc9593412c29f48fd87720fca476c8ed0bee23f255fc76f0df52aa619a83ae952b0c742084a01810602044f3c1f90379273618586769373145c2b443a585f20e924bcc08709c21c7a484c08901d2033a47dc68f0991237e2bd857291bb014405048d591ba073446a48dd91ba3b7c0ea8f4691bb074c0e781d71dcd23560e881cf1e011dae36d876a91a73f94460c4791fc1225e44b8dbf01a638a244bc0db01aa36a2446c5770afe40fc00b80a0808b0114050488b803a40fa43dc5250ad921c60ef81110355170e2e186870b79218608b81aa90bb074c1b681528f1f037417182230f1d1f9e29285770ad91f8e08587e183b206aa01ec0d9007a12cc04a47df835643f408c856c8faf020c03082e9039e42c2005c00b051240123e7c5cf0ca11f360648210885b10bc21686508f97011c03e47c38afe13223e0c2410dc21bd23d7c4eb20cd1ea635587a18c2a18823cac21f21f2443c12c4779867e0d7a3b9c06703c6033a2cac66d09a71aac3074467830e04fa162c0670589118e069803300e1117e0668510882f160434842ab883a118a005c00b05563f62200c1e300ce119a155c00b05563f0a1bcc42708a50aae00582ab1e810b0e81584e720510aae7db82ab082d002e7f3800b1f6e0de416180e11e66088c16e8e1d055a1de2161c2c30f86100220dc33507510b0e1618401836a38e2161c2c31bcd0e2e2c085408587088c070828105850de67db800b06f23ccc70e82230f510de620b8fce8017002c7f342758c461a42005c28d0b2a0e2c13a8fa51a6e3ccc6e482dd010603740058eaf0c1a3bd40e6810306f23d9420082831f1510060bd8061043e43e401b87650d9e1b4435c84d322aa44c420d815503f6152422f822d1f910de60ee837880173ccc00581b31ec9002e2008fcd01da3ccc06e808305ba018404481dd00163bd40e6817907a21b3c38f87731fa6139c7e8477389a60c04067806b1f92138c7e8440181ba3ccc04182dd00c210047b281c502fa0f4436787cf0e3d100606e8f3301060b7403087cf00163bd40e681790ee5002e1ff80e903ba002a1aec2cd0d2109d613a80ed08010aae15787ae84eb10040748fb7051a0e2c3ca82751b720d7473d860d1dc605ec15582831e490d7611182db02fa0f4436791390f9509d620080e90f2a3edc1c587cd04ea05d415582831f3909d63e0860d04ea05ec78342758f820aac3d787a1055201340e2806105b6021405384a704ea0d747cf47a18f5e0aa41558f9b06bb0d743d047c5805a11423e0c7e705061f8a3cac4171e3910062008fb704460a343ca80e10f8a36e43eb8e7b009a1f023e2c4010f2a05d47db87cd0fbe013402787e28f2b05d47db828d082e36e478e82ab03223c943ca804f0e9d10067db828d0b2a0e2c3f087c519a636e43eb8e7b0c1a3b8c0bd875705560da42008f248faf088c16d817d07a20aac3678f252272013c3eb47c58fc23edc1c587cd0f8a005c026804f23121f8c0be817b1cd51f7e11187de8fcf05f476847e3855606cc74b47c58e9e1f123f0c38b082e3c740ee918a8f9f13647e847af81c21eba3e6c4171f6e0e2c3e780b9016e039c0768de501c20714111806105b602143e6825d220a458412c836922960f823e7cfb7082e1f3c111804d0fbf03843e047d78e9e0a723e7c1b31da11f3626c8de88d6f1adc1f047cb855e0a723e4c19104211f1e1b483e08f1f0ab4019878e8f8b03743d7479584460b6c14e872318d21e5220bcfb7082e1f0e06e82af0f5d1f0616d809f05521de2200c35d009e1e840508149059a160420086908f7f31a403a47b789e641223cac3d11da10aae06e82db05561e52230c6bf0e69105e7db841708c11ea615680d70f51118623080d71b520a34723446184461edc3df8da8882f105c0ba84610ed236fa230c417071611846e880e903ba05d48c547b187c60f8433686b786021882230c0e902ea1ec220bc38b082e035c2308e290d6e36a2232c41d08c91ade06b86b71c8d118620b84611efd1ec6022807c8e9f0aa404f44619bce11840ca900488c30114068807c882f3edc11187b1082e1efc71444178446018416d80850f6e36a4156874f053a1c8c392916b1af209641b48417081e36d40e6810302aa09742a4846109a63784116841b0846004401e8ddc8f6f1edc14082231c8e1efe15687a88f6f088c161c2c30f511ec67db87b11b7e1edc7ad82811ee51ede11182db05561de23d8cfb70f621eda3dec04f01d21ee6166809e8f6f03a43d782a90556370c027809e8f631ec415491aa8f633edc3d7c2230f530b6c3bc47098e121b023d3c3ed07c11e966348070814703b426180a28f43013409f802904a51e768ca86d6880310041d14795844200dc3c7c29d223601c23c3c0f7042510a62bf8216884f10a421386508f0301c488886ba86f306441bc477b8d5619b43104779a2e20a723bbc70d0b591dd607b85108ee743cc1e8438b87163f3a1bcc04d06f10e2e80a83a71ea90e0e1c1864307151db615484a701451da602280e700f909d60728274800f0184003429b80360a6a1bbc08106ed0b2603082c880ef0b7403b4765838e45423b1c42b20c1092609b82488ec30b7c9044311838e0c423abc1c719f1) (ReplayFast.packedGroup 6 0x9ee1998125069d01fe1cd83a1112a1d0405e80b30046005409f807f08120ffc203821304f60a4c47f88090ca615f418142938046005409f8089034e0e9c14a8e01055a3aca13dc0bd0166084c20383ff0812008c00a813f011a022c13d883d100204946448e73034e21942bb830284f7008c00a813f01120234045827b034e233414a8dfb056e0a4a14ac8090ae620340928848852721147558e9106da09a474c427b9c2a3b6c7968f3106da0adc79382691e4101fe01183a1002a0e6c09f82a90e820224012808b104201fc47f827b1c1638440bb87ff04a6205411f8e1280ff0e841cd807f034e221442481a70046005409f82a901120094406812504a6234411f8e7f036a37da03fc023002a04fc410829505260a5c3a088d70046005409f8821011e022403f808b11fe20242be858104f638747058e111936017c0e38177102220143ff81f70256121c2b9880c890f121c244912484f70ab415881b91e2a09ec78748ff8112022c6f982ad056239d413d8e7091b30f2c1f248d791ae15ec30088ac919b02240468e35036e3a9a45ec7d30e6e41da44cc08f0112142c2664821811a208444c81b5036e3a0244cc821011202346fd81b31c41225605f80bd011e19ec1f58004911f17fc45548798a2e14ca2b9c08f011615e42b9484590f2223c1ff8e66901321143ff812f1011211609381251089223e72e8df1036a397a43cce63074e397240dc66b21411f9e43c881b034e23644478579117a1f9c19c808f011604bc1a7873b0e0a43142ba88cc911f206c0d388d9110b023c0458570910714cc43ec34f10eb1c443c848678112023416945738a3e15ca40dc86710ea02240118015011a022c1d0839b103604fc42d81251be639c41588e7290eb02240118015011a022c1d0827b0736206c09f885b024a37cc73a82ad1ce5219e41a8089011a219c41a83b30112023413d82d28fcf0e6c42d47418e8221e43f3866912051f9e3f38741017a008c0b98879067223fc44288d890cf0c7416847e78e821f9c43c83bb11291f9e3a087e690bf0ecc66f47e781120234483832b0bf620d41d982d28e8302f401188830fce0ee40b5874106561a3c34380f903161052410c089011a022c70a8f13037239ca3a0cce5017a008c0b987e7077202cc43e88ff0b2a1d0410b8867034e217c1dd888f0bf6208242fc08d0116207c42f887503f20a5c789487d913221f41e0885e91330eec1e5889899cb0224441868f011a338619082d299bf02240468cde8e870ce432f874291af069c46b48ff811e022c2ba482f91fe17ec41747e791061f9c670814b19f933863478089011a33d440f8cdf863a0b4a3f3c8830fce217c3478089011a33d440f82d305aa0c1411d83f10eb61cdc83b824b10791f9e05e80bf07c2008c0b581730166023c0448ce90e821f9c10b8cdf030e33840458f3c99bf02240458ce519cd1d0666f874099d3197c19c8885829633e2441c0bd004605cc442814b19d633fc432833911060ee467d4883910634146748cf69a0b022404683a71c7606dc75848838112220c677cec7036e3942672cce51d0e06dc712488381163d123a0c8650cbe0ce40a580bf017a02241f08883077633bc1b88ce507561d243a04d03841a16fa673cce71e3133fe0118ceb0112022c67f843519b533a6011843519d13406356860e8d971b2c1b84cff99d6069c67bc089011633dc73e4cfd867233ee32f83710cee1b2e36587dc99f3069c3a1c3ab0e861d2a626c655189933de78f81b91c3d33ae05e802302d6061c2078cea99eb17fc4364cdf881e008c05e816b030e219466f888299e316242b34885811e022c292857290cf22141dd886699df197c19c83bb215d31e61d98c7899db1a3c20c4ceb8112022c7a18e4b036a3dda674c0890116336a673ce7903723862672c1b3036a3802671c1b71c5515d6292857499bf022466f83bb19c339040da8f6c99bf022c1dd8f3c99bb19b43074cdb9d8a3d0c0db8e4a99b3059466bc51d0ab50af639b82bd06a5335611a82370ca1334e2c28cd18f321eac2d74ccf810a0b6c12e4ccd80c2087c35a4ccb8206324a663c49f23d233162bd84548483087c1204cc18cc21a6a65fc1dd019d32f67fb847d200d32de2798472996b08a41504cb3809201f23f2c7e50fa132be35585ba9953019c6544cad981240e2655ceb10bea3b623eac7d50acd32a60358558994f13cc3104ca585ba0b8475246e98dd21c9a651c2f307c11e963d286dc99433ea47de80dd09c2324a64fc08d05f2033a64ec0dd00e1326e07f81031be5325e3ad83f29927017c8b34c8f80ae00ba645c6ab0c410c8e19183b301360b4a20ec41f083a3f8a643c1c722da0562640d08f0eb931fe1e590dc98fb40f434c4c7b8b5e1c343f64c79863a106263ac24b06bd31ce09d839d06c131c62be869098db15f429f44558a4a15ba0a4c10b0355050e0a4801702851136226801b08a931ae2bc851f0a81319e28f854498cb0e741b34c6382ca3186338856098bf19c41c34c5d8656038a62dc51d0a85315e2c685ae98ab1acc2dd4c538afa313e28e8540989b0ec43484c4b867e0d8a624c3b106c1311e3a5908f035931163388165070d310e33881650ab51e6e28b90b90f353106358910c987f1ac43484c3d8f561eb40d8830b0a6618ac33b4c3b8c5a19da61cc51f0ad9)))) (q (q (ReplayFast.packedGroup 6 0xdc15b87a50ea51e06019878093e340341448fea921b074c8e247e58fca42f2480c191003a004c1ad813e91e70084009853d11d715fc22748e780ca3752472c0b500260282470c2dd043e0adc1bb809508b61b746bc81fa916700ec1bb48978a160532418c65f0ff346c485247018042004c32984528bc33dd423d8f70829b1eb40a687010ff211ec472806908ba178445f8fb91a2e18744758fbd0c0a239a3fcc7010f5a053403480651b8e23942f0c8e908ba17842ef88bf0ce6345c3e88c7d11d51c060a6806511661c0468d87f91bbd1c060a688e90f5a11e445987010cf1176e23c847b00d23ebc2ed85a28ff310fc47047ad80d640923bbc06b00d23eca380c7d3036214e2371c4c30141188e23d8ed48bb7177c47244618ce61afc3e8414d8b52053212ec01d002605020a6c46119ed041e38087da820b0b7402d91dd04ba339c35c91050bc2176c082810704b21afc0a687d10ce62062230cd051a7611822eec06900ce3ea47f08fed1df63e4425b84e505d63f9c043876485d30ba48e245d985123fa2230c7ad08f21b8c69e8d050042004c480845d08c2232c2d184531a2e33e448686570eee1a622d1d01d0c3a4082230c4e50c061fe423c85a3018e02d4034845d0bbe17642ee8d251f723ebc28886230c4e130425b86911f523edc1ad82e110b2118440c87ed19f911860348fa901ba019c779805b02ea06447b081c7190e3284199810708c20d3a3d6cd3d0dc6341406180b500d6408c30e8627204e3f9469d87ad1a623df23d6c06b00d23ecc06e82eb00ce3c1406280c302f6071c3ab8819238a0da41d083e120251e3e1cf81468eff06443f647218e6e0d4a371cd3d1a0a1b8c390472b8b02313a390c72b1a7623cc2d687ad0e42175423f472b80d634da371cd050b4611e437185f51da91b8e01080130ca6114c64a45f5818e02d4288861d0efe01a474e8ecd0bbe0bac27284a7018a007c3958ec908421b8c2fa82a71d591cae0348e9d0c4e3ad406e8ecd05d6129c062801f097212ec13a8e0301021cac1508ead055a27c432287528eff129c31384b70986130413a88311da2031400f808709ba1cac150877f0fda05d475d8e0719561e3c758472b818602d400e82a9076606ac10b872b1d0637f40da8e748e57019c02d80dd05ba4604186872b0db61d4c6fa81c71be120c606180b500d2019c02d801d1d3639847508df901ba329426e803310620aa41d983770356085c0e681c71e2120c60348ea51d42031400f82a11d320ab42fa88308eff019c02d877f1cde3af47478ed31c12037416e817b038e021c26e803322911dfe033806500b6139463488971d1639ac75c8e0502f6071c04080330efd31a62ef82eb09ca0314033805b003e021c21086e30bea0a847318dfb1d4e3a0401980d302f6071c3bfc07118d21dfa69ecd05018e031405a806b00d2007c7d68ffd200e11e4288861d1fee129c80784b709ca0bac2ef900508421b8c2fa82a71f8934ee84486789a7311e47fa4d3785063a5269acd351e3606dc7134d35837206cc70d4d3398d6114a698c191042534be35486909a5b008400984509a5705ec7364d2980d6019c77581791d11349e32c86989a4701940358de284330ffc10c4d21921619e268fc3c12199332e0e68cca9117030c4454d1b8042004c2294d19851218a268bc66d19f1168e03285a29a2b1cdc1a647fb8ff619e2689cd0b1b9d344639c81ac9a1f15ec626414d829e05348924d0b88f611f47f84d0988f63ffa683c1290a71341603580651bda11ec8124d0180d6019c23d8f0502f63df267fc06b00ca37bc2ef8de299fb01a403380651b8e3bcc0bd8f6099f301ac033851d0ab933de0328dec99eb05dc6d94ceb99d605ec0be8e6499d73a140bc8ee899d319f406380b5214614423f6c0c3016a084a3bbc7770fd9210e38b87ee8ffb210c3fe47098cce1c242a84ce785ba0b22672c1cd039e42ba66fc64b0c9e08e23dfc21f0f0b0bac0fd477d8f7e1e12222c4d50952124422287678ece1df264fc4f320cd1e8635487a099370bf48f84c898cde18da3bfc2e101ae466a371c4930c221b8c3bf415b839a040c0ad4ac980be075412e490381d2027a47fc527086710cc32848df830605b212fc2e304bd21ee2bd849910f5235e6048678919b13c4219849e8e9b1aac2dd851d1592155a385c70b0e99226644c8125025e258a44cc927024e295a44ac06700ca08340cc47fd900e04bc3fe4843824e0494421470b8e16159a3cbc5670f2e06f2447c51d10cb19c432848458d6641aa41ec6710ab520d6315862d110520ce33783d71a0120b628f856f0fc631aa414c1dd193d209e338855690470d0c09a836490430f1c1f9481f80fe0224046831d103b092c168481584960d9a03fc07f106a17fc47b481187620d7a406c2b71c6d20262bf8898900b083420c4303811e0224013801506051ffe36087050a610a4e300888e80ff01fc2fd85ff11e101fe03f881f0ffe209c19c865f052520067428e77036a37fa2f7c57711090a4e047808d0cee1f4c149882310021c1c41985ef0be23f0a400c08f0116144c28b88df10511ffe03f85731052022c0d38f428ff71f4c39b81ac8fcf0a4c411407f8fce01fc42f881f073620741d087fb09130ce40928487869e1c443ee90388607114c2674295825e432a149c5fd1059) (ReplayFast.packedGroup 6 0x7e0358ffd00d60a247f280c500de348c06e86e302f2007c3bb82dd07a21b5c8b083108043008400984b7208a31ac227401f8dc605e406e803500d61ddc1e886cf0da2455436d82831ca60084009801f094e114200fc06b003e02542d582a9055a036c3538f888dc701ac0338f04898b02d400986e282a707540a940db80d6019c7778f9501fe2172062c0db1a4601bc03580c5098913fe106839b0ff903160358d85051203141ff840700d6019427f80c3016a16e4109817511a60374035806900ce3c147d990130d770b7448640c5851201ac06280c300d2019c4698f051f6605e407f83d10d9e455442e90130bba3d443e386ba898b406c23e90228853030c05a842881b701ac06d8f71098a0a247b4474f83a60ba2262c06f00d6030c00e876500de348c06d806b023a34a40348f5f07a21b5c8b082dd01ba0c4605a80130e9d036e188806f018601ac00e81b301b606ac7a740db803a030c0378d2308fa06ac0d9817d01b601ac05a806900ce016c0098d351e523cfc7708f490142071c25e8f4d0512021c26a8f3907a20b748794311818601ac033801d0622071c0e281ab1dc10c4603780c7018602d4035801d0eae144418884c50f1e1dfc2bd903f1a691e3e03581b918dd131606380b50a2201ac2628d850eff01ac03284ff04e9107626282748623031c05a87570a22129c691806f02fa01ac034841d0c4e0c447d58fa705061e92188c62702fa036c01a80c5018601ac033805b00e21b3c36b915522c206e47068e3d06221d8416e830f06d21e9c727441d818e02d43ab85111a4601bc0be80db006a004c26184bb00e21b3c36b91610f7202d4009841d0642027a20ec0db006a01ac034805b0c3a10743bf8fb11f6a0b844bc477f81b602d400982dd0e9f1d3c186441d80d63f8c043806b00d2019c7d38ef91fbe3e3c07f841d19991d5e691806f018601ac00e87570ecb06ac69a475782fa01ac05a80130142130c80d80b500260284261857f023a019c03281990a8e201c21f8812871b19c41c646238ab2202a2facca911951776061801d0355176601080130afa23aa083c673020e12022dec5810a3a15122d5c2b70129116635785c087f3167c1f4c6e70ded097610f8258844f0a5c81a414d8f221c441a941059b5a3b0423d8ec280df01bc462810480df01bc010801d002605342bf857d089e089c0a3839f02810536082806f018e02d428884c1029a089e03580651b623b3c23c8eca829b01bc08280c7016a1444343868b0d1e33a444584c50b02130427b814d1952019c032801d00261dfc12e8147073a089c1f4854f1b6e11e478143e9917e22bc465887f187a07e42da422780d63df472981b51ea10416037814d00d6007400988e70c4604143bf82271a46408c7be847d1a0216ac80d880f0a7a1e3a113c1050efe32a403480670f5a11ec7dc8f091f0205ec00085d8820b007400985c30afa089a037c14d195201a4033806511e60fe4473862300de348c2718dcb1bd636dc6e380e505ba153c3fa828315923714882821f04b20da41b68ddb020a08661f485ba820b030c05a87ad03220862037c8e700de01ac3bb806720463f9478284d905ba0a0c7cc81050efe3df42d587f70ec9041606180b50b7616f435987c880df239c654806900ce138c23d8fb91e123fa414181d50a9e03740008fa10fea05d4037821f19ce116408243f991e605340338ca5000623141fc85dd08f21c043ab85f51cd91d5e0a685dd11e6329400188c507f211e43ab87011952030c05a88e11d7600040ba817b190e084474648e188f21c0400185f48eaf1c0403485f51d4517760a688f3194a23141fc800300d601a42ee8e9f1a3a17d22eec14d11e6329446283f9000601ac03385dd196217d473445dd829a23cc65288c507f2000c03585dd1d6e35242facca104e917760a688f3194a23141fc800300d617740bd8ecf1b0a3df465085b88bbb0b7465280dd029a075447988c507f226b48e28369000601ac7678d852026328434883e9818a030c35986ab07d10fe600180c5018601ac03480670bba3b3c7f28d851e0a3ecc06e82dd04ea07544808f7d02f61d5c8e2836907f2404a2eec61d018e02d42888003003a004c23c870104ea17d4480835b0bba336465588e099b3138c654806900ce3bcc7de8f610a9e0a0c17087f50eca3e12470c0dd08f2129c654806700b600047768f0303960a0c2618ef11c1e00dc470400189c6016c0ea854f0fea00022eec4791ed60a0c2ee400181ba0b7438f8c930d9e00040384cab82ea04fa462c14d0c3a32a4035806900ce3ff477e8fad201e153c2ef88c4994b0534654806b00ce01946f18db70a9e01940348dc70c3a33fc4624ca18d1224042df4c878d661a4420385be8c4701ac64386231d9d321e0328db091e70a2431388e780d6239c7fe889788f6401a3d6cca900ce01946e08deb1b6e16ac2a788be829b3b5c0a68cf70f5a11ec23c88f3112e189c144900698fb0a247fb48f391e6407a44bccf70f5a11ec76b814d0d5e31f444b90071202171244bced7029a33dc3d68c7d08f20314061806900ce321c44b8f7b1fee3c0c7d788c101b605ec0e3875705ba47141b4901107f30fe41f04c879202403244bc8971a5931f623c87010d5e31f2380c7011af531f6001869098d319c466c47a581ba01ac0348f831c62)) (q (ReplayFast.packedGroup 6 0x1d963b287ea91a707dc07e48cb83660fca3c7c6770fa61cdc0d8878e918b470c33c47398e724292460c8ff23d122fe0fc81c091730c8431448af8e421f4a44ac5290ca1224e2fb8a3a911f015c229487f90fe306a445c5890fc921fe2c48c0c81f70a1407d48778bee2a5a3aec75d07ed204e28a881290c732f46ea485d8bee2c22429c5f71645211e28384f10169203e28a880e90771aa4350482d8b9a1afa40cc43f2109205e18e82d6902704bc407c65d21bd1d764e6875c890f0ccc0978486901707e4656480783b2033a3fec32501691fde3a490348feb0f043dd47f383e624fa3f8c9890bee263a0a6c14d0a711fb60fc81ba8f932c242fb8b0a8f8f02e405b82a7005206aa3dcc1d9042d1eb618f82d68f4f2f0c2fb8bc48f4b1d943a5478fa17e14ca3c2c2df04b51dfe32c865f14391dde2fb8a288ecb0c2c85e47618cca31fa222c41f08891d5e2928c428ea70394187407781ba01da26ec65d09b916ae01d85aa8e9b15f4416471b8ca6223a120c03704811c0635585be8dc703843b046d18d6231e2364c1db11bd1b0e336874c8d6b078c64d46a7876231ca333c3c72169191607680a08c47034c3a946138cfa06bc01590fd019647a40f08004853f0bdc14f45f58106021455445dda1220d3a2edc6c92075176609490c48b67193c1c445a383ce16ca298c0ed0149097e111825e89ff014c0a344dd8a2a154a262ccef1e89101e2038ce31e3d123e2be85408813199c32e86631859086651d812f169d0116073804483f715dc06dc51f0add031e32c84088187108c35140b58d6218a201ac035193901be361871480cb014404f405b809601f2010c213108a084200fc5c908c1004e2ef87848003031c05a806900ce01bc00f80db000207ec01a847908f63bcc7818f09098a0a247078efb01a6004c288861d094e3c342ef82831de216ac32287be8027019c000801f00de036c785806703f611e4781847b1e121314707801303723bb2009c1fb00ce11e478185d9197201942478c87018602d4108806700d207ec77984791e060a0c778821f195211ec78482891df60b742628e0f01a604740108f0708421374043803500b605d41e886cf0e3e004c0e88c6b11163b920fdc06700ca36da091c6dd0e1e090a009c05b226207ec22e82190fea1ad41cf81230025116e2c085448853145c2984409a1b61a621ffc71504b1071e0e380e119250866457845d1171004e423845d10a5000603780ff01b6007c034801308f605e40008fb905123fa41e886cf22aa0314816400180de004c0bc801f01fe047403380650002066410c83fe880f06e40d98e1e87ff007c23c806f023a407c01084c5081108662a782188003007c009806f02f203fc08e8ca90002008426283ff1016153c2044001995201bc0098179003e11e40348faf203e31f400088c087ff01bc08e83ff112a32a40f385a9003e004c0bc80ff0042131420481d509c6153c062840710fe1bdc37386790b4a1f7438b840b87820fca204c01f00de00d406d80691f76396481489f1010210841e886cf199a0a0c7d144078a9e232a1ffc01f08120ffc2a785f487ff007c20488e9002601bc0bc847b01fe036c08e806900ce019440c819903ce16cc3d98717080e0ffc7dc83a111260a247f483d10d9e455442e83f287ff11e43808003018e02d4288827500d210a426083ff072e3ebc808836d10ed101e06180b5080d102600f801308f21c0403781790006036c08e80c7018602d4033806508161444204880f0bb606642608275080f101c10b4409881601bc0098179003e11ec23c80ff00d2189c20488c11f5e168c1e882dd09ca177c36791550e36031442e87e50c25102600f80130cf21f6c38680c7016a102c288806f08f6047426284c11a36313c204854f1cb206e42d9444f83ce16d2205cca9003e004c23d84090a9e40b2204c06f002605e400f847b023a019c03288bf101619e40cc87db03ce086e38685b4843301ac0338622802701bc00f811d00ce019420580130332086422d88168433102c032806f023a019c00981990fe2370406d801f038e01a40328dc701fe0a246e582dd01c2324c2a78cf68027102c06d801f00de01940098deb08ee135c6ef84090432113c10d80ff00ca016c8b18081010e36ac6f384bd11c9086e03281cd0bba36ea10cc065003e004c6f584771bbe086c2ec80691b8e0da41b682191bb5086e06d801f002601bc07f840b00ca37ac26b821b20a1102603480651b8e0b74204444f80ca0394204c2891b95086e03480651b8e016c20483ff1b96376c16e80e506da074c8b187f1072e1fca009c40b00ca31440348dc70b32036c00f806f018e02d4009851104361ac41ff84071bb61fb4348836d072e0e742c08863025e20ea10dc0b500de007c205821b002703fc06180b500ca007400985a91bda0754271854f018a1bdc373859f0ac640fc6dd81b70aca36ac6f384bb0141102e03280db003e01bc06180b502ea05dc6e0840b1bbe11dc6f58211023a1fb42db854709fd102e032806f02ee37040ba80c3016a084c03780db00ca05dc6e08c510b321764227840b080e1a42227c06500de05d40bb8dc1018602d410840db80de019406d844f02f23752227c0671df90c468b5815481b7019c77e8065003e01bc08e8067033a32a4806854f101503160ea854f02a9) (q (ReplayFast.packedGroup 6 0x332a751c57d0b8921f635585770b8117662ec833510f93a8602a9083028131d61da8c749d3f14640d385669d3b04bc0d64e9b876a1a4274cc1731d2f0d0c1b04e9581ee46da747d0d11d1742440d64e89841e39da743c11d091d3a0e355867b0d213a0619a8125219530d630a8c3485e70bcc6504e7f8c2e1a8224cc4990ad939ee355867b18e139e628b81270a6642748684e7787b60f640674c819902102a0bccec51baa05e477e4e658b1242d2174cdbb1e8a3cac1748ee49c5b022404784ce9b7f1d8c3d784c89b5b059c2ad48959c6a225267ac15d071133ae0b28c5f9886193c62f411b8c82190c08d4be797ce38b45ff4b379cca2cda5f9c6711b7d10262048bf2895738e4314431585aa0b5c18a82a6891b33ac6de8cf51b5902ae25580ab091939d627b9030901b3efc4068f8690cb3f147ed82ad1c9514461dd8a1c894b14944324229816e1442055d10101560ab425241df84520a92088c1df022205aa739c1e1207d34ae0bb8e8d1a5636c2738c0ff02a905de0bb8db702fa3bb20bbc17702f23702737cf7b1d9606cc7a54e6b85f20a9a734ce411345399e8f780049c7b0e241c281e302d90fbe79d83ef1e3d281e71e8a069ccb0eec5754e63867e2192730cded1faa3fac03b8fba8bc317846de419982be066272fccf909411b2e32c86cb21792a6e1e08a9a9cbb108c71d4e51871204543284e4f817202dc1f34e41852e2a3271ec297185d225633888949c770d041a1802e9c6b0d1471a40a380a2028a71cc0b90176186271ac347005d1d163a2800495370f2c54d4e3189f616d2716c58d17bd1e5617580df0f2938ae3388529068e19424bac67121a925be0b2838292db25b44ba859712dd25ce4be858512e531860b48c60821b043408786509c5307741f34e27917a42f2712c45d1ffd2fce32d8bf2951719d485e8a8a9c4309841c44e1d884611c26f9c4f11be5386e1cd8c409c331acc6264e1382a23bf2708cdfb06bd38361e383f09c0b110c7024e0b84da0e22704c8430d35381621f8b469c07079c4854e018bfa291a4eac5fd13a937fe22485449bfb1ac48ec47658eca0cea6fdc247049e00ba6fcc3a1188136d63388db49bef17ec5954df593f617ec6124a038bfe17dc50144618cbe11826a3c5ff0bee27a2360c5ff1a8d19ae33583330d811f561bd86d30b3d1a7633185190b2e1f5434e4df3811e439a6f8c33302520d3a6f7c3330cd61cc263dcc7b0d3937a621f8b8c81631624058496d8b1216344b64de5887e10a26f0d0b3190332041a74ddd884e11426e8c5850b5d373e216822c90fb04a443e4511819614426e4c2fb1b871ab43504dbf8a4e19425aec66116b920b63c4865b105936d61cc90d49b67180c05a438d82ca0e32678c51719e136be199865f06dd36a6207904c9517196c5454ae58cb2197c32d8ae4935b147464e44ef89de12844d685609b4b0ee43074c7f98fe133a698c425093d34a66988d289b3f144c3188d9e9b4716340634d9fa18215126cdc12506a536662c690d89b2b10942514d938cb2197c5744c9399260d4a6c8cadd1b1b17f45584d8b83f216ba6c4c9ab04f624626c3c1f3037526de2ff89b686330c641474c738b1231ca5f3c5970b122f9a6c1c4fb0b5936060fc875c9aff165c5f145dd866604942ee81be9afb15e428f853f18d610946bbc05508a135d628f85790a7d2eae32c865b175535ce2e68d4e9adf04746354d6d8bf22ab26b5c05700a61512363c6c70ce935a630183050c51359e84490bc9abf27a42ff8c028d331814330869888c30ccc2304d5d8bee17ec4f24d5b82521e3a39cc1f90e7135662fe8a809aaf17dc2fd89fc9aab049c4974c018afe30026a9c58d0d31353e22e86770fb21bc42f14d438bee350a6a6c3330cd21afa6a5c5ff134135266a48d4b0bfe2f2a6a5c5fb1a93275c6a3c5f713b1351611f8ca5994a40e26a1c5fb1369350604881c09a7f0cac05a4d3d8a16170269dc5f70bf627ea196cd3b134217fc54041e5865a079269dc5f70bf6267a69bc4f71a6b180c31440a7809e029a219c333069910c621884329a6317e42fd89d29a5b079c22c4ba589e2033a4e7c9cf174a17fc2fe89d0974b27e43008ba49a53280c3008bac939f17e42fb85fb139d348e097878e9a3b013c0504d1b971217f45e54d058bf2341268bc4e7230134162fb8b86906b0c14167478f906a1e3a39cc3c70e7134062fc85f7173d338e6718b2a99ff17e42fb8ba699fb17e42fb8b04915f04bc41a88ae99f313a4278862899ef04bc3fc4cef8cde183a674ca4b0bf22a02673d0bf0a6d338e2fe8b0699b317f45d64cbd8bf22e9a65cccb1150217f45264cb18bf217dc5254cab8bee305a652c333238532861808628993b19ec3368650993707e40f8897e902f0ecc40b48af915e19da649d0c90cf131fe8f4850709a131f62d790870ce531ce2c68bd898df07e46684a3d83e22b22449c893147930f61ca8382985b07e45e1c3bb19592b261e38cac9153000445449f1834e06a24e6c1a7155126b6065816a92f307841f341458056006c0a2490192022f42486c527005d24062fb8bcc8ccb19941e3869a9173142c35788b891e7173432d846091d704bc47048e98afe239e3578c0091cb0f0485e9097083523860d690c921791fae27882fb0fd5237e307866f14311fae153802d23d1) (ReplayFast.packedGroup 6 0x116a632c3b118c93bae1d88ee900a63baa847c33f072604dc1b15089867e0e4c622508785220ea25fdc1f111ad2f6e344868f1f1d2eee19f839312e918ae32d86590c56302a566c3b504961de23f5c2d105ae1a3c3f584cc871f0ec419f8ee9071e473420848cb89a2133421291e88c57196c5fd865b0cbe2b3432e8bdb10662c6c2ca83b90d862eec316862b0cf21f4c3ee874903621c5c1d588cb0a65420e015801b027d2e96093812514a5023e047806905fe2e921c3c6410c9e0e1a6f1d01d08fa378a4b9c6ab0f5225cc067417b82f63dda83fc12f219e14e283cc67d0af63a6e32a8e9aa0eb19ec8df83e682a30f2c19c81510d950946128813d06c941ce41c84cea0e313640eb871e997f0c0465f493192620f2c49c446f8aca11ba835c3b11dd5135601c84d480eb11ec03a44d588fa1352370c21f006e01d412186e10dad119626b847708c941861cc80e2a0b70bf41325059a3d2127c2bd856ea0a31b3c87c42ab88ee0aaa827ccd5054d34c6170830e991f15f42a2417383c605ca623c42d20cd1db61808c9f09e6009c06746e983920b7c38f40df884e323a03ac0df00e91846173829d0dd218420b0c161070d140e25b8d3089b7311c75e430d81ca136c281876d0619412e3d080cea03b412c6ef847b2039412e23b84791bd541161af90c300a60502528c5fd14a1244e48989170c0225624eac5ff13a9410e5878e791641244e2ff85fd122540ce819890e9f4b0c847d250338bfe2262400c1b7100140b61e08b2ca04f0f045844b3795c20eec597494587820f2c54b493992620eec4a24931926224e254dca9b166d409681c8ae0a04317242f349159aaa25aa487c90f024a049c4cd490f922a04bc4874ff182d220f27f6c6a919b91df60db8e8489ab037c3be84d49d2b3a546cb4fe380aa051a26ac4a909a90b567e182d48b6f16dc3ba4931878224c26aac12f1aa903ce07987ca9fbf17f45a44b5d8cc62d724ddc5ff0bfa26ea7eccb490bfa2df27e9cc4d0285269e2ff89a69fa307e486848f18bfa17e44784fcd8a2e049c2994407a072425c81a41b5880e06d27e4c023002a04fa7e1c015004a3f0a421c6b11899199e42186669f870c841294fbd811e02242664fb58112023434482d484d309a41684e9385620ab47494c81866a32027d8c0bf017a01fc1f04faf8c9e190c2ab4fab86420b427d4c3b315290d26016802b069114ae295856c9f4f0b5407580a09f4b0ed412582ce9c130f04704840a9f470cdc08f834e9f3f0f04766840a9f3b46b43114f9b81de32ca7cac85f00fd3a5623d8d849a2b1ed468a862f0bad089610f82250699261634585950ef632bc3808301130a3a527c8c4c311b9074e0e98e7080e7037c0394f8f840a16fa7c5c28905160672399c98500ce18d431c8733019d25ce2878972930b18d431c81db0ab5019e31a863900ce01ac2ae4973841617124b6c96d12e6261214bc297075d3e261cd8dfc8fef1fdc3ad4835877640d41f8829110693e1e1ef816c9f0b194c1c2838903c6394438d816c9f071ab41d983d715291f1600c87c49eff03bc1094f75823a313a44ac895005d0dee02e80dd05b60dea79ccf3921f13da628e8c629d67194c33e8eb29a4f162469347678d1e0b4a223c41f09261d9c2234f659cce109400244678a3a313c29f805508cd3d7e629857d1e9f015429f472f87960ce41d441b79e9e06dc3974f5b856e035c8394f518216043c2b7477987221de23e1c50b0f853d3e0dc872e9e9719541b086830ca13d2617d82a69e8f13ac2394e8d8d5a39dc30748439086208270bc5bb01ee16fa0dace071cfa06d4746472f9c4606cc70b41b7836e3c5a091c03b056e048c2d546df8dc21b7a362c6c50e5d05ee6ea817b1df93d06014813e82ab040c0aa4f3f821a04fa79ec39518b93ce68bd830888cf04242334d3189d234c2799c6b31d453cb600b8f2c9e630ce41d54e15810a020c70a4f2d80561142795c02d00560d242134f2983ce1acc793c57d0b7d3c9602390749e4305c40b780b7002e01f268bc2db1a2d3c7627384db0b590dce02f806106e53c6e1d9831d059d3c663b4828e9e2b0ecc789c3a11bf93c462bb856e9e1f061c786c10902dd3c262bc84549e0b05940cf4f0381ba1e7403a45db8bb6421226ac4d50a013c0671d802f02620d8277cc64f0c86156a77ac68f0a813bce10183d501c53ba61d88ee89de308ec83b4eef8c061ff2775c38f21853ba61c787789dcf0ecc19286b108293b8e19c89e707761bec3b783aa9a1f19f4687473389d6155a35ec1d9011603dc8b7401d83b206ac00e89088087107c02186bc8977039418685010dca1cca17bc08d05ee033a202c40507f61a4224ec0ed09d212ec050801b09393b36766875a81b715e406d4ee1835a21d48624edf8d52183a3c0c0d30f013b6e421840a9db30eec75e4ed381ca0fda767c2570bc93b363a48ebc9d9313dc69f4ec3834e4592760c12f21493af619a83aa9d77160429f4eb99216434a75bc12f0a713ad6326863f07111afe19a86be913f000444f4eb38af21a42758c6a919113abe19c83bb06dd3ab614882ce9d57028416b4ea5876a0cfc1c983608ea70b843a94e1b8762386a2d5c0d70b5533962bb84548d93042436446c38afa1b0a14cc05f22c507160e28ce4800f0a64003407388fa00e40394ccb8106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16822cdc97d034e3d1449c871b0b3625aa49dc51d18d922ce0d3812511233a2c0dd45119aa60ed41d9868f0d061a2401085bf05e2079c0ed81dd19ba3be482e8a3114e624bc73c81a714be3d1438d851085e3385c17848038a3a4134636459b9aaa07a22b5c60f195e2a1c380456790f2069c3c487050ede1f6c61d83aa83d3433c43c41d983b22c7c586892d1122250c0d385171f9a39e43c4879103d207bc84c876f0e061c442b485671d7a2f7487c84df079a12c445941d98cb23a0449e88031276069c28b812f0a661e243c8903d21321dbc38187110ad2159c2b58ebd21a22f7487c859b079a12c401d80d506ed0086347868d0d061a2470b85bf03b20082496c92d024e049452e492d92d204bc496438d84620e327c1c30505a13d7e1dd8f309e4b07e4205486190c2424c0d54ef38bda0a724a6c94b0bee253275cc5f716a1259e4b185f712cd398e2fb8bae9ca3348c5c647a58f4a340a70aca7503f228a2038ce8b00e1214e4298b249a97079c64044558a4a352c22a4dff854e0b424d0c7c705a126064d08b2503e22602466c8cd0ad937260d9840a86a321d41a84da983c221826bcc43b09f616d48568eb6966f348c5e74945928a2cda6acc7ed157e340a6a9c5250d1e11542b688710ec615626a5c66d10e2156a689c1a30add340e1e08ebc8c77190c31d86490c9e413a08bc117035d30e61e5833a958f197c32c8ac6980304cc09c802e97fb17dc5ec4a8f97f217dc5fe4a8d8afa3562543c0f71b5128b60eb8a2c8cc31984884498583fa237a295c6631aa5019e03389848937126c295437b8cb64082042c08506f52a063598d0289af1ac485c42ab89ae0aaa128c3b504a129e62c08dfe815744bc0554a6f830a3c9217bc3951f0501a603482f694cb0e5c7794a5b8af230e2526c66d0f4102060408e148f7f14747af477181da3e423aac3471ca11cb632e8d4e803f196c00f471d87b2372238ac6551cc5129633e84a48813196420446e596ae2db42c68b648d9f11b406184cc89cb03a446e446580a642ea186c13f028601546ba4155839a0552164c20301c507b616481ed1c950b2610f801322621b3c175803b00ea37547ad828b1fb507b610f80130e3a1dc42ef84651fee07b425e900483db087c009871d0ee2177c2328ff700a229346bc872d0dca1c5417584e500c6108488187551baa3f6c073876901ca1d4c18687bf059207b47bb4a4d8bbe23b225ec051084a12f422847bfa0ca06247628efd007e03fc35c47558bbe1efc38e87710eaa0a2c6ea4a2d85da47f22d9c6410b65095e80e8257203528666898ffa934307cc0fc89409257261c2ff8918921704ec62748df8816215e83790bc8353300453c892b14ca06a4547858d121506a65468857035228b446b86a9035228b41dc83bb11bd24ae42b8a8d035228b4886892b1fda2a3a495c1a9145a0f040d48a2d151a215c46b490b951a215c6008a79121642f242bc1a9145a30040fc8a7890ab05740cb481b8776206a0d4ca81180229e454681a914ca2154547858d2236352a42aca8d150e434c3e985c9106628640d48a650cba352c88b90ec835306a433687a1151a1ac442a88571066183c7468a19150e0ee486985ff06721f4c4d085fd0e9229341d48291064506a60d483a11256079c3688d4a925706a41d08a8d151e19646008a7910aa215c3398a870bfa17fc3ed8eb9149a268438685891e2a1b442da8a6f041213dc43d8cbf0ff906a65468a8f180229e40d486b1125607cc54385fd0bfe3ae452689a10b120ecc5378eb30af6296c0a18691024e326288bc6b10a2a445a88dca8f180229e432c911b07723b9c701ce030ce5446e3f28a8ea233242c81d511794b6146485c8a6e9a5f19ec697466783f2199a2d1c7fd1dce13dc2d1481b8672206a889c57f1d05443e0f8840aa21b0ee446b4cef877233ba850c3bb1e6206cc6564da989da32fa6accc6918a61474651cda918d920ee69e850b0d5e08141058c350c4220ec314866f194530063578d5918022932811c127101d340e2be8d029bc7194c85041a98cfa06a40d38a6e9a7b1abc54ac57f1a7911a62e485e284af378c81140c587661ac454a4071825e06ea006c0d3006601c43679155224e020402e81d509c603142a79149001a056412b8468936f17dc4db51098b9a18142f25107825e2c3a3efc7df0ae13e1e33783851f0e0e2287fc085228536a62dd8da90b7d43ee1a4842ca1f30cd41a850f7a0b60a3a87ac1a703e20eec8688abf1e61271e2fb89c6a1e70f5c1c750f187723cc2877c20921cd421e1dc9086a1db0ce438350eb8ba61c1a874c3c10675439e1948418a1c3420c2e7908d003204fa2c8c4f90b22359a86ece771fd9435e32d91b2a19b433472ec7e90e921e6486b406b80d6397286dc56d035d0ab604882ad1019296600c802902811f3605c87cc946b28ec5198443146925964b28127025e24a24b2c965024a296286ac0e901493c3e02883788d6f1adc307460d9e1e183466e50c987760f2c57d50c780ba0b748a450c1816602f410b497584c225d2486c10f121925be1cc826307a625ba85fc5fd0bf2309a85cc3b31d6519160268644a07f042c0ec903ea16b03a4858c04d014142be216847099a316246688566a14f1abc82050a18d5e31c25ccc5fd0bee2e6284ec3bb212307c4656445b8896) (ReplayFast.packedGroup 6 0xed416d83b3023200d410a83d102b63c7c0f981f9123900d60ab81e70069055e1898d5302320ed416d83b3023a0e647a18cdb034e0b1c5128fc5074e235a08cc1af023200ac18540359aa60c4c1cc811702ca05d416d80350a920fa415481b703660b1c1668edd1e5e3c8c07f8157007e08843e043e986260e646a98117076a0b6c1d98f1707d20ee40d388d714490fa678b811d1eda0e9c7b182c70ef9045e08b90fd03c231121e8ca55024e24920e9ca5f0782074c0344313840200846a983b505b60ecc01a8a13141a284450481f90a2e069c6688a1d05d319b4174430ba1fa032c8338c60861317e452542db825e08041d982db0f910bf63ad8da521650b6e09782da85d31a2416042db85d2354c347811d189e00d434481f911be0bf455a82db17810bf617481a703f20cd433c88c50fa61f7411d86fd0e921c5c4f383af07ee02440c842e98d1e047462780211aa60ba409781a7176d0ba609780210d1e047462782fd07721e9401a8ab7179219c417442fd9d7a1d2c179c30b0cf10ba6344860e85cb3b341f942db8ce20b066d288d684df19c4307425f91fa183a0ecc66d0d6d00d66a983b303b20ed401a812f144a069c28b83390cbe19dc3e9874921da0ebc2f881a8806b354c1d981d9076a1a3c344803484031a3c7ba4035823a00d46278b0a806b047432f86770fa61d242fb8035034e2c6201acf3123760ee46278cdd006907661dd9039195a1f4c3a481b31e61074e52a858914a507260d38f9e83870224168419585e60f9a039c2dd01ca1e74039419390ae0fca0c8c2911f0506368688a70830f355448a812514bd056e0d3804281ab00ac00d814681a738ac38d813f1c6a108c7b440878bee06a2042c1a700e304bc0384081834e145c3858f3080d3069c866405d870e0bf42d940218042017202fc12f03d10176344868f0b7500d65908a31161e441c0f440219aa600845ed90fd00ba3d0c01083991aa600845ed90fd00ba00d41658e1f02ea0ecc34487b11e8a017c78f81c901aa06d40c3819304de0ba202fc05d0042354c5ed90fd006a0b0479a8f4505ca0b2c0408e1f02ea15240c8818b032a3d5c73e8ee50ab223546dd81d300be0f44069916b00d23d5201acd5300422f6c87e805d006a0e647a140358042354c5ed90fd00ba3cec0ba85a90a920ecc34487b11e8a0b7c7a1803507de06440c581951eae156446a8e7d1dca36ec1e88e7100be03747aa916b010e01a626f919a806b152415482df02ea01a478f81910316065473e8ee51b7600d488881d280d307240e1405d80421a3c34485bf00ba01a40c58fdb0d12008434785bf00d2062c0b2840f03460b2c66d406980ba0084344868f1f1e385c0ad81750b5215241da855907a201a4189855909d632a406780150046051c7c540699fd63f9c0348efa80bb0084344868f1f1e32a42df8e170346056c0ba85a90a920ecc346868300ba063477c855920ba021427583d120523c1c41481d102aa3f3c37a86f7220a1b9c3d8836917e607641f382fd06023edc00582c32056097c30285a483b3327c3bd418d82ca1d04200877b07c5021665481750a9215642758829031a076478581d109be08043698085061107662a48175195215642758829031a354c1da81cd02aa1bdc3738201034e0764270902f150e005401188b11092051c0978ed683b305543778c5920c6073416d8ccb010a035c6f68e59008a1dc4253901f083e12420c6cfd51dee01a60e883e880bb008434786890b7e05d42d48d530a920ecc034849d058e07640e7805d031a0e9c7ea8ef707d3159426f83f902a90c266db81951df901762a4818b0312401416f81cf1baa017406e900d0106159426f87d483b3406480a8fc703a2159426f859f0f461b4c8b5808502aa376c82f8efe80d30084344868f0b7e05d42d4854900d240640e881d91dfe15640aa83d10dee405437382018aca137c2cf41d983163fba034c0210d121a3c7c785bf1c2e068c0ba854903b2035c0348ceb04020fa41848efc87d30b7c66584df2019080634480690d1e16fc0d182010613103c66d4269848a093401742018ab20f44802406981ae0b7c0e780210d121a3c7c785bf1c2e05d42d48549031606542ac84eb00d209a4100830907a310ac3d743099e0e379c3a78fb684d33c2c6f686bb1f7501a6182806904d10806041856509be1f54665805d1b6d076616f81750a9239647258191031606547038e0f1b56055406e906319961b5426f84e707a2395472d808f1c65070e07083090d8a08020adc0210d122a32010c02118a60ed43df813f02121a3c34488030b75010e5d28961025e248a010c3b50286056c6a9854907661a3c34686830d120aa401085bb0b7e0bc406581db03ba070c1f4808303b23bfc262805f0206055424e82c7059a1dc483190151f8e3e5c808822100850766341868d0766056c01086890d1e16fc17880cb03b60aa41da8d530386417477c85590d2607621f4d05d1df215643498f4503b324c45f9906683871a3c34485bf05e207740f3814303863d5c7a28e7d0d2a1a5c09281271c12288a0e1c68f0d1216fc17881dd0286069c5d28ec707820764512415b8b52354c2a483b507661a3c34186890a2200842dd85bf05e2079c0e181db03ba337477c905d0b3604944018143208639f47638e6d1dae0eec0d3815b07d2)) (q (ReplayFast.packedGroup 6 0x2d6c336860f077232b45668aa08dff138437dc5ff138d1bde47486cc8deb17dc0d48d2317051ade0f385c485d3244448f86b7025e0ba487c46efa1da10a62e884288b0f19bc8794447a1be19cc09687d303621e6421490b71372161c223401f866a007a366c6cd16821b562fb8b448da717dc5c146cd8bfa1b162fc8b788d772d4c7028b7a8d6f247c11f894a8d4f00042f782ab19151a760008e108d2b28cc0978b388a9f112475d403d8a9e00f22f9c10902d916c611d8e26829f053c0eb8cfa8b4b194c73d45a18af2319a2cdc6870c5115c61f984d901ca0b7c0eb91810c0203f22b5c3b51069000600088a30bee22a22b4cda51959159e1dc8c088a6f1abc74d45118afa16ea0b9c3a121dd01ae1d8813b073a430c40f813b18ca1a9c327854300ae01ac1ce83430c860ec4861817289c32de42fd89c4898b0be431d41739bfa0a140ce855702e512c60f68d28893b049c862449187be3fb2242c08b100d11be51a8a570876292a233c6850d1a106220fc02105ad0fd61fa8efa882f3adc09783508803069c34e43f9817a0f9a1facfe51fc23fac7f38fe91e7612a423743ef8cba2b1a1f4c57d0a8d0f4681b8544863f2fcc44a43139802150a17ec02105a50aae355856a853b143c314423184c20a3a10bc22305c60a720f6c3b51029074e14f9101070900f6155876b007906de6bf8c18831b16242c28b6282b322f4339414d8ca6105a099c37f20b5045e7498e0681a715dc2b840d1a01e3e4c8038ffd03da3eb2032c4cd00ca132203dca031be901c603d828e80d314642c28708806b0d1c1434021804200d46a98313031a01a43478071178e034408e81b681a32ffc0d38231035a2b6439d86f321a207c4634898280e32ffc0d38689025e3a7411887350e762b643b786f30ce2074a034cd53006a01c45b58d53006a01c40c68069025e0c4c0fc80d301a235e45cd40d38476053421f8c0481a301a4038818d025e0c4c0fc80351aa61a241908c05087e3adc3c881b10e061eac0e085b5012213dc0694071834e0634034831303f201c2034c31303f200d46a9818d00d22efc0d3838d1aa600d44b483b3062604cc1cc811702ca0da40c680210a921a241548f9f05ca3c5c76e8bd5077e0ef408c821702b2034418f915522fe3cda099c163157901a618980351aa60634347868905fa04cc03443ad8bfa2e6a099c335024a0e346f083bb15a101a60fc8069034e2b4462783bb023a3442034c51d03f2313c08e8d5904622bac49b866d026614fc0d780690aba103c78f42fd862600d46a9818d0d1e19c463482fd12f63dd411942fd83f21a24092838d035a320439b82fd18210e9e39b82fc871b04941194313806a0ecc185cb2d0bee2cca179c43f0ffd0ba643a887885b707cc73c42cd83f2069c0b14201834e3d7a0c6c0211aa60ed401a83b30d1e29ec5178a7103f2069c10082cd0dfa1e640c690b7023a313c52e42cd806a0ed45448689040206a43f4869915220b3401a83b50766354c010820115121a245178a7b03f229c40d381a90fd21a645488a4d0cda1eac2d884f70eb6216c42c83f5060a18a430b85f9149e3374137809101363b8c82583df143509be34788ca84030ed41d980210d1200d46a98a7114f61624548866d0c1e0ee451781f9192e0ed40d387490f320eac1d68631040215a2119ce8b1fa108c685282331ebd074e75e8d030fda0ee43078c1c836f313c5e3416387761d1c7af40698cda108c6539066806b01a401a87fa82bf16ac8b991a082b714746278f691802108c29f40d38fd618a2034c0211aa60ed401a806914d2034c52a815b0f1221e20adc68f076a354c010803502b601a4069815f14d229540d39099137212140db87d30dfa06fc04884b1099e29220afca6914aa145c0d384370a6e1e243c890990e0626e40df84850962024452484cd02c6057c0d78e7c82bf14a40af904c82c73f8c29481092099034e0108d53076a01a453481a70766289c0ad868f0d1a1a0c28e8c4f0a7e034c0b187d3036f434c53b41638e923cc46218a1281a7212c44f83b90776034c50940699aa60ed41d98069144a07e446f81b680d3056c0108d53076a0ecc01a8689034e074c0fc816300d2288c43c909b216d01a634483b3076a00d4010815b1aa6074c0b181f9108220fc0d3868f0d1a1a0c28e8c4f026614fc0d780690772034c50483cb146219b4118855d08ce3d0a118c51d0cda1a3c29f83b90d121edc31b40d3827214743388f6901a6108c326838d180101a628e868f02b614fc627813907660ed4420883f034e1a343418069146219b4137855d0846300411882db141238d46da42db834e197c3668f3084df052c0b287431411058e0fc8589146219b430783b90ace288c28e8c690ab6058c3d841d3834e434437f86fb0e061bcc3c6876f0f661d7c43c81d3144616bc2c48c691462282433690f10c1d074e79283f307720eec0e98c6919ba28720e9ca0d04de074a0adc0211aa60ed41d980350d12056c4918925123a069c0fc87ed0de61d7c79283f3125e0b361dc8cdc82b700846a983b5076600d4344815b144e29a40f890f521a2284c37986710ebe0fcc20583b90c1e29f2100c5f30351056e6a983b5076600d40f9815b144a26140dbc2e914e5056e0f990d105e61bfa0abcc6f216d04660ee8cdc806b0c4c10080211aa6) (ReplayFast.packedGroup 6 0x2bb2041c01f02ae1b4c32f81f50cee1f4c3e887dd0e9206c439f87170e4a05d440587e507ca139c19c91bb0e5e1b2c1b9836f01060734081822305c6215c0aa8ac907e23c940d981c7218a2d320aacaef0bfe0b6c779878b02a9202e57d880b16e91c96369865f03ea19dc3e98749003e055c1f188411fde21241d1872f05223e942ff882d122107d6369865f003e055c42590bd0fca0f943e987d10fba139c3a4873f0e2e0ce48dd872f0d960dcc1b781cd04460b8c42b885915920fc40fa8ccf0bfe1c94779485983462bbc0d38af305b633945784857a17a1f7438b87e507ca139c57a8ac907e217b415781f521fd212e357801f16fa2bec65681e70bfa2a545a4484995ea28f44a5484195f642444a846d3803e2a945508a9311be079c0fc85fd0da62a7a41fc3cb217a1f4c3a48a391c4e351420d823b100a270241dc3cb1cca20562ff85b5138213dc3fe480585223c6a369cd3d15391b1637285890b2e2d62296c5f7170913861e5876f1e62068c06d42e9863a3c6440b42cd873607b2119c6b3100907ee0d38b6682af055c8648a9282af0eec1e08aa480bf0cbc84f401f82ae1bec00f81570cf6017c35483b3029a10a20abc4e10cf6017c354801f07660534174401f874e007c57a85f715ed007e0ab86a900be19ec119801f03f60b344dd41fb8cf61aa42fb8429029a00845af8b71207607e43ee8bc30e2e2a8c67790aa803f08cc2fb81fb02ae017c0d4855f003e14b22afc8090f5d14b62fe8b42803f0cd432d801f21960e362898e868467055c33d805f0d5228ec11989c50c022d04166c3b7029908ce354805f059a2dbc1c680210a5a3acc08e823316cd14b602f872b05d10e365b781f90d52017c329867b16b6159c5e18b6715420e3406d42cd96f217e44748b4083f707ec4a641578d52017c33d82cd15ea17fc0ab852c859b1b142af86d300be1bec09d86a90cf63a6c75285790b0217f459e8b3f059a2a72369c6c50abe2dbc0fc84e100be04ec35483b51d662d9c0d38ea502c62a82362c05f03f6252c36285ff12211b16354867b076a0534362455f8d5219ec02f857d1d361bec41f452d8bfa053457641fb83f60e9e3698b7a871b19bc296860e83f707ec02f883b074e0e343fd8a1e871b1aa433d86fb0abe00840a68eb30bfa28cc59f838d1679157e2fb81a90abe2d7a1d3c17503f61aa457a8b6f14762054092866d074e06b241dc83b0df6017c354867b1d361604214883b82ea07ec10a8af503e220ec55083911eed07ee424805f10822be451f81f1024a07ec4484841909221042fb81a90ff704943fd484980be15f4354867b1d361bec420c05f0d8605d440a883f80be15f4354867b1d361382416c83b0bfe26bc4e4882d138520ee57a8b7b16de20b60fe8bc283f7068c0d381fb16d520a61d08fa8903f1bd42a042ab85561882186cf51061920565bd8b5b129628ec2afc65d1d0112be05c855e895b02ec0658210895312bc40a84ad0952390a40acff30966391a257ce49200612bc7fa480f87ae3ec43be48079ce63372401c58518f91ffe6be8a5a8fd703c403e47e98692373a3eaca5906c91f0635687c08f4729343d147c18e9e1a821e8c0eb0149000600083d0890b000424242ab80020aaa18fc001063d0c4e000831282b700040ad446580021192134c00104d11ece0008c008f5f000441d41e5800207923d5c00112191e9600089728f47000486e476d80021db206fc00101bd1e760008cbe8f1b0004825478980023a323bec0011ced1dae0008e888d7b000435e475f80023c023a7c00118691d0e0008e3a8e83000471a470b800237ea384c00110511676000859c8def0004484431b80020c6a124c0010491033e00080ce805f000401746f5800240da36ac27f0c511b162fe89468ba304bc093891e8acf161488c452d83c206ac296886080bf017c3854417825e3b8202fc05f0d9a15ec22a805f0d9a105c37d86a920f21bd220bc05f0d9a1aa420b907909c1111e30089c4885317f436a441796f62d6c10c880e85d31b145a042db8cba145433987d3036243b42e8908482af0ed44d7405f85b6017c3a08b4e80bf0b6c37b86cd02ae0b6c17484170e12017c2ff8996882f159c3548587082e269c19c865f0a2e10a433944178a2e129c4e28b6f1066069c550865f0bf6111a174c6cd02ae0b6c354867b0a1615fc62682e916ce270451c823f025e0cd420b90f9086e1cec82986f3012207040f38d3c85d3055c36682db0cf61aa42bf8c4d0a160ba435bc20d1a790ba617486b71cf11c2651d821903d1159e5bd85ff13910b6e38586cd02ae0b6c2b38b6685b71c2416d805f147d0b6e1d9867b0caa1d3c853894f05b62dca384c7090e8617dc69181a88e871d0c3a785f7129a0b6c5b8474f873a1d3a3a1c6a90cf615fc626805f010d1c265bd874316de0b6c4a5874f073a1c223a7c00110be0c9406286d107b6082473b8c350a0e02d23a1cb7b0a2e1aa433d857f189a2de451d821916ee0cd441688788e8317fc4de415782ae1c2e75c8b4e82af055c37f46f796ce17fc4e041578dee055a214c7d3036210a43834703854e3d2417c863682af1c0c0ab85678bee2da20abc6a90bee2dc45c18af703f2069c0ab858516be2dfc33690d30ace183a381cb6716f62bd45b787030e13348c51d47038d52069c0fc81570b0a))) (q (q (ReplayFast.packedGroup 6 0x1cb40b78a0a848306a4740893482ef020c03783a30642258433987d10e7e05dc120823b0bee27045318a291036249a120c6730fa61d241208831091217dc49c893e848319cc2fc83210fb21bc412085cd08d20954147876905a20a44203877688d31abc2f385e508ba180c8858a44848328ac84e892882ef1abc33987d90de21f4c39b81a914d220c452a898d024a11742fe895b08d205be2858d3480df0c84154834b04963e941da860b05ae1da4497821502de288c7ae8f6b1ec2370416e824100de09720b7c321076a3e94305824b104605bc49782d70ed208541548a231eba3dac7b08dc11dda0b741b6817711ae28c20bbc92f042a092c1da882302de258433987d306420b5c3b480910dfa05dc51181c0925f092c19083b505ae194c357857d1bc63a0c1f18005125e2782370cf5d1f023ddc13b828d1ec23704370847d08f63dec70e8f7c94d3261c13d81a8931b04944c64a55824a25c22e0c6ab0b8128d633e90a2853b1abc14e49318d0628d2484c643126102be48480ae90771acc41d45878d5a161a24dc57b0935294e00f8b7c91531aac4544a3f8a4229e251ec6830629018e03191c894730b747ad430581ba431a156c30505591ba607086e8946b1a247e94a3181ba3ce2399c0f70e6528be0378242944f22642fb8cc2944726042fb87f399361fcc429481d824a24ca1a1cf0d02de0d0c62441e38d5616543d881e31df11eb604d87ac867b006c04e805518fd0b3618e82cd073604f4125833d235e20724c8c99115d2427459a4a0d8c9e0d54506481d98ea092c147876900fa207405c863a9263193c4988f10943f10fc21e895284a319541288ddc943b193c29185210e160d8a1fcc0db159d02fe05f83f89427425c1d74a0d94f20d042cf845b0e85042601780cf040a04223afc39f0e861d7a504c39b0762193c29185210d390a5e19c82968ebf1d7c014869c940704ec629449f8056127a4e4c24f026e31920e3c3b3063a071a0d0c1f30b69067e55c8d23142904260d08109033d270e16e8f02836f31cc0db49c1a0ee1c443ee8677136b197c32d8ada935f340460a49a78032091475548d58766235478d49858286226476249739a462f2a4b0c65b12c125b60f1855892d325a44d485f7135525a62fd85ff15b91f561a087d492c3197432f8ac28c9715dc31f864a92a303a4169494f8bf618045a2494998a6420c3694947823a0702424c01f10922df249ccbc303663b62498cda909a50f1681c87dd0e2e1f6c386865f215607e41e183c50eba13e62da84fd09f24602497ce9b1f4a3324002492581da3472491c7b3189d247e32c869a923b17ec0d4491591aa0b3a466c9a90bf62b723d2c3dd0d5219bc2be88a90f49192e32588cd191505861ef8160821b04340a049118a5223f21eec3dd0c2e3ac2487c6f50f66123a486c3b71bc5242628e8ff08ee7143c28487728f0305ec4b68e591bda3c2c3c08f5691fb19c46d648d59a3a0b4a0becdd51d8a05f47bb48cb8b1a362a462c50d0a0e033a458d08d021922a633783df0c1d111e2238b40914727f43008ba8913f275c3008b86912b17e44ac4891867e411443ad08d1c55216e2ff85f713fd21666d290aa8ae319dc3ee87170fb61c340fe90d90b6a15c43ae48578c022e42425c5770d21210604882d2907f267c69189d6836f06dc5fc483b841a3a8a416c23f121d2056392802e901742fc5d4478b809a0b5a2cfc13d0b3d1e162c087850a8214fc22487b28f0b160429086f50f66112c2a3475589923c3c26647278a12033a392cf4f0a811bbe32c858921151b4e3df845112751b2e58985f716290e4e4db83928d4f41d4733461189b21e122cfc135005d0ca610783950652038a2a6c5770d4d12561a38cf485571aac15543939bee26d21b7c7551c790d4628a812f06a214ca171c24f211d09261da833f1d4a0e4c124835e844719946b48e0c83f7083c87341cd8dea153a0e3c3a1046505461e58e650b12069c72e410398a604740e34083874e002e0418103039a054400541f5876605320a8c6b1217a1f4c3e887db0e921c341e583e51e62138430181a703f620fc035894902a22d5c05781f503e62052057c51d0afa02ba0eac3b903ce3b9a057cca318a5002e0e681030cbe020c85e87d30fa21d2439f83cb06721d841f28cfb06de46ec39781a3034e0b8c2cf81d504460a4412a814b09ce197c2ff85fd0bee085c30887270b9202bc87684950a261534005856f0ec615ec2ac8b3a83ab0ce485e87d10e7e197c1e5836f0fa61d2439782232376069c1f282eb0ec2139c3018cfb03aa0dcc3ed870d207a2d942ff883b0bee07dc87f459f8e921cbc2f68b7885c742f43e987490e5e46ec0d381a306721f4439f865f07960dbc3b083e509ce33ec0ea85a905c6167c2bb856f0a2643b42e485cb16fd167e5a585ff05b617dc10b859f0dce1c9a171c737169e07ec760867d0aee386451d41cd803e14b45be41c79e5206ea0abc5170ddd05561d88f8882072a842fb8aa28107007c0ab808302aa071c08181cc83eb068c0d380db16c9073685e87d30fa21f743a484e10e2e3cc40d38af31e4a2d92081c01f02ae07340818af4839b15f43578c370325071e00f8b7d10162bec0e381630346069c06d8b6c838f079c69e8fde82ab007c5528a9311be079c0fc8a9f0d5e3c9a081c5fd11d2) (ReplayFast.packedGroup 6 0x76405e80678cda1ea42ca867b00ce1ec40f18c4712d90b5616a82d286d70c2403181ed06d6197c2fc8a2119ee2bf21b5c309007e314c08e806314060daa057c0210d5e378c05787b100090c2601f8cfd20721f7438b85f70bf234040fc882111ae2ea41dc8fec84a31cdc635811d214a32c201fc30904a2197c01f86750fa606c43a485f70bf635244ef90a121890c26184840700c607b61cf81ed0c9231d2203c251007e197c33a87d30bee15ac2038c2d17c5101e28a865f080d15ae61687a6880f101c2a5c5f121d914de3218f49098a18da128c30900c614dc474813b091e193c32386410afa151c12889ce8a7323c445545378612018c01f811f0bee17ec61689ee871b344c3f640698b9a01a2184c38d0cbe00fc33a87dd0e2e1f4481e80630a6e14e42fb885106121ebc357850b0a9514e632f86750fba1c5c3e8903d0bee14e4357850b1012088c3d78b368a97088c5424549877642aa29ccd231a090e3629b803f0cbe19d43e987370bee14e41c683091a7a079c5e1438da14a0e3423045398be2101a29bc03f0bee14d470a8bc28a6b197c33a87d30e921cdc85090a4878b28041e24469921219420f6c655076a07b4125832118ea429c09b82d7029e02821b6c65f0cea1f4c39b85f714523b04584403f807e23a467e436b8cbe0db2120c65f0cea1f4c39b8468807f179401f865f0ce61f443c987d90de217dc57a8b0906d62ca201fc03f0726018c08fc13b073e07b201fc0630a6a05d43bb865f19fa19cc3e98737214a16042fb885316262bd408f803e820f1f6c38687d90dda16b42a5847e807f221c32f86730fa61cdc21990a5007e1f6437886ed0fa22ca412085cd08ba353421b85e70a3611fc0838ccd09fa414229ac7770bee348c584436d8cea1f4c39b836c89f317dc6b64469823a0db62fb90a514510c9e2fb8894844f19f42bb853683030a44397416f8c82134a0a7c0b9064e18ec167406f8b3a0b3a031c063029e2b744b48063029e2a6449a86790fba1c5c3ed870d10de21cc03782a9004207c45fd83f723a605bc32a8ae30cb6060456b90a71b19060616f81f11b1615c40eb84f882df053c031893500de00840d4812502de324a0a7c06312d20604037814f00c624bc11388770bee24cc57083c117f5053e0a7867900c621dc15487db0fba1c3438b85f7144621a4435893315aa16bc5fd85b503ae18441fb418180de008403186790fa61cdc234823b0bee28546cd8932829f018c4b44119a11a3272031c06300de053c0c0836d0cbe19cc3ee87170fa240f44e786af0afe142c11189910b2a170408c87b086db018c0c0865f0ce61f7438b806f13022b241f983b91fda26420c0c393029f197c33987dd0e2e1f4c3a4806f0042053c0c0824b1069089e12580210faa3e947a4877a83df22c40a0418180de008432f80630ce61f4c39b81a9086605be11d8468829f197c03186730fa606c44a08b2b029e2c2c0938539087e2bda0a7c06f00420c8403189410cbe19cc3e9873704f606a412582d701221bf44978981037a068c06d81a71639018e03185f70ad60e4a031c16f0496018c81c87dd0e2e1f4c3a4806f004220d2031c2270cbe01bc2a485f7127e221c33987d30fb21f443ed81b10de240f437c8b290b9a182409385390a6618c429a8b2f0d321814330814f1982178c1b684e302fe06040f7847900c514d6113865f0bee19cc3e981b10a6a24fc09385391f9a2c6457a843b160a1aa483c45358cbe19cc3e98737127e37c45144469874604a2113c22708d217dc29a46e18cf61aa474d4535a13a258a234c85d044f089c23485350bee15ae2fd909d122d14d61c9846988d2197c33987dd0e2e1f4c3a4824b0ad511a62fb892f0cbe19cc44487db0e1a1f4c37e824b076a2c8c3f98af51c622c14190812905ae2834048894706c9089e0b78d4902de01bc1c985f710920cb432f86730fa21cfc3e98737066642941b9811d18a617ec41583c513dd05be037865f0ce61f4c39b83a302de17dc113909d124d089e0108433047604a20b7c8230cbe19cc3e987370bee09ec5144129864211a2037c06f044e04a455d893520462b12094c227025205ba24ecc1f08ba2de2094c12904960ed44b0822700de19cc3e987dd0e921c5c41a87d303622c2c4a0849d162904a611381a900de258433987d303621b8455d8aa3126a2b1456e81290a2a10fc29a46e180de258433987d30e6e089c0d48cbb2149089e4b086730fa6089c03781b10dc217dc499849d15811b862fb8ab886d7145432f836a844f089c4948655103640e415483b504960c8416b87690b321b843e981b10bee17e44ac849d172124a603783a30bee261240dc06f1a92206c32a806f05520ed4125832105ae1da42cc8d050dc3429c20e82150bee288c37048f3803e2d5240dc06f074617dc4b1881b1761208e2fb893e86d71734479845d0bce0dac26e481b90363c84709481b9c2605c478681db02f909065148b290b9a0902304c5cd0c123b3a2f2c5f71625172e2fb8be888d30b3c16b860b1e3109063e987370fa2367c6a6406f80de25a40378241044f350c4b086730fa61d242fb909d044e245a120c06f02df0e4c84e892a80df01bc1d1816f02ef08545118f7682df01bc1908961010605dc120816f08d217dc499446992c23a020b7c6af142a285c50785cb0bfa)) (q (ReplayFast.packedGroup 6 0x20441a082da801b092c37f8e1b0d920d644e486b1076205cc125809f1e264204136859904060cac1ce817507da19541fc8201196e0c041e2825706f21a7c1f583691cc2375477e8ffd001a392a100c32b07da08021fcc39d02ea0fb41fc4377a1860dda1fcc61d04010fc6006900c878b371c7d9847b1f710f0e42f83250e121e741698915083a1ff21bbce99033902065e8808118190dce26884a086e300ac00d8140819302e40648212807b219477e900d1c963ff4803803d1fed0d0e1d88343067e064a1b6c22d04ad063636286e5031a2dd21b5c01f1fb10c460d885f70a6622da184c47304ad0b6e87b8410855f2fb4602859718510a66659807d027a0d9a0fdc6b303f50a568ac90e7013d075e50c81d71a72374a12dc59f06c109462fb8ade82af055c7fb42238bee3082100d00f1baa3f6c7d68e4b05d603741fe846283af342c23b8dcc838b03348ce41bd8bee27ba0cfcd092011064e1af836100a641520abcdd508f23ff20a7c66f0a99047e24d874081cb19746b940678cde3b7a031cd031b9206b201fc03f023e2b7403185fd11d22ac2031c03f12d200fc08f8ad700c62a640fc814f15ba055c0c98abb094e0aa40fc886f10e619e446b87d30fb61f7437e81b10e1a1c5c2da85af07ee13640eb82df01ca41c437586d90f061b9c03381a71e4a140440c85a683272b5c1208581158a197463e858d15d21b844b44157829e129c01f811f15ae2a640d485ff1a462aec2c08d23157607e443788730cf2235c3e987db0fba1bf438687170b6a362c1fb84d901ca075c16f91dd0db6055c08e812b189e0ddc56289e70ace068c1fc414f823e00fc6c84121829e028418a411f807e047c27c85f700c634f40f3803f10da2a5c3d78ae1128a064a08fc03f12d20aa40cf811f094e00fc03181750cf21f4c3e887db0fba17dc37e81b10f261c3438b8a9710d221ac56a8ab903f2362c2da83f707e6136407282df03ae1c7c07e86d902422b0403381a3198a069c565406783f21fb403381bc82434314842812108ee0a6426e419f833e047c01f80630482160433c87db0bee25a43868a9715aa2b0437088cb15c1067e0e2803f0bee067a0e2c11f007e19e43e987370bee17ec54b8ad5142a0714560872b03db04740d641c590d621a433c87dd0e2e1f6c386865d03f242ac6c58d810b6a0b7c26c858f04b5055e33c87d30dfa324c2d581c0823f00fc27c40af825e276204ac2bb07ed00fe04a803f0cbe02bc33a87d30fba1d2438b8157023e27e20abc095007e055c057865f0cea1f7438b87d1207a1f4c3a485ff139e1abc28583bb1ebe088c1f981a7140a079c43e89e882af197c05786750fba1c5c04a803f02ae152460a41578bfe30b44f9411f877640d415783f0815f0e4c04ac063015e07b405782a9007e018c0ba8095023e197c33a87dd0e2e1f4439f87d303621d246168bc506720eec7af90351d5e0dc41f981c5034a085c0d98723218a0c4204ac03f015e025432f80631656080458582db0ce62c543e9874902ae2c742bd85250dc22cd468991ba82af06c40ab4201964a16041208b1520761f4481e86e118722cd2057c03f012a02bc29a81a8815f06a4199865f165602bc14a8b0a815f02bc199865f0cea432c3e9811d0e6e123c219851321d502be2c083330cbe2c9433a90cb0fa61f4408e8737207a313c2198af7162a17542e9832108c230e40838b3509ee1aa43148b310c06353a04ac03f012a02bc0318201185a07b45d04201807e025405780630bfa30b40f68c1483b315dc380412d8a4a19b42ad40af807e02bc32f86750fa61cdc0d48ec11a3502be057865f012a19d43e98737007e06a4852811d194a0ccc635848f0a26197c33a87d30e921c1c2e98201180502be01f81a90cbe025433a87d30e6e02bc12885fd025a0762128c03f012a06a432f86750fa21cfc19983730fa61bf41548ba1078a2d12096c65f0cea1f4c39b90a5023a313c34387dd0e2e17f460a81f9104242fc3368858815f00fc0d48095055202bc09641d99d822f2a096c65f0cea1f4439f833306e61f7438b87db0e1a1f4c37e8ba1172607e48558d810b5e16d41e183c50b1612ea057c03f012a197c33a87db0e1a17f460a81f91c621b3204ac03f19c5019e0968094807f0764057803f00ce23a42fb85fb13de07e456489fd0cda1aa41b54067815e197c0ec86750fba1c5c01f806304a207b40338d3d03ce0fcc2fb894484a300fc05781d90cbe19d43e8903d0fa61d24184836d0bee251465681f91832094481a436d8cbe19d43e987490cda1aa483c85f706d608045fc436b83f215a2184c0210cbe19d43ee87170fa61d242fb83bb106a32b411d8ca51c2909462f6866483b30e4c031803f015e09440ec42d5868214da128c65f0cea1f4c3a4825105aa17dc59788d90bda1cba16ac65f0cea1f4c3a486a920f217dc58c85170672069c2a583ae84a32174120c5811215089e28e8eba83b30db401f80af0b0214741208540815f273c057865f06d619d43ee87170fa240f43e98799036200fc184822704a207642fc85f7172e2ea441086650bd626e40d9887883b31abc0ec425180c602bc01f830914063412057c65f0cea1f4c39b80af1a0a17e42fb8ec11495019e01081e30d5e019a0f1c08d01120b52057c65f0cea1f4c184803f127609446ca80ae83b3) (q (ReplayFast.packedGroup 6 0x4ec1cd83b11896091c86186830b020b8c19f800d0cde00040458089218206d20a5c9cf11d2052a1b7c627051d052e00686ff072635241b787d30fa206c481e879309de052c0e985fb13de27f487489de83a7309c5f590e91829052e37f84ef07360cfc1d886550cf619bc0e990af029617ec4ef89f701ca11742f68fca82970cfc3378c1f17d6196c862849d0a2a154c08e814b1c16312a277c5f70bfe20644f1436f8ce6434c32e85cb17e106562fb85ff13e6281487489e282d305a40ca4267848e003432a908917760594131826704d638a4055819710ea02fa18fc66f0cf63e1c846836e817f19c419f800d0caa0b8c8448165017e0c7c3d5802f085e158226ec9d51145130634491748977009c2298e2c894b25e42b7407180e2033a251cef52185128624d85cf09490e7608788fc81bf1a3c341839d0b9e00bc328853b1c59000650e80011e96423406f439d889210c41ce883911f511d632e865b17d1115632087e31e210ec60068391007d0d862bc84548617142c68c4081801a020401f8a9a8103020400683e306c20e7c32a839b0762092c1da832105ae1da423a90a703fb128423f4081801a0d8401f8a9b073e0c2c0408c1d09760a447d28a068103003401f8081061600341b0803f15360e7c1d88fa5052200fc25181fd07e61d6c3a4872f04a10ec600683b08617003418544bb93262bac0fe87472069128e49b87f71e49128667f8cd888ff33fc61244778b361322232cb83168e122c5b5430b807e0c2a128c25115cd11867bd8f8108fa3702100c2011b550d8e30c862881bf195406f8362888f0dc402a4149a35603cc03e8447099a02dc05d84490a76052482c4447a35603cc26843119b7a0c447b7440f8bee3032203c89f0bfa17fc4e543fd9376111a1f5cfa7059d0f0e1e183eb17990a4e14987e687d710ec21f8ba6878710f421f8b8a876300fc03d439b801a00fa1c7c1f303e22c9a1b9c98303f2250a1b3c67d10950d86006803f07c62a6c7f7435fa02e376c23d9012862311e47b840f181e20b5a166cc1b0b1a2fd214ad145180d064e0d883110a6622ea0aac9eb0bfe3012006c39b1c3600341d89065050a0d9a040ccab183501fe21e843f13950036006839b02a90036040839b001a0ec403f8ee9052a08cc32a90a70ce20cfc16681931c150b3649d84270da50a56006807f0ce20204359829508060e3a14ac07f01021acc1cd800d076219546388f050ce20cfc77483b10326099c1c4407f87620e6c040832b04661acc20c82070caa063c1d8808107361acc20c820f040e01fc00687a3082232841f5408187360bbc040425b8d0219f40028f6506e505561d8864906c20d7c029867f04960a5419580ab02a902060068081067e3bac8358ee9059a0e6c1d886b11c36053482b83fc81030b341cd83b10caa101c358832b04b6106420881dd0ec611843b686290a0e0f0c1d886b107360cac20c82cd1086101c12d876308c241f403f800d0f4610440f38d0f08ae103c4e4875f08d60202230c50d01d2132a040c083077247cc31484f708c234ec040446188c2355c1f285f70bf618144fb4081985e020457344619b2619cc6a487d90fb61bb4386847f0b6a10fc60a407f8762219c03f408190fe0202203c39b001a0ec42038e1a881f0b342c08842859b0cac1664407880e3ebc1b04407881e1562166c00d059a101c774826d1775101e1d886b1073610641668209082207740068f950f460fac0e283010eea18a2166c3b10d620e6c208841903ba084c059800d0caa0b34774906b1dd60cfc33883fd20ae059c1bf851d1f0a1194217882687fb19c470542cd801a0ec4358839b082210640ee80c907d60b34096866d19ae160c42142cd881e3a5c0b542018402395a14cc4ef0056128a12dc84309821edc31442298056114a05acdcb1fd211ec7f2406b854608e2006c39b001a01ac1d880b5053203bc70d420188f6394a05ac00d016a15f41148201102108a605a800d07620554195824f059a07ec04f80ab1bc508063248e18816b00341d880b510220d9c32482010a7a210a100c0b51dd2204400680830c920ec4358814d00d619541148862816b0ec40068e1b00d6055405a86b10b32053483487750402020c03581dd042602cc1d88247049e096c211810c840309b41d8800d048e093c70d806b02aa077410980b304b602d42118425005628243588599029a41a43ba82cd21020cac1f6836920d6161c29e90db021a080205ac00d1c3601ac0aa83b10d6216640a690690eea0cac05a847323e60fe612b801e87e3015c22842298d62189c114818f08310b36006806b0599096e3a1825a873b1604267410d9ffa225c6ea400d876204340068e1b073641941b3400d8762003408687d51dd21ac41cd832b05b50dde6e28fa108f63e6202ac05508a5043600683b1021a0a047cd8c40821b0e6c086436b841e1d3a1a1c44d04ad0436006824b0b320cac70d86b10762195420881dd031e093c136810c840315bc0c68e60821b0ec43588411001a0d0c2cc86551a7e210c65b810d20d605e40418257078a11342638dd51dfa3ff41f88e4a821b180c1dc859902824564015908d08a6043412b869f1c7247cc83e84f106d60f942548b46831f16e43c3400d873a0ec4006828506ce063c620400d873a1ac41d88e1b0656080c1bb800d1dd2) (ReplayFast.packedGroup 6 0x42d410784e50dee37cc05085bb09e6005c018888d03a610d41fa82df1e06379c6ef8db11bd636ec6f685650ba2111217cc7d30e921cdc148800107ca0e2420d84628483071c3b483b310be0cac00087fd053a142432287710142006c8338ae50c161acc33987d30e6e16646f18241082a0be41d28773010639bc6958a1f07120f4449342418b72368464c8d250482361224fca57214a2ae224ec29d0a121df43504391939e15dc33e88450c6a15341c84235846a14da245c6531359017e358805e88ef1a3c49842718a42153a054d075019619ec8f980a904e244f417743f58ab20fd221dc61310c1107619288d487232b9433987d30e6e273c78d860b0656205c022828f07420ecc154800109ae07bc0a1844d083a0e240c38c33191a32546428039072237a44e1441d939e0ecc0f78f1b0c160cac40b804509ae113414783a10002050c005841d07a2226452b8a4b0876325220ec9cf1e36182c1958817008a2b9433987d3051e0e843a487371e360a4400085fd073e0b5620e8d5b05aa2a9a186c579061a31aa231c00114a10e264c58a8504f62b821bcc38906f1115610480e2888f11e46bd4327888e34146ad8326888f261c6ad8bca88870f4426b90bd0fa61d2439b81ad1552049464144318da2031483480e90e11107674e895287a30d2c44c88e0876b291c1d8cd271a6e1bba1cfcf1b052242f43e987490bfa1cbc505439d8c0623621cdc53121aa3cca1c8c443087a23ca1c4d0bd0fa61cdc203860114963b04556437993ae267c76089a886e3267c3008a4a86df348c5424349869210c2055c04d01550db63ee871717422164583436b8a3a0c4a1b3cc6906a90d9625a81c086c730dc20543618a321afa037c16100dd0d6e099819c86b30e5406243418a3a313c392834086af0324834877506c50d5662987bf0a3a0d0647e813e84670e5c119431f841a41820cdc20d02ca066a18cc39701c6062461e418da01a3ff48038dd508f60632184c3b305ae139420c42e3863a024a16ac72f171906660cc802e850f10dc73a426b840e0daa133c1a9156209ec4ad424f89da3152125caab148e12244aa403b8076375412186df0c45091e7ce84628483177c4b242178d1e0b5a091c1231fb5004e10f8a39002502ae1f590b101720a9a052c0a51c7202aa0f7c6b306cd07964d48601155907862138162837b06f44f941d38c3a095a0e6c09b0f1906d61b6801e832b141489d8216832725ec245895c818303047fb4169974e30142458c2482c708ac3e741618cf63354381414b83f2058a0a4c5ff10ad05060ec84550a9904ee60b81f9165902ae1e885310c5102060288314800300040408acd0155000600086a9015631d416a8fa4826f19bc0b040018cf6000432a839f0156092c1da86a90dc23e94190814d05ae10743ea84bf098e3d2423b413184d604ec03e40b3816601f2090c26b070503061e186ba813f40b461440018262000409b80c1013e092c1da8c750682048209ecbed218a2f3209ac4f10c4104c6098833f018200041ac83570252027a000c001018212c2098c001018231d469441198a52046206fc49f0fc1030605580c106b60a241418391010219ec1cf865501be19b4098878b03dd04c61c8808106aa195428e8c9d0d52183482e40df815603041ad828d05120a0c1c88081073e04c400f82d70c8a037a098c0ab01820d6c146828905060e44040813d0dc2007c29e82d70142191405d830881bf0dc4750847104ad0306141839101021aa405583b51f4a0b541b240bf8f8a109c2e740ab800201ea035c06b1285027e0008d28813343f40f0860e80d70eec49b400180020034566803e804b045c748400187360cfc1d8800d139e00040358099004a009c05e80c10b9e1a9c38d409984821604338833f0caa02fc09e8135013203cc41c809f005a112406f84cf0ef223fc313826d01560e1204fc02f0e1609841b74099817e04d409e80990b0219c419f800d026200b422480df09a21de404f826d0277393c1c241318ce20cfc006802f0d3a0984344838502d20e2205fca3f017d02662c08671067e195433d83dd0d522934248836110ea053446080cf03ca231426688fb23560264224802f0e1608c2035c001139e0e6c1d8806b02760c0c098413b8caa1a043478890826319c419f86550276430c62580bf02621a0c12788ff084e41ca09dc37114b2111c250839d18fe01340a041318ce20cfc32a90c3017e1a0c47f8754817f19548618c4b0d0621d4385406b80020e6c1d8800d05c642245dd826100d6393c04f826718961de40988683017d01ae32a839b067e273c0008bbb04c212841718671076219ec526849111820de403580270976173c34787152186144c08e81930fa6434c417406b84c6231447d826d0ef100064e7814b0b02239c4e7839b0762052c1b4800d0002085409d806b011600540118089016602f42b9807d02da1e02035c581067e065409e8135029206d41308e3d0c7e091c18c806a836b04f40e6859e832b2874251413b867e195433d866f0d520c7c0a6826101be09b462540df8caa04f409a80de800300341cd83b10296273c00084090ce61f4481e813b0ae60e4c0ca882f03a623e40db8698827704ec625824721861a2451f82e3067e003437a870b02ba0a1c24e850d0369127636a8e39036b1ee414281968003))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe43e9811d0ba6313c8768bf709ae146460742378cf21f4c00581a902e61cdc3a482fb214a329465d823b0525002e0b983090b0206a413585ff13e626ac19c865f194a19d411b85d50ba61f4c08e8707189e0cac00589e313fe041c39684f71b650c260d485ff1a46276211bc5ff106226aa0dac5f7000206a40b98237217a1f4c3a481b505f71ac41d98d231576135c0a689f1159d09ae4748172846f000411b826b0bfe17dc4b481bd13d20b561e5888a84d742f43e987370fa20cb44b48ec109c21b0211bc173217a1f4c39b85f7035234f42ff820d1b1106d6652823b03023c6a0b9c0010bfa021c094823b194a2abc094823b066a435a094c031025201bc58281b5173e07e40b982371752235c125c3b900cd08de018812900de2c140da826b173d06d6000812900de292c0b9806f025206d45d488ab046e1b0c3d2895908ea3a0211bcd23170d06d6018812900de08dc582406f800200c4094806f02e606d42fc8b2b049642fc4d782c18cde0af6354827b83f20b02125d0bd046a0f0412541b5825217e40b981b500de33a45f588f1217e0cd432e881321962f2c09287a5130d06d632c86750fba1c5c2fc827b057a15f40da42bd8cb219d403785f904f604a411a8a6314ae11bc2ed427b825200c4595424b94c61d9453a419d86de2f3a037c001033a09ec018803f0ce2092c28e8653025217e447889cf00420af460a826b10162934354849100dd0af63618c53184e0474470427b825233a2135c1f911bd099e3ab830c849704a467485f912e508de85e82358fa61f7439b87490e2e018a0cec031025217e459540ab81560c52094c001033a08d432985fd02e600c42fb8129139e22b45d786a90cde08dc5c9851d00421244526806e846f0db481d4129833a08d42fe8031217a1f4c3ee87370e921c5c094823704961a3c2bc80631602069c1908ead1551092e85e87dd0e2e1f4c3cc87490e6e092c03188e116062c0408e8ec3189e2bfa125cd6f11c108de11b8a20833b092c11a85fd02e600c42fb81a9115a2c1c5d787a50cf619bc0ce895b173207c4459424b8bfa08d485e87dd0e2e15f401881b5217a1f4c39b87d10cb228844709077023a174c35f8513091d08d600085fd046908de7928a48846b021c2fb8d231711086e09783530baa339a0dac6af06c50676329851f0c9611a20cdc21b0fb505ce018803e82530be42ff8063136100c6018819b006204a44e783b302e5066e17b89ce825300c409489cf063a0ecc00086ad1e36205c022823519d20c9c38e82a7005a1f144d38237017603b424581b480ff01fc53a41738d5a05cc1d0826a8253273c18e803105ee000478d88170c16011414783a10cf21f4c39b85fd033901fe4bf827b15a900c6094807f0062000454284dd07660c7416784d718460a44603833521a6069c509403180fe04a4018819b173e273c26b8b97045f16246b380c709ee3bba0fdc2bd0381066e0fd8031045e0e840cd422fa17a1f4481e8f1b052201fc26b881706561ac40188129000210c41ca822f0762110c535422f92fe29d42448ad483f700c4094807f217a18043ed89ef0e1a27146c185890ffe27920cec5f704cd066e40b80451e360cac36880c508620a3c85a822f06b504a6094819b033a17f40fd83a100622e8c18e83b300fe1ac440b84d71bf20c245ce81e7216a316c5d58803172907ee018831d0766257c2448ab3102e0b3c1ca8430833b13740cdc6b1217a1f4481e87d30e9204a403f85fd139e3c6c26b829103360904414419b902e3c6c19586b1000200c4218839503360ec4125419b8cb23a044ab412980fe00040188a51000242f43e885fd05f240f4358832b1492135c1da407f82520e84195807f0336273a03fc12907420cac03f86b1000207ec26e90bd0fa61cdc1bc419b902e3c543688045216a0a3c1bf819c80ff04a40cd85fd175619cc3e98749036201fc149cf1b1e2a0a44120c3b9083501fe2ff83fd080e01fc75b41fb8766205c0b98240833700c400081290742051c53a8a85149628ec85e84fb0c021f6c4cf870d089e1b420a3c001010d04a60cd8129072a00c4000814705f5066e0948395033600044c2419b800200c454587d30dfa17f4524892114860be409381f31a82205a094c1290002066c44c88310f1e2ae20cdc2fb1e360a442fe8e51217a1f4c39b874905a904a60008128828f205c2188f1a82531dfc01886750fa61f6c37e870d025229d44938a4b113207cc1b285b4825329441cf82f8806300c4774832b03f60d4418f83d71502051c0cd84090ce620fc20387d3036204a20cdc32b063e0f4c1eb83b914ca275419583e50c0634fc14e82930e4d051e106839503363c144888079028d0d460188ee903f60e244a4883306a20e441b8435186a200c47748389129207ec1c8c4091d02244a1c4c03103f60e547748143071222642268ebf05f611ba1c4c0311dd2050c0fd839506a23b144168f9286a300c40fd8ee905f107ee19583950d663c6c1d98fa903f6269c73542fba0661e3c20342f98bfe17f44cc426b863a0ecc40b8241934e011416d4149866a0d42094c1490c0243140978a4a80630cac1c889cf10be3c6c1d98817038e04a4018824104d618742e1424190be1acc24e87fc8063090430e82fb0c062b940e3876905520cac00086b30ce60be41dc8ee7040e) (ReplayFast.packedGroup 6 0x1f7411d811d0e1a04a410c8063024a129c2c08af51296313c35b825d16de368c3b2858d05da3c7462b83cf11a6359a0b7c0011475053e1ca8fa88283348c3d34135810e29d2082c65d0ce61f6437886ed0fa61ed42e4845d0e5a40c42eb837b0f2a120206fc1d90282053c08280df02de041206fc1dd026a15dc64586410ada3c4410983e1019a08442af80de82df077409a830107c104160008135007e1aac2bb84d30d4216540b786410c6a185430b856d1e22121435e846d0346082c07780e90f8e0e8c69783b705a2007c11d810506e217dc5418125131105be07a86ab0aee134c350864105ea15b427885ef090a1e740b78f10826b17bc355813503b2081c3b5820f1cfe033a09ac577019604d443e84e90fbd04d635580cb0aee19f43ef84f1026a1a8431a8404882300c4596406f894e01ba201c087124d064e0c9898e86e306a41b887ba87fb3d8c71b81b91d5103ae07584aa87eb09c440a43e382123b120ffc1ff1da616d208cc16b022604621adc3dd0d5218a41ad8c88870b2014554438187820f920b6c1dd1efd04562f9816d022a150a093c98f024e2f421bfc6e30dd21ca20b8c001006205c2087c143027e043c29f437d800204fa18bd12d082102a6324863d0cf60b8c049907507c602a4144831686e300fc59983bb15cd0d0e1ca8c788587180c7644223844630aa0c1c4df0585042644c800b125903561a1801e80e70004357851111d2170c1948129049e0df41b8837f00e6381c7658ed5096628cc6918b3880e701cc2e186af11d20ca409482850a22050c06a84ff0e7a060c029820d041600a401181090f3a0bfc1c1803e80e7187c1bf837d06e223a4194812909e613c413688e902520a140398ecb1daa36c426a8ed080e7170c35785bb11d204a414285770a22050c39e8183207e05d41fa894f1fee3eb480380731ba90dfe47486af0a2211321bec6af11d2144422688e9065204a4142828310c50dc647486af0a221a542fc81a9025e2d42194c8e903f90c7e00081a8822f23140944025822e009218dc0191e810c3e7be8dc108f63e02186d00b1bb211ec8004071863601c216fc02f0e82388215fcedb21d10a560d887370435097614a825c854704940f98e8e852b2d6c44e889b003e2d8c5ae829516c20a7e1e088df11ca17fc1f287e50d8e03840e58d16852b0cd400f8b6316ba2bc45b080830cea389c2ff87d3047626fc1ca8749076637f48438f1a84bb000451b40b3802a02ca129c7750b6e321c0ab40638e2e1c44389806282a719d485e865b170103fe07f8152849f03a468e408185ba097202bc0570101074e30d8690836f074c0db8bee845b11b47a38e1d099108a63f4822c842702e405b83e083a706dc14a419f89721a420c6cf7b1efa11e46e04177802e08a20a4c0b908bd03de0bc81db02da005c015811506fe114a06bce451b4e11ec72440c1806205da052c3690ed20a2c1428e4b1fb63e4c03bc2dd057d01d60cf8dd6809f41ec01ec68719d900c641980d7006200f41ca86b307aa0f4c19584190d1e42541fe403d81ae0f541e98031072a083c20180cf007a013c3b48f9b20ca01f40258017056e05b409485b3191e0302027c03101ae083c1ca8403007a0fec147804f049a44b447480a0809f100c1ca828f04760f541e9820f019e142465a804f00ea15f42bf8d3f089a1db40e98865029100f618f803101ae0f541e9820f019e0e5435984030a121ad41c0837d053e01dc345857d0afe42bc22680a5007901de06b83d50062083c03b40d7872a3174018820706520e5406b807d002e05b413c838281af00c4103832b0d660e547d4832901f201dc1c1828f02da00a400b825280ef098c03ac0cf049e142469f4031872a01d403b83d307aa3dfc7bb876906563104368868f05460dc44328385050a00c203bc3950ed2392c1958fdb01ae0b7a03ac39507da0da46ea86b106563f6c06e82df07720f4c1ea80751eee31e4620868f05460dc47e280a500ee21947d6838504da00c203acdd520d2084c23986f701ee3ff47259007031a00cc186807502861b5c7629161125a061c3a983e485bf3f6c1f683691fde038c16f80c920d20c3c80687290ea228b430c900e883b30a404f8400882b215401744098766100c203c951122908ae115836e86131314169405d80ba0c221fec0cf0a121162027c04f120508de097879b046d023e27a808e87cf142c137433b8fde0cea1efc12f17a10f462bd87de829326fc4cb814913790ade46288470995045e7038117056e3a9a1dac26d04e6070a1d2c12512350e7e0d38a708723069c75e4389871243e411d82d7059e024414881c1157e106a1c4c7350e761dbc379841b03820a444204387a10628fa1c2c9f503e6246a1aac00106a90dfe1c584510a850de623686cf099d0dc646283711c7234fa1b8c8c5019e211c032436f99aa0faa166c2cd185d0db60d9916486cb014c1294363868a25d2053c0a702510d6e1ef88c480b301e402c43518da2082420e43279cd646bc1c2431f84da46bc78d413982ba00d43dc819680b3027409c844b00b10c261f38386838702340e142fb80520d141308e3c85270b3c8d7828e848f091c725426b888e361211bc1a719e106d621b85d68017002c01f41738b921cb2005c0010bee06d40b9800b046e16040d4865320da2ba46c98675194a)) (q (ReplayFast.packedGroup 6 0x14e02781750036009401e804902ea0d9c07b83e8809f05d400d8025007a3b140ba8a26809305d400d8025007a01243298109192101260418f9502ea006c012803d0092081c0bc82ef02e205ac629908d0a52044c0bb86510aaa055a024cf9502ea006c012803d05de0cac3589069019205e40ed817102320b141ab861900bd00f6177803d0106013c1fd832b0d620c6c0a182db1cd605340248364809f0bbc19586b11bfa0314346831b21060d941478265019a0bfc06490670982442c6bb8252807b0bbc195804f007a37f407c84771f920d04018404f8ca6050a01ec3d707f60774177832b080a1ac40c781430c5238e4027402580360cac358817518f2038c0be831b06ca0a3c099817a80370cac3588175050a1da440b805700a6006c2338c41007a038c34183b92202016c094806b07fa20040128e6903460e9426d406ba1c21f2c07980471e7e439434f862880b71a0c02d90e10f96011c79f90e50d3e017a02dc76900b6002402584cd04de1094699405b8ed202cc268904700320dc41f1401b80a609e47d681750ed20a1419580ef00b601f400d906700d641f4268861d1c963e4c7fe8fdb0026403a035c28502ea1da440b80ef00fa0064152805b20ca015c041832b025200944d189d313f60e9421e8ebe804b203401281251c81014e0ba82850ed202ec02d807d0f96005c03581e7017601f400b80cd01961da4059832b056e1ac47bf87e10a1233e4069805280d7032c0d5880080af09e402b40538952014a02bc0a51f59014e09480e880a323a4026c005007e07f2013c005004e00fc33d80210d5a053409486530a3a0c7402682fd049e0a0c63c404d8cda1ab40b04027804e19b433d80210a3a194c026801900ae08aa026c00500a60134044866d000219ec28e865306021e140288c5b0626191487d83f880a302243c283010cda000433d86531e56014427287b30331014e33680010cf61474329808d19aa0584343853f1e56248a026c02119c1009e28e866d004e1ab4026865302c219ec01086ad029a014c04b831d1229014e28e831d05a21d9c6b5404d804e013433d80210d5a0534336851d0ca6058414183ea809b19ec01080270d5a0534336851d0ca60584024c325080e1b42013c6c30cda0014010851d04320854013811100a601ac354804d1d66042c14c8049091a0a14078406b8042194c02b4053802e013601086a91d66201a013c6c306e6085400282190cda000428e8f091e2e009c0268e8508b60a640248125073d013600c802100a6013418a40278cda000433d8653004e193479f80010d86001410c8f0906e6085478b8e8510020e7c092806b000a00843298f6d0426015c05040278ca6147464e8f090d86001433680010cf6008401380578b0234ba013c373042a086401082991ee6119405f90e1004e2004216838e8093086410a803f03260dcc7b94041a3e60b8a00ac0210002078a002cc69000a0054338851d0ca6015c024871b02c60784217893b015200048708285042a0aa4136827f1f5a288c1888f6f1b7a3a147b38041138502a61418004809319c4141867b00920bba02bcc69001a0d9c02b867f072a0d0c0a7816d05dd015e6348005002a19c428e86530e3607848708005004214742a285bd0d0e0d0c1ca831d049e0c5a002cc690042005402b86710a3a194c19082cf05ae1da400280ab0d520582002c68105de15141ca84bd000a1d1405440ab8ce21474329871b19aa173c00d8427147e1514050868701da03aa02bc0570a3a20f202bc3a31aea015c0a485810679015e0b3837c804f173c0b1801906dd00560138015068a008402b813f02ca089c1cc8f05060202ac090827d061104fe02b833f068e0d1409f86a502b6052609481fc80af316c013c027068a0d1c02b8089005e108c28e882680af0cfc1b3834500420c5419f834700ae1924338851d0ca6078c134832108460b4c2ae904f06ea0a140a4810d0d99015e010851d0b020fd418a8fc310cd009e1a2802100ad00561a28027002a056e010851d013a116c0298314802b006c00a802100ae0dac62d86a50155009e32480210ca6009c638815b18d208520adc6490042009c0a6839518d2032431d84091f51009e1a3833f004e314c634813e804f0084013874110ce103486040278d621a1c1a2802702b60852090c281024103c63b480f100f90e3e3b4831086e70e3c1b943a38002050c29e834086e3151c025881e86db151c023810e84af09d412b430b86163cb2178cbed083a3012074c95d149e22cc5cd401d803a0ecc10a80e9091e148429183b3042a1a2434782f1017a09a2074c0e9003a1ef41d984ad042a1a24341868f1d36014c09f810f07ce3cb2074c3b30e9a085200ec3b30f9a12b400e80db06da03a4344868307661f343478e9b021e00641538faa86db03a41d987cd042a23a419087c51bfd03d66dc8f5308f63d32074c3b3042a0db407480f486db1a2434183b3095a08543478e9b070e47a41b687710a210db61d987c3042903d685888dd07d10076242801d01ea26821b1c30f20921182185c02900461e140bb430181121e1402242f586da374210cc0010745043e0878546842315ec24c413187320d8a024c0490261073604481cc841f1abc185420b89da14420ecc1251b0d05be0b7834b114222945298b7b0cb219d471388e10fb6) (q (ReplayFast.packedGroup 6 0x25c01e805f011204fc000808d014a02c44ee87e522320ee40f38f3c814b025c01e86790fb61c343e9874900be02242ff8bd9066a23847138c5703660442046c08d1339025e0008097014306a42fb8a6a812f04fc04b80050141025e01e80970bee029401e40c99ff2375c23c8ffe807b04fc0008155076600f4192823301a61fc201ec155027e0bdc5ff800114e205541d9813f06d20224192803d0fe204940f981ad0e761be4379870d071206ec0e08d99039e0f340d285b50b5e05fc26c80d9019100f60aa813f000229c45ff8089064a1ac41d98397018a1b441dc81e7028a2efc6348bdf17ce00f46b28291029a0d420a2c12f071104fe09f814100162b2c02f8089194a42f40a2823b0fa63c6c3a48180828b279402f8089194a42f43e982b30e921cba0a0c40f180904fe0008a71001629aa075d0bf1cc62ea2061c369007d021e0008a84807300e41468d6080ab0b740af40398d1618d434286530c7204fc628801f1b3a00e42ab826b089a12dc26184a70a1615b46c28d8f18ee138c210861d0c4206dc2ff86230db21c642fb8492807304fc7a38087027e314402a861d1ac236846bd80391b3a13ac833842b030600ac31a86850c42194c32a86390ab609dc69280c3231205146b88c990d2e061a061c175031603ac0e58cf280ab021c09f868b0ca6113426184230186129c1818055111e343463b8c9902be06e416c873319e5021e0438d50827f31446cb801f010e1a1431481410c6a18e423e813f1af5050604386850c5232dc6288e95003d04fe3db855681d30b840af40878512358202bc3330a2a220a00fc3a700ae05bc074800b003e19e43e987dd0d9a17dc043850b170a253414a8b511076018c57b40e98002224a02bc16f074e002c00f80010cf21f4c3e887db207a1c3421484a70df617dc4538b71170a06a414a8b51000a09743b2858d0a56315c02b85ad1e3a0bb40fb80e881e7196407941338266007c21f800120fe06a2099c07117a104860388bd1000206a4038806b18362ccc0fc82950d521d6c12f4071800219e43e98737036204840388133043606a2099c5f7024101c602f80710f921e9c03582bc82430004099812114ad04ce038806b1a4601ca096c1410269048602f807100d6050469182bd0f9101ce02f8001026a0af4514407180e2352400080711a460cb2038c00100e22024090407180e20f7403587a911521674067829d0a1e01ca090ccb9021304a411d88bd0cf103de65281e481cb071c3f8406b8cde01ac038c05f007d01ae480806b01ca088a035c06b01ee19b40388bf50a2a19ac38283df0a6501c603580f70cda17dc5f6851500e103de337825081cb17242e68c2480e319ac382812f0a6501ae0008a5d0446000454185c90cda299c28a866f1436195c19c82f3003d017e07288330002017c19583a1001626d47ca806b0772042407b807115962b6c86987d10ede0e42038c3a1065601ac1ed83b90ce605643e8823b0e7e04a46d788c504aa34fc30a8070821328545358339034e465a072c05f000203941ca8283001604a44da86730fa61d240d88109142a29ac2018fcd14ae194c2c0906d133e069c14b81a88213002c4da86730fa604a43a487370016000402f81ad0212194c2c0906d024a24cc4bb8917034e0a5c4c340e580020cac00d88330002100c19a805f001626d44bb81a70ce605648cc87d30476226437e87490252194c1d783ab0b0241b41dc891701c60ac45c7405f81ca017c08a88330233002c094823b194a13e456e41158d5a15ec83688850229039602f883300161ab4000885101ca15ec83681158c7218d4108856f0c1e1df43e3832281cb20cc005800119d1017e4e786ad022a039430186a10c42017c3208211101d0456000883301b6044e1968969090e3522072c833001600040d18871025a26d433987d30e920cb44b48ca5066605bc072811185660eba072c9f913be03944fb410ba0ee04d2082c19f0c5100ee7c98fad043e00ea07ec66f04f503e6379838c81ef0f6430b8dc28197032c1ff4025804a0dfa079c025053d03ae012830481d3009407e40cb804a1ae2008c025002103260128606817f00948c040878002021c36680bf047e000406489c70196034e1ca801a819722e42fb860307022bda064c01f0a5902fe064801f0002290485e80bf0fa5032600f88bd02a502fe39b9077010d02f622586f4816702ec871825a815730a40a88c16807b00f420d40a987b63b9a052cd23177102866a389e50bf6300a04bcd23177902362ff8a6a81132db46088c0b004a02341b4800114e619e43ec86f10fa61cdc04b88db1a463e8c5e08c6917c2301c22e817301120dec175844108720894209408d811a301a04bcc11000225f43fd8a72811305d404b8ad301122f0460885ff13da00145f081051815025e1b4808d80163042044c52f00022f04539812f0f1e3042041c80d055a0ac47c6406b80d60b243e0406b865e115202dcc2901be305a02bc1eb0b2616ba029c65903d6164c63e402580ae17dc02987d30049014e000874900a5015e01287d30e92000402b4025804a434c47640578bea213a029c5f50351013e3ac91408093000409a403d8e260cea012c8f50bee241200dc04902ea006c012803d009e014c02b803d06561ac4395883306ad015e1778175006203dc05e811502f1) (ReplayFast.packedGroup 6 0x45418335007200444198fed15be088c1dc86690b9a3af42fd874b13f61cc40138517179900e647b87a3016e293433680010cf6149441980d30aea00e4663409f87da30a404f813f17da050460b813b057d050633180011506050c78881a30281050e54180630fde1a6c19a85130c6617a4612413f827e37d20a0c11709b63a1c5e6413f98520fb404f811307da013426d8c810346339409d41038d6201fa063c1a7002101361f688f7023a04bc5e6804d182e01442478c6b0afa190415582f0809b04bc5e6811d07da031c39a873b21321c346358011009a0bd45f6404d8e560132063c12f179a0474635812f179a07e400881a720ee3e7c11d8c29004e2fb476185850a321e7c3cb87170e2602441fb81911551016e4c480c700b600442be8125035a069c74787350e7607c484c876f0de62cb455481bf02060ad45f689fb2152024c157405b818e16a44c48125069623dc33e805b035a1cd439b84e10eb62b7c88782670821031e2d48989024a2f3409f867d00b615dc0d685d90e6a1cec39b8bed0ede1bcc3ad8ce5221e068c5968aa917ba031c15a89fa827f26240088bcd024a07a209ec335024a0d3c39d87050de6305c15181d90022068c66280db027904ae68984da82331a4c00882f1165a0f040288bcd034e044c08bc12f09b5013e0278d0282270004541403980720d22088c03904ad041e01c81d2820b00e40cf40f7807208a2071c03902c1036601c911281a700e421d40c780722112058c039208102b601c835c814300e413a4093807241b203fc0390d21010e09d8e8f1505010601c8d2e807f273452f400f807e00340508041001e002c02f80ad0fa61cdc44c878f093d003e02080a1001e002c02f80b0801f024c03f80110016010400780a1217a1f4c39b8749018e20c4219811d18a6010c2cb87608087010c4ef40c78e6e002c40e81ac8127002c02080a10126207400580a1001e010403f801100be02b43e980c705aa02c2063c73708661d2460c804313dd01fe00580a100be02b43e9873700fe06b2056d0bd204901fe050800b0082017c058807f0fa242f203fc81d09c202c2020c0c71502002c007805f008227f42fd8c26808301fc063805f00820fbc056867709c21f42056c00b00be2b8456a8ac10b1a0e840564041801601fc06380410af6003c0508c4f023a20c446640c7801a003c08940ad8656017c0058ae10cb21f941dc8e0301c501fe02f800b014201fc0568b3701a600442c486ef0586031a056c6b7008101fe02086b700821604050807f189e0474049c00b00be20c44708ae080ff017c005800f07de25a40db80110cee1f4c3cc8e9f0ec22fba020c1290476002c00780f70141003e050801f001e0104094823b00be002c05681290476002c85e87d30e6e22bc2198ad5155a2ae427d84d70dde0042020c05f0016003c050800d008202c485e80930fa61cdc03f40b195c212244c54093845e00441d984d700be002c44c8b37217a1f4c39b81b1093e21e40588010808300e400783b30142002c02f831d0742010459b865901a61ac436880c503ce080c1dc8c7b07ca16243018011012604141e840d380162b5424387a680830e8402f83b30d6203140a681c5008102c601c867d0af630fa056cca515c1003e01c80a1076604640f780110afe211430981a7001d0286006800b014224744cf40a1801a017c0058a85035242f43e8903d014204d4052c03906560ecc358805f150a0ec42fc8011146a292a050c00d0d62017c0058a85142a0c94674839d2215022685e87dd0e2e1f4481e87d30e92340c47288df1a3e45041c081d105ce038427390fe80870acc397403d8afe19bc15540118282010c0388011007a19e411a8088807b19e43e98011008600f43e48295163100460008a6b0002010c01e8a2500e2022400886790fba17f438b8a470a1615fc696840a8087000400880430cf21f4c05081290476380439b87b50e420d3408e862f036a0fa2050c8e90021025e1dc80ac808700045358011012e19e43ee803d1632010c4bb88d100c61e940444043803e029460283ad016200f40528b1f03e202840928011008605d464080890b4a007469e40b182aa029600885a90c563a04050c001007a28940f880110b5229c431586770fba1c5c1f983b9221e0eec0448a110d5616546448a610c0629ac0b98a6c8087000401e8043144a29c40f8807111be0222021c0110b520284021843720fe2efa021c0a5180a0294000817500862efc0a1843f1d95029600885a9014318ac7404011807a00040508a2511022c5c58f8d230f922c6404b85ff0cf226cc3e987d1000a1cdc5888fa30cba17f40d690770ff62c0408e812b047a17542e9893d147e1afc00f83210732146c0838b1b08e2004427e845d02e645846988fd681432a3c00080a114e207e401e803f11be0b0404440a18282025c33c87dd0e2e08d4855824b0111025e01e80c300162b2a046c19b0cf100f601e8d5d1abe00f601e805f0112025c04685b102510236474808c812f0004050408d811a233c0008135027e00f433c87d1207a017c044835907720f541e9891f0c06389c3fe823b022d023601e86790fb61c3402f8089011a02940588097007a017c044858d17f902c604b85a9007a017c5eb808d007a19e43ed870d00be0224052c7e5018e0ee430185a2811b)))) (q (q (ReplayFast.packedGroup 6 0xa40028071052a00f45e94029828e17dc0148017001619e43e98737004e0aa446488c71a4641dc0d68bb3047608f408e812509ae147c22d89710d96047c044802b17ed00a633c87d30362007c40c80170af619f40a387370fba009c014803d03da00b201ec06300861f22016cc6b002d00a62fb86790fa61cdc0a381ad023a007c0d88819002e00a46358070805719bc35480e307320c8409b835b05a2026c3a740298cf21f4c39b8147035a047400b8c6b17a5005e0a386790fa61cdc3e8801120ee005c2e9804e802f005c008802b0016009c00281470cf21f4c39b907704761d243ee81a715520a4401680630bee00a458a402d8016009c00286790fa61cdc0a3907704763c6c36585f717ee2324354803d01fa2f92015c00b0cf21f4c39b8147035a047400b81b1003e00446f28071024a00ac4b58bb50732059400a8196805719e43e98749028e00440d38ebd07721cdc0d68125004e06c400f8de50fba018c3e48f1512cd00a61ca806a802f19e43e98737028e07b400b402394de16040238023073214fc13c85b280470e1c0254017804e00b401480170056008c229803f0ed21fac03e8c7f01720a9c3b3403f801600fc016404b81e21da43478c7e807f0e640ae8279092a0e0c8e0811a804700b401180290b020dc2016c06d0022051c00586790fa6009c01f8437009617dc68a8061005a114c0028147001609841a2823b0cf21f4c3a487370fa206b403482390b8e18fc0278125034e25c404b8ebc80d30a444e640618cf21f4c0a38d15047617dc0d8801f002237943a487dd004e01840388bd300c6069c1c287c880c319e43ec86ed0b0228fc017848309ee3ef201fc6790fa6051c39b8ef1007e06bc00583690cf21f4c39b8147003e1da41cc828b00d246bc7d6822500c20d3c19b808480c30e647d6801f06d23fdc7a1810100c102167fb806180c210e422080cb05ba3f6a034c00b0ed20e6401386790fa6007c0a3873706d20aa413c8fad00c208940348fc11d523efc797843908820b7408080ca80d317dc0ca403f804e00fc1908216807f009c0a3834b102e19e43e981b1003e00446f2874918fe28fc03887c900d20b4414888e5007d01ae18e83b3052501a6190802680bb19e43ee8717228235a41c04027804e002c33c87d30bee01742ff806900020e5400d8737035224644f981ad0bfa02bc4e88581003e216c634822d13c61634712406980020e5400d86790fa61cdc0d4891920ee08ec35b812880bb17fc01385f700be281202dc0db0021013e32e8360804f000433c87dd0e2e013c2ff83b7004e016c2c0804100ba265479289a480bb013c013805b003e0edc2c08041136e19e43ee87170fb61c342ff806303f242ac6c5883707ee02341df83bd09b213f405f40278bfe19e43e98071004e1cdc02e8e9d1349017602785ff0cf2009c3ee871700ba3c944ca405d8cf20a543e9404f8cf21f740278001076e017406c832d0bee17fc1c9806314090176000805b825208ec33c87d30e6e41dc17c404f8bfe06f2026c2e1017d00e626891ab03ad00560078015007208341cc820502ca017441e40458f5a04a200ac039002a003c2578e2902ca0e6462f4015801e04c40228015049a0c74094809d083d00560078911001e00540178527040608244b780cf08d6318a00ac015008b00040228039001e19e43e986fd03ce01343ab8011009e20fc0ce8589026a1e9c09781fa809f19e43e981b10bfe013c2c489a513b604bc43c404f8cf21f4c0d88737026a086c3d3404d83ce0114690812c808b31a40074039801e31a403840278f9201c44cd882501e6276a010c021004e2cb4089805b041a071c01c402182260cd40138b2d182e00843f8804503e60494151834f002204f439d84d7174e1bcc382870d179a070468384b30341011608980210fe204f4694402180f601340088021008a02ac56f4045804e2cb41d98021008a01340088c1718522fb42c683971aca013c5e686b1029a11fa027c113004208dc614404d808a2fb40898027165a013426b8417179901366948027165a19f42bd8103076601ea022c04515be008405580110a4a30a41e58113009a15e4635811d0255013600f8113179a04bc83f812b0af60f0a022c027165a007c010811312de011433e8c69179a41fc1e1857b10f601ec30c83b3014234fa022cc69004230a40088c17022608dc5e640438766040a013c027022500e669e8d28804f008404f801107da30a4013813b0391009e010809f00220fb46148119034e27ec02782b90fe900866128cbd0042037c0088c25004e2cb40008a830bf627ec69e81e7009a3a3a010cc170072008428f857b00022a0c0138b2d00820edc02681ad01f21cea010c57b004e00045418bcd025e01041db80211dc22fb201cc011004e305c0008a830276010c042811d179a16046278bed19a63b0a013c07b184a0bdc56f809300022a0c19a802717da1aa400f804500723c6c14880e30a26088c2e68def0e9636941d4404580d615e42be8223002201a460b403991ee00e405c80cd0f1100e617b83250766000433d91e705a600e43d0811509ae249407b804501a900e647b91e7064a0ecc1698091003e0bdc56f800115061aa433d80110132069c2ee898900721e340e680bb01da039c0b48e5f01ee03d201cc2030151009e01c8011034e) (ReplayFast.packedGroup 6 0x24094800f004e142c00f8581000600643e1846d0071006600c8017001204a4225850b0d5e000c0038001235601f405983b70161006600b80090252003c0138001070e11c4019801e801300240078001002e0d9c001829b08e20a14141801f021a055c28583f08013003c11d828304da007c33c87d30fba1c5c0048fad0e6e002c00b8019069a0894092862f0c620cc4316801d0036304c4bf8c6900522f8a00ec003001627dc48b80291b6a277a00dc1250cf21f4c39b82250fba1c5c3ed870d0dfa001c06180170016006c594893f18d200a4365401ba15636040fc8d8b05760c1c2da84d90fae279a00cc003007d002639b86fd000e002c001800106a628a44cf8e150092025445f4003802e003c004866f0cf6000c094801b06421aa41ee80190afa22a42d287a5015a1e3400e850f01f5006600480030252003c33c87d3001619bc39b823b20ee01ca004c003025208ec000802a8007005c00780050006002400c801f0b02008c142822d0067142c08640238506000a00cc00b000e1fcc10a82831eed002600b800f000609141cc8785011615cc0638f428007005c2c080091f7a003c00284a70016000c0488379004600641cc87851f260874016c28b0245008e0078369003e04341bb827705120f1403b80b48033005c2c080091f7a0064011800f000a000403e80f101de1a0c2e2828d0181000e0048019002e19e43ec86ed003e160400080030066043c21b848108ae00b4100828d1c9500b63b4802c8067000c00b800f003209c42c080091f7a1d04011800107321e146b18e4b1baa09840a682c719be08e41c58a6f1d69000e00b858100123ef4011800f000a01b4001814d00660b2c016839904621e12019c01f06f20802016c0170b020024011800f000a007c003800b0b761fcc10a822d061d002600c801704e2003c33c87d90dda0da4002801f0552002c27b86a3007a10dc3b88483001200b47178277051200dc7198e3f043e28bc040402d8a160aa42538017003e003c00c8271000a1a8c01e843709ee19e43ec86ed0016010c24186230dba1c3c01984b714b600443ed870d0fa61d2400380010fe608547ae85b5048608840164009802e003c002800b0086006413886a3007a00242cc8771094e0aa40008e4b00760ed447480c08087006400b8271001e0014351803d0ee210dc27b86790fb21bb400f84a7055205d41cc8247090500f600b8271003e003c2c080011c5a3aec2a3810f0c82148c1cc82df030a055a00cc0170046003c002801f0b02001c000800b00320164225809d06da13442678379147a041400e818d0b7e1fca018ce2d11863ef414388ee8047005c011844b0d1201147da867f001e00142c0822d006201f41cc878504c2028430d80d08063005c2c0800f000a08b400f8031073202840864031802e16040078005045a007c003800b0142378c3f98215061d00961cc8007051e098409c802e8047005c2c0867f0d12003c002822d003e00046ba85470046044200dc00b0a71001e0038011001e009433c87d30e6e00041ca874900be005c19681ad023a036c2d08a5b034621c42818ebd1a7e0ee471c808f0705001e003800f072a009402f8001007a46ac358832b0036029c2b186790fa240f400b800b0b02007c0188c69036e08b403a80a3019100f6003800f0cf21f4c3cc8395004a005c000800b007a006c48b89ef1d8631a44ef403d8002003c1ca801b06561ac42b180070cf21f4481e805f002e002c0188c69036e3f7415d8e4c8063002c4bf83b11315001e00b86b3000e1442013c355002d001e285800f072a0da401283ed002e04a41cd81df1f8a0a14136827f1baa3eb44328fdb01ba001c0ca4025801e0ecc18e8679072a1f4c3a48025006208ec01382cf05260a448d782410631009e01281c7002e001402f80010016298c0438027026900c601281c70cf21f4c39b8017000a017c000800b021641dc5318087004f1d941dc8f14804b005c002805f0002002c012823b004e214471388f8804f0e5400b80050002358c0184025872a0ecc18e8001038600c431e8649059e0bec1934017802e009c00580251a46258a012c0271ab600940008071007a19e2012c0170002002c021896300360e54007401780e2002c00b8027000223ac0ce401780e2002c5e788b5004a2c248138659008e0aa41f287e518621b1c27381cb002d00960078399008e0c741d981c70f4e009400a8df8804b002c00f8071179e164433c87db0e1a22d45d8876518ae00947ed4047808601c433c8001007a003c005804313ae01c45e78027072a389c15c832b1fb5010e021812f004d010e3c78027804e00fe000832c804f0aa4000800b007e010c514802719d1010e01f8001001606a402183e50c0a29fa021c3b300860ee41418dfc808700fc00590bd0fa240f400081a900863c6c358800f014a0d0c1ca812d041a46bc174404382520aa4000800b1452009e00f80430a16009a021c00b000228a485e87dd0e2e1f6c386884d0cb204d470a81ff00a6164446b875d079202fa01fc0710016021a01ec00b179e1f2411a8a56805b273409a402b801633a471380ea805319e43e887930fb21bc41b4845d0aa2178c2f3855305d6096488a80fe804f1abc02e400b828e002c084401781c20132005c5f7002e15ec33e8147001619e43e987dd004e)) (q (ReplayFast.packedGroup 5 0x74004800d004a1ce2015c00b003a33140d1814a8043006c004800d001600741e081a7022e0c7a001c003004100a60018126804f000c166402580060f7a011c00310fd007e0018bac803b000c599401b80062f4200cc00315cd005e0018c1a802b000c483400f80062fd2006c003185d002e0078011000e00340d480150006003c008801718360024003800d035230bc0a8800b07be2b9c1cb8005018a2fd41dc8400802f000c003800d0352003c0088015024a039200ac1a71d1e075426d4013800607f2007c0030cfa001c1d986b100fe15ec0fe400b80060a8c3f84009800600840048b330d5a19ec099800300f607d40fe40098006002460d800306510026005800300420fb42d4812115ce00240a5400b800600040d4802107da16a409081f900ce0ee417280098346069c02d400780f6000e00b80090252003c2c08003000e000400c839900260bbc005828f0c4a0edc03f400b802e0024094801b089611240098015001e00641cc86790fb21bb400f85810016098463480310f66105200dc017001204a400780190b0238b400d82610f09006e00b8019001204a41138013001e0e6400f858100060a3c313822d0071004e00c80032356005400b80090252003c1cc806f001634f40098785043a3e4c0168e4a8027006400a8013000e002c44481f911c5005600b80090252003c00c83990b02001c00a801b0892112c00e906503120c2c2a0864105be2024860401d802e0024094858100320054001801b0896240c1bc800f0732007c00e828f0c4e043200ec017001204a4007801907320bbc2c080150006006c225890306f2112433c87d90dda007c003800100160984131827300621ecc48780bd005e009401a80b70a1a035c03a83b7054243f402081070106129418689fd0d2e0d7a00dc017001204a42c0801b045a003c1cc8157003d006e0048129002e160400191ab00f20de401e4013802e0024094800f0732007c2c080031eb231a41168f71003600e4188861d0c4e46ac13c8f791ece388c0098fac803700247ac801f00de000c00d85e1235609e4145801c803700247ac806f0006187431380a31ef23d9c0748e228033001c00580190fe6085400d8f76803b388c7b380551f59006e00b8009025200041c38581003636fc00d80070032085400587f3003e0a340c6401b800e006410a800b0fe60024094801f003612dc3b1828d061d006e00b80090252001c00c821500161fcc00f8581000600041468497076e028403280bb06c500660048129002e000c00380010032083c00d87451219006e00b8009025200041c380070d5e0064107820b000647bc4864019802e) (q (ReplayFast.packedGroup 3 0x44004800d001600741e08007002610040078051000a0082000c009001a002c00e8013000206a403187ef002a142c3578c6b1d4604746a54015800e004c005801d0012003400b801521d20064002800e8043005400c401b8bfa000a00ac01700160074004800d0cce008c01580268027001c005801d004a005c0fc802d0042004400d8009001a005400180130af6126c79282bf0eb6003c37e82950a4a06a412480290719009618f8009001a002c00e83c10042004400d802500c6045c3c881a319ca4314007402d8042004400d8009001600740068019078e00040d48025005a015c00b800f0aee1494095402d8016) (ReplayFast.packedGroup 0 0x85f70005000600d801f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34340 : (runProg 6 (evenMask 217) (s34340,get4 s34340 0) p34340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h28 h29 h30 h44 h46 h54 h64 h78 h84 h93 h108 h111 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s34340 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3992,(R Z7753 u28 28),(R u1 Z5 1)⟩,⟨Z783,(R Z5306 u115 115),Z783,Z783⟩,⟨Z1639,Z5822,Z1639,Z1639⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6892,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4437,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1010 84),(R (R Z5404 u114 114) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6112,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u126 Z3198 126),Z7070,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4702 u115 115) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),Z5600,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2053 u56 56),(R Z6364 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3456,(R Z7262 u111 111),Z3456,Z3456⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4885 u117 117),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1385,(R (R Z5701 u100 100) u115 115),Z1385,Z1385⟩,⟨(R u126 Z2391 126),Z6632,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3670,(R (R Z7479 u44 44) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4204,(R (R Z7814 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),Z5341,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2914 120),Z6934,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4489 u100 100) u114 114),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1072 u117 117),(R (R Z5448 u100 100) u114 114),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1921 u117 117),Z6176,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z3258 u111 111),Z7101,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u14 Z447 14),Z4788,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5631,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u121 Z2117 121),Z6428,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3519,Z7308,Z3519,Z3519⟩⟩,⟨⟨(R Z598 u108 108),(R Z5204 u117 117),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1437 84),(R Z5734 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2424,(R (R Z6698 u44 44) u108 108),Z2424,Z2424⟩,⟨Z3752,(R (R Z7557 u44 44) u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4264,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z885 u20 20),(R Z5362 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1728,Z5984,Z1728,Z1728⟩,⟨(R u121 Z2956 121),(R Z6992 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4595,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1104,(R Z5475 u114 114),Z1104,Z1104⟩,⟨Z1961,Z6236,Z1961,Z1961⟩,⟨Z3323,(R Z7130 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z488 u78 78),(R Z4834 u117 117),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u121 Z1270 121),(R (R Z5657 u100 100) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2185 u108 108),Z6492,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3574,(R Z7356 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R Z5250 u100 100),(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R u29 Z1557 29),Z5767,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2504 u111 111),(R (R Z6789 u44 44) u108 108),(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3825,(R Z7644 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4328,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z945 84),Z5382,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1782,Z6048,Z1782,Z1782⟩,⟨(R u57 Z3029 57),Z7040,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4650 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R Z5498 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z6300,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3382,Z7181,Z3382,Z3382⟩⟩,⟨⟨Z525,Z4860,Z525,Z525⟩,⟨Z1337,(R (R Z5678 u100 100) u124 124),Z1337,Z1337⟩,⟨(R Z2241 u111 111),(R (R (R Z6554 u28 28) u44 44) u108 108),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3619,(R (R Z7419 u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z745 71),(R Z5280 u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1600 u93 93),Z5795,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2633,Z6863,Z2633,Z2633⟩,⟨Z3868,(R (R Z7708 u44 44) u108 108),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4012,(R (R Z7760 u28 28) u111 111),(R u1 Z13 1)⟩,⟨Z801,Z5314,Z801,Z801⟩,⟨Z1649,(R (R Z5828 u115 115) u117 117),Z1649,Z1649⟩,⟨Z2838,Z6900,Z2838,Z2838⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4448 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5410 u115 115) u124 124),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1876,Z6122,Z1876,Z1876⟩,⟨(R u126 Z3203 126),Z7075,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4718 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u20 20),(R Z5611 u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u120 Z2064 120),Z6380,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3472,(R (R Z7283 u44 44) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z577,(R (R Z4892 u114 114) u124 124),Z577,Z577⟩,⟨Z1391,(R Z5713 u117 117),Z1391,Z1391⟩,⟨Z2404,(R Z6644 u111 111),Z2404,Z2404⟩,⟨Z3707,Z7505,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4224,(R (R (R Z7837 u44 44) u108 108) u111 111),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R Z5346 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),(R (R Z5862 u114 114) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6940,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4498 u100 100) u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1076,Z5455,Z1076,Z1076⟩,⟨Z1925,Z6192,Z1925,Z1925⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7108 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z456,(R Z4794 u115 115),Z456,Z456⟩,⟨(R u84 Z1225 84),(R (R Z5638 u114 114) u115 115),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2125 121),(R Z6440 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3545,Z7325,Z3545,Z3545⟩⟩,⟨⟨(R u29 Z615 29),(R Z5216 u114 114),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5742 u114 114),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2454,Z6725,Z2454,Z2454⟩,⟨Z3757,(R (R Z7584 u44 44) u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4284,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z895,Z5366,Z895,Z895⟩,⟨Z1743,Z6000,Z1743,Z1743⟩,⟨(R u121 Z2960 121),(R Z6996 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4608 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1114,Z5481,Z1114,Z1114⟩,⟨(R Z1971 u118 118),Z6252,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3337,Z7146,Z3337,Z3337⟩⟩,⟨⟨(R Z492 u78 78),(R Z4841 u100 100),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1282 u93 93),(R Z5662 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2189,Z6506,Z2189,Z2189⟩,⟨Z3591,Z7370,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5256 u100 100) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1562,Z5773,Z1562,Z1562⟩,⟨(R u57 Z2509 57),Z6823,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3837,Z7667,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4345 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z998 84),Z5390,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1791,(R Z6064 u28 28),Z1791,Z1791⟩,⟨(R u57 Z3033 57),Z7046,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4666 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),(R Z5505 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),Z6316,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3388,(R Z7192 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z538,(R Z4866 u124 124),Z538,Z538⟩,⟨Z1341,(R (R Z5683 u100 100) u117 117),Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),Z6572,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3642,Z7437,Z3642,Z3642⟩⟩,⟨⟨(R u14 Z759 14),(R Z5288 u117 117),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1604,(R (R Z5802 u114 114) u115 115),Z1604,Z1604⟩,⟨(R u54 Z2720 54),(R Z6871 u111 111),(R u54 Z2720 54),(R u54 Z2720 54)⟩,⟨Z3882,(R (R Z7723 u44 44) u108 108),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4024,(R (R Z7772 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R Z805 u78 78),Z5319,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1654,(R Z5837 u124 124),Z1654,Z1654⟩,⟨(R Z2848 u56 56),Z6917,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z247,(R Z4461 u124 124),Z247,Z247⟩,⟨Z1023,(R Z5417 u124 124),Z1023,Z1023⟩,⟨Z1893,(R Z6130 u28 28),Z1893,Z1893⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7083,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4772 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5617,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R Z2078 u100 100),Z6400,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3495,Z7294,Z3495,Z3495⟩⟩,⟨⟨Z584,(R Z4900 u117 117),Z584,Z584⟩,⟨(R u84 Z1422 84),(R Z5719 u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2409,(R (R Z6660 u44 44) u108 108),Z2409,Z2409⟩,⟨Z3715,(R (R Z7518 u44 44) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z35,(R Z4238 u117 117),Z35,Z35⟩,⟨(R u65 Z851 65),Z5351,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),Z5956,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2947 57),Z6964,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4560,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R Z5460 u117 117),Z1082,Z1082⟩,⟨(R u54 Z1934 54),Z6206,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z7114 u44 44) u108 108),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z469,Z4800,Z469,Z469⟩,⟨Z1235,(R (R Z5643 u115 115) u117 117),Z1235,Z1235⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6460,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3550,Z7334,Z3550,Z3550⟩⟩,⟨⟨(R Z651 u93 93),Z5236,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u126 Z1539 126),(R Z5755 u114 114),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6744 u44 44) u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3763,Z7612,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4292 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z907,Z5372,Z907,Z907⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z6014 u44 44) u108 108),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 Z2964 121),(R (R Z7005 u44 44) u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z334,(R Z4628 u114 114),Z334,Z334⟩,⟨(R Z1125 u118 118),(R Z5486 u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1976 u118 118),Z6268,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3352,(R (R Z7159 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z503,(R Z4848 u100 100),Z503,Z503⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5668 u100 100) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2210 u44 44),(R (R Z6518 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3606,(R (R Z7379 u44 44) u108 108),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z720 7),(R Z5264 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1578,(R (R Z5784 u117 117) u124 124),Z1578,Z1578⟩,⟨(R u54 Z2566 54),(R Z6842 u28 28),(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3858,(R Z7675 u111 111),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4354 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1002 84),(R Z5395 u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1815 u100 100) u115 115),Z6076,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u121 Z3060 121),Z7054,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4680 u114 114) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),(R Z5589 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),Z6332,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3425,(R (R Z7211 u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨Z544,(R Z4872 u117 117),Z544,Z544⟩,⟨(R Z1364 u28 28),(R (R Z5689 u100 100) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2345 u111 111),(R (R Z6586 u44 44) u108 108),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3651,(R Z7446 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u14 Z770 14),(R Z5293 u115 115),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5807 u115 115) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2726 54),Z6884,(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z3895,(R Z7741 u28 28),Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4042 u124 124),(R (R (R Z7791 u44 44) u108 108) u111 111),(R u65 Z22 65)⟩,⟨Z809,(R Z5323 u117 117),Z809,Z809⟩,⟨Z1658,(R Z5842 u114 114),Z1658,Z1658⟩,⟨(R (R Z2877 u115 115) u117 117),Z6923,(R (R Z2877 u115 115) u117 117),(R (R Z2877 u115 115) u117 117)⟩⟩,⟨⟨Z286,Z4468,Z286,Z286⟩,⟨(R u29 Z1038 29),(R Z5439 u117 117),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1899,(R (R Z6154 u44 44) u108 108),Z1899,Z1899⟩,⟨(R (R Z3232 u61 61) u64 64),Z7095,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4780 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5626 u114 114),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u57 Z2095 57),Z6416,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3503,Z7298,Z3503,Z3503⟩⟩,⟨⟨(R Z594 u108 108),Z5197,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1428 84),(R Z5728 u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2415,(R Z6680 u111 111),Z2415,Z2415⟩,⟨Z3735,(R (R Z7548 u44 44) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4252,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,(R Z5355 u100 100),Z859,Z859⟩,⟨Z1715,Z5968,Z1715,Z1715⟩,⟨(R u121 Z2952 121),Z6976,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4570 u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u54 Z1089 54),(R Z5467 u114 114),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1952,(R (R Z6218 u44 44) u108 108),Z1952,Z1952⟩,⟨Z3319,Z7122,Z3319,Z3319⟩⟩,⟨⟨Z481,Z4812,Z481,Z481⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5653 u100 100),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6472,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3566,Z7346,Z3566,Z3566⟩⟩,⟨⟨(R u14 Z663 14),Z5246,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1553,(R Z5762 u114 114),Z1553,Z1553⟩,⟨Z2500,Z6773,Z2500,Z2500⟩,⟨Z3818,(R (R Z7623 u44 44) u108 108),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z87,(R Z4306 u124 124),Z87,Z87⟩,⟨(R Z938 u20 20),(R Z5377 u115 115),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1768,Z6032,Z1768,Z1768⟩,⟨(R u57 Z3019 57),(R (R (R Z7031 u44 44) u108 108) u111 111),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4644 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1129,(R Z5492 u124 124),Z1129,Z1129⟩,⟨(R u7 Z1986 7),(R (R Z6280 u44 44) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3372,(R (R Z7169 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z518,(R Z4853 u114 114),Z518,Z518⟩,⟨Z1322,(R Z5673 u100 100),Z1322,Z1322⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6536 u28 28),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3614,(R Z7401 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z733 71),(R Z5273 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1588,(R Z5790 u114 114),Z1588,Z1588⟩,⟨Z2625,(R Z6847 u28 28),Z2625,Z2625⟩,⟨Z3862,(R Z7691 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4364 u124 124),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5399 u117 117),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1822,(R Z6092 u111 111),Z1822,Z1822⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7059,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4692 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),(R (R Z5596 u100 100) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2035,Z6348,Z2035,Z2035⟩,⟨Z3437,Z7241,Z3437,Z3437⟩⟩,⟨⟨Z548,(R Z4879 u117 117),Z548,Z548⟩,⟨Z1373,(R (R (R Z5694 u100 100) u114 114) u117 117),Z1373,Z1373⟩,⟨(R u126 Z2380 126),Z6612,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3661,(R Z7452 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u14 Z774 14),(R (R Z5299 u114 114) u117 117),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1633,(R Z5817 u114 114),Z1633,Z1633⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6888,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨(R Z3967 u124 124),(R (R Z7745 u28 28) u111 111),(R Z3967 u124 124),(R Z3967 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3997,(R Z7754 u28 28),(R u1 Z6 1)⟩,⟨Z790,(R (R Z5308 u117 117) u124 124),Z790,Z790⟩,⟨Z1640,(R (R Z5824 u114 114) u117 117),Z1640,Z1640⟩,⟨Z2825,Z6893,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4440,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5406 u114 114) u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6116,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u126 Z3199 126),Z7071,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4704 u115 115) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1177,Z5601,Z1177,Z1177⟩,⟨(R Z2054 u56 56),Z6368,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3458,(R (R Z7268 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z573,(R Z4887 u124 124),Z573,Z573⟩,⟨Z1388,(R (R (R Z5703 u100 100) u117 117) u124 124),Z1388,Z1388⟩,⟨(R Z2396 u78 78),Z6636,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3689,Z7494,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4212,(R (R Z7823 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),Z5342,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),(R (R Z5856 u114 114) u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6936 u28 28),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨Z296,(R (R Z4490 u100 100) u114 114),Z296,Z296⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5450 u100 100) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1922 u117 117),Z6180,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3259,(R (R Z7103 u44 44) u108 108),Z3259,Z3259⟩⟩,⟨⟨Z450,Z4791,Z450,Z450⟩,⟨Z1222,(R Z5632 u114 114),Z1222,Z1222⟩,⟨(R u121 Z2119 121),Z6432,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3521,(R Z7310 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z599,(R Z5206 u124 124),Z599,Z599⟩,⟨(R Z1443 u124 124),Z5737,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2425,(R (R Z6700 u44 44) u108 108),Z2425,Z2425⟩,⟨Z3753,(R (R (R Z7561 u44 44) u108 108) u111 111),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4274,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),Z5363,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1729,Z5988,Z1729,Z1729⟩,⟨(R u121 Z2957 121),(R Z6993 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4600 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1105,(R Z5476 u115 115),Z1105,Z1105⟩,⟨Z1963,Z6240,Z1963,Z1963⟩,⟨Z3325,(R Z7132 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z489 u78 78),(R Z4836 u124 124),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u121 Z1271 121),(R (R Z5658 u100 100) u115 115),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2186 u108 108),(R Z6496 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3575,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z705,(R Z5251 u100 100),Z705,Z705⟩,⟨Z1558,(R Z5768 u114 114),Z1558,Z1558⟩,⟨(R (R Z2505 u108 108) u111 111),Z6800,(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,⟨Z3830,(R Z7646 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4330,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z948 84),(R Z5384 u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1787,Z6052,Z1787,Z1787⟩,⟨(R u57 Z3030 57),Z7041,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4652 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),(R (R Z5499 u115 115) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z6304,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3384,Z7182,Z3384,Z3384⟩⟩,⟨⟨Z526,(R Z4862 u114 114),Z526,Z526⟩,⟨Z1338,(R Z5679 u100 100),Z1338,Z1338⟩,⟨Z2295,(R (R (R Z6556 u28 28) u44 44) u108 108),Z2295,Z2295⟩,⟨Z3620,(R Z7424 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z748 71),(R Z5281 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1601 u93 93),(R Z5796 u114 114),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2634 u52 52),(R (R Z6865 u44 44) u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3875,Z7712,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4014,(R Z7762 u28 28),(R u1 Z15 1)⟩,⟨Z802,Z5316,Z802,Z802⟩,⟨Z1651,(R Z5831 u115 115),Z1651,Z1651⟩,⟨Z2839,Z6901,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4453 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5411 u115 115),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1879,Z6124,Z1879,Z1879⟩,⟨(R u126 Z3205 126),Z7076,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4720 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5613 u117 117),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u120 Z2070 120),Z6384,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3488,(R (R (R Z7287 u44 44) u108 108) u111 111),Z3488,Z3488⟩⟩,⟨⟨Z578,(R Z4893 u114 114),Z578,Z578⟩,⟨Z1392,(R Z5715 u124 124),Z1392,Z1392⟩,⟨Z2406,Z6652,Z2406,Z2406⟩,⟨Z3708,Z7506,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4231 u114 114),(R (R Z7839 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R Z5347 u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R (R (R Z5864 u115 115) u117 117) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2940 57),(R (R Z6942 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4532 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,Z5456,Z1077,Z1077⟩,⟨(R u54 Z1927 54),(R Z6196 u28 28),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u126 Z3293 126),Z7109,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u14 Z457 14),(R Z4795 u117 117),(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z5639 u114 114) u117 117),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u121 Z2126 121),Z6448,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3546,(R (R Z7328 u44 44) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5218 u117 117),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5746 u115 115),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2463,(R (R Z6727 u44 44) u108 108),Z2463,Z2463⟩,⟨Z3759,(R Z7590 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4288,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z901 84),(R Z5367 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1756,Z6004,Z1756,Z1756⟩,⟨(R u121 Z2961 121),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4614 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1116,(R Z5482 u114 114),Z1116,Z1116⟩,⟨(R Z1973 u118 118),(R Z6256 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3339,(R (R Z7148 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z493,(R (R Z4843 u100 100) u114 114),Z493,Z493⟩,⟨Z1288,(R Z5664 u100 100),Z1288,Z1288⟩,⟨Z2200,Z6508,Z2200,Z2200⟩,⟨Z3593,(R (R Z7373 u44 44) u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z714 7),Z5258,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u29 Z1566 29),(R (R Z5775 u114 114) u117 117),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u57 Z2512 57),(R (R Z6835 u44 44) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3840,(R (R Z7669 u44 44) u108 108),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4347 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z999 84),(R Z5391 u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1802,Z6068,Z1802,Z1802⟩,⟨(R u57 Z3034 57),Z7047,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4670,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R Z5508 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),Z6320,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3390,Z7195,Z3390,Z3390⟩⟩,⟨⟨Z540,Z4867,Z540,Z540⟩,⟨Z1355,(R (R Z5685 u100 100) u124 124),Z1355,Z1355⟩,⟨(R Z2321 u61 61),Z6576,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3644,(R (R Z7440 u44 44) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u14 Z762 14),(R Z5290 u124 124),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R Z1605 u93 93),(R (R Z5803 u114 114) u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u54 Z2722 54),(R (R Z6874 u44 44) u108 108),(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3883,(R (R (R Z7727 u44 44) u108 108) u111 111),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4026 u114 114),(R (R Z7778 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R Z806 u78 78),Z5320,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1655,(R (R Z5838 u114 114) u115 115),Z1655,Z1655⟩,⟨(R Z2850 u56 56),Z6918,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4462 u124 124),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 Z1025 29),(R Z5431 u100 100),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z1894,Z6136,Z1894,Z1894⟩,⟨Z3211,Z7084,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z427 65),Z4773,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),(R Z5619 u114 114),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2083,Z6404,Z2083,Z2083⟩,⟨Z3498,Z7295,Z3498,Z3498⟩⟩,⟨⟨Z586,(R Z4903 u124 124),Z586,Z586⟩,⟨Z1423,(R Z5721 u117 117),Z1423,Z1423⟩,⟨Z2411,(R Z6664 u111 111),Z2411,Z2411⟩,⟨Z3716,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4240 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),(R Z5352 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),Z5958,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6967 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z4562,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u54 Z1083 54),Z5463,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1937,Z6208,Z1937,Z1937⟩,⟨(R u126 Z3306 126),Z7119,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z470,(R Z4807 u114 114),Z470,Z470⟩,⟨(R u57 Z1239 57),(R (R Z5648 u117 117) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6464,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3551,Z7337,Z3551,Z3551⟩⟩,⟨⟨(R u14 Z653 14),Z5239,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u126 Z1541 126),(R Z5757 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6754 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3764,(R (R Z7614 u44 44) u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4294 u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z915 u114 114),Z5374,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z6016 u44 44) u108 108),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7018 u44 44) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4630 u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1126 u118 118),Z5487,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1977,Z6270,Z1977,Z1977⟩,⟨Z3353,Z7162,Z3353,Z3353⟩⟩,⟨⟨Z514,Z4849,Z514,Z514⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5670 u100 100) u124 124),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2213 u44 44),(R (R Z6520 u44 44) u108 108),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3609,Z7383,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z722 7),(R Z5266 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1584,(R Z5785 u117 117),Z1584,Z1584⟩,⟨(R u54 Z2567 54),(R Z6843 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3859,Z7677,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z163,(R Z4355 u117 117),Z163,Z163⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5396,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1816 u100 100) u115 115),Z6080,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7056,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4686 u114 114) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),(R Z5590 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),(R (R Z6334 u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3427,(R (R Z7223 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z545,Z4875,Z545,Z545⟩,⟨(R Z1365 u28 28),(R (R Z5691 u100 100) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2346,(R (R Z6588 u44 44) u108 108),Z2346,Z2346⟩,⟨Z3654,(R Z7447 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R u14 Z771 14),(R Z5294 u117 117),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5810 u115 115),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2729 54),Z6885,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3915,(R Z7742 u28 28),Z3915,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4044 u124 124),(R (R Z7799 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R Z810 u78 78),(R Z5325 u124 124),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1659,(R (R Z5848 u117 117) u124 124),Z1659,Z1659⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6925,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨Z289,(R Z4477 u100 100),Z289,Z289⟩,⟨(R u29 Z1041 29),(R Z5441 u124 124),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z1902,(R Z6160 u111 111),Z1902,Z1902⟩,⟨(R (R Z3233 u61 61) u64 64),Z7096,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z436,(R Z4782 u124 124),Z436,Z436⟩,⟨(R u120 Z1217 120),(R Z5627 u115 115),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2097 57),Z6420,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3505,Z7300,Z3505,Z3505⟩⟩,⟨⟨(R Z595 u108 108),Z5198,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1431 84),(R Z5730 u124 124),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2417,Z6688,Z2417,Z2417⟩,⟨Z3737,Z7552,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4254,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,(R (R Z5357 u100 100) u114 114),Z864,Z864⟩,⟨Z1723,Z5972,Z1723,Z1723⟩,⟨(R u121 Z2953 121),(R (R Z6978 u44 44) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4576 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u54 Z1092 54),(R Z5469 u117 117),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1954,(R (R Z6220 u44 44) u108 108),Z1954,Z1954⟩,⟨Z3320,(R (R Z7124 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z482,Z4828,Z482,Z482⟩,⟨(R u57 (R u29 Z1253 29) 57),(R Z5654 u100 100),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2171,Z6476,Z2171,Z2171⟩,⟨Z3569,(R (R Z7349 u44 44) u108 108),Z3569,Z3569⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R Z5247 u100 100),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R u29 Z1554 29),(R Z5763 u115 115),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2501 u108 108) u111 111),(R (R Z6775 u44 44) u108 108),(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,⟨Z3821,(R (R (R Z7627 u44 44) u108 108) u111 111),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z88,(R Z4308 u124 124),Z88,Z88⟩,⟨(R Z940 u20 20),(R Z5378 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1771,Z6036,Z1771,Z1771⟩,⟨(R u57 Z3020 57),(R (R Z7033 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4645,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R (R Z5494 u114 114) u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R Z6284 u111 111),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3373,Z7176,Z3373,Z3373⟩⟩,⟨⟨Z519,(R Z4855 u117 117),Z519,Z519⟩,⟨Z1326,(R (R Z5674 u100 100) u114 114),Z1326,Z1326⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6544 u28 28),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3615,Z7405,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z736 71),Z5276,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1589,(R Z5791 u115 115),Z1589,Z1589⟩,⟨Z2629,(R (R Z6852 u44 44) u108 108),Z2629,Z2629⟩,⟨Z3863,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4367,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1007 84),(R Z5401 u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1825,Z6100,Z1825,Z1825⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7062,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z386,(R (R Z4693 u115 115) u117 117),Z386,Z386⟩,⟨(R u71 Z1171 71),(R Z5597 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,Z6352,Z2041,Z2041⟩,⟨Z3451,(R (R Z7244 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z551,(R Z4881 u124 124),Z551,Z551⟩,⟨Z1375,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1375,Z1375⟩,⟨(R u126 Z2382 126),(R (R Z6614 u44 44) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3663,(R (R Z7464 u44 44) u108 108),Z3663,Z3663⟩⟩,⟨⟨Z775,(R (R Z5301 u114 114) u124 124),Z775,Z775⟩,⟨Z1635,(R Z5818 u115 115),Z1635,Z1635⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6889,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z3984,(R Z7749 u28 28),Z3984,Z3984⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4008,(R (R (R Z7755 u28 28) u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z791,(R Z5309 u117 117),Z791,Z791⟩,⟨Z1642,(R (R Z5826 u114 114) u124 124),Z1642,Z1642⟩,⟨Z2836,Z6895,Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4444,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5407 u114 114),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1871,Z6118,Z1871,Z1871⟩,⟨(R u126 Z3200 126),(R Z7072 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4715 u117 117) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1182,(R Z5602 u114 114),Z1182,Z1182⟩,⟨(R Z2055 u56 56),Z6372,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3469,(R (R Z7274 u44 44) u108 108),Z3469,Z3469⟩⟩,⟨⟨Z574,Z4888,Z574,Z574⟩,⟨Z1389,(R (R Z5704 u100 100) u117 117),Z1389,Z1389⟩,⟨Z2402,(R (R Z6638 u44 44) u108 108),Z2402,Z2402⟩,⟨Z3691,(R (R Z7497 u44 44) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4213,(R (R (R Z7827 u44 44) u108 108) u111 111),(R u65 Z29 65)⟩,⟨(R u1 Z825 1),Z5344,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),(R (R (R Z5858 u114 114) u117 117) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6937,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4491 u100 100) u114 114),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5453 u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1923 u117 117),Z6184,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z3260 u111 111),Z7106,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u14 Z452 14),Z4792,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u120 Z1223 120),(R Z5634 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2121 121),(R (R Z6434 u44 44) u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3524,Z7314,Z3524,Z3524⟩⟩,⟨⟨(R u29 (R u14 Z605 14) 29),Z5207,(R u29 (R u14 Z605 14) 29),(R u29 (R u14 Z605 14) 29)⟩,⟨(R u29 Z1458 29),(R (R Z5739 u114 114) u117 117),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨Z2426,(R Z6708 u111 111),Z2426,Z2426⟩,⟨Z3754,Z7572,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4276,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z891 84),Z5364,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1734,(R Z5992 u28 28),Z1734,Z1734⟩,⟨(R u121 Z2958 121),(R Z6994 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4602 u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,(R Z5477 u117 117),Z1108,Z1108⟩,⟨Z1965,Z6244,Z1965,Z1965⟩,⟨Z3326,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z490,Z4837,Z490,Z490⟩,⟨(R u121 Z1276 121),(R (R Z5659 u100 100) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2187,Z6500,Z2187,Z2187⟩,⟨Z3579,(R (R Z7366 u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5252 u100 100) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1559,(R Z5770 u117 117),Z1559,Z1559⟩,⟨(R Z2506 u108 108),(R (R Z6802 u44 44) u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3833,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4340,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z969 u115 115),(R Z5386 u117 117),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1788,Z6056,Z1788,Z1788⟩,⟨(R u57 Z3031 57),(R Z7043 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4654 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R Z5502 u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z6308,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3385,(R (R Z7184 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z529,(R Z4863 u115 115),Z529,Z529⟩,⟨Z1339,(R Z5680 u100 100),Z1339,Z1339⟩,⟨Z2310,(R (R Z6560 u28 28) u111 111),Z2310,Z2310⟩,⟨Z3632,Z7428,Z3632,Z3632⟩⟩,⟨⟨(R Z754 u111 111),(R Z5286 u114 114),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1602 u93 93),(R Z5798 u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R Z2635 u52 52),Z6869,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3880,(R (R Z7714 u44 44) u108 108),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4020,(R (R (R (R Z7763 u28 28) u44 44) u108 108) u111 111),(R u1 Z16 1)⟩,⟨Z803,Z5317,Z803,Z803⟩,⟨Z1652,(R (R Z5833 u117 117) u124 124),Z1652,Z1652⟩,⟨Z2840,Z6910,Z2840,Z2840⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4455 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5413 u117 117) u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1885,Z6126,Z1885,Z1885⟩,⟨(R u126 Z3206 126),(R (R Z7078 u44 44) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4730 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5615 u124 124),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u120 Z2072 120),(R (R Z6386 u44 44) u108 108),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3489,(R (R Z7289 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z580,(R (R Z4894 u115 115) u117 117),Z580,Z580⟩,⟨Z1393,Z5716,Z1393,Z1393⟩,⟨Z2407,Z6656,Z2407,Z2407⟩,⟨Z3710,(R Z7512 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4232 u114 114),(R (R (R Z7843 u44 44) u108 108) u111 111),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z5348 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),(R (R Z5868 u115 115) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2941 57),Z6953,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4540 u117 117),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1079,(R Z5458 u114 114),Z1079,Z1079⟩,⟨Z1928,Z6200,Z1928,Z1928⟩,⟨(R u126 Z3294 126),Z7110,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u14 Z458 14),(R Z4797 u124 124),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z5641 u114 114) u124 124),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u121 Z2128 121),Z6452,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3547,Z7332,Z3547,Z3547⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z5221,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R Z5748 u117 117) u124 124),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6738 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3760,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4289 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z902 84),(R Z5369 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6008,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 Z2962 121),(R (R Z6998 u28 28) u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4616 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1119,(R Z5483 u115 115),Z1119,Z1119⟩,⟨(R Z1974 u118 118),Z6260,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3341,Z7151,Z3341,Z3341⟩⟩,⟨⟨Z496,(R (R Z4845 u100 100) u117 117),Z496,Z496⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5665 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2202,Z6512,Z2202,Z2202⟩,⟨Z3595,Z7377,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z716 7),Z5260,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u29 Z1568 29),(R (R Z5777 u114 114) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u57 Z2518 57),(R Z6840 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3841,Z7673,Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z141,(R Z4348 u114 114),Z141,Z141⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5392 u115 115),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1813 u100 100),Z6072,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z3056 121),(R (R Z7049 u44 44) u108 108),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4675 u114 114) u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),(R Z5587 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),Z6324,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3422,(R (R Z7198 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z541,Z4868,Z541,Z541⟩,⟨Z1358,(R Z5686 u100 100),Z1358,Z1358⟩,⟨(R Z2342 u111 111),Z6580,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3645,(R Z7444 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z768,Z5291,Z768,Z768⟩,⟨Z1606,(R (R Z5805 u114 114) u124 124),Z1606,Z1606⟩,⟨(R u54 Z2723 54),(R (R (R Z6878 u44 44) u108 108) u111 111),(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3885,(R (R Z7729 u44 44) u108 108),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4028 u114 114),(R (R Z7783 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R Z807 u78 78),(R Z5321 u114 114),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1656,(R (R Z5839 u114 114) u117 117),Z1656,Z1656⟩,⟨(R u120 Z2859 120),Z6920,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z270,(R Z4464 u124 124),Z270,Z270⟩,⟨(R u29 Z1028 29),Z5435,(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨Z1895,Z6138,Z1895,Z1895⟩,⟨Z3230,Z7088,Z3230,Z3230⟩⟩,⟨⟨(R u65 Z428 65),Z4774,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1212 120),(R Z5621 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2086 57),Z6408,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3500,Z7296,Z3500,Z3500⟩⟩,⟨⟨Z589,Z5195,Z589,Z589⟩,⟨(R u84 Z1425 84),Z5724,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2412,Z6672,Z2412,Z2412⟩,⟨Z3722,Z7532,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4248 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R Z5353 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,Z5960,Z1706,Z1706⟩,⟨(R u121 Z2949 121),Z6971,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4565 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u54 Z1086 54),Z5465,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u54 Z1940 54),Z6212,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3317,Z7120,Z3317,Z3317⟩⟩,⟨⟨Z476,(R Z4809 u117 117),Z476,Z476⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5649 u117 117),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6468,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3563,(R (R Z7339 u44 44) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u14 Z654 14),(R Z5241 u114 114),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u126 Z1544 126),Z5760,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6758,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3776,Z7617,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4298 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,Z5375,Z917,Z917⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6020 u111 111),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7023 u44 44) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4633 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1127 u118 118),(R Z5488 u114 114),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1981 7),Z6272,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3355,(R (R Z7163 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z515,Z4851,Z515,Z515⟩,⟨Z1317,(R Z5671 u100 100),Z1317,Z1317⟩,⟨Z2235,(R Z6524 u111 111),Z2235,Z2235⟩,⟨Z3610,(R (R Z7384 u44 44) u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z723 7),Z5267,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1585,(R Z5788 u124 124),Z1585,Z1585⟩,⟨(R u54 Z2579 54),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3860,(R (R (R Z7682 u44 44) u108 108) u111 111),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4356 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1004 84),(R Z5397 u114 114),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1817 u115 115),Z6084,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7057,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4687 u114 114) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),(R (R Z5592 u100 100) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2024 u111 111),(R (R Z6336 u44 44) u108 108),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3428,Z7232,Z3428,Z3428⟩⟩,⟨⟨Z546,Z4876,Z546,Z546⟩,⟨Z1370,(R Z5692 u100 100),Z1370,Z1370⟩,⟨(R Z2347 u111 111),(R Z6592 u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3656,(R Z7448 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u14 Z772 14),(R Z5296 u124 124),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5812 u117 117) u124 124),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2735,Z6886,Z2735,Z2735⟩,⟨Z3939,(R Z7743 u28 28),Z3939,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4192,(R (R Z7808 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z811,Z5326,Z811,Z811⟩,⟨(R u1 Z1663 1),(R Z5852 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6926,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z292,(R Z4479 u100 100),Z292,Z292⟩,⟨Z1046,(R Z5443 u100 100),Z1046,Z1046⟩,⟨Z1919,Z6168,Z1919,Z1919⟩,⟨(R (R Z3234 u61 61) u64 64),Z7099,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z440,Z4786,Z440,Z440⟩,⟨(R u84 Z1219 84),(R Z5628 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2112 121),Z6422,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3506,Z7301,Z3506,Z3506⟩⟩,⟨⟨(R Z596 u108 108),Z5200,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1432,Z5731,Z1432,Z1432⟩,⟨Z2418,(R (R (R Z6690 u44 44) u108 108) u111 111),Z2418,Z2418⟩,⟨Z3739,(R (R Z7553 u44 44) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4256,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z873,(R (R Z5359 u100 100) u117 117),Z873,Z873⟩,⟨Z1724,Z5976,Z1724,Z1724⟩,⟨(R u121 Z2954 121),Z6985,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4584 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u54 Z1095 54),(R Z5471 u124 124),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1957,(R Z6224 u111 111),Z1957,Z1957⟩,⟨Z3321,Z7127,Z3321,Z3321⟩⟩,⟨⟨Z486,Z4830,Z486,Z486⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z5655 u100 100),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2180,(R (R Z6480 u44 44) u108 108),Z2180,Z2180⟩,⟨Z3570,(R Z7353 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R Z5248 u100 100),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R u29 Z1555 29),(R Z5764 u117 117),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2502 u108 108) u111 111),(R Z6783 u28 28),(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,⟨Z3823,(R (R Z7629 u44 44) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4319,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),(R Z5380 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1773,Z6040,Z1773,Z1773⟩,⟨(R u57 Z3021 57),Z7037,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4646,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R (R Z5495 u114 114) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z6292,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3375,(R Z7178 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z522,(R Z4857 u124 124),Z522,Z522⟩,⟨Z1328,(R (R Z5675 u100 100) u115 115),Z1328,Z1328⟩,⟨(R Z2239 u108 108),(R Z6548 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3616,(R (R Z7407 u44 44) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z739 71),Z5277,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1597,(R Z5792 u117 117),Z1597,Z1597⟩,⟨Z2630,Z6857,Z2630,Z2630⟩,⟨Z3864,(R (R Z7694 u28 28) u111 111),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4368,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1008 84),Z5402,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1831,Z6104,Z1831,Z1831⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7064 u44 44) u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z387,(R (R Z4695 u115 115) u117 117),Z387,Z387⟩,⟨(R u71 Z1172 71),Z5598,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2048,Z6356,Z2048,Z2048⟩,⟨Z3452,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z557,Z4882,Z557,Z557⟩,⟨Z1378,(R (R Z5697 u100 100) u114 114),Z1378,Z1378⟩,⟨(R u126 Z2386 126),(R Z6620 u111 111),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3665,(R (R Z7470 u44 44) u108 108),Z3665,Z3665⟩⟩,⟨⟨Z777,(R Z5302 u114 114),Z777,Z777⟩,⟨Z1637,(R Z5819 u117 117),Z1637,Z1637⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6890,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z3986,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3986,Z3986⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4010,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u1 Z10 1)⟩,⟨Z794,(R Z5312 u124 124),Z794,Z794⟩,⟨Z1644,(R Z5827 u114 114),Z1644,Z1644⟩,⟨Z2837,(R (R Z6897 u44 44) u108 108),Z2837,Z2837⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4447 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1013 84),(R (R Z5408 u115 115) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1873,Z6120,Z1873,Z1873⟩,⟨(R u126 Z3202 126),Z7073,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4716 u117 117) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1196,(R Z5604 u117 117),Z1196,Z1196⟩,⟨(R u120 Z2059 120),Z6376,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3471,(R (R Z7279 u44 44) u108 108),Z3471,Z3471⟩⟩,⟨⟨Z575,(R (R Z4890 u114 114) u117 117),Z575,Z575⟩,⟨Z1390,(R Z5711 u114 114),Z1390,Z1390⟩,⟨Z2403,(R (R Z6640 u44 44) u108 108),Z2403,Z2403⟩,⟨Z3696,(R Z7502 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4216,(R (R Z7829 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),Z5345,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R (R Z5859 u114 114) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6939,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4497 u100 100) u117 117),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5454,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1924,Z6188,Z1924,Z1924⟩,⟨(R Z3261 u111 111),Z7107,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4793 u114 114),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u120 Z1224 120),(R Z5636 u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2123 121),(R (R Z6436 u44 44) u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3525,Z7320,Z3525,Z3525⟩⟩,⟨⟨(R u29 (R u14 Z609 14) 29),(R Z5210 u100 100),(R u29 (R u14 Z609 14) 29),(R u29 (R u14 Z609 14) 29)⟩,⟨(R u29 Z1461 29),(R (R Z5741 u114 114) u124 124),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2427,(R Z6721 u28 28),Z2427,Z2427⟩,⟨Z3756,Z7581,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4278,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z892 84),Z5365,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1735,Z5996,Z1735,Z1735⟩,⟨(R u121 Z2959 121),(R Z6995 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4605 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1110,Z5480,Z1110,Z1110⟩,⟨Z1968,Z6248,Z1968,Z1968⟩,⟨Z3333,(R (R Z7141 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z491 u78 78),(R Z4838 u100 100),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u121 Z1277 121),(R (R Z5661 u100 100) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2188 u108 108),Z6504,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3589,(R Z7367 u111 111),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5254 u100 100) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1560,(R Z5772 u124 124),Z1560,Z1560⟩,⟨Z2507,(R (R Z6814 u44 44) u108 108),Z2507,Z2507⟩,⟨Z3835,(R (R Z7656 u44 44) u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4344,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z997 84),(R Z5388 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1790,Z6060,Z1790,Z1790⟩,⟨(R u57 Z3032 57),Z7044,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4658 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R (R Z5504 u117 117) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R Z6312 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3386,(R Z7185 u111 111),Z3386,Z3386⟩⟩,⟨⟨Z535,(R Z4864 u117 117),Z535,Z535⟩,⟨Z1340,(R (R Z5681 u100 100) u114 114),Z1340,Z1340⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6568 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3635,(R Z7434 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z758,(R Z5287 u115 115),Z758,Z758⟩,⟨(R Z1603 u93 93),(R Z5800 u124 124),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2637 u52 52),(R (R Z6870 u44 44) u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3881,(R (R Z7719 u44 44) u108 108),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4022,(R (R (R Z7765 u28 28) u44 44) u108 108),(R u1 Z17 1)⟩,⟨Z804,Z5318,Z804,Z804⟩,⟨Z1653,(R Z5834 u117 117),Z1653,Z1653⟩,⟨Z2842,(R (R Z6913 u44 44) u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4456 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1017 84),(R Z5414 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1888,Z6128,Z1888,Z1888⟩,⟨(R u126 Z3209 126),Z7081,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4768,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5616,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u120 Z2076 120),(R Z6392 u111 111),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3491,Z7293,Z3491,Z3491⟩⟩,⟨⟨Z583,(R (R Z4899 u117 117) u124 124),Z583,Z583⟩,⟨Z1421,Z5717,Z1421,Z1421⟩,⟨Z2408,(R (R Z6658 u44 44) u108 108),Z2408,Z2408⟩,⟨Z3713,Z7515,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4236 u115 115),(R (R (R Z7850 u44 44) u108 108) u111 111),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R Z5350 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),(R (R Z5871 u117 117) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2946 57),(R (R Z6955 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4554,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u54 Z1080 54),(R Z5459 u115 115),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1931,Z6204,Z1931,Z1931⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7112,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u14 Z459 14),Z4798,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u120 Z1228 120),(R Z5642 u114 114),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2136,(R Z6456 u28 28),Z2136,Z2136⟩,⟨Z3548,(R Z7333 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5235 u100 100),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z5749 u117 117),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6742,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3762,(R (R Z7608 u44 44) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4291 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z904 84),(R Z5371 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1760 u100 100),Z6012,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2963 121),Z7002,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4624,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1124 u118 118),(R Z5484 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1975 u118 118),Z6264,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3351,(R (R Z7154 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z499,(R (R Z4847 u100 100) u124 124),Z499,Z499⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5666 u100 100) u114 114),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2207,Z6516,Z2207,Z2207⟩,⟨Z3596,Z7378,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z719 7),(R Z5262 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u29 Z1569 29),(R Z5778 u114 114),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),(R Z6841 u28 28),(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,⟨Z3854,(R (R Z7674 u44 44) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z156,(R Z4353 u117 117),Z156,Z156⟩,⟨(R u84 Z1001 84),(R Z5393 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6074,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u121 Z3057 121),Z7052,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4676 u114 114) u115 115),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),(R Z5588 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),Z6328,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3424,Z7208,Z3424,Z3424⟩⟩,⟨⟨Z543,Z4869,Z543,Z543⟩,⟨(R Z1363 u28 28),(R (R Z5687 u100 100) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2344 u111 111),Z6584,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3649,(R Z7445 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u14 Z769 14),(R Z5292 u114 114),(R u14 Z769 14),(R u14 Z769 14)⟩,⟨Z1614,(R Z5806 u114 114),Z1614,Z1614⟩,⟨(R u54 Z2725 54),(R (R Z6880 u44 44) u108 108),(R u54 Z2725 54),(R u54 Z2725 54)⟩,⟨Z3886,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4030 u115 115),(R (R Z7787 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R Z808 u78 78),(R Z5322 u115 115),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1657,(R (R Z5841 u114 114) u124 124),Z1657,Z1657⟩,⟨(R u120 Z2860 120),(R Z6922 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z285,Z4467,Z285,Z285⟩,⟨(R u29 Z1032 29),(R Z5437 u114 114),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1897,Z6152,Z1897,Z1897⟩,⟨Z3231,Z7089,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z430 65),(R Z4778 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1213 84),Z5625,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2089 57),(R Z6412 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3501,(R Z7297 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z593,(R Z5196 u100 100),Z593,Z593⟩,⟨Z1426,(R Z5726 u114 114),Z1426,Z1426⟩,⟨Z2413,(R (R Z6674 u44 44) u108 108),Z2413,Z2413⟩,⟨Z3733,(R (R Z7535 u44 44) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4249,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R Z5354 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,Z5964,Z1712,Z1712⟩,⟨(R u121 Z2950 121),(R Z6972 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4568 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,Z5466,Z1088,Z1088⟩,⟨Z1951,Z6216,Z1951,Z1951⟩,⟨Z3318,Z7121,Z3318,Z3318⟩⟩,⟨⟨Z480,(R Z4811 u124 124),Z480,Z480⟩,⟨(R u57 Z1245 57),(R Z5652 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6470,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3564,(R Z7343 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u14 Z657 14),(R Z5243 u117 117),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R Z1547 u78 78) u93 93),Z5761,(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2495,(R (R Z6760 u44 44) u108 108),Z2495,Z2495⟩,⟨Z3789,(R (R Z7619 u44 44) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4300 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z935,(R Z5376 u114 114),Z935,Z935⟩,⟨Z1765,Z6028,Z1765,Z1765⟩,⟨Z3018,(R (R Z7027 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),(R Z4636 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1128 u118 118),(R Z5490 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1984 7),Z6276,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3357,(R (R (R Z7167 u44 44) u108 108) u111 111),Z3357,Z3357⟩⟩,⟨⟨Z517,Z4852,Z517,Z517⟩,⟨Z1320,(R Z5672 u100 100),Z1320,Z1320⟩,⟨(R (R Z2236 u108 108) u111 111),Z6532,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3613,(R (R (R Z7392 u44 44) u108 108) u111 111),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z725 7),(R Z5271 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1586,Z5789,Z1586,Z1586⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6845 u28 28) u111 111),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3861,(R Z7690 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4362 u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5398 u115 115),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1819,(R (R Z6086 u44 44) u108 108),Z1819,Z1819⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7058 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4688 u114 114) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),(R (R Z5594 u100 100) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,(R Z6340 u111 111),Z2030,Z2030⟩,⟨Z3430,(R (R Z7234 u44 44) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z547,(R Z4877 u114 114),Z547,Z547⟩,⟨Z1372,(R (R (R Z5693 u100 100) u114 114) u115 115),Z1372,Z1372⟩,⟨(R u126 Z2377 126),Z6600,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3658,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3658,Z3658⟩⟩,⟨⟨(R u14 Z773 14),(R (R Z5298 u114 114) u115 115),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5813 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6887,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z3947,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4196,(R (R (R Z7812 u44 44) u108 108) u111 111),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R Z5340 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),(R (R (R Z5853 u114 114) u115 115) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z6928 u44 44) u108 108),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4486 u100 100),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1070 u93 93),(R Z5447 u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1920 u117 117),Z6172,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3255,Z7100,Z3255,Z3255⟩⟩,⟨⟨(R u14 Z446 14),(R Z4787 u100 100),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R u84 Z1220 84),(R Z5630 u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2115 121),Z6424,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3517,(R (R Z7303 u44 44) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R Z597 u108 108),(R Z5202 u114 114),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1434 84),(R Z5732 u114 114),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2423,(R (R (R Z6692 u44 44) u108 108) u111 111),Z2423,Z2423⟩,⟨Z3741,(R Z7554 u111 111),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4262,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z882,(R (R Z5361 u100 100) u124 124),Z882,Z882⟩,⟨Z1726,Z5980,Z1726,Z1726⟩,⟨(R u121 Z2955 121),(R (R Z6988 u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4594,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,Z5473,Z1103,Z1103⟩,⟨Z1959,Z6232,Z1959,Z1959⟩,⟨Z3322,(R Z7129 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z487 u78 78),(R Z4832 u114 114),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1265 121),(R Z5656 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2183 u108 108),(R Z6484 u111 111),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3572,(R Z7355 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z5249 u100 100),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R u29 Z1556 29),(R Z5766 u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2503 u108 108) u111 111),Z6787,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨Z3824,(R Z7633 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4320,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,Z5381,Z943,Z943⟩,⟨Z1779,Z6044,Z1779,Z1779⟩,⟨(R u57 Z3022 57),Z7038,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4648,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R (R Z5497 u114 114) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z6296,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3378,Z7179,Z3378,Z3378⟩⟩,⟨⟨Z523,Z4858,Z523,Z523⟩,⟨Z1336,(R (R Z5676 u100 100) u117 117),Z1336,Z1336⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6552 u28 28),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3618,Z7416,Z3618,Z3618⟩⟩,⟨⟨(R u71 Z742 71),(R Z5279 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1598,(R Z5794 u124 124),Z1598,Z1598⟩,⟨Z2632,(R (R Z6859 u44 44) u108 108),Z2632,Z2632⟩,⟨Z3866,Z7705,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z194,Z4434,Z194,Z194⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5403 u114 114) u115 115),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6108,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u126 Z3195 126),Z7068,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4696 u115 115) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),Z5599,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2052,Z6360,Z2052,Z2052⟩,⟨Z3454,(R (R Z7261 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4883 u114 114),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1384,(R (R (R Z5698 u100 100) u115 115) u117 117),Z1384,Z1384⟩,⟨(R u126 Z2388 126),Z6628,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3668,(R (R Z7475 u44 44) u108 108),Z3668,Z3668⟩⟩,⟨⟨Z778,(R (R Z5303 u115 115) u117 117),Z778,Z778⟩,⟨Z1638,(R Z5821 u124 124),Z1638,Z1638⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6891 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z3988,(R (R Z7751 u28 28) u111 111),Z3988,Z3988⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34340 ok34340)
