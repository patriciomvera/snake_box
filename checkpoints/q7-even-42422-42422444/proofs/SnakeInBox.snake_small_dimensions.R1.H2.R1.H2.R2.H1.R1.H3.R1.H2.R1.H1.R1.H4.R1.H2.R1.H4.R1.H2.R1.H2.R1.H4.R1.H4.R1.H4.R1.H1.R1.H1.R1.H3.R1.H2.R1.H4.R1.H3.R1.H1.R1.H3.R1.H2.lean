import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s26900 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026920777309929483) (lf 90117) (lf 90117)) (node (lf 125906229436549) (lf 1053941275965358132) (lf 125906229436549) (lf 125906229436549)) (node (lf 16040714443) (lf 7674512142180183867400) (lf 16040714443) (lf 16040714443)) (lf 2105565)) (node (node (lf 106507) (lf 1144030862645379156) (lf 106507) (lf 106507)) (node (lf 12148170915) (lf 9372062982216054931510) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224275530) (lf 7674521155976508391444) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293467)) (node (node (lf 1220629) (lf 100060658843672) (lf 1220629) (lf 1220629)) (node (lf 96114251527134608588390430) (lf 9371999941716876279880) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15772475619) (lf 1071941381091885082) (lf 15772475619) (lf 15772475619)) (lf 3490139)) (node (node (lf 720662262378037388) (lf 8412580074508629049372) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13490512067) (lf 9150621013826612281444) (lf 13490512067) (lf 13490512067)) (node (lf 16040943823) (lf 999907975907491910) (lf 16040943823) (lf 16040943823)) (lf 123151744958475))) (node (node (node (lf 1204359) (lf 1053947873035026443) (lf 1204359) (lf 1204359)) (node (lf 11208532105) (lf 9150593965840568942644) (lf 11208532105) (lf 11208532105)) (node (lf 1728595) (lf 999887087334047752) (lf 1728595) (lf 1728595)) (lf 1153061708313116862)) (node (node (lf 647185) (lf 1026943867054456843) (lf 647185) (lf 647185)) (node (lf 1098979476296319124) (lf 1116998268757835840) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832853149) (lf 7305793440084505690132) (lf 14832853149) (lf 14832853149)) (lf 3162411)) (node (node (lf 954862087049461892) (lf 1053952271081603096) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 21475369022) (lf 1053965465221333068) (lf 21475369022) (lf 21475369022)) (node (lf 1099004218327990436) (lf 104465953980478) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539307)) (node (node (lf 10671579287) (lf 1144000075715411996) (lf 10671579287) (lf 10671579287)) (node (lf 57729259970569) (lf 1103463281961631756) (lf 57729259970569) (lf 57729259970569)) (lf 2097360) (lf 900805692213133323))) (node (node (node (lf 4630618117) (lf 1053952271081603083) (lf 4630618117) (lf 4630618117)) (node (lf 1392804) (lf 8633977046484216512566) (lf 1392804) (lf 1392804)) (node (lf 1531270608053633044) (lf 7453376393276635529224) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3514795)) (node (node (lf 1433759) (lf 1053968763756265483) (lf 1433759) (lf 1433759)) (node (lf 105015642841239) (lf 9150611986836148224064) (lf 105015642841239) (lf 105015642841239)) (node (lf 17114587355) (lf 882793497961725974) (lf 17114587355) (lf 17114587355)) (lf 3350935)) (node (node (lf 153933305774088) (lf 1008926169741606936) (lf 153933305774088) (lf 153933305774088)) (node (lf 14161584323) (lf 9371927890719907987540) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846534) (lf 101166076461092) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3506553)) (node (node (lf 1008911880453062800) (lf 9371981903129110954012) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 129207314800843) (lf 134705073881182) (lf 129207314800843) (lf 129207314800843)) (lf 1728691) (lf 864790088797028363))) (node (node (node (lf 319495) (lf 128649974611979) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 9371900852629469298742) (lf 11745452199) (lf 11745452199)) (node (lf 1630359) (lf 7305577262904345001996) (lf 1630359) (lf 1630359)) (lf 3260687)) (node (node (lf 14027071633) (lf 1026906483658555416) (lf 14027071633) (lf 14027071633)) (node (lf 16711688377) (lf 9371900862525073948744) (lf 16711688377) (lf 16711688377)) (node (lf 123710025113761) (lf 8191246163922941165590) (lf 123710025113761) (lf 123710025113761)) (lf 3391821)) (node (node (lf 15944730714125) (lf 7379508363183486566428) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 9371954915616207143002) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407411765419) (lf 936856480001851440) (lf 131407411765419) (lf 131407411765419)) (lf 136348502523915)) (node (node (lf 1315106069256880132) (lf 8486367063997741006900) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5436465227) (lf 1103490773108179006) (lf 5436465227) (lf 5436465227)) (lf 16712130743) (lf 1053941277911760948)))) (node (node (node (node (lf 155659) (lf 900825487650652224) (lf 155659) (lf 155659)) (node (lf 10846928735012479320070) (lf 8265096207105371308084) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1712209) (lf 7305586267904576503816) (lf 1712209) (lf 1712209)) (lf 69826438225983)) (node (node (lf 1155211) (lf 1026940568519524363) (lf 1155211) (lf 1155211)) (node (lf 12282388627) (lf 8265042170506912530496) (lf 12282388627) (lf 12282388627)) (node (lf 122610379350219) (lf 101165808386068) (lf 122610379350219) (lf 122610379350219)) (lf 3473693)) (node (node (lf 29139004465157) (lf 900825483422728216) (lf 29139004465157) (lf 29139004465157)) (node (lf 17114341567) (lf 1026937269984591948) (lf 17114341567) (lf 17114341567)) (node (lf 15772442787) (lf 747687708834709540) (lf 15772442787) (lf 15772442787)) (lf 3375457)) (node (node (lf 990879889489035404) (lf 8412616103305648078876) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15503777987) (lf 9372063007504822370404) (lf 15503777987) (lf 15503777987)) (lf 16040911023) (lf 126450682494987))) (node (node (node (lf 1335435) (lf 109960223096904) (lf 1335435) (lf 1335435)) (node (lf 12349391012) (lf 9150611980239078457396) (lf 12349391012) (lf 12349391012)) (node (lf 14698586323) (lf 7305658325498614562824) (lf 14698586323) (lf 14698586323)) (lf 17249067201)) (node (node (lf 81605370723245044590002182) (lf 1053965465221333003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 8412670166292385923136) (lf 1499191) (lf 1499191)) (node (lf 1008927827197329564) (lf 7674737328758622568468) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3211569)) (node (node (lf 30238247673875) (lf 119852807847960) (lf 30238247673875) (lf 30238247673875)) (node (lf 141300197744825) (lf 1053967664244621388) (lf 141300197744825) (lf 141300197744825)) (node (lf 61029942616103) (lf 114361558630480) (lf 61029942616103) (lf 61029942616103)) (lf 3342703)) (node (node (lf 14966579351) (lf 8634031075386093895708) (lf 14966579351) (lf 14966579351)) (node (lf 13490512069) (lf 1103475377126588436) (lf 13490512069) (lf 13490512069)) (lf 811091) (lf 981870486713761803))) (node (node (node (lf 11074084997) (lf 1144024265575612488) (lf 11074084997) (lf 11074084997)) (node (lf 1343628) (lf 981884780365316150) (lf 1343628) (lf 1343628)) (node (lf 14832804037) (lf 8191291192222633558024) (lf 14832804037) (lf 14832804037)) (lf 3227913)) (node (node (lf 1187857) (lf 1144040757645852683) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 954873077803089992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114587343) (lf 1071944682311630870) (lf 17114587343) (lf 17114587343)) (lf 3506497)) (node (node (lf 10404368998033136959498) (lf 1144034160575987736) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235342531) (lf 9371954912317672259668) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720617126) (lf 882806693175001126) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3416479)) (node (node (lf 2886000675) (lf 7822239241346715402292) (lf 2886000675) (lf 2886000675)) (node (lf 1053962173398212746) (lf 16443179056) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 2007253) (lf 98961147199499))) (node (node (node (lf 1368199) (lf 139647305891916) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 9150566945342316298294) (lf 16040452263) (lf 16040452263)) (node (lf 16577716375) (lf 666609717644263436) (lf 16577716375) (lf 16577716375)) (lf 3227927)) (node (node (lf 1812127763) (lf 864790088797028376) (lf 1812127763) (lf 1812127763)) (node (lf 12819194011) (lf 8412724213885960978504) (lf 12819194011) (lf 12819194011)) (node (lf 17248821457) (lf 747685509408800794) (lf 17248821457) (lf 17248821457)) (lf 3244369)) (node (node (lf 156132597514252) (lf 8412526031313100505116) (lf 156132597514252) (lf 156132597514252)) (node (lf 1026937276696404162) (lf 9371972930014716657754) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 129207784521898) (lf 104465953521726) (lf 129207784521898) (lf 129207784521898)) (lf 98965375057944)) (node (node (lf 15369281699) (lf 8043681235024925491252) (lf 15369281699) (lf 15369281699)) (node (lf 5302214727) (lf 1103496271069052996) (lf 5302214727) (lf 5302214727)) (lf 2023655) (lf 1144013270459334708)))) (node (node (node (node (lf 548883) (lf 954868679756480523) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 8412697181293080428596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12396644407632502259728) (lf 7305604282303086018568) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 141304358887615)) (node (node (lf 1155085) (lf 1053962166686400523) (lf 1155085) (lf 1155085)) (node (lf 169328347856932) (lf 9150485886046581620800) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245001371) (lf 936836693356052500) (lf 122610245001371) (lf 122610245001371)) (lf 3195173)) (node (node (lf 117110136283283) (lf 1035933474257109016) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819292319) (lf 1144030862041055308) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 91270202916902) (lf 7047258181) (lf 7047258181)) (lf 3514795)) (node (node (lf 6375596059) (lf 9371846795140289593372) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 1103463281693196296) (lf 44535120453701) (lf 44535120453701)) (lf 140203773485263) (lf 139646432641035))) (node (node (node (lf 1597603) (lf 981894675969933323) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 9371981916323250487348) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 882806691161735176) (lf 1728707) (lf 1728707)) (lf 2105569)) (node (node (lf 1433745) (lf 1053967664244621319) (lf 1433745) (lf 1433745)) (node (lf 11437512780695877238806) (lf 9371900858127027437632) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701903) (lf 8191291198819703324692) (lf 69825498701903) (lf 69825498701903)) (lf 3375413)) (node (node (lf 10256632915856606773254) (lf 128649974611992) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1153027620231119008) (lf 1117019159478976588) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 108203214782563847118798886) (lf 891820489096872004) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424627)) (node (node (lf 123708011454623) (lf 9150566931048665137180) (lf 123708011454623) (lf 123708011454623)) (node (lf 114912455598217) (lf 1103503964429336596) (lf 114912455598217) (lf 114912455598217)) (lf 2007267) (lf 1035913683047514123))) (node (node (node (lf 13221601413) (lf 116557561364556) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 1053942375476985910) (lf 4228259887) (lf 4228259887)) (node (lf 9003002017000365523092) (lf 720657313635139596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178765)) (node (node (lf 3288473609) (lf 1144042956669141003) (lf 3288473609) (lf 3288473609)) (node (lf 9076653868811560468630) (lf 1035937872303718472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556818512) (lf 8781397859094644441110) (lf 193520556818512) (lf 193520556818512)) (lf 3162439)) (node (node (lf 10537361555) (lf 1053967664244621336) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 9371972926716181774420) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 999900283486847014) (lf 66527500755017) (lf 66527500755017)) (lf 3441023)) (node (node (lf 15235063971) (lf 8486322028001467220020) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 134705073340464) (lf 44535388921869) (lf 44535388921869)) (lf 8121147495) (lf 981883680853491723))) (node (node (node (lf 79791760533807327459983364) (lf 1026937269984591879) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1369129474381430800) (lf 9371954895824997842998) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 2040021) (lf 101165808320524) (lf 2040021) (lf 2040021)) (lf 3408153)) (node (node (lf 12013707411) (lf 981883680853491736) (lf 12013707411) (lf 12013707411)) (node (lf 12752076954) (lf 9371954905720602493000) (lf 12752076954) (lf 12752076954)) (node (lf 9445746397716005126304) (lf 909815095994433562) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3424597)) (node (node (lf 88521223397517) (lf 7822239228152575868956) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026937276495052932) (lf 8486529217773582450784) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 827469) (lf 114361558171728) (lf 827469) (lf 827469)) (lf 9060319256)) (node (node (lf 1351813) (lf 8633977045384704884788) (lf 1351813) (lf 1351813)) (node (lf 7449731143) (lf 134703462809670) (lf 7449731143) (lf 7449731143)) (lf 206716307161192) (lf 900819985864507403)))) (node (node (node (node (lf 1138821) (lf 1008911876090232843) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 9371927873127721943092) (lf 15503581351) (lf 15503581351)) (node (lf 15101206729) (lf 855771899257929736) (lf 15101206729) (lf 15101206729)) (lf 140203773386943)) (node (node (lf 9731940485) (lf 1144034161180262490) (lf 9731940485) (lf 9731940485)) (node (lf 101716973740181) (lf 1008911876090331200) (lf 101716973740181) (lf 101716973740181)) (node (lf 990912328639266970) (lf 828753600833699860) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227943)) (node (node (lf 117110136283269) (lf 981894675969933336) (lf 117110136283269) (lf 117110136283269)) (node (lf 140200551833775) (lf 1117012562409111628) (lf 140200551833775) (lf 140200551833775)) (node (lf 13134550210374361710628) (lf 936839992696242214) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3342697)) (node (node (lf 10805829787) (lf 1026906483658948636) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453641) (lf 1103489669972656136) (lf 44535120453641) (lf 44535120453641)) (lf 17181819088) (lf 819740897712504843))) (node (node (node (lf 1409359877) (lf 1026930675532202056) (lf 1409359877) (lf 1409359877)) (node (lf 1400995) (lf 8412580088802280210486) (lf 1400995) (lf 1400995)) (node (lf 1744981) (lf 7305766411889671651336) (lf 1744981) (lf 1744981)) (lf 3195139)) (node (node (lf 1695883) (lf 1117018059967332363) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 9371927879724791709760) (lf 105015777091735) (lf 105015777091735)) (node (lf 140202833862875) (lf 7453178242589612261398) (lf 140202833862875) (lf 140202833862875)) (lf 3522869)) (node (node (lf 819742003734659206) (lf 1008922871206674456) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4765294659) (lf 1144050653250650188) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941383) (lf 108862389420102) (lf 135805726941383) (lf 135805726941383)) (lf 3408249)) (node (node (lf 864779649745649808) (lf 8486529180390187106332) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1663051) (lf 1103492969715548186) (lf 1663051) (lf 1663051)) (lf 2023635) (lf 1116978477548142603))) (node (node (node (lf 7231862348606289805445) (lf 125353386082380) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468971) (lf 8265096208204882935862) (lf 7449468971) (lf 7449468971)) (node (lf 1827015) (lf 666609713886167052) (lf 1827015) (lf 1827015)) (lf 3293453)) (node (node (lf 10805715085) (lf 864776894657298456) (lf 10805715085) (lf 10805715085)) (node (lf 16711622839) (lf 8412670170690432434248) (lf 16711622839) (lf 16711622839)) (node (lf 123710025212113) (lf 101165136936982) (lf 123710025212113) (lf 123710025212113)) (lf 3293511)) (node (node (lf 14698143899) (lf 1117021358502264856) (lf 14698143899) (lf 14698143899)) (node (lf 55531042086981) (lf 9371999948313946046548) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 891803992664358950) (lf 61030076604459) (lf 61030076604459)) (lf 85770966892555)) (node (node (lf 8338730055520019054755) (lf 864790089602433076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436448781) (lf 134704134553680) (lf 5436448781) (lf 5436448781)) (lf 7986798647) (lf 1026919677798285323))) (node (node (node (lf 13490004101) (lf 1053958870097805396) (lf 13490004101) (lf 13490004101)) (node (lf 3557187619) (lf 9371972910223507357750) (lf 3557187619) (lf 3557187619)) (node (lf 16711950549) (lf 936836692819181580) (lf 16711950549) (lf 16711950549)) (lf 3162395)) (node (node (lf 14161207443) (lf 1053941275965161496) (lf 14161207443) (lf 14161207443)) (node (lf 35738356211759) (lf 9371972920119112007752) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504023779) (lf 828753601236353050) (lf 15504023779) (lf 15504023779)) (lf 3359067)) (node (node (lf 121506572230797) (lf 8633895967397272535068) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217785703672605851654) (lf 9371981940512506298464) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503584176538449985582) (lf 891820485338775620) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 116553869885451)) (node (node (lf 15369281669) (lf 981883680853688372) (lf 15369281669) (lf 15369281669)) (node (lf 14966989007) (lf 7305541231908302716936) (lf 14966989007) (lf 14966989007)) (lf 16712130745) (lf 981884780365135883))))) (node (node (node (node (node (lf 155653) (lf 1035927978913873974) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 1116991671688069172) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 666607518621007880) (lf 14966972615) (lf 14966972615)) (lf 2007261)) (node (node (lf 221195) (lf 1144030862041055243) (lf 221195) (lf 221195)) (node (lf 12148170899) (lf 900825483691229248) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224275482) (lf 720660612706942996) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375389)) (node (node (lf 29139004497941) (lf 954863182198259736) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953575607) (lf 9372062992111659581512) (lf 12953575607) (lf 12953575607)) (node (lf 15504007363) (lf 101165405372442) (lf 15504007363) (lf 15504007363)) (lf 3539291)) (node (node (lf 990879889489084564) (lf 8633941003393546321948) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127007083520195) (lf 9371981942711529554020) (lf 127007083520195) (lf 127007083520195)) (lf 16040943791) (lf 125353386082328))) (node (node (node (lf 1335431) (lf 1116998269764829248) (lf 1335431) (lf 1335431)) (node (lf 12416508041) (lf 9371954894725486215220) (lf 12416508041) (lf 12416508041)) (node (lf 6107603027) (lf 87970057879560) (lf 6107603027) (lf 6107603027)) (lf 17249067257)) (node (node (lf 385035) (lf 1035951068658057312) (lf 385035) (lf 385035)) (node (lf 9002839869819446395028) (lf 1144019866924712000) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101305045) (lf 7453367392674450538516) (lf 15101305045) (lf 15101305045)) (lf 3195179)) (node (node (lf 7822230220957683957892) (lf 1117002666804314136) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 175926223028272) (lf 1117015860944044108) (lf 175926223028272) (lf 175926223028272)) (node (lf 134155788124324) (lf 107764488863812) (lf 134155788124324) (lf 134155788124324)) (lf 3162479)) (node (node (lf 12819095707) (lf 8043735265026314502172) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874249) (lf 1103466580496564236) (lf 57729796874249) (lf 57729796874249)) (lf 974947) (lf 85767007469579))) (node (node (node (lf 2483200005) (lf 1117002667811340360) (lf 2483200005) (lf 2483200005)) (node (lf 11409850508) (lf 9150485880549023481910) (lf 11409850508) (lf 11409850508)) (node (lf 186922681532436) (lf 7674737322161552801800) (lf 186922681532436) (lf 186922681532436)) (lf 3383707)) (node (node (lf 1695903) (lf 1117019160485757030) (lf 1695903) (lf 1695903)) (node (lf 105015642742935) (lf 9371972915721065496640) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967070879) (lf 891800697216483350) (lf 14967070879) (lf 14967070879)) (lf 3375425)) (node (node (lf 1269787) (lf 1026940568519524376) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 8412724220483030745172) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846502) (lf 828755801064947750) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539321)) (node (node (lf 1335331) (lf 9150638988642703196188) (lf 1335331) (lf 1335331)) (node (lf 129207314768067) (lf 16442982504) (lf 129207314768067) (lf 129207314768067)) (lf 1108019663920054450) (lf 900818890580885556))) (node (node (node (lf 581639) (lf 136347495530507) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 8265123229802647207990) (lf 12819226795) (lf 12819226795)) (node (lf 2023575) (lf 7453151215494289850380) (lf 2023575) (lf 2023575)) (lf 3293455)) (node (node (lf 1204243) (lf 1053928081825431576) (lf 1204243) (lf 1204243)) (node (lf 1116998273120780468) (lf 8412697192288196706376) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101305041) (lf 891795196571336726) (lf 15101305041) (lf 15101305041)) (lf 3457357)) (node (node (lf 1279038238836817932) (lf 810733699934355484) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377215173) (lf 8486529214475047567450) (lf 125908377215173) (lf 125908377215173)) (node (lf 130857656139978) (lf 936857579513495600) (lf 130857656139978) (lf 130857656139978)) (lf 85770966892568)) (node (node (lf 10773348927598900822020) (lf 8633941016587685855284) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5436465223) (lf 1103503967247908926) (lf 5436465223) (lf 5436465223)) (lf 17114783975) (lf 1053941278180196404)))) (node (node (node (node (lf 286731) (lf 105562176585792) (lf 286731) (lf 286731)) (node (lf 10847144907794593103878) (lf 8412670159695316156468) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 53331750412361) (lf 7674521149379438624776) (lf 53331750412361) (lf 53331750412361)) (lf 1720444884563640414)) (node (node (lf 1269899) (lf 1026940571136852058) (lf 1269899) (lf 1269899)) (node (lf 1466531) (lf 8412616123096857378880) (lf 1466531) (lf 1466531)) (node (lf 122610379350171) (lf 882793497827508244) (lf 122610379350171) (lf 122610379350171)) (lf 3490077)) (node (node (lf 46732801187861) (lf 954868679756480536) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200686117039) (lf 1035944469373550668) (lf 140200686117039) (lf 140200686117039)) (node (lf 8634112179769926238370) (lf 891802896910827556) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408225)) (node (node (lf 1302559) (lf 8486403079600620503068) (lf 1302559) (lf 1302559)) (node (lf 15503843527) (lf 9150639029324633423974) (lf 15503843527) (lf 15503843527)) (lf 17114718415) (lf 136348502523928))) (node (node (node (lf 1597579) (lf 954873081225707592) (lf 1597579) (lf 1597579)) (node (lf 11141415048) (lf 9371972909123995729972) (lf 11141415048) (lf 11141415048)) (node (lf 14295916739) (lf 882780298319101960) (lf 14295916739) (lf 14295916739)) (lf 2105593)) (node (node (lf 1187979) (lf 1117015861950873696) (lf 1187979) (lf 1187979)) (node (lf 30239992635415) (lf 8486457142587358347328) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 8191246162823429537812) (lf 1826911) (lf 1826911)) (lf 3244337)) (node (node (lf 30238650343447) (lf 123151745384472) (lf 30238650343447) (lf 30238650343447)) (node (lf 141300197744801) (lf 1117018059967332428) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731273252903) (lf 122058140024926) (lf 57731273252903) (lf 57731273252903)) (lf 3482023)) (node (node (lf 14966841503) (lf 9371900838335818137628) (lf 14966841503) (lf 14966841503)) (node (lf 14027399367) (lf 134700106907668) (lf 14027399367) (lf 14027399367)) (lf 679987) (lf 1008892084880637963))) (node (node (node (lf 13221568645) (lf 1144024264971190283) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1008906378532192310) (lf 1433647) (lf 1433647)) (node (lf 14832803989) (lf 936823496263729160) (lf 14832803989) (lf 14832803989)) (lf 3260681)) (node (node (lf 1140957193) (lf 1117021359509012586) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 981894675969966152) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114587295) (lf 738672805482364950) (lf 17114587295) (lf 17114587295)) (lf 3522881)) (node (node (lf 87421711769747) (lf 1026943867054456856) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161633475) (lf 8486529211176512684116) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 891813892429758502) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359103)) (node (node (lf 11208532131) (lf 8043600170231632674868) (lf 11208532131) (lf 11208532131)) (node (lf 1053962173196812426) (lf 134702925594672) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2007221) (lf 954862086109429812))) (node (node (node (lf 1630343) (lf 981901276059746388) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 9371927874227233570870) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568218308758) (lf 8781316788803793485836) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3277079)) (node (node (lf 5570224147) (lf 900818886352863256) (lf 5570224147) (lf 5570224147)) (node (lf 12013887643) (lf 8486511190180933402696) (lf 12013887643) (lf 12013887643)) (node (lf 15101206689) (lf 101165808435226) (lf 15101206689) (lf 15101206689)) (lf 3342673)) (node (node (lf 1279038238836817932) (lf 8633886960198017777692) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 954873085387358340) (lf 9371981937213971415130) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1071985919098699946) (lf 107764488405060) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 100064618266648)) (node (node (lf 15369281699) (lf 8265042163909842763828) (lf 15369281699) (lf 15369281699)) (node (lf 6375989323) (lf 1103503967650562116) (lf 6375989323) (lf 6375989323)) (lf 16577781943) (lf 1144013269854748683)))) (node (node (node (node (lf 548899) (lf 981890280943468608) (lf 548899) (lf 548899)) (node (lf 12282290339) (lf 8486484157588052852788) (lf 12282290339) (lf 12282290339)) (node (lf 12396644407632368042000) (lf 7453178234893030866952) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 140204310388959)) (node (node (lf 9887580933094851559428) (lf 1117012563415990362) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 169328347856916) (lf 9371846814931498893376) (lf 169328347856916) (lf 169328347856916)) (node (lf 999920078253867210) (lf 999887088139354132) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227941)) (node (node (lf 99516339626117) (lf 1053947873035026456) (lf 99516339626117) (lf 99516339626117)) (node (lf 17114325175) (lf 1008926169741606988) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 101166211137574) (lf 7047258149) (lf 7047258149)) (lf 3539297)) (node (node (lf 4228112407) (lf 954848888547278876) (lf 4228112407) (lf 4228112407)) (node (lf 57729259987013) (lf 134700912934920) (lf 57729259987013) (lf 57729259987013)) (lf 140203773485231) (lf 810733703893778460))) (node (node (node (lf 7158066364012550996100) (lf 1008916276754251848) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342097980609806346) (lf 9150639001836842729524) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1728659) (lf 891813890416492552) (lf 1728659) (lf 1728659)) (lf 2105537)) (node (node (lf 1695889) (lf 1053967666190827620) (lf 1695889) (lf 1695889)) (node (lf 101717107957927) (lf 8412697187890150195264) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701855) (lf 936830093333495828) (lf 69825498701855) (lf 69825498701855)) (lf 3391797)) (node (node (lf 10671546515) (lf 136347495530520) (lf 10671546515) (lf 10671546515)) (node (lf 140750441922720) (lf 1144040757645852748) (lf 140750441922720) (lf 140750441922720)) (node (lf 131407143526599) (lf 936856485370658884) (lf 131407143526599) (lf 131407143526599)) (lf 3506547)) (node (node (lf 106113677893777) (lf 8412724189696705167388) (lf 106113677893777) (lf 106113677893777)) (node (lf 13490495625) (lf 1103512760522489876) (lf 13490495625) (lf 13490495625)) (lf 2007251) (lf 1053928083772227612))) (node (node (node (lf 11074183301) (lf 119855827861580) (lf 11074183301) (lf 11074183301)) (node (lf 7449485359) (lf 1116992771199696950) (lf 7449485359) (lf 7449485359)) (node (lf 1827027) (lf 6051198665889813790732) (lf 1827027) (lf 1827027)) (lf 3195149)) (node (node (lf 5435957257) (lf 1144050653854679160) (lf 5435957257) (lf 5435957257)) (node (lf 12416639157) (lf 1053952271081635912) (lf 12416639157) (lf 12416639157)) (node (lf 23623114846) (lf 882787994900496406) (lf 23623114846) (lf 23623114846)) (lf 3211591)) (node (node (lf 120407060603027) (lf 1117018059967332376) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412161093) (lf 8634112170965712289876) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500738633) (lf 101166210678822) (lf 66527500738633) (lf 66527500738633)) (lf 3506559)) (node (node (lf 11476983971) (lf 8633895980591412068404) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 16442523696) (lf 42336231399437) (lf 42336231399437)) (lf 8121147447) (lf 1008905281637974068))) (node (node (node (lf 9740205138888510980100) (lf 1026937269984591883) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 167130062790672) (lf 8486529194683838267446) (lf 167130062790672) (lf 167130062790672)) (node (lf 1843401) (lf 882793497290637324) (lf 1843401) (lf 1843401)) (lf 3424537)) (node (node (lf 14161191059) (lf 1008905279020367896) (lf 14161191059) (lf 14161191059)) (node (lf 11946770586) (lf 8486529204579442917448) (lf 11946770586) (lf 11946770586)) (node (lf 1859683) (lf 936836693758705690) (lf 1859683) (lf 1859683)) (lf 3473749)) (node (node (lf 121506840682651) (lf 8043600157037493141532) (lf 121506840682651) (lf 121506840682651)) (node (lf 1026937276696404100) (lf 8634103170363527299168) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1957999) (lf 7674737351848366751806) (lf 1957999) (lf 1957999)) (lf 5100470283)) (node (node (lf 1876133) (lf 9150485879449511854132) (lf 1876133) (lf 1876133)) (node (lf 7449862223) (lf 134705073422430) (lf 7449862223) (lf 7449862223)) (lf 206716307161192) (lf 100060658843659)))) (node (node (node (node (lf 1204357) (lf 1026926277217255488) (lf 1204357) (lf 1204357)) (node (lf 15503646887) (lf 8412724202890844700724) (lf 15503646887) (lf 15503646887)) (node (lf 14027399313) (lf 882793497022201864) (lf 14027399313) (lf 14027399313)) (lf 1153061708850118878)) (node (node (lf 10537279629) (lf 1144034160575987723) (lf 10537279629) (lf 10537279629)) (node (lf 99517816152213) (lf 1026926274868248640) (lf 99517816152213) (lf 99517816152213)) (node (lf 999919527894007962) (lf 7674593213570546450452) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260711)) (node (node (lf 810733704834072708) (lf 1008916274136809496) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 140200551833759) (lf 1144034160575987788) (lf 140200551833759) (lf 140200551833759)) (node (lf 125909316706469) (lf 91270203375654) (lf 125909316706469) (lf 125909316706469)) (lf 3391851)) (node (node (lf 10805829783) (lf 1035913683047907356) (lf 10805829783) (lf 10805829783)) (node (lf 57729259986953) (lf 1103490769484300296) (lf 57729259986953) (lf 57729259986953)) (lf 2097390) (lf 864776899422322716))) (node (node (node (lf 2483101701) (lf 1035937874518523976) (lf 2483101701) (lf 2483101701)) (node (lf 15771984035) (lf 900819986133090358) (lf 15771984035) (lf 15771984035)) (node (lf 186922681647172) (lf 7305793433487435923464) (lf 186922681647172) (lf 186922681647172)) (lf 3252619)) (node (node (lf 1302663) (lf 1117018061242564708) (lf 1302663) (lf 1302663)) (node (lf 135802505339063) (lf 8412724209487914467392) (lf 135802505339063) (lf 135802505339063)) (node (lf 17114603743) (lf 747685509140365334) (lf 17114603743) (lf 17114603743)) (lf 3359031)) (node (node (lf 13745439023113) (lf 1026937269984591896) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033746499) (lf 8412697198885266473044) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941351) (lf 936859783905542218) (lf 135805726941351) (lf 135805726941351)) (lf 3424633)) (node (node (lf 1008894837821505680) (lf 8634103132980131954716) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 58829979623499) (lf 16442982448) (lf 58829979623499) (lf 58829979623499)) (lf 2023603) (lf 1144000076319801372))) (node (node (node (lf 1105927) (lf 125351037075467) (lf 1105927) (lf 1105927)) (node (lf 4228243495) (lf 8412670160794827784246) (lf 4228243495) (lf 4228243495)) (node (lf 2023647) (lf 828743704692031500) (lf 2023647) (lf 2023647)) (lf 3162383)) (node (node (lf 14026940557) (lf 900805692213133336) (lf 14026940557) (lf 14026940557)) (node (lf 12953526453) (lf 8486457146985404858440) (lf 12953526453) (lf 12953526453)) (node (lf 15101321425) (lf 7305793441184017317910) (lf 15101321425) (lf 15101321425)) (lf 3342663)) (node (node (lf 14698111123) (lf 1144042956669141016) (lf 14698111123) (lf 14698111123)) (node (lf 97926090784102505085681668) (lf 8412724223781565628506) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13355938164155175485482) (lf 909820590197129258) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 98965106622475)) (node (node (lf 1351717) (lf 8043645206227906461748) (lf 1351717) (lf 1351717)) (node (lf 5167947789) (lf 134705074077790) (lf 5167947789) (lf 5167947789)) (lf 17114800375) (lf 1026919680415924276))) (node (node (node (lf 13490069641) (lf 1053958868151468043) (lf 13490069641) (lf 13490069641)) (node (lf 3557187603) (lf 9371981917422762115126) (lf 3557187603) (lf 3557187603)) (node (lf 136354475966664) (lf 828753600296828940) (lf 136354475966664) (lf 136354475966664)) (lf 3195163)) (node (node (lf 12013756563) (lf 1116991671687872536) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956087) (lf 8634112164368642523208) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772459235) (lf 8781397861293667696666) (lf 15772459235) (lf 15772459235)) (lf 3391835)) (node (node (lf 88521223348365) (lf 864776895462899740) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736542807803314182) (lf 9150639026026098540640) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13503584176538181550126) (lf 936856481612562500) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 119855827861528)) (node (node (lf 12148056197) (lf 1008905279020564532) (lf 12148056197) (lf 12148056197)) (node (lf 16040730831) (lf 720657313366704136) (lf 16040730831) (lf 16040730831)) (lf 17249018041) (lf 1008906381149601846))))) (node (node (node (node (node (lf 286725) (lf 1116992772206690358) (lf 286725) (lf 286725)) (node (lf 56628540137507) (lf 1144013269854945332) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040714439) (lf 720658412878348296) (lf 16040714439) (lf 16040714439)) (lf 17181868252)) (node (node (lf 352267) (lf 1008926169741606923) (lf 352267) (lf 352267)) (node (lf 1499315) (lf 7822320312737077985344) (lf 1499315) (lf 1499315)) (node (lf 1558297154224209946) (lf 747685509006147604) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3391773)) (node (node (lf 46731190542357) (lf 981884780365135896) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953575599) (lf 981901273039798348) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 7453376403172240179226) (lf 15504007331) (lf 15504007331)) (lf 3277151)) (node (node (lf 990879889489084556) (lf 900805692481929244) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127007486189767) (lf 9150639028225121796196) (lf 127007486189767) (lf 127007486189767)) (lf 17114718439) (lf 125353654517784))) (node (node (node (lf 1597575) (lf 1144019867529101376) (lf 1597575) (lf 1597575)) (node (lf 12416491657) (lf 8486529193584326639668) (lf 12416491657) (lf 12416491657)) (node (lf 5704933443) (lf 1071944681372106760) (lf 5704933443) (lf 5704933443)) (lf 2105599)) (node (node (lf 647199) (lf 1035951066443415563) (lf 647199) (lf 647199)) (node (lf 1098977826827436180) (lf 8043735284817523802176) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101304989) (lf 7674728321559367811092) (lf 15101304989) (lf 15101304989)) (lf 3309867)) (node (node (lf 954862087519248516) (lf 1144024264971190296) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 21475369008) (lf 1144037459110920268) (lf 21475369008) (lf 21475369008)) (node (lf 1892455) (lf 108864000491590) (lf 1892455) (lf 1892455)) (lf 3285391)) (node (node (lf 14966579355) (lf 8265096193911231774748) (lf 14966579355) (lf 14966579355)) (node (lf 12101532530700077023240) (lf 1103475376589717516) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 974931) (lf 954848891969896476))) (node (node (node (lf 9463472261) (lf 1117002668079775816) (lf 9463472261) (lf 9463472261)) (node (lf 1392780) (lf 9371846809433940754486) (lf 1392780) (lf 1392780)) (node (lf 14832804051) (lf 8191246156226359771144) (lf 14832804051) (lf 14832804051)) (lf 3178761)) (node (node (lf 1695919) (lf 1117019159478976523) (lf 1695919) (lf 1695919)) (node (lf 135802505322647) (lf 9371981922920320254016) (lf 135802505322647) (lf 135802505322647)) (node (lf 140202699612367) (lf 999887088273571862) (lf 140202699612367) (lf 140202699612367)) (lf 3408193)) (node (node (lf 10404098780955983101962) (lf 1053962166686400536) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13624729795) (lf 8634085149367948017748) (lf 13624729795) (lf 13624729795)) (node (lf 1071983720075411622) (lf 101166210220070) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3187075)) (node (node (lf 2617548835) (lf 9371999917527620468764) (lf 2617548835) (lf 2617548835)) (node (lf 981897982089117834) (lf 134702523793446) (lf 981897982089117834) (lf 981897982089117834)) (lf 2040053) (lf 900818886352863243))) (node (node (node (lf 1122439) (lf 139647037456460) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 8412697182392592056374) (lf 16040452267) (lf 16040452267)) (node (lf 14161600663) (lf 7674512144379207122956) (lf 14161600663) (lf 14161600663)) (lf 3326223)) (node (node (lf 1543675923) (lf 1144000075715018776) (lf 1543675923) (lf 1543675923)) (node (lf 12819259563) (lf 9150566955237920948296) (lf 12819259563) (lf 12819259563)) (node (lf 15101304993) (lf 936831192845123606) (lf 15101304993) (lf 15101304993)) (lf 3178833)) (node (node (lf 1279038238836817932) (lf 7822230220953321111580) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907571875973) (lf 8634103167064992415834) (lf 125907571875973) (lf 125907571875973)) (node (lf 130857656139946) (lf 108858631045168) (lf 130857656139946) (lf 130857656139946)) (lf 85763786211339)) (node (node (lf 1351843) (lf 900818886621462580) (lf 1351843) (lf 1351843)) (node (lf 6376005711) (lf 134702925938750) (lf 6376005711) (lf 6376005711)) (lf 2089207) (lf 1116991672695062580)))) (node (node (node (node (lf 548875) (lf 105558217064459) (lf 548875) (lf 548875)) (node (lf 10847144912192639614982) (lf 8634031088580233429044) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 53331750395977) (lf 675614717875765256) (lf 53331750395977) (lf 53331750395977)) (lf 1720444884563640382)) (node (node (lf 1400971) (lf 1035947770123173978) (lf 1400971) (lf 1400971)) (node (lf 1466515) (lf 8486403099391829803072) (lf 1466515) (lf 1466515)) (node (lf 121510733439179) (lf 891800697082265620) (lf 121510733439179) (lf 121510733439179)) (lf 3522845)) (node (node (lf 99516339626131) (lf 981890277923356696) (lf 99516339626131) (lf 99516339626131)) (node (lf 140200686117023) (lf 1053958868151468108) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876069) (lf 936838893184614436) (lf 1876069) (lf 1876069)) (lf 3440993)) (node (node (lf 2080595991) (lf 8633977032190565351452) (lf 2080595991) (lf 2080595991)) (node (lf 8486430125394151096454) (lf 9371999958209550696550) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17114718383) (lf 136347495104523))) (node (node (node (lf 1335443) (lf 954873077803057163) (lf 1335443) (lf 1335443)) (node (lf 12349390984) (lf 8634112153373526245428) (lf 12349390984) (lf 12349390984)) (node (lf 14295916691) (lf 891787497708060680) (lf 14295916691) (lf 14295916691)) (lf 17249018081)) (node (node (lf 1187975) (lf 1117015860944044043) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 8634031095177303195712) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701915) (lf 891794097059708948) (lf 69825498701915) (lf 69825498701915)) (lf 3309873)) (node (node (lf 84022336846697872777953286) (lf 125351037075480) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 141300197695649) (lf 1144039658134208588) (lf 141300197695649) (lf 141300197695649)) (node (lf 56631493189671) (lf 12349341800) (lf 56631493189671) (lf 56631493189671)) (lf 3359091)) (node (node (lf 106113677910173) (lf 8412697168098940895260) (lf 106113677910173) (lf 106113677910173)) (node (lf 13490512009) (lf 1103486372243030036) (lf 13490512009) (lf 13490512009)) (lf 1666396739890462770) (lf 1026906483658555403))) (node (node (node (lf 10000375941) (lf 116557292929100) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 1026920777310109750) (lf 3288719403) (lf 3288719403)) (node (lf 14295802005) (lf 5534689831825006821388) (lf 14295802005) (lf 14295802005)) (lf 3293449)) (node (node (lf 3288473613) (lf 1117021358502264843) (lf 3288473613) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 1008916274136842312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9371954918371161129118) (lf 747680004737122326) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3547567)) (node (node (lf 10671595675) (lf 1144037459110920216) (lf 10671595675) (lf 10671595675)) (node (lf 15235375299) (lf 8634103163766457532500) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 909828290939273254) (lf 66527500755045) (lf 66527500755045)) (lf 3383707)) (node (node (lf 11476967587) (lf 8264961099116549947444) (lf 11476967587) (lf 11476967587)) (node (lf 8634058124478159274122) (lf 134703328297008) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023543) (lf 954862082686615563))) (node (node (node (lf 1122313) (lf 981901273039798283) (lf 1122313) (lf 1122313)) (node (lf 1369129474381430800) (lf 8412724203990356328502) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1843413) (lf 6272586616372495335436) (lf 1843413) (lf 1843413)) (lf 3293463)) (node (node (lf 10134659219) (lf 98961147199512) (lf 10134659219) (lf 10134659219)) (node (lf 12752142506) (lf 8634085142770878251080) (lf 12752142506) (lf 12752142506)) (node (lf 17248821409) (lf 882793498230161434) (lf 17248821409) (lf 17248821409)) (lf 3375445)) (node (node (lf 156132597465100) (lf 9371756723147742019612) (lf 156132597465100) (lf 156132597465100)) (node (lf 1026930679425286276) (lf 9371999951612480929882) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 876645) (lf 936857586492899398) (lf 876645) (lf 876645)) (lf 105562176487448)) (node (node (lf 125906229436579) (lf 8412616116499787612212) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731147) (lf 134703328591940) (lf 7449731147) (lf 7449731147)) (lf 2023607) (lf 864791188308672523)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981890277923356683) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 8634058110177997701172) (lf 15503515811) (lf 15503515811)) (node (lf 14027448521) (lf 747685508200841224) (lf 14027448521) (lf 14027448521)) (lf 140204310388927)) (node (node (lf 81000833945388945089052676) (lf 1117012562409111563) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1387137825643986964) (lf 954868679756578880) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999920078253867162) (lf 87970863185940) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162407)) (node (node (lf 117108525670533) (lf 109956263641112) (lf 117108525670533) (lf 117108525670533)) (node (lf 17114325167) (lf 1026940568519524428) (lf 17114325167) (lf 17114325167)) (node (lf 57731139018789) (lf 882796797167697958) (lf 57731139018789) (lf 57731139018789)) (lf 3391845)) (node (node (lf 6375596055) (lf 981870486714155036) (lf 6375596055) (lf 6375596055)) (node (lf 40136939708425) (lf 1103473177297993736) (lf 40136939708425) (lf 40136939708425)) (lf 9372022478413690945710) (lf 810733698323546123))) (node (node (node (lf 1089541) (lf 1026930675263766600) (lf 1089541) (lf 1089541)) (node (lf 10994736874783047434250) (lf 9371999930721760002100) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698569923) (lf 936849886690279432) (lf 14698569923) (lf 14698569923)) (lf 17248821441)) (node (node (lf 1302667) (lf 1053967664244621323) (lf 1302667) (lf 1302667)) (node (lf 101717107957911) (lf 8634058116775067467840) (lf 101717107957911) (lf 101717107957911)) (node (lf 12913288357382577569822) (lf 8781587009179482718228) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3424565)) (node (node (lf 12282159251) (lf 139646433067032) (lf 12282159251) (lf 12282159251)) (node (lf 140750441873568) (lf 1117021358502264908) (lf 140750441873568) (lf 140750441873568)) (node (lf 131407143526567) (lf 107762877792324) (lf 131407143526567) (lf 131407143526567)) (lf 3252619)) (node (node (lf 123705863938193) (lf 8634085118581622439964) (lf 123705863938193) (lf 123705863938193)) (node (lf 14027399305) (lf 1103475377529241626) (lf 14027399305) (lf 14027399305)) (lf 2007219) (lf 1053928081825431563))) (node (node (node (lf 13221666949) (lf 119852807847947) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 1144014369366573110) (lf 3154468903) (lf 3154468903)) (node (lf 1728711) (lf 6124985642184786214924) (lf 1728711) (lf 1728711)) (lf 3244301)) (node (node (lf 5436219409) (lf 1144050653250650123) (lf 5436219409) (lf 5436219409)) (node (lf 12953526455) (lf 1117002666804346952) (lf 12953526455) (lf 12953526455)) (node (lf 193520556818512) (lf 891795194289455126) (lf 193520556818512) (lf 193520556818512)) (lf 3227975)) (node (node (lf 14698127515) (lf 1144039658134208536) (lf 14698127515) (lf 14698127515)) (node (lf 55530505183301) (lf 9371981933915436531796) (lf 55530505183301) (lf 55530505183301)) (node (lf 1621353597059760200) (lf 1071957877524906022) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3539327)) (node (node (lf 12013887651) (lf 9371765743541136310324) (lf 12013887651) (lf 12013887651)) (node (lf 5436448837) (lf 134703329247300) (lf 5436448837) (lf 5436448837)) (lf 8523800679) (lf 1008905281906409524))) (node (node (node (lf 9740205143287027277830) (lf 1035944471588290644) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1466419) (lf 8634103147273783115830) (lf 1466419) (lf 1466419)) (node (lf 2040033) (lf 891800696545394700) (lf 2040033) (lf 2040033)) (lf 3490073)) (node (node (lf 10403111059) (lf 1026919677798285336) (lf 10403111059) (lf 10403111059)) (node (lf 104465551409306) (lf 8634103157169387765832) (lf 104465551409306) (lf 104465551409306)) (node (lf 6913040483) (lf 1071944682580066330) (lf 6913040483) (lf 6913040483)) (lf 3490133)) (node (node (lf 86322065875085) (lf 8412535038512355262492) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 9150612004428334268512) (lf 1630279) (lf 1630279)) (node (lf 69826438324327) (lf 891817186803892286) (lf 69826438324327) (lf 69826438324327)) (lf 9328754712)) (node (node (lf 12148056197) (lf 9371846808334429126708) (lf 12148056197) (lf 12148056197)) (node (lf 14027448523) (lf 5460866824533992112136) (lf 14027448523) (lf 14027448523)) (lf 25233924214) (lf 954863185621057590)))) (node (node (node (node (lf 1335429) (lf 1026926274868150283) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 8486511179185817124916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101206673) (lf 891800696276959240) (lf 15101206673) (lf 15101206673)) (lf 1153061708850118846)) (node (node (lf 10537246853) (lf 1144034161448697946) (lf 10537246853) (lf 10537246853)) (node (lf 101716973625493) (lf 1035933474257207360) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101305051) (lf 8191102047635353419796) (lf 15101305051) (lf 15101305051)) (lf 3309863)) (node (node (lf 954848892909928580) (lf 1026930672914726936) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9371810785588483047582) (lf 1026943867054456908) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 134155788370116) (lf 108862389141552) (lf 134155788370116) (lf 134155788370116)) (lf 3441003)) (node (node (lf 12819112095) (lf 1053928081825824796) (lf 12819112095) (lf 12819112095)) (node (lf 57729796874309) (lf 1103496267042521096) (lf 57729796874309) (lf 57729796874309)) (lf 1949904) (lf 864776894657298443))) (node (node (node (lf 4630585349) (lf 1035937872303685643) (lf 4630585349) (lf 4630585349)) (node (lf 1925291) (lf 7822320307239519846454) (lf 1925291) (lf 1925291)) (node (lf 186922681647124) (lf 7674728314962298044424) (lf 186922681647124) (lf 186922681647124)) (lf 3318163)) (node (node (lf 1433735) (lf 1144039658738401380) (lf 1433735) (lf 1433735)) (node (lf 101717107859607) (lf 8486529200181396406336) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321375) (lf 87970996944918) (lf 15101321375) (lf 15101321375)) (lf 3424567)) (node (node (lf 153933305790484) (lf 1053958868151468056) (lf 153933305790484) (lf 153933305790484)) (node (lf 13356277955) (lf 8634058127770183745620) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 111061412675658) (lf 131407143297191) (lf 131407143297191)) (lf 3449251)) (node (node (lf 1008911880453079196) (lf 9150611967044938924060) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 99740291233317385788735498) (lf 134703329050692) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1859795) (lf 1144000075715018763))) (node (node (node (lf 73735) (lf 126450682920971) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 8486457137089800208438) (lf 7449468967) (lf 7449468967)) (node (lf 1826967) (lf 7010429357724455305228) (lf 1826967) (lf 1826967)) (lf 3211535)) (node (node (lf 10805715081) (lf 85767007469592) (lf 10805715081) (lf 10805715081)) (node (lf 136902151184565) (lf 8634031099575349706824) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101321377) (lf 7674728322658879438870) (lf 15101321377) (lf 15101321377)) (lf 3490121)) (node (node (lf 8043492070650799079562) (lf 6715425576528734748700) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926681115943860034904068) (lf 8486511200076538052698) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407411962059) (lf 12348882992) (lf 131407411962059) (lf 131407411962059)) (lf 100064618266635)) (node (node (lf 55528894275619) (lf 8265006135112823734324) (lf 55528894275619) (lf 55528894275619)) (node (lf 12248998395249496195084) (lf 16443179112) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16712130791) (lf 1035926879402246196))) (node (node (node (lf 900799099506311300) (lf 1117009264881107028) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12282405043) (lf 9150639002936354357302) (lf 12282405043) (lf 12282405043)) (node (lf 1794139) (lf 909804097522712588) (lf 1794139) (lf 1794139)) (lf 3244315)) (node (node (lf 14161240211) (lf 1144013269854748696) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956079) (lf 9371981927318366765128) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369789635) (lf 7453250302382673575962) (lf 15369789635) (lf 15369789635)) (lf 3440987)) (node (node (lf 121506840682645) (lf 7822284264148849655836) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027736546106405347334) (lf 9371999954911015813216) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040943847) (lf 8191291226307494019142) (lf 16040943847) (lf 16040943847)) (lf 119852807421963)) (node (node (lf 15369412773) (lf 1026919677798481972) (lf 15369412773) (lf 15369412773)) (node (lf 13893198023) (lf 7231790284410349322248) (lf 13893198023) (lf 13893198023)) (lf 1153058410315284664) (lf 1008906378532012043))))) (node (node (node (node (node (lf 548869) (lf 1144014369366392843) (lf 548869) (lf 548869)) (node (lf 56628540203047) (lf 8043735278220454035508) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040845519) (lf 7231799291609604079624) (lf 16040845519) (lf 16040845519)) (lf 2089087)) (node (node (lf 614411) (lf 1026940570868416602) (lf 614411) (lf 614411)) (node (lf 12282388643) (lf 8043681241621995257920) (lf 12282388643) (lf 12282388643)) (node (lf 1558295504352788506) (lf 765699907515662356) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440925)) (node (node (lf 46732801155093) (lf 1026920777309929496) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953575583) (lf 1008922871206674508) (lf 12953575583) (lf 12953575583)) (node (lf 15772442819) (lf 7674755346455666966554) (lf 15772442819) (lf 15772442819)) (lf 3318163)) (node (node (lf 990878240020267148) (lf 7822320292945868685340) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503794375) (lf 9371999957110039068772) (lf 15503794375) (lf 15503794375)) (lf 16040911055) (lf 126452897726488))) (node (node (node (lf 1204363) (lf 1144019866924613643) (lf 1204363) (lf 1204363)) (node (lf 101166211170440) (lf 8634103146174271488052) (lf 101166211170440) (lf 101166211170440)) (node (lf 1745107) (lf 828753600028393480) (lf 1745107) (lf 1745107)) (lf 17249067233)) (node (node (lf 647215) (lf 1053965467167572064) (lf 647215) (lf 647215)) (node (lf 1098979476296204436) (lf 8265096213702441074752) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832803997) (lf 882786897804951572) (lf 14832803997) (lf 14832803997)) (lf 3178801)) (node (node (lf 1237015) (lf 116553870311448) (lf 1237015) (lf 1237015)) (node (lf 106115691389089) (lf 1035953265466703948) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029942616135) (lf 111063023747146) (lf 61029942616135) (lf 61029942616135)) (lf 3309935)) (node (node (lf 12819095703) (lf 8412670146501176623132) (lf 12819095703) (lf 12819095703)) (node (lf 114912455614661) (lf 134699570036748) (lf 114912455614661) (lf 114912455614661)) (lf 974899) (lf 954848888546885643))) (node (node (node (lf 10000343173) (lf 1144024264971190279) (lf 10000343173) (lf 10000343173)) (node (lf 11409850508) (lf 954863182198439990) (lf 11409850508) (lf 11409850508)) (node (lf 14295916741) (lf 891787499989942280) (lf 14295916741) (lf 14295916741)) (lf 3211529)) (node (node (lf 7600842271574581133446) (lf 1144040758250029158) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7010591510958326464662) (lf 9150639008433912496192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202699612319) (lf 87970997403670) (lf 140202699612319) (lf 140202699612319)) (lf 3440961)) (node (node (lf 85232590831888008332066826) (lf 1117012562409111576) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161600707) (lf 9150593983432754987092) (lf 14161600707) (lf 14161600707)) (node (lf 1108012517094375590) (lf 855785095410728998) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3219847)) (node (node (lf 2885984291) (lf 819754093328646196) (lf 2885984291) (lf 2885984291)) (node (lf 1053955576127045770) (lf 134701315325990) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2007269) (lf 98965106819124))) (node (node (node (lf 1237127) (lf 139646433067019) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 8486484158687564480566) (lf 12819226791) (lf 12819226791)) (node (lf 14966907031) (lf 8191020978444014092300) (lf 14966907031) (lf 14966907031)) (lf 3162391)) (node (node (lf 1812111379) (lf 819754091852234776) (lf 1812111379) (lf 1812111379)) (node (lf 12819259547) (lf 9371927884122838220872) (lf 12819259547) (lf 12819259547)) (node (lf 123709890896033) (lf 738678310154043418) (lf 123709890896033) (lf 123709890896033)) (lf 3211601)) (node (node (lf 156132597514260) (lf 8043591149838238384156) (lf 156132597514260) (lf 156132597514260)) (node (lf 125908377182341) (lf 9150612001129799385178) (lf 125908377182341) (lf 125908377182341)) (node (lf 130857655943338) (lf 891817192172601406) (lf 130857655943338) (lf 130857655943338)) (lf 98965106622488)) (node (node (lf 12148056227) (lf 7822320306140008218676) (lf 12148056227) (lf 12148056227)) (node (lf 7449747535) (lf 1103490773510832196) (lf 7449747535) (lf 7449747535)) (lf 17114783927) (lf 1116991671687872523)))) (node (node (node (node (lf 286739) (lf 954868683179196480) (lf 286739) (lf 286739)) (node (lf 10847144912193109417990) (lf 9371900851529957670964) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12396576851988690042896) (lf 720660611901636616) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1720444884563509310)) (node (node (lf 1663115) (lf 1035947767908483083) (lf 1663115) (lf 1663115)) (node (lf 1482805) (lf 8633977051981774651456) (lf 1482805) (lf 1482805)) (node (lf 121510733373595) (lf 909815095591780372) (lf 121510733373595) (lf 121510733373595)) (lf 3178789)) (node (node (lf 117108525670547) (lf 1026926274868150296) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819292335) (lf 1117009263874179148) (lf 12819292335) (lf 12819292335)) (node (lf 6778806341) (lf 90170691747876) (lf 6778806341) (lf 6778806341)) (lf 3490145)) (node (node (lf 4228112411) (lf 9150485866255372320796) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 9372063010803357253738) (lf 1646665) (lf 1646665)) (lf 140203773485287) (lf 139647037456408))) (node (node (node (lf 1597587) (lf 981894678989979720) (lf 1597587) (lf 1597587)) (node (lf 12349374600) (lf 9150620987438333214772) (lf 12349374600) (lf 12349374600)) (node (lf 1794259) (lf 936823494652854280) (lf 1794259) (lf 1794259)) (lf 17249018049)) (node (node (lf 1302673) (lf 1035953265466703883) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 9150539929242110165056) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034719) (lf 7674755343157132083220) (lf 53332690034719) (lf 53332690034719)) (lf 3326257)) (node (node (lf 10256524826167014998022) (lf 126450682920984) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 140750441922744) (lf 1053968763756265548) (lf 140750441922744) (lf 140750441922744)) (node (lf 61029808136231) (lf 130854233047150) (lf 61029808136231) (lf 61029808136231)) (lf 3391859)) (node (node (lf 123705863954589) (lf 8634058096983858167836) (lf 123705863954589) (lf 123705863954589)) (node (lf 14027399365) (lf 1103490770289606676) (lf 14027399365) (lf 14027399365)) (lf 2023669) (lf 1035913685262712860))) (node (node (node (lf 11074117765) (lf 116553870311435) (lf 11074117765) (lf 11074117765)) (node (lf 3288719399) (lf 1035927976699068470) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 5682263784414951669772) (lf 121510330671253) (lf 121510330671253)) (lf 3326217)) (node (node (lf 5435957261) (lf 1144042957273284714) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651826838) (lf 1026930672914759752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 828753600967917590) (lf 1843297) (lf 1843297)) (lf 3195205)) (node (node (lf 120407194837147) (lf 1035953265466703896) (lf 120407194837147) (lf 120407194837147)) (node (lf 8338874188302428700867) (lf 9150611997831264501844) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273498697) (lf 936849888703545382) (lf 57731273498697) (lf 57731273498697)) (lf 3408255)) (node (node (lf 12013838499) (lf 8412535051706494795828) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921925) (lf 134703462531120) (lf 44535388921925) (lf 44535388921925)) (lf 8523817079) (lf 981883683873701940))) (node (node (node (lf 9739988966106397196292) (lf 1008922873824018516) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 167129056133136) (lf 8486511180285328752694) (lf 167129056133136) (lf 167129056133136)) (node (lf 1745097) (lf 7453178237092054122508) (lf 1745097) (lf 1745097)) (lf 3326231)) (node (node (lf 10403094675) (lf 954862082686615576) (lf 10403094675) (lf 10403094675)) (node (lf 12752142490) (lf 9150593976835685220424) (lf 12752142490) (lf 12752142490)) (node (lf 141302345375905) (lf 891800697484918810) (lf 141302345375905) (lf 141302345375905)) (lf 3391829)) (node (node (lf 88521223397525) (lf 819740899189112860) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412670170696942895236) (lf 9372063002007264231514) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876621) (lf 108864000032838) (lf 876621) (lf 876621)) (lf 109960223064088)) (node (node (lf 1482917) (lf 8486403092794760036404) (lf 1482917) (lf 1482917)) (node (lf 6375989319) (lf 1103496271203270726) (lf 6375989319) (lf 6375989319)) (lf 2039929) (lf 900819990092513334)))) (node (node (node (node (lf 1106053) (lf 1008911878707740736) (lf 1106053) (lf 1106053)) (node (lf 12282355879) (lf 9150566944242804670516) (lf 12282355879) (lf 12282355879)) (node (lf 15101206735) (lf 101165808287752) (lf 15101206735) (lf 15101206735)) (lf 140204310257855)) (node (node (lf 9887797105876965343236) (lf 1144034160575987719) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 169328347742228) (lf 981890277923455040) (lf 169328347742228) (lf 169328347742228)) (node (lf 999920078253801626) (lf 7674584206371291693076) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211559)) (node (node (lf 117110136348821) (lf 954873077803057176) (lf 117110136348821) (lf 117110136348821)) (node (lf 17114325151) (lf 1053962166686400588) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 891803996422455334) (lf 6778560549) (lf 6778560549)) (lf 3457383)) (node (node (lf 6375858207) (lf 1008892084881031196) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874311) (lf 134702523547656) (lf 57729796874311) (lf 57729796874311)) (lf 17248936145) (lf 819740903148535836))) (node (node (node (lf 872488965) (lf 1026930672914726923) (lf 872488965) (lf 872488965)) (node (lf 1433771) (lf 8043645207327418089526) (lf 1433771) (lf 1433771)) (node (lf 14698569875) (lf 101164197412872) (lf 14698569875) (lf 14698569875)) (lf 3187075)) (node (node (lf 1433739) (lf 1117018060974129252) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 9150566950839874437184) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321435) (lf 7305604289999667413014) (lf 15101321435) (lf 15101321435)) (lf 3506485)) (node (node (lf 12282224791) (lf 981901273039798296) (lf 12282224791) (lf 12282224791)) (node (lf 1597507) (lf 1144042956669141068) (lf 1597507) (lf 1597507)) (node (lf 127008828350631) (lf 936857584882286662) (lf 127008828350631) (lf 127008828350631)) (lf 3375481)) (node (node (lf 123708011454621) (lf 9150593952646429409308) (lf 123708011454621) (lf 123708011454621)) (node (lf 936859236700815496) (lf 134700509560858) (lf 936859236700815496) (lf 936859236700815496)) (lf 2023651) (lf 1116978478555529244))) (node (node (node (lf 13221798021) (lf 123151745384459) (lf 13221798021) (lf 13221798021)) (node (lf 4228243499) (lf 8043735279319965663286) (lf 4228243499) (lf 4228243499)) (node (lf 1728663) (lf 6272559594774731063308) (lf 1728663) (lf 1728663)) (lf 3260685)) (node (node (lf 9731940489) (lf 819740897712504856) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184567) (lf 1144024264971223112) (lf 136902151184567) (lf 136902151184567)) (node (lf 23623114832) (lf 1071939182068629526) (lf 23623114832) (lf 23623114832)) (lf 3260743)) (node (node (lf 10671579283) (lf 1144040757645852696) (lf 10671579283) (lf 10671579283)) (node (lf 55531042054213) (lf 9150639019429028773972) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925227) (lf 7674737338654227218470) (lf 1925227) (lf 1925227)) (lf 9059893259)) (node (node (lf 15235113123) (lf 7379562419573154644020) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 134703463465030) (lf 44535388872717) (lf 44535388872717)) (lf 8523800631) (lf 1026919677798285319))) (node (node (node (lf 9731907717) (lf 1035944469373550603) (lf 9731907717) (lf 9731907717)) (node (lf 3691421747) (lf 9150611981338590085174) (lf 3691421747) (lf 3691421747)) (node (lf 2040009) (lf 909815095054909452) (lf 2040009) (lf 2040009)) (lf 3522841)) (node (node (lf 12013723795) (lf 1035926877187244056) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 9150611991234194735176) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 747682203760377882) (lf 7181492323) (lf 7181492323)) (lf 3539285)) (node (node (lf 121506572230805) (lf 8486322014807327686684) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027628456416746422278) (lf 9371972933313251541088) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13503516619794991923246) (lf 7674737355146901635140) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 116557292929048)) (node (node (lf 15369412773) (lf 954862082686812212) (lf 15369412773) (lf 15369412773)) (node (lf 14027448519) (lf 720652915320127496) (lf 14027448519) (lf 14027448519)) (lf 25233924200) (lf 954863182198259723)))) (node (node (node (node (lf 1597573) (lf 1053947874981527616) (lf 1597573) (lf 1597573)) (node (lf 12416508069) (lf 8634085131775761973300) (lf 12416508069) (lf 12416508069)) (node (lf 1008921229322158224) (lf 936836692550746120) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1153061708849987774)) (node (node (lf 702640716170477700) (lf 1026943869403299936) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1098979476296319140) (lf 1053947873035124800) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853205) (lf 936830091722620948) (lf 14832853205) (lf 14832853205)) (lf 3326247)) (node (node (lf 954862087519248530) (lf 1035937872303685656) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1581121) (lf 1035951066443415628) (lf 1581121) (lf 1581121)) (node (lf 134155788370084) (lf 10738270256) (lf 134155788370084) (lf 134155788370084)) (lf 3457387)) (node (node (lf 14966595743) (lf 1116978477548535836) (lf 14966595743) (lf 14966595743)) (node (lf 44535120437257) (lf 134699302060040) (lf 44535120437257) (lf 44535120437257)) (lf 17181819088) (lf 900805696441352220))) (node (node (node (lf 2483134469) (lf 1053952273028038728) (lf 2483134469) (lf 2483134469)) (node (lf 11476967565) (lf 8412616117599299239990) (lf 11476967565) (lf 11476967565)) (node (lf 1531270608053633044) (lf 882780300735184904) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3449251)) (node (node (lf 1695879) (lf 1144039658134208523) (lf 1695879) (lf 1695879)) (node (lf 135802102669479) (lf 8634103152771341254720) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967070927) (lf 101165808402454) (lf 14967070927) (lf 14967070927)) (lf 3309887)) (node (node (lf 153933305790472) (lf 1144030862041055256) (lf 153933305790472) (lf 153933305790472)) (node (lf 13624713411) (lf 9150566961834990714964) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 114359947558992) (lf 135805189808295) (lf 135805189808295)) (lf 3473785)) (node (node (lf 1008911880453079184) (lf 9371972895929856196636) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 120410416439491) (lf 134703463268422) (lf 120410416439491) (lf 120410416439491)) (lf 1859763) (lf 819754097288069172))) (node (node (node (lf 188423) (lf 128649974611975) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 8634031089679745056822) (lf 7449600047) (lf 7449600047)) (node (lf 2023623) (lf 7231790286609372577804) (lf 2023623) (lf 2023623)) (lf 3244303)) (node (node (lf 14026940553) (lf 981870486713761816) (lf 14026940553) (lf 14026940553)) (node (lf 16711622837) (lf 9150539933640156676168) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490641) (lf 7674737329858134196246) (lf 141302345490641) (lf 141302345490641)) (lf 3195211)) (node (node (lf 1286173) (lf 7084360458003596869660) (lf 1286173) (lf 1286173)) (node (lf 125907571876035) (lf 8634085152666482901082) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407411962027) (lf 891820483057057840) (lf 131407411962027) (lf 131407411962027)) (lf 116557292929035)) (node (node (lf 1315079680977813508) (lf 8412580087702768582708) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1695823) (lf 1103489673596534846) (lf 1695823) (lf 1695823)) (lf 2040055) (lf 1035926877187244043))) (node (node (node (lf 1138699) (lf 1117009263874179083) (lf 1138699) (lf 1138699)) (node (lf 1482931) (lf 9371999931821271629878) (lf 1482931) (lf 1482931)) (node (lf 52232909840411) (lf 720658413683654676) (lf 52232909840411) (lf 52232909840411)) (lf 3277083)) (node (node (lf 7748434236364146507923) (lf 900819985864507416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956063) (lf 9150639012831959007304) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789603) (lf 891797393312710682) (lf 15369789603) (lf 15369789603)) (lf 3473755)) (node (node (lf 121506840682637) (lf 8043645193033766928412) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736546106338197510) (lf 8634112179761805312100) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 17114718443) (lf 936857581124190278) (lf 17114718443) (lf 17114718443)) (lf 123154362794008)) (node (node (lf 15369281669) (lf 1035926877187440692) (lf 15369281669) (lf 15369281669)) (node (lf 14966972619) (lf 7305577260705321746440) (lf 14966972619) (lf 14966972619)) (lf 2105589) (lf 1026920777309929479))))))
set_option maxRecDepth 524288 in
private def p26900 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5221bdc06306f50de6031837881270204049437780c60dda1bfc06306fd0df6031837c841b0184106421180c20842107c061041d04c602f8130825f017c09740958102025211ac08504690ef604383bc8e471cf439846bd8e7a1af2339c73d0ce51b863a486e08d0b1d2434246938e6a1a4a388c7451c091b363a287228d971b3436546b98d9a1ae2346c6cd0d1919de36686768e1f1c4438747018e221c0237ac7110de91b7638886dc8d171c44345471f8e561c7a38bc72b0e2d1b8e39586e28e4b1d3439646c18d821ca238cc6c10e311bae36086ea8e0f1c1c39347058e4a1c12367c7470d9d1a463a386908b5b1ccc2d6472d8e5a16b2701c0611c0537162e28dc4878b023c1e2451f8b8e147a151c5cb05450a962e582a49b2b01a46ca43c7811e0f1a1e5c08f07950876034821c871b01ac1c6413980ce04e203ec06500f9148e2e385228a43171c29044518b921142150c5cb05410a9e2e582a6853f172c14f45fd8b8a17f26c5c08b1b150576045815c9b5f172c6d74da1809636826c1c0691b0539e60bd8e789d07189c3024e8184d638da73fc19b01db019c0764e7d8a0e00ca324c6490e6a1aac1384e1581a2385273dc6310b4139e606c809f8112027a73bc067033604e273ac473037d39ce07b82f49ce3067c26e81ba9cdf13ac0de4e6d899a39ae21784989cd315fc31286208d7f1c1c35f4e678c020cba33cc7450cf10dc601783709ccb066c0634d9980963662731c2650b29398606a86a684170184105466187f2167a054c6610151397e1fc80c68ca3194404b4e5d810a385a6f6c6d10c89196e0548ded0cb5396e33d86d29c07095470146df8da61d1c36f43c9811e0f2236ac05d0152196c3a2864500e600146d4465f8152196c32f87450e6a191436a8e5b06ed0f3604783cc9cb3063c0418e589cb7001c039412d855a04b272cc0e91caf0ab470b4e0d81a20fa47064e5387c2017419d8e529cab0174729c39906f1394606883ef0a563832727c0db0491199633280a89c9b02a432d87450c8a01ca706c39b0c77017431d4e058cb602a26d4ce0504151cbe3a4872f0b591a760298da88cbb017432e407580ba01d232ec03b00dd04b602e812d0e0e1a74104800f000a3832096c05d0c9a19b409646398cd219f200ac0150152197431c46a58e0e1a92725c1cd04891b6e36086da8ca319440544e11815238440a24e499c8e0c92119c0850465196635287070cb1391e39d86c69c8b24f447c8a0d020a25aa49ec93d0206041c4d4493d927a042c4714dfd884637f2320c6410de9390e6e384d29c83173c2f94e3f8e9e1bee3a486fa8e771cf439d46638cc602a2377c7490ddd38f616a832e9c7737bc1484e398d721b343a185f48e971d343a58df29c6f0fec0634e35880e1332719c067034e0ae409c46a18e8a1a8234cc7350d3138c639a86489c2b018470a4e1780be02a470b81309c5f0a4470ecdef0be51a8e3518e1d04dd38960238db29c2b00e40374df19be217ca329c7470ca51a560308e248ca3196c3a286508c7b033413746378d2a1a7431b863d0c8a1b6470a4e2d8cbe02a231dc0a90cb6197c31b863b0c8a1b5470ace1500e538ae39a86d49c531a7438386d89c4f1ab41374e258392082a711c33b06fd388607084eb037d1a9e054865b0c6e1a9c137412d80de000c0964e1f8ca638763a386a89c37023c70cc3f5018d19a639a86689c2f19a439a865e8d5b18f43564e15800e0de2333c7450ccd19fe392867e9c13382434a4e138e8a1a5233dc7470cf51b463a286d09c2319ec32ec7470cb9383e054865f0c7619a409740ed81da04e2706c12d00de382e3338e098e8a1912703c63d0d391c6e3a4871a9c0b1a74054863d0cc5380e0e4820884db09b405486a70e8a196a700cd8f0be1364e2e78d929bff18942c2861c9bfb10f46fdc6f50bea190632087409bf3173c6f986438c861d2a6fbc6330b4137d62e885510be137ce2e7860e9be30a4c6f7c7390d671d243594deb8b9637aa321c6430e6e17d26f6c6370dca103a6f5c27d054137a62e2862b0bf9379e2d582929bcb173c2fa4de39b5600ca6f0c6f10879377e38786410d920c826eec5d70c1d1aee3a686ba9bb7134435ac6ef0e921c2a31fc6b5064218fc3634dd98e961d343584dd7881216626eac27705251cc639885ac8de31cf437846f98df21d3434146758c8219d26e9c6ed1ba31d3437c4dcf8d0e373639e86b49b9700b4017850a9b9313446e3c73b0e7a1c3228ec5c70a39371631185fc9b87175c17d82ae9b83006c017836a9b7f0c241774d9f868a367a6dec08f07fa0d141e64dbb84de1a543a286a69b7318a43024db78166030c0dd4db580d617a41c64db380ca037403e4db18dae19ae392866a9b5f09fc14f4dad817202fc0194dab839e07442e14da9853a046a6d3c06501c20ed403e4da5880e031a6d1c19b0375368606e8065076601f20e0c0ed023906f60e080af0379367e04783fd078913be27784e70c09137e26f84d90c0936762e581f70a45365e047833f1b2d0e9e1fb806b074e0cf41c64d9b833e13841fc84cc9b33019406f83b100f9365e1fa83c483db08040f680328e2b1d2438a4d958a7a360a6c9c5f31b2318346c7c7371b1b1d343a54d8b81fa05726c4c5d30be9361e215842d006536162fa85a70521360e0e982610439) (q (ReplayFast.packedGroup 6 0x38b27bac1c503bd3dce2ea860c9ee306740634f6f833e031a6c2c3210d8a1b1c359873b1b093db6024807c9ea706740df8f531ed718c42cd474b8e961cda78ac42f1e293d4e0ce8f5305c606e40df84a50b96067430886049ed33d44063808b05e521667b4882906ae21627b4c35906a620d21e8c3d1079e317a7b3c1b51b113d4e0ce8f529ecb12947aac5c51ea93d8e202861a9ec3038406c8c649ebf0f8c1cc8ee706f93d6e193819d055209fc1718f5b1ea53d762ac81c69eb70c9c13f82e3033a02c418e862301c216827acc05302411966049865904653d5e29e821c9eab18b43024f5388ea06fa755c18d1d5515e62ac85789ea3023413180c69e971b141904e0f80be383a796c05700653c2e313861a9def140c464c5eb0b8523161fe8f2c914b11b4239836a911f0c0c43bc28505d920f626987df8e1e1d4a3d8c4a30c091e262e78dfc824b10bc24a411f824a006c08f4673919221dc3ef88c5114a223c3d88083010219cc77b816a8ce71a3438986870de219cc44787b10fbe231426b84770f1220f40828443073e0502464c7df08e22312447cf4b111e1f7c46288c9114b11d445248c99e1623247a7c083010e12b479886fb0e16134a7a6c26306393d2e25087df118a3cee2e28f289e5b0d141c6437383e63bfa1b4c369003e0dca794c62b0c093c5e19f836a9e0b16fc29048af895a134a3efc7df1e0a22ba784c27f05e5230621484508fbf3ca439c86fb0fbe22947848f3a90bb07f415247df8fbe0d4442e856f1d6e23023efc85d1e5a3ca439c86e10df63c5c43b86ef087616ac359856f118213ec28f81db03fa0a443ef4f179e162324041808701023c5c798888f093e11441a88363107a217420683dc9e8f17b42354f458bda0b2a7a1c6330b350d062de851f0a3a015c1a0836a9e7f12ac6f94f2d8202020c0408f2d114a3cfc4478f4502d61ec47a187df094a3d1c43b8f498b923ce27a3cf0b1192173c04180871de6108c37e8dcd0e761bc414b85f30882076c28983510a4622ba7a2c68301063cfc44780871ba23bcc43b85c91e5a22947848f389e873cfc4478101022e378443b4f41847a0bca79fcf2d114a127478288af1e77171c79cc6310c093cbe17b82ee9e5b3ce443b81011e4604047978f3910ee3cec6f0888f09a212ac79487390d0a020c0408f2c9e7b13f428e4f3b9bc210bc4474f399e5e3c2c4648f3908523c5c44786fb095a1c2c2684f398202020c0408f390f6205ac343873b1e513ce67978f0b1192173c25385f50e821c3c26884ab095a3c544474f3789ae3cd66e385f49e6713ec1b1851c9e5f3cbc43b846f107a103442e4f31895a121278bc083010e10842148f169bc3020c0438ef30846378437e4f2f9e1623242e785f502021ce4377844307aa2172796c16b0f623cae2508f149e533c2c6f288c89e4f18cc19a4f258c661812791c70b0e1a1bbc39d843d0b4a17d2790cf1d05253c7e27f84fd00653c762d385f49e3710a42494f198b8e181278bc487111d3c560aa84949e2716342c580c7035e10742784f118b1a031a0dace47064106be0da81af018d3c3e08b82a49e1b042c0b54f098106021c24e84a31e113c2e78288af10ba15bc4608f0389f63c0a784c88f1de621da783c2f706413c162b8885c9e0715fc780c23d0ac93bfe27d851e9dfb08f41764efb8e761c7277acef50d0d185e30b82ee9df3020c04081689def04143c44ef58e7617d2779c423090d3bc603086d91c56381c716800b04153bbe04383ed0e213bb604480d9018d3bae028809e9dd30de4773cded00e5397e0cf80e11cbd3b9602f87291b6204c2771c03d01a20e840394ee18a02158a76fc0f51ced12fe25f842f09253b7629385769db7115c2494ed9885e127425b84929cfb142473e4ed78a6614e42e14ed58a16170a769c5cb0c093b462538604868f0d241a385c29d9f1b6c1bb4e11810a095c7084e099c12082a766c17f013d3b2e702836a9d930fdc1c64ec78242129c0c24e8f833a3a3a762c58b0c3538a6714820c9d8709f414f4ec1875a01f275fc64507ca1c4275ec067034e031a75dc5e50c4e12ec30f4eb98c9e1bac2084eb789f6147275ac57f0acd3ace022809e9ccb019c7324eb1818a107a757c47d02913ab6314861c9d5703a40a24ea9863a3a9e14282f29d4b0c1c0634da583563692751c33906ed3a862c080c69d03069c0338e809d3f093c29485769b4b09ac6d24e9d89f615a2714ce2906f902561eb80949d3713ac74cc3f7083d0ca619486049d2f00c41b64e95800e0dda749c24f0a5236ec1054e91821a079c0194e8f82f606e2746c4ed0c093a2e202833d07193a262e585c505c53a1e39286b09d0b14ac39a86949cf3179430d40ed834e03b272cc4190b4139561358405018d3946026809e9c4f1864135831c9c47389c3264e0d8d960c82702c3430682170a308c26b0c220c726d4c6270bca12ec30d46a38c8a199c09741c7849a071c35182348e9b1c3c268474981c2107a3a3c42306a610ea3a2c69b0cd604c2167c04d1cf10b1e16385bb059d1cf610787359c520de2328c0810ca11cce0308da88e63021c706472d849e394231bc0630c6d1cae12d8e588e530fac711472787c63952039c05d00e501be02e806e80e30174038414581060512104c0610411025e0408096828f020c0a341498106) (ReplayFast.packedGroup 6 0x307a274c4e90c0935e603580690bd2151a094c021002e138c25184a5023a04a261ec3911815300e1cb8c3c825301940948c009723019401080170b9617240908b90977f300c6bc902f09c613ac274806b177e1812817ccc51af335e41d0839f180601ac6bf50259e7240626bccc03114e40946bc502d8c6213c26bcc06b1aef35dc1d18d78a04b0e3c05f80ad083e01ac4538c0309d634c2601c39b07320e54453838f017e02b46bd841f09d634d2453c38f017e02b40128017114e0dac2268c0307320e6c8118cb2980701941c78025002e0dac22680bf015a300c6009023914a107a21fc6ef087d229e0358065204640944538ca8a05711243025029838a0822812c38f2049190632085f6a04f01ac03385bd0b6e11aa811c38f198a408c812c44d186d408e03584eb1919408637b86b9052d407e2e085bb08d5383e068824f0e22383c322800300dd1a560e4873284ab095434a412d832604b23a5c74b1c810dbe01280170b92171c1b7501d82aa3f5a7f1c5e71fc53f8669483991a4930de012801706d530c661b8393186132b62f68fe097ff1ce43598dd4914f2ffc1d18cac913f140444f856d114d33161c78cc4987b0e4c61e4fbf8f1617d46fa85f70b9a1e1c2a98fbea03713e428f46dd8dba1d0280ccf25202d152635982968a8b15242db8544a02f02ec05681bea02b37242fb4cef801a0dfa63accef02c231d2809c6250c0940463128f18a01f01ac0338cc3201b04ec646500b8bd23f6a804c5cf0c153fa619381be8bc7178c7f450079c8617da802c5c90c092fde5fd8bf702c2303a801c0bb015a06fc69f500180d601946198397186d300e035806518060e5c5ff4fff85b23fda774c013000a3ba2606c06b00ce0194606839718113ff6035806518460e5c60e474d97fa17ec3a68ca1881216825fec62b1ff104a6035812907320e7c650412980d601945ff839117f90056095812900293e7632286d106ed0b5e2f082d71f393fe62ef85fc9fe7177c7d54ff1820e110a32ec65d0c8a081c3884c2184ea216617b82d08e9b308423b88590e9934fe0338c9300ca305a649cc89027632fa3a2c74504212166238845b192633140358069004a005c1b58ff11a7e34dc6998d191fe614ac415883b1fb621627f8c065183d331605f80ad083d324e05f80bb099a171405681bf037618bc7f2474d88e21d32624c44b0c091d362ef8de908ee1d3403280bf015a3fe4649841f1891324e0108017198a3fc46494cc580ce3312649c13b19253fe605d80ad05c206fa7f8c2df02411d367f88ff70e9a177c7ce474d8ed61dfc610878f0eda0bec6ee874d0ea53fde03480670bc20a141664ff198421e3c2fc8ff09feb1b2c3aa4ff180d2019416f8fab05b21d9c3b6876b1fdf09dc17d85d70c1e3fd43a74fcf894205540c14c219f9e02ec05685db1b8a3eac0df82d900d601a40328c15184630742958c211fd2200a610c5db1b8a0b6405d80ad1f5606fc7e78065184201ac60e8c2300d230542958067180a0b7c1568c190c3215242388ff09f9f371416c82df00d201947e7877f0ed63fdc3b34fcf9b8a0b7c16c84711ff23f3c23b88330fde3fbc3e14ffb8d660a4a7fcc06900ca1f2c43787f51fef135413b870b1feb1acc14881db04553f3e6e282df08e202ec05685db1f5606fc16c8fe91fe20e3c05f80ad083e01ac0348fcf1a6e14ac69f4ff39a660e8469f4ff191461e1c3ee880310ea3fbe13b810709aa0a4c7f6cdcd0e193fae65d8cc70a56330a7f4c06b00d216142a44fe7873633927dfcfdb0f053ef67de8fbe9fcb12843024fe380d2019c1898fe1850a0b427efc06b1a493f76034806704fa0b327edc06b00d213e42a34dc58bb6371211ac55904693f6631b820a83b316f42e081d89faf0a141774fd5838a3f4e12e820a808b011406b807c9fa310141c64fcf9a2e0e6468c4ec58c4a3b12340c0c3016606fa32cc33f0789195e2f3861c8127024c0a28003001e1962049c6810cfe1a9432b8233000a024a7e6c47f0291196612686589f97063407481309f93017c0ca86629f8f10c41a685c29b3f12446cf4fc5832604c27e1c1b50bed3ec6200855d069a0f1a0d7c1af1f613f067e08fc311c2041c4d34fc38206042c49d4fc191ea25a40828a0a9f7f1d8c3bb810b0ecd3ef67de8793020e1e927dec10502061f2a37cc6f902d13eee2c285e30c353ee62e885f09f6f109c7dac5ed0b853ece31a86049f0f16942d38f869f6312942784faf885e124c462846a9bdf37bc14a4fad833a3d427d5c2e11f393ea627c851c9e2f147c28e80571e2d3e9e14181110549120625684809f4b0d7c1b2803286e3006c1b84fa385f60c827d0cc271a920e546a54f9f811202340fe82469c1338240394dff8bc637fa7cec62f0bf916b62d686f508753e562538f949f3715cc3064f998afa166a7c7c49d1f1d3e5e0838e389f2b17247924e399c720a4a7c9c1f304853e4613b810305253e36044808b1f193e3e047808b0972125a7c6c4a5036e06127c5c42308793e2621181071f0f10f47c2c2931f071ae437b4ec78112009c00c808b1d8e06027c0c42909313dfe044808d048d3df6044808d04893dee25684828e47023c0458e6a83af1c8c3a841d583aa075c2e146df810a093433143bd87d20cec1bf86df07793de61f6833b0a5e0dfa7bbc25b032e))) (q (q (ReplayFast.packedGroup 6 0x29f653e8ac6a057023c019811b205542d6061831ca16710042ce4dc789a6371c2f850b1869a1472857c01f067e1144077811aa083188c82050ad8252210a404c129101142ae17d8f66907f04a441f50a9818604e2853c57516c542967dc8a30852b09dc14a50a3886200ca724ce490be942860838dfca13f15b45b4509d8bae0bec306509b8436151284cc02f003e048284bc1bf030942560708184a12718c42cc50918e021d4c305508f869a423619f851c9d0f09dc7438dd48ca30bf4328508b834203d40ae508985f6274a843c5f520771ce435986ef2075421671d85f6a1073bd40b34a7d85ee0c4c53e90818c7e375283fc3031fad41f60858296a0f715b451548e58216041c4725079869600bc2e285df08d63f1c1428138a0ef152439c5075806641ce14690718866170a837c5db1d89374e2118ef31ba610ea836c4ad1be541ae21981351e8d2366085810711b141a6256874a947315b451c506781aa196a832c6250c3e16bc30250638ada286a830cdfb0885417e06081bea0bb135c6e385f6a0b713dc2ba855a97ff2ffc6c4505993c628cc7b389d2a0af07fc29050559b9a0a4a5d9cbb1175a18245d950538332031a828cdcd1ba9413e2e78efb8aea13dc77d855a8f8704a43e1504d83e6148a825c1f30a3d412639c85f0a08f07cc1245045821640868108442905704a441550438ada2ab2820c5db0c3d40fe5a1856d168940f611b8159018d40ee6f3843c9cc3094473049d58b9e174c4ea409384a2024a748c1f51d2138460c78e10998b10046624f7780c23dda7afc0d31ebd3b960ca8ee49dbb0fc476e4d75881235d281cc03f012d300e1cd8c029f9b06447e64fb78b923eda7bac03b1ee902560678094a06f18c472c4e8f81b23a3a394c0630e513f9e24f8fe6985306946144f5784d23d5a81ac2fb1bb9389e0d58e269e2b128478a4ecd81b23b32818c27f05d93eee3128fbaa02f027c0289016a05f0f241e3842920570cfc22850258a5e3602811c155203312542e082f2a02f007c02688c10795403e2038265018d40066e782929ffb16ec1764fe782aa3592164c28505913f661708dc49fa717747d54ead8bca3ab277dcefb0be93efe2df85469ea703446c04ebf8b820b32759c3271ea5385613f82ee9c030ce41bd4d819dd23f626bec407035618642664d7b898204926bbc6270c3d35d61cc8bf89ae727b456c810b1311035e06b8eb29acb10a424a4d598a0a00ca6abc5cf1c02182a68ec6330b3d33162b083c698530ffc24884cc981b129479c4c0b8396087232ac23d04810dbe0dd8fb3037104b62978fd282530dbc0338065025204b41c780bf015a1954606841f181530360948c0c8cab019c1cc839b198a33921b7c129025a0dbc32a839b09d61a4e0338cc68cab019c032812906de13ac602436f82520dbc0338065181a302a274c6550d2607821b7c12d0252019c1cc8fe6825304b41b7839507320e6c0948d7b071e30a42744c3789d62e462e485c508f513a61b7812d07360e540948d3486df04a4096836f09d22e42618c5b30b5e11aa5c8c129205d190e0b8809e89d313ac618436f871e02fc0568065083e2e42196c423087504a6196838f025202fc056806509d204ec61b836f183e11b420f436f88920e3c1b7846d203113a6321847109d2190c2fc832d06a201ac033877708ea1dfc3a684ab08d61084671c43b188b1bbc620c70b09ad190e19686430efe3efc351c6a30e81190e0128017114913b6321860a865b04b41cc838f09d213b47fe836f004a005c196902b06d513b6096838f20623104276836f0c0931061cc8ffc865b0cb480b4c398afa1512618c06518360e4c61146bf872a35ea351c70f09ad13a603284e90d46400461a46a3825a019435184e918611a8e1c780bf015a009400b902289d304b41c780bf015a0e641cd8d71182234b2180c32b0c0904b6180806b025a1afc1c780bf015a35bc1d18c111ad904b61c7812906021afc614806b00d213a409d80e50eae04b4193901709ba30e41d18d571ac635f470a81950d4530e609d806b00d2016c6ac8d7f1aca360412780d31c2a065475f412d89d201ac0348c391ab235fc6b28d75049e034c0964c3980d601a41d18d571ac635cc12780d1025913a6035806709d12efe2538bbe985302fc0568c1189d6107a5fccd77073e0e846bf48a787422f9a35fc06b1a3a04a4180806b0202403c0348d171c2a1934356824f01a209ba274ccdf0746338a244c4e309d10c060358065025230cc60e806b00ca019c60480e5071e02fc05688a70602107c6214301a02e0c7c032806b00ce30241938c39032601a46148c2d049e0ab4098866d0d7e0c04303903501aa122470b872b010230440b88bf8891301940358b9b017e02ec1f283e1188a310426684892049229e035806500ce302427680e5206a1294032806b114d40d6034806b00ca30a40338c09017602b473881b90376311419384eb032a30b461c8c43049e035415683e51c2e32b43ae50338bda0b42818c025002e128c1b548a797361812094c38f017e02b4094841f114d2efe2138450914f229c5df902f80d601945c88c3b18860e746234b91980630fc1c88c4a82532efc453806b00ca2e44094902f1d1a3072817c129172201948178e8d183540be0328393205e13ac611502f872204a45c880651d1a) (ReplayFast.packedGroup 6 0x38ec6c4472182aa1c8282cc62b20b10246048816ca0cb1bdc33b8140a0b3178416c85fca047176c30d4fb9881231162b9859e96f709dc1484b578942408a53ec62b0b311c8624a85b30c091ae62b7899e859317ac16446a38c562eb21a5c04f013d09b604790c704da43e41a5862b1e76123c17882f3050a1a8c35c906f078e009406390f304891ae687c90f506391a8e05780c321ed0d2e351826d069618947fe90e920ca0bdc3908c4514fa15bc7b38a4686971a8c863826d0d7228345ac8b571352173c2fa834b0e851ae6351826d0d7129f62b78a948d7343144bc434b8d7243b413a834a92f315bc2b68b088d47431c13686a30c4a3ff4874906505ee2dec82c8a7d0216270c4bc8d8904ee1ce4359834b86960a4253ed08714f92dee13690c716f643148664b7b84da431486549b58a9a3ee2351d0c721f61a8c5bd899d136a2ebc2e3857113752dee5bd8baf0b8e434c085908721cd2dee5bd8a1f132f042c84346a3a1f6431c3518996a1fb086c2a34997932e2ebc2e390cc932f15bc4cb46a38d462ebc2e390cba196042c86490879f0e421a351d0c704da43d435150fba18e09b487a84cf0d47431435150f98162031487bc3c7048a007c04f50f58c663f4a879c0db0b41420617d9080a1db1a34179814302d2024412246a38d4643ae43c8b2196e615c459048798ade15b458e46a384da431c351887921cf437c5c2487990f2437686e89baa1c7438c55f487990f2434a351c6a3219315bc2b68b2a8d4709b486386a321993f4e12082451c7b16845a9c1f114bf036c04f46a3909a1a8c43cc34b0dc11a8e43c81430d4521e617882f305ee0a147b3856d139d21362b7856d15350d2e0ed824083a30d341a583c7003a0744059809f048d1a8e42685cf0d4521362b78a048d471f1c864434b869a142a136c26d0d460d2a390cb5714be3d9c55646a38c4a08e45d683c7004a00bc1a68e3d1e2d0d2e13682391fa608e413687210696171c5d782310c0224f481e884d16ae2c345a2887916a638f456e840d0d4637d2426c84d188b15bc587484d8ade0ee45888b0b109a416c71e871d15921cec6fa498d8ade27da390c62b1fa50d2e1368239218e1c84873834b166a270c0858fd30b8e2ebc5bd88cb0c0224f471e8aff0f670d4c2068c4508850d2e136823906963f4a370c10b1f0e2b1a1a5c26d0e42439c2e38baf0472431c1dc8601127a0d2c3d989c5133a173c2fa87390d661b84377898d1c7b023c7d2851d0a460d340ff8032931b26d44c68353081a0f7421d80910b5609240ed8290869708e43008e3d127a40f41a58143021643ac2e7810b0bea1ce434286ef02d60f6c22150eb971a1744841434b892a0d2c1e390b387ea42ca71ec10b1c7a2cda873c239218e28cc8738fd39fa643b2873ca350b9e171c5d78a1f140225ac300812502861f1a86ac22f209f035c12447c78bea1ce43a086850e1e05a41ec84d68e4309b43e3872117613f4e81e802f175a0f1a5d9cf2309ad1c862b782390c0224f481e8231218e0ee47e9899f16722cc4085905b0e421a345d98166a07b13e428f851d03fe0cfc6d683c69fa73f4c4d0904f13353f4e0858fd3166638f62e78e3c9fa717440858e3da1062ece0a1812497632eb484783c6975f18c4594c49d0c091f1e136823904622ca45d683c7005e1f1a5d6c3f50802167a594c2390462180449e87c78ade023c1dc8a050f8e280c82789ff09f214747d28f16927b10dc0ad849484db24f4873826c927b24f4832863316523f4c8764b2984da431c49e906521aa15b42b88633166e267459a810b0b9e22cc87b8a5091670c0c71e426d927a419486a863321a2431c5d688b3169a2e1c59489bb116a22c4085826d14ea175c5d78b851baa1adc37a844306a611dc57a4baf821643da5d6d0eb127a419486a90c707722eb47e9856f13322cb4593810b21e52eb649e906521aa431c2b790f484db0c7c04783031fae123c302811f1f822ec45d78bad17562ecc1f7819704a209b420080c9207943d65958999165a173c08590f5149a43de13b8e38a1eb0c0c7eb8143210543ce118905b0e3a1c846e6868d02ce37540a1907f14994196319830920ca187c24790f18b7636fa877c3f5078d43b62d0859b07ea398a875c56f161143a618985e70c3d43864fe856f144d24f687490d5218e24f487544419bce110249ec56d21c211dc23a8369023e06f449e857115a60d5c64550eba1aa434486390eb08ee11d41b4811f037a3f04876856f15ea0d4c64550ed837a2b3c6458c8d07263252875d0eb0ade2e14867d0cf137543ae5958999219f042c86750e9a1ca439e2b6857116194396584856f1699438e2b88a9ea1c315b486e810b219e437e2b88b34a19f3e1c2fa87390d66379c86750dd8ae2267286dc56f153543662f48540a1af0a1477b5089a11228d286ad0cb21a7289c2b88a00a1a30d141fe83c6a19f1bbc21e843b021643344dd8359133943362b6856f1331432e2b790c98ada27f2863c4a102aa125480c85b3086e0d2c11c8f250c0a0f1c31880b3018636b404e90969c1b38343aa50c583e60902861c15d1d513ff67fe861ea1830a1418882eca17f173c2ea8b80a17b0bcc17681a302b942ee09488329c7709dc71d50b9812205a2816c1b9205942de0858de0a0ef17942e1454b8bd2152a563d0770be9)) (q (ReplayFast.packedGroup 6 0x46be1448032a35b0fe420f4d918b9e3642276c5cf09d9383e0308e0ea357103426b51a99f4e0a941408032a34f2c941dd8b60a34b17b421982890b8540ce6be84cd035240ca8d1c1371e8d03c607880f30b8542362ee8546830f3d640c350198942124a7fec43709293aa629687249d4b13ec11e8565211a3a940aa84a120320bc4135861903563aa27bdc2fb1ef50b9e0a182e7090a12ac7fe508d8b8e45e4752c23d09f615a42b28401211a0f12182c3051d493ece2528fb299bb026c1224cdb8bd2150a603ccdd180e0e6466d51a1816202bc18e519f83b6089a8cec34f0515466e20b841d1ed146661168f6d0451465e87885f0a32b0b6c7935193894a18d47695191862637fa8c7c631231b1294769518b83ea0a7a8bec35922f9462625d8fbaa30f0c2475d518593ee0d544f3518385f64606706909ca2ff0c5c0a682eea2fb0d5c56a517b862a163430e4f138c4e1294789861aa0470c5481182eca2f3128479251778a2e0cb28bac57113f136f68a58dbc93af154c4eb51338bd2170c6acc5031ab114162829132a2e705541774df38846120e39c87370df636346f98482a2e30b548b7c633065d45b60aa8f1509863d320fac1e703ea00ca8b5c4310a0619427bdc4ad1ef638fc6ee51698c4a16142cd5167883616728b2cb7b1445458e0df9156a2c309dc0838292907b20f4307515f8cee1c4a8aec4011f8e0f327c0c4a702aa3e027c4c91d1f1228fa8adc1552055456616f8dc4a2af060c8aac185009a04828a9c10720413e2613b8f88a2a3041c7c2514f8a3a0ebc2d04d919b2217d28a6c0c3083d452e1ff83c8a29310c42e142018226080415242dd8c5e0b747fc51479bb60cb28a2c051030d450e255846aa2832c34211843d020e24c289fc4a11e753d361798f4d05dd44f61ff83c6a2771cfc38b8530a27312ac2685137820e3e2a89ac58b082a1662899c2150a8d44c61c390d8a25f12ac30f512d8bd60e1c2a3512b8bca405a379c6e30de537ee2e98dfaa2530d4c6fdcdfb065937266e485f4a24f012c11548c98b8e13e44644f7b88463dea892cb070ade2d12891c1f90a4544862608f14a20b174c2e88a5ca1f709dc2e982ae8edf04a43b750f985160bb2878c5cf0ba6174453d50e787920ffc20087c6a16727ec2b78a1ea05740ac17790af833a060a852ce41214942a617782f1011a0a2a841c08b011a0bc282ac0ab016a06fc763428b85160a34019503d811602240c34dbd9b7a0f24854846aa05f43c480b502b8306061c06c81bea047099430e50178c520c2430f4fe7867e0f1a794c5cf1c71379e6f384829deb06cc1994def8bd6086c27c8542976337bc2fa4b2183b638ba49ec28506260bba42fc103052d1f1e31190228d4715c45c34109821242ca136c57114a1042613685c9093e3c94136849f021210a424a8159127a3f9c815410984da172424f8f29021107462b9859a821309b424f85c91e4a07440848a33143e280487c81d104da3f9c4b58a01093e10a424a81431762189451a85cf0f8d0426136849f0b92404c0e8826d1fce127c49e86a321ce127c21484951fce437459090e302863bd4081895b0b9e1f1c42f81089deb059c8418ef50d0d1a8e24f808f0d460cfc1b18367078e20fc01980b3202e4482351c08f211e0f1c05f86a3223e148a529c5950b391a8e529803283a31a8c87d81d08d4709b424f8fe703a210a424a90af0d460f1a800c103210129a65348ab705f62dba529c4ff0a3921de2518f3883a30744859471f850a3eda35cc5bf05d91a2672185f483a309b42e4849f1e4a0742118c277020640040b541d184da10a424f8495028624f47f381d110ee1ae4118856f154108c62e486050c4a40f41dc902f0d121a0c38f8d8d0ade2ce4598857520b642747b98231220a294a77ac5a720a921de0e88ef504da127c7f3893d0b920ee42b7897b0c0a40f4312899b21ea26842fa85750e721cdc38d8d8d20b63dcc84e823105ee21dc4b74ef59dea0742890c1eb0472091a77ac56f04da127c49e85c90c0a40f431290f50852127c24a81431dea40ba87ac5cf0ba22cca81ed01b03d640f2817c167020211448178367067e36b4816c4ff03d6147a328c5e90b8504262e785f50e721d043a186850e1e1b2c0b3816909a6135c190810907ca12cc0678650a05740b41e38031004a007c815502d81660fd48164efb850a0c3c17641d1a19209b40e88efb1099435e1908ff51bb93bee77d856d215615bc5264efb84da127c2e486050c4a43d20e8c49f0b92181431290f50ada127c49e8fe7050a127c2e48429011e07442f590d70b860f1c28280bf016600cc80b911f049107461428efb03a23eda77dc3b9046215bc2e78efb164d447e24f8429223b015c0298450a23712b437e87511e6237ce6f981431e5d17862e282850bc2170a88cc31d05d9445e6e48e4085eb0a1417a511586b2374a889d10f16c94446083843ca21f15c458b510d86ae10ea885c3f5079144262b78a02a20f15b4596510585ee21da881c5750baa182a164c21b059144062b78b14a1ff041c84350fb8d460f2287cc571144d43de2b88b36a1eb15b42b78b2ca1e7041447e50d3975a0f22861c15d218509b613690b3a1660f22861d0c305e13e167c28442a197056418b84950b72187a517ca290a9e28ba863c5ef08f5236e08388daa0df) (ReplayFast.packedGroup 6 0x40e2917c0f1023548b623e815c9fcf0fd47f3522b803648aa802c63509464012915c02f06d93f5606e819b037d1c6602381208aab14a47ea869f0e321552914cef106f2489e006873380261cca912c49d097212526bdc49f1af5488e0688e2300e548861f0840ea1271064849521f820a110a90ec5030712151a0ebc1d70c1d05a6377870b02d141968328442a4370ffc1e24bad8a02150a2b1cbad0b02158a90cc3c30925485e2b98d1ca42b0b6c909c1ef1b5d4816319901b0b42166c28f852307f613ec2ca91b304d208ac02583b100f9467e1788333033238da8bcc6330665456e02b91c4a25f019c85480f5006542ee29785291add3d4e1278f529c33066404580e11c313fbe0bf86049fd303542074ed182ea0572726c05d1c991abe06a826f081e1bac3574ea9811a09840634e4387d20cec1bb4d65832a04c2655c3b501be136c8d64ca189f6159264ec57f0b352ec62bf85649157127c6b248a38b923b42443c0bb015a3fa2437c2f7225d205e06880728fd312ac26947838c4a187a290c5210f051ac62808f008c2f205c16842058b7616e40aa86171e5503ae10280eb0fd21ac43a687e500d201942f685e5100a3fbc46946b181d612ac2ef85cd0bda17a42f290ad118611bc35847e98bbe208a075c2050042005c2f780eb0eda20242f6846f05c6048480140eb90de1dfc07587e90ef612b444347e98bda17343f485ef040a01a403282e3200604048cf8ac681d71dfc07586010b9a196e2fa87410e1e05a665084d681d721bc2e6877f0bea1d0c36583250e821c3c26b80d500b60c84128819707ca16e425587390d0a03ac24a8143092604a405f80250cb60f1c45588a307b205a2455c5b909563caa451c2f7095639a43dd82fb0bda1e5a075cef901d51fa62f782050bda228c2f287e891471efc05e80bb015a181c17d831d037e0b8c690489f81aa0c92443c5e50f1d21be2e686890efd214e250915a8e6b0fc40e2873490670ee42b1481785ee37e2075cf2b0eb1039607580e508791f3e13b8f10840b081423780bf015a107c6fb42058bca17a42f685df0b9a116c10286b111851bb608584428d631f9440282770efe234c43e80bb015a01ac03480670042005c3c58121020e1bb44498f15037637543588c7f191a32146c6852f055a3dca376c107095a44dc2118c9d19563aa4376420588b617942f485ed0b9a16ec3bf88170f7e1f2c3f487dd0bea1ce43a086ef0cea1c3c1028f150f9e10962568df2840b008400b81210ece1dfc3e5875b017602b403481bb1f7a10f422184d3084a12c426b813d0282321401e80d3040e081400a48178bda205c3fa90ff0ed5205e2e6877f0bea1ce435985e5102e20cc42987390dde21bc44091370f1d21be2568e4290a717342fa87390dde16dc435877b020e110c1a8851d110e0d6442948338b5e45e240bcfbd1ba91fee2f2806b00ce10bc90b47d38bda484a3bfc8170ff617b4909877f08de42ea3bfc86f0fa6481445590ff0efd205e905812910664814455889f11461744034806508de1dfc437822b03b6485440b82db0fa6041c13b8bb0a42f130423552158552481418f81ef05c5227e2f48d791fb6227a909c2d31fb9484609d8c22a41f01a4033920d8b7e16dc166520b80d20194116520981a20c8a903c49f0c09481609484771065195e3128656a40717ac7ee508d89f201ac034908ca4033c0411e86b8a2f718948bd5039819a40e2747c3271d1d049624e81249ffb12847fe465d80c2197200ac05f00291cd62978735025901c61cf803d00e147fe2be83c6a3fb011464944f18c4e127427851fb808e01f28fcc1ef049147de28e902d1f4947d602a836a9c6f038471b51f38cf63aaa811c61d04ca408c17880fb02b906d60da85f29e23040c71c430d8b163c42185c30d0616031a278c4b909e137762568ddca3e3026c12450978116022484b42cb8596087c16851cf850e46da8e0c5890b3919f633e86691f953b2e81685c703e6431480d85230a3e092404685bf0b6e13f427d80510136473c6068ecb2382008481551ef89fa0d8428e4093819a024a25fc4a1097d47b6291851f09fa0daa8f5c3672245473e3198c0d239d1c8e2508722a03314ec2e144bfa032126425f81a5018d47a62f58546a0570a2c253902b0065417e058905e831306240c280ef1eb1479e02a81208e471c8c8dd8032a3cb13fc28f51e38066054485451498bda45228f0d1b30b3d12de2c18564824b12dc0924c939926305a8efca310aa227d28eec38d099a11aa8edc57d0ac941c62f49070a3b3022c04682f2a3af46cc2ce5097815602d484b51c5811e47128eac4cd1852474e0d582eea3a30a1c7da4ffd82a63ff27dac42f1f6939b67368496a29b02bc8a651cfa36246cc2cd51cda36646c28e5c0570a3902560208094a39309fc15051c7834203d409c51c5867e00ca8e1c63f052146762e085bf2339358e13585949ac309f47da4c2f985e35841ca8d629fc33f8460b51c19b5a00cc20f80bd14a546fe7648fd10b3946ee250843702a646ec8ded13d093146ee2509019092a0f1c0a98daca057043c0a8902aa36316848d8859aa3732bfc2b78ad498670e5c1d18c3288a7114c22d8daaa36f17b483851b58a3e16fc27e84ff054a46be0868032850f0a1c8d742b5856a170a8d9c0b1016616528d8c3fb083d)))) (q (q (ReplayFast.packedGroup 6 0x4b94634825f18aa09742948da7189a31440cf819d18ce317430482ad041e1a7c360857a84bf097c6d9cc4d1b4f066c6284cab88c2318212fc6d704bd1c1e0f08bf484bf078412f8083257a313a12fcbf518ba097c0c58c5b18a2087c0cf8c5918d2314c63380d100760fcc3048fc91c9a1c1c1cd83a1074615ec6308c5f18ca14941d346d7833a31422bbc06b1efa031c7a8824b04ce315c62a8c5903923954105869f0d823a7c2ac857718c51a5e0698e4c8cdb4b0c62c4555809207861118c5a809331a406e8c55009236842aa8c61075a19b46d98f6d18ae007c01a8c53250207240f045559956319c6d08c5f009231546348f7d01ba0194295839306720fbc1bc86d91c56381c374825518ae09942aa8c4d0336399471b840118ca318c62c80d52441155662a8c690a56368462f8393067232ac63383ef06f21b64703825518ae1b5c33580490aaa0ab462d8c5d044a067462992d318b11556106800f1ac907867e8852504aa1a5c34881e0809336846358c5f18d2315406e80490aaa0e3c1c9839d18c23a6c632404998d203740248f6d1b4e0eb463292c718c1155662992810aa93f2e1a3838c8cdb101406e8065011a3eb41328c5d018e399412d8199189a313c1568fcb0cda381c81492aea5a7099404680dd00ca48d463292d3018d39567be852b0a52318472a8c6aa5d331ac1f380d50a4a092c2308c4d00be064c1088c5504c2315c36f87070af6182497142118326017c15687451c5a385c34c800f04211d16004800b0e894b9e06a824b04ce098c62a8c571b760952972c3f107e63184971c45918cd4b8662682c318b909be126826ea5bf04e46264233849a08ca76fc195032231346278edf18a146de1338ba1005a03ec96f85c3236e17a410e52df805a099c29a92bb04394b7636892bb1b2a360c630852506fa0e6c63452db8756319296ccc5b043e314a957d2af18a54b5e1cc84db18c9095e04282571c593cb67028f2c9d0b316c15e8c4c9957019406e8da1033e317c22c8cab18c2319419c83e3072231a47be92c7080e031c125826504d2315c7428c54a5ab0e5c63452d3838a093c06a84070802319c6318c51010e0f8c03192c125a61b647158e071c5a08240ca81910552313476f8c4ea5a70cec1bc92d18a5631a2967c0dd1ec22fd496092cd80764b2e0698072a593094462e52c798d64ab462c441181aa1042962c52b04154b0e9568c68a5830e641c88bf51b42317a95fc2bd18b54af60cc8c50a5770adc62d4695810a1a52096c01302594ae606a825d07323fd295bce09256b021404192b398ae4ac61748c4e9c13093c03086a68af314a470485788aef0ff40358529049e3d4462b82550d3e1b042bb855721a14abe1128c5a9c1300040058e08a55b094c06a826f0a4e0e5c1f186ab1c560df2375cc5904a603541cc8ff518aa1bac76ec21f18b51bae62c8c690732094c1f180d518a600ec03986450c9e1b343758edd0ade3fa273bcc511cee4aae07a8c4f03224aa622e8c66a54f14bc19c83f106fd3aae26e846a8c733f2c31c8eaa8cc31894063830d0cc23b12952c29f1bd6014c08e44e98ae2281222fc4e91911115622f84550b85302e605822ea547362453c493f91ca24fa657c625248d0f4e1e88ca4879f0f3c65783d318c90f3e1eb83cf18c5048e0268122a4430f3c910457984ba1b5212cc2590af12eb62be8baca1e70bcc0d182ec89cf139c3a444df8b8a4a5426f92a112db08f412248e591ca43cc4b652a181b646b22afc5bf0abe0bca94fc5c305ca15a294ec1db0ca939b62668e6d018d4a6e06f91faa53323842b888dca52f160c2cd52958c561682949c04b00f930fe1cc8391187d4a4678b8368a51f15c441a528d884e1942945c117094e40f2944c4ef0b414a1e81b8ecaa50b0c9c8414c7398e640d2736c0b9016a023c0458e6ca12f180484b4bf987362fe263acc7519194a0e315859a9f2702240468f929f7f16ec7df528198a6145462f42f5811a022c18982f4a4ff0a148ec527d811e02342b4527b8b7a11aa784c08d01163c2272dce5b1f9949e693c823921f149e6019815b215149de27d802f047a0a347808e9d05e610040ad83c4a4eb02340478e9ca0af0d9c82b527383de090273cc4c11cf1240e06e8f6c91af239c481810b11ad43f62d885af070e43f2938c5ff0b4138762e98e1d16f549be2b88ac8a4db15c44fd526b838a093c105407181a601c2934c1cd22b512de2d884b6a4cf042424951858b8e17242e59185141549962e981b4a4c7132476252618ae22b5292fc571140549762c6859aa4b717fc92b52598b6a476292bc41b0b4149562c4859aa4a717ac16852518afe188c2cd4cd99aa633641568d68a49f067c0cc902ea49b0c24314832ea49708e41794e97803a3a5a924c0dd0375473e8e78032a48f1794265861ea48b0b8c11451d3834a474a921c05d2485307e06880d5183d490e02f8063181149060c68c04804700c40148023003a43e291fc5c9240d40262569008a3b71274252815c98e314048ed44e989d231c291ec0cd1b7548ee07780f3092948e62538450a46f0b4c7614ee18afa3b8291ac08d04ca38da6b3cd670a56351a919c25b041d48c6295825b0e7940962f48505243a00ca7fac3f1204933b6065807298e73fd47d1416199da058463944e982c233aa01fc03f09d2) (q (ReplayFast.packedGroup 6 0xbc1bc838d00c231340ca83e50aee0eb45fa4577805e0de41c6838f086607841548061189a1b041d48c5b18a2317c01e84b518aa0ab462e8e4d1eb6021407f855f85d2315a25ac6c11b06315c0428e4c86f307841548061189a00b406280b3043a31541568c5d18b63acc62841e180c2313436080e303c20f7c20183fd07ee319c6318c65032a021c2bc8e1683c30de463281e118a23d846084379a5c615e401781e1071a14942198061189a1b040718ba1032a0f9470b80830e8a313c62a80fb0c7507861bc866b0c960eb45fa8c590752078462f4469902e0014104437980c23134162837881f303e4635437980c23134071813086773134162c19525c507867718c6880fb0ab4104406180fa0184635826504d603d4739406198b232ac0308c55114a2fd402e80f5189e01f41338c5d04c2315c74d92ab0162020c36080e300920fc43318e110d5a057c0f0831f037231420f0ce9b1b4d018674d845d18ce0fcc955806101ea313c04186c10e6503e62bb8c6880fb32ac07c8c6b004e0084024807d018e078462a86c118a203242aa8f6125823fd45fa40a981521c1425a40f981ea03e407b8ba106760b142af85c2858b0de403e804901ea03dc7578c5d067619fc63180270042031c0648c4f0d82038c162831d063e316413886a90cf63f342348c668cff1584179433b86f201f47578c5d01f203dc0178ba11ac63b5c630833b078e318a19dc0270042012403e80c70192078462a80f5189e1b0407183e925520184041819106750de60138021009201f406380c91d5e31740f08c5500c203d4627808301f203dc36080e3005e2e8430a86190b86319c0c88db318c60fac19dc0a90cfe3f3203ec07d025b229436b8bf480fb3abc62e807d18b60ae473b407d87be078462a806101ea313c04186c1003602a43318e2d0cfe381c7158f7718d60cec1fe83f518c23194297812d07be02cc1bc872700f90cee07a8c4f01061b041ef81e118aa0184054867f1eee31ac7168e2b0166038c00d8c631f9a319c20183f918c23194297833b1ca60de403ecbf5071e01f27bbc0e3080e10047bb50d19ec2314280cc021004e01240648579018e0fec6324eaf81ea0bdc07b82ee8e6738b4715846118c214bc399837e9cb714a463441e1a57e07826dac52718d1078607c80f7005a2e8410e81e118c218ee29b853f0b8507865d080f901ee00b410e8e5518d6149407a8c4f0d8236d40f08bf50c760fc4071857918ca0fd41fc8c6318ce31a419d839b1cb60de231dc1e10c762fd26dacba101f203dc016821d1caa31ac01080270092031c6da8bf50cda037c6324db5804e008402480c7019203e407b802d043a03d462786c10c772e8472a8c6b07e214940418c69073639dc31d46c184963abc80c8c6b005a36d4360857d04391b066da8c5904a21b02757ceaf18d640661298c589eef319c7e68c629b6336c40984eaf9b6a092c071802d1d5e0fec2028407080231946308c6718c63ddc10e82a925aa40646268d651b6336c47215019805a36d41258f77043a03d41618fd69eef3abc2028c610802318c19d840718ce0fec6328db5014e038c017801b0042009c5d0852518d20e5c1bc86d30cf60a2c7e68e5501fa313a757c027049600846da802f003600b45d0828b0866395410e859506264b2462c4e558a6a40626dacc55049e31626d9c55d078d1b560cb8e770572317212fc5250a7a1c9c63041a198ae012e04286a68093097c5fa8049071e068463280af00fa012c62f839d18d1097e02481a118ca06a61d18c6880930684632804907ca4a020c5c45918c1012662881a118ca15e40d4825f18aa062c0248199033a2fd46278c5d0106096c36a457981a639520d4c5251b6631840d48bf5075a36cc63080c3015e0e3400f807c835314946d98c610316030c0d48579071a231419e8c6318be021c6da41a984be06a462a45798a4a36cc630825f18aa062c06180c1075231a462f8579007a31ac7268085010e020c62b8c63189e15840d18caf0b2936d601e8e4c9b6736d46d94e9f87223a8a6dacc51034231941f1825f18aa01240cc819d17ea313c62e80d30e5506860d08e54914b155462841a198d2068436bc0d118b115ee156852b073648c40098e288343068412f8c55031615ec630852b073648a40d4c25b035115ee12f8c550af6319c0d0818b114a318c04386d718ba3ddc34c8db508c231326dac25b055a08240078e16914b0eac452457984ba15e2452c34504be315406188c51b6a14944528c5f007a0e8403986451c26095462b83c70a0215842a148a5918a4534868846d0a024a420d0c0c325ca31ac2bd8c6707de0fac6308c63068a06841c791ff118906869728c6b014215ec63383ef18c2068432283eb18c60d140398035007a0eac62f88a5229906867098679014e097c62a8e9f0a4a0954105820f18ae003c0d08c4d055a06a636b8c5c8343062c06181a10352313c63383eb18c60d142b08eaf07993a7e74f92818af6319a74fc3eb2502318a12fc18b18a215540cc819f033a2fd46278c6718ba097c0418c6b18b6087c6348c5918a60344128803b0c12319474f8e4d07de0fac6308c630a7a4a061d588c49d3f0e841cd8c5f18c214f41d346098746182274dc0d11cab31442aa8bf49b4f094c13846c1a5763172304c3e51c9915ee0cf8c5084bf) (ReplayFast.packedGroup 6 0x31641278e9b04b231a2001c00300ce071c1f483ef18c6009463341c798b2012c62a824f1d3614fa012c1c718ca0fe44528bf50092386c012838f25ae107a012cc590096315412788a517ea3a6c7fa8c6b18d209942958c5704aa1a7c70986db0c8a0dec00388168007071c6328c590096315412788a517ea3a6c6268c5b004a14940f08c6b18d23df41cd825907de319c62884e1000631744438da480070ab4919869b1c2619ac3228fc50006205a0f0cc59009631541278e9b03c1009662c804b18aa093c74d802518d607861f88532804b071c6328c590096315412788a517ea012463483fb0a5619cc398872d18c6319c62884e1004a315c12a8e130c8a3b8c62f83af083d009691a8561004a44f20e3cc590096315412788a517ea3a6c1cc83e325a2360207ec05d0cbd02de245815c809722945fa804b04d231ac0e38c650c9602dc0258c59038e31941308c571d3622945fa8c690746078410c8c53118a03f205bc04b04d231ac62c81c718ca0f9c1308c57010a099c62e824b016e01a474d88a517ea0e3c0f08c5303964b0c6308c6925c622945fa805d00c2065c3048711006a1b9412b41e1807601cc32686ad04dd071e025826118ae09a46358c591d3622945fa8c691dba314c0e3826f0aae15643558c631c623f9c7718c5e81fb072c62c88a517ea012c1308c5704d231ac12580c5016e01a40308c630ab203f47718c5f00ae00cc19e834318c215ac1cd852704322bea025c0690092012c6328e1b18c609cc0f08c6084e7012c632806900920fdc13941e180963194034804903c2319c1fc82739efa031a0f0c04b18ca01a46348c59114a2fd40248f7d018e0fec635852704a61cc40a9c2ff18b5012e0348c59114a2fd40248c691efa0e8c063827302a631849568c6b0096101c200821d18ce318c15481e11d0a36c472180030db6193c162427398d209cc1c58c6084e714941ef88a517ea0e8c62c8e9b00924ab4635840118c6394c36c8e2b0d5a1ba420884cf18a206fc18f827285ff1b540ca8c4c858b0e6496542b59d724b2a12cc39b1b01095e019833d068a317c6318211873a48820e9c3e525c5012e635840718ce018c2bc83df03a6315c126804b03c23b7a0a9cc591d3610141fe8c6b18c6054c0e581d318a63d7462b415387fa318c2018c67080a31ac74d8061043a078438383a302a507860ca819725c1054e02e808704a60f7c8338e4d07a200d419e8dac825b04e422b8463056903f602480691d52315c32686ad0c8a1b3402e8f7d018e09a41338c5918d6317474d83ed1dde369c17f825880c32e8401781e118c20de462780fb01fa01841ef83f107de0fa41f18c6b18ce318c6328491079a15742e1861309b630a2030c021004e012412b8c67025a08446358407018e4344628812d042231ac29c825718ce0b140a98c5503c231840308c4d00be1b042aa92c117ea316432f837f0db21b6c703864f08d204ac03a437f83c23184960821118d6095c633840706f2313c0178e43096a318a108cc5903c231840a98c5504ae319c0968021004e31442aa8e5f17ea4ae4632412d82a631540f08c6100c23134360837f025a0ef4635852f042231741318c5918ae4b9c12a8c650d3e1b6c7bc92a718c6365c62f43bd82a631540308c4d0d82038c135826518ba315c0c982ad1cb90dfe0a98c5504ae319c1bc8c4f00c2313436080e30922318c043812d06fe31ac1358c5d0326395a1bfc12d06f2313c12b8c670922318c23e815318aa07846308061189a1b042978211077a31742ac826318ad054e628855517ea0dfc133826918d602c412b8c6706f2313c0f08c61009239c426e86eb02a606fc6328ead1b350dfe12b8c6706f2313c07e80fb00c2313436080e3005a2e84162837f18d6395429c821d0552385c0c991b718b90dfe2bb837e8c971bac630457783c219b463044b589220f121bfc25718ce00840138c651cbe3142162c021004e01240648579018e0fe46324257825a0de46278257058a0aa4016857718aa099c10e8ba101fa03ec72a82e918ae0214635852500c231340ca81e118c2017c36080210cca19b436d8c650e52318c70c8c50858b15dc62a825704ce0184626819506f2313c36080e3058a385c042855e858b078463090190589095e0968256858b31ac6da82c484af317432581e118c2038c0308c4d096a359433786db0cd215dc62a819506f2313c07d805f0d8200b470b8257001a315c1bf82610a4a3d1410e464b896a078463080e300c231346b2866f0db615dc62a81950d82192c62c83771d36003470b44b58aee31540308c4d032a078463086c10552316462d8e9b0446087c3258bf518a600ec039864f096a393436d852519dd192e1118c6907362fd22bbc57718b114e61bc8c4f005e14e2299c52f0a6515de74d8061189a06540f08c610d8214fe96885328a7302140438c5718c610042b0815b079914ce778922706fd0de6013802100c2050c017801b051614ca162c1e118c2018462680e30042009c02480c90af2031c63283f907ea319c7728c6283c32e841bc81e118aa14fc29b907283c3018462682c503c23162299c43301fd07863608e9b0a660de4292869518ae018462681e1055a31747048083256114ce1bc802f00360084013802d17424b9463585390a6641d21bcc02f06f20e3496d92e30af2))) (q (q (ReplayFast.packedGroup 6 0x10dc21a81ec84c315fc12fc5e50c4a187212cc23d0485095e8ed8e82849b0d341e5424b9dfe015c75b42358ae215b458b423396d2429c5b2418b8226062a105c1f104910826089803483f715fc30e41e18c4a49720e9d1f7205a3c7c7d2912283972dec6ec909c8353160c7504153835217445ae81530ba6298c6f78b5b035215c458941a98352054c6d441c9862618720d4c1530351071e1c3909a8353173c0d48b690ba22dac2b686b116d9070e28183890a8106a62e785d314d617446f78b6a82a717442e985cf0b9a054c44c8a6b16d622742be8b6d0352171c27c901b1f52015c10d81e9243a473a0d4c5cf213d06860f7923682a716140a9418b83f600d20a9c5d116ba17442e98a6701f312ec31390e8819300bc00f811a815702ac4d18103140d02ae082810712cd029604783ff1edd012e034804a80fb0d841b3844f235101d6141810d10b901be17d8d910ae61672030c23d18e1012611e8568808f07ec08c82a4804b07cc80d400f84d63dc2006c0ef1da1002e0238ec08013130c795400398a2002462c825118ba093462b825318d6093c62a80a7114a2fd400192dd0c89000e0018c5900163184004824f18aa4b3c96c400b8012094462e824d18ae094c635824f18aa4aec6ca4009800600240058c6118a2074c7b0400b80060f8c8684009801631540048003019222945fa805d18b6314415b821f064e314c8d08c59001a003c01a82e3004a1f1c63092cf0c8a4b740d0403584fe0a92012c00f0012002c62a800d000622945fa8c5118b2316c15b83272342032402e82e30f8e36540d0400f8012002c62a8003114a2fd46288c5b056e0c9c7b08e2718d61bac0c5400d914a2fd40128c4d18b60adc0018c51064e3d840ca8c671c4e003c3258c6a801722945fa800b18a6071400180c9001200343228e13041200d43508c590466315c1058025189a4ad4174865d031a313a01ac00b18a6071400686451c2608240048003019222945fa805d038e4ad4388400d8016314c4528bf50076000c064807318a206a47b0400b800602b44528bf500c231447b0800d0c8a095462f800b0d3e381c36d8035010a021c62b926918c500d64528bf5000600946268c511ec203247e48c6708b231841cc8e950589002e00188a517ea002c6288f61001a191412a8c5f00ae00d462c8009019208240e392b6806b22945fa825518be000c05680ab00c2070c0028033058a0cf4630400d801222945fa8025189a002c00180c900ba384c95a8711038e063470192b28017000c0648c59006a0c7c3248003019222945fa806f001a0004005403598b200240128c4d000622945fa92b5001606340ca8c4f18ce31447b0800d0c8a384c0078c61257231ac71382a91c06157a007c025067500360018025189a31447b0819518ce03244528bf500ea4b040c5400b98b2009462688a51c1e2fd2004cc59000603244528bf500ba00946268c5d0326002c71686990cd2002462a82ad00fa003c7e24009801200946268c5d032622945fa805d0006032400587110c8a012462f800d006a00ec62981cb000602c405680ab114a2fd4030821d0a4a00cc8e2833d18c631843988c68801b00946268c5d032622945fa805d0006032400587110c8a314407c8f60801731740128c4d000602b40308085010e002c62b8c63001a314c0e6915b18be01243228e1300fa3b7462a4049800622945fa825521a1003645281db0456000c0048c511ec203844528bf5010a315c00680010192360c63483a300e61914368825f0b39002662e80030092315405290d1001200041548025189a03e432286671f8903e64528bf5000603240d48072814b00946268193000603244528bf500ba1c4432280f9014a095462f40f9a1a2000a052c025189a064c4528bf50006032405680ab00c22e8462d82b3057e012c629803b03523932025c1cb1e59012601282031959009665580490c8a012c62a92d108ba0094633404980c2012409c8c590096315415492a9049e22945fa800307de31447b092c1058a11a40038ecf0d3d012e0308049257e04e2012c3ef0da2000c4528bf506fa0e6486840038006318402580250806054c6334025800631840258025189a064c62e80a500920634627808b00d606546338da501f1012e0f08c65014a000c630806b18b2012c62a824f114a2fd474d80610092072462b823518be00f41cf82551c9a1914043800b1c26318c10483fd05523d441258c5c846b072462b808d03c23194052800318c201ac62c804b18aa093c4528bf51d360174024833d046a38b40438c6307fa3d440638c5d04ca31ac974804b18aa396c33942358392315c04681e118ca000c630806b18b2012412b8235071a3d440638c5d04ca4ba211acc59009631541278e9b114a2fd402e80a5000631841fe8c63010e1a9a0e4c1e118ca02940018c6118b2012c62a824f114a2fd474d805d010a072434a86df1c5a14943528e3104aa317c19e8257118a3f44631823518d5095e4528bf503c23194718825518be000c1d48c6084ab00f41cf92ca83c307840018c6117423a642778c5084970ab496f41e180060eac63040a580063184035804925ca31ac0528c6707ca0fac6328c630756386c2c488c4814b000c0c540259956000e01280a50005071e1548061009204ac96f40258096315496888a517ea) (ReplayFast.packedGroup 6 0x15c4405447f901211fc4128625229e202c27d856f103d11fe51385390efe11fc25584ad1e2a204a23fc80908ee208c23f877e8a7320243cd84771046289c3bf8a3308122024237876d0a72203a519c80908ee208c2e7806b00ca11bc2fa876d101e1ce408286ef088628b61a883b6944f11cc404405580aa451235fc23d1e820bc42da85bf050a06ac30286111e010e5e1cb8c4b0d7e35fa1cbcd75072e311a50fc5730395285618d8cae941b18942cd437d86fa0c2c12f4a01862607ea4f8c02f00422174748923693c7022c829434d869a282c1a989fc93a72d9c2568b74938b02040438c6e9357361c2284991a292473a4bec5c3086f10dc21a80328dab16f436a440180921004780496b889a047a49fc23f248924de0c68cc291f333a40c68cba914b4904607489d8a1208ec2b248999992063467a421181aa0842046c08d201d221e5688b0b06ae2c9a2b5c0d11c463b8a1e0cd891b1e427205cc0b90782125c24c8da50b7a15aa437c6251939219611e8ca090bb0b4c6f545438b7616fc2a1460f8baa12b430748178ae22c623f1c6b30e591f8689c846a8eab3e0c7c54745871a11aa35acf8b0d6a22ba39ec5e5067a1a6c1c6463da072387c31e4733864a392436285a78b4e3fea398c61f0e1e1fa2396c70b0d8a1cb419046418aa61904886472d90de134a394c02515511c9e0f985230b42192412447218642391c720471191ca24fc4d58103141d1c1e2df85bd01ff04d407f4705950e154c55946eb8ada0492372c1e503e200ca055c0ab126e042c47846df82ce1a1c3418dcd1ba2379a36cc9910aa626fa36bc3210d8a1b1c359873b1e411b5607f8d588d9b32549088cc68d832aac2ba8aac8d5726844cb8b108d5315cc94146a58d6e19d438781410746135a351d0510d0d0f6e1ed816c8d432d444cb89be8d3f15fc73c469b89923d8a34cc56d15d906be07081ae88af175422b407d894e01f21cbc397187d1a562e4928c87cf0f9c7f445a3805a168a33fd28b20a9024e0c780928cdf0e8c966466d8c6648fa335c3e31d3d07ee31281fa838717a40e144d989b24a82334c19b1c4100de01b8cec8cc717a490e465d893e3c6a32dc3b52535192e2f292628c93036c7754643862a408a309c3ff23a912fe21784be8c13101c81945cd868a41e22d1c01b237515e6890916c8aef172c6b045618c4a44d2263c4c721951566605822c89df036432144d580a6378a0bbc24f258902de0d280ef02ee02da1f8c25d07e113462dc8ebe896b153457d4125896a28cc0928a1f09a2135425584d30e1a1cec2fa85d109dd13560928a1f09a212d451986251f7628b42e8865a89a312d45198125143e28d426884ad142a156450684d50c0212844b58a0111f204140b48f2308860f5426b44d5824a287c26a8a3509a212b450a842f24cd15660928a1f09aa28d426884ad0ab1157e2e885f4896b18ac0928a1f140212d42068560896b11c45068a010abe25ac25a856188ee27c22afc471141a049450f8a010b8a3f9450a842308ee27c41a98ce2896b0d4c0928a1f09ae12d43854559942a14c624f85308aab0d5c90f45418c66495a29fc0db208d10467a184111bed14e60828bb28a6712843904527861245e2262c4c51d8913be8b48a2c89ab12ac268c4d50c6628d40928a1f1fe628cc6f284ed0e8215cc3878dd709a113560928a1f146a278c23f8a33146a41644e9908921ad11fe6f284ed0e8215cc387859d081213520d7c3fb001d049629384ef140211cc4f8835311f211fc0d78fbb145a1f843f185d10bca17d439c86ef065a110c50a8105024a25ac0a78f12835f11d40d78a3289df11d451941af8a4e11fc08481af146a14cc72087390dde2804277832d1db22852299c6310fc21f8c81b85a10b3627c420e84170aa2031c2c48a2c8a63042478d41af835e149e50684f389463d220d7c1af140213be31883531cb227c20d7c0c3018228d42e7847f0c621f843f184f313e210640d784ee89e70e3c51a85cf140215c45138ecb09df25ac2fa8739096b1bbc221810511f111fe26d8e7a88d30fb46c182ec87e30fc4297873c88af13dc2ba8530889f12fc1e08009018d11160f9901b1dfe398c862441187f645bc79380e1001d100e275874887fb080c6e14227844e0fb6133821c87d70f8c20743e989e6168c7cd856480bf017c02e813e87a31d5430743cd9cfa15a21dec103020e25f21bfc0c90a16372c00e811a86fb0c2c657830c86f715342e88e2e86f30074016811c869b27b419dc9e506b2279a193c113021a356214ec29d1eb10afe1ca82be85ff0b141f18f9c857f3b9c72142b381e6428a141c23d24ee3a9485e42739cc6358c176426f8ae215bc5c3424d809a297a03ec24d00fa15bc2388b38849b01f42388b8e80fb1114251807d16fa2cdc126870d0e76362453f846f160237d45c6828511921a8a126d1ab08de2c0203ec26f093e112422584a3049a469c2b78b1b126a11bc56b82730bee1ce43a086850e1e134c23f910710d221940b3810300fa2812139c55304e62cb2126c26f049a15bc2378ad6849b127c224844b094615bc592886510d215b4596807d1f5209cc50290f50be21d0433a870f126a3c443e7810309ae09d452a81411f6e0e7c1268ca284e7154428e84f9166501f60fe807c84df26842b789c480fb01f478282a483db)) (q (ReplayFast.packedGroup 6 0x2b426781bf017a04a4035806900ca008400b812b1a2e321460a829d02423424147803b058a0bfc32380130d22077a095c0bb015a133c0df80bd025201ac0328021002e04ac60e8c8d053a0484685828f00764b2c32386911ee904ae19684770ec202ec05684cf037e02f409480650042005c1f1852b192a0a7409082d3100a081c0958d0f184600ec34b412b865a11dc402878b017602b40df80670256331a106c32d064602ec056806b00d2008400b81b908ee11bc08e82ab041a230c3c5887d020a32142578c8c841b0cb4239877f055611fc237832300b6083415685d11c9217d439c87410e861a1438786cb1df2134c26b842186420f9406a8251032e1a9a156c787020a21d2106c32d08e61dfc155847f0042005c237811d017602b40dc812900d601a4033806518fe2fec6428c8d055a3c8c26984d707de034c2108f530c6e3ba472485d3041910862e8852b0bea3f0c39c872b0d0a059a156c0bb015a06e4035832d08fe008400b846f023a32340348c8500ce31fc2108323017a21d429582d31f860ab43fa4421865a11cc23f82ab08de11dc19180bd00d2019c7de82e301d6108443a87770f9617447888c210dad108605d80ad037201ac19684730efe11fc1558021002e11bc08e8fbd191a01a4642806517f6019c63f83230252265c79187dd0eb6134c26b85d1032a0fbc06988251c910aae196846f08ee1e943db82ab0f263ef484342ab865a11dc3db846f017a11cc3bf83230f5e17443b186890bea1d0438784d707ca12ac81387370eb2008400b811d017602b40dc812900d601a402d82d30f2e15dc09582ab0276034c6428c8d040e197a155c7971b1a02ec05681b908fe01ac0348065183a3054297852d055a0aac84e8c2518321c943dd861508421d722bbc0bb015a06e42a5c06b00d2019c7f544af8a563252196c0bd025211fc05d8021065a0b4c16f87ef108612bc7b390ab05ee212470a87fb02b912be05e8129065a0b7c191883b095e152c094847b094a18c478c928f105114862e08450895f02f409482df05a61fbc094884308fe17944248ecb05f620d42a68fc2865b0c8c094883b0ede1f0c19684af0a42040c3cf854b01d618c4451454b88da04a442185d10bea1d04387806b00ce1dfc21387e908d5148605e8129064620ec196884308fe17442fa87430d961ce435982e30f8601a4033829304ea1484075853990b20c82290c46d095f04a419688430f861dbc87f882a865b02f43e1876f025201ac03385f91ffe11c43f7882b22c2041c35b86f51f1620bc23a842f0e990c8e094806b00d20c8c19690ad211a177441a85470a0212ba287c1ef1e1d0cb619184770bd235e47ed850106590c8e292806b00d215142b985e30a1e35e481384ab09da15b4191450f8bc601a403585450ae6402c6bc9027117a12ac27644d183b641ba257c56d107d0cb6465856d116d0c8e0358069119e30e446340e585ee39a205ec0bd01ca203c3bb40e5817a14e4072878a858f11cc3bf40e581ca206c3bf40e5858e483c033806909a2039405e85770ecd0b1e267847f017a02ec056806b00d2019c0328757037e1dac65f8d251a26305c2e98d89055a1a243a183ef032a1b2c707832281cb02f4363853908fe11cc14780eb0efe01ac03480670f1612bc25580e50b9e174c2e8878f0ed61e1c163920f0c32152a072cdc90bea1ce439b86ef1b1a03943c787fb0ef60cb41ea8770895f01ac033857b08d6409c3b58421085e174c13b906f1b121dec0ed87391bf61cbc1a8850f0a41039603480671bf240d417b82c70ed502f605e86c70042005c407812108e6400a05ec6c708fe02f405d8069101e207c6898fdf0e12039425788810f361fd418e88088f3701a403382c724060bdc4098874895f12bc3cd87f4895f1d7c03380651fbe01a4689838f1b121d043a1870f0d96234c1f784730ff61dfc43584af197e305c26b82ad01a6209419148d39b121d04387847309a61dfa072c81f01ca1c2469f81010d8e11cc3bf8f2309a5208e13f91728ebb172c13f85c281cb12ac384881f1a7e04040338fdf00d2344c03590270af603942f2846b084210f437a87411b1217dc2958547100515ee035806900ce13447a340e580ca207c363806708e61dfc60b87091a7e040479184d701a632fc0ca8fdf07de01a468980bd01760c74690825b055a15ec3ae85f71c2e1ce437780e48e13207c69f810100ce01947ef80691a26203c2e586c7071e14e423f80bd017621f46d7829b10461dfc65f8c170e1212ac1f78195204e234c2bb9077100a0c741568d2091a71d8403480670842134421e88050dee0ab436583232412209612780fc8e1334fc0808d2b09a6116c38587091fba1bbc6c688051f1640d444987fb11a5208e318880f103e34fc0108017231a047240fc0bb015a06fc40dc4730d8d203e23786c78a7211fc0348067025242b44078d13197e1b1c3f782ad1ecd204e2978d90901f14e4856847f017602b40df81290d8e203c3f746c780d2019c163920f05ee04a4035806906421b1c39d91e90bea174441d480f82523d9c85582f71d762122405c5d320c1202617d8d208a733fdc23b80bd0176371418e847f1b8a01ac03481290fde212417d862b0a7217f42ee8d6710751d368a1874c8f37179c7ee476d89ea44ea29cc06900ce336223fc47f1036) (ReplayFast.packedGroup 6 0xf3600283cc83db00140f640a5800a0292159c00505651ac60028d588d2700148994327800a0c9a0d4c00503510df6002837c8d23001470d468f800a3cb233cc00522b5003e002800e8cc30014330466f800a49e232fc0051e3d18de0028e6c8bc7001483a45a5800a40922c7c005246915ee00290f8861700141854577800a38da186c0050619074e00281d28abf00148cf455d800a1c8a2a5c00523c514be002919c897f001425f452d800a46d2290c0052055137600291c489a300148e84305800a0c12257c00523350a1e002828683eb00140fa428b800a0a2a249c005215111fe0028fac88fb00147b44437800a3bb21acc0051cbd031e00280c680670014019432d800a361a12bc25705ff498457b425785fe095a191c9ed21fe247212bc323065a15c412b432d8bca189489082c503250c8e2f28625159e27b44cb8989224215bc57a82c58afe08f416242ff841e0b1c13f85cb0bca189476984a9098210bc73c861f20ee3ec424d82e924e50b1e002827f22fe192c78485e522f6031c04d91f8855b2b5448a90ff13c9083e23a820f055a2a2a162c0a10c350ad62b88914841f083c156c193055715fc6d4420f8c4a2bdc25d8ebb21d20bdc107429d82160414475429986b2245214ac0bf1e01096e0c9820c84af27944cb8984841f3d9c51f41938ae2064a106c147159d044e2bf84b90176044c73485b917620ba49124207932e27b20f1cd73210d028675a80a11761064e2b68ad282b315b457f41478ade2bd209fc23d0d720122095cadf22fa2bda094c005086e48640194113893a12e42de85b70926157405d40eb817e170a069c28d04fe046a05fc0051cf902f62c786b0817712e478540ad8316019a053c00523150286283921a80d7405c2d7902f02b6056412b40699bbe135a033c00516ae3cac11c84368077001408991ae800b001401d82e12415019619c835a80b70ce439a403b80d20194116800505aa029c402806500d208ac0ed878b00b61f9401d80a1081201ac033846f10fa041c14a86b70dea1c3c7c5889308e61dfc075842f0fc1029e01d805b0142029c01d84190141029e204877f08de001416a84d70e161c34377873b0bea16942e987bf0ed644443fa40a19bee001202dc00505b6482a01dd20b215a01a4032822b000a04a416a87ef05b613443e14037895610246e440218a420a9200bc4a90c09001e24f88c0800b02ec056832d08e606fc3bf80bd02560c8c00287870ba217d439b8d8d0bde08340348067000e04047e7877b055a0b8c07582851fc60b443c7801385ee183a003c20d065a00142378777017a04ac19187870ba217d439c86ef01763e2c843877b0ece1fec0aa82d304fe3d32002c32d08e6034c050812b065a0c8c05d80ad0efe06fc002840908de001c08084d70e1a3c8c39d855f10e9001e00384d70e161c34377873b0bee37946c4852b118e21d440187fb0fa6223489b87dc800f01ac032900d1839001609f877f017602b40df80d302560834196832300d601942378005183a308c295887520ca041c3ee87d31006174c6fd8689111a12ac78a4005827e02ec05681bf014208340af8129017e01ac09d8013000a1a3c34886d10cf2191c01b8007192234dc6998c791c8605d469d8cf30cb2063407480a6800f0cb423780bd025201ac01092cb000e00ec00b8c8d053a342a00bc3e306ed004e050813b065a11bc23f80bb015a06fc069812b025201ac032805b0042005c14781210dae1ccc8438c8d1922064c12d8c1f0ebe0f8c32f4005814204ec196846f017602b40df80d3017a04a4010814703c6004c00281c505fe324414e8d0c83c7034c05d80ad037e04fc196846f014204ec0a380bd0042078c107829d19220f8c2578206841f34341f182070a56343a103c32d08de04ac19181291c52202c43a41e39eea034a0a3c0bd00d60084646829d1eea342a09fc32d00d6019451640d3814204a405d80ad00d601a40328299037e345c60a813b190a034c68c813f1a2a00f419c82fe827f02ec05681bf00d2019460a806b1a2e04ac05e8129004211348f38d1b053a0a3c684803b0cde3d7c17f86470a9a004c34881e281a702ec05681bf00d201ac68b877f02560cb420483af1a2a034c32286d1027e174479b413f82523802069c0bb015a06fc034832d075e345468d8065182a3b8c68840a788fa051a050c06900ce028419680bb015a39d465d40a1840e0284053813f01a604ac2f780bd02520aac3a08675027a040401c80730c8a384c10782a905c60ab60f7803485570c8c095832d017602b40338021002e3624401846f08e61f4c43a81bf02421f740838c7e840f04fc0698129017602b40358067053206fc6618f53197904fe19680bb015a019c0328e751809034e09585d10bea1d0433a8129017602b40358067027a04fc01c8207198606fc71084dd099e337c67080d307ca0ad2103c12b0ba217d43a08675027a04fc01c8129017602b4033852b0d2606fc71084cf19ca034c1f182b483bf021c0418cb882570cb42378323065a077c103878b017602b4035806900ca04ac14c81bf0a9604ec60e8c150a56484214cc4730659081e23b832c83bf11dc461412b865a0b1c106832d017a02ec0568021002e133c0df847710fa04ac26b870b0dde3e2c44987fb1f9e055414e8121053248dc7a6412b8176))))) (q (q (q (ReplayFast.packedGroup 6 0x15c44cd41fb9b964692071c5e70c4a3df42bf81fb0636166202fc6af00be1e3c2a88ae908de038a02fc0e30f1e1544357805f08de2be2210c5f50e861b2c3a0870f09a6135c2108e4880bf038c3b5878f0aa21abc237805e8ed7038c3c785510d5e1c142378a8a84ab15bc4a8405f906e017c48e41319e0e4072071c6af01c6252c09881a1143504c687f8b4281c71abc071895516a243fc0d08a2a81c71e5c3c785d10d5e1c143b580e303421a2425584ad1e2a2842071c79b050a0aa43cf85f50d121ce43a084b30dde19d438784d70f4a0b4c8e48101254a04f40a0844301c604c470582548f4b1f6402f479f834223d23b5c2850bea1d043a1870f0d961dac3cf8321115e0bdc80e8b3a8f3f43fc843810110a610944a1476b8ed61e6e439805f12751e5e3c785d10d5e1c145618aa90f2e06844ef4797921e42844cb85f51566260439b879720391e3e357807717062dc43828abd0ce6017c4a7477fa1fe253a357c0770a9a1dfc3c7846f0d5d1dfe2a680770efe15c458f477f8a9a01dc3bf867300be15c4497477f8d5e153438280770efe11bc555477f80ee153438289110a9a1c1403b90ff0efd1e5e78a8d8d05ee3cfa3c7c95716aa43fc0d08a308eff06844f046af80ee15342a98705151a2bac3578afc85fb08f417b82ec80bf37943a0867500be1d0c365870f0b9e134c26b8e49064212cc25880d505fa1a9a357cde50e861b2c3a0870f0b9e134c26b8e49064212c42b882fd0d5d091e0ba82468ec739441244705860645c236cc63307f6106c37a83328daf109c235461795f215445c14009885e00220a7d099023e12842d1814f22a9182631985730b0e16246c880c705ee3bd228ac6331efa495406344679efa3d0c2b985891b22031c17b81b122f1119605780b309990c6e18d83190823105420d80c6878f09bc596428f847209020e3c30f0622031a08cd2711ca9044608c8110826f040c64440779efa01dc16a841080ef086c2f58bad0bde071c03b81a1026e1e3c14785730b0a1e1c27684ab08ca11ea147c1c7034201dc09b878f0bd6086c5d685430a8a0a3c1e384659f761e1c6f287410e1e14c44578a110aa627a21e3c46722d21e1a147c1c7218e04de0e380770342086c8c487870b9e379439b8d8d1ed615cc2c38589026e183203bd169038e0a3c10d86630bd62eb403b85150b9e12f423286090a8a0e2c1e38ed90c2d1826147807708ca071c25e85150b9e086c33185eb175a182430bc705214211b45428553155118262c383c71db111960e385150bd6086c5d685ef0efe11942a1854508ce11ec23082d105ee37e425685310e0916962e784ad1b9114e6300859a897b243c2a9890888cb071c3bf8de50e6e36342f7857309da40242558705097a11ea03bc0771ed601dc0e3821b0ae6161c2c484651b2204de17b86311efa0a149298137018e130e20e85a088cb1ddc23690ff0ef501de2f5821b00ee150c2a284651bca1d0c36584610a71119e25584670c2d11960e3877721fe1dec10d80770a8a336c2de85430bd62eb403e846105a20bdc6c286d703b60404228859d1b3208aa03bc1c70436198c2f78f7d0ae6161c2c484c31b220bdc1429253026a04dc063846508f6172434980770d8e08aa232c5bd08ca47a2261c1c70436130c2d286090db2117492946d98eee0bdc36b81010206214c36c45a5843611647df44c3838e1ddc87f877b050a109c2e485890b0e086c33185eb175a3df476b906b2346169403e80c700ee0e1411584d508a112f610d85eb175a14c21c2c057224d071e2f5821b070e43f40e383850a0a3efc2c285890ec612f47be80c700f6106c1db846f04560dc434744bd897a130c3044763838e16243b185bd04360e141c38f7d20d6468c2d280c700f2106c1158057076d1e4e4eb89de870b161c1c285448f1f27ac2a98a1a8f17279c2a98a0a8f0f27d42a98a2a8eff2aec2a98a888ef72b842a98b508eef25542a989248a2b2a4c2a98ac2887f041c2fa8ac71c721ce428a85ab087d1dc61f28e608edf42846fe8a2502022172088c11100650cc618183308ed710e41478fc1210d001608780048ecf01ec11542c986060b5416446a582061a941494763843644b23b0cb4b144a1d7e4cb89b88ca30acc328475d88621a4a3adc27716411d6604e836c8eaf09fc0c58f4102a20a523a6c57303b6072a056c15504fe208c056873583563d32399c57d1e851cbe51f872b8ada2902392c635036e0cca391c285034a0bba162d08b05a1051e2f286250589028631280a1028e17942b68571247e0b145694147959e21bc0a344878df2121a384c625114510b611e90ec8857109c349402188a20084216842b03e91a7e26480c68a1f09fc28741d9842a07621bcc1a708d5068e0d190ae814302847ec837886fb0a7446d43798142461c23d425786f20a92107c309210618a477a864b06f9078e0f189ec80d712e403540a1814249bc56c40a1841e1c2412b80a10e46064c2e2869e8e472b3c2e2869f028d028689087230142064a391d12113da1c8c57140a18afe08f405087c68e4741647c44709a2b2095a34fc6250d3e005a002c00513550236002808c8deb00144f146e5800a25f236ac0050da91b46002899089ab001426a46c7800a1b9205cc00501711ae600291f6889f001422741af800a06ba208c0050821) (q (ReplayFast.packedGroup 6 0x1f40fb81e300fa017c397859700fa12d457a459780be028487885970a9a262413b8f111239078e0d0807d0aa615440f18a250c12129c25e46098aa615440fb8a2483c715442a981a100fa078c25384bd16fe15442a984a7097a1eda0f1c07d03c607de82681f30e4e092431281f683c715442a9805f14e626e42e982771e22253a0d0c1a103c6185c304468f93de153434c89ec8c2f01f431884a5097a028460685b524e2166c20b82728c131a6403e805f01421a3c304854d147e185c855878e8c132bec2cbc56d15e5078e0d0807d00be078c56d8a3d0a9a2b6439386250c6618245704323864609020f1c1a100fa017c2f787890a9a165c0f1442b82163e120d0c07d08561c1c25284bd03411c1e31885510aa61cac383872716951cae2a885530e4e2892383c6310e4e15442a9875e88571c1c215470d849202748f6470783421a66765862503e647c48d841a18aa2154c03e81a08d1f3d0c319820f239910ae03e805f0bde10ac2cbd04d03e643141248d830c9208a46fb82e28b1b0d4c44344bda0223b2a215c5510aa61d8203ec02500f90d6621591b080fb096c1ac85c910ee009403e442b81b6091203ec07d03de01f41ac80479efa3e9c13f80470b9210aa1c4c045045508865bd8a7883872fe46018c3b073a310a03ec07d06b212f40e181f103ca0d64213916900be17bc171858d0a060e2433182210d32165c3474699986630d41cd8d6c8d1f172491f860521a611241a7458d884e17a42e48f7d0516395476b9199015e4684337912f1c6a1b5a0e1c4bd03e2109c8b4805f1efa070c29c859d0d8e0a2c1b6914d08a203bc7a644bd80be17bc0e8c24905c60114117407d9bee3d0c2c3863306b245a42e486050e9245e40e8807c86b300941ac4467941e41bc530434ba1e6090412285b5181a0d2a1acd16906b2172c2f78f7d03de0924022822b042a09fc01a804d0566395425e435986b21dec3c3877708ce017c2238a7888cf017c2a98a45088f174c13b8f9686b3111c1ac846721561e7a233c5ef1efa3d0c6fb858903a245e42bb81b108f50d6602f85cf0bd217bc7be89cf120e296c08390a1158e29940ed842f0482092411b8045045e08ac17181d11e8637dc8bc85870a7a036c732835908d5111e2a98de50e721acc2c684470f16245c7c8898708ce18268558a8488cf3df47a1860903a206b48bc44478b1a17bc2338447078215cc25ec59b0c6211ea223c4bd0f26041c22344679bca1d0438785531e8637dc2c3840903a245e407084d708ce1a622c6c55300be1caa25dc5871e85111e13b8f288717161c1c585448663171c28d8446858710442d04077a09e08aa02fc05f00ee3df415cc625142a192c18c9257018d017e15c805f0b1a01dc22490108583130424f8fae8573017c19880770bce171c7be858d218e189c75d84bb0e7a41ac15c81e903f21a3c21882c11e8d0ae615c83411e8d0ae615c82c30451195e15c822e8b1b01dc02f83310bce3df431285230a3a448c2df84fd0cbe166c8df813520d6186416543198632163432b433180be171c27c91a50436198c19846a58b8e3ed427f855c884315d46c843319efa406c0fcd02d03f200ca03bc07708e6017c76580770c621c9a03bc07700be3df40e9904d075e16742228405080e41aa151c1ab099907de32481f6850f0ebc75b41f7a3ae3baa0fac5f50e721bbc2218ac7131a049203bc05f1d9601dc19881f7050e07d48ef82a3108e2bf4578884b0ba21082151c5510f2e255c4e08b790e1a1cec78e86a483ef40b47be82d304fa07dc6ce851f054613f408891f4850f17bc02f8077205a3df423d91ef23d60cb414380330bde3b2c23d91ef0bda04d43bf82f70596148c28f91bf12d641ac38384ab034a13b42b9859d07f2056c26643318c660b547a185a107f61d2419847978aa22de48d58b328f13262c56d899713dd1dfe6fc84ab237e3d1a3b7c56f0249111e22385c2887f44f40844323869609120e8c63305ee07446c842079e4e3df47a18df7035e45ba0facac50aa22a4a03bc5ef00be13e438f847a80bf017c81b807681e3372c078407780ee02842a9879a83431edc5bf407780be13cc03b40a7a1fe27f203bc05f08e610fc02f8f7d0bda068403b855115f22b640fa85cb05a609f442e89f10202029c3c4877f15c507d62a8832280ef06842f68077087e017c7be8b831696173c10385cb05a609f44f8829f129e07d43b78b630eff3f1c76c42078efe28920d0c43f0f2e06842a88ad9040e26223cbc077087e1e5a3c7cabd0aa22a2a21fc55300ee153457e85cf15b6017c318878f094a10fc76989ee887f01dc2a9854d087e247a3c7c55300ee153456d898b132e06844f740e38ae22b4202fc0e300be1894451878f00be21bc3dd8b4d12a243fc0d081248f771e3c3dd89790ade43fc49647b78ade2c9a3d7c5730cad038e02f878f0f36028423780e28f3701dc2a88b2710de15bc5bf40e38f361e3c02f807716e2154405080e30f4b21e45b9479b8f1e017c3cd85510142038c3d290cd13751e963d2805f0f36154405080e30ba21e3c3d789970f6e1eee2b781a113f91ede45888b508411ebe439887108411e9602f879b0aa20284071878f0e0a1e7e86d8abe8f371e3c03b879783421d823c7c05f0aa60284071854d00ee1dae2b8856d165d1abe2b889fe8637) (ReplayFast.packedGroup 6 0x76c2b689cf14f229b45399085220609d4256857914c9005602184670bde113c00a40439efa005c2e980a70be21d0438787390dde17bc0c280150b9607bc28782c7181a010c01a80ad02023e2c8894043968a2d6405688af167900561c480170ba6029c2f887370d761ce435985ef05c6049413b8b7b1baa076c02184b522d207446ae822f04520e1c1d983b5040635bc6b58d7100de0abc158833907c603545c388d112b60be40ee80148713005c2e980a70be21ce435989130712260c7c88125008e01d48714389814e17bc0c290e2814f11f4053804700eb01d41c44493837a34b223ec0a70bde113e0f98025096906160f98025040212d2053c0a7008e15b4426844f0ade2cb40c28b26889f029c02382c70935029e2b6844f0ade029a233c0470935113e4bc844f008e11bc1c4444f92f2005c237856d0ba617c43a0870f0bde07440ed8e1d13da27f48d5846d143510c6265869e86fb273c87f890684033e7c100429d8c4a167a0abc29d06fa2582053c0a7125901d60fb8f9f00ea074a013c02702ad1086188872287633c243ab43818bca1a6a1b8c02f0b450d3e0508af8864f020c4e2417d82fa112c08f42e7a106157a15fc2eb05cd097613e92a484af03043214233885e113a110c03d057d08562e987ce823b09747fa410da10615ea079c56f0ada2932033c11d005e03bc91d87350cdd011e0f7803504fe3c242e5804704120434193865100ce1a4a023c04703de00d413f80250b960464124804d01ae093408e822b01e60dc410a4119808e07bc01a827f04920114026824d045604742ce80f30231011e0f78046843343cc88c42158c760eda0ecc35706aa249a0c5c2fb1ad1061e18b831508f906162ba83c083070d8c826407d92aa241c17d890e80cf08e40ec404b849e488a00bc07d08de06146fb81830096005c02f8f7d03de06bc93985a10b3a09243128e63018618440338e15001a00d20c2c07d0306012c02f81ef24e6360c1da822a8307005c02585cb1efa09fc0a7c18b03de49cc01a8239064e194203dce152062053411b80c68097005c03e805f0bde3df40d78183029e02c4057841b0136496c03d91670b4237dc124824505c61804312831d03ca08b48d9854b0a7614f401783b7030e0bac0254183804a07cc82690c5096a360c6fb83b10455053e00b81af00fa40dc02f85ef1efa06146fb85a10b3a18942b9814f096a076c033805f21e2060c2fa406780ce05542038e271cc60bc20c1c7371b1a060c10a812520f60f044ef854d13c1085639b8d8d1c76060e02f85970a8a4024533854d14c9053e0c2859d0b0e47042d0860124e237dc00b81af042a005c2ce85871efa4704063814d0b4218040d78067033e053c0c1421587923df4063814d00fa08540f285e9070e08640d381ab03460acc235421982ae0bc411f8186842b01f402f85ef248a14ec29e85350bde017c92282151efa0b8c11785e308620ecc1a74185802e06bc03e8f7d082a06147a18219041e0c14731917905e213bc1224219830a095c00b81ad22f23df403e8415060907d62e985d114e506162f7805f00fa005c10c84b503ca076c20a81af206e3df40c280c70ebe08dc0fa84a10af20554146916283eb017c87885f50e721acc204807d1efa0f240fa82f70a86088409282330a9a287451884ad142508ce515842114490886249805f21e217d439b86bb1b1a1ce435982211b2208cc2d28545157614b45b841f58a960bb421883810b7e07d20c2c5ef00be005c25a80c1029a1a3c2ca85390a0a06740c2846721e60a348ab45439b9237e48b285448a0b053402f85ef1efa055c1788467030d12d692283839b06090210cc07d082a005c0d78f7d043205342f48387001214141e48383034e06ac23585b30b7a10c42f1438385de0ebc297421980be17bc7be80c70b12086411b84b50a8649141c182f302a21b1a25dc05f05c507d61d7834e835f02741054017802e02cc058807d08361684312859d0b2a49c47be807b097607d40f7822b035e14d413f8651006907d600b807d083616843128df703ee07d225dc0990415119e6c1893e802f01f400b84151bee15840fb8466802f017c0fb801722d212ec24dc49b24e512ee03e81f7002e18942d0840922d240dc30485f50e821c3c24984d70f4907de01281f6802f01f400b84668937360c0f7807688cf07d413f81ef0ec60a920fac07d206e06f42f7805f05c6047c86a81db03ea119c4728c8883eb173c02f85ef05c6126c288856d1c8a07d224dc11f037a3f0464444938a9a1daa00bd0371efa3d0c6fb82070c660b6c25d82570b120c148bc86d9033e0bbc08485c10b6a126c00b4157805e006c2bd8493046e055c063475f8c4a3df4186859a897712ec7a1472f85c61562395c68f02b91c1e93d851c84bf1894923830d04bd1a660d684108d1f0c5c6574617a19e2d32304c05f0ba617448828977132e27422a2c05f0a89165e02f8a790a9a29ea25dc5951ac6030425d454594de1534536452d85f642742ba852921f6049225dc63303760cca25acf7d0a8a167410c841084af12ec28a41af8502095a0d0c5391cce16840d7833480fb01f425a81a0840314b428f85bf040112d602f8389a4e607bc6c181e3871209220d0c1e3034201f425a89ef0a9a27b4279868f03ed12d60f181a1096a129c25e825a896b))) (q (q (ReplayFast.packedGroup 6 0xb5425a8655086112d64a589b31436085453644378812135a14cc2990a9a005c2b883d900be005c399892f1336085452743d9806a1ccc4ff429985320f642b88119134224d410a8a550492090416a847e87b3390439c86b30ada15c41248241006a046423f82d5086d0a6603b8035023213a401a8e410e6e15c46c6863313f619b429a407780ee0b5408c83d881230244124407780ee0a6401a8365096a3f045ff84c314b512d62b685710d56390439c86b3086f195425a4299853201de00b8f430afa01da14cc03505310f66124847f04810a664ea811906ca17cc39c87410d0a1c3c14c8a1b13fa25a47e083d909ad0a662b6865502490806496893b06a624720ecc1d9053104667be8df7083a105c275830522f100ae2868118801300ac004418580520612056c49f015907f60fe8200879b00d4922434b815e0d2a160c5e5058104a61e68128817302cc05c40ab82be02aa03bc2411b0601da12fc629061208dc8bc924f086e162c12f8d1c814f128405342358ada15c48a082348a87012420083c488ff3c9c8b78db701b211fa218c43116c907460e886168a6b27e4282d0091f72169224bc2e5095d079e0aa85331fca12ac2da8f2f0e9507060e081e6879b022c047849686cb14142a183cd06ca147c2df83190ac245fc0ee43658a6a14142a18eff1efe074c1b891e5079a148c7bf81d306ca0c4418781dd0822167471a840520d5150e29b85050c4a228c386453b8bce280229bcecb0a0914d62828535094a189c78c4535a50e1412296c5731065143e260853087b30f640b645059dfe07da021c5bd008648e21b2c36506be152a277c10b09873e1c81d85f0879b0f34291901b240a18cc0f0902d043a01ea25ac125133a29447c88930834b0694063427384e61672162c2c505dd126e2e38fb509fa1a92233c635165110c6256900687db3bfc00b43d38afa424a1dbc09b21290c5676b82f983860edc05042df9c0a091a169c65f0dc90ace2c2913084fb251c1dd893284cf23147e8856684bf0fec1fc8620848f36ac76a42098b26164406341ef8162098c19140e58b7e1b52023c4d3095603941904035808e00d2095cc2f07a60be203dc467045500d601a921280cf0a9c095403b84ce097a01ac5cb05a60b7c03385e503de3c2413f803504fa0fb4104850f181a091c234803b05660d1c23d846b0ece1324218831500f5091e11c824705e50fb6169849a84db08741f6826c892715bc4ac44659d2e3814285429d8afe0a72214c5650ace141c1e243cd9dfe00521c3c5eb04362eb20d3c1a90ac9053e01983c3079902de08c808c80eb15f4261406780ce124c03a92150926005490982df016e046686490de816f0054046d0c91709019e13f8f090b96053c90a811903de49cc81b84b5006a092402684ef04fe069c78485cb0bd210a41c382b30a0611ac08891d3011a02dc033846489df459c72844c38a0244c225fcaff15aa0eec57244b5847249ca24cc5711269124e0f78654834f471c7a681a705dd02de8e980b71e9911f62618f6c8533245c14c891c859b0a9c16685510b19119e6cc85a0886b471c22e88aa871315c44a942a1982e0a84691433582aa128421a83c309310b6e06290b4859b15442a98b4a854f0a9c5a7835306ae2caa153c35506ae2c3a150c3951a490a7e022824885372ff423d42818542305a13ed1c701da0bba0d0c6330342181212ec5bb0b8206ac1bc400980120e2425f42278ada254a029c2db232a0a04029422181a20882029c05323263fcc0298f9508f5079e5a18353163907061aa8357160d014e233863505b6014c19a85ed04fa11b412e81c1005e10cc1668eab043646fa029c2db08ce07bc784829f0b7617041538635066a089c73f8eab0b9608bc029829b03ce10a429b822c88cf3fcc16d863308f6172c62491c8889f246449284ad12350efe6de802f0795058663a8bf7072a05841df4429a0e21d7401943d3873e0e646af43cf879e0f4c65143bf99160e5464643bd8a021a52140c90305010e5e253836887130efc063437d86fa309a163cc07058e30f4604437d9a960e646a742819c4a0a9a113c29f0502089a150c2a11a510cbe05880c103750be661583911859070e0e18396858f0e7c1ca8cde844f089c19742a1873e348a0e0c29f0542014c0e042b1a2be0502157c4a11e310a3e2f3878283c7086c0f1426d84d218720eecf7f23e2031a0e8c979132e43320c2c0310d8e0a3a079c571152902b621491bd1155029e1b8815522ad01be46c83bd1215010e08a810f0cbd00562f7801503e6009403a84b4802b00540218a75002a09b4021c043008e005403a80f2808717bc0538043002a005c2fb87390d6601bc81b81d0814f005c2fb8015014e02b40238075002e1d043a1870f0d9615b43ff880114da134c7e184d7032e1dc419240ad808e01d451c40a78086005c2f782e3092501be0ed81f30ada25d44e7885f120d010e021918f00de00540218047002e07bc03a82c71e1209248cb87371b1a1ce4377827f015a00d4080817505de0bdc0538f8b14ca15c452440a794b22974530860f14ad01be2878043802a005c2f78185008611b403740438bde0614021806f8ada0df452d40439efa06bc2f781850b921c24021846f03a2076c0f2856d139e42142908275005e1d72021c5ef030a17dc39b8d8d096a) (ReplayFast.packedGroup 6 0x39c0a2458d8c4a16822c5cd1301ba08b208bc155047a045a2c2c035141501e602f874a80b301e402c42d383d607fc16941298492090404e812882af055c48b89870206279a2bcc42302163a1a048c68d01211516598854503e62cc432a8578822f1afc5ab4021894e045c010457b9afa184c2b345798ade2e2a2b2c3091bee3d0c1fd83051ac6036c4b645618b060b9a2aec2370489053e0ad814e8aa3129c02184bc82db040c0b68f908a8b15c45c043b184de3bf413583b08a6f17642ea8a808a6b030c606841e88af115c2d0452d91ea0e0e2b888ec843b087423b838288af0ebc2914383806a0e0c29a925f1451087622b8383043e00d410e89f30a6e28ba10ec2d90c56166c7be8269043a007401680310309115e22b852d0a6b087c1c180351dfe4424092452d843e115c16c85db0c4647941364457806a21bc870886f0dd50e0e1c1845709d321bc00b4457870617bc296821f040600d417182b706ca115c51285d11d76286c6e384ab051d115e3d78457006a1aba22bc5d10eda26d21c1c0350706115c25dc4e91455115e10f8364870700d42f7852d0976087c1018383056e14d401a85cf0be61cfc38b845703ce049229ac0350a6a0d945124535806a079c375452d85aa360c10f8240836745e40d980c68a2f12047a54499820e1cb4235c6b30dde11aa240c6ef0d6612d223fc1f306c911ae14985ab2221116e32a874d2505114e17b81e683430b842e281a0850f17cc72085d115f9023e847808f0b3a3ec4662851d0a3e015c086408f811e0a1c229408f88a63bfc0f4845309f63adc77f83f50cb24a4404788ab02b619e2229d0ef1fce42c2047ceb71dfe015c2e3808f067e13ec22d84530bc510de12790288867030400a4341806a0b8a096c3410c5617147fc85f90b4211ac8a6812c87b30f641c983a1183910c6122824116a63472131c7390e6e1bec6c6826287d70e441f543d99a620e6c60d43d381623ac209bc98f124604dc4f9436380be364a021c36300861472196c5bd20ae0cb2144c4ad1bb63e2a07fc28901fd0dee14282998a3a147c02b86d084770d3c2568ae282db373c0b64239850a25b477e8f41047a026c18881a70a0e054405f86c7013a096211ac633239a3d0a119cfc707950156253811500aa48e2107c35713ed079e1428efc83cb07541204185830a00ca0c4c4070b3904a611d812881ff10cc07f40238472008a004c23300121572002c1e503e2001436340c1806a0302094c4a11ffa04a2060c0c1002e3df40098f43031206a40d6830722f106de6fb858f1e85068e66e83048183030410780128183004c7ca80c1002618cc0db8e410e72079c0d141b78ada43da0d1c6ef046a1baa0c4c23d19b903060098f7d0c66030486385a11e8615cc2c1829905ee364c27484990ae243fc58840c18e6618cc2529037036e1c9460685b30b5e16c42b180c123e2026c0c440c1894a03040638ebd034606ac84c8744853318cc8418699066509be11e821884c740242968480802700d400941d184fe08f47a0854321e6011e017815c802701dc0ed85710026011c0e8854d0aa641bc21841d180ee076c70e807703b600544b7829906f626d413a842d0e85004e023857104c6011c00985d30eb601da009c1d1008e15c403b8a4b12de15b4528873303b6293c2e8856d14a2265c71789b5148e09d439b866d1b1a29240a38efd002629520e8c57103a209bc0e880470ae2098e03b854d002e076c8378733149d07462b881d1008e01dc0ed8e1d002a098c14cc061149d098e03b81db136a1ce4359829709e60a620e8c1d1008e15c403b81db0ada387452841d18e66011c2b8807703b6387403b81db149e26d4802873905321522023c57104c60054023854d0aa611fa023c1d10ae2098c02341d184c600542b881d10a9a154c4ff83d313c907462b88263002a07444e385d30be61ce438a807703b627fc27a8519206e18c44f2835713ee46143d842638ae2098c00b854d07b1098e2b88263138e174c2f987410e1e27ec21b8df684c715c403b81db0ada04941ec854d136a13d480289f70e721c5428c8357206e27920e8c6311f3101de01a81d106ca145c32a89fd00ee2cb41318999132e2c242e4854480ef098c02f807706ca145c0e88a9b0a6a26621e3c86f0029074601a855100ee195400a81d10b92145c1b2856f137615842a283c68ac3005c29ac2850a69074632a851706ca0744870455f80be13ba2a8c07706ca145c32a856f157d145e13182850a2e17242b8805f00ee0d942b68655153e267429a8b370a8b404c49e849f062637fc34781fb02b914d672087210e720bdc34282ef0492050c85c4517806a15c432a85170dd615b44cb8b0c8a2f15b44ce44c381422b5a25ac10b052e145c220447f93fe01d44f24431802a293c03a8a3a808f00544ec89c713f6174c2f992650e821d0c17d870f0d96011c502429992de042c523426f8aa6153400a86311f3240dc568426380ee195400a40c18182098c0d3407780ee097e120825f049101de01a8365053201dc02f826f145626fc53c85d304ee3c444aa426f8b9e01dc02f811906ca0a6401a86330b4212d42048f3680ef0a6403b8365165a1954137407780ee0a6408c836508622c741b2866d162a12b488b8d570812485a218c56f048201dc336824906ca046414c803508fe)) (q (ReplayFast.packedGroup 6 0xdac31992571efa37dc7a183fb06161112013c3fb004d0dae7a18df707f63df43a4856522f10d7e1af81a18342087610e8a1d00c20494831821d004a287210ec36b078208742748a20843b0dac1e08dc50c46149410e83831436153c1d343c186d60f041f08a210a4a07cc1b992830c56115c8e643e1802e153411e90c514350dae29289dd06d6288c1f08a21214a1cdc6c683e3139a427481a85730956005411e886524023c0450d82db0b7a004c795842887c742cc1f0836b1442288c2ea89dd08a606d21f0c36b0c564a0c2d083fb088a0f069368a1a874f11dc4f5436b86d627ec1d3857114350e9e1af85db0c4a1494816826d070707cc03d904c86d741641afca2113f615c423f8a1a83431f540d0404380863b2a1accf331d950c360dc8654860f18941c6873d1e790676277809282270d5c7f840dd86b237da05dc62b03ee115c386406b89723eec24e8627098e02ec03584f11f1e0c1a035c4b90c4e43a423a80bb06d6067401a806b1f1e09ac18680dd0e5d02ee01a8113097212741af80ba86d700d408984b9093a35dc1afc5b924cd0b8e037895e849734e469a8395184508261048294825f040c4db412d91da0f8c096811724a20b8a096c47f11f5045e08b812f0a5a0d741718eb708ee137c27d824b1b820dac19e812c825f23ec1c1812e822f23f4476811706be23cc1ae852c86bf23f41af847111f50d7e47585cf1e6a46aa171c1250ade23b20c5c2af03ed045e08b846f11dd045e23b88fb070623d41ae88f30b8e173c3b483a70c6623a40c585f5022e13ec75b81b10e721cdc47b832f06a20d7c47886ef0d7610ec26885ab11ce0b8c6e183c1075242ea1d3c47711f60e0c47a835d11e6171c3b48de50e721cdc37786bb07c223a40c5811709f63adc0d888f7065e0d441af88f1087613442d588e705c6370c1e090bb0ae60e9c2cc43e191da1dbc23b88fb070623d46f2835d11e6171c3b484fb1d6e06c4197835f11e213441f043e38ae223d20c5c18b11f50f8647d80c1025d0ede6cc8f6d0a4507e6291851d09fa07e21bec305038e00521b7c56f12290d7631885a10b8e12221adc9c313620eec4cf427d84fa2562197d1cb0a3d0cae1a99044858b0a141624307883a0c32180c30706650bce22e8eda853716d417942638c6206f2102c1550942404c49e82050c4a16d4262853322e6061c71383b70b3d097e3ef860c845b36dc2014211820a040c4e441bf913e135a0dcc4fb009207ac0ff9277078600ca0d8c42304c5066621482db240106467e185f705ee1cc43a0418f809a03bc0ba811a831704942b6812f88fe23d208bc8e922d223f41c388e70bde0b8c63885010afa43642cd85ff022e062c1728454822f017c00b88e722d223f439990ab11d1029687f8b508127045c0498ff3154d024e08b818f0126269418f80a5006a282449c81bd023e040c64a4093822e18ac08b84770b42045c94183fb01260784583914d0ae207740f98b428127045c9418573006a28245a48445012502960978b49014a045a097c191025e2a9a0c8cff3022d04be08b812f031f416452c412f825e00d4504811704ee42740e5875103b6144c35e8b431b864134825862b04060d0c1c2845706d504be3548117825e2d1c0a28a59006a28240c88e1d03b6195408b8b47032200d4504814514b238740ed92050029045e08b818f168506460f983ec831f07cc0a28b470caa097c00a4145a24a2d1c29d81e716920bdc1b1857310ca04be5a181178ae22c1a052d2512249025e2508116812b1c1406040938396076c32a903e80e3129403b40658ba214da031c4070c32358a020c4e1235900e674c8c0d013d004620f84a306d1003e01a811a801711bc01c8d4f008200e46a7844d1a92002c21c800f0b16246c8fd8c27007a01c432286470cce1b3c032835b06ba352c008850d0142116449284611aa212cc0978cce8017162c1c8839f1a96002c6134041889a0f546a44039801e162c226803908de3a6420f91ad1aa2197432d8fa10c96113a01cc58b07ea11bc20f400f845a003c6a78d130b1636641da865b09d600e40208bbf08f50106275829b1bd216e491c403989d645340dd400f808200e4689858b001e13940dd40418b1600e4689800f008206e2007c039001e035c689819b199e003c613813b012901065e2858b1a2600e402081b106dd0106689858b007206ec0ce916f037900e60498d4b07c6003c2048d130b1605ec0b8817f193233e40318c2706fa04ec01c8ccf033601040df8097032211746a84097984e020c5e283011a8e351412886968083003c689817f0081018e0498d4b0b16003c6898063012e333c0a28d4902e233e40af866b23e61b4a031c00f0126344c6a583e300c635140b88cf9010605fc052832b1a8e063c73040a5978a181204bcd13001e05fc5e28e8d1fa9024e0078093075a0112049c00f1a26024c04ac2cf1931024e613813b08c2333a020cbc51d19003e0078d491a263684116400f801e0e746a9400f9aa631ec1eb80cf0812344c2c58d45001e33e40cc8041081e1b9c329809502be06ec0dc86350b4101061f183e107ca352c6a68d9f1aa1003e7be83d7019e344c2c5804104220f9c209840f1a9a355426783df07ca003c6a88d47014a0cbc132815f0126350a020c3d70082033c3738653012d05161d9919881cf) (ReplayFast.packedGroup 6 0x117a00dcd7b08da06f400083410bca00d423784270b92006c2df922f051a0efc00f8d270d1e0d6c09c91fd08bd006e2e4842720ee35ec23680010bca00d42379169037a0d041df8d27097e0d6c0fb846506fe03ac22f83470035016e7258248804315c45b3401f868206f400a827d1a4d00360008007802a02da002c0330516492a000c46f003e3e54006800103060a1400385ed084e172416f800708e2060c0068021003e172425385ed050a000405180ad006a3b1c0028fc7068e089402d40ad801a00040c18285000e17b421385c905be028c00f84a7001a00040c18285000e17b42e4846d0cfe417c3408005068e08943a482f914a5028e00f800d0002060c14280070bda109c2e48fb7048e0b7c1a4846d2472028c71286810e92070c12d40a38306001c00684711a5a008602f8545011a153c8dc401f801a00040c18285000e17b421385c9003e3edc12382df069211b401a837f08a218040108f6d013f037c2d0405b9a7a308c69a8d390442347a010c1bd029e092c050401f801a014c0008183050a001c2f684270b923edc16f837f084e114430088b2801b00040f88427050a172477b85ed0002060c1b6800d08a2007c7be84d4803f060c21382850b923bdc236821b08e2001c07780ad0c0a17b409a82d10c4a0e2c151906b1dae167420480b721d6017c82e400d8896129c30080011c7a000421382850b923bdc10d85ed1b563df4122800d0065000623781e30001003e3ac9238801b17b409a80ff05d20b42000c28500020a940c180070b92090412481fb001a1c2450a850f02ba24f2006c5ed084e17247db81d50a16007c702923908a2027c30080db23c1000602b85ed050a3edc0008183000e109c2e481e503c6142a000c2851f6e008414f844d0bda172401783370a060d247e3844b001a48341688329001e17b414282d1061e11b436b800700c606ac92182a902be07741ef83f90d020904174805b0c7204440648087014600041b79223182504460958d0119ee0fc467f40c9983e0324353824f04a633ea064c8f9114a07e4673405ba486077c163805b183e032444c88f902220fc465b4111a482047449b405b99ae334c66a8ccb00b63332064cc1f0d4e093c1298cd0801b172414280210bda112c7db83490dae3f1c23682a9006a03240af84210e0a09247c0800d02f604447eb8639056e32fa088ce6b1fae24f426682b70d0233aa010c44d004204d47bf81111d86046c026824882230a1409a80070bda109c2e482bd1c660b14176849f05e607547e38111087d0086142802104920a7c0c7865705dd060e0c182851f6e13fc0f9904d05aa3dfc1b3846d09fa001c29081f68307060c0f9829f03e608ba075c50b048e079202bc04d0415001e14280068037011415040078bda109c7db83bd0a12141c075846d08de19548ec8f410a7608f40f390f304ce006c019800720d5006e00d8057223e48e40ae41f981a2093c6dd843681d717b401a8fb70a0e109c2e491d91e8208f4077818f09aa090a003c4270b9247647a0823d0af6056c00380eb00ae19520f5c2b90bce189432582f522d20c1c2cd886f03d6147429181f90b7e04d41ec82ca83d70bd415a86250b42036c2e3824903d6146c1bd43d980c61c1a15ccf93057106b60d6833287830c1417743a786a63fc2108c8d7042225c4083895c805b00b400d8dcb0bc50e062b88b1086df304c68383991a090cb61c08fca809700f4025413b9982306c09d8c8a85c30d5c8a941099e760424250914a80434a2c01042b58c96285418c80c6855f017c2fb41d386a601ea021c0430ade15b415a86b30aae005c03b892d0eea23740ed81eb006a04b472089971c3a0a4439b8927120209d46c6832d119224bc2ba9103201212ac2988928808715bc2b68557002e133c303892d0eea3b2c02181d3055e249c720828d084a24a2157c2af06e218cc84b81d2856b173c2ab80172091072e31685a109c63d5203dc36f12420ad403d88ff0a7603d203dc03506de248415a804f1dfe076c096807b20de248a03dc36f12420ad4027807b05ae3adc31592970e660b846fb8d990ab101ee1b78921056a013c92889250c56242401a9059025a23fc3548277039642740ed87510a461af41fe807a870715b4027436b88a60c821a7c4a51e31092e1ec824a861b15f494142fda4ea0c32166c1050d69069e93e81a68083038402042958c6211f211dc38f0599083614281b9050502460ed8090829f18048e6853881eb013c765837303ed02c602f8e40809f20e40278a8b041a19544b680b10b6a16fc0248f010b0637dc062cb5301b614d434840b180c2159477e404f847620e4050831f05fa2bdc00a8061047a0dac1a7826f1e8243cc05880c50b0615740d3889d0caa013c2de85b70a0e0a540a780f523b90d3e18f823b05fa2bdc00a834f147e16fc13f8f0113da15cc94e81ca86d7028418f8015061628fc1a78f3900e2076c1b585bf04fe3c0450f89ec86d70c2c606826f03de3bf2185c23d0b6a12dc13742fd847628fc1a7803513da116c12d423ba0b20a1457b825b05fa08ea181c6a9213908ee02f834f1b2601e42b9823b15161c841a7423b850a18cc181907f111e3474199823701c21bd420b8ae91b6e45cc11d40bb8c560dcc39381f3114602ea013c0251e8637dc3198f7d06d6495c0e98027004a)))) (q (q (ReplayFast.packedGroup 6 0x15c40682fd01b315c440e404980ae00b406c8ef90d06363402480eb05fa015a075c5c50c56181403086730baa03ac2df82851e0215cc84e8571100103ae11e80ea8093171411e862b0c0a018433985d5009216fc075cf411dfa123c17b8f9b0acd012678080490ae6123484e85e10fe5036602b805505fa1eb42b887a280af00b402a80570f6a218479d849d11523be4346871308ee46ac4204057805a15bc2b680bb10b500b602a87b901b222b477c86831ba200b402b889481b30364016889481b301543dc808301021be404180871de611b443f405580aa03644668ea5117215c443140d980aa036202bc083010e3bcc798805710fd03662b7886280ab01347b2805481af12643be40d388e2024a064c2fb0106021c7988e3f1bb9030e0839080817b041c0494055a27e015405e80c312da439a061c055227e02f4064896d07960f2406185cc8193020c0408085229630a411e8c6c817b01540408087064e3cec0b98c76813f15c442a405580aa02f404f40c79e8208f414682f1062e082205ec6230b8a020c0438205028e439c7f78cf0813f015404180870c56228c89f80bd018e027c42d8857101a215479884ad0e021d4c2b6903510c21fcc1428f40813f15bc2b888b5114220747a08285013d031e31588a3013a020c04380851d4a07f40848cfd047e115c8f640bd90ce15bc2b888d11d4a22fa056c1ab0c6d01563158054814715c4406409f810620044398f7b111101560bc85c50c090136026847500a901d6082812c80ab013403a80550ada233203ac35d1171015602a87b9009a18d40408085200a21fc11e80751652172c14d8ba50fce056c091810b175101d643187b90106021c04088951de61c0c3468f0d0fce074427d8571117101560268075119a3ecc2d880550c6a01fc2b1823d034501d603a856d117101d61ae804c80ab1c94026c04d00ea01543c6804d00ea015444a80350fce016c43f8075009a015444a8f4f00af006446a4055806a015c02a80870106027c2428f31095611c42ef90171105027e04380810dfe1b8c23b8471105a213c20683dd0ae20d44439856f1d6e21ea02ac0550f92021c0418dd306a611dc3e24055810e020c77986fd0de2374c89b805480af1f443be847108ee21b4418810710aa021c040805680eb0134456888505ba11c40d080930f02016e0838de0809b00b402680350c5e171402d8fe50ec9016e317923f025a016c427856f0ae221ec17e887280b7020c040810b1e1a1a1c378844300ab11dc0e98772809b00d416b862f0b8a020c040804d1fca015423b805b020a05943438dcd0de2487c21e85ab05261f141a987c880b7021c04087950f421e8c0838057881a0d4c22186f307b90156041808103421ff411887aa809b00d416b862f0b8a48fc04087cd0fee05b47f287a680830554250807f0106021c04080850c663c9429985b5176a2ee45d183ff0782331406d8d1c805b218c2b78571119a0bf445c400f801e0304286801b8bde001a007c4330082003c2b88a4b10de42ac592400f8ae20104007850d003600b4261401b80360d5c32085a90aa617dc39c87150a32076c32a8432808f025c4fc401b801e10cc2b88ac9148e154c32a81db1c3a006a020c00f018203cc2198013018215c454186410846025c54b401b806a27da007c5710182003c219801300362a8c54c846f152a379400fc097152e12b40d885bf1be5006e00d80c1001e10cc009802d14aa007c94e906e805b10cc00980c11bca1d0438790ab012e22bc524401f940a09fc1d8401b801e10cc592807514960bec58f854d0e41003e4378432801b18cc0d681b280173be43ca4007801600044b680068017001406b801908de00040058101009a0b3c728824d234200342268281009e034c00982ed001e08fc6d7400d80020d02005c001068211b4002846f0002035c0de800b001a013c8e48013026d003614082a101b63a62005c1bd01ae02249158e970c9201447758033015e0cf409c8c931fc201ea002cf95001a002c253801f08de109c02a9239207a010491580bf0036001200fc10f084e002c02a84a700023e547be8005003e141c024823d1e821afc1a282f101da407a00fcf95001b11c4253846f097a0032007ca911606290c84089f28017003c0ba805b048a3e5400088a308de006411e862b068218c408a810f011600cc0b785c905d645ac234800b003e46cc8cc401f868234bc00a8545068214a4696400f9f2a109c91c84a7000211bc00f802d00820db4007911d04910106253846f097900b62388015084e48e41b080b6803f109c91c801906b2007c19f83430091007e2139239094e11bc1b6800f223a096200cc019017a11bc0008147086a0b0200dc33f00910066238800100320054314846d08de03748958527099606da00cc709003e006400d86290bca44ac26084cb099207c412b80c70132092200fc01b08da11bc21385c9003e149c89583090082493c0dd924901b24a14260914b1d5a411c023802d1b7e015c2248db880af1164297402d8bca0574175802f005a48ac18a4047821a011c178401fa49a006e23685e50002109c1a081bd0036022c8e3862500ae48fc07783bf0d1e45ec00f8661013e324a02bc625247e1caa00dc01b00ae006c00c8d7b08da06f400083410bca109c1df8d270d1e45ec1ad86610132) (q (ReplayFast.packedGroup 6 0x2d92043c03522e902160f583c681070a141898625051e474c1614081935e265c59e4059813a0162011c0230a9501e603c8b6f010211dc573407980f211fc5b4408181022dbc01a8a1901062d8404281db20de29ac02f85f70e821c3c8d58b1a810b0d9403c8b68810713cc0408b6f006a252450c90ff168102064a4800b0bbe00d450c88971f5611d455c8b6108e22d04083807f0ce21b14385813d064a0c840df84d709a60654128840b015101fe083846a80f315c458d406b8bfe0ccc744405b87f20692024c04912b20d74113404d9266124c024c93306e60e22020cefd047a0bdc87683d0805b173c2598688801700b40058739055e01340058739009200b402082f704c23794403404180163d2c020404d80161ce46c4802c8017016c0268685006a0014005405b80921acc0268041005a015c18f801a80af19540ed829104ea015617e8282809b0134427804d010e020c37d8ef30d0a0124020831f0102215401a87c91e1a025c3d1404d8ae2021c04186fb009a3bcc02b81db00a9015e0248041063e00b41b28077012e222202ac6b30d0a012402a803500ae2dec02d8ea51001015e37d804900fe1f640dc805680ab015401a804900fe08343ec4055809a021c04186fb1de61a140248041063e020478680551112025c3d64055809201fc106404d8d660124016807f10e60d940ed80350f9a2dec10687f680930124064856d009300b4020831f002a0134041804911a202c439c82850df61a1445a85c7002e01fc043836506ba22a47988ef911221ed40aa901d06e2340c15d82d2809b00b400b804d0e3a1cec2fb404d80920134339809f005a010418f80150bd6005c0438081010a171c80d828500aa08cc6ad823f18f9015627c832f1f52406c2e3802d00820c7c00a85eb002e01fc0438085050a232470286e503da10fc0e68d5a809b021c042905b0ade219a024c049005a010418f81eb00290126024867300aa1ce438d802d00820c7c00a8087010a22d427b83130f5e156a024c02d00820c7c8c88014808301243828041009200b4060806b1b122002020c0490e7201ac03c80350cda1a140268633005a01fc0418087010202143ec88731e1a1eb425081551e4a2e8c29980410b6a2ee45da83ff066a45cc1be823f23e1027e2b7885a80f31ce401a807903b61acc382802d018220045bd87d880f31bec01680950c6600b4041808711123bcc43988a300ed01ae23f802c80b7020c04087991e1a1fda013c35d004d015e04180870f9a3bcc3e8404d812a00b2024c04906ba028c40e4049809a20842b6881d00aa1ce437d802d002a01243ce807f0106021c142855110220d9477981ff0936205202ac02d002e17da026c81900921e74016804d103a003c142853b012e3bf4413881505ee12b403c404d80923a943ce4049805a057c03b81db009a1ce401a87c1005a41bc024404d82be2034359856f104200b403b81db101a01fc01a87c116f61fb410680d8809317dc02f87ec805b00b42388035009201540418087010201343e8879501fe03b2026c06b005a015c31185db006a01242e28055009a020c0438081010a016c0de811f013e21b43bc8ef902da040c3418c83190e323c3fb8dd1057e08f48ae81c8813f42dc44280d71029016e024805500b61ea2035c4750059016e3d3805b0ec9015e02480550106021c040805711361ef403580ff110501ae238802c80af015c024802d00d6027c06988850106021c04080fe813f03ac1b9804901de2224024809e81df00b4316806b0b8a020c043808101de15c430284a310e603fe211848681df020c04086f90106021c779802d0c5a171430284a3109d03ae035802d009203ac07f835d01dd03fe041808711223bcc236887a81df020c043856d11123bcc23c887281d700b402a808301021c0c346835d01d615b40b58479006a3f02075c8b5019315c4430406b80ae01543d5806b0f6a15b41ae87ac80d7015402b87ab01d61c0403580c881d700b402480550f52020c0438ef308e21e9a064c0550f3201343ce80490ea6427411e8573033101ae02a802d0c5a01243d485c50106021c142860509461e8c14187a7222a1eb202bc04900aa0134041808700ae1e743de87a91e62032438187990d960a1403587b51e0e3bf2035c0550ade1e8a02bc049005a020c043808100ae226c243842308e2220a02bc0490106021c77c86831ba23cc402b88910ade215202bc049006a020c0438ef90d06374479887d10d0e3734024807f10aa19542b881db11122dec10687f88093012407780eb01de00b402a804d006a01ac3ca87c100ae0682077c02d009a020c04080ff0202041431180ef247e2044786810b0d4503be07f80ef005a041402bcef90d1a1a2c38986c906420bdc02b40ef820a040407f80830102042435b868b01de05aa084c0ef1ba9041608080ff009202040b68790820300b43158049020203fc0168ef9247e1a1c4418dcd0de2042c220886706a611dc4254101805a17140358623020a1ff40808604820b00b431185c5240e03fc01686230b8a181408087f30fee042c3d984770fe103fe024802d00aa1ef4311923f01fd040649e848b21d103fe02680550f3a01243de806b0f5600b431185db0f4e12643b240ef80d600d41af81030f0103b601a87cc81d700d43f540578fd24102024c049009a) (ReplayFast.packedGroup 6 0x17142e49271083200445ee836917aa08ec153857d002d002e014803d0016180c2ff9271206e496c1fc80410b3500a62da82ef001600a4248803d00761064885886f185100ee014800b092200f42398c29053a452a014c029011600f400585ff0b42166c20d826500b500a600585b500ce16c42d780290a8e15a4065806305d900a60278073007a49c420d80670b6216bc2ff85b301fa0acc136802900761042027c073007a49c420c841b00160fe425586030bfe166c13480410c6e067c035804e80e700f493884190836002c1fc8603042e01cc31b800b0b6a474a039c03d0b6a476404140418c3209ac056403d8082002c2e485c500ce2e6c008807317320e4401e8b9c80e717242e3836880830104033c45900150106008800b0956171c2e285c906d20274020839f072a0a9c5f784db202a0702020c0110b8e17241b4800b0b8a031401ec4db08f5002e00585c90b8e0da4938800b186e0044033803d07422f0a01ecc371779002e03392710bfe106c1d583af0b36002c5e88beb17e60344771864d0d5a30c45e880a117c609441388bc1063e19a2005c5ff0b360ebc1d5841908360e3c61880a100162f345e78bcb007a0ce41f7819706ee1b4c36d867b0c9e01cc05f8bbb1b460b3c0af81711756039c5db400b80ba034407183ef00162fb45f28ea3032e0944020400b87de002c5ef8ea31bda3b8a005c3ef01a2065c128800a81c72f9c5f88be104a215aa065c5ff0b35028692c8e8080cf028493884090b8e17142e48c3106ea0fdc1d5801101961074275836917322e5c03380e31d124964182806a81c7017c15786dd0749032e1d58b90814349c42ff85c50b9211845cd80cb08f6106c20a859b173e3df45c98669033615dc28a81a904d2005c0508b948197171c2e4841900220da404e8b9e818b2f9c5f48399173100c629e8f5700620e3205fc0d101962e9a050c52b0a89027604e88a7173502761c9839b1731013e2da91d317b5010636d80fe807312b407a401180220094020830d04b50046050804f01c600447f98040802300e404e8011008202ec941804f0ae615b452080bf151d027604e8011160202841c14039a0b20102008c655008202ec315809d1fe64a54941905903e216042c180410b8a181411e896d04323df406d8039018a004429740f58846075a05fc2fb1c1a3dca050c0bb0081027602080bb0141012e04d809d03ce0a140e38f410802054405f40418096013c02080508097064c020c0f5009e0284020804b01820c2c07c404b81ea012c0278571130a01041578743050a10b2025c04101ea012c15787371b1a013c2b884c3159a02540f38061012e0bdc568860f159501ee7be82388097013c025807a81eb143478180f4808301041ae82fe80ab18c41428061047a079c2a28efb21820bdc2ea84af188a1832020c12f050a04a45728aef026a263c02a80a1009e2c0c256815900c201042ea854480ab04bc142805500a104d60978845047246e2097c11505fd04a68dc8ad505fa15c402740f9809e031e0078c0d0025021601b8b4f24a2439201bc035006e04a415787390d661bbc04280c701f204bc25a8124825f15b404240f98256031c0428037006a15b409290ff11c5031e05480f9006e03cc04980170bca031a042c037002e04ac01a8085025e269c09a8a0a825f021401a812b025e25a487f88e0825f03e401b80850bca265c09741378d120d7a01bc53b02563c0c07c8035002600dc1af8093132e26ca01bcf030256004c8b481f50bca18942bf861b006e166209ac0a901f217940ce8997018e03ca097c0a9006a005c1af89df018f18940c8408992da022404d809d018e05440a68208825704ac4378128825700d407c80a920aa17bc18c808301d50216054808481f303e4155812981520052091c4a50c090476097835e815337dc7a181e10c520c2417385270152163a08dc0df076d014608d810f00a2474c012904d218a07cc11b8249023a0624139411d87f20774324411b8b7e412a028c1150b8e40b4142927f053213e427e904d03e60924028818520d60ea48df4115804e009405d90c503e6360c1e6410f8c4a043c82585bf0b6e13f49318a0d022a187c0c3853f0b1904568ec85c720260784312902d06ba474c6be82c30b1a006426c84a9049207fc2a5410f8c4a062a086c4fb24ee08f474e86b91e2d042612880ee820b144421541019fda3e42079c10d01e602140808aae81e7041407981f3155104160878093156204242568aa509560414557811520860d945544115825201da084c105155e04245588df909da0bdc2b992010d81044623b862b252a393c8d8410581e60412087c35d021b03cc55441098212018455641098ada1ca2080c101020b02ec5544101a4a2410a07ec4cb06f2491a005c00b01f903fe005866481df002c35340ed99260132025c04b0caa064a025c4f30a1a017c0768c0d06d22fb45e98bdd052a087c5cf804b178d03b607681db00be00d40ab850d014217bc14387390a92279c2b882ac81db076c1c3803501da1ce415740ed8dd615b42a4810709e62b72075c00108f5036619d8355041d035e31185db0b8a0cb2069c56d167903263038019039603243038fd900f1032603c85db0c4615b492880a28163205c5b340a9a49e149a051c035024a2d7c55a8b3d0932251204fcb150ade))) (q (q (ReplayFast.packedGroup 6 0x133c2558f1513a502e60aa84a1047a025c1788cdd01720c1205fc2f705f6079c53b40b18d6615bc5c2865509e6076c83e8b4e815b00d451440ab820e0a22005c00b01e1028e00585348143002c7d9409f80162eba04ec00b1fc9022e0059012810f002c79c408380164a7a040c00b0bc501ee0058fee80f3002c30240738016170a038c041120d01a60cd8180809f169c563402988fe006e00580c70035008600580c68037008400d80370042018c01e802100c600a401080632156013a031c06300d2241c855890e80d300dc02987430d9601a40798fa314b501a601b805300fe1ce2031c03714f225542238b5080a73794951402180420044029806300ee076c05480c100d201dc0ed80c11bca1ce435980710dc22dec5368a4d14b6103433685a5001d01c603b81db20de25d2034d06f14f1018e01080a90182018c53c85d30bea1ce43778b2d002225541d3800516a1018e005802100a603042e786331fca003c2fa87371b1a015c4a590a1000a024a029c00b1f66002c31a8021018202a400890050c0a119c038800f03b6014c2e78063134e44a44cc4063801618d4302807103b6401401080c10dc241bc52d4053937e2d441958b2c804318cc02980a9018228ac00880690e6628946fa87390e6e1bbc6c6802100c60d7c282800f0cda282c4fe806b86a63f04221406980a603048704063801618cc594800f018240144fe87471415015e00586330a0a3f940074021801618cc4518fe51416003c3a389fc801f003c05d806300422acc0108063121a00d4031802113b6003c02b801108e211d407982e103b60442031cff3001d015e23b800e8043015c010800f006a02ec508405b847a0bb410c82db04d610a202bc021010d00be0058c0c804301a4007802f00ae01ac002805b0042018c82c8a6280430084532406380c601ac017800500d2016c0078477002218ac82c8a5702d2044a025c04b04b101b613b82fb238501ae23a800e80d3002c00780790c46176c0648063005e015c09188a3010a12645ad4063805e003c03184a71e75018e007802f1eca018c02d80211209018e18f800f005e01e406485db0c46250c1a788a300c60dcc05140638ade24a202dc05b05f6003c19086c31b1a42742b98069081229f202dc2fb0126250431f916080434164007c02f001e01e40958020801f003c010806b00b6018c55990ab14c9003e005805b004200bc606800e80b701b42b6805a80db018c036910f00f600ba036c02f1efa08e45b2406b80c600bc010806b1f1a222c93f800e80d7008404a806b00c6027a035c06b047a18cc2cd8df70aca1582035c02105920304031873316ca4404031c47f00432c640108057805e01267528050805f015c031802f03960122033c3570021018e035806700c601cc4cb8b3b0ae22c1202bc057002240dc0174057801600bc43b805680c700d403380871421015e0358057006a00bc2678063015601b44ed8a1702a600dc2fa80790e721d0485586850cea059c09e818d01d20202036c06b006a02ac031806d06a2020c01b80791bca1ce437786ed01e600dc03c8de50e861b2c19082f7042a295c39c868502ce050c7eb408380da0d4403580350156015c59f8f8500fe1bb413b827b0ce21bdc09e868d02ce0634040c67d029101b602b802f010201b41ae8b6680db002c035805700c6020401a80ab167e01fc338813d024e0504036811f005e0d5c09d8263251102060358035015600bc2678153006e01e46f28ac70e72076c04084810caa034a040c02f06ba43fc59d406b80ce26b42b8899480cf0d74017405788ea00be01a802f017601ac03389671422032403c8057139602047d186c50dde11dc00884710aaa281a040c02f017600d40338a110192045a033c02f20b201ac017862b0176019c06485db135a2d6c4a18a650fc63e42033c06b005e01e4040897311be42042388066810300bc0408a63120a040c23b801108e2295c3d98a48810301e4035802f006a420423880aa80d701ac039c471005d01ae031897f006a276c01780f30216015c51b827701762acc0de811f020a325202bd059005f018c01a802f13b625fc55b899701e6015c0418063006a276c4bf899701e613ec1b281db20de1c7c51b405780c62ad42b78a96805f01ac039802f006a285c040832100ae1b12040cf0300c60bdc0f38a6880e70144035c0b1005f01cc017808100d5020e000806a81030abc3a186cb06d5015e3598056805f01cc78184fb022a018c017407380a201cc0318015010615b400080808107018c00a89ad132e000459d4073806a01cc092856d00a22842039c03500e601ac4e58f03215601e2039c05f0a7601e4229872080d7018c020801314c9019e08181071345018e382802700c6019c054801300f229944d685cf04ee3c444a14067804e3fcc5b38ff3102d018e01a8ff3142e004c0138a1080b7155c2b78051162900be0f3823d0a860c44187802f2185010602082a9002600d44ef82771302174c788890e809f00d44ef404180760aa41e3403b8552004c85589bf1b121ce4359803b007b00d4515403b9f222552014c035139d002e00580ca802f005c0a0400b8052002a00bc07f0ce1002e00b800b044a0a7a014c00b076a49c200bc00b1792005c1da83ad07662f645eb8bd501aa19ac71586e907aa0faa00bcb910b8e) (ReplayFast.packedGroup 6 0x56765800b8c4a168434781e1002a18947be841110de043c04591b101c2036c06f8249001600348b486250bb617f48208459003a00f401c848b004d0076820845900220e5c125400b8116189400a91b101b60924122859b01be038408791690c2a0c4c00482e905ca17f406b8039007a228c043800b003900f686690dc807300440af803906d20584005869c8073112c2248160804f05746c580fb1b9601ca00ec0351eb20154090822b003a09b200ac47506ba0014155802a8013017c0048027218a001a004c01510de0022016c40d0021005601a805f009e0bdc004801524ea043200ac02718e200fc0028f7d09ea15c40148015007a00ec2ea802d0172003c01c82750472016a016c02d0a2e006a02fc23d0011013e027802f0c6207bc7e984970b41013e1ae804f0695009e08c802680af13cc013404d8ae20052013c0270099013e11e800c809b013431980dc809b0134013c027047a00da026c5410c660914026832300f60c02026c541004e00dc7be81a9034e10c468e85670a0e034c20a83c4804f009c2b68004806f014401b80198ae200160028018808f001408e4043800a03b2020c005009900fe002854480570014015403d800a2c3a01dc005140500de0028b34805b00145504029800a2c8a00dc005133d00560028b388027153c008400d800a02da004c00500a202da002c00d001217bc002807703e6001a002c00500110036004870508de00a2004c05300360024006801312760054038855f11c1005600d800d0012018c0048013006e25543c2823912a2010c017894a8027005400d90ff0b9e004c017800d001200d4079801b1f8201044d38a5b00be0abc0da8df10e721d0c17b82790d0a1acc36581e71fae0a5c1928b4d028615bc01f81628027006c01a8009002a379400987390e863f043599087052e02444d34015803600dc00480a4802700d400690550012006c009823900c5004e0d7800d002a379401a90eb050a004c056400d805a18cc0d7803b1bee495c20a863300f23df41828333001a3b342ae403b8e0a00a2016c009003600dc01a809d1f82379439c807703b6013a010c155001d006e01e8de50012014c01a802d13be015c02387390e821bbc3878705003640dc6fb835f16a6047c010402d806a002402987d7008e00f42e780370076273c02f82af0e821d0c4fe870f0d9601ac008903706be04dc0df802d09620c940848fc280d70abc39c86ef008e00d4004805300d6161202bc04700ed014e0f9804b9dfe014201ec03700960024028803c809700dc00483730079011e0178037008e11fc01a820705aa0d7c004803d00a61cdc6c68056808f00d401b800908fe00f46f287371b1a4384004803513be1f6c04b8239001e02844e74021941627f44b4812d1f82135c90f83d70005004e39d8009095a446c6f98005169a0eec584400980120084000801280430014004c021006a002200fcb5900c22d52004c01f001215b40258571008e2c32025c0370701007e00480370ae200bc025801f1409012e2b68009003e0494023c631050a079c17b8311061e0d8c2578c44803f0abc39c8571090243fc46e4009855e1ce42b680950dde1acc01b804b0ae2002455189d915322a7c25a801f12f500261578739009615c401b856d0dde1acc0048869140a2cdc25a82391341002604a80090096011c1578739009615c42b687430d961bbc359809b096a0dac4ce409b850a04942168962808f076c15785710ada0a1404d835f024a1094023409b850a0abc39c85710e861b2c35990ff052216ac098800f090612b4495404b8bde00240ed856d028a15c415787390d661d0c02f803710a227dc5888b0d052209d40f3823d05ee43b483489930172003a004cf7f0012003c04d85710095026e01780768013002404f85ef01d5012e2b68077055e00dc2868285009643ac59b84ad1be62c32004c0771efe025401a9037035e0924120809b001202ac05380a9001d02ae01b8035055e1d0438787390dde15c4058800f1f1602ac2b681070caa24c2058c09500ee00d412482411efe06bc04d8009014f0a1411e901d014e3a3c42940ad801e0dc4090885281572814457835e801301dc157805f1a8208a410b82130012003c05487390dde45da054c5ef006e0abc3a0870f028a15c44578b1081430c7c515821d05f641b204ec6a1145502361a98010810f0914174818080ab002c38c4019810e00645c4800f009a00d45148055137a02345ba82cd169e000453b8101115d023601a8a290192015602a8ac1014200645ba803514520134007805515822e240028b4f015610246fb40878032027202ac0ad011a021c02a84a3169d023605480cb011a08f44de8019018e003c5c489d318e61b7c53b81431d4d01560468019171202fc11e80a9137a031c0078b2b016201843a790bf07d201542bc8a768153030400cc0d516ea01340548ac10032031206ac0351452032404480b6813b02740638ac1016e18cc11e8fd2818f2e2406383210d8a1a1435986ef006a027418f89bd14522cac00380cb169e0f6c220409d81a62b0404e862501832e2401780c081a718cc04e40cb937a040c4a940c989e6027c4a9800f169e26f408180b70caa076c3aa82968183030445d8239016d03065ba8a77018231ca063c0bf016d03165a780350bca189424c8a288183)) (q (ReplayFast.packedGroup 6 0x6c003800d001e253c0618a72801f003400f800d002a006c03681db0caa001c3b5400d802a001c5c18a7b002e255a000c00114b900160008b54800700040018369002a047c00280130216019c0068ca6800b000c003831b0006006c0308025000a4a640058015020e15c44b790811341001600080208007000400a804700062664470803704ee00944ba40038002047c7e08047000e0014001892d129e018412a40038002047c7e0804706d200542158c8b0b56021400140058002001c00a801d011a221c007800500c900862b6803c8037006c014802100c215b402c40298ae2006a010c0070ae2014200dc00700620184031856f0099001e00380290036000402e800b00320e0200dc007005a00a400a8017000e00b4014806709ea1764029801504ee10ac2d6842300aa4a6200bc10704ee006a003c02d000e00a40058053004a255401d807d005e4602003c0010052014c003805d003200e2003c015005209dc0058107000e00ac00b8f8500fe1c2c0104007802a01fc0008053002a00a400c802b009600bc08385d904ee1c2c3a7860b095a013c003811f008a3e1402b84d68053000401280530052005452d8907006601fc38585a10812135c0158a6c805300940058571003e295200cc02f23050056029800b097600a400a802d00560d7c029800900aa10242568019228d00a6000801500560d7c012800b141e272402085d7107a12b402a4015800204b4015835f005a00fc022811f0052325400a805b00be010a00ac44320ca1bbc00a4029800200ac1af800b004a1c4410880290bae002403d84090ae6097c26b401980020062010c02109ad019602d8c9480af017c64a403d802626a201bc08d22a100be2b9807a8023087c01b4005800a00ac0224005805e00dc01e80770022001427385a0807b002401b8035000a01cc0bf817d00ca0eac1d78069007a015c2a3821f0491000e001843d0dee19dc0a0806b00e2329a035c00300d6050200fc037003e15b42b88a51006e01ec2c18009003e181c32a808100de3df40f885c10b7616fc145808300920d1412e406f806608f403c865512da0bc40bc8b5280ab015400240298e22084417d806f005201d402e402980520b8a042c0291cdd01f6014807c810300a4137406f805201ba002cf3b000901ee941800480ef00a4340407380524152034c0291c4101962ee800480c700a455f405d805203ca02cc029153d01460148a9c809b00a454d404b80522aea024c0290639011601481bc807700a4487403180522af2008c5fb00090036289800c800700dc64f8cb30022088c1128c9b192e093c0e2802d008a000c01d923d1d2605dc9358cb5195214944628e8b079e18f2008c00508ee30040088cb30002016c1b48ca4802300c4230800508ee0042018c00508ee00440028c81006e0b6464f8c0101a2017423b8459196206540248c9b006232d412983f301dd01260028cb3180211dc02d8ca5067a177c7be820304560e140f4851b0101011e00989a680870ac426b4041805203cc17d89c8807f004c4b2403797fa0012019c62b000900b623b8004802f000400280bb16ee024c033803506be41645388277129a024c1af80171f09004e002802d0026014c82c8a5a805b004c014800501e600b40199001017600e2019c005017624ea016c00501761612015c4750009004e002801308ea024a00fc2d90009004e0158035000a00a4267800b08ee06f408f8711192a15b4009801e805700ac2b8800520b2291a015c029000a03cc7d186c31b1a0c0a014cff30009009682c8004804301c40074007895612b402a80068037019c7c2401981b20d3200bc0bd06bd00560358c40801f041c00b400d8a224082004d295000b003c002802b0012003411e8015015e0c8a00ad201210606a44b6823d05da0a34178813f015e026491680590515003e0048051011e04fa003c021001d00060008471000d00466008cb300c632a2000c01108da11bc21380011f523adc22880290c0202cc8d8400188de11c400a801108da0004020802d0032009408d822d0d99006600a8df700820d040de801b191200d400c402d805a0004231813901ee0cc4025402d86ce47bc236846f08e2000421380b5005a118c099865f0066147c0e78072805b02bc949914d002a37dc02140298c02002c2d083d30b2a14e2008c46f08e2000422691ef06ba00547d48eb700520d040de80111a4634b4764805f003500a6005823480230d040de8d231a4a004403b801b0cb6305a00dc341037a34a200cc01b005a011a006c049000a15b40068089006d00360178049000a00ac00680210051003600c800d005308f400482f0801b01240064019828601340248005003200a401584ad0012018409f920103ce00fc1dc857300ca4244798401980920062026c049009900ee06780cd193d007600e8200803700ec081801a80af1ac40a5806901c90096238802506ce001e02b8006804b0ebc03d8085000a009403d40858a1a48ac74b84dd1dc200aa021c1bd06821134021404d809a001203dc3af08e2014c01f8013000900461c8801080ef0e540084071873e0042035c3a30021018e1cd801080bf0e74008405b87420042007c495001d01661e1800e80ab1284007404f885e003a01ec1f100b100c62028030807302145a84027815e028a00ec50d03b1) (ReplayFast.packedGroup 1 0xb401a805300063df4000800b004a01ec0d780090b0e162401381dd009200443318022800300340058007000a006c0128019000100360058025002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26900 : (runProg 6 (evenMask 217) (s26900,get4 s26900 0) p26900).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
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
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h64 h76 h84 h86 h93 h102 h107 h108 h116 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u88 := (R u120 (R u86 (R u84 Z1221 84) 86) 120)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u94 := (R u126 (R u93 (R u86 Z1535 86) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s26900 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4347,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z910,(R Z5369 u102 102),Z910,Z910⟩,⟨(R u71 Z2019 71),Z6743,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4586,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1270 121),Z5508,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7048,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3447⟩,⟨⟨Z440,(R (R Z4802 u76 76) u102 102),Z440,Z440⟩,⟨Z1578,Z5704,Z1578,Z1578⟩,⟨(R u121 Z2544 121),(R Z7352 u88 88),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3739⟩,⟨⟨(R Z699 u94 94),Z4985,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u107 Z1793 107),Z5855,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u120 Z2854 120),(R Z7830 u116 116),(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4455,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z999 84),Z5401,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2083,(R Z6790 u16 16),Z2083,Z2083⟩,(R Z3261 u125 125)⟩,⟨⟨(R u7 Z306 7),Z4651,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1337 u94 94),(R Z5606 u102 102),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 Z2384 126),Z7145,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3517⟩,⟨⟨(R Z490 u76 76),(R Z4845 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5734 u102 102),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u118 118),(R (R Z7444 u16 16) u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3809⟩,⟨⟨(R u71 Z742 71),(R Z5011 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1834,Z6030,Z1834,Z1834⟩,(R u120 (R (R (R Z2930 u88 88) u116 116) u118 118) 120),Z4075⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4499,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118),Z5450,(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6863,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3337⟩,⟨⟨(R u71 Z330 71),Z4695,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1379,Z5641,Z1379,Z1379⟩,⟨(R u107 Z2439 107),(R Z7194 u16 16),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3613⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z4876 u76 76),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u65 Z1694 65),Z5767,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2660 u116 116),(R (R Z7529 u28 28) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3863⟩,⟨⟨(R Z810 u76 76),Z5050,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1911,(R Z6338 u16 16),Z1911,Z1911⟩,(R u121 Z2963 121),Z4263⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4539 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),Z5472,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6894,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3386⟩,⟨⟨(R u71 Z369 71),(R Z4745 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1438 84),Z5671,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2489,Z7275,Z2489,Z2489⟩,Z3672⟩,⟨⟨Z657,Z4940,Z657,Z657⟩,⟨Z1746,Z5822,Z1746,Z1746⟩,⟨Z2761,(R Z7707 u88 88),Z2761,Z2761⟩,Z3967⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5347,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u7 Z1981 7),Z6574,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3048 121),Z4298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4422,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z938 u20 20),Z5375,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2030,Z6757,Z2030,Z2030⟩,Z3231⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4627,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1277 121),Z5591,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2323,(R (R Z7072 u16 16) u28 28),Z2323,Z2323⟩,Z3455⟩,⟨⟨Z457,(R Z4826 u76 76),Z457,Z457⟩,⟨(R u93 Z1583 93),(R Z5711 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u121 Z2551 121),(R Z7398 u16 16),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3758⟩,⟨⟨(R Z704 u94 94),Z4996,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u107 Z1805 107),Z5862,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u120 Z2858 120),(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4470 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z5406,(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R u121 Z2115 121),Z6811,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u7 Z317 7),Z4659,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,Z5611,Z1341,Z1341⟩,⟨(R Z2396 u102 102),Z7153,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3546⟩,⟨⟨Z496,(R (R Z4851 u76 76) u102 102),Z496,Z496⟩,⟨Z1639,(R Z5739 u102 102),Z1639,Z1639⟩,⟨Z2620,(R (R Z7448 u16 16) u28 28),Z2620,Z2620⟩,Z3825⟩,⟨⟨(R u71 Z749 71),Z5017,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u108 Z1846 108),Z6122,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z2945 57),Z4091⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4510,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118),(R Z5456 u102 102),(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118)⟩,⟨(R u108 Z2173 108),Z6875,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3353⟩,⟨⟨Z334,Z4707,Z334,Z334⟩,⟨Z1389,(R Z5653 u102 102),Z1389,Z1389⟩,⟨(R u107 Z2444 107),(R Z7201 u16 16),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3618⟩,⟨⟨(R Z625 u29 29),(R Z4882 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1701 65),Z5773,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2664 u116 116),(R Z7589 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3875⟩,⟨⟨(R u1 Z823 1),Z5317,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u102 102),(R (R Z6494 u28 28) u88 88),(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4271 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4552 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),Z5486,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2234 107),(R Z6899 u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3425⟩,⟨⟨(R u1 Z398 1),(R Z4786 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1487 93),Z5687,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2497 108),(R Z7294 u16 16),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3691⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4946,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1759 u102 102),Z5827,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7739 u28 28) u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z3988 u76 76)⟩,⟨⟨(R u84 Z894 84),Z5355,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1990 7),Z6610,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 (R u107 Z3058 107) 121),Z4310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4431,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,Z5391,Z943,Z943⟩,⟨(R Z2055 u56 56),Z6772,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3246⟩,⟨⟨Z247,Z4635,Z247,Z247⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5596,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2336,(R Z7077 u16 16),Z2336,Z2336⟩,Z3489⟩,⟨⟨Z476,(R Z4833 u76 76),Z476,Z476⟩,⟨(R u93 Z1591 93),(R Z5716 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u54 Z2572 54),(R (R Z7412 u16 16) u88 88),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3763⟩,⟨⟨(R u7 Z720 7),Z5001,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,Z5958,Z1819,Z1819⟩,Z2865,(R Z4047 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4483,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z5411,Z1023,Z1023⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6840 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u71 Z321 71),Z4677,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1365 u28 28),Z5616,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2409,Z7164,Z2409,Z2409⟩,Z3563⟩,⟨⟨(R Z519 u43 43),(R (R Z4855 u76 76) u102 102),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1655 u94 94),(R Z5745 u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2635,(R Z7461 u16 16),Z2635,Z2635⟩,Z3837⟩,⟨⟨Z794,Z5034,Z794,Z794⟩,⟨Z1857,Z6158,Z1857,Z1857⟩,(R u121 Z2951 121),Z4103⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4516 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R Z5460 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2187,(R Z6886 u16 16),Z2187,Z2187⟩,Z3372⟩,⟨⟨(R u7 Z340 7),Z4719,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1393,(R Z5658 u102 102),Z1393,Z1393⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7226,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3642⟩,⟨⟨(R u93 Z631 93),(R Z4890 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1712,Z5778,Z1712,Z1712⟩,⟨Z2674,(R Z7594 u28 28),Z2674,Z2674⟩,Z3883⟩,⟨⟨(R u65 Z847 65),Z5322,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,(R Z6522 u88 88),Z1928,Z1928⟩,(R u57 Z3020 57),Z4283⟩⟩,⟨⟨⟨Z163,Z4565,Z163,Z163⟩,⟨(R (R Z1207 u20 20) u56 56),Z5493,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R (R Z6936 u16 16) u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3433⟩,⟨⟨(R u65 Z421 65),(R Z4791 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5692,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2504,(R Z7301 u16 16),Z2504,Z2504⟩,Z3710⟩,⟨⟨Z680,Z4956,Z680,Z680⟩,⟨(R Z1763 u102 102),Z5838,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z7761 u28 28) u116 116),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R (R Z4006 u76 76) u102 102)⟩,⟨⟨(R u86 (R u84 Z902 84) 86),Z5359,(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R u7 Z1996 7),(R Z6646 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4443,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z950 84),Z5396,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u120 Z2073 120),(R Z6784 u16 16),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3257⟩,⟨⟨(R u86 Z285 86),Z4646,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1317,(R Z5601 u102 102),Z1317,Z1317⟩,⟨(R Z2346 u125 125),(R Z7097 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3501⟩,⟨⟨Z486,(R Z4841 u76 76),Z486,Z486⟩,⟨Z1597,(R Z5730 u102 102),Z1597,Z1597⟩,⟨(R Z2584 u58 58),(R Z7418 u16 16),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3800⟩,⟨⟨(R u71 Z733 71),(R Z5006 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1825,Z5998,Z1825,Z1825⟩,(R u120 (R (R Z2925 u116 116) u118 118) 120),Z4063⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4492,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 (R u86 Z1054 86) 93),Z5437,(R u93 (R u86 Z1054 86) 93),(R u93 (R u86 Z1054 86) 93)⟩,⟨Z2136,Z6849,Z2136,Z2136⟩,Z3319⟩,⟨⟨(R u71 Z326 71),Z4687,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,Z5631,Z1373,Z1373⟩,⟨Z2430,Z7182,Z2430,Z2430⟩,Z3570⟩,⟨⟨(R Z540 u76 76),(R Z4861 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1663 1),(R Z5752 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2656,(R (R Z7472 u16 16) u116 116),Z2656,Z2656⟩,Z3859⟩,⟨⟨(R Z805 u76 76),Z5042,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1871,Z6270,Z1871,Z1871⟩,(R u121 Z2956 121),Z4115⟩⟩,⟨⟨⟨Z87,(R Z4530 u102 102),Z87,Z87⟩,⟨(R u7 Z1145 7),Z5466,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6890 u88 88),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3378⟩,⟨⟨(R u71 Z362 71),(R Z4738 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1429 84),Z5666,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2482,(R (R Z7255 u28 28) u116 116),Z2482,Z2482⟩,Z3649⟩,⟨⟨(R u93 Z641 93),(R Z4899 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1729,Z5785,Z1729,Z1729⟩,⟨Z2735,(R Z7616 u116 116),Z2735,Z2735⟩,Z3899⟩,⟨⟨Z859,(R Z5341 u102 102),Z859,Z859⟩,⟨(R u54 Z1940 54),(R Z6550 u28 28),(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u57 Z3033 57),Z4291⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4574,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u57 Z1244 57),Z5498,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2280 108),(R Z6941 u16 16),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3441⟩,⟨⟨(R u65 Z428 65),(R Z4795 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1558,Z5697,Z1558,Z1558⟩,⟨(R u121 Z2535 121),(R Z7322 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3733⟩,⟨⟨Z687,Z4962,Z687,Z687⟩,⟨Z1788,Z5846,Z1788,Z1788⟩,⟨(R Z2849 u56 56),(R Z7801 u116 116),(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z4011 u76 76)⟩,⟨⟨(R u84 Z906 84),(R Z5365 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2012 71),Z6724,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u108 Z3107 108),Z4339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4350,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R Z5371 u102 102),Z917,Z917⟩,⟨(R u71 Z2021 71),(R Z6746 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4587,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1271 121),(R Z5587 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7053 u16 16),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3451⟩,⟨⟨Z452,(R Z4803 u76 76),Z452,Z452⟩,⟨(R u93 Z1580 93),Z5707,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u121 Z2547 121),(R (R Z7360 u28 28) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3741⟩,⟨⟨(R Z701 u94 94),Z4987,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1794,Z5856,Z1794,Z1794⟩,(R u120 Z2855 120),(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4462,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1004 84),Z5402,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u57 Z2089 57),(R (R Z6791 u16 16) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u7 Z309 7),Z4654,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1338,(R Z5607 u102 102),Z1338,Z1338⟩,⟨(R u126 Z2386 126),Z7146,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3519⟩,⟨⟨Z491,(R Z4847 u76 76),Z491,Z491⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5736 u102 102),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z7445 u16 16) u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3818⟩,⟨⟨(R u71 Z745 71),Z5013,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1837,Z6038,Z1837,Z1837⟩,(R u57 Z2939 57),(R Z4079 u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4506,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),Z5452,(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6864,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3341⟩,⟨⟨(R u71 Z331 71),Z4702,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1384,Z5642,Z1384,Z1384⟩,⟨(R u107 Z2440 107),(R Z7195 u16 16),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3614⟩,⟨⟨Z599,(R Z4877 u76 76),Z599,Z599⟩,⟨(R u65 Z1695 65),Z5768,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2661 u116 116),(R Z7568 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3864⟩,⟨⟨Z811,Z5052,Z811,Z811⟩,⟨Z1914,(R (R Z6342 u16 16) u116 116),Z1914,Z1914⟩,(R (R u121 Z2964 121) u125 125),Z4266⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4547 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),Z5481,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6895,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3388⟩,⟨⟨Z387,(R Z4747 u76 76),Z387,Z387⟩,⟨(R Z1443 u76 76),Z5681,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u108 Z2491 108),(R Z7276 u116 116),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3675⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4941 u102 102),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1752,Z5823,Z1752,Z1752⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7713 u88 88),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z3974 u76 76)⟩,⟨⟨(R Z888 u20 20),Z5348,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u7 Z1984 7),Z6590,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3055 121),Z4300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4426 u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z940 u20 20),Z5376,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2035,Z6759,Z2035,Z2035⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4628,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5592,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2325,(R Z7074 u16 16),Z2325,Z2325⟩,Z3456⟩,⟨⟨Z459,(R Z4828 u76 76),Z459,Z459⟩,⟨Z1588,(R Z5712 u102 102),Z1588,Z1588⟩,⟨Z2556,(R Z7404 u16 16),Z2556,Z2556⟩,Z3759⟩,⟨⟨Z705,Z4997,Z705,Z705⟩,⟨(R u107 Z1808 107),Z5864,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u120 Z2859 120),(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4474,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z5407,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u121 Z2117 121),(R Z6831 u88 88),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u71 Z318 71),Z4666,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1355,Z5612,Z1355,Z1355⟩,⟨Z2401,Z7155,Z2401,Z2401⟩,Z3547⟩,⟨⟨Z499,(R (R Z4852 u76 76) u102 102),Z499,Z499⟩,⟨Z1642,(R Z5741 u102 102),Z1642,Z1642⟩,⟨Z2623,(R (R Z7450 u16 16) u28 28),Z2623,Z2623⟩,Z3830⟩,⟨⟨(R u71 Z751 71),Z5020,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u108 Z1849 108),(R Z6126 u88 88),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u57 Z2947 57),Z4095⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4511,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,(R Z5457 u102 102),Z1129,Z1129⟩,⟨(R u108 Z2175 108),(R Z6876 u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3355⟩,⟨⟨(R u7 Z335 7),Z4714,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1390,(R Z5655 u102 102),Z1390,Z1390⟩,⟨(R u107 Z2446 107),(R Z7204 u88 88),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3619⟩,⟨⟨Z626,(R Z4883 u76 76),Z626,Z626⟩,⟨(R u65 Z1703 65),Z5774,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,(R Z7590 u28 28),Z2665,Z2665⟩,Z3880⟩,⟨⟨(R u65 Z840 65),Z5319,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1922 u102 102),(R Z6498 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u126 (R u121 Z2998 121) 126),Z4274⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4558,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),Z5487,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2241 107),Z6900,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3427⟩,⟨⟨(R u1 Z402 1),(R Z4787 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u93 Z1490 93),Z5688,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2498 108),(R (R Z7297 u16 16) u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3696⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4948,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1760 u102 102),Z5831,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2771 u125 125),(R (R Z7746 u28 28) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z3990 u76 76)⟩,⟨⟨(R u86 Z897 86),Z5356,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u7 Z1992 7),Z6618,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3059 121),Z4311⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4438,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z945 84),Z5392,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z2056 u56 56),Z6773,(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3254⟩,⟨⟨(R Z268 u22 22),Z4642,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5597,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2342 u125 125),(R Z7079 u16 16),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3491⟩,⟨⟨Z483,(R Z4834 u76 76),Z483,Z483⟩,⟨(R u93 Z1592 93),(R Z5725 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u54 Z2573 54),(R (R Z7413 u16 16) u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3764⟩,⟨⟨(R u7 Z722 7),(R Z5002 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1821,(R Z5970 u16 16),Z1821,Z1821⟩,Z2866,Z4058⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4486,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1044 u22 22) u29 29),Z5413,(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6841 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u71 Z322 71),Z4678,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1369,Z5626,Z1369,Z1369⟩,⟨Z2411,(R Z7165 u116 116),Z2411,Z2411⟩,Z3564⟩,⟨⟨(R u107 Z532 107),(R (R Z4857 u76 76) u102 102),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5746 u102 102),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2651,(R Z7463 u16 16),Z2651,Z2651⟩,Z3840⟩,⟨⟨Z798,Z5036,Z798,Z798⟩,⟨(R u108 Z1859 108),Z6166,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2952 121),Z4106⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4522 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),(R Z5462 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6887,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3373⟩,⟨⟨(R u7 Z341 7),Z4730,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1422 84),(R Z5659 u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R Z7240 u88 88),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,Z3644⟩,⟨⟨Z632,(R Z4892 u76 76),Z632,Z632⟩,⟨Z1723,Z5779,Z1723,Z1723⟩,⟨Z2680,(R (R Z7595 u28 28) u116 116),Z2680,Z2680⟩,Z3885⟩,⟨⟨(R u65 Z849 65),Z5323,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,(R (R Z6526 u88 88) u116 116),Z1931,Z1931⟩,(R u57 Z3022 57),Z4286⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4567,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1208 u20 20) u22 22) u56 56),Z5494,(R (R (R Z1208 u20 20) u22 22) u56 56),(R (R (R Z1208 u20 20) u22 22) u56 56)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6938 u16 16),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3434⟩,⟨⟨(R u65 Z422 65),(R Z4792 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5693,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2507,(R Z7302 u16 16),Z2507,Z2507⟩,Z3712⟩,⟨⟨Z682,Z4958,Z682,Z682⟩,⟨(R Z1764 u102 102),Z5839,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2825,Z7777,Z2825,Z2825⟩,(R (R Z4007 u76 76) u102 102)⟩,⟨⟨(R u86 (R u84 Z903 84) 86),Z5361,(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R u7 Z1997 7),(R Z6702 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4327 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z952 84),Z5397,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u120 Z2075 120),(R Z6785 u16 16),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u86 Z287 86),Z4647,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1322,(R Z5602 u102 102),Z1322,Z1322⟩,⟨(R Z2347 u125 125),Z7102,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3503⟩,⟨⟨(R Z487 u76 76),(R Z4842 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1598,(R Z5731 u102 102),Z1598,Z1598⟩,⟨Z2596,(R (R Z7421 u16 16) u116 116),Z2596,Z2596⟩,Z3803⟩,⟨⟨(R u71 Z736 71),(R Z5007 u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1828,Z6002,Z1828,Z1828⟩,(R u120 (R (R (R Z2926 u88 88) u116 116) u118 118) 120),Z4070⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4494,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1056 86),(R Z5443 u102 102),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6856,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3322⟩,⟨⟨(R u71 Z327 71),Z4688,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1374,Z5632,Z1374,Z1374⟩,⟨(R u107 Z2433 107),(R Z7189 u16 16),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3572⟩,⟨⟨Z548,(R Z4862 u76 76),Z548,Z548⟩,⟨(R u1 Z1672 1),Z5762,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2657,(R Z7474 u16 16),Z2657,Z2657⟩,Z3860⟩,⟨⟨(R Z806 u76 76),Z5043,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1879,(R (R Z6306 u16 16) u88 88),Z1879,Z1879⟩,(R u121 Z2957 121),Z4118⟩⟩,⟨⟨⟨Z88,(R Z4531 u102 102),Z88,Z88⟩,⟨(R u7 Z1146 7),Z5467,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6891 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3382⟩,⟨⟨(R u71 Z364 71),(R Z4739 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1431 84),Z5667,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2485 108),Z7265,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3651⟩,⟨⟨(R u93 Z644 93),(R Z4900 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1734,Z5817,Z1734,Z1734⟩,⟨(R Z2745 u61 61),(R Z7676 u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3911⟩,⟨⟨Z864,Z5344,Z864,Z864⟩,⟨(R u54 Z1943 54),(R Z6558 u28 28),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R u121 Z3045 121),Z4292⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4575,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u57 Z1245 57),Z5502,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z6961 u28 28),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3443⟩,⟨⟨(R u65 Z430 65),(R Z4797 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1560,Z5698,Z1560,Z1560⟩,⟨(R u121 Z2538 121),Z7331,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3735⟩,⟨⟨Z689,(R Z4980 u102 102),Z689,Z689⟩,⟨(R Z1789 u43 43),Z5848,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2850 u56 56),(R Z7810 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4018 u76 76)⟩,⟨⟨(R u86 Z907 86),(R Z5366 u102 102),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u71 Z2013 71),(R Z6733 u16 16),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u108 Z3116 108),Z4342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4362,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z932,(R Z5372 u102 102),Z932,Z932⟩,⟨(R u71 Z2022 71),(R Z6749 u16 16),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4623,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5588,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7069 u16 16),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3452⟩,⟨⟨Z453,(R Z4805 u76 76),Z453,Z453⟩,⟨(R u93 Z1581 93),(R Z5709 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2548 121),Z7377,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3754⟩,⟨⟨(R Z702 u94 94),(R Z4991 u102 102),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1797,Z5858,Z1797,Z1797⟩,(R u120 Z2856 120),(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4466,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1010 84),Z5403,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u57 Z2091 57),(R Z6792 u16 16),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u7 Z315 7),Z4655,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1339 u94 94),Z5609,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2390 126),Z7147,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3524⟩,⟨⟨(R Z492 u76 76),(R Z4848 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5737 u102 102),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2613,(R (R Z7446 u16 16) u28 28),Z2613,Z2613⟩,Z3823⟩,⟨⟨(R u71 Z746 71),Z5014,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1843 u44 44),Z6054,(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u57 Z2940 57),Z4082⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4508,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),Z5453,(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118)⟩,⟨(R u108 Z2163 108),Z6866,(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3351⟩,⟨⟨(R u71 Z332 71),Z4703,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1386,Z5646,Z1386,Z1386⟩,⟨Z2441,(R Z7199 u16 16),Z2441,Z2441⟩,Z3615⟩,⟨⟨(R Z620 u29 29),(R Z4879 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1698 65),Z5770,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2662 u116 116),(R (R Z7578 u28 28) u88 88),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3866⟩,⟨⟨(R u1 Z814 1),Z5053,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1919 u102 102),(R Z6410 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u126 (R u121 Z2992 121) 126),Z4267⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4550 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),Z5482,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2230 107),Z6896,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3390⟩,⟨⟨(R u1 Z389 1),(R Z4750 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1484 93),Z5685,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2493 108),(R Z7285 u116 116),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3689⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4942,(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1754,Z5824,Z1754,Z1754⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7716 u88 88) u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z3975 u76 76)⟩,⟨⟨(R u86 (R u84 Z891 84) 86),(R Z5352 u102 102),(R u86 (R u84 Z891 84) 86),(R u86 (R u84 Z891 84) 86)⟩,⟨(R u7 Z1986 7),(R Z6594 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 (R u107 Z3056 107) 121),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4427 u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z941 u20 20),Z5378,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2041,(R Z6762 u116 116),Z2041,Z2041⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4630,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5593,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2326,(R Z7075 u16 16),Z2326,Z2326⟩,Z3458⟩,⟨⟨Z472,(R Z4830 u76 76),Z472,Z472⟩,⟨Z1589,(R Z5713 u102 102),Z1589,Z1589⟩,⟨Z2560,(R Z7406 u16 16),Z2560,Z2560⟩,Z3760⟩,⟨⟨(R u7 Z716 7),Z4998,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1814,Z5865,Z1814,Z1814⟩,(R u120 Z2860 120),(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4475,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z5408,(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R u121 Z2119 121),(R Z6832 u88 88),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z319 71),Z4667,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,Z5613,Z1358,Z1358⟩,⟨Z2404,(R Z7156 u116 116),Z2404,Z2404⟩,Z3550⟩,⟨⟨Z514,(R (R Z4853 u76 76) u102 102),Z514,Z514⟩,⟨Z1651,(R Z5742 u102 102),Z1651,Z1651⟩,⟨Z2629,(R (R (R Z7451 u16 16) u28 28) u116 116),Z2629,Z2629⟩,Z3833⟩,⟨⟨Z787,Z5030,Z787,Z787⟩,⟨(R u108 Z1853 108),Z6134,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4099⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4514 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),(R Z5458 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2177 108),Z6884,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3357⟩,⟨⟨(R u7 Z337 7),Z4715,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1391,(R Z5656 u102 102),Z1391,Z1391⟩,⟨Z2451,(R Z7216 u88 88),Z2451,Z2451⟩,Z3620⟩,⟨⟨(R u93 Z628 93),(R Z4888 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1704 65),Z5775,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,(R Z7591 u28 28),Z2668,Z2668⟩,Z3881⟩,⟨⟨(R u65 Z843 65),Z5320,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1923,(R Z6502 u88 88),Z1923,Z1923⟩,Z3018,Z4275⟩⟩,⟨⟨⟨Z141,Z4559,Z141,Z141⟩,⟨(R (R Z1203 u20 20) u22 22),Z5488,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6920,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3428⟩,⟨⟨(R u65 Z415 65),(R (R Z4788 u76 76) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5689,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u108 Z2499 108),(R Z7299 u16 16),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3707⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4951,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1761 u102 102),Z5834,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7749 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R Z3998 u76 76)⟩,⟨⟨Z899,Z5357,Z899,Z899⟩,⟨(R u7 Z1993 7),(R Z6622 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 (R u107 Z3060 107) 121),Z4319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4439,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z947 84),Z5393,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u120 Z2062 120),(R Z6780 u16 16),(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3255⟩,⟨⟨Z269,Z4643,Z269,Z269⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5598 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2344 u125 125),(R (R Z7080 u16 16) u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3498⟩,⟨⟨Z484,(R (R Z4838 u76 76) u102 102),Z484,Z484⟩,⟨(R u93 Z1594 93),(R Z5726 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2576,(R Z7415 u16 16),Z2576,Z2576⟩,Z3776⟩,⟨⟨(R u7 Z723 7),(R Z5004 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1822,Z5978,Z1822,Z1822⟩,Z2877,Z4059⟩⟩,⟨⟨⟨Z35,Z4490,Z35,Z35⟩,⟨(R Z1049 u29 29),Z5414,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2126 121),(R Z6843 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z324 71),Z4679,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1370,Z5628,Z1370,Z1370⟩,⟨(R Z2427 u43 43),Z7166,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3566⟩,⟨⟨(R u107 Z535 107),(R (R Z4858 u76 76) u102 102),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1658 u88 88) u94 94),(R Z5748 u102 102),(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨Z2652,(R (R Z7466 u16 16) u116 116),Z2652,Z2652⟩,Z3854⟩,⟨⟨Z799,Z5038,Z799,Z799⟩,⟨(R u108 Z1862 108),Z6246,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z2953 121),Z4107⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4523 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R Z5463 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6888,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3375⟩,⟨⟨(R u7 Z344 7),Z4731,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1425 84),(R Z5661 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z7241 u88 88),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,Z3645⟩,⟨⟨(R u93 Z635 93),(R Z4893 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1724,Z5782,Z1724,Z1724⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7596 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3886⟩,⟨⟨(R u65 Z854 65),Z5326,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u54 Z1936 54),(R Z6538 u28 28),(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R u57 Z3029 57),Z4288⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4570,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1235,Z5495,Z1235,Z1235⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6939 u16 16),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3437⟩,⟨⟨(R u65 Z424 65),(R Z4793 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5694,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u57 Z2509 57),(R Z7306 u16 16),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3713⟩,⟨⟨Z683,Z4960,Z683,Z683⟩,⟨Z1765,Z5841,Z1765,Z1765⟩,⟨Z2836,(R Z7780 u116 116),Z2836,Z2836⟩,(R (R Z4008 u76 76) u102 102)⟩,⟨⟨(R u84 Z904 84),Z5362,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2007 71),Z6713,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4447,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,Z5398,Z969,Z969⟩,⟨(R u120 Z2076 120),(R Z6786 u16 16),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u86 Z290 86),Z4648,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1328,(R Z5603 u102 102),Z1328,Z1328⟩,⟨(R u126 Z2377 126),Z7104,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3505⟩,⟨⟨(R Z488 u76 76),(R Z4843 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1604,(R Z5732 u102 102),Z1604,Z1604⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7437 u16 16) u88 88),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3805⟩,⟨⟨(R u71 Z739 71),(R Z5008 u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1830,Z6010,Z1830,Z1830⟩,(R u120 (R (R (R Z2927 u88 88) u116 116) u118 118) 120),Z4071⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4495,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 (R u86 Z1058 86) 93),Z5444,(R u93 (R u86 Z1058 86) 93),(R u93 (R u86 Z1058 86) 93)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6858,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3326⟩,⟨⟨(R u71 Z328 71),Z4690,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1375,Z5638,Z1375,Z1375⟩,⟨(R u107 Z2434 107),(R (R Z7191 u16 16) u88 88),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3575⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4864 u76 76),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u65 Z1689 65),Z5764,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,(R (R Z7477 u16 16) u116 116),Z2658,Z2658⟩,Z3861⟩,⟨⟨(R Z807 u76 76),Z5045,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1897,(R Z6318 u16 16),Z1897,Z1897⟩,(R u121 Z2961 121),Z4119⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4535 u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),Z5468,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6892,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3384⟩,⟨⟨(R u71 Z365 71),(R (R Z4740 u76 76) u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1433,Z5668,Z1433,Z1433⟩,⟨(R u108 Z2487 108),Z7267,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3658⟩,⟨⟨Z647,Z4937,Z647,Z647⟩,⟨Z1738,Z5818,Z1738,Z1738⟩,⟨Z2757,(R (R (R Z7695 u28 28) u88 88) u116 116),Z2757,Z2757⟩,Z3915⟩,⟨⟨Z873,Z5345,Z873,Z873⟩,⟨(R Z1946 u46 46),(R (R Z6562 u28 28) u116 116),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u121 Z3046 121),Z4294⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4582,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u121 Z1265 121),Z5504,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2295,(R Z7025 u116 116),Z2295,Z2295⟩,Z3445⟩,⟨⟨(R u65 Z431 65),(R Z4798 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1562,Z5701,Z1562,Z1562⟩,⟨(R u121 Z2541 121),Z7337,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩,⟨⟨Z691,Z4981,Z691,Z691⟩,⟨(R Z1790 u43 43),Z5849,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 Z2852 120),Z7824,(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R Z4019 u76 76)⟩,⟨⟨(R u86 Z908 86),(R Z5367 u102 102),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u71 Z2016 71),Z6740,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3119 u116 116),Z4343⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4367,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,Z5374,Z935,Z935⟩,⟨(R u71 Z2023 71),Z6756,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3211⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4626,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),Z5590,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7070 u16 16),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3454⟩,⟨⟨Z456,(R Z4807 u76 76),Z456,Z456⟩,⟨(R u93 Z1582 93),(R Z5710 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2550 121),Z7383,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3756⟩,⟨⟨(R Z703 u94 94),Z4992,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u107 Z1799 107),Z5859,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u120 Z2857 120),(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4467,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1017 84) u88 88),Z5404,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6808 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u7 Z316 7),Z4658,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1340 u94 94),Z5610,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2393 126),(R Z7150 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3545⟩,⟨⟨Z493,(R (R Z4849 u76 76) u102 102),Z493,Z493⟩,⟨Z1638,(R Z5738 u102 102),Z1638,Z1638⟩,⟨Z2619,(R (R Z7447 u16 16) u28 28),Z2619,Z2619⟩,Z3824⟩,⟨⟨(R u71 Z748 71),Z5015,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1845,(R Z6058 u88 88),Z1845,Z1845⟩,(R u57 Z2941 57),Z4083⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4509,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),(R Z5454 u102 102),(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨(R u108 Z2164 108),(R Z6867 u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3352⟩,⟨⟨(R u71 Z333 71),Z4706,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1388,Z5648,Z1388,Z1388⟩,⟨Z2443,(R (R Z7200 u16 16) u116 116),Z2443,Z2443⟩,Z3616⟩,⟨⟨Z621,(R Z4881 u76 76),Z621,Z621⟩,⟨(R u65 Z1700 65),Z5772,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2663 u116 116),(R Z7588 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3868⟩,⟨⟨(R u1 Z817 1),(R Z5316 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u102 102),(R Z6442 u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4270 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4551 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),Z5483,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2233 107),Z6898,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3422⟩,⟨⟨(R u1 Z392 1),(R Z4784 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u93 Z1485 93),Z5686,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2495,(R Z7293 u16 16),Z2495,Z2495⟩,Z3690⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4944,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1758,Z5826,Z1758,Z1758⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7734 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z3986 u76 76)⟩,⟨⟨(R u84 Z892 84),Z5353,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1987 7),Z6602,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3057 121),Z4307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4430,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z942 u20 20),Z5381,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z2053 u56 56),(R Z6764 u16 16),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4631,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1288,Z5594,Z1288,Z1288⟩,⟨Z2330,(R Z7076 u16 16),Z2330,Z2330⟩,Z3488⟩,⟨⟨Z473,(R Z4832 u76 76),Z473,Z473⟩,⟨(R u93 Z1590 93),(R Z5715 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u54 Z2566 54),(R (R Z7409 u16 16) u116 116),(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3762⟩,⟨⟨(R u7 Z719 7),Z5000,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,Z5871,Z1818,Z1818⟩,Z2862,(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4482,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z5410,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6834 u88 88),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z320 71),Z4675,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),Z5615,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2405,Z7158,Z2405,Z2405⟩,Z3551⟩,⟨⟨(R Z515 u43 43),(R (R Z4854 u76 76) u102 102),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5743 u102 102),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2632,(R (R Z7452 u16 16) u28 28),Z2632,Z2632⟩,Z3835⟩,⟨⟨Z788,Z5032,Z788,Z788⟩,⟨(R u108 Z1855 108),Z6142,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 Z2949 121),Z4102⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4515 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R Z5459 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,Z6885,Z2180,Z2180⟩,Z3359⟩,⟨⟨(R u7 Z338 7),Z4718,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1392,(R Z5657 u102 102),Z1392,Z1392⟩,⟨Z2454,(R Z7217 u28 28),Z2454,Z2454⟩,Z3633⟩,⟨⟨Z629,(R Z4889 u76 76),Z629,Z629⟩,⟨Z1706,Z5777,Z1706,Z1706⟩,⟨Z2669,(R Z7592 u28 28),Z2669,Z2669⟩,Z3882⟩,⟨⟨(R u65 Z845 65),Z5321,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1925,(R Z6506 u88 88),Z1925,Z1925⟩,(R u57 Z3019 57),Z4282⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4562,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R Z1205 u20 20) u22 22) u56 56),Z5489,(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R (R Z1205 u20 20) u22 22) u56 56)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6926,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3430⟩,⟨⟨(R u65 Z418 65),(R Z4789 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5691,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2500,(R Z7300 u16 16),Z2500,Z2500⟩,Z3708⟩,⟨⟨Z679,(R Z4955 u102 102),Z679,Z679⟩,⟨Z1762,Z5837,Z1762,Z1762⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z7752 u28 28) u116 116),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R Z4002 u76 76)⟩,⟨⟨(R u86 (R u84 Z901 84) 86),Z5358,(R u86 (R u84 Z901 84) 86),(R u86 (R u84 Z901 84) 86)⟩,⟨(R u7 Z1995 7),Z6634,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3071,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4442,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z948 84),Z5395,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u120 Z2064 120),(R (R Z6783 u16 16) u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3256⟩,⟨⟨(R Z270 u22 22),Z4645,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5600 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2345 u125 125),Z7090,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3500⟩,⟨⟨Z485,(R Z4839 u76 76),Z485,Z485⟩,⟨(R u93 Z1595 93),(R Z5728 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u54 Z2579 54),(R Z7416 u16 16),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3789⟩,⟨⟨(R u7 Z725 7),(R Z5005 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1824,(R Z5990 u28 28),Z1824,Z1824⟩,(R u120 Z2912 120),Z4062⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4491,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 (R u86 Z1051 86) 93),Z5435,(R u93 (R u86 Z1051 86) 93),(R u93 (R u86 Z1051 86) 93)⟩,⟨(R u121 Z2128 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3318⟩,⟨⟨(R u71 Z325 71),Z4686,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,Z5630,Z1372,Z1372⟩,⟨(R u107 Z2428 107),Z7181,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3569⟩,⟨⟨(R u107 Z538 107),(R Z4860 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1659,(R Z5749 u102 102),Z1659,Z1659⟩,⟨Z2655,(R Z7469 u16 16),Z2655,Z2655⟩,Z3858⟩,⟨⟨Z800,Z5040,Z800,Z800⟩,⟨(R Z1867 u116 116),(R Z6250 u88 88),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u121 Z2955 121),Z4114⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4527 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),Z5465,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6889,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3376⟩,⟨⟨(R u71 Z361 71),(R Z4736 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1427,(R Z5662 u102 102),Z1427,Z1427⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R Z7247 u88 88),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,Z3647⟩,⟨⟨(R u93 Z637 93),(R Z4897 u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1726,Z5784,Z1726,Z1726⟩,⟨Z2719,Z7613,Z2719,Z2719⟩,(R Z3895 u76 76)⟩,⟨⟨(R u65 Z856 65),Z5340,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,(R Z6542 u28 28),Z1937,Z1937⟩,(R u57 Z3031 57),Z4289⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4571,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u57 Z1239 57),Z5497,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6940 u16 16),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3439⟩,⟨⟨(R u65 Z427 65),(R Z4794 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,Z5696,Z1553,Z1553⟩,⟨(R u57 Z2518 57),(R Z7321 u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3715⟩,⟨⟨Z685,Z4961,Z685,Z685⟩,⟨(R Z1787 u43 43),Z5842,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2848 u56 56),Z7798,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4010 u76 76)⟩,⟨⟨(R u84 Z905 84),(R Z5363 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2010 71),(R Z6716 u16 16),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4454,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z998 84),Z5399,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z2078 u102 102),(R Z6788 u16 16),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R Z3260 u125 125)⟩,⟨⟨(R Z295 u102 102),Z4650,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1336 u94 94),(R Z5604 u102 102),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 Z2380 126),(R Z7123 u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3506⟩,⟨⟨(R Z489 u76 76),(R Z4844 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1606,(R Z5733 u102 102),Z1606,Z1606⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R (R Z7442 u16 16) u88 88) u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3806⟩,⟨⟨(R u71 Z740 71),(R Z5010 u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1831,(R Z6022 u116 116),Z1831,Z1831⟩,(R u120 (R (R Z2928 u88 88) u118 118) 120),Z4074⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4498,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1108 86),Z5448,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6861 u116 116),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3333⟩,⟨⟨(R u71 Z329 71),Z4691,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1376,Z5639,Z1376,Z1376⟩,⟨(R u107 Z2438 107),(R (R Z7192 u16 16) u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3611⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z4867 u76 76),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R u65 Z1692 65),Z5766,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,(R (R Z7481 u16 16) u116 116),Z2659,Z2659⟩,Z3862⟩,⟨⟨(R Z809 u76 76),Z5046,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1908,(R Z6322 u16 16),Z1908,Z1908⟩,(R u121 Z2962 121),Z4254⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4537 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),Z5469,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6893,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3385⟩,⟨⟨(R u71 Z367 71),(R Z4743 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1435 84),Z5670,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2488,Z7273,Z2488,Z2488⟩,Z3663⟩,⟨⟨Z652,Z4939,Z652,Z652⟩,⟨Z1741,Z5819,Z1741,Z1741⟩,⟨Z2758,(R Z7705 u88 88),Z2758,Z2758⟩,Z3935⟩,⟨⟨(R (R Z885 u20 20) u22 22),Z5346,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1977,Z6570,Z1977,Z1977⟩,(R u121 (R u107 Z3047 107) 121),Z4295⟩⟩,⟨⟨⟨Z194,Z4583,Z194,Z194⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5505,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2310,(R Z7038 u16 16),Z2310,Z2310⟩,Z3446⟩,⟨⟨Z436,(R Z4801 u76 76),Z436,Z436⟩,⟨Z1563,Z5703,Z1563,Z1563⟩,⟨(R u121 Z2542 121),(R Z7346 u88 88),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3738⟩,⟨⟨Z693,Z4983,Z693,Z693⟩,⟨(R Z1791 u43 43),Z5853,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u120 Z2853 120),(R Z7825 u116 116),(R u120 Z2853 120),(R u120 Z2853 120)⟩,(R Z4022 u76 76)⟩,⟨⟨(R u86 Z909 86),(R Z5368 u102 102),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u71 Z2018 71),Z6741,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3200 126),Z4345⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26900 ok26900)
