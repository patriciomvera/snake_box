import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s36559 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 8191210137324945391642) (lf 57349)) (node (lf 2617548835) (lf 864776894657298456) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 864790090139303988) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 1117015860944044116) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9740205138888510980100) (lf 3449251) (lf 999890383721447462) (lf 9740205138888510980100)) (node (lf 32438747504683) (lf 123151745384472) (lf 32438747504683) (lf 32438747504683)) (node (lf 13490512009) (lf 8486403093894271664182) (lf 13490512009) (lf 13490512009)) (node (lf 132507192058031) (lf 16443375696) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879587985) (lf 900814488306286599) (lf 8191291226307494019142) (lf 11879587985)) (node (lf 91882494649641645491191824) (lf 900805692213379100) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1080987069898670224) (lf 1026940568519524410) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 206716307161192) (lf 5534689831825006821388) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 32437673615379) (lf 109960223162440) (lf 32437673615379) (lf 32437673615379)) (node (lf 34638576050203) (lf 8043600165833586163756) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 8412679177889687191624) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 122055723565076) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335429) (lf 3342673) (lf 7453250305681208459296) (lf 1335429)) (node (lf 55528357404677) (lf 1035922479140667416) (lf 55528357404677) (lf 55528357404677)) (node (lf 125907571875973) (lf 1035926877187440692) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365720617126) (lf 1026938371241181270) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 42334217805837) (lf 85770966892568) (lf 114361021104176) (lf 42334217805837)) (node (lf 1351106279510409228) (lf 1080981565829988376) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 42336231399437) (lf 100064014532662) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057660081) (lf 5682272789415183171592) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013723795) (lf 98965106819124) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607889) (lf 8043681221830785957916) (lf 132504104607889) (lf 132504104607889)) (node (lf 5704933397) (lf 8265042170506912530496) (lf 5704933397) (lf 5704933397)) (node (lf 17249018097) (lf 7453205258689818394636) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143888187405) (lf 117657073008716) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956091) (lf 864785694911365164) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926708973774) (lf 1035937873914544200) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162407) (lf 87970996813846) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 909815092638990368) (lf 2483101701)) (node (lf 15369281669) (lf 864791188308672536) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821735768226848774) (lf 8855419039062914973748) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040960203) (lf 1117018060370149476) (lf 16040960203) (lf 16040960203))) (node (node (lf 385031) (lf 123154362794008) (lf 111063962566726) (lf 385031)) (node (lf 8707709976289488437388) (lf 1117024657037197336) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448519) (lf 963875879145439290) (lf 14027448519) (lf 14027448519)) (node (lf 2007251) (lf 90169080578056) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626131) (lf 100064618512438) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 981870486714220572) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 1035933474257272896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326211) (lf 130851279847436) (lf 3326211) (lf 3326211))) (node (node (lf 846763051944411276) (lf 126452897726548) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819284142) (lf 1008900880974118956) (lf 12819284142) (lf 12819284142)) (node (lf 17248821409) (lf 1035947767908483148) (lf 17248821409) (lf 17248821409)) (node (lf 3244337) (lf 114359276273686) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3309935) (lf 7453250308979743342630) (lf 13221666949)) (node (lf 12282355879) (lf 8456192024) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 1026920777309962294) (lf 1646665) (lf 1646665)) (node (lf 16175177901) (lf 16442900502) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 900805696441352220) (lf 7453367415764194721854) (lf 2214731789)) (node (lf 11745452199) (lf 8412526031313100505116) (lf 11745452199) (lf 11745452199)) (node (lf 53331750363153) (lf 125351037075514) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147447) (lf 7453340364479616499720) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279781031942) (lf 117656804573242) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 9150611967044938924060) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410684874907) (lf 963880277192048712) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260685) (lf 6272613642368306118676) (lf 3260685) (lf 3260685))) (node (node (lf 35736342700049) (lf 119856096591962) (lf 35736342700049) (lf 35736342700049)) (node (lf 1153027620231053472) (lf 819754092120686644) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1876069) (lf 1117024657037197388) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 87971265249306) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548869) (lf 3260743) (lf 7453376403172240179226) (lf 548869)) (node (lf 11208532131) (lf 963856087935844376) (lf 11208532131) (lf 11208532131)) (node (lf 46734412128323) (lf 900818887158333492) (lf 46734412128323) (lf 46734412128323)) (node (lf 108203214782563847118798886) (lf 1117018059967332436) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13490004101) (lf 3187075) (lf 792726999885283370) (lf 13490004101)) (node (lf 10994520702001000833034) (lf 136347495530520) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14027399305) (lf 100061195894838) (lf 14027399305) (lf 14027399305)) (node (lf 1974385) (lf 1103490773510832196) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 94567328743468) (lf 936859780147445834) (lf 1204243)) (node (lf 106114751783085) (lf 1026906483658801180) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 1035953265466703930) (lf 5839167571) (lf 5839167571)) (node (lf 2105589) (lf 7453151215494289850380) (lf 2105589) (lf 2105589))) (node (node (lf 85232590957989897410068490) (lf 981894678989979720) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814563866) (lf 900814488306401324) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825498701911) (lf 8412697192288196706376) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195163) (lf 855765300040679444) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335431) (lf 3490133) (lf 108862389141536) (lf 1335431)) (node (lf 10773348927598900822020) (lf 819754091852234776) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026930679425286276) (lf 963869282075836468) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273498697) (lf 8412724223781565628506) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000834017453136398098442) (lf 98965375057944) (lf 107764890763326) (lf 81000834017453136398098442)) (node (lf 95119232770189) (lf 1117012562409111576) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448781) (lf 8855446061760190873654) (lf 5436448781) (lf 5436448781)) (node (lf 1085498367919390896) (lf 84671522357256) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7748434236364146507923) (lf 98965106884660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 8855337961075482624028) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 963875879145537600) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248952513) (lf 91268860657676) (lf 17248952513) (lf 17248952513))) (node (node (lf 88521223397525) (lf 131948912148487) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956063) (lf 8486403088396713525292) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610177982670) (lf 117653516222540) (lf 122610177982670) (lf 122610177982670)) (node (lf 3309863) (lf 90170020102166) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 93469494558756) (lf 4630618117)) (node (lf 125906229436549) (lf 1008906378532012056) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007083520195) (lf 9150611980239078457396) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040878283) (lf 1117024657439916144) (lf 16040878283) (lf 16040878283))) (node (node (lf 1187979) (lf 126452897726488) (lf 130855172161606) (lf 1187979)) (node (lf 4228259887) (lf 6715389547731715719196) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 105561572507706) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 93467615510536) (lf 2023603) (lf 2023603))) (node (node (lf 98966516703378) (lf 981884783653765174) (lf 98966516703378) (lf 98966516703378)) (node (lf 1387137825643986964) (lf 1080949679992766492) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711950537) (lf 963875881829974080) (lf 16711950537) (lf 16711950537)) (node (lf 3514795) (lf 7453367388276404027404) (lf 3514795) (lf 3514795))) (node (node (lf 4228128799) (lf 136347495596043) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028256) (lf 94566456393772) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913040483) (lf 1026943867054456908) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 7305766419586253045782) (lf 3375413) (lf 3375413)))) (node (node (node (lf 188423) (lf 3441009) (lf 107763280150566) (lf 188423)) (node (lf 8486322024707295297670) (lf 1035933474257109016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 100064014319670) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856897103) (lf 134700912672800) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3288473609) (lf 85767544340487) (lf 7674737351848366751806) (lf 3288473609)) (node (lf 16040452263) (lf 810733703289798684) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298454544) (lf 8456339514) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798679) (lf 7453367386077380771848) (lf 7986798679) (lf 7986798679))) (node (node (lf 963870385950048390) (lf 9060728890) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11437512780695877238806) (lf 9150666010240467468316) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120410617757850) (lf 1035937872303718472) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211535) (lf 720657311219318804) (lf 3211535) (lf 3211535))) (node (node (lf 87046201075363972919820304) (lf 1080989263955099748) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033730115) (lf 8043600170231632674868) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339044) (lf 1035945568885194836) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3309887) (lf 90170288537626) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548875) (lf 3195211) (lf 909811794104107034) (lf 548875)) (node (lf 11476983971) (lf 1080949679992307736) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 8486403092794760036404) (lf 55531042054213) (lf 55531042054213)) (node (lf 127008828350631) (lf 126452293746772) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 221195) (lf 3383707) (lf 114360618450986) (lf 221195)) (node (lf 783720904639398026) (lf 125351037141016) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12175256455500754599946) (lf 1116992771199696950) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129454063665) (lf 1103503967784779846) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5570207763) (lf 981879282806915079) (lf 5570207763) (lf 5570207763)) (node (lf 12953460909) (lf 864776895999770652) (lf 12953460909) (lf 12953460909)) (node (lf 5839151123) (lf 126452293746746) (lf 5839151123) (lf 5839151123)) (node (lf 2007229) (lf 7674521151578461880332) (lf 2007229) (lf 2007229))) (node (node (lf 981870491076804746) (lf 1080973870792310856) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953559197) (lf 1035922479140782124) (lf 12953559197) (lf 12953559197)) (node (lf 69825364418591) (lf 8855446071655795523656) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326235) (lf 5903651740395191353366) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597579) (lf 3424599) (lf 10738270240) (lf 1597579)) (node (lf 99517413499043) (lf 98961684070424) (lf 99517413499043) (lf 99517413499043)) (node (lf 43435608825923) (lf 1035926877187506228) (lf 43435608825923) (lf 43435608825923)) (node (lf 66528037642341) (lf 8855473106447699329120) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 702640716170477700) (lf 9060319256) (lf 122058542137406) (lf 702640716170477700)) (node (lf 130304007577741) (lf 1117015860944044056) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 1026920779055136822) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 693629116385280008) (lf 974947) (lf 974947))) (node (node (lf 46732801122323) (lf 1116991672695062580) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959840803) (lf 981870486714155036) (lf 3959840803) (lf 3959840803)) (node (lf 14967038163) (lf 1035933474257207360) (lf 14967038163) (lf 14967038163)) (node (lf 3187075) (lf 96766418878476) (lf 3187075) (lf 3187075))) (node (node (lf 103914386186381) (lf 117656804573268) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823216672799) (lf 963864884029259820) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510223393) (lf 126450682986572) (lf 6510223393) (lf 6510223393)) (node (lf 3244331) (lf 93468555034646) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3424615) (lf 104464611000356) (lf 9463472261)) (node (lf 56628540203047) (lf 105557411708952) (lf 56628540203047) (lf 56628540203047)) (node (lf 118211393151171) (lf 9150666023434607001652) (lf 118211393151171) (lf 118211393151171)) (node (lf 130857723248810) (lf 1103492968507588616) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1433739) (lf 136348502523928) (lf 130855440597066) (lf 1433739)) (node (lf 7449468971) (lf 8412490002516081475612) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 1026930672914726970) (lf 16040845519) (lf 16040845519)) (node (lf 1108019663920054450) (lf 108860778528776) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1237015) (lf 1035927978913873974) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 9150548916650155622428) (lf 99517816152213) (lf 99517816152213)) (node (lf 16644751560) (lf 8855446067257749012544) (lf 16644751560) (lf 16644751560)) (node (lf 3211529) (lf 8781559983183671934988) (lf 3211529) (lf 3211529))) (node (node (lf 6375596059) (lf 1008923973335646294) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 8855446056262632734764) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876195) (lf 123153758814284) (lf 1876195) (lf 1876195)) (node (lf 3522869) (lf 7674728322658879438870) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1237127) (lf 3391859) (lf 122056931524646) (lf 1237127)) (node (lf 11879620745) (lf 109956800512024) (lf 11879620745) (lf 11879620745)) (node (lf 44535120437257) (lf 7896071254737473241142) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291535) (lf 16443113520) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436219409) (lf 963856091224653852) (lf 936853183077679166) (lf 5436219409)) (node (lf 62125695688749) (lf 819740899189112860) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353743) (lf 126450682986554) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130775) (lf 8191246156226359771144) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143619768329) (lf 105558753935367) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642742935) (lf 810742496027377708) (lf 105015642742935) (lf 105015642742935)) (node (lf 745549) (lf 963880277192114248) (lf 745549) (lf 745549)) (node (lf 3326223) (lf 93468420816916) (lf 3326223) (lf 3326223))) (node (node (lf 123708011454621) (lf 1117019160485757030) (lf 123708011454621) (lf 123708011454621)) (node (lf 13356277955) (lf 900818886352912436) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260036) (lf 1026940568519524436) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440961) (lf 7453250302382673575962) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 91270202834976) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 94563100622872) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 98961684267060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720846534) (lf 8412697199984778100822) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1269899) (lf 3506559) (lf 855777394668585002) (lf 1269899)) (node (lf 24741897609229) (lf 8456405016) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504387) (lf 1026920777310175286) (lf 14698504387) (lf 14698504387)) (node (lf 132507192107185) (lf 134706147213416) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10403094675) (lf 94566456066055) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607917) (lf 9150449837458353291292) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 900825483691229248) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563640414) (lf 7010456379322219577356) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143888236557) (lf 9060384844) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 864785691555921964) (lf 1564735) (lf 1564735)) (node (lf 123710025195735) (lf 9150611991234194735176) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277089) (lf 7453178242589612261398) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7158066364012550996100) (lf 3244383) (lf 7453376406470775062560) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 1080962874132037656) (lf 11611185285) (lf 11611185285)) (node (lf 56630151012419) (lf 8412679166894570913844) (lf 56630151012419) (lf 56630151012419)) (node (lf 13282160193960349040712) (lf 9150621013826612281444) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 139275) (lf 5637341195) (lf 114362363281476) (lf 139275)) (node (lf 8707709976289488486564) (lf 1117018059967332376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989319) (lf 1116992771602710582) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 7305631303900850290696) (lf 679987) (lf 679987))) (node (node (lf 46730922074117) (lf 900819990092513334) (lf 46730922074117) (lf 46730922074117)) (node (lf 12148170899) (lf 1080949679992700956) (lf 12148170899) (lf 12148170899)) (node (lf 16577716439) (lf 963875879145603136) (lf 16577716439) (lf 16577716439)) (node (lf 3252619) (lf 108861046964236) (lf 3252619) (lf 3252619))) (node (node (lf 103914386137229) (lf 123154362794068) (lf 103914386137229) (lf 103914386137229)) (node (lf 105565935550638) (lf 1080958476085723180) (lf 105565935550638) (lf 105565935550638)) (node (lf 141302345490641) (lf 1035945568885194828) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440941) (lf 104463671476246) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10000375941) (lf 3228009) (lf 855774096133701668) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 119852807700504) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486430125394151096454) (lf 100060658876470) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974509) (lf 16442884116) (lf 1974509) (lf 1974509))) (node (node (lf 1695919) (lf 810733703893778460) (lf 14899019870) (lf 1695919)) (node (lf 11879702699) (lf 7379508363183486566428) (lf 11879702699) (lf 11879702699)) (node (lf 62127843434569) (lf 109959619084346) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 9127657480) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 100064618856502) (lf 47832447000599) (lf 47832447000599)) (node (lf 1098977826827436180) (lf 8486511165991677591580) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232909840411) (lf 9150620994035402981440) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 6272586620770541846548) (lf 3326217) (lf 3326217))) (node (node (lf 1318945) (lf 1117010364392734806) (lf 1318945) (lf 1318945)) (node (lf 869299194305052832) (lf 1035922480751755308) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15504007363) (lf 125352782102604) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 7674755344256643710998) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40133852209157) (lf 3252619) (lf 7453340380972290916390) (lf 40133852209157)) (node (lf 11141415048) (lf 1080973869248479256) (lf 11141415048) (lf 11141415048)) (node (lf 13490512069) (lf 9150449851752004452406) (lf 13490512069) (lf 13490512069)) (node (lf 16175194343) (lf 16443228222) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940557) (lf 1116978478823964700) (lf 909834883848290372) (lf 14026940557)) (node (lf 62125695672337) (lf 8412535038512355262492) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353681) (lf 1026938369496236090) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577650871) (lf 909801898499457032) (lf 16577650871) (lf 16577650871))) (node (node (lf 1261025489527685128) (lf 963875882433953856) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1107989974220161174) (lf 7084369473998944649260) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 794653) (lf 1035937872303784008) (lf 794653) (lf 794653)) (node (lf 3211543) (lf 107762072190996) (lf 3211543) (lf 3211543))) (node (node (lf 123158188531868) (lf 136348771008632) (lf 123158188531868) (lf 123158188531868)) (node (lf 13624729795) (lf 1026919677798334516) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820014244) (lf 119855223881812) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3457347) (lf 114359544709146) (lf 3457347) (lf 3457347)))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 7453367395972985421850) (lf 90117)) (node (lf 2885984291) (lf 900805692213133336) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 8043645206227906461748) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808365639) (lf 123153758814292) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 9740205143286557491204) (lf 3473785) (lf 8781650069469870669862) (lf 9740205143286557491204)) (node (lf 32438613270563) (lf 125351037075480) (lf 32438613270563) (lf 32438613270563)) (node (lf 14027399365) (lf 8855337975369133785142) (lf 14027399365) (lf 14027399365)) (node (lf 16040911055) (lf 16443490398) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027071633) (lf 94563100622855) (lf 8781587036667273412678) (lf 14027071633)) (node (lf 11216124835161333678096) (lf 85767007715356) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8855446076609906933904) (lf 1080983764853276730) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 25233924214) (lf 6272559594774731063308) (lf 25233924214) (lf 25233924214))) (node (node (lf 85231410240267290920763402) (lf 109960491597896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 32439015923739) (lf 8855256905078282829868) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034775) (lf 8486466154184659615816) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424537) (lf 9932963860) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597573) (lf 3375445) (lf 7453277327278972731424) (lf 1597573)) (node (lf 55528894275589) (lf 1080958476085461016) (lf 55528894275589) (lf 55528894275589)) (node (lf 125357748953282) (lf 1080962874132234292) (lf 125357748953282) (lf 125357748953282)) (node (lf 9076870067985174806694) (lf 8855473100950141190230) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 80999653353768227677749252) (lf 85771235328024) (lf 11812012080) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 1117010363385823256) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167996941) (lf 963870384271835190) (lf 5167996941) (lf 5167996941)) (node (lf 141303419117745) (lf 82472499068936) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14161207443) (lf 98961147199499) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827497320592) (lf 8265042150715703230492) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5704818709) (lf 8412616123096857378880) (lf 5704818709) (lf 5704818709)) (node (lf 17249018081) (lf 90169349013516) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830101) (lf 119856096297036) (lf 2214830101) (lf 2214830101)) (node (lf 35738356211743) (lf 900814488574951468) (lf 35738356211743) (lf 35738356211743)) (node (lf 123160269373654) (lf 9150666034429723279432) (lf 123160269373654) (lf 123160269373654)) (node (lf 3211559) (lf 7010483406417541988374) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3375461) (lf 8781559994178788212768) (lf 4630585349)) (node (lf 99517413499013) (lf 900819985864507416) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 8855446060660679245876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960171) (lf 9150666050922397696102) (lf 16040960171) (lf 16040960171))) (node (node (lf 385055) (lf 125351036649479) (lf 114362497499206) (lf 385055)) (node (lf 1433647) (lf 131949851967512) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 1026926274868150330) (lf 14966989007) (lf 14966989007)) (node (lf 2007219) (lf 7453223270889304653832) (lf 2007219) (lf 2007219))) (node (node (lf 99516339626117) (lf 100061195714571) (lf 99516339626117) (lf 99516339626117)) (node (lf 29140480991253) (lf 1008892084881096732) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101255881) (lf 1080969471202066496) (lf 15101255881) (lf 15101255881)) (node (lf 3350935) (lf 7231979437793722482700) (lf 3350935) (lf 3350935))) (node (node (lf 846764701413179532) (lf 131948912214023) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1581121) (lf 1026915279752036396) (lf 1581121) (lf 1581121)) (node (lf 141302345375905) (lf 1080983764853276748) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260721) (lf 122055857782806) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221798021) (lf 3342703) (lf 96768163708966) (lf 13221798021)) (node (lf 15503581351) (lf 105558753935384) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453701) (lf 1035927976698921014) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 1103490770423824406) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 900805696709787676) (lf 7674728344649111994430) (lf 3288473613)) (node (lf 12819226795) (lf 8486313007608072929308) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 126450682921018) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800679) (lf 7674701293364533772296) (lf 8523800679) (lf 8523800679))) (node (node (lf 118209782145171) (lf 123154631229498) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437260579116744491030) (lf 1026906485403975708) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122060489244874) (lf 981894675969966152) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293453) (lf 87970862596116) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293657) (lf 1035951068658057312) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027620096835744) (lf 7379517383576880857140) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 57731139264549) (lf 131949851967564) (lf 57731139264549) (lf 57731139264549)) (node (lf 3211583) (lf 7010483408616565243930) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548871) (lf 3293511) (lf 891797395594592282) (lf 548871)) (node (lf 11476967587) (lf 1008892084880637976) (lf 11476967587) (lf 11476967587)) (node (lf 55530505150531) (lf 8043681235024925491252) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214755541699262988326) (lf 125352782102612) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 13490069641) (lf 3219847) (lf 104465013653546) (lf 13490069641)) (node (lf 10994520702000933650442) (lf 8456339480) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 936859236700815496) (lf 981884780365316150) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856913489) (lf 1103496271069052996) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1543675923) (lf 94563637493771) (lf 8781587038866296668234) (lf 1543675923)) (node (lf 12953460911) (lf 85770363158556) (lf 12953460911) (lf 12953460911)) (node (lf 5704933443) (lf 1080989262411497530) (lf 5704933443) (lf 5704933443)) (node (lf 2105581) (lf 5682272791614206427148) (lf 2105581) (lf 2105581))) (node (node (lf 120407060603027) (lf 1008916276754251848) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414162721943142426) (lf 94563100737580) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690001951) (lf 8486484168583169130568) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244315) (lf 882786897804951572) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597575) (lf 3539285) (lf 111061412429856) (lf 1597575)) (node (lf 11611185315) (lf 98959939239960) (lf 11611185315) (lf 11611185315)) (node (lf 125357547602052) (lf 981883680853753908) (lf 125357547602052) (lf 125357547602052)) (node (lf 66528037642343) (lf 8486529214475047567450) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95118293082253) (lf 100064618266648) (lf 108864402407486) (lf 95118293082253)) (node (lf 130303739125901) (lf 119855223881752) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 1008906380545622070) (lf 1695823) (lf 1695823)) (node (lf 9445818464107209818288) (lf 7231817306008113594376) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1220629) (lf 98961684070411) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 9150485866255372320796) (lf 3557187619) (lf 3557187619)) (node (lf 12618104422856248672326) (lf 981890277923455040) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248821441) (lf 7453232280287582666764) (lf 17248821441) (lf 17248821441))) (node (node (lf 88521223397517) (lf 136348502523980) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576148527) (lf 8855337969871575646252) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 119852807913548) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 7453223278585886048278) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3506533) (lf 765702103586127908) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 1026920777309929496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118211393167559) (lf 8855473082258443518004) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040878251) (lf 16442785800) (lf 16040878251) (lf 16040878251))) (node (node (lf 1187975) (lf 126453166161944) (lf 114362765934666) (lf 1187975)) (node (lf 7449485359) (lf 7379472334386467536924) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 109956263641146) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 7453250292487068925960) (lf 1859795) (lf 1859795))) (node (node (lf 98966046916740) (lf 1008906381149601846) (lf 98966046916740) (lf 98966046916740)) (node (lf 169328347742228) (lf 1116978477548601372) (lf 169328347742228) (lf 169328347742228)) (node (lf 136354475983048) (lf 8412697187890150195264) (lf 136354475983048) (lf 136354475983048)) (node (lf 3547567) (lf 7453376395475658784780) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 136348770959444) (lf 6375612447) (lf 6375612447)) (node (lf 175926222913568) (lf 8043744281021662281772) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806339) (lf 1035951066443415628) (lf 6778806339) (lf 6778806339)) (node (lf 3391797) (lf 7453340372176197894166) (lf 3391797) (lf 3391797)))) (node (node (node (lf 319495) (lf 3457393) (lf 108862791794726) (lf 319495)) (node (lf 11879637157) (lf 1080969471201902616) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453641) (lf 7379562420672666271798) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856897071) (lf 16443015204) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5435957257) (lf 85770967351324) (lf 891817186803892286) (lf 5435957257)) (node (lf 16040583343) (lf 819740897981153308) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461164236816) (lf 119852807913530) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7986798647) (lf 8191237149027105013768) (lf 7986798647) (lf 7986798647))) (node (node (lf 117659959222406) (lf 900825487650652224) (lf 117659959222406) (lf 117659959222406)) (node (lf 11437512784544503480342) (lf 1116978477951549468) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 999919527894007962) (lf 1080973869248512072) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244303) (lf 90169885884436) (lf 3244303) (lf 3244303))) (node (node (lf 87046201075363972919787536) (lf 1117018060974129252) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5570601027) (lf 8412535051706494795828) (lf 5570601027) (lf 5570601027)) (node (lf 1603336999258325028) (lf 1080981565829988436) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3350935) (lf 7453223280784909303834) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3244363) (lf 936833391868379162) (lf 286739)) (node (lf 12013887651) (lf 1116978477548142616) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 8855337974269622157364) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 1117024657037197396) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 352267) (lf 3408255) (lf 11409358890) (lf 352267)) (node (lf 1417261) (lf 126450682986520) (lf 1417261) (lf 1417261)) (node (lf 120410416439491) (lf 100064014467126) (lf 120410416439491) (lf 120410416439491)) (node (lf 1657386792662138960) (lf 134703462809670) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1812127763) (lf 1080958476085460999) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 7896071240443822080028) (lf 11879686289) (lf 11879686289)) (node (lf 6107586627) (lf 1117024657037197370) (lf 6107586627) (lf 6107586627)) (node (lf 1941693) (lf 6125012663782550487052) (lf 1941693) (lf 1941693))) (node (node (lf 119857170497674) (lf 1117002667811340360) (lf 119857170497674) (lf 119857170497674)) (node (lf 12685058221) (lf 1080958476085575724) (lf 12685058221) (lf 12685058221)) (node (lf 105784551419033653416149022) (lf 1008916276150272072) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178785) (lf 6125012669280108625942) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335443) (lf 3490135) (lf 130852622024736) (lf 1335443)) (node (lf 125905692565667) (lf 963869282075574296) (lf 125905692565667) (lf 125905692565667)) (node (lf 56629748359235) (lf 1080962874132299828) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129454227529) (lf 1035951068054077536) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 774698310208405636) (lf 5100470283) (lf 12751536190) (lf 774698310208405636)) (node (lf 103915460010125) (lf 123153758814232) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 8855473083357955145782) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 6125039683181291503624) (lf 974899) (lf 974899))) (node (node (lf 29139004497941) (lf 1116991672963498036) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959840787) (lf 1008892084881031196) (lf 3959840787) (lf 3959840787)) (node (lf 14430134471) (lf 1080969471202000960) (lf 14430134471) (lf 14430134471)) (node (lf 3195139) (lf 792710507210866700) (lf 3195139) (lf 3195139))) (node (node (lf 88521223348365) (lf 117653516222475) (lf 88521223348365) (lf 88521223348365)) (node (lf 96111964126363120197550110) (lf 1008900880974053420) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321425) (lf 131948912214092) (lf 15101321425) (lf 15101321425)) (node (lf 3260715) (lf 7453250300183650320406) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000343173) (lf 3457383) (lf 111061680865316) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 109955995090968) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023044291) (lf 1080962875072053300) (lf 127008023044291) (lf 127008023044291)) (node (lf 130857723052202) (lf 1103496267042521096) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1695883) (lf 9060728856) (lf 122059750096976) (lf 1695883)) (node (lf 4228243495) (lf 774704906270769180) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 1035937872303685690) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 111059801817096) (lf 2040053) (lf 2040053))) (node (node (lf 30238247673875) (lf 1080963975187660854) (lf 30238247673875) (lf 30238247673875)) (node (lf 103915996881045) (lf 8265123215508996046876) (lf 103915996881045) (lf 103915996881045)) (node (lf 16644833480) (lf 1008911878103760960) (lf 16644833480) (lf 16644833480)) (node (lf 3227913) (lf 5682272796012252938260) (lf 3227913) (lf 3227913))) (node (node (lf 4228112407) (lf 1008923973604081750) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744801) (lf 9150611975841031946284) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789635) (lf 1035953265466703948) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 7453376400973216923670) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 3473779) (lf 11140923430) (lf 1368199)) (node (lf 96768164659336) (lf 981894675969933336) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729259970569) (lf 8412580088802280210486) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438291503) (lf 1103490772168654896) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9731940489) (lf 963856091493089308) (lf 999903577860980798) (lf 9731940489)) (node (lf 62126769446959) (lf 819740899725983772) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353737) (lf 131948912214074) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712130743) (lf 891787499989942280) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619751945) (lf 105562176651328) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505322647) (lf 810742496564248620) (lf 135802505322647) (lf 135802505322647)) (node (lf 745501) (lf 981894675970031688) (lf 745501) (lf 745501)) (node (lf 3195157) (lf 7453250299084138692628) (lf 3195157) (lf 3195157))) (node (node (lf 123708011454609) (lf 126452897923174) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624713411) (lf 98961147248692) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260004) (lf 1035947767908483156) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3473729) (lf 7453277323980437848090) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 7453232291282698944544) (lf 1106053)) (node (lf 55528357404707) (lf 94563637493784) (lf 55528357404707) (lf 55528357404707)) (node (lf 97926681115941660810297348) (lf 981883680853688372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720846502) (lf 8855419057754612645974) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1400971) (lf 3539327) (lf 104465416306736) (lf 1400971)) (node (lf 26941055082509) (lf 981902372551442456) (lf 26941055082509) (lf 26941055082509)) (node (lf 981897982089117834) (lf 1035927976699134006) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 141303419363537) (lf 7453115184498247565320) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12013707411) (lf 819754097288069172) (lf 12013707411) (lf 12013707411)) (node (lf 12953460881) (lf 864776898818342940) (lf 12953460881) (lf 12953460881)) (node (lf 14698569923) (lf 900825484228100160) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640382) (lf 7453178237092054122508) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 15944730714125) (lf 5637767179) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 864785692092792876) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195727) (lf 1026930674659786824) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326241) (lf 7674539171474529533974) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1089541) (lf 3277151) (lf 891800694129475616) (lf 1089541)) (node (lf 15369347237) (lf 1116991671687872536) (lf 15369347237) (lf 15369347237)) (node (lf 98530627489893313900199942) (lf 8855401024664405458996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196222757368004680) (lf 1035953267077333092) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 253969) (lf 9328820248) (lf 122058944790596) (lf 253969)) (node (lf 8707655931444491223180) (lf 125352782102552) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731143) (lf 900825483422728250) (lf 7449731143) (lf 7449731143)) (node (lf 1666396739890462770) (lf 7453205256490795139080) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46732801155093) (lf 100064618446902) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388643) (lf 1116978477548535836) (lf 12282388643) (lf 12282388643)) (node (lf 14967038103) (lf 981890277923520576) (lf 14967038103) (lf 14967038103)) (node (lf 3260675) (lf 111060070252556) (lf 3260675) (lf 3260675))) (node (node (lf 720662262378037388) (lf 123154631229524) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12886466742) (lf 1116987273641558060) (lf 12886466742) (lf 12886466742)) (node (lf 123710025113761) (lf 1117010363385823308) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522861) (lf 107762206408726) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 7453367401470543560740) (lf 11074117765)) (node (lf 11745419427) (lf 125351036928024) (lf 11745419427) (lf 11745419427)) (node (lf 8486466154191170060422) (lf 100061195747382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941733) (lf 1103490770289606676) (lf 1941733) (lf 1941733))) (node (node (lf 927837190414745734) (lf 810733704162213916) (lf 130856782774366) (lf 927837190414745734)) (node (lf 11879702695) (lf 810733699934355484) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192783) (lf 5637767226) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523817079) (lf 130851011411976) (lf 8523817079) (lf 8523817079))) (node (node (lf 47832447049751) (lf 5100748811) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 8855446047466539712540) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245066955) (lf 1035933475868033088) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 84672327663636) (lf 3178765) (lf 3178765))) (node (node (lf 35736342749209) (lf 1008926172627337306) (lf 35736342749209) (lf 35736342749209)) (node (lf 1153027620231151792) (lf 9150666019036560490540) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15504007331) (lf 1080990361923141708) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 8191264178321450680342) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852274697) (lf 3375481) (lf 8191246172719034187814) (lf 40133852274697)) (node (lf 11812520072) (lf 109959619084312) (lf 11812520072) (lf 11812520072)) (node (lf 110514274869385) (lf 900819986133090358) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194319) (lf 16443277380) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805715081) (lf 819749693805658119) (lf 8191291225207982391364) (lf 10805715081)) (node (lf 62126769446929) (lf 9150404801462079504412) (lf 62126769446929) (lf 62126769446929)) (node (lf 1080987069898670280) (lf 1035945568885194810) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1117028512710705334) (lf 8781559980984648679432) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1269787) (lf 1035933474257108999) (lf 1269787) (lf 1269787)) (node (lf 1107986125593821334) (lf 7379517379178834346028) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 696397) (lf 1080973869248577608) (lf 696397) (lf 696397)) (node (lf 3227927) (lf 108861583835156) (lf 3227927) (lf 3227927))) (node (node (lf 1008911880453062800) (lf 774704900767711256) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14161600707) (lf 1080962874132086836) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 1026943867054456916) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 122056126218266) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 7674728324857902694426) (lf 155653)) (node (lf 2886000675) (lf 85767007469592) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 864790092957876276) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 1035953265466703956) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9740205143287027277830) (lf 3506553) (lf 96768432144426) (lf 9740205143287027277830)) (node (lf 90067113590792198824411146) (lf 126450682920984) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455598217) (lf 9150485880549023481910) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911023) (lf 2007144) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 94567060308012) (lf 999907975907491910) (lf 14027202705)) (node (lf 11216124835161333661712) (lf 85767544586268) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1080987069898621072) (lf 1080987063388209210) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 25233924200) (lf 81373255860236) (lf 25233924200) (lf 25233924200))) (node (node (lf 85232590831888008332066826) (lf 963880277192015879) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629418) (lf 819749698637578284) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690034767) (lf 8855401035659521736776) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490073) (lf 130851816718356) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1138823) (lf 3391829) (lf 104464342564896) (lf 1138823)) (node (lf 10773132750418740527108) (lf 1116987273641295896) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 109964384813188) (lf 1116991671688069172) (lf 109964384813188) (lf 109964384813188)) (node (lf 62129454243941) (lf 1035945570495938646) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000833945388945089052676) (lf 94567060045848) (lf 130853695766576) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 117656200593432) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448837) (lf 8412697182392592056374) (lf 5436448837) (lf 5436448837)) (node (lf 1153054011731837136) (lf 7453160220494521352200) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12013756563) (lf 98965375254580) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 8412616103305648078876) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 900825487046672448) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249018049) (lf 7453223273088327909388) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214830093) (lf 123154362794060) (lf 2214830093) (lf 2214830093)) (node (lf 69823350956087) (lf 900814489111822380) (lf 69823350956087) (lf 69823350956087)) (node (lf 123160269373646) (lf 1080973870188331080) (lf 123160269373646) (lf 123160269373646)) (node (lf 3227943) (lf 7453205264187376533526) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3391845) (lf 91270471270436) (lf 1409392645)) (node (lf 125906229502117) (lf 100060658843672) (lf 125906229502117) (lf 125906229502117)) (node (lf 113812943986883) (lf 8486529193584326639668) (lf 113812943986883) (lf 113812943986883)) (node (lf 15906660555) (lf 1080990362862747750) (lf 15906660555) (lf 15906660555))) (node (node (lf 647199) (lf 125353386082328) (lf 122059079008326) (lf 647199)) (node (lf 3288719403) (lf 136347898544152) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 1035933474257109050) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 91268592222216) (lf 2023651) (lf 2023651))) (node (node (lf 810733704834072708) (lf 100064886947894) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 169328347856932) (lf 1026906483659014172) (lf 169328347856932) (lf 169328347856932)) (node (lf 16711950551) (lf 1116998268757901376) (lf 16711950551) (lf 16711950551)) (node (lf 3449251) (lf 7453340366678639755276) (lf 3449251) (lf 3449251))) (node (node (lf 2214846491) (lf 131948912214027) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 1080958476085788716) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564843680) (lf 1117012562409111628) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3309873) (lf 10067181590) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3375473) (lf 7453277330577507614758) (lf 1105927)) (node (lf 15503646887) (lf 1008911876090232856) (lf 15503646887) (lf 15503646887)) (node (lf 57729259987013) (lf 1080963973643714614) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 134700241584150) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 85767007469579) (lf 882809987549134910) (lf 5435957261)) (node (lf 16040452267) (lf 8855247889082935050268) (lf 16040452267) (lf 16040452267)) (node (lf 101553901283135817486237712) (lf 131948912148538) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800663) (lf 855758702970912776) (lf 8523800663) (lf 8523800663))) (node (node (lf 100065692762246) (lf 125351036928011) (lf 100065692762246) (lf 100065692762246)) (node (lf 11437512784544503578662) (lf 8855473069064303984668) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060489244826) (lf 1008916274136842312) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326221) (lf 7010483405318030360596) (lf 3326221) (lf 3326221))) (node (node (lf 87045020344130017658339344) (lf 123154631475296) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1597507) (lf 819754093328646196) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 136347898544204) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244351) (lf 7453205266386399789082) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 7674755346455666966554) (lf 155659)) (node (lf 12013838499) (lf 1026906483658555416) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 8265042163909842763828) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526599) (lf 1080990361923141716) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 900799099506311300) (lf 3416479) (lf 108863060230186) (lf 900799099506311300)) (node (lf 11745468587) (lf 117653516222488) (lf 11745468587) (lf 11745468587)) (node (lf 99739700883462732043010058) (lf 1008906378532192310) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856913457) (lf 134703328591940) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1812111379) (lf 94567328809004) (lf 999913473465630800) (lf 1812111379)) (node (lf 16174686383) (lf 7379562406379015110684) (lf 16174686383) (lf 16174686383)) (node (lf 6107619411) (lf 125352782102586) (lf 6107619411) (lf 6107619411)) (node (lf 2105533) (lf 7231799293808627335180) (lf 2105533) (lf 2105533))) (node (node (lf 85772310036618) (lf 1026930675263766600) (lf 85772310036618) (lf 85772310036618)) (node (lf 12953559221) (lf 94563637608492) (lf 12953559221) (lf 12953559221)) (node (lf 69825364451415) (lf 9150566955237920948296) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 7453376399873705295892) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204363) (lf 3359063) (lf 114359947362336) (lf 1204363)) (node (lf 12148056227) (lf 900818886352863256) (lf 12148056227) (lf 12148056227)) (node (lf 125357748953220) (lf 1008905279020630068) (lf 125357748953220) (lf 125357748953220)) (node (lf 62129454243913) (lf 8855464095949909688410) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 95118293049477) (lf 9328607256) (lf 111063425695806) (lf 95118293049477)) (node (lf 97318390243469) (lf 1035951066443415576) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 8486529194683838267446) (lf 5436465227) (lf 5436465227)) (node (lf 1153054011731607728) (lf 7453178234893030866952) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 15944596496403) (lf 98965375320116) (lf 15944596496403) (lf 15944596496403)) (node (lf 3959873587) (lf 900805695837372444) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672278) (lf 1008911876090331200) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1157561459784024256) (lf 93467883945996) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 86322065875085) (lf 136347495530507) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216705591) (lf 900814491930394668) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338081) (lf 123151745450060) (lf 6510338081) (lf 6510338081)) (node (lf 3162411) (lf 91269531746326) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3539301) (lf 96768029491236) (lf 4630683653)) (node (lf 1368103) (lf 1035927976698888216) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 9150620987438333214772) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040681643) (lf 1103489669972656136) (lf 16040681643) (lf 16040681643))) (node (node (lf 1433745) (lf 131950455947288) (lf 122059347443786) (lf 1433745)) (node (lf 3154468903) (lf 774704902915325980) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 109956800512058) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 104462731952136) (lf 1859763) (lf 1859763))) (node (node (lf 810733704834072708) (lf 1008906381418037302) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103915996995749) (lf 85770363371548) (lf 103915996995749) (lf 103915996995749)) (node (lf 15034138824) (lf 8486484164185122619456) (lf 15034138824) (lf 15034138824)) (node (lf 3383707) (lf 891789699013197836) (lf 3383707) (lf 3383707))) (node (node (lf 2080595991) (lf 9060728916) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421873) (lf 8412697176895033917484) (lf 106115691421873) (lf 106115691421873)) (node (lf 6913024067) (lf 1080987063388209228) (lf 6913024067) (lf 6913024067)) (node (lf 3424565) (lf 8191210135125922136086) (lf 3424565) (lf 3424565)))) (node (node (node (lf 581639) (lf 3482023) (lf 111061815083046) (lf 581639)) (node (lf 11208532105) (lf 105561572507672) (lf 11208532105) (lf 11208532105)) (node (lf 57729259986953) (lf 864791189114060854) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574799) (lf 16443031590) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288604689) (lf 85767544340491) (lf 7674755366246876266558) (lf 3288604689)) (node (lf 1450033) (lf 7084369465202851627036) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 123151745450042) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986667575) (lf 882780300735184904) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619768341) (lf 900825483422728203) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841255) (lf 810742494819418156) (lf 105015642841255) (lf 105015642841255)) (node (lf 794715) (lf 1117002666804346952) (lf 794715) (lf 794715)) (node (lf 3260687) (lf 91269397528596) (lf 3260687) (lf 3260687))) (node (node (lf 106113677893777) (lf 1117018061242564708) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 8855256909476329340980) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727093284) (lf 1117010363385823316) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3375425) (lf 91269800181786) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3342667) (lf 90170691190816) (lf 548883)) (node (lf 15235113123) (lf 85770362912792) (lf 15235113123) (lf 15235113123)) (node (lf 46734412128261) (lf 9150485879449511854132) (lf 46734412128261) (lf 46734412128261)) (node (lf 135805726941351) (lf 131949851967572) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 614411) (lf 3441023) (lf 130853293113386) (lf 614411)) (node (lf 26941055131685) (lf 131948912214040) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198019) (lf 981884780365381686) (lf 13893198019) (lf 13893198019)) (node (lf 1657386792662138928) (lf 1103512763877933126) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5570256915) (lf 1116987274648551468) (lf 5570256915) (lf 5570256915)) (node (lf 16174686381) (lf 8412580074508629049372) (lf 16174686381) (lf 16174686381)) (node (lf 14698602707) (lf 131949851967546) (lf 14698602707) (lf 14698602707)) (node (lf 140753864851644) (lf 6272586616372495335436) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1286173) (lf 109960223506504) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 94566456180780) (lf 12685058205) (lf 12685058205)) (node (lf 105785658228184424664121374) (lf 8486529204579442917448) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211553) (lf 7010456384819777716246) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597587) (lf 3162463) (lf 7453340377673756033056) (lf 1597587)) (node (lf 125906229436579) (lf 1026919677798285336) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630151028807) (lf 1116991671688134708) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500738633) (lf 1080987064327864416) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 774704907479523466) (lf 9328754712) (lf 108864805060676) (lf 774704907479523466)) (node (lf 130303739076749) (lf 1035953265466703896) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 1035927978309894198) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 87970057289736) (lf 811091) (lf 811091))) (node (node (lf 46731190542357) (lf 100064618299446) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282405043) (lf 1026906483658948636) (lf 12282405043) (lf 12282405043)) (node (lf 14430134423) (lf 1116998268757835840) (lf 14430134423) (lf 14430134423)) (node (lf 3219847) (lf 104463000387596) (lf 3219847) (lf 3219847))) (node (node (lf 103914654638229) (lf 117657073008724) (lf 103914654638229) (lf 103914654638229)) (node (lf 96114251522628260181950494) (lf 1026915279751970860) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17248821471) (lf 136347495596108) (lf 17248821471) (lf 17248821471)) (node (lf 3309867) (lf 8191120063133374562326) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3178857) (lf 7305766427282834440228) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 5100748824) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023109831) (lf 1116991672091082804) (lf 127008023109831) (lf 127008023109831)) (node (lf 129757540335786) (lf 16442818572) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1433735) (lf 9329164312) (lf 13959495760) (lf 1433735)) (node (lf 7449468967) (lf 6715425576528734748700) (lf 7449468967) (lf 7449468967)) (node (lf 53331750412365) (lf 1080973869248479290) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007269) (lf 114358336749576) (lf 2007269) (lf 2007269))) (node (node (lf 47830433718291) (lf 1116992772206690358) (lf 47830433718291) (lf 47830433718291)) (node (lf 1098981675319574692) (lf 9150566931048665137180) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1794139) (lf 8486529200181396406336) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 82473304375316) (lf 3260681) (lf 3260681))) (node (node (lf 6375596055) (lf 1035945568885194759) (lf 6375596055) (lf 6375596055)) (node (lf 106115557105825) (lf 1026915281496997932) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789603) (lf 1080989262411497548) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 8191246163922941165590) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1630343) (lf 3506547) (lf 130853024677926) (lf 1630343)) (node (lf 11812520100) (lf 1026930672914726936) (lf 11812520100) (lf 11812520100)) (node (lf 57729796874249) (lf 8486367065097252634678) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503521126143398363182) (lf 1103496269726875696) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10805715085) (lf 1026906486276390940) (lf 891820485338775620) (lf 10805715085)) (node (lf 35737416605713) (lf 8043600157037493141532) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085524113) (lf 136347495596090) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781975) (lf 7674755336560062316552) (lf 16577781975) (lf 16577781975))) (node (node (lf 1261025489527685140) (lf 105558753935371) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 855784546461073558) (lf 8043591158634331406380) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 794709) (lf 1008916274136907848) (lf 794709) (lf 794709)) (node (lf 3227925) (lf 96766955749396) (lf 3227925) (lf 3227925))) (node (node (lf 105563922071696) (lf 1117024658043895920) (lf 105563922071696) (lf 105563922071696)) (node (lf 14161584323) (lf 98961684119604) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 1080983764853276756) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3522881) (lf 107762474844186) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 7674593220167616217120) (lf 1138821)) (node (lf 55528894275619) (lf 963864884028997656) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681115943860034904068) (lf 1008905279020564532) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1071983720075411622) (lf 8486529212276024311894) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1663115) (lf 100064618266635) (lf 108863462883376) (lf 1663115)) (node (lf 1351106279510458404) (lf 1008923970718318616) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388921925) (lf 1080963973643927606) (lf 44535388921925) (lf 44535388921925)) (node (lf 141303419363505) (lf 81372987424776) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14161191059) (lf 900818886352863239) (lf 14161191059) (lf 14161191059)) (node (lf 16174817457) (lf 900805692481929244) (lf 16174817457) (lf 16174817457)) (node (lf 14698569875) (lf 7896107289032050409536) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563509310) (lf 6272613637970259607564) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1946378261) (lf 9328820300) (lf 1946378261) (lf 1946378261)) (node (lf 35738356244527) (lf 8043645201829859950636) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025162959) (lf 8855473093253559795784) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178789) (lf 8191048005539336503318) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3318163) (lf 7674755349754201849888) (lf 872488965)) (node (lf 12148056197) (lf 98964502642712) (lf 12148056197) (lf 12148056197)) (node (lf 98531217785703672605851654) (lf 8412697181293080428596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860044872) (lf 9150666049822886068324) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 385041) (lf 117656804573208) (lf 13154189380) (lf 385041)) (node (lf 8707709976289488486540) (lf 1080990361923141656) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449862223) (lf 105558217064506) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 8191075019440519381000) (lf 2023669) (lf 2023669))) (node (node (lf 46732801187861) (lf 100060658843659) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 85770363306012) (lf 12282388627) (lf 12282388627)) (node (lf 14430036119) (lf 1008911876090396736) (lf 14430036119) (lf 14430036119)) (node (lf 3293443) (lf 114358605185036) (lf 3293443) (lf 3293443))) (node (node (lf 846764701413228692) (lf 125351037140999) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12886466734) (lf 94566456328236) (lf 12886466734) (lf 12886466734)) (node (lf 17248821457) (lf 1008926169741606988) (lf 17248821457) (lf 17248821457)) (node (lf 3178801) (lf 108861718052886) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3342697) (lf 7453376408669798318116) (lf 13221601413)) (node (lf 12282290339) (lf 131948912001048) (lf 12282290339) (lf 12282290339)) (node (lf 8486466157489772093574) (lf 963870381587251254) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941677) (lf 134700107366420) (lf 1941677) (lf 1941677))) (node (node (lf 1187857) (lf 819740903416971292) (lf 15972810856) (lf 1187857)) (node (lf 12819243183) (lf 810733700471226396) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418185) (lf 119852807847994) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147495) (lf 7231979435594699227144) (lf 8121147495) (lf 8121147495))) (node (node (lf 84022336846697872777953286) (lf 5637619723) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098981675319459988) (lf 8486529180390187106332) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 122610245066907) (lf 1116998269160849472) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 7010456383720266088468) (lf 3195149) (lf 3195149))) (node (node (lf 35736342732825) (lf 1026940568519524359) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027620231151776) (lf 1080958477025542188) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1859779) (lf 1117019159478976588) (lf 1859779) (lf 1859779)) (node (lf 3391803) (lf 6125039693076896153626) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9739988966106397196292) (lf 3408249) (lf 8191264187117543702566) (lf 9739988966106397196292)) (node (lf 11812503688) (lf 5637767192) (lf 11812503688) (lf 11812503688)) (node (lf 14027399367) (lf 900819986669961270) (lf 14027399367) (lf 14027399367)) (node (lf 16175194287) (lf 16443293766) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879456905) (lf 819749699241558060) (lf 999906876395864132) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 819740902544556060) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008921229322158224) (lf 1080981565829988410) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2039929) (lf 8191291192222633558024) (lf 2039929) (lf 2039929))) (node (node (lf 32437673631771) (lf 109960223096904) (lf 32437673631771) (lf 32437673631771)) (node (lf 1107989974220062870) (lf 819749695282135084) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 696349) (lf 1117002666804412488) (lf 696349) (lf 696349)) (node (lf 3277079) (lf 111060607123476) (lf 3277079) (lf 3277079))) (node (node (lf 123158188531856) (lf 819740897712504856) (lf 123158188531856) (lf 123158188531856)) (node (lf 15235342531) (lf 7379562419573154644020) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 1035951066443415636) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195205) (lf 10335617050) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 882790196339834906) (lf 286725)) (node (lf 3422904355) (lf 85767544340504) (lf 3422904355) (lf 3422904355)) (node (lf 42336097181763) (lf 900818886621462580) (lf 42336097181763) (lf 42336097181763)) (node (lf 108203214782563847118798918) (lf 1080989262411497556) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9731907717) (lf 3539321) (lf 7453277332776530870314) (lf 9731907717)) (node (lf 10994466657705893576714) (lf 131948912148504) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13490495625) (lf 900819989488533558) (lf 13490495625) (lf 13490495625)) (node (lf 1080995317645164718) (lf 16443621486) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7674638256168252833928) (lf 94563100622859) (lf 8781650087062056714310) (lf 7674638256168252833928)) (node (lf 11879702701) (lf 981870486714007580) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 123153758814266) (lf 1728595) (lf 1728595)) (node (lf 140754200477940) (lf 7010429357724455305228) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 85232590957989897477251082) (lf 963880280480464968) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414164371814629402) (lf 864785690750566444) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701915) (lf 963880279876485192) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162395) (lf 7453340371076686266388) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204359) (lf 3473749) (lf 107762877497376) (lf 1204359)) (node (lf 10773348923200854310916) (lf 94566456066072) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026930679425286276) (lf 98964502839348) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755045) (lf 1080981566769725526) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017446539126980612) (lf 98965106622488) (lf 7453340386469849055280) (lf 81000834017446539126980612)) (node (lf 103915460059301) (lf 1008926169741606936) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 8855419040162426601526) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153054011731837104) (lf 8191029983444245594120) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14161240211) (lf 98961684070407) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 8486403079600620503068) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 105558754033728) (lf 1761367) (lf 1761367)) (node (lf 17248952545) (lf 738667311682322444) (lf 17248952545) (lf 17248952545))) (node (node (lf 1946329101) (lf 123154631229516) (lf 1946329101) (lf 1946329101)) (node (lf 69823350956079) (lf 8043681230626878980140) (lf 69823350956079) (lf 69823350956079)) (node (lf 123160269340878) (lf 1117002667207360584) (lf 123160269340878) (lf 123160269340878)) (node (lf 3260711) (lf 8191075027137100775446) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3424613) (lf 7010510435711887654948) (lf 2483134469)) (node (lf 125905692565637) (lf 100061195714584) (lf 125905692565637) (lf 125905692565637)) (node (lf 118210990497987) (lf 8855464075059188760628) (lf 118210990497987) (lf 118210990497987)) (node (lf 15906463915) (lf 1117019159881777254) (lf 15906463915) (lf 15906463915))) (node (node (lf 81605370723245044590002182) (lf 125353654517784) (lf 13288407110) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 6641602571436743295004) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 1116998268757737530) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 7453232278088559411208) (lf 2023635) (lf 2023635))) (node (node (lf 85771907383428) (lf 963870384875814966) (lf 85771907383428) (lf 85771907383428)) (node (lf 169328347856916) (lf 1035913683047972892) (lf 169328347856916) (lf 169328347856916)) (node (lf 16711868617) (lf 105561572671552) (lf 16711868617) (lf 16711868617)) (node (lf 3482023) (lf 855760901994168332) (lf 3482023) (lf 3482023))) (node (node (lf 2214846487) (lf 136348502523988) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028272) (lf 1116987273641623596) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859683) (lf 119855223881804) (lf 1859683) (lf 1859683)) (node (lf 3326257) (lf 130851950936086) (lf 3326257) (lf 3326257)))) (node (node (node (lf 73735) (lf 3408241) (lf 104464745218086) (lf 73735)) (node (lf 127005875364007) (lf 1026926274868150296) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 1116992771199549494) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574823) (lf 16442982432) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731785) (lf 85771235721244) (lf 7453376422963449479230) (lf 2214731785)) (node (lf 12819226791) (lf 9150395794262824747036) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298487312) (lf 136347495530554) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523800631) (lf 7305793433487435923464) (lf 8523800631) (lf 8523800631))) (node (node (lf 117657878806662) (lf 136348502523962) (lf 117657878806662) (lf 117657878806662)) (node (lf 11437512784544503578646) (lf 1035913684658733084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489179290) (lf 1026930672914759752) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162383) (lf 7453205263087864905748) (lf 3162383) (lf 3162383))) (node (node (lf 87046200935750735069642768) (lf 1035953267681312868) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4765294659) (lf 819754093865517108) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727339076) (lf 1026938369496236116) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3277119) (lf 720660609754202138) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286731) (lf 3162443) (lf 8191264180520473935898) (lf 286731)) (node (lf 15235063971) (lf 1035913683047514136) (lf 15235063971) (lf 15235063971)) (node (lf 55530505183301) (lf 8412616116499787612212) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526567) (lf 1117019159478976596) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 106507) (lf 3359103) (lf 111062083518506) (lf 106507)) (node (lf 11611234467) (lf 119852807913496) (lf 11611234467) (lf 11611234467)) (node (lf 12175202411205714526218) (lf 1080963973643862070) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129856716849) (lf 1103496271203270726) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3422724115) (lf 963864887317676076) (lf 1071978764487688286) (lf 3422724115)) (node (lf 132504104607919) (lf 864776895462899740) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839151171) (lf 1117019159478976570) (lf 5839151171) (lf 5839151171)) (node (lf 2007277) (lf 7453160222693544607756) (lf 2007277) (lf 2007277))) (node (node (lf 119857237680266) (lf 1035937874518523976) (lf 119857237680266) (lf 119857237680266)) (node (lf 12953559213) (lf 981879282807029804) (lf 12953559213) (lf 12953559213)) (node (lf 69825364418639) (lf 981894678385999944) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293467) (lf 8781559987581718446100) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335435) (lf 3408215) (lf 122056528871456) (lf 1335435)) (node (lf 15369281699) (lf 98961147199512) (lf 15369281699) (lf 15369281699)) (node (lf 1630279) (lf 1026919677798547508) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 9150612001129799385178) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 6346382602072256233604) (lf 109960223064088) (lf 114361960628286) (lf 6346382602072256233604)) (node (lf 103915728511117) (lf 1080987063388209176) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465223) (lf 8855464076158700388406) (lf 5436465223) (lf 5436465223)) (node (lf 1153054011597390000) (lf 7674539163777948139528) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 29138736029715) (lf 963869285364187188) (lf 29138736029715) (lf 29138736029715)) (node (lf 3691405347) (lf 85767544733724) (lf 3691405347) (lf 3691405347)) (node (lf 12618104419007622332438) (lf 1026926274868248640) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162371) (lf 765688909446594572) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186389) (lf 136348770959436) (lf 103914386186389) (lf 103914386186389)) (node (lf 69823216672815) (lf 94563637755948) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332689952801) (lf 125351037141068) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 7453232285785140805654) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3359079) (lf 792723701350400036) (lf 4630814725)) (node (lf 56628540137507) (lf 100064014286872) (lf 56628540137507) (lf 56628540137507)) (node (lf 127008023060679) (lf 1035926878798266420) (lf 127008023060679) (lf 127008023060679)) (node (lf 130857723248842) (lf 1103490769484300296) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1695889) (lf 131950724382744) (lf 13556842570) (lf 1695889)) (node (lf 4228243499) (lf 774704903452196892) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 1008916274136809530) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 107761266884616) (lf 1728691) (lf 1728691))) (node (node (lf 98966516703364) (lf 1026920779659116598) (lf 98966516703364) (lf 98966516703364)) (node (lf 103915996995733) (lf 8855401011470265925660) (lf 103915996995733) (lf 103915996995733)) (node (lf 16644833494) (lf 8855419045659984740416) (lf 16644833494) (lf 16644833494)) (node (lf 3178761) (lf 7674755338759085572108) (lf 3178761) (lf 3178761))) (node (node (lf 4228112411) (lf 981902375839809622) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421857) (lf 8486484153190006341676) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504023779) (lf 1117015860944044108) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 855766399552307222) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1122439) (lf 3359091) (lf 114360350015526) (lf 1122439)) (node (lf 11879637129) (lf 109956263641112) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874309) (lf 864791189650931766) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826572574767) (lf 16443064362) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5436088337) (lf 85771235786780) (lf 909831585313407038) (lf 5436088337)) (node (lf 35737416622125) (lf 7379517370382741323804) (lf 35737416622125) (lf 35737416622125)) (node (lf 132505178595529) (lf 125351037141050) (lf 132505178595529) (lf 132505178595529)) (node (lf 16712130791) (lf 7453376393276635529224) (lf 16712130791) (lf 16712130791))) (node (node (lf 13745439023113) (lf 105562176585792) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642841239) (lf 7379508371979579588652) (lf 105015642841239) (lf 105015642841239)) (node (lf 745557) (lf 109959619117128) (lf 745557) (lf 745557)) (node (lf 3293455) (lf 7453232284685629177876) (lf 3293455) (lf 3293455))) (node (node (lf 123705863938193) (lf 1080990363466727526) (lf 123705863938193) (lf 123705863938193)) (node (lf 97322144410151951708749891) (lf 819754096684089396) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 125909316706469) (lf 1008926169741606996) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408193) (lf 7453232287984164061210) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 7453223284083444187168) (lf 548899)) (node (lf 8338730055520019054755) (lf 810742494416699416) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926090784102505085681668) (lf 900818889976905780) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 136347898544212) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155211) (lf 3473791) (lf 7453340383171314171946) (lf 1155211)) (node (lf 26941055131661) (lf 136347495596056) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698537163) (lf 1008906378532257846) (lf 14698537163) (lf 14698537163)) (node (lf 1657386792259289136) (lf 134704133898320) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10134659219) (lf 1116987274916986924) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 8486367050803601473564) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134467) (lf 136347898544186) (lf 14430134467) (lf 14430134467)) (node (lf 69826438225983) (lf 84671790792716) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888236565) (lf 5637767175) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684992669) (lf 7379562415175108132908) (lf 12684992669) (lf 12684992669)) (node (lf 105785658228184424395685918) (lf 8855464086054305038408) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244321) (lf 7231817313704694988822) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597603) (lf 3211615) (lf 855771897110446112) (lf 1597603)) (node (lf 12148121765) (lf 1035926877187244056) (lf 12148121765) (lf 12148121765)) (node (lf 56630687899719) (lf 98964502904884) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642313) (lf 8855473108646722584676) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 774704907278172292) (lf 9060384792) (lf 111063828348996) (lf 774704907278172292)) (node (lf 6936768500368374268044) (lf 1080989262411497496) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989323) (lf 1080963974583681078) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 7010483398720960593928) (lf 811059) (lf 811059))) (node (node (lf 29138736029701) (lf 864791193073483830) (lf 29138736029701) (lf 29138736029701)) (node (lf 12148170915) (lf 1035913683047907356) (lf 12148170915) (lf 12148170915)) (node (lf 14967038151) (lf 105561572606016) (lf 14967038151) (lf 14967038151)) (node (lf 3227907) (lf 107761535320076) (lf 3227907) (lf 3227907))) (node (node (lf 103914654638221) (lf 119856096297044) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691372719) (lf 1035922479140929580) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321377) (lf 8456405068) (lf 15101321377) (lf 15101321377)) (node (lf 3391789) (lf 7453277321781414592534) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 7453340379872779288612) (lf 13221568645)) (node (lf 10847144912193109417990) (lf 5637619736) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7896134315035445444742) (lf 900819985864540214) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130857051963562) (lf 1103490769752735756) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695879) (lf 774704907143184412) (lf 130855843250256) (lf 1695879)) (node (lf 7449600047) (lf 810733698726395932) (lf 7449600047) (lf 7449600047)) (node (lf 62127843434573) (lf 1117002666804314170) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007221) (lf 122054918258696) (lf 2007221) (lf 2007221))) (node (node (lf 30238650343447) (lf 1116992772475125814) (lf 30238650343447) (lf 30238650343447)) (node (lf 1098981675319574676) (lf 8412724189696705167388) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6376087579) (lf 1026926276613275712) (lf 6376087579) (lf 6376087579)) (node (lf 3293449) (lf 6125012668180596998164) (lf 3293449) (lf 3293449))) (node (node (lf 6375858207) (lf 1035945571099918422) (lf 6375858207) (lf 6375858207)) (node (lf 141300197630113) (lf 9150620983040286703660) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892579) (lf 1117018059967332428) (lf 1892579) (lf 1892579)) (node (lf 3424567) (lf 891795196571336726) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3539315) (lf 7231979452087373643814) (lf 1122313)) (node (lf 96768164659336) (lf 1035937872303685656) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912455614661) (lf 8855301946572114755638) (lf 114912455614661) (lf 114912455614661)) (node (lf 110621361578709332299202606) (lf 134701986414640) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879456909) (lf 1116978478555529244) (lf 7674755369545411149892) (lf 11879456909)) (node (lf 62126769446957) (lf 8264961085922410414108) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178546321) (lf 8456405050) (lf 132505178546321) (lf 132505178546321)) (node (lf 16577781943) (lf 8191264170624869285896) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261021641035644936) (lf 105562445086784) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1107989974220161190) (lf 819749694074175532) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 794701) (lf 1026930672914825288) (lf 794701) (lf 794701)) (node (lf 3162391) (lf 104463537258516) (lf 3162391) (lf 3162391))) (node (node (lf 123156108116112) (lf 136348502573176) (lf 123156108116112) (lf 123156108116112)) (node (lf 15235326147) (lf 981883680853540916) (lf 15235326147) (lf 15235326147)) (node (lf 9003074083391570215076) (lf 1117012562409111636) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 111061009776666) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 93469226123296) (lf 1204357)) (node (lf 55528894341157) (lf 1026915279751708696) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571876035) (lf 1026919677798481972) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108012517094375590) (lf 8855464093750886432854) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1155085) (lf 9060384779) (lf 111062486171696) (lf 1155085)) (node (lf 1351104630041640972) (lf 1026938369496236056) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388921869) (lf 1116992771199762486) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507191877809) (lf 7453151213295266594824) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403111059) (lf 900818890580885556) (lf 10403111059) (lf 10403111059)) (node (lf 16174686353) (lf 900805693018800156) (lf 16174686353) (lf 16174686353)) (node (lf 5704933445) (lf 8043681241621995257920) (lf 5704933445) (lf 5704933445)) (node (lf 1720444884026638398) (lf 7010483400919983849484) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1946378253) (lf 117656804573260) (lf 1946378253) (lf 1946378253)) (node (lf 35738356244511) (lf 8855301941074556616748) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245099727) (lf 9150620998433449492552) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227941) (lf 6125039690877872898070) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3342687) (lf 8191264183819008819232) (lf 1409359877)) (node (lf 15369412773) (lf 100059450884120) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821732469624815622) (lf 8486484157588052852788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960227) (lf 1080989263351119972) (lf 16040960227) (lf 16040960227))) (node (node (lf 647185) (lf 119856096296984) (lf 130855037943876) (lf 647185)) (node (lf 8707709974640019669132) (lf 1117019159478976536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448523) (lf 105558753935418) (lf 14027448523) (lf 14027448523)) (node (lf 2007267) (lf 720650714149552136) (lf 2007267) (lf 2007267))) (node (node (lf 83418980732527781374738436) (lf 100064886882358) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 819754100241744018) (lf 963856087936303132) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122609976533143) (lf 1026926274868314176) (lf 122609976533143) (lf 122609976533143)) (node (lf 3318163) (lf 9396092940) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413228684) (lf 125351037141003) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 105565935550638) (lf 981879282807242796) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101206689) (lf 1026940568519524428) (lf 15101206689) (lf 15101206689)) (node (lf 3211569) (lf 111060741341206) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 93469628776486) (lf 11074183301)) (node (lf 15503515811) (lf 136347495383064) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489704943750) (lf 981884780365168694) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177957) (lf 1103478675795738646) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140957193) (lf 85771235573788) (lf 7305793463174249873470) (lf 1140957193)) (node (lf 16040468655) (lf 7896017197248293535772) (lf 16040468655) (lf 16040468655)) (node (lf 62127843418129) (lf 123151745384506) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147479) (lf 7305766411889671651336) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517438318590189256710) (lf 9328820282) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 8855464061865049227292) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 109956800544840) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 7453178241490100633620) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293661) (lf 1080983764853276679) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595480224) (lf 1116987274044571692) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1859747) (lf 126452293746764) (lf 1859747) (lf 1859747)) (node (lf 3440955) (lf 6272613645666841002010) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760533807327459983364) (lf 3424633) (lf 8191291208715307974694) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 119852807847960) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 8412616117599299239990) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192058063) (lf 16443326538) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14026940553) (lf 819749699509993516) (lf 7674755370644922777670) (lf 14026940553)) (node (lf 11216124826914795126800) (lf 864776894657544220) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080978823360086160) (lf 117656200593466) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 206716307161192) (lf 999873891047030792) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 50031738724379) (lf 109960491532360) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 819749695819005996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 630813) (lf 109959619182664) (lf 630813) (lf 630813)) (node (lf 3293463) (lf 114359142055956) (lf 3293463) (lf 3293463))) (node (node (lf 1335331) (lf 85765799510040) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 864790089602433076) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 1080987063388209236) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227973) (lf 7453340374375221149722) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p36559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a4e29b861ea5230a2c0098182a51f0d7c1e0528d807a029a945d2110f614a1e256806707da4a1a944c067250f11ac21e5285902e13923b8c771018d4a0e063876711121d3c040528180ce05c40af527f830615cc0c4527d8b5e495a93dd211103549e63b380c6a35346a412a4871911a21c435d527787e21092935c06724d549d61c083b2a4e748443e052718b5613f2937c0e7010b019c042526d80b202c2935c04100f949a60b880e7058e1dfa8e9c06723a5499e033804308e601fa8f1c3c5060546e62d784e88eff019c3bf883d0f52094c009800723711dfe03387570efe478a8ecd1d904ad1f9e42f87e6a4cb0b741e0526382260734049838106c2060c92691dd0f15470600c80c723821cca930c83d0f69497e08b925d80e214ec0b347e9839e02443f447ff90f21ffa406c7eb10191fa61d981830fd2496e41e878ea3e747cc06352598ed2031a8e1c381018e470c0c15133818e44cc2715257818e13a4899d1330ecd495616f86a4a4a7484c0f2525180ce037c051807f249f48443af524d82260572142c3810509492e16e83bca493024c142524787420f1a922c8930fbb22343ee5243a3ba1e5a920c85f0f6548fe41087eb0ec948f63da883d0ec5480604b80f7055a480291dc87f0fe11cfe39f88208e931d2441452398db61c0243fc88110fd1dbe3b780c6a46f20cc4208898904b2234412523582da0d1a919c329068d457e3d6915f05f947f610291fd234d461e13283768fb70f1c8c387daa463464c1a2522f8dca162438e522d86520d12914c6db245148ae1a292298fa21fdc4438702a44f189c8915225865a0eb41c351a181ea4682447c891111e4662911c4c501b5488626885a48f4f03cc8eb425980d61db43d380c70ce2096290fc287243b031c8e087aea43722243d6521982e201f290bc3c30605485643c87a4a4271e5c908c8790ea5481e0359206a41f22443ed520d85c60ef2905d1930e0147863d791e105fd48260299154a40f00fc03e475d91161d723dec7bd05fd02ce04b80b2a40b446c421520381f2480602d80aea3ff024c035820523da47f614387a323f7222c3d751d9a3b21e928fcc1f107c547de04b805b016703e405951f580d647b28f9c76711121d6a8ebc09700a202ba3d0c05100a607023a1c80d0e7f031c3a187708e631e843d487310e7e1d3c40591d68ed71dac06351d7a3ae0202403c879100d47c63d4883d101547be26485a8a3db081412a51eb850e47a614980b2a3cf040c8f2c5bf03f9478e03e800502b9478644587bea3bf027425f80daa3bb21e43bd51db8ef6476643c876a8f8b1cfc3e251d7801210f28eac0970165468604b81b323411dde44487768e6b01a439a51d380fa468e06391a30e9d474642f878ca39f11dc21351cd812e02c28dbd1b70f41472e0e6815ca39322243d051c791161e22401c889100547160c280c723871e248e0c88b0ed146fe16e83d1077946f63c981e68e73079406391a30f25063e04c818e8e6b044c06387670ed21dac39887350e721e4c3c4877b03ce06142c1815ea377045c0b2477d8efa217c3d351b982ba01f43bb91b791121d3a8dac7952367222c3b951b180a2452a8d7c09700a202ca8d6c73f0f5146ae0f885c4a3531ea4063873f0edd064e04c8192a34f08141294193823e064a8d2c2fd0f7b031c3de91a391121d9a8d0c059015d21ae06683c08e8f1d1c435511da23a1bfa8cfc23f22c9467604c8192a2431b6c89047d985d60ef23a5c74b0fb145f68be87da8e931d24442519ba30a1d363a6888ea3331b6c38e5177a2ee1f6a8cbc329232b1c0c1a3919390fa1f2e44687caa31f1b5c8c7474590fe1d148c8c7f1078d1d363a6887b0e05463e19a8356a31b1b4c3908706a3171b6c3815189841e00e28c3c74d0fd94616373871ca3070f241b391818fda1f4e44887d28f9b1f341e487450fe145fe447917d91221f228bdc327068d45e60ac83668f0b1d243c25177912221ea8bac7450fae0d9a416c89110590c8644087cc861f0c8418780daa2e71bb40ac852ca2e30b8c14841e185f607841e5516f882e45b600c87fb11121cba282c7190d26223c448886489f713ec0678504a2d71b9c1d28364a2d3007c01a8424a2cf082c1538290a25f0fe489751658dae0e341aa5163822e05128b0d1611bb7376c31286311bb9376e6f086271bb545866eb8dd50c56374a8afc8890f794576266853f0b41456e1c78714a2b3033c0fb515780ea116437a8456a2ab01bc07d808ca2a720248a8c85f0ef9453e06980d70071083e106820f0da1453603a84c708ad452e0378103091202328a4c0fb03e9451e35286af05be451626880daa28712b4273514181f607da89fc0fb227b01bc243808c906b222441a513b822e051a89cc4c30a0544de0808322a26b138c40191339112205a898c2df0d0d44be04e84c70935170e2e187148b7316e438a512d8dae08fc2fc5127813a0fcc893512b898201d423b83f108b109262608248a25301bc260847f08b1121603780ff090a0232893c4bf0935092623f8502846b145c28c86cf0d820d541248235007144961c887148423084414851238e0217a4422c87d09eb223442244ed89da13d406d51218e02447e38d911d90f6446e448888ea2331b7c38151178dc21c0a88ac32d07360e12889c21105c209a2888c2f70539) (ReplayFast.packedGroup 6 0x2640c8445b80ea116a22ec07508b9115e03a84568ecf0fe48a6475380ae44fa218c07322250a260d9843082cb0bac91140b1816242b20b0d15f050d031e07681c5021a05cc0cb803f240e1d443a9888b10f21dcc3cb813f0aea079a058c16101621d9c063909e825b494c03e40c7a11e3b1c16480710126031c7af8fef1d5a3c6c01f806b040a03a414b82870f621ebc3da8879111620f43a987a50f7e1d8c83291a705fa028c09683a302ca00d483040c79d8e0b2403881cf07020a240b282c901260e04102828b0f5e222c3b487b110f21e943a9873700d6073c01a81090f123cac07480c723da12ac2fd8f09033600fc00c80810872118422c8f4a9e1317ec2558f09007a0064040843908c211647c64f2b9d3e066c74d428981263cac7b78297021a066c14487a903051d9e3b3909e9ee70244086819703051d9e3b3908e9ecf177401c4ec7822e3eda3b3c0b102c2403c0388ec71ece3ab47f2876723763d7a3d6c05923991d9e1e281c901d2081403580930592025c0b992070e9e1d4c44488790ece1eb43cb87c1018e0a1c0f581e523c60a4c14a84db032a3fac901900c9ecf01c47b991bb1ecd3dce1648093040a0e0414587af11161da43d888790f4a1d4c39b81cf00d604343c481971d7603a401f80c723da006404084ab0bf60f94219846108b240e27b3c2c9012608141c0828b0f5e222c3df87690f6221e43d281cf00d601c474f8f6701d20f1406391ed23c612ac2fd86890cd23e3c34380cd1ee60592763c2c900e23b1c7f7901b01d2073c1c083c520fa46ec7b7507d82e6065c3bd81e4a01f02c40b0900f20d941e61c08ff6a0cb03a4903500f840a0b24038816502d6007c01a8109022e3ebc7af906503ae14ec80750659d5a00fc074820501ea024c164809700e247ac830c20500d6024c3d887af10f2222c39b87530f4a1da400c808123da031c21984610bf612ac22c90089fe30e3c15c4faf81ea025c95287889ee7042400f838101260b2404b828b0f121ebc0ca888b015e1efc95340b1a13e058483680b1211d095603587b104aa1eba058c2c9012608140588faf1fe23c6c7f28297050e1ebc44587bf1ee53fc610282c91e7640ac071829703323fc2811c2971e75408608481170f123ffe7ff8199032e3c227ffcf2103363d9a7f8c09307020a2c3da883d0ec61e2400280a29ee70b247b94faf9fee081404982c907020a2c7d7878902123ede03881649f5f03cc0ca91d705263eba7d9d02b032e3df27d7c7af11161efc164902b1ee703b41e282fc8163081404982c900e203ec0b28109022e02c47b98f1b1ebe038c14b80451f330a1c3d787b5111620f43df876305fa028c1e192a89ee7081416487891e76066c7be4f25852e0a5479240b180e2059400f8109005a081416480b1032a3fdc3c4c093039e0e0492d8182816303ec058477b81261e643ca885f11161ecc3c4929082c305848568f731fe641948438fb70122073c1c0811305a608141b0828b0f621ebc3da8879111620f43bd87e30f1e1e3493a8183078607740ca914920453dce836908f1fee081404982c907020a2c3d888790f4a01ac16492cd234d3b2e02891cc8f1b073c035836124991e2e02880f3239905860b090ac8863025c07a80b0880f15b40f343b5812e47a20b0c161076a41948308ec71fde3ebc0498381039e044c93f80e900ce0e0404982c90f161e3443c885f0ea61ecc1458289000e0a4c20392192035101e03391a1255a3dba1dac161259a0b4c03583b51d5a3fcc7f88f9901d2024c10281d324d2469c3bf8fe50f4a05bc43c8f5f0f6246841498286876b0b4c03580910862073c1698097210e3ecc765926901d240843bf80f502de3dcc0d9926c831316dc0fb4161880e4b3420391fd080e062404881cf1ffe41948308ec71f5e3cac164838100ce03a4089803d052e0a243d887af0f6a21e4445883d0ef61f8c3b1924d02c249d41da80a302e216341e18195203641f42db81f888bf01d422f4fff85a601ac048908f08630e04102828b0f6221e43d291a6880f41e48538fff212e3b847e58f4500d60b1c048820501d20734089803d052e0a1c8ff87b10f5e1ed42fd8879111620f439b87530ed21efc3b180190102031c17f80a7080e10c426c90e121ce44ac87651fd9fde3fcc78d8ff100d60b4c047829723f9496e3d4828aa48316942d387e58a2a15a23d4d2410f1906267fb90ad259a062483643e185a601ac0e7927507c2469a0c4c2d300d6073c048908f1f7e0e0408991a70312496c3d443e18f4a21e43f243d987c21c341ec52cda0da4b2e1b08fbe902b1fac40a478791121e1a12ac87911161e7c3d287bf044e095431282fea59300d4215521da43a0a2a242c05709094b1e0358254a58701bc96152c58b7e07da3b6c76d018d4b0e2a1808ca5830a4c95fc05101e64752931c06b24c54af608284c101b54aee08284c301b54ae68f980a695ff2bac1d28afea56f0c2c06d52b5861a036a959c68f09c94ac61e281e4a55f13cc35752ad82de01f2955c8030e9d4aa60ca81f4a54f0a4c17e52a5832a02c2921d24303d547668ec80c6a5470b348d352a1900a20464458810a53f026c16c80daa53b040406d529b80ce031c3b388890e9e020400391a8a3b7031c8ed815e86e30dc41e0529980e60b6c06d529788e2138a94ac3c51619)) (q (ReplayFast.packedGroup 6 0x43048ec90ca8f7f03cc0cf87bf20d9418614c9060a03700f406f901aa43302942bb81e6a42f0ca41c25207894e0292901c0ed03320a5c80d51ff80c249da8fec4c108ad47c61a287cb0fde0f1a8f6c15f22a21cea8f5c4c109f9457e2b485a885670ad41598714876b0ed407680f9040a01ac1628093050e45c43d891fb0d12484492c80850956118427f50978e9e1d543ab880f22161e643e283c3212d43fe885874e9fb3037406682c508ea1a44042874f22be1d5a26cc3b5038a03b4102806b058a024c143885909b21ec48fd85fb1fb248448ee92590226021443184ab086a1184293845d21fd13661628093050e45c43d891fb2422496426c8084a3d3203c8de51a7901e4a123dfc051011a08148d387bea3c70bac34347bf80a20ed43df51e1828208b401c47bf81da45c43df90caa34f11fc1da8f24a2bf1f1490b910a9f3314ec0b542558caa17442ef824a833f41b410282c5033e03a412a8f991e420a5c01e828724c21d8c8af4f9984aa067c8368f990206469a8e5d10b0e9e44fa8d3c0e9040a0b148658f3b052e00f414391710f62498490887630102137442f515f90be15fc051513f80fa00f479d510b840a4724853c25306be0ee27ccc255033e41b41028f3b01d20b140498297007a3e62811d1ad227d095612a902a9d87060c3d4828a84ab067c074906d040a024c05880f504aa46840d9829303ea0f0c0b0425581ea03a410283991efa043473f825520a6016c8af90231d8607f2811c05b01ea024c1e183b502c1403e107824a9f1b48440404ec38b823e3438a45c387e211620cfd06d0b8640ac8e582050126067c74d829702c245c41e18ef90d22479c77a419f81f6067c02a808d1d86432c23f90231e4b394442c4ec3a04608148b887bf8d22433a0cfc2c51e4a3cec0cf90528b8740ac83685c31da61efc0584e51a19e180486047bf80a203d41da80f500a201bc078809710b2452c88486010bfe43fc8d3910a8b8703d4058906d07321efc1448e9f021a0954761805b076a457c02d8e5101ea0814049816122e20f0c0fe90a71dea3e342e14255840a01ac1628093052a403c0258859050e09543d8879f242a1cdc113822504a6173419386eb07921fbc27a887107d6179a8ecc4af1111475e1f3843ca397038c79d51bb83664732868cf7321a146e632e82b8a353172489151a785d60aee26780da856f0aec38982b6a2e30b148f08286a2cf205c271515f80b603d415981b7015d429e3488ef88f7f429c3df514d81ea475289fc4b90edd44ae019812106ae092a3bec7b50efa1eba889c2eb01b5429e02880f507691efe058906d040a0b1414391fb0f7e0bfc03780f5012e433c348868d21960594868486f906621ba84bc1eb09b60c0a843d211010941f6908807ca0f30fc4214440780fa1d3c3aa87870f32101c0c2506584060104143928b00f9418602382032037028c91e8286a01f024c14a820302c1067e0238203050e49843b1819e9fe71fd41e44fef87ee0fd43684fe583a2203a7c7c05b1f1b0ad48ea4f7385d60efa7b7c7d30f913d7e3cf87b086fb066c1be4891820613f20cfc19f01450a2602c82888fc70a2c8fd87e2911b059c37c837686fb04343c440b1a0da02c41af888d214e3fcc84382cf0702081414587b1242a094a1bac3750d920df2446c88d211d095e12b91f10879223683682c701620d7c10287b50f4647ec145907921591cd60e8873482c30b140b0488b811e4ae2444c06b2351220603591d884b30b5412c473180da1cc23c4c2cf0f110a16049828490f303ac94b4877896246e243ac2c923c521ce047925090db01d495e4863838e4a02430c4af2511217e047928c90b30b348ff408180ce020203ec06700f9020e033808280ff019c03f41838122060a129c06b04a5029e04780a6850f024c14341858122061221fc06d087d10f6036843c8147023c051448f812a123a21dc06d0875110e0368442888301b422041878122061a12bc06b04ad057e034815e82bb01a40ae448d812a1232052c08f014902a604780a88517024c1454491812a1242428c88110a120c644088308faf22043eb478391021e0a423c881108d1ede44687b68e6f21e439b484190f221623cfc8790f3d1dd643c8774901f222493c472f91121cba3fbc889101d1fd63fb87f48fc31fdc3f047d18fee1f423ddc7f70f7520ce42088329053210441443ef90da0fba429c86d10a5212643688488e8322443a0484f9122213a3f5c7eb10c521763f5885c907f1fac41f48218fd62082400c7eb100120f641e886090b720f442d483b90be20ea3ccc85f0f311cce44587328ffb222c3fe46bb90ee1aea437c8750d751fe643986ba8e8321bc35d43ef8ff20fba00cc74100311cf639e80188e771cec00c47378e6e0062399c73300311cbe3978018825b039c033812c9e130e040e782cf07651ed603592a28f5f044c03491ca8f4b07147b94773813645c23b4c09b22cd092607f82488937027424d40b7812e02da2f9c6d50be50d6636b835886b71b5c1ad426980e609a2148c09b0521084604d821088b301d422c416b80e205aa046c06f011902be04b80ae816b025c05a416980e205a20b3c07102cd17c636a85f08bf31b542fc45f58daa17d22fbc6d50bed0d5e36b835686bb1b5c1ae43558dae0d52383c6d30e0d063604c818c8323) (q (ReplayFast.packedGroup 6 0x414a1f7c5bb03f905f60be8ff6870700f423884a700fe0df692780a483030df479d417d830e41b41668205012601ac058873902a210d40e784391e8a00f403e874f0ea2472490d875d23661ed48fa828b06be1bac1c1817d03023b1c052872f1f0e173409f850b08121fe41f7860121dd10e60e792a5059a0814049806b09aa46847c3810d007e01f43a787512392486c39791b30f6a47d414585cd0dd60e0c0be813f0a161aec3a58366886b02c483681870e720b34102809300d6144c21a828b07020e0c7a2803d00fa1d3c3a891c9101e1d748d987b523ea0d7c37584391d8e3e1a21cc787087110d6166809300d61ec48fd9211242a496403e808523ea12ac021803d08c210d42fd8f490b863d2a289c0b120da061c28990ac8f7f46041e34407821a00fc0cb84068a270b34102809300d60e04948828b032a1ec48fd92012422485492c926b00fa02148fa84ab0086118421a85fb20b6170c82e4439821a066c3978185014a04fc2e684390a2610243df477f840a0f841af8f3b1d8e0df61be8f7c8e730b34102877f1f960e04948828b032a1ec4908926b00fa3eac01e87388eff0b347a8877f06c242b239cd2011e1d135614982ad20ca415a0c3d06d0162061c7fb84d501fa3b4a26aced30e7213523c6c77723791ce639c82cd1d3e1e32761c5d10be13a7e0cc902a8e730b341e89149032a1e3226ad1bf1e7601bc16e809701b612ac16684d5038a074481f84d9250a1334821903d207218148fa87ab0fd619d4345904089ab01bc16e8097059a081403584d5032a40ac166809300d6036c2558e9f07861ce274fc2cd040a024c035876b242a429a3bdc3d105ba0ee41af877c89ab01bc04980970f4e036c14984ab243d061e83682cd040a024c03580b1030e03f407b8101020a3ab47708ebb1d364a9477a838103321dec761828b2516079c00291fb0eb6496426a80a4830f3fdc83682cd040a02c40c38e9f254a08947658ee11d760e043c4928b0ef600143ad92189d970b343c6d06104e2414a112c09f059a08140ca81991ffe3aec81a805307020a2c3d891dd0f3e1e347d2902104e2051480b8341008e0a641124e9f915a42b4166820507021e2414581090f6248540fd92031f6d22b604f82cd040a06540cd85851dc23cac1c0828b0f661f9c4564585a15a0b34102838105161ecc3f391491e123df20fdd2cd0f69061e83682cd040a024c03580b11d9607ec9528e9f1dc23a6c75d838124c6025c3bd828b1d4a079c3d991fb00e216ac8e89259030e12ac2aa85851dee457406d8eef05be12ec77d4e9f9e7641b495290ad00a20b34102809300d60e043c49263051604243d891fb242a49647df808d0f6a47d41af8e5102d211fc29f92bc83f73b2c83682cd040a07ec7708e9b07021e24145810d0f663a7c3f381b3115b3c240fa41fb9d9641b4166820503f63d141c0878924c60a2c0848f0f0f623edc90a920283f73b2c83681fb257222b20fdcecb20da07ec95cc1b3255b42b41028f4f8f1204347be4ecba0da0b34102809300d63d3c95c92a51d963b8474d838125593b2e79d81951d95433e1669053219e42dc2f2804f1ebd4af686684b121954aee18887a6a5733d3c0ca906d059a0814049806b115a3b8474d8381039e4ab604b828b0f6247ec8ee92590f1a12ac75292a980e2036a456d06d059a0814049806b016201bc9538f450702073c14591fb24b212ac45680daa54f1e9c18891489ea3073c0e68fca9e9f065483680b103f63b4c95282df059a0814049806b1e9e4aa47a28f511ffe0e04029828b23f6496425d8f4b08fe02327a7c2df059a081403592a9254e3d3a954c19525594a960e781c520691a8e8ee878c83f702c416f82cd040a024c03592a903f61a8c2dd91491dc23bec77b8381039e12f490e46a381620b7c04986a3254e4ab477092a51df54ab618387a68d4702c47a786a30562194a954c3091e761e9c76952a781263d147a892a58702073c259921c8d473bd43d38f4e8d431a8c3508714a54717242f5529785a21daa784c3c31e120d7c76392cca5234a2c3a7807d000a001c3c4528b87020b3c3c3921b2516004c145528d81ee016c15691d4a5170e040e78182a5130e5c33082bea50b0b7495d4f5f84060a1c7af8226a503051c0a7811b06a949fe34392798bae195293ac3e70875427e33d80da816302c484f526d822e05a2934c7470ff1496e0318424a4a701c40b2525182ce00d422b520386be1ed28a2c1e7014a43463ae8794816302c484750979fde10a2096c03d033204b2811d2c7002e10f280dc4d123c51efe1f787f889b30bac8a244d78ba219520cfc5d70c3d031e32c865481633fdc8368205058e02c414b828724c21d8c071809300d6067c0e2819924061dbc80d80a900923b4c85b84852196135c8b840b19fee3cec0cf81c501da024c83682c700d602c43df8ed3018e05cc0b88f7d1f7e045c7db816724ba0d7c29e90cd076b1ed481190c0818f071406383b501da3efc08b9097019a03e486584d9010a11ac0b3853d2181425e02c80ed23aa081404982c700d60a4c143816122e221643d891fb0786485492c87b50cd20d7c8684fd9a426079a1dac3b501f2432c7ec90ce89b303b404982c700d6425a1dac0c700b207141da815109b149362668456818f031c7be51d9840a024c24084891ca2) (ReplayFast.packedGroup 6 0x1c52832c6f32319418628a8564829f04640c64149829e007c0a4505d85ca1da282dc6590e29415e1fc8458a0a71c8438a434986921adc2f5442d8cbe1aba211c423004610b2821c05d20830fcc212503f8fa20d122fbc6cd0bed40f637c8540a0731be41bc50358e520c74353502b871a08fc1ae50218e4e1c5280bc327074a0d9a808c38d0e29403619a8358a0130e341ab50038fbe0c8491950018ba2193a7ffc1f107b93fde389870d0d493fae394831d07c53f3643e87029f6717542e980389f5f3e742e24fab8e063e9691d83c89f3b07bc06d4f87847e0d527b3c5d10be50e2e194838a9ea30c441ed4f4f90fe1c0a7a5c2e307813d2604b80f501b53d161f8847908ad3cae07c8f2580ba4732790cf25039a3c82792cf251f2a07548004f2583a6073c0eb8f9c9e4307440e78fcc9e371d744024f0f87da11b477bc43d1ddf4aac0404ead808603a423980809ca3175c32747e38086119c21e87ada55601fa2cfc59f0f1314542b1477f823e063239cc0cf0bae478a351c0a321a2079a2e6c125031914fe28a85990ac5135e08c81a903190ed61f8853f24990abe0728049094e029a0fdc65b09ad060614a820322e102c6058908e817301748ea40b1816241b405c80dd03f6039c07580df2056432c7fb81811e7608968d081b300b20abc7284181a37e42b40c091e483f707ec05c82251da6122406e808d00a21ce2112c1fb0d4602e20fdc0b9016217341da8ead044a07ec78d80e520190ed62e6877f07691dee1e881fc8b0b4a3413c43b58172161481580b920da02c48df8ed301ba0ed4028808d09021dea1dad0cb01ca3cea05cc7890f5a41b4166806b012602e43f18ef71dde045c7db8167219a40ac1af853d03960ed2784c19f0d0d3bee2ef8f669def497c777d02b02e23efa770c0350236047422f8ecb8c1a184c36847e39efa05cc81547899fee02c48368ecb0fc63bbc3c447e3859a08141e887e28f1302c48368ecb237e1e22456c05f04f11e260808ef703ea0654856820500d6073c45687890212044c8658ee11f7e12c40b3853f21993bde16682050fc71f8c8564e51855a4a020c0c2051ca20602777c10123c93b2e8df8205215a06048568e51040a04040fa81951e9d394610282cd07020a2c3d987e7039e0f0c1d9835f25963df47db810d003e3eba3d6ceef0f5a3b4a3bdc2cd040a394485691f507021dec3d147ad9fee02c483680fd1d96014c04682cd0f593b8685690cb218212bc4564ecb9fee09c407e82cd1dc23ffc7654ee1859a014404687ada05607148ec477f9da607ee83680b104e24824242847f0efe06cc3d68ee103f6433c7f582991e351eb608082dd07a207f4279832305263c923bfc271059a08943bf8f1b1fd6400c808804705321eb2777c5cd1dde3b4a3f1c3810fc63c22777d06d059a02c413892091dde3fac80882251e36011c14c8f5f10b21794300900308f64022777c0b104e241b4166877f032a06cc765cf3b20c2414a0fdc2cd03f51dfe9048271020208943bf8ecb1dc11dfe3bf83c322913b861668f4520ae43bc02382991ebe21642f2860121c211ec873477f8efe4b341f045cd9da63fdc058906d0b9a06548df92ad20d9173608092a70b9a3b2e1e881f49d770ff41fd86d09d4b024c16791c29d3f051c74dc39506a922b604982cf070248723bdd1fb0515089607e8053237505f68db92c68173423c7fb817d044a037c79d817d044a039c05c8289205502e60be822520da02c405c80e7205603ac7be90cb05ba025c43680bd07a2442c3a7803f010611843bd8fbf1cfe43041dc846706e60dbc85b843380ba3fbc21240b982fa089407580b9017a41b48658f7d021a00fc21990ac8ff30f5c1ea871488670814035838105161ec490892150e6e020c8fa83e508c210cc2fd90c109821162112c2251fed1eb62f28f5e8a27130c2448502844b05f483680b10a2608923bec2b123a9144e28991bf0e733cec070902a8a27144c76946a3a056161607790ca8a27037405e82dd040a46bc14982870f6248543da835f06220ee2112c17d20da144c11285850efa1a8c39c8e9b01c23aea39cc0530e711df62c282250a2641b40be8ed300b242b439cc205017a0e043c4828b02121ec490a80bd01ba1ed48fa835f259617ec815808d02d203bc72884472252432a2c2c513016241b40be85851da602f413881fb1e8a415c87780e5008e0a647af90ed0bca121487041fb840a0e0414587b1242a07ec3da835f1d8d161609581b30b090896289812b20da02c439c82251e7605f428980dd032a1eb239cc1950b0b161476946a39e8a038481a4513a0da02c40be80dd017a144c95645cda15a08140c045139f663b4c0ca88ad0a2645241e192bb0efe3d12289c2050a263cec3d38293050e1ec485686a31f7d144e7708ea506c21df221ac53d02d110263628706880f0cd41aa4187890202320bed08f20da02c40c3817d1fee101c0e282dd081210d4790803d00fa1d3c8e4928f0f6910e6266845e886b10d4204c4070812071416e82cd24d61d3c88583d12055101e20384390a25170e258880e8a2744fc3aa87990ea21d7479d902b007a066490c4439880e10d616e82cd07a2472a203c439059a10d43a7820524360a1c149902b0a26101c7be451381ee135602c91d488730b7416683d121fe10d69358409a51a)))) (q (q (ReplayFast.packedGroup 6 0x25ca979c07500e201bc7de8ed102e240a22fbc663048a17dc1aa52f180e601c419a837aa5df26042ba898aa5db01c40378fc11daa05c481648c1918215d445b52eb80ea01cc974c5cf0c3d4b9e3aa880908d610ec004807ea5930b1c44447318e624b1a93cd1810791480e36586cf042d45ce29e8166a2b7138c7c6cf8d1035417602880f3011940fe26784589ff7175c32b4fd18d06175c30c437185ce0dc27dac3f309353e6e16580e30ed515762ae919c850b0e0414b8285030600140098f9a850b1e3c8e892610ec20a1400380a29f370b149014f9780d207543b74f4381ea06ac0574f2d8a2e3c5e20086d09e23157c89746ad80c210aa354c6a90e161ab2786c1ad029d3c067d287049d43370c2b8856f1b65370e6fa8a358af6370a4fcc17b070d27864f089f9141a04ec5a249f9826604f454849e1946a2b8409a8c2e93b7228445b813d114d274e4e988d9027623aa4e9c135026624a24e7c07102ce00b406d49cb90fa13d42f349b58dba1bfa415c6f90da1209e395915a869310441a485250d6a1ae42f58fdf068d0d26413882b10921f441a449a7881e18d42f344d58e2606fc26a81bc934317440fd905d0c9d258e2e785f092bf17cc2f880632081253620f84210071252600f92c8921b0e941e448f580ba02da479c09d013649e2477c3db11c70bb434a48df9d8a41a4233906a908f211c43448dd8dde23fa46bd03f109922fe0bf809701360c4411b82b6917708dc1ae417f82fe22ec4b1892d11be15f44af417d82fa020245dc57512bd22d68498f3f052e428a411c823105a14b20bfc8dd129224b445d817f11ae15f4486417f925a3d940bf854511e60274018801d013607ec47a854911de228c471842902b210447dd417f8e56276c2a2892d1eca22fc2aa817f0132025c78b80a1005a00742a481471fc216fc2db8ffb01920074046809d0062026c04c81fb016210a44d088b502b2253245fc72b13b6151449688be91f3034c068809d01361b1437792e0917f3d9404b802d003a051c47c89cf136e268c45f80a1026a056478048f99eca034404e80990ace0f042db89a69177252449688dd1176245c47c809d013626bc05081fb13da26bc0688097006200744e5842b078227e420983ad1e8525fe14d8f2c929325243f2897f22e626ea4bfc9490fca15d42b689b6929325244e985751369253604b809913c2268c4bf85591d423e6c2388f96929325342c0894913cb027404c856693c32784788849d1e19278624f84a11fa125364a688dc825b0714096494d8a4e3d9406980d10782169c4a649db81a200bc13489578dde1c1a4a6c09b01323fec85883ad070223540ac8fb4929325244ed858913c125262c1858d13c924fe0ac8fc291ff1c9438348dd929a22ec4ab8949125a23740bf893f11fd252639280d301a2027404d8099129214fc2b3856907821b2c96983dd0e26195249fc097013224fc78b52e38afa4ba245dc8bb25c6239c97392e98afe2672973c8bb25c615f447352e5a2361c6a473c8ef0af6239a971c92d1376236e2bd88daa2e715bc4ed4945843e48b245dc945013a02642ba856d117626dc88b87e50ace15a443d89b50b02141c4169172a5c3195432b86590d0d4b7e332871aa5bb19e43534f1990fa1f2c9194f0b827646524d3c9a71e320e0478552db8bd23f7e42487ce9eb30e3c04b809b06323d627b0c32702660d1a7abc09701320702496c391012e0264496494d929a25162ba8944927f028449f4f1d875a448278acf4705324162785c09701323c2c78c4f0390fa1f2c91649a781363c544d3819903363d824d3cf15012e026c78181971e3924b60f881be91b7269c2ba899c9153236c49688a9027a22ea496c135026624b246dc8a311b604ec4774f538dda45e2785cf5706c23d4c7c881a11e153d5e04b80991fba3d5c0d08f129ecb00b47db4f598cc20af278ac0970136026478a8fdf03423d62787c4b51e1d3c6604b80991e0f3c1c78c4f1f8dc24b6a783cf071eca066c78f5175a2ea225278ccf191fc54b6696c83669fc3025c04c8fe11e2e06847ad52db86ce1c0c96cc74b110d404636b90108fcb027404c87e4a3071b84196839b23053d7604b8099037d3c667ae81a11e313c1e0cb81991e0d4b5e10982150da14b56059839723994a8625a83ed08864a8424852d38b6e169a968c1050a014b3e04a84b7101d4b3616981d70ed54b2e07b82a523a94af6371871aa577133c22e42a385b20a8c95cc20b05214ab616e92a787a20ee2952c05501194a4631a86311b39365e315862f0c4e365a947c88f10f54a2e31885ed250b211438052698af63712931d11724bf1a54927c747110549267d291168f5b1eb421d523d8936195a1b5c4af08d63bbc220436386c61acc1b5521d807a127c052521b8ab21232901c2972405486602f814aa407028c91e9248a3cb185c13451dba3a21d8405251d9839a044c0c151cba4f6139283ed07d0ebd470e92780a2a37b026c17180daa37704948ce51b78e661d428d7c06923b546862ec86f70da1466e1628203052a0a1a8b8c4bb0bfa10f28aec11f02d1452629b913f899a117282bc4c720ad44a619a839506ad442e2a18424a1ff0ac4876c0f723a9439e19087f0a1c30eb48cd50d189a244c2867c5c90bd14336304884f108543069348694a14f08dc1aa508f8e4a) (ReplayFast.packedGroup 6 0x414e3699052a7331c9c2e253978d7a1c529cac3170581423e369908ea7270e2c8be922ca51f4a3c3815081a102445a9c8cf771f0a1c5c7c0538f90fe48e29c6c66725794d3e18c934e923f3bc448f538b847617e2595cb2b0c622ca29c4c23b0be54e1e43e86fea70b3dfc7b185af1f014e0e7788980a70311f430e414d82320532922c3ad244a491438d53058c4a4c128adc0eb22b50a161648284a1c31b9c87046a381c21a8a8f0c23d23c13a960e78ea4a257045c895416181260582866c6252199272e31389ca9fbb03847ee46078dc6181a973c0eb25cd3e6e0478f9aa59b01ac966537f8986169a1b5c0eb06d53b862678ee0a6b3025c9ac477b82021dea98ec04726394c8e035932293431c4c4d052918c4e4a42903c0e5240d4df616e929ca55f1c9c957438381ca0e0a43bc0ef10ed21d6076887490e700f4439534d895a4d32990c04526414c36394930ca6f7047c8b953798c4a433a8f2c2e923c94b561d29184a00303e496a477d81f21df242fc0df10bd0b8632d900084230b84108537780b6092a9bac09101260e2a9b9c4d105ca036a9b8c4cd0a6e3d129b7c9230af624aa9b6c6cd0c3d4dae2e8865b0be54da634b924f0e094d9e367837aa6cb0f9c21f4731800e1cc2598c56f16613426318862b1a112cc62be857b16614d8e37486df0dca391a9b0d3610ade15ec53f5361951e15cc503535f8df21bdc22d535d8c6618b431b8e38a6b703dc1568322a697383c2098ddc9b2f189431986311b3d36566cc8d971b29157601e934a824f049c2ae535980de03cc26c5357891241729aac05322752b465668ad108262b3a9a9c5db0071447636d911d0e314d461f891fca69f1ca4355534d87d21274246534b81be470c03e4561824e15848ce5349809e11bc2f284188b4b13242af85a48bef0e4c2fb52c9872e1c9c9645347841209a29a2c6670e3622543eb885106ca1adc30450cd8b92433c33390cca6873dd474e82711ed5495e16480f10d22495a9a0c1f7104e07d24e5c6dd0b92272c380533f8ebe1e7c113533d8d821af42a0474d8e9a1c627eec0451fb94cee0d181e6a673157c0c85337838e03b48d7531f838e039c01f931ea66b13fc96a9020a6670754294815ea663155c0c2532f83aa0572996c1b70e294cae2398e88a653071c073931ea64f06c40c653258b7a1c52990c1a126414c8e04982050e654c8607080a49fbb06848a24ef19de23f7403a806f211b4234768531f82e23f6403e531d8536029a98dc65f12c54c664418704a62f164c41f87809de33f7403a8ef0a62b2094292473f8e7e139a100c20104a54c4e0d591cc8c0f199c30353118cce0e9495e530f8d921502983c0d50e560efa981c20511114bfe10f834b25eb3f7c2f651f5859a47d2977d28f24714b263308714a21f482c8bd509d804e006c36b814aa11b3b642328ecea10321f43e5917a9fbb1184015801b08493f5e2af8fb4801b202440391510ed600340af4fa78b9e17ca310c7cb0695187631086c50c393dce0e38fdc9e333eec0b890269de33bc477bc47308ce431a778d0b508da42f275fc46721713af6350827a9d73423414b909c9d6f1b6c38c4eb384024b22753c3a12331278e1f6848c93b71f2c1a249d18b92179a4b5cf190e09252e10f85ec927f032c0fe907e926f4c2c76848c18f9a48ca411d081127e2304411854725de032c0fe8fd700ea01bc76884691db1208e41188c125fe056484080cb03fa009c00d89370aea4c1c4a04937804e006c983894a904727447789081019623040fe893f09a601d4037893713c625ac0b9848b25ea10144ed86ed0a12208c29249e381ae01c44f14007802e001c77b4937a102032c46081fd01ae01c449b89e38b4e3e9a49bc0cb126d274606b807100de27442d38ea693a3420406588c103fa01d4039806f1d7a0d7c0ac897913a2276c8878ebf1d663ae4981860106c2278c7b98eb69d7b420406581fd01ae01bc98785a71d794c3e84080cb118224de0fe8027003624dc983d307029641fa778c93f01ae169c7784fd780ea01c423a846b1fae05c481d530d871e0c641f1507f80e201bc83f530b88d611c485a53098e9e200c21d50c59e360292840c7250e0e1bbc98190c52102278c30090d8a20b1bcc47f4ef180ea01bc984910508ea3bc2984c46b08d23bfa983c6f325e147c619391f08fc70f9c3f1530591ae433a7b9cf730c414c0e06b86f10b4d443e065806f03c607f475e45058dc6199c282507fa05e41fc74e807100de420e0b68ea2a0ff01c4817806f1d6941ee013801b028e0e540a5502fa05e05c40b98f54a05f3d8c0b78fa093af05c4817493f927e23042a686f101ae032c38388ff0e4207f428192ec927f275c46080d70a8e169c840807500e601bc97e9301127e41fc887869f04f524fe06b85a700e224fa4ebc8c101ae151c2d3807120f64bf4980893f92a224fc4eb508180e641c283dc0d701aa01d403985fb0d0e443c840907b0bfa420a887d10f220a17fc883510f8c021814887507f80ea01cc88691010c0241fa980c07500e61bbc0cf49e393c615d44e052ff93a215d44d850c580ea431297ec0d500e601c41ba86f311fe0ef297dc3a5230a4be61e392f78fea226a49bc94b03c624da4c5c7cb068d25ae4c588af03c625aa4edc9d103c625e24e9c9d313b54bd645b89b903c6)) (q (ReplayFast.packedGroup 6 0xdd2a72c51d0ac9538e36e8e24a5b7087c96d54e18c620e948904f57805a3d5aa6fc6f50c354bd697a8344974f2e8c2b88ba69817302c2b88c069c4f1b6c36f8e26a9bb1b6c3708cb69897189c3188c4aa9b7199c86e54d981f202e2a6bc68f0e7d535616c8272a9a703341df54d187e2116a60acc510c663052a67c27b254a09d2721c6291c85322e2b7857b1915533627986a89297087c4a553a9843e4c669d486b72631532e5df8571175d5326a5c8354a9830e941e34f2d8a2e3cb42014745874a1d1488b541d88265302a0cd41928393d5e00e814b1ead509e2bd8de09b8f371ca134df99b8e37e23ddc6e5246e1c62150c7bb05414bde97b871aa98f3fcc9dd54c590222062a61c0cf0b5149a6934856f284149a69348df6a7cf16049f354c1882235b2646cc970af632323f4c10d0fd152fe394830f07c552f62ba8577191151fe37a86d126a717649a945db8bb651faa5dc6e502b24b5491bd2370a594a3e36d928ea6334c642f454018e525002917d22f27922252a5cc22d047a00e2a5bc6f704ca1764224861ea96b113430f54b38aea15dc6db54b188aa188a6fdc517234137266e48dfa9b5f15d46d754afa47e138aa34c63128d152b63fb875aa633212498c54ab81e21a3c16587bc9f9b1b847e654a9863e13dc35454a7882610446b54dc98af63722972d2e510c920ee3b6883b0b250d2609d8348a94b0c9c09d8346a92f087ca4b54a382f606f2a50d2d522fe4faa54dc5870b122a6a3ddc7bb1099519e2ba94668fe71fcc1e3549fa1ce0d1aa4ec0210066052aa4dc075057536be2bb8daea93318a48675497864e4c12a4ac6af04e2122aa49cebb08bd52460de81bf00b2052aa47c0cf0b4d447e88f87028fe71d1c3f9548d847e17d2a45c5170da1522638386f10a99521e3718d82a90b0bdc34a4e03884217d26e8cdd11c05520e2bd8dcca903199c34a4e0182760d2a540c13b150130b62ba857718313076616857b1839373e6e785750aee36d26e7ce010af6373aa22c51528894ecea23924f276551c637a9470a8ff097c30f547d8b9e17d29e8c44f27a151ee1938366a8f31bdca3854778cbe3e9aa3ac6650b023adaa39c65f0bf151c6227861ea29b06f48a681c0a8df008401b8424a83f015c13b4dbd9b7a507aa36cd5f0aee35d2a35c2410bf151a617b942c99371b8436e8c9aa8cf15b46b953458dce4d12a32c24d28c70c9c3708364a8c313242d3545f9de222baa2ec6db0dc21b7465a545b82ce0dd2a2cc5771845515e03780750196035c280848aa8ab47540e1545389a216827aec0c903fa3d72a28c0cf0b41513e0de81c101ea07f2a26c2f7078d512e12085f4a36b04fc8da81e6a8931bdc13285cf0c35461e37b9186a5f34be438d525fa4be48e2a23c6670c561a4aa22c61f0c36510e2678456a8834eec1d292f8a87f087c318894b8db6252a8c9c2f7043e47c24edd1930695252e91c912310fa1adc4ed48d7843e18c4945894b0d66235aa1ecfb70a8150ee33286a6a74f04cc0ee93a6a873016407b80aea86f018421354358baa08bc2f954338dea1b4296dd2db06952d5e0768eb28b5b0e9488b93c310f616b488d9184966b2d5c2bb857916692d5e6e4857f16ad50c660f857f15c150be2b88b2ea69f32242b88c949bdf19849a74b439bde15b42b98b429bdf37bc2bc8b40a85b1d14380542b8ae2349aa14cdf30ae236c2a13cdf90ae236daa12cdf10ae236baa11c3a523e150862b88db4a83f507c2b8856d1b59507e6d585771bdd5076615857118312c562be8b1496a715f45a94dbf8ade15ec6df541b82764e7a5a9c56f0aea2d4aa0cc56f2831371e2b7857b1b8d3f3619388711f9950662bd8c1a9b7b15bc2bd85751b7937462bd8dd0a82f04d451e54158d7a1afc30c54138afe2ebaa08cc190afe2b7259dc57b1675503e42d880aa81b15f45664adb8af615f456d540b8af6307aa04c57b1841501e2bd8c2695ef15d457b484f909e21eaa02c21f244f172436e9226a8070c7c3575401863a0f6a7efcfdf0695495692a86aea7ff1bdc1bd53fd8276280a9fdc21f246348c488b53f9864e48aa9fbc31f01b54ad618f92b4a7eb1bcc38353f38afe36ba9f8c57b16694fbe18e92ae816f016c05b53ed843e4fae19383449e2f0ffc78b53e989e61a929f3c1d927314f9626580da96672ccc9f28b2f0aee2d0a9f2c5790afe36b2599c57b0aea15f459953e380b647329f0cb4b0afe36d29efcd270afe2c429eec4bd0f794f6e17682b8a7b3189c4da53d784ca187a9d3c3a5274d4f5636f8d48a7a712fc26586aaa7a31bd430c4ff39fe6226a918c32724614f3e17586aaa79b48cc1a3832718c14e7e9cf8702a327464c3824c138c6218d46094b298c6218d459453cb8fbe4f2636d8f4ea78f0e3c84753c5873649224c9cef113254f0e1d29248a78300d4011814aa77f1b4c3918714a77b145c01c53bb8dce0e9438d53b984ca18728bed17d242d212e1d0923922ee485a414c82910954ede91991932471100620083f30be14ed631593a3271f4e3c44a53b38c5626d29d8d17f0e354ebe31b86fea75b199c3159120a757047c0c853a9a4621c129d3c7cd22f54e963188694a7471b8c3338718a7432ff41d28be2942b04f409d8a14a73f188443e539d8a321b429cdc39925dd40f628c81632079280609e813b1401) (q (ReplayFast.packedGroup 6 0x2ef4af685ad176657be27987270cb21a92af6c665177a57ae1d28d0ea9532414484838d063a5004a548681078152a6a5486a909de036c17395e58c3a11fc13d44219f0e2df436b8905121208fc2e785f528ee17cc2028bb90e2618dc5d18421083e541c5d7835b0256445c43e88250a4a141c28486d10dea2ec27c3d5e517761bcc383870d080e463c02f918d17720cd448289091f0e2ed4319862517462edca5b8265297244ac1bd55e5abca578eaf18bb6abcb0cd436b890512121bdc132837706f657a45da86310c6a2ee45d194b72bca52e409185d70da157968b295e4abd308fc2e783550e2617caaf3c5d908a6187aaf2c275061a0ef2af1c627176a578611f936aa3431b5c8d048378b2606148e38836abbf199c3158f1c91df199c867920509ea0e6443388eeabbb137420788478d26211c2f35549a242497c1cc9548abb70994aecc6f72baf175c30d55d5a7a619ec32755d3873209341bb55d1871a101aae7c38d2b9b08fc20355cb8932158aae4c1d7075e571a902d38d240a4de2ae3c0f109624692ae2c0632a593dbe3738f6eab8718142ff90c6a2eb1b9c8ba9184ab831fe40fa52b381e24acaadfc3e9009e1cea941c067250556f607882ff09ca20843e355bb807e04340cb80e72abb0614aae807eab7312d41f6843aab6f04340e28184842b0a4410a864e879f0f4c1e78714ab6b122407f95b38b663562ad8c0f9097e4734011849aab5f174432855ad81be3c3a1cec39d078d56ae03a80730c3956a63ff841893f30cb44fc55a782161444296497992f20e944a349d79f86275c76b55a59de2261aad1c5750af223aaabcc3272af156861948386ab3f1424295521381ce0794909807eab3b234c2c488bcab37251c2c48958ab3326942ba85771331565e2ba89a4ab2b1be4978524fa49e1c02ac9d06b0a5241c2ac8c07300e2563e36686c506f526d61948740908b433c42289b4a36f46dc040558d865a0e6c1b249b98cc21ca418c86a6934b26942bd89b8ab171bdc97854f38b9e01d403994f2aa930bb41ed50cd8dc64332973c4af25cd218e0b68862a3571964aa44feb871a3faa5a9c72b23552d0e5a98b42a717198c9c5531d81c64c72119c6630465562608b81668e6b024439a400d80d20032153c2a70ed2092c17282e090c7071ca9447ad88e2010c03f431782e24b9c235915110c6005400287ac86130c5c18480daab0f014c04650a78726429aac2c5f1286a2532ac1c3930e29560619c8356aaff040c911557d9f4a1c02abdc3292af304cc8ca549f85be4a72a25d49f2a454bae19e833b0dee4bac2e794b7129a512c88f539581564e52abbc6510422188aabac3a125f155ce04c809d0ad155c638686aeaadf058c1bd556d896e15644f1550da23e5432920c099013a49044f2556b861a1a043545569861a19f435444338cbe1b547b3839704760c542fc85f305821b343628432aacf45540e15565872207c47f5502fa05e34ae695857b1a75268e2b7857b13450a160718284aac70e845f855618d9a1b141bc555f84ba085aaaed1c70ea1185630a86d0aab70e440f881c2947f0e8451f52778cbe3e9c2e782651c02090493b5559877a40e2aa8c0d905d25542aabc59f01b551b6a3685750af63592700c6f70c3d17563e58e008467175411985f2aaab03340fe5553838606fc08c92189abb01840a54cb999723572aa8c4fd0d51538e28b8402a9171be4a455363a6c6538aaa2c395038606fc0a09544a3430cd48d053b187424ec4916554f8af630da841c59920c140be2b7942a9d6b40bc75a90831d3955362bd8b8aaa972fd42bd8bf2aa9319e43285547852a485a9cec6f52739551604c8038aa870844a6f54b3aa1e07f2842c65f0be525fe842897f20913746a598dd0aa5b0274a9655418e1a1a9aa9fc3a507422ddaa9ec3a1070d54ee88f882aaa7315d42bb8d26a88b1b1ca2254df8c3a537c3b354e583165392415c515105554be16c82df0ca13d9ea978f66aa6f0b64148553587324482a99d09b1e6a0a6c82852078092481aa98c11f1f6d54be32f85d112be5482a96c3f300713d9e32f8f66aa57036414855298216057aa93c3190581549617583c087ff0ffc24d546182ce0dea3e6c7cd06891fa616787e8a02f51842b447e987021fa268bc6e7202d32e668b839b1971548e1d083c8aa43174432f82e10caa082ca85551f866a20aaa8ec49905c1223644683749edf4fac7b79016aa0b1abca8286a6a5b31b6c96c918aa9fb1bdc88f86d098f353f463c551b85b6186aa8cc3a118ad545e01f807eaa2b197ca8582e0aa270deca88c1230da1543e06683bcaa1b1be49ce550b8caa19f41485509828200e2a83c337067200e288fc33b223d539e03980d529cd541626284fca23f0cf401c4d59898613f2687c6db223d1c7e38c871f0dc6343c1d08d588e9b1b6c3a64cc785d209a263cccc7075a31e228cc6f90a320cf43685503a33a0702a80ccf7245a30da62ec6cf06ed2aae1d083a518b92a9e1d0838494c30e6c5304a9d9d9a3ddc0b9902495372a6c553858d15392a965558583154953fe65f83ad18dd53f61d283a118cd53ee3eb8894a9f31bcca7854f78236047436854f5819e07f2a79c6ef0c3d53c619e8376a2fb48b41d0917ca9df0eb485854ed8ba24e2632e9388a9d73c0c91c54e987424e32a73c071077a) (ReplayFast.packedGroup 6 0x435423190bcace7119423490b8ace30074018964308514b8e86386590e421abc971967104e259bab38d0b508de430a971d2e31da159be9b58422acd7196439086af12fa0c7c8a3566592be108a971c475218525f677893830af625f28bbc57d0afe36c24ddd4772c3d267606880c904f2599413d40c7813a026c06348db91b626ec2bb899c936f0bdc3ed4025936e0092473d11722ee4452012c097013200940dd92e311cd4a2604b809b251159a600e802f2cd126deb3589a3934626dc2b8899cacdb07c40a3566b93ca16dc9204025804a025c018802d003a00bc0a39545029559a618a824aa483034c92056678e1a3d72b32c2370645598e18a86a69ff7027404d8ffaacc31b243668618acbf099413d565da04a05c47dc565b82de3ddaa25c3292895596699286aeacaf1b342fa4eb99d723ce2b2ac72112ad594e188817ea6db1b249b6527fa4fe194a0cfc6f704ca067ab28c0d107794b8606980d1013a026c970564f8dee0f02b26c19903cd592e04b809b02fe0e3c1888f510e160af27a8c38f1ea15926132861f0d9a0ddab23c31504e9414e3309052ac8b06342b44b07960e15cc2b78b04960f2c1c2be8ceaac87026c04e81faabbb18ccaee52f787424bdca915641ac8230d2625c0fb254930a62358471189528a65148a47027a27f256fcc29026a2b7a9ebc6bf0d7a113c9eb56158e121c3c3574c4bac2a3a4a622cc4b188a18ac623415f821607540af564188263092b1fc1952c4158f62af85a09ceb03ac0748e74ac774a6430d563989921344327520b8dc2482c9f556378d6e0d12b1ac08325574aacadc563381f258c625f84feac5f108c746562d8afe29f2b0ace8d00c65852b15c4af09c558a62118e7aac4f4aac041562590061feab11c4af226a56e2b10c0e52b72127c862561f84d209cab0ec1d32a51586e08082c08f5b03ac3d65619893e456ab0bc6e12af941e602b9078ac2b1b5483c56139aee18c46bd56118c562adab07ca3b043e2ae2573cb4b02762b9ab06ce091c261894707560b8aee36c2552c62b0c623812546ce070c4e3832519ca33141204f45464a9b95362a9455956098cba581e2eb8650ac0b41cc7e2836121654f6e1cd9115078e09fc9ed56038a6e1d9ab00d4f7007157fe0a78568a4d703a493555fd8dfa154aa86d50d0071527e268949eabf714541ff55f78b5e07a2afac06701d20b143b655e38e2606fa91bc6e5246e1c728dac10b038e46d2ad7c3ad065a0e128d5c5d723554fe608c811d0ac914163128504a6a319e4728533f837640040de4f138342065c78952d7a156180483352c7a40a2b1262ec6c718b931d66ad8cc5075a31d293bc0df0101493e260845c8fb744541cd87da9fcf099413a4831881e179a297c7d710620d9c35c852e93db06840cd8fe69267493c34b491793da245c10f8932a4e7011c14d933f26391f0e0f487990f85490e01e80a2a2db044c0af513d8226061283bc391037d415696b82909faf13247eb5047807a4ca27f8d27305f93e560e48f949f9b041427f47318c021cc27c3c47726a12ee601e807e976f0cb41c348a1a0fe22820aec1c7248605725dac093058a0a548d24303858a0c0a5d8c05722792df640087649433286430090550bca437a5acc3970cba4efa58bcb59141e078c58b4a19a08e179483b498b823e059a484c0530295241607d81fc9207131c1fc845e8e67196cad744218cc23fc21b4c13b1315055648289091f0e2eec0aa8bb90c6218dc3158bb517462edc36a85cf2bee17d4117824106d22df413286f7296e4baca89803886d33e1c5dd8155177218c45da862b176e57dc2e785f5043210849188b7082ab3e1c5dd93f917621b7c2108b7102aa2e8c31a862f176a49dc5db41559f0e2eec9fc8bb10dbe10845b889071206118450c83691732446443e887b110e209441687f50e6652a45d9872709e63f3417683cb03b217142c08baf0a1204ec296852b0a4a46540aa83e7009e179420c832b22d93f36a548bb309e60da47c38bbb17321aa43328bbd1a1e0e845c547339f0e2eec9fc8bb1143210845b886df2bda4e7a1b4c42116e23e1c5dd95f727f22ec41b48bb50cbe17e410c95f522310da618e842116e23e1c5dd8a1927f22ec43138bb7223221f43e5836916fa0994af1827486d33e1c5dd862708422dc4afd8223043a178c9fc8bb102b210845b883271f0e2eec36f89071206446478f887b0fa60da416992c70f463f3428785110e6557ee2108b711f0e48c45dd55f985d24d1aaf1c2192bc557de7c38bbb175e10149fc8bb108422dc450c87498a1204ec2928749223157d643e87cb2bc748b45c553f9abc610845b88f8717762e8c31b8bb90c6a2ed43178bb7177a1b6c93bd47704324c6c9fc927716f957ce25684e4abc7150caf155f180c6092aaf6c13b175d3e1e5d795ed0e0e1bc45d886ef176e1bcc5be86d90d8a10845b885090aea2ecc2a48a191746056409d862d0c5210dc5dc8bb50a5e197c2f8882f080a4c52210c42117763e1caf6c7232bc72ecca54c575175d3e1e2108bbb0be62ed45de8f8716fa1c1c37786f1176e2ec4312862917722e8c2a48bb314322ebc2c481590a121eeca5d86651732196481a45f3847e52a41aa87130e1a10242f954a98d921b34383870b0be51086af18f8716fa10845da86310c6a2ee45d194a91732))))) (q (q (q (ReplayFast.packedGroup 6 0x194284ec21f1e073c0c8c5474380da1d0a43ad2910c350c3e187872907bd1f0e822905106c23ea234cc7c310e90db61b687090d325bf43ec83910e710db6175836d0781369e31986311b4d406e6ea857b1c0d22b6a538d7b081e36ca1b6c6992dfa1f641c884d106da169c395873986360f8a1b6c2eb2df61f641c881c30232467434c96fd0132134437c94bf20361ce4415836d2bce54ec02988ac8d330bacb7d87d90722070c03a807305d6134484e92210b4e0f0437c8f090e5201d4039802907220bac2af83c107c65644700901b06321a64a85509d8e5601d4039839105d6134484e970107c61a74b278f08ae034d7480d4317895e0c5ab7fc1c703cd5bf617584d901325bee83b83bc8d3b1a7434c8714ab7705ccadd4b11826604ec58856f98e42598a35dc5c90dd21aea97ac32925e9570608095c0adef1c941c683dca50f01849e08428a18b039401e90c5250d5bd604f829712fd5bce75d8456ade300840198146addf03340fa56ed980e104c604509780c2425ab75c6ef2dd31c8c3834a0f941e5ba409a813d146d5ba6549813318615b9e07a80b4adcb0e6c1d68d24adc712fc24d56e185a65a2a90dc4b724354c26b5484af26115b7e0df805903795b7602f805b03815b6e77795b8a77b04749de53c78cba4f1ab6cc11903214d76393905a98e32aac6384e4389963ed271bc6590cba0c8a6cacd9526ba390c31a862f1c6d390e9ae8e3d0bc24d7472156b5ad6a18d494256d78c6244823a1d5f309761d0a8edc04901c206648ed818485430a842f4558587360774b0b546bab0a50d47d9894d28d545fe9f5917f27755b56394866106321aba84fc67d213d595eb2b919eada7104c2f34e038b9e380a91ec0d924795b461c695d100be463a780c1dd1e015b3e1cb81bc8c3317642298618870342cc84983811ff95b3622792e88fe71fcc34a56cb872608dc20356c98af6358a6b9c57b1ae537062bd8dc0a7cb00d40118144a097412c09a813b15c9412e5a4813318653cce04e807305d24f92797c09d0992036a793d04b1e663c9c14a8f2ead8f1c2c38983daad8b3f047bf816f1da95b0e882854ead831b1c36783789fff1cac1c88ffead7f0c641ed56bd8cc213fa423c6250b92211a0bec2cd02f9560e36b9582ad77199439956b981da1ef23d4d5af244a0a1c3d48184a5b30eb4196815925b1238e32e96090572199447156b7864e0da443e9118ad6b18d42f656a7803e05048a652918d9a1b141bb50898962075c4074a6182923ad2528c0ed2d4d28fe51f8a61074a0eb452843df87220f7a0c3c053030d413e25880e5093e15640c2879123a220543b0848d00120292825d04b21120a64827504b85360a5c8254da385be1a7c19145c381de170a6cbc38d231d36566ca92911b2e368ab59c05d2a595ac634384cb0ca95abe0c68cb50ee55ab62db963c8b2f16bc2cb56ab808611c46ab4f8d808611c47c656a988d6355aa4dc2df29355a9e165876aa0470b1c25784690c02344440d8807242a408ab52c4cb05be59fa8ebc4af08c6475ab51c65d05815a862369170a59f072c9675223820a488ab1ec4c92c795a7e264855f09355a762d584e28c2b45443aa80828c1f183c30a569b8aaa44ba93ec1cb24f95a6625982d70ed55a5e302843ca4470b7c911400d801a10eab4ac02301195a4e2319274ad231a7c281400f85aa003ab47c47d0ecd5a362948440ad1703ac9415689899e117ab43c10125515a1625683e9091d5a0e3489416a81f503c31e56818a6e4b4aa88c1212a2149f6258927ca2bf19348af567f80de03f406d567d832a0632b3dc1c90592203ab3ac093059e1daab35c4c50b66169aa9fc53b13154a6e0208d5781d60202686cd0d08793446078869109d13436a07863882fb024c981400f8bfe4a6c001800f02f91f0e1e281c90f85330e15694d8997316dc2a04cb5872e02ac0e14c79863e1abc07f827c98eb0d548c7805f028d31ce69f83a119dd318663a8d11073632d25d0ccb11aae0e6c6864b87970e31cc1d68cc2970f0e941d08c6096f331d41d2966a958f2b1c5bc8b87075a2e82563d53f170a0e6c5ca4a6da0c244ba530ca3f14c229b2527d34704f928fe51f8a4e953331e465c4a1ba22e32c250bca15153127ee4fd8a17159e04ec5634a17826604d45b949fb943627ec09e8a16acd33c647674f8d81d63e34a0b418181da0602af9c3e722e14d2e9a58e38aa3314f40b78e60a9772064a43c811091d505e24e95f2a5370b5494d53f7acd20afa971d27b00fd2ba633c95d695c746bc0068a41802a10ea507ca0f168e04ec5714a3f947e290250aca15282e2ba23ddc7210f761c1a529c0ff2b0d1eee3dd85b314a5495628494baa28f0e94a8c4d49994233dc1cd8d4699ff33fc651839b1a9129de32c952f0cfa1a9a529c6f126fd1eee8a386590e421a9433c867b0cca1abc92a897d25c63b0cb3a85452cee521c4c193f50f75290e5d2857d15951eee2c0871911261eec53b8a7114ea290c28485c910e20cb452949839ae215ec6b047bb8b021eec4c193f68f7714243dd81592cf315ec63d56779afe15ec6b74d939b2615dc6b754878dca521ab3ad14728d959ce8088391029159c6538856f14e559ae1d08c62a5c759c4b35514792fa196439092e32ce2451c390865928054b8e39086590d4a19e48a492e32ce6) (ReplayFast.packedGroup 6 0x3c8a008c4a70092118c1f391d72c4a1062006cae3002200321ffc55b09920ffa25dc4bb0881328e36f8ca2a47f12b424f84e3247e029a9b9c661255d4cb6209928a9fb7522ca864fd5900a1ff420d4fd39fb63f4c25b8fd49fb712e425a8fdaa38b1b448b3c51d0a3600e27f1c57f1b653e8e259868f09d13e7e2e88b1b2e213e4e2be8e129ee73dcc0e281cd1f3d3dce7b98f929f2b19742ef828f0ca13e467c881cd038e074c7f14f919f2207140e78fa29f233e547c84fe5886219426e6d65b1d992d6e0409277007e3c1245dc39311752c2e5ad8b390af23732398c0f108de5a0a33bd6931e360aba169c09b26e50aee33b8f811efe0b4c24082ba8b1702447f242bb80ea12c42308e9d01d6162c7ba810108f23e0c7bc80252d561d6441084e50d163e1416f82ba8b173a74075858b10364844b5584791ef1162e258846109ca1a447c142d39efe12c42308f7b16163a7407582d31eea0b1c3988f8285a703ac2588461270a138c2d582d322ce201c080806b1cb21dec0fb81fd1eee0f5c0eb92cd2cea023c04a8f711e0a3df4323932c85a716ac080806b0a4e14a42c585831eaa059c3bd8109023e07dc7bb8f5b032a0b4c04891c4a70b01ac40d8819102e201c40891670a4e14a47aa8167005a047c7ad809103a2203c16182d52d0e3e14265956d1ef9459e230916708812c2e7bd8f7f09625a5c40288070ffa206c03b8461090e3de47c183e726924d0c34880f109c919de7c08f7f096211847b1938501de138c40d88192422204433b82cd05aa3dc47c28b0b27223deab4bc4871ef2459c8eb53918c9a3df41f6848e96170b547c282d31eee0b1c7ba82cd1ee2118403a84cf09023a748de80f724ee3c1233bcf7f270a3e0425884611ec603bc2718817103e20f440d8807039601ac585880f1efa024c04780111ee23c14bad8f852d2e3dec03a84c71f06003c2ff868b1d3a19dc07991bd27215d6e049864d1ee1459e3008f82961712b407792cf22cd2bfe6b48db10822374a515caff14562c2a6c3c5870b06361ab00c06f00a65802ae1c05708554f8686e95c320e52cee59d93e09c93177424c86568bdf125c2f74161852e0582723d04b142204f451c46458d9619142b44e418afe36da59dc57d16752f5e7238e490c4a39025e9cbd717b618945e945ef8b36159a213c5ef084d5d668a9916caeaf00fc073817300f9091e04982c50ed508ce3318247046625327f9cff327195d5636486cd0c355d4e10c922caea318a42e48830aabf0a3c2ef955ea30346041e4574fa28e33623cec3a1142d089e397879d044d4f3e265849aa47735fc2be8b2c969b0ef416e93ce942f0f2491d9238848f091c2f84a15942a285c5a68133186d3ece54b857d14252d562b78b5497c309fcb044b1b8d0a3942123cfb3048e17e2575cbe115d604f462d4aff94562bfa57ec22b047200e2515cafd16360eb457649ffae9e27fc515574f826604d45fa574d88c202026fbc5731bed50bea178b40967b2d342bd8b3c95cf5d345738135026630d2ba6ca97142604f451d488f911e1f22ba5ccf30c5633c25adc5770afe2d6a60ac39b176d304e6098c1495fb0e841cd8afc9417281c2ba8a0a9c6b15d471a574987424bba4ffd749160a04ec4ff5749827a04cc52b57479eee40940b68fb8859f0b4c167905eae8b065ca91574387424a3a5d0c53b0efe41825b1ce0b0afa2d8a5c3cb8717415d061d095a096532ca45af573f824205a2b9ec12503215cee1d6918499471b8436d8ca2ac9b0714b26416582060592b9cc1e32e4d595e11f9656ab770714add568d89725a32afac0932be94ace25992b2abab1964aea533183a24cc29cac391272951163659444850b073c14249e3896a278ab98c47d2e615cde24e9684a53711d494d5691820a5a42b49c4af2d25186637a8618ad031334b4056a5813a5a926d1c1051b452ee606f8bb888430c642105277807a49daaf3c6f52bcd56de0cb95b6a6c71bf49b155278cc2549ab9ac48914a55cce0d496d89d87196c76153518cb24d4238fceb70e3d544e19e9512aa171964a8554ab896652aa153c20b054d511628d94449e1f03a4787512b803e44aaa8fc6d72a3d4d8e36d9362aa4f0e3ca93573189825c3298bd3172a51293e527827aae5f03d4792531381ea4c4a8c4c05f23115936070964ca2db07348b65243852e490ab96c3972a6d5cae1058772ae5311f489783f908ae420c8f5425785aa095aaf9c4652be54d9e3639366926f24dc86151cf87e2473ab93d5232476462ab92c39b2e395c8e3eb8364ae430e4418d81ed07c55c7e90f8384a0a70e5c829571d865a3d4aa51c12b29455c6e8fb9552ae33554c160570f8cce1b8cb8756bfab1a216488a565d85d209ea34cc0ed0d3142961c787292d7d425610f93049e8342547a08297214940ceb2e8ecc9f8f40cc7e381711db55a462629690ae2f22347db42578976181412b5715aaae125c06d57138a9e13cc2a857118caa193c1728686a0231cac808570fa5ca1a4a423c667108d487e049921eae1b16fc448570b8b9e50cab84c10103f945a6030916902955c1e5d2857b17455c1680c8fad02e23b12b81c2732dfb0b9c13456fb82b23ee28c0d18106c9593e32d85f8ac6f0cb443854bf895e13925bec049082e2df405254a7843e13d43e596370bd11ac62e386b125be)) (q (ReplayFast.packedGroup 6 0x202c8d691f505223b223a4c15700de2504150806501420c740398071114a1d24b8248a58542055c032850b2cae01bc03a8941113a1f0c24584d302e22294450815302b2028418e88a71ffe515a453c9410542055c23080650622035401483d12b364bcc818804307ce180421f880526460a4480f48a592820194039807106ea562c1cc83d112d2227c81848a19282019418e82ed12aa253c4a9863126d11f0e03280a10722250418883c301aa01cc038806f00520d747d490451d820a440b89049202a0f440d490510f860f847f442a182ae01942858941063a0bb403a806f11a223344b382a10dc25d6c245489d80e601bc10c82788a17006c013814b02ae02844a08065063a01cc03782790432142c83f874983e2515a285c8d1114e48c415041578aa6055ca2f42a1917a22aa0abc0a1132601940f88071004e006c83f812b02961544aca85271de24bcc9c18939222e15bc43e8885131220943c2859902ae142a050c0a12b4626942a1893481432504032831100e601c4013801b0542051444e88a520fe0f441ba8947014223f4450890e81432274038807300ca250400d802705420514452907f07a20dd4037893f2d8a032c18880af13a63c1446480a1094e2364478874911d523264cf892112765adc4cc48a5913a0a8445288bdab220194039807106ea0e644a0831d00ea380446948a5917a1b7c45288aa918b18c49d448a5914e0c9c4e991949143228446c96b711d52286abc857d1251227600d802705420514065894100ca0c4405788d1122a23dc498813312c23c12150c94100ca0c7403a807300e225646cb902b20124db415088d113ea27644aa89eb20fe056444e83d12d2e3f3a150c94100ca0e344ac835d00e601d4804936d0b9a08648158d97128e227c15083d121665a5c4a791a912a10a864a0806506220bb483f88a1114a231446485c9054227b40d28f6892d32504032831d13ea27ac4fb920513e1259e4a08065063a2334039806f0c6209e411f88c492c302844d54959804e006c0a3489f847e019418e896112b2227c4b0c6270c6227ba4acc065063a08fc4f4494180e601bc13d493f81964b1249acef1130223862be88e0925f1cac1c891f8923f04ec8cb48d391a2233446993ad119105d632e865082af055c7e181cb02e9142e2d5806500e201bc013801b0a163e04b3689d68a1712e428542bba7063bc44c38065019601d403880270036052c48f9599260204ec0f88189057522de08988b6923712bc21d450b8ade164c41c880724ea10ec2858524916f15540c248b1872e0ae244fc62b13cd2276318862513e104e605d807e80cb019409c88b686c3072c0f3413980ca15ec458406592fa0d844b7807500e201bc013801b00ca22740a58eb5127e479c2db8543027224c44ec813b05773d547bd85291f0104e6038806f0036009c0a585431d6a16dc0398139113e04ec7b6857b0575227e03780710036009c0a58eb503b201cc48d413980e201bc00d802702965b142a185ab08c201d4370911710fa21ec3e5882d294a24bc28481590a5a3ef47518f55097204e44b3489d80ca25f4230896f00ea01cc038806f004e006c44e89290296227c75a893f03b2479c2a196c51362446443e88870f961fd41e4839906ea25048bd8159074604dc7de8ea31f5a12bcb70491b923624bc1ba911907323e9244ec361138d01964b780d500e601c403789612e0a4bcc7d58065139a22744a083bf29e52276039807106ea562c1cc959d138101964b0806f00e201944eb8fab20fe41ec97980732e0a1b5c1b0896f01aa2274819928f077e4d9cac8958b2a3e27cc2a786052e023f1a44ec07300e20e641ba889d2e860e9449a406592de2584038806f06c216047df854f23061714a7393072066019444ec959073625a2032c07100de25844b78fbf06c2153c2c091832732539c2b785c5260e40cc97685ab12fa11844bc83a5113a254c2bd8064a30725841b08fbf0a9e41fc83d86d7264a0354065807300de38dc13d4fbf92fa150cacb4fab86c23eaa032d2f3095e01c4039806f2e0a019429485911d463e8407384e31032205c408880f13c619bc1668fbf1f8e19347d8496186c225847d5c9c70af626aa4b3c57b22b525864b3812b03b225bc7d591830dc21c0c442878502ea05649e28960a307032c0fe854312f93eae0ec896f00e601c47d589410af624ea4b3c0cb03ea07f40ec897d06c225bc06a91290a860ee44b39183126a5c9c4ac518392de0d8406a83b912ce01bc8c18dcd02b20e9467f518380e2460c7dc83a512d1259e03889d912ce25544fb83a12df53eae1ba92f107321b647d5559d8c0a343aacdc07100de59a2a79c3a520654c06038806f1d6a517a97ec5492b310d8697e896f01aa032c039807100de0efc98085490a8e2694411959b2b3a07f40f1970520660d847d0530181aa0efc4b78ef1260201d40398939132a26341d294f32eba5812980c07500e64c047788939132a26441d287212c0a1c1c377975da5ae263a980d3011de224e44c786252c095d6e2698932a4c718c493156978732581603980712c0925ce2e486250bcd25be4b9857b12dd251e36f86e1128d5a0e327865505ca4152b2dc5771995589601a802722524784203556d893e217aa86d6cf257d4e4604c80daa70b06641424f23898e57ec3b34ae3852a) (q (ReplayFast.packedGroup 6 0x14b40bb858f25053cbe1d08d989bb315ec6ec4a5b8c6e3b040128a5b1ffe24bc16e831b01b629d42768f1f889a2d4c26c93b89df75114778c59b1db7125c2b14a5b94ce2aec6cc83a114b53b266cc83a119a13b066d78dc89d471bdc1ca8335004a44a4b12840704ca23ac1bd95e702cd379e48f8de69b4f1bdc2c4874d251e19941cc88749b4b1bf42bb91609b3709941ba86f729e2592422781669b33462c44387f51a1e35f634683c69aeb0ef492582eb2cbe12049dc4d6b866a365c6b58d73822e0dea6b8d51328c135b613294789ad724a4ae84d679c0a15f45ae4d65930e50ca6afc51712f11ce60f987389a4304640a34d1f8cca54d268ec57d2c2533560b691b493f308648bf48d182a61f0a464c67920691cd639a8feb10d607da39ac38d2801054e15d815328d9142e2bd8c0682a7054cab2850a8b0f1264327415398fe1b8459096770cee23240a98d2121c21c0c91785810b0e21f468e8d1f0fba27e48304153832a054c4688d7482a70654196911721c257acb938f1f0e6a21f425e81cb2e724b640a987dd0ade20dca9e48d1ae721cd2464c6770a160eec5908c7f2cee22bc46488cd919a346a464c8c911a2302473c92c927f62e9239ac32d222e4384af597271e3e21f444384bd0fba1fd4ad7953d248e0b1439a48c98e4e2322537c57b14dd2346196911721c25c9c43e858103b21f749cc953d2e2605ec84188d098ff59e463e4be182b216348ba4b2b97c2485a39ac0ed0e690f7e39581f107bd238613f86b0917b2164a31450b8a161f0e45e8d7c8f4715f4595450b8a160aee15d88e08a1719dc2858ccf0f861e8c6ca417d875a0cb436d95eb222e4f1443e887b110e43840e587dd0fa61fd425e95af06ca491c076817c8a1719dc2859677247221f443d87dd223631fc63e83ad244a46140bd858120c235c496c8a7098ff48e443d911b10fa1f742bd8c7b075a48948c2817b0b0241842a847a3832a1b9c1d6832d0bf61c0c78f90e110fa21ec3ee87d3176e0e141b2811323ea1e8c8e393308f871f0c63f4ccf9b36369c6d24c858d061a1406d4b21964231ac59096e5197530363418fd1098e3942590d74f0736451c6434b1d8af23032321c64316391efe3df9724963b2c842b88b1c96472c8c2bf85791ac92c2e3188b0a96472c8c2bb8b1c99072c042bf8cca95fb0c1c18980da945b033c0fa49f781ae195a4f9c9f313eb27d424f849d1e6d27d685b84a71e7527ce79e90cb094242e24f8c2c520bd27be0938b5293db467483b49ebacb6333a4f4cd190aee34820f1c39b03c649e4b8e49e7981a15dc60349d984f209d44ebc0fd0119274ea98944e9047208c66b49cd85be59724e3d227182127067f7842a936323649fe49abade20d6a4a8c31b12a10b4e10c90ce8037006c16949a580364e424cfc01b2389266600d9166932b006c7ed4993803646224c8c01b15f908ce00d8232931f006cb8a4165803605924c6c01b2569262600d8f2e930f006c9de498180363eba4bec01b26a525e600d947e861f006c187496f8036427a4b4c01b23bd259e00d96b292c3006cae249598036488a4aac01b2225254e00d94fc92a3006c95b430980360c224a7c01b2afd253600d949e928f006ca3549418036555a49fc01b2a5924ee00d953a9273006caa249358036541a498c01b223d24a600d94b89243006c4a6491580364a7a487c01b253923f600d91bc91ef006c9be48f180363d22477c01b1f3923ae00d91e089b3006c26c4235803608d206dc01b01b513b600d84ec8073006c01c48e1963e15fc6af48d9827a04d451648d3882629ba468c56f2d9123362bd8d18857715f415d48c98dae0e5482d48c183ba04cc46042a1854235ea45ec57b1ad922be6bb88ab8af6359a453d06516f51aee3e886ba914b419462b48a18bae55da44fc27f0ca122761cd91f0904733443188cd48f87320c3188c848e931984b7c4677999615ec66646438afe15cc6b1450b8a16358c2b78d5e8a1715c46b9443fa1fa43e42ac9006857715ec58e42a18af635aa12bcd7d283a36620abc01b22ce572c01c40d780363bea06ac01b2991032e00d822d297217748e240a184fe5aea03ac7132ce501ce32e871480e306a40fa406f8a5219da032c01b02865422015c72727d100a6a88816680370194014802b071a006c39283550d921c1a015d59900521514778802925fa00aa00dc06f003600a403a80712b4a151437889a5104616042a085151de2519a037d2fd0051009e31288ee803700a497e821900ca00a4013801b00de01cc77888af01425bdc83f8399028e23744ca898f2aca17cc4c89205131902864c0806503e22382039c5270a9901be778852700570aec45740298056006c014842b0036009c050814b00e601bc11f827881430194050839112820c44065801b28aa019405081f12b3100a60ab807500e601c4037850b113a0a843e1848b00523ef47d68fc50c02095cad5807500e23ef40398fad1f8a18040378ea301422504032831d01ae035478486f50a9e07c480885b31f42190c32089d71fa6039c7d881cb02f9095e4a0889f13e100a603a815700de250428582a10916134c032965708c20c7406b80d500e61d2476c8ecf1da23b1430083e70052228412b958b0d0e3b6a014c06f00e63b1403a8ed102ae11844a08065062203540148159087e) (ReplayFast.packedGroup 6 0x36246bb862b186604bc549865b1af23b0a6c4cd771af618ac2bd8a849b0b343c6e34d818af636e26bbcc33128e04bc713936b043235dca0d8e151e0633ca6bbc947152a251c6bb4d7b825e3b0c32d8c331af31bdc1328c0d1e8a4ba26bbc57b150d35d639591249ad726642b14d6987323ffa6a8c311125d30ce6a8812e955f2abc2ba8a94984730cc61145e38bc615d4a414d518df21b5401285d10cb64dac7618519271250d4697896107ea5a0a697c241045e00e2691c0251f4e50d412080389a3b09049b54a358ade28d267cca2d0b89251e097865f128e33e4957831f005600944b74d15872a4082685c7f90b8934266038d058afe2b6267cc12f29da3d9c09749478dfa251c2a74b1780ca44a24a3c12f2bfa197c01289470a331b542e88518955b19ec7da41df962e07740ef8aac915722ac7084b43a7f22d0a61cc5831c6505964dc96d502ca42921bcc16706f11b7e8c588870fea21f43ee83a11e06551c923412f8dbe04bc61c80250cb24abc015831f12dd33463c28ccfa7e62d12506ca0d0afa2a4258acb151a7d2cde2be857b166d2d9e8bb8b46915715f45b346df999e1b7c3178d770c5e22aa36fc6df199e38142bd8dd2999f18d436f8627188735e42bd8d68987330e46e48c390dbe189c6114c399b5e1b7c3138c32984330842bd8c30986715d4b054829905217aa611cdcb0af637f2609c01f23a92c2e18e8b4f16160f64262810309e6036c17494ce981f16043a64bf98cb21aba5d5d6df23aa41da5aec03705212d3e39496c70d4d2ca610a865296171ca457083da96130cd41bc4ae594f20dea4e7c6590cf21a92133c6f706ee0de413389ce95c31c4cab844f789de13dc06d4adb8d5a122a550c7132a8129e619a8167022e0d5a535c3f12885296e7e081711da9284627880da938b018ca0f49c395b650424dad407186d21d66ec8e0a904b0c549b947a3ac5a281a36fc12f0a1b1bdc1328ae882ef022c06d412f8dfa04bc2868d950a8605dc28686270c6238c437e85771bb5143637e812f02ee18d428686310a86333c53c8d7b0db618d437e86df18263a8c3d1450d8a1a2c2c0bb48238afa2842286cea302ee18c44b281770c6214342f1cdff0aee36ca286c1770c62143436d8e348a1b18c436f8575155d04be37e812f02ee18c43138e0d0af6458209bc59b01b504be09b812f04ca1bdc0bb863114b61b5c19a836986f6175c014413782ee18c4713834115c204bc0bb86311c4e0da40998631026e465c679436982ee18c4097857d152904be13286f70a1a05dc31886350dfa009409788230bc60da45948ae5296e35aa1b4c0251d460da46094823969e0da46c245e3825e05dc318850d0bc605dc31886350dfa00941b4892f199e208c188909d175504be0bb8631025e2d3c3188aa11d4630ec7138deb0dbf04ec381939f232a21f42f286b9262904be0bb8631025e21d459445e3942204dc5a4412f825e05dc751863103b730cc2bd8c22825f05dc318812f14d6350c09bc50902761b7c88c887d104a26d2097c631161204bc67997271c2904be3188b09138a270c54a8e1519e6076c88c88870fea21ec88d887d0f961b7c8cb922d1d4e0e8492385e3026e04bc10e858f0e36294428787369613446443e88250f9621ec36f86310a12178c4da813b14b926d6584939e8bc748b42f189b48a1b05dc31386310a1a36947184b2589a20b7c06d450d82ee18c431a850d1b221bf41328d851b4e333a52dc57d186514360bb8a5b0a1a18c401286f704ca52dc6b586db15c2369c6218dff155e247c6824ae19bd630ec550891f19f9143652d826502ee18c428681770c621bdc57086652bad2c262f2852495c3343c3a683a11a0a162467e4a5b82ee2c2c0bb86311d46389c6298ac31a2a247c70a4965a8b2310a286cd430aea35420bbc1771d821bf4570850d12ca14347518c471c0e2adc71f86db123e342a286c50d14b618dc68e4a5b82ee3b0437e8a5b15c3150c6ca4a5b8dfa18dc2868ccf164a29d436d8ea3181e584c48f8cd08a1b05dc2a18ec082ef14340bb896596be15f4703450d8c5614340bb8b5d0dfa15fc8b0488583e60c6c1ec450d8dee18dc01288850a1a36047108265296e1b6c67c8d6b153e379c61c450d8dbe221437b863702ee1bf4012826512ca333c592882314ea55ec60783351ad6296c2868d8894b751148d04965804a1bdc13294b71ad61b7c4b28a5b0afa30ba52dc6df0afa2a44abd8cee92cb2d145708a0d123e2c22442c6370dfa21d466786371a4618dc764450d8b1a14341bb837b0732054491b452d8dee14b243acd751b351e162be93f08a5b0b7416f8874874f48b4873924682ef05dc37e8d951d82406c012862b1c760e9c1c8872b03e20f741f183b7063613b406d8e0516a6166c2b78e2a874f18ac6aa8f2f1a1105de0bb901a86ff15ec541417784ca18dc76086fd004a05dc1c8872b03e20f741f18399076e0c6c06d8369199e360477d8d890b1a4a3a1b4c39103e21cac1ee83b706d20f8a0bbc1771a7e05dc1bf8f2f19dd0dfe70581779d821bf40128a5b02ee3ffc4978551076e0da618d84ed1e3e036a0bbc17703c315ec69741779d46099437b8dd91e5e462c44387f5110a1e1443d882d10fa209436d863712ca2fe467c813b06d214246cc81e1273e14941928399074e0ea4027837f02a2)))) (q (q (ReplayFast.packedGroup 6 0x3712572c26515c929be5608633157126ae6ed83d8801f003c8708550825b29bc538400f801e09f4116800f071a3d342a8400f871a0c2c00795d1135604b4134827899975a2c94180df1e7904b646e8550801f15448b388bf04d6480411e823f06160c6c77d838d0dae1c9446e88ff29121b1c36483570846051c01a811908b604b41e881890b7e3c8438a856501b624dc66589f30c82003c6b18ed6801f12ac49b800e999731ec6b78ccb1ac253ba007cd6321b2434c86d907101d6003a6b1cd831ac2358c6c5cd8b0bfe18048644d8ba0d617f483a4d63a1aa42f42538f3e825b0e3447f86c906ae08f40a3811911ba00d422d823f0846480477d83c3025a0aea6b0cd6f1ac616346b04d839b42360c2c68d8a825b04b48468ef71e3104b68468ebf08e604b28b3d1050aa1457e131903b01b641fcb63503b990a098c728900b892a036a7a6c725220a23747fa49f789fe13144b480d313ed04b6233903b201604b47a65147a576195a88fd06b08d641ba88cd6b10ca1444e1728290a1fb1944329809d01ad43e649b88d0a1db0e3439283e2a1cf48241ae41659eb2059279bd165066e3cda870c38d0e4a23fca4486c90e724a941aa50c5806a008c0a350b7a5020d7284fc86b09fd3bee1c68efb066a41ea572c38d066a1bdc5725027807e00f47824ff584f65bf41ed4f37ae060f6a2fbc5f71e6e11d42378ece9e6f3b6423890bc8e731cac39c4ebf9e6e3c64813812d1fe924de49b909f1d7e3b527c9d2650782376c1f14df78d9a100a5aacdf70afa2d526fbcdf716952da67c98b68a13f4c2c2318ecea13b169c83fc0d90781040e0818500a0f70d541ab805f227541de030943720c300d40a345f7a1aa3b5423990b8848b17dc1228f0b9e160d72427c84f0e012b3ea098acea09f23bcb6f5049ae825d149194c8b99164d3a815c2192631407e1d6938ca037198404d809727ee0af280ac39516652ece2bd8bb2a02303ac03f4b47967e2d1c21b8b1ea01315dc66d4d3da81630ba1d1c57b16e5056e1d1815b06cd2c7658e8ad89a5b032406883228eaf1d5c3e283049623157c8f74a95aa7234f42bd8d2c8f4728143d1482390462a52500ca011622298a803c1691d6925ae09d896a9fd70f9c7d44e479c8e412c54a4fe98af633a25bfc543166526c69d48b7e91b323644d88ad89fc70b6c1344a058af615f45024fdb8af62c0a7e9c57b145d3f1e32f912c9a2b1b5c68a4d299a7215ec694452d85b614b27d1c0f11f453f0e06f92428b2f12c42cb4c2988c230a27a4c0ef1e910c5e073831687df040c1f74fbf86de5cfa7d8c067236d31d619a8c749f5f13448af452f8dda14ba41bc1d1106d3eae26097289f5311ac9844fa58dc255e27d0c2ed2de93e7624f90c49ed303b4b3d45c38396170a2cbc1cb0b2d3d9e1ca96a69eab07448274c2988ea30a203ac70d00e93d260e595f69e770254adf4f1fa17a431c23190d49e1701849404efba4da05a419c90089d93098c18382729d4743ac772846721c9391647781bc9c8310442078a7c9af70e948594681a8020c743408d7a9c7f10442078cda9c6b1f9428a89789bf70cd437b826506f61b5c0b18dfb1251388e49792651ffd387e7ae8c969bab08f4030835c95eb37542be856f15e9375664a857315e5369e17b924695932dfc2be8ac89acb08ec188827c950307c4aad811920ed0d6e2ba857b150109066d2823f1f4e1c4c1ad82410b9e1b546ea825f1ac932766d38c9c9b9338fc3138e44995337246544e038bb2538a6d2c6cd066e0ce4490948c9acf04640a54c53855a43b261dce1f0c4e388a5b2c57f18762d92120c2411c052d965b2862716bd106e5988c530afe15cc6d540198032200420d4cb3825e32bc3138cb298a72cc4a174b499b4a2d2261dc62b0c62359a5fdc32718c92fb655d8a4b074a299a51ccc53147230ec5fd92d917d91e163c28ccf0c622d223c2cda50c621e12630c12f193a18c464c4b7996f231826dfcdbf284938ce6778ce18af633825b3c627166f2cdc5b34e3189121aa2713d5250d512d3e18e827d04f64d1c17482e7169d30b62e6814f06ad30766168c1c9c4335242bd8c931c1b34dc1cd8ce89bff52f46464c979bd608f41168c969bfb1454a72943c9bd70e5474d835d028624d26f3c06506b5325e1ca8065126a0d5a340c31d28020f0434082632bca55aa187c0cd019e07b41e0830e967b2cf42be8e40948f4f7c2be857b161d27f6523857d13f92bde57b8c969bb703340fb49ab866e26aa6eccdd9191215fc5794dd98afa15ec5784dd58dea5b3257fc40d15fd142e2858c089ba718bc31a8d669b97530c2e24dc98aee323a6dcc6db0e352d267f18b489b4f15ec6474da58afa15ec59c4d9b8f921f4c8b54c97992e15e45794af78afa2bda6ccd117110e1fd4af584bd278653040e596b89aef1b846bb4d91881a37526c4d17b1a2e05b49e14d7b8782033413194ce95f315f457c41538dfa054a6bcc13b279935de1938f0a8cff19fc22a861c9a47033c1914c338166578a549d4f7028d251e02d805f038504be549812f26d608fc4a3862b1a4630cc6184d239af6251c315812f26d608fc549940898673b0c32d85d10daa1bdc13292e92a260fc46914947825e4dac11f894703b62a4e6198947025e35dc3158a9326d608646bd936328363844781974a9527) (q (ReplayFast.packedGroup 6 0xc8cb0f441b88ba54ac75f438d9b9218ac3188e3a82ff321430e410385224462032c38d001e040c39c80652aca0c74a0084f30a920e64354866502fe30b463a802d09b2463c08e856516aa04bc8908b3c82ff0e340329401001e0c7408184f31c4d0196032838d02060d7411e8d9706ae388c45f893506721b3c20d84992c8901961c681030e721cac00786d7089608b411b817f11b605047ff892f03e224b403283b704e2036c27684450b8a122c2cd8d7501724674af148db889608fc081800f02fe0d4410c838d0e56150c83d8ae511b60f6c135837482ff040c7118deb071a040c395844b02fe09c41ed823f1ad938c610c86809bd70e34081872b089605fc13883db0e7222fc83f895504da1874240800e9adb086446dc3990d011cd622f89f322c105fe081838d0e5605fc1ed83c105ce09ea340ccd116922cdc9028b3c82ff112c11e8103028e047408c838d02fe1cac2db911e8897040c1c6800f0dae459420386c90d9a388c549808904fa0e342039265071a101c08191650d9e388c39583dd09ae16dc0bfc5650835040e1c6800f1bd608dc2258d9702fe040c18e94010d021cd2081c44b02060e341ab86c911fe153a081c38d08960d5c19c8deb046e365c0bf823d126a08b4007844711b6040c87c92651f6e37147fa49aba33a4532081c00f071a37ac1168237047a112c6cb835702fe24d419c88db0d92111c36681030d9a26ac06c830b1f6e5b1c7fa893f2e2126ae14891192d8e453418d898f2339040e223810291b71b2422386cd0d9e236c3b9907f21f24db48f190fd0e163e4a46dc9ab088e040c46d49ab861626aa46dc29122321c2cb6383dd063645640c492a90a81040e30f8fd104d609b477b83d907e6040c245444b889644142a7800f1bd608b411e844b166605046b6835111b61b5c4cad2e11329236e46d80d69adb175c6b64d5f8bba43f48a78686889737ac11b838d001e05fc225831d28021a0439a844a8d030c3c83f868112aa38c45a7444b9e6e37ac11b817f045a2ccc0328d5f08960d4411e86d71b7a266447584d707b243b484e86fb1e2e158a805c5dd0cad3cde5998dbd1bd608dc0bf814106a208f411686d7019614e40ab4dc5890e09ea6afc8bf1bd60d44116823d0dae23747a6854e9283183c642808b04f523ae80b85648b3f125c2cf44938826384a225c941117e37ac22588eb06360c2c2a788ff0d8e36f46af80db09ae124c2b44941917e37ac22588eb06360c2c6de8dc512812d0ea138e1288bf3b6481881711f89112e2258b431e6e402c46e908d08bd402e2a7844b968622fc18d830b001e112c06d4b439bd63cdc5a1854f001e08fc138908d25a22b6a5a1d00b0a7237ac45f8f37168624a2805cdeb061609ac11b838d047e22fc79b892922560474805831b0a820624868831b06160a8c87386530e16447e93283dca1cf132406d5061a8ba1c0a805c6f50c3a15042688f089e6f37ac11e90609bd7402c36b838d06ba459436486cd066e574445f8deb2c02003c0458f3704ea197415c915f08613cde8b286c911fe153c00791650d92574445f900b0dae0e341ae86cd066e37acb00808b088e09d41088f3704d25bf417496c70ca1402e00791651bd61b5c1c6835d0d921b3419b95d1117e5804185808b11fe153c36686cf001e111c8058487080537ae6f5827ca1c32a242bd8a969bd75744185800f22ca22fc5998deb21c20c6c2248f37990a5982214c4c525a1003e79b800f071a1ce416ed2a5011a014c1ae400f801e10a416e90e7125a0cd436b8c970bba522a873c2dd212f44142a942dd88523cdc4978fff05ba003c496838d192e1ce484b80350a2e036c8cf8fb70b3a1144987509788523cdc4978fff05ba003c496838d192e1ce401a851701b63edc2ce845116a615044b486c50846538a7fac0230d9a1b2436794e30a8216948a64ef784223bdc17486569e6f003c2a986f111fd3bee6e68fb89b2336447034baf881e10445d74987928236f22fbcec7197110a621495cf0852003c37c83351666261c1c6872b1b2e30b484183e30dae425c2df85f70c85261e214800f0df20cd4ae8838d20f609ac1bd44299e6e08dc79b8b330e56003c1c6817f08520f8c77c898706ae1b3c3648339066e32e4395800f071a24a42298ff4930f2ccc214817f1e6e017c1c6872b07c63be4007822d130e3fd437a911e885305fc214800f16660e341ab873906163cdc19c892924ca1b24367872b071a0f7406d8ef908a232e2214c17f1e6e4994185838d166608fc02f872b001e15141ee8147006a10a44688efb10da17da79bcb33001e439c45f91650d921b3c1c6835d0e560f8c79b8ec7223f184465c50e7a1ce0c2c1e050e786160e341ae916516661ce445f86c90d9e1cac00783dd1d8e32e406d845521c1357e87390ec8c231b5c13e805f06a208b46af861104f53cde1c68f36a1f30b9c1e050e7a4ca5bda870d16504f20cdc13450db884643e2846d07f22b25bda77ccec72b023eda717d32509f52d862ac8ef88ae72d842b98e2e9dc74234771846708e243a2846d0e31dba11ac86f4f4d8bae357e9ce8d5f00713c8632c96589e33312c873400f8aa244140078e230a993bee2df89369dc73b7c2318ee29def4ae432a83c12d8d3afe3b3914682cb05949864dc58926036a6b7d11f1d89358e6dd8de50b1a) (ReplayFast.packedGroup 6 0x21c0328e1f010e03541aa803707fa47941fd88bf046e591a1fdc0d5006e479404383fb099e145c2249131090209ea28bc3fd00460d5426780650dae20a452491312e22117432e86f123aa0b740fe8ebb0a2e09ca414c4530a991d3611f964e87f7035401b91e507fa008c0438355099e0fec11b865d117627621fdc0d5006e47941fd8023006a021c1aa84cf0dae154c22384490df61d3452491311d76475413a83512a050d5604e83f9192d035655980d506aa463436386f11b7a1d362b184d10b4d14965c38c2d16f2299428485c9105214921aac0d50be60194559808713a623e46ea842b07ea0fdc1aa82370e9a08dc36b89570dde1c2cb41435581aa274c2f98087156623e46ea842b07ee0fd401880370dae0d543648707090e1c2c57a827d2d060c4c642497d9a0e354c1cd8caa91f301945578e9b06ae08b411e814112fa23e436387070e16429c67fccff0c3e348eb8880d9020533fe108865492fb1b1431f87072cce25f247cc6d708061b4447c8c96955f019436786c90d9a1c1c2019667192d274e06a85f31566021c21180652912599c64b89d31c061532524c0cd019e1a1a4e9c6d70a9a273474d8357045a08f40a0863f25c23afc64b463f81ae192c31f80d11abd273636786cd08064b8464b49878bba22fa4bcc2df0645145e1a881c281ab019455980871eba325c01b80d5214e08dc36786cd0806153c2a9848715ea3b2413e8313130d03562a785171566035401b897907ee22fa4bcc5dd08050356559806501aa17742a9854f29c61d3624389cd0d0e348c527424189a2434434382e91b8903560118035006201941dd8ab30cca021c36b85fb0bb2154c2a782412bce149c28b94e312f21bd413184872d0603541a889d30a82160491085550e9a33fc7108dcd1492373c55786311b5d38867e592a11f9133fe87592a121dd1d363a68dd081ab153c28b8527004600d403283bb04fa43fc89b8fb70a82160466090331c4e0352660c74d1c4131c65c38a99185a1044a2e96b491cf239c86d4a6594ca33fa3a6c74d15312ace043809d192e2ac624c8dbc95571b9c38d97231129299663883ad15563302037c3bb1e4e2b1c7e790f121d64394879806f1e8d29265328ab3149257ac5584ef98c3a368c13d4ef78c5e18d47024ebf8de23cb271bc4990805389e79a8ecd20a242ac85680472b5922ee2249710857f0afc45d8e0894d319645348d498cf200aa546ca8d1c2527de4fb90da985b3524a7f83a1074a316a57ac27d1fc609e254ec4990a36100a506c03509322664b2248bb881a10446eb42bf881e10446da4087810e2ccc2a48065057e209445d8b3b13fb28fc4fe8b49167a281452393ad02fa295a45dc0871666152415f88bb046e42dc04480650cba150c93683bb153a1704ac142bf96660afc36b935c857f01941dd8af5047e0afc51f88239f662834411863121652f5eaef817c960f2b0455f92c715710afe57a806507762c1c3088b3b166616ac043806519461c0c44387f5057e09c413684890902426c8599067215e408c85542bf857e07641e48a4696ff44ac0b4438d871a2f5a57ac06506aa1b3c57a8a3f26c230b42b28581140a2cf45a48a4716762dfc7978a5696ff2cf49778b3a960f2dfc0434af580ca021c85b808914de0d741dd8b330a8649b454ec611206529beb77913704f9239e136936c857f40cc83d8351153909163128ac081ab118487590371dca3f3c0738085062e1d3c878880309064d94872408781aa0b740328087216e08fc10c80ff019e534c07e8b330dae09142a2872312ae1c1c3648357218a50dc79082be91b7118c87245bd88d2119487142bf88ba236c5908680848b1544616908311a2108c57a90af216611bc8544235960e29ba06ac0650776035400e802d019207d40a388a281ab019459986d701aa08dc45d928100b208d4b7785c12d461c541898e36846b22ec11b928100463c2c85386cf00ca0eec59982350a8a1c8c4ab926d08b60aec49b85b3185a159475f4235917608dc785824500ca2ccc36b8073250201641dd870b0b7a0afc13f82350c2240cc59d8a4713fa28144738a568c23291c71083a51bb108d646885510a7a24da06ac065166603542db823506ae1b3c19c818d0aca3be41dd8af51df64d8211ac0d5046a2ccc2e089570dae416c03296ef226e293a11ac06501aa28b459985510c2208fc11a835525023c2c364802328fa11642fb46119666035426b855121061b5c2e085bf20b6108c03288d10aa20eecb77913715ea3b8c3088a4e81ab019459980d506ba0d5c11f86c90672389c2a28723231a05a44ab8eb5147e38c2713c0d506ae0ce41ae822d047a00e459985511f6e0d5c36486cf1d6a4d842cc853f07f2150206acef70be641dc15d8ef716661c8c4ab854524da01941dd8ebf2de22ccc71385b327f2055c61680230aca1b3c06a4ef79d8e154459980651dee053c8414ef787763afe57a8e3ba0664d82583c6370c6a2ada57acaf51c420eb45834e27926e45242e248a39eca025c04c8eb5147e3c1c4514a0b877607e451f8f07141537ae06682689b930b7482e80fd2d4535b62a685530de246325aacb790c522e1a572c459207e415c06c8b2894d346ac2eb93510cf2550a46dc8db216642ac23490ae91b72de45c386291e3d22fe32c950b0c9d077e0ef8a688897))) (q (ReplayFast.packedGroup 6 0x53c22583950c2208fc718414f86a2053c2f98422842b5bc457a414f86a217cc2258065010e0e4c1ca8713029e0d643668337020654bc2e682150f4e18441dd80cd03ea3c1c854953315a108562298fe504e5053e1ae83510a8a112c032808707760e4c1ca870d0e260d3c308814f042a5cd490480530b8a051c046811d2bfe530a10ac49520ae0fea0a7c5450c220eec1ab814f042e194c10894d50429085e22984c50bbe5c420a7c3bb0a8a18441ab8217097e186436585b30b7e053c93685651c751866328821109fe041413942178c92085c2294351acde0d4212dc0612081085e32696b104b6085a1a8c44b010e0e4c1ca871300ca1d346ca85f706b21864572803706a117de04383930e260194366833702060334a9785f71fca09d230cc3bb0c220fecb9a8ea2892b12fc07f84fe88a3343ca998ad28897021caf0806506ba5bac1ca842311a20eec22586112151112e20d8b87082230b220dc2bf19a239042078e3f082218d420d8d272b0a2cba224c5d716364ae432a441b95e232445228f0118d90fe61fc83ad074a32f21fccc59074231b21aed015010d0d4657283510bba106a1abcee308ba116c06c80cf006e112a1aac0d70c7e026c87e4351a0ae2b941fe84512e210b7627982371382122a11bcebb229e524a06ad6eb0aa1021e06a86d726ba021a0bbd13f249e1712043c065077605dc06a8087046e3a6c1ab8219045a08fc11e812b02820d449df85450a9205a4211835d07f2325c8a784590132027406492e106aa0b74322844887f3021c11b80d506a2152474d823f0846151411690a702ee177420d8a9d00ca0eec043823706ae03541a885491d3608fc9df84230a8a05dc11690a70bba106c10c812b06ba1c8c30c823d028246741fc8ee3092a59c230cc2dd1e32294c6e5449582ee01941dd8237214e021c74d8357047e03541a88549028215140b4821902560d7411685dd0836108c39187070d8e100c8598495206616a42df90b11dc6360c6df86251d41112681981b30b6e16fc8588ee313e635821aecc2d170e2c84208852486a3021c11b835702ee0d441ae81410df63a6c11f8065047a1b5c01880cb0c310d5646788d511964814463435181aa150c04382371d36019411f8219077605dc6ca88d118e242ca11bc08702ee1b349708c9700460d5422483370672055c0bb86cd25c2021c64b8023046e0d4406a86830b6e070a341cc5323aa4afc47c43558d920354b74835487f316fc619435587f205dc36692e106aa36942a84355810e05dc36692e1192e008c19b835515ea022c3418499176212044e6468380ca18662ec92688bef25e466382748bb30eec6df8ea1191640bc6e386311af5114e52484528b7b2afc3338ac488a725e422582e904e50fe604381770d9a4b8464b80230d921b3c06a83f90892021c06a81770d9a4b8464b8023066e150c1aa444986a208dc19c89aa86ab2bd44ec8deb05b905de043835d06aa0354b7584490bb200c4043817706aa3a6c06a96eb0dae114c13682710c3e187436389410aa1145e75086311b7d114e018808702ee429c06a96eb06aa154422981ef0b7e05fc642848b04220fcc805445381aa5bac1aa808702ee0d5c2a895e90282429c74d8b7f047a08b403283bb0b56065436b84530422145c724900b0b7a0fcc51f848b23ee3b348128fb9208e3cd228bc0310cca183c4cc85bd24d228fc6c2445380620eec2fd819504f6187477c82df0cca122c9ad83f3037e46740ab858108a628fc76690ab215e42b47ce8f3482ef021c0bb835d804a325a0bbc35501aa5bac224817706ba03541aa808700ca4db4135835d26da09b4b3082e900620ce40b483bb0bf616ac0ca868311de391475a8a3f233a126428b8ecd1eee42ac84d90ad007e3c3a28bcee5206e3f3c98f8f8882ef0d5406a96eb02ee1126224855082ef0354b30868326da0ba401883552dd615440bb835104fa01941aa833706724db404380d52dd6598417480310d0623bc2a885fb0a2e1974189903a8b7b0eec22f9033153230b45c386311469145e3328023006205a41dd81950646368c07b848b037e0fcc8ce81570b02114c51f8e271dca43bc87590f11f3a3d1a229c3bb198240ca1aac0d5010e151403286d706aa429c74d83572bd208b411e81411c6a145c64b919d012e032406881bf064616f42278453299d16f606880c901361bd42fb86cb0c3e09b42a189f68a2f00c47a64355810e035437a833700ca0d5464b85170192113c16e899d08a747947fd4355810e0354af080230a86114c30c86cf0dea151436b842311761904992871521b6239c2da8dc906aa3b1c2a043f9aae614fc2cc8c9707f237f228bc3370d9e325c00e80971eca32e449c4447915a3642222c0d9077d0356043806501aa387a1aad2bf2acd03562de83fd1562111c032808701aa0d54222851695632ac42de83fd010e0d5401b80d50c9e402c32e82912a6e10c406694ce956316f422984490a992abe7028e0b0cce381a28bc023006a00c401b864f2016197414880cd23aa145c2d3815693a7121c57a48f9819a293a46dc6c70d8a100a45dc6cf1bed20a62938fa88b7b008c06a80350bba2ac4327865d2016084401b829100ca021c06691d50a2e146c20195371b8a533a28bd19d03fa06fa1fdc3fb0b7a437c23790e887f743ac46d90f081ab) (q (ReplayFast.packedGroup 6 0x10aa201c06f08a21be4203870d066a3a6c806835d00ca5bc486284030836149429585170cb22d3481c8163028e007463c896e8a57196432996e31fed106e19a8e9b0835149613083bd174240e228bd7350a2d11460378407066a3a6c806835d0cb20194b7890c508061ab4295801f00a609e413085250a2e19441de84508a4b1c3437e8ff72d121492295c06f201a0cd474d840706ba1bf403286d7028e5c4c08b870d0cb214ac86286ad0e1a1bf47fb8ee10a4b14942a8452b969a0dd2292c48b04de2fe228bcda304f9100e10887732a6e100c1ba4495a1fa026c06b85870071114eb2892e108a3059cab0441b866a0ddc032900d2496106a225d2052ba6433220dc37b08074d54139435d80de0cd4032835d072a3a6c20186f704ca4ffc1bb8a792ca237ea201c06f066a0d7474d8219025e106c037835d066a3a6c201835d00de0cd474d822d2252050c0a0812f00ca0de4363957302ae160443a938f10ea38cc37e871f1d4e07845574379866a019436b80cb2ca21f941bc4403845a0864894814302820cd436b84030db24d8c3f280ca880744a40a18141025e0cd403286d70dfe21f443d84f5105a17a42f690cf0b8e1ad420292e110562c5c0ab899909321604201842f0a563894694974919f5106e20d88451b7d106ea14856f1b810d76037833500ca1b5c1ae86f704ca0ddc2eb96511ae2522ca8783bd241a20ac642923c87fb1724304435d80ca01bc097870510f6446c4418747167a291c5a48b370cce53a4a42835d17190fee657862b19590e4e1ae8b050afe336a1aec57d1fb50d662bd8cec86af0bb4a1d43559e9e1f7a1a7c6790bae4f421a6c113106d0cde7f48cf685bb383c2bd8ddc847f30b42bd83f883bf448459b8667169105a6704857b1bad053e3488b68823b36ec2bd8dec816313047e64087a0ae2b9401b898680df01bc0588087047e42143668358810f053c0438393072a047447a80b100ca25240ef85490a8e07e40b484871d6a063450541df823a2524037814f01620d3c04386d7066e121c0ef8543045a08f41a686fb05b90cde08e894900de021c1c983372b8600dc1f98986866f0194043839503f20474058834f00de0eec1c988a303be08b449481e392c2261a0efc359066e2bd20a7c11d069e01bc043870d0e26053c211946f047e2bd208ec0b1069e01bc0438393023a0d542a3918d0d920d641ae8489023a01bc043870d072a0e4c1a783550a8e02c48c686c906b20d7423e80651f8e15241dd821903c61c4c859835707f609ac0fc92d703be40921fdc6a72cba293a1aec70d0e263fdc10bc21729290d5e0328087072a0eec058806f023a0d3c1aa85490a8e46347e386c906b208640f181f902d65d1a0f1ca2b185a28fc5c38a65026a149420983f912fa33a464981e31a6d0d56043839500ca0eec1c9834f016201bc7e3811d0c221c4c3868b33255e00ac27985430cca085c2459495011209bc1ac90b3004a24d445d849921520eec1aa934b143215ca1aacd0f25ae22aa10bc9032d1200dc1fe88be823b01bc7e380b1069e021c1ca870d0e26019408e918d0de21b241ac9489042e18440bf83bb06a905fe952827102fd0d56859835521520d4c0b58efa86ab0d5476e846d21bd0d5623984651dbd0d4e53888d314e90d4615f8ef70c5e2bfa08ec065010e0d3c1ca88d1023a0eec85488d1083604765aa8c2d170e10441aa40b1869e021c389835301620d4408e943513a504760438395023a02c21aacb7915322e1c4e8945d250902c60438353069e01bc03283bb07260e5438986d72de20d742d5835108c21524957802b09e62bd4a1c826f2a6e199404485430902348437d8a930c9202c4308835507762cec8578d0f25ae27d46ef4355a1ca41648788f472132013c0728f15247d0d4604383952de20d4c1a7806f0e1a1c4c63c958715e90d3e043870d072601bc22586792356273c10893808673015c04642159f4e108a0bfc4f90d5d053e02b848528060232037c14f010e01bc1c987132bc205fc116823d129225841aa8d2282ff57840a78087072a01bc08e83fa829f0d740328087072a053c03784870a921c4c36b88f32bc205fc1a9822d047a0d347a6834e82ff57842eb80870e260d740a7854900de01941dd8393072a1b5c0bf83590d9e1b2419b83392d06259c1f995c314de17347db8eb5147e27f47838a1282ff57841ca811d80c24314215406f810e053c03783950a922cca037c065010e0e54389912d00de047410c86110d01047603783fb00de01940a780870e2644b41ca811d0112051c3088b3b077617649fc858121664a3c1c6411d810e01bc1ca821480df114c0378087029e1c4c136808b11e612040bf406f810e0e4c0a78713225a0d741ca845300ca175c0458351011223cc08e870d06b20d5c13a8337067224d42a186650c2e08440b48a0d2e7a18443d3848908a216dc0378517167511461dd8f070b8a11445a88afb16322d2c5b5858124aa3eca229c0870e26053c1ae811d225a0e540328543069f18440b583bb1df6208a08ec5d70e260e4c1ca80650dae0d3c1a984530112022c0a3835106ae0474307827488a7175c479827904c6084427686510c2e122a1fdc5f706b10d5e1a88651042209d21aac5df06a90d46a978322829f053c04383950575085e8a4924f19f211720a7c065010e) (ReplayFast.packedGroup 6 0xaa290d3191385108643e88870f961f743fa9048872709fc3a6402b87260194210802b025e077c4e18a4727521bc432e8b3d2472221c3fa887d0fba1f2c290857d2092336a290d23910f6446c36d8b03165e0ca49db87430a421d02210c065138600ac097866d2632087421082930afe15ec39a474d8cca58223a1c84b0742238239acb3d160a23a447686db10960e843ce942d058a0a1c977912101da47ec25e81cb24b11086210802a8cdb077c52346699802102e9d48b9a848309fc553402b966600ac336840b0c620902205c1df0cda0da420585fb1692376452386e10e0221ec443911b0fa61fd4334899b0e3f15f4472466da6d61e14205806503be15fc2bd85fb1692376452389c311da1b84380887b110e446c3e987f50cd32cf4905832729c2345ca6083a525aa45ac33681d516ae585a205c1df08164dac37e916100ca376452389c3166e1b84193910f1396482c9ec821d04461724291887d10e2266c59789970fba0fac088819d22de305471f440ba6d62d9403281df0e3e15ec2bf8b491bb22b745238b3711d223b464d8543064e4c6410e822313964f642e48b3f0816129443e888310f624cc43887470fa60bcc17d85110d26056c33491c08e3f4dac0a9840f13962cda37dc0ed19a900ae015863516ce078c15d402b80562cf228bc65925b900ae0ef86590e4e00ac1fc91210cca598c91c88870fea21f43ee87cb00ca270c4a58b99159a41245c5402ba47221ec88d887d0fba13d40ef865926d615fc2bd8a2b224219940158153134e1adc358827f070a2c12171c65905c6145a1fdc12f07f5184632c88c883bf077c59945f395062a442068a7486a739041a94421825e17ca0efc1df07274dac66841df88420e4c09795d10e5617cc1888f5107323f9c0ef8b3c8be71bec4e144f18c224e1a210d36b19a20e4c210812f0df617ca210c72b1eb210841c78f510e7223f44b784f11bdd17ce1c995d113850e4e2f9936b0f0a0e4a37dd3a90de32b3c2bd940c87274dac66886fb06d24ea403286f11bb21b84380910f10fa220c4fd87dd0e8e0e3c471827f072656bc59e46fb8be62d22378c0650be6517437f887d0f961bec378936b19a22d244e58b3d140a4ecc2528a7c8df74dac66885f300ca517437f887d0f962d2459e89c3166e37649d989cb294a3e942528b2e8de3283c51b917b1499186618d830b2ca6036a307cc2f22f632622f9c72b26d60c742f98659255e1a9c33c86fd1ba623422f9c60f0be619e44dc460f80ca4dac59e8cd10db6183c30c46538cb6194a133c33d04cd1b663958d0a8d6b0194807468388ca1d0a340c0ef24f9198e53c816a82af27940ab465381b23e7a322c19513fd18fe0e291da8be717cc2108431063a549c3c582768c2313d430845f396660c7439485f309e62fe2308c63f294e184231fcc27189e5d4460b461993f62b2488789c28c232f645d697511779183e4a589c28bef196435345f3a6d6054c0328cd113862cdc9d48baf139517b6a53887c8bbf24b477880da8bb31b8465045c7a75216f21a6c4bd069916f65de857b1791167e27989ce8b0f0b2ca6b441b8836114a2b9c93f1ad514ae2e8865b0caa2ab4399449584f20b6c89b449381b6114c2768b530b36106a0a0c31d0281106e8ce8c130835114e0f8839117551146a78945a883707c454089ec861333ac09d8a5885734e541cb859f131e0c2414682b8880f36dcad78cda86f3198c36a882686d301944e1435d94ca2c8421b8b78848336cc2be8b38846f02ac0568c85092908b6395871483c719646a4418b83aa4c5a0a1c73305c20a4406c8fb48283197c95740d7adba4532043c18b1ecd01be2bb94a880cb021c06b86f500ca01bc19a826506ee594404386f504ca37ec20d40d7810e01bc37b833504ca1b5c1b440cb81920232043c1e3072a019436b80cb010e01bc19a9129080e050c0a0822d132a3d7406b40878196078c1ca80870a8a01bc89484070df2050c0a0837924d1032e0f18395010e019436b80cb00de5b2c19a9129080e050c0a0822d08a6035c64b823720ca373a11bcdcf0de64fd478b82370e1633fa065c1e3072a021c03286d726ba01bcb6583352b9a44a42038143028208b42298c9701ae1494934899902ae032c24c9589092615a40d681a90482114424085b30e6a4382120c24101162ec2120c24106ba084472445258de65ba2249c423227e236a15fc5bd1581078e15f81e300de2ccc2a48402857f078c2a28b3284af0afc12b44038de61c1c391854c86bb09ec925888c847b124c6f04217804209a20f1cb3b010f021cb65806e82c70104b544087abc20d74043850d00dd021e0378403010e078c11e822d066a019436b86f9132a0dec1bb85dd02c6594449441e386ba100c116823d03c61bf42a886590a9e5c4c39382170055021e201826b00de098411e822d06ba0cd436b8525132a021c5508ae10cf619242958d6d09f214fc4d180da8a570d74201826b010e0e5432c92af1665021e36b8403047a01bc19a822d0a4a2654135835d0cb21bf4032852b010e15cc63a80d720420324b3395048ae71b5c32c903d0aa616d4b2c452b8dae100c11e806f066a08b429289950bba09ac130835d0cb201949578e1f066a41ecaac452586ba100c13586fd0aa21964957854e8a2f25bc3284451933238da0f1c94903c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbb4045807715ce4d0c7c184531eda121c2408f791ef617943008e3882c312ac1cc85ab220a11844978161025e3e0c50a91210cca53344ce844d277105861e18ae71eda3dd47bf82c701e2058414982fd0f8e20846888f8282c33dd47bf80f1076e0f0c3d38f0504ea0c0c95c81ff02c23dc2166c15d029e5b0c3959167220a0f0c7ff8f51059a0c74249837513160f84a9b803302cd0b36044872b1ea20dd40b38033049609d20aec14f2d86459c882830507320edc276837106220c741e883cd12a205742788b53118e160426884cd1d6a4ee44be9363025e4bbc37f85ed144d05768b396c3029e0c141b88951079a0f4418d831d06220edc2768399220a05740978f8308a626720aec4ab08c22b9c72c8f6d1d3a3dfc7b1888d059a563c530815d0dee52d2166ce5913160dcc0b3912b1eb641547b58091038a3dc402082cd2d150dc60a7827a860b1cac88283c31ffe0dd47a8898b060a0c741b883e109272b9c4f08a151c8e27eca1f89c287c30d7c7b68f771eb60f847b84371854609e2182c72b1ea225241ba414fad861cac8b38261029e05246a8825dae42124a0a7c26104ba16ac88284610786053c045826f04da24bc27680db09560dc418181df15cd0c0e7ba8f7f1f0603c43488d11103e1f14182830305261dcc7b8437184c2053c13784ed125e09b439591051ea25b1c4ca87a7255e2b9c78282111eea3dfc7c18fa10d222f6a0aecae7157e2a5c52f8ab914762a8c28483290d7648ca0a7c261130e13b41b882650b5644141e1835f029e04bc4d183d11f063b647e290d51d6a40c408580eb02b9268e497873507323e0c4cec9e1142a391c47a96d6829f0dc41cc814f06220c741e88eb512f9053e276892f15ce3dfc39a8ae71eea053c7c149879ffe09944c3812f26c61bfc4418747132a0bb418e8f8313c2391c47a93a4932b04bc3958f511ffe221410880b51f0622d44fd49878e563d447ff888504c244145738e9d130e09ac7c18f6b008216ac23084ed12a23dfc25580eb2536456c3ac8821016a13a4782868b093e3e142658f7c930f019c7bb872b1ea2221413085ab08c20f647ba84ed01b616dc7bf84ab04223e047b881d70126495c7c1497d960e583c512488d8d8e22324b2c35f2166424c7c187e91ff9188e43686228bdb2aec2f68a3c929309cc0b389418066007c1254939a0d612e483849359ffa0f848494929825e448247cc9fb1e8223d67238a150cce283a102c205059a487a474c8ab118d239e1cb9718867b1be419e41038ba2040cb2748e58a8a228a470c5450e56236eb9088d589e2106a2e7c6d50b9d234e32d8d7489ef13dc2ee441f9d864dac28c841f1a5d173e37b92eb04ca173c6b848cf8ba24462325c64b0c9a5452465c2650b9e1bdc36a95131c023f9c69783f11d85232637987070e16258c7d385cf0da60994974951307e234ba081d46f0205231e0c995890379177632c896f0d490cf619e956e89371a1c594849b006e177408148bf8cb2036c4b793d316510f8e385871307c5166e19d859a917b175c18d895111773214a5848ada9f2516a455c98b11d5228e59d926909e324bc18584f112a121161328845131623ac37986d3111b1b2c3678d70908b099441bd3ff06ea1f64baa482d88223062415cc510c4a3132411d2e529091f966f284131c2d1e1660e821f00dd177e52489788b8f1c4c32844538bae114a2cdc22b2abd15de19a8e9f201913c6778859b0a2a2d4c276855080bf017c12544538dee0994642861a880f1b6c9ea43df851e09da1adc411081e349a187d27b01090b9e3e587dd06310b8e070914482ab01940aa4277a9ca055a0aac0250b3e055417382e30b3e055417382770bc218d40a9863106220f7c1cc94dd072207c42a18a390e0621f43e587dd063233cc52e8c652d6e33f2173c59f02aa559413b863103b618c41ad8c9c82ab00942cf815505ce26e4187896e85cf09dc31885e282ab09dc3138635004a05543948659063a40d43088bf90cfa13dc203415584ee18c44b2863102aa4fec654415585ce0552203cba919024fec608435b8c624fec8408bc50276288a18cd23329465682173c57717a109de13b8dd108a60b9c18c8277247221ec3e9887d0fba0a4c1ad85e31bfe15dc2ba840719b60eb4aef88bc86b748e443d87d310fa1f743e58c8d0bc645ec1ad8ced075a577c45e95ae88a709dc60e42e784ee30749d4806f80de2ecc5e0427784ee35442cf427788a6167c173827688a7167c18c84f10b02171c18d830b08a6049c2ef841a8b8f167c1ef939b0b8d13c62788ffe85cf0c6c185841b08a624b42ef84ed13dd09de2cf83df07320e440f885c725de16045a9848907820b9cb8d827689e341fc84f8b52863317842cf839109e2406c18c872905c657f45fc89b90cca19f43c2839922423742171c66106321ca41c881f107be4b2435f95d505c64e54055955285c70b8c06d46afa7522e32278c6590e520c7427890350d5e199433e8785073244842e3c5c713691e16b2584f689e3167c37e831d0c225174278855307be347c1c8865920421afc1ef8f4b0ca1167e032859e8cf73d646f790a5261a19ec0f989548b3f00ac10c89c30b3e48c457b459f805608644e193190c62489c5a4802b166e1c9c28b859f26a219e42eb826b29bd1d0e1948bfa8e6b19649f7466da056) (ReplayFast.packedGroup 6 0x8e4093433f867e0494a7b944e824f0e5c00f80ad067e0b04368890f024e06fa1fed2411666141457e83de86270194599831307fa0f7c282c239045609da1efc65d072e0b048dc80ad07bd0ff6920806505da0ff42838ec10bc637fc60e8dd118461b9c19386670b92189486043fd8ac6125c57e43138b023b042f18dff183a374461186e7064e172431285052746224c44d84f510e21fd44e8851f094a36b469385b11219055e0328b330de61974a76859b02ae086411c827706263b042f18c1d1ba2308c225832526090c4e3798265181a20dc29d85a682af490432e86f302ae09946068afd04e9055e59983971ba2178ca768ec12482166c61186670c4a1b8c0ab83fd049a09d4176830706261a544c7886522364e341cc8c5d06ea5c2447441578cce19741cb885310a2225c43493a30d2a160417694e502ae02b416046b580de414c599467b85ee508a32bc6ef0dea1542320c8d914e22c7c0998c08825328b4b7789a5255204a2295c52b1d8514fe38583970156586c65a44ed85da09fc1db449b8daa234a224c0e723d1107e174843122310f869d08c1687bb0fa4250921b295a02921edc6cb0d9a04a21eac42d090651ca1dbc66111610e3e032850a870320ac62443798b92309cb698c3686ef024c94b42738d1645c42fe8d0d1016055442d863c84ab4d641b641df91e632120cfc49f091d057634584e4828b15542d14103ac860194081841f00e9040e84b802f80ca00bc1cc802500ea1514081831d06360c444a888e104aa05240cf802f004a019403a81030636254412a831111c20c741db865b11ca233c15181de820701940128075005e0edc0a2815d0ba2196c20f88cb06f2446495c810282bb0514032892f004a01d40a48545005e0edc1cc815d071e1ce406d819f04ab1be4139415d80ca009403a86f9005e0edc0ae80db04aa09ce2eb8265117509560178399004a019403a892f028a15140a4819f833e150c1ee419f933a2b9a0aec14500ca24bc0128075029200bc1db872b019e1ce40f9871302ba17142cc8537033e126a0aec0cf0df2151403284ed01fe0954015827304ca057212ac7110e261da41bb82552bf61ad21bbc01f00460634841849b2dc611220a2c025005e0edc0a2838f0cf61ce45084145804a00bc1db872b117e1ce427c8ae0805f00bc05ac065004a01d2017c8850df200bc1bb8145016a0dd4b608cb904c2131c06d40b5805e2c2c1bb80651ffe052437c854507861dfc05a865b0c8e1904b638543070222f41f08d9511ea437205ac72b1ea200bc58583771ffe1be405a83db0616254426384cb11420f5401588e487ab09ac1519291223102d63958fff110a3d4401783771616051438883d5016a09842a194ce816b01940a486f90a8a4aa42a184c7099602d4450853520aa1ccc47c83dd9b2a3e0a0a2c72b005e0ddc44283dd07b21c4c388830b12d2036c26486d8805f0194017872b1ea2590c00e824b005a15147ff88a9028a3dac015891686ef14fc37c85450e563d444428fff00ca0f0c1af8b0b02920ddc36786c30d9a0cecb9e96830cb65b1ca9b86570a8632141c08d9520e624d4859437780ca3ffc0a4872b1ea22c2c29f86f9078640e41bb8193042207ec1c0c2650a8a01942a18d951f060e04322896491b7021c84245f78e5217da46ac6e706ca53ec8c248c78432482a45ac81f2415228e1d086270f3a212c9d4912125de50b407681cb05a2199c9ee4879825e252a40fc21926d51f1e5f1821f16f5032e00e80ca8f6b1fd43e887e120911e9e38092390dba36823b9d56317f91bfe085932e8d77409c03f46b182ce24ec7db46a58d62027432f8727085a1a94265898c8d631ac42418ec28d63197c76185d12cc9194e368820f024a2582325c06d012a12d43b54201858e08022bbc5771ab917b60e181bf023224222e7ced31dae156475444ef89de1772043c0870a9e0154151821104f516e60328c1c87df15d480440878bda47dc2e7809b04163b0c49080630b7254843868729224e09dc04383ef2aa517b610582a30c961aa22e7c5cf0e4e16e22e7c20b0522033406c84fd2ad116e61058291054619f42fb454f8416019412542418d6e090435844f183b2548a249c1fb0ca64ae2229c65f286a51cc02b89c513760334aa8441b843e4a8a15ac371298a4d3202dc05b200247dc15a85b8879b129c89a91d681c7038c1234371895a127443c430588c652fa181c0f125821ef217ec7f726990b363bb88030a5212e45209332857f010c03f87ad01ce407206bc2b301ad0a9e52481fc84bb117422d80cf2d2905766ca80891db243747c1903102e60afa0a7c06700da3b420a0d3e5028a24c46b940b783a64a0a044c4c50d0d01d60a7807522ce1184b61872b0282173c1bc815d025e02dc044808b26d609c44978149015e3e0c50a8e4711ea27ec86e88b52a92193415340b7a0e60d7c13d82791db20a8c84987b523921d3c93b928d1e7d01d60a7807504da4daa03ac14f220a02dc6b2814900ea153c27881618e72106a05bc261029e44148b38d6502ba04bc7c1854f0e560974097826113f64dac13592b9016e22d20aed10511465b0a0a7d1052d861cac0a781491aa2236a0a7c14f2d86459c882815d01160b341db84ed01b6058418888d5059a459cb61814f02ba0edc276808b01b60584138910503be)) (q (ReplayFast.packedGroup 6 0x141483780c91cda201c9088bb92e0a05cc0ab8f6d022e562429386f90a6a5a4c48d906907ca01844c98576841f141483784b10e720374107906d07da127ca5d84e2841f41d4107906301fa3b14080901900da1ce4282906f07de0f3443b881b102e484425d8835177219cc2cb970502e6149c1ea43cd841e418c0809019039603f4762850520de12c439c80dd019e19ac33783cd20d212ec41c85950aaa3ed225dc739100e484425d968d1772149c7d6817307a90fbe80c9075011e141483787390d021a2c839420f811e01b4282906f09621ce406e80cf1cda0b2c3478fa30d02206c40c8817203248443ae880f2112162c07d816303aa419c7f68ec501163eb401e906d023e0fbc2538fb7131641a41b995fb041e2582306c69120e5063e07b80f304f5058e76281632089000e8388003031e41b43068f2901ee18ca306d0710006063c836860d1d8a03f4319d06305960b1431990748c1b030c282906f09621ce406e884520c6040480c860d1eda05cc0d08fd91771211639c8837103620ae90892768c1b063c83680c30a0a41bc258873901ba033c0cf874f0eb220d441084e3094e44bc4159068833f01dc39c860d1771063e282906f09621ce40cf881b10324844408875d031e418c07b810101fa3ca480c8ec5093e4c845dc8f6d0c1b5c14105c53d2b11063e39c850520de39b416482cb058a419c83a905f108a3ca424f931d208a082c0c7906900c649dc76280fb0c1a08ac80c418fa69a481c2aa8559032a063c7f6460d819e03241f8847b007211648ab860d29ed211682f850520de03cc76290732536411441fc2a92e55067e39c850520de0374271849f1e5203dc0cf906280071414837907109621ce40058f2901e603dc07a9063033e3b1403390190a0a41bc258873901ba205c001858b2e0a4dec7f6400380ce206c40b92110b86000c03f48378e7214140cf906e80171414837907109621ce406e80cf011e002c7d6806903aa203c3b88817107e138c253849f20d241b4897882b8aaa164c2938f4480171414837907109621ce406e80cf019a0324005901901f65a1c7629063007a02043ac878d9042067e688907281173b1401e850520de12c439c96188017023c282906f20e212c43c6852710561fdc2e1800b0116067c836408b80ce3b14045876690571ce4282906f01ba033c40b84e3094e3d14834478da0e2072c047850520de12c439c80dd1056203c41d88170aaa138c24f878c90571ce40338ec5011614f44c2478580d23eb239fcf6d0a0e41b239cc4610a0a41bc06780c91cda1ce4839847508de3b1483480fd01e603ec02b83f11e8a4dc48318f2920321164293853d0a6641c434885af03963eb4034873f059641d430689530f091cfe282906f0962023c06e873f1076127c2aa878da25e41b23c2c2c910d6419a3b4c1a10f1a218a39cc5050db341bc83586b588d241ca342cfed2a7e3eb232fc49f208241b2319c64d20bd178e76285dfa0d616e623690728b4b11cc8394507832a06647f681192671141608280ff04f5114e0e581c720e23eb429d966a87fb5c140b9853b07a90fbeb3e80a487ab56247b643138a763eb2115d3211ed9055e80c8ec52e0a05cc7638f6c824f397438a406f82ae01bc0938a950626178c17b8065183a08ac6ff83d511390c4e1158dff00ca30740938a950cb20c4c6e787211ba20f54a11835722fd0f56037829304321e149b58ec086270f54032831318390f561158dff00ca30740378127152a0f5476093ed0f92483c3e587ef0fa6446c1498785064e37440ab83a5284646148bf916b2a4645f49ba82ef05ea072c25e85ff26050f560328c1d045637fc1ea82b91b9d0f560378127152a08ac6ff83fd07de0bdc2f182ed0e421414842947307aa174c22984248a0b01bc0938a95045637fc1fe83ef05ee178c32f82ed0e421a9c3328065183a08648bf8dd087fb049c54a839b02ad0fbe0328c1d024e2a541158dff103e47c21acc6eb074a199c97c422b824e2a540378359004a04bc6e790650bc60bdc6e8822b1d82232461186670dc64be41d0815684570d640978dcf20ca178c6de81270c4a18cc611822b28d90d660328c1d024e2a5403783131b9e41942f182f706b23b04a5387ef078e055c1d08dd086b301bc0938a9500ca30741898dcf20ca178c17b8dbd0526428c9208dd11192308c2ef94da862701bc37e8358824f01bc09386fd00ca3074189812f06b30d640ab93a910fa3b043e5833faea64daa189c065183a049c0aa8dff1d820ae640f9230824f16e40938dcf16660e4432d908e824f3b045998391024e423c6e7412796660e44385870f024e373c15c905b0bc50ae631282b8824f373c037821f024e1f3c42490cf05732374611412782ae2514037c12700de4f1c0328dcf062604bc1ac887d0f96055c60e922d043236f49208b330cba0ae403a431382aa0cfa093c12700de0c4c1ac887d152a373c599839702ae37441d0879d03b20b9c2dc43598e0a373a189cdcf152a0c4c19fd4ed1d810c4e0978dff0c4e055c0be8dd0824f049c037423991260764173422b8a8e2112093cdbd0d6a049a0abc3ef06b2337a093c15700ca2ccc1cb86d30cba53b492083130dde175c60683fd024e194432a86850b4a0ffc368833f006608ac8dc890f2921049e32e8065072e0a34147833f133e) (q (ReplayFast.packedGroup 6 0xc0798f290c1a02dc834850520de03cc7948147000600342bb901907de481c3ad878700523efc2e694c31f5a22dc7f640298a0a41bc0798f29016e41a490387610f3203f48318147000600342bb901907de1b3436480dd1cda419c1ec83c51626079401484511f5a056457641e9890241aa0a3c195016e41a4282906f028e3b142d08383031d051e0ca80b720d2000c006857720320fbc36686c90e72141483780dd1cda03f407990631e5201242539207062e1d843b187650f321f1441092b320ea095483383c5059207a418084db00521e1444540b7800600342bb901907de1ce4282906f01ba02dc76280fd01e6418c794808f26e2121c835806d095e184c0a385311eda011418b80a30eb608ac407906705960db483a41478aee406405b8ec501e63ca4309848701fa003400187390c663efc7d68147140518ce831901920ce0f6494a461380060654306c1990b9a3fb21f7c1c9038e419c109cfbf1f5906960d083ee816f15dc80c860d1f5a071c03b85a100ce000c282906f01ba4dc483584af034a03dc83180b72422091c82f82130c260254048906d1fda04944b34613800601dc2bb901926e241ac0d280f720c6019c3068fad038e141483784af01ba168405b9211048e417c109800d0d9e184c8338a5120ea3ebc0928f0d2d5d184e03b857720324dc483581a501ee418c282906f095e16840338f690e9e07b2306c003001a04840b345a18aee003400186cd0d9239b401497048aef003406792d28a0f0a4c14d8297208a417c1068290879b15541e6431780061b2436780cd1cda0a4c14b8316879b4d34836400d8a0e003429b906a801b003483480f31e520124282906f094e149cb49880510221d741e645078a4e0034834850520de3b1429b906b00863faa006c50520de0034257937120d50c5e82a905e83db3b1405bc73924dd003629380030a0a41bc05b85370a7641ac7d68147001a3b1418b92e7203245442db916d1fda17340f694b2801b051c83580030d921ce428280dd019e033407e80fb20c640640e3800d05960b1483a905f04260a4490696d51e11051e001814701f615dc80c414780060334762819f02de3db408d8061028e052c0f683350771109e762803d011e1ce406e9282816f419c06480cf019a141c80c890f20c60b242138f2901f63b1401e808f0e72037429d80b71f59141e833852700061ce406e81c90a0e3b1407e9063059214dc29d906b1f5a00342bbc16d0a733db4298c06502363572283c505062e41ba213c50520de03cc07a8ec520320c5e29b831720d50ff628284a920dd0fbe2838f6c879b03cc79480fb20324c847b680dd014a0ff40ca81990aaa041eb6c8fec8007000c282906f01ba041c83583ef1e520f3407e80fb20c640642139069094e01248398691060a206c40c880710221d74b4983fd0a4e1554a614427879a0fbc794850520de015c243865f079a03f483183ef1e521414837810720d612bc39c80dd084e411498e8765104218342724427879a0fbc794810720d6000c736842701f64064282906f095e1ce406e948f298616ac2aa84e31032471c408875d07fa278c990800520da3db42af85072b123fb47b98184884f121c02b85390a623fbc21386d0879b0fbc794810720d63b141e6850520de12bc39c80dd0aee49da2cbc5272d2515de01e87510eb21d7441080a5097715e427143cd87de3b1479487391056000c1f78f290a0a41bc24f906d094e41a41f9969f1fda0ffc06480cf019a041c83581a52032243c83184af00da4b4c73685390a761b447d68649039a3e6c83a41a59e523b14282906f095e1ce406e81d9079a067c3cb881b034a41a425d84e32c9a127c2adcfed1fae41b225dc5050b6241ba1fec0dd264202944f1873e834b06941c143ef80061ce407980f51d8a40640cf926f0a0a41bc001810720d603cc76280f520320c5c257873901ba033c3ac882107de13a42d585a6862f149c29d83171f590fbe07b90630a0a0f96306906e84570e641e28f6907b225b20cfd01907fa3b12083c107031f063c7944107819e000c839937120d214dc39c850520de0374253810720c6040407e8ec5033e057483a822b120641b4a0b868922610576259815c845741a4282906f094e000c39c80dd1cda3b2c1ff906d095a138c2d5948e833f406440d881924221d740cf822a820f000c9b890690a0a41bc253809f1cda033c83985370e720bb434883ef09023b1408383e50b6e16847c684b320da41d4481855b1d950fbe89f96f30542184c35443e58e72141483780dd20e649dc34891ca8007000c107c50520de41c42d7901901f6040413d4003a0e2000c835818f1e520f9480c80fb01c6022c83640e381f63b1401e820f0a0a41bc258873922b6040483180fb1d8a023c036850520de12c439c80dd019e032473684a70c9a1924834905f07e63ed416280e30f6247ec930921124b23e5c0b181d11f5a018c7f6811f0d61038e14b82c500da0a1c8cd81ff208a258441580e303a207547f6811f1f590f96047806d0a0a41bc258873901ba072c1f286810ed60f3476280fd0c1a418a1f2c20f0a0a41bc258873907aa3b1407e9063058a417c41b881b1032201c408864d20da0fb424f95b9243612342948fed0aaa064c7d643d58a0a41bc258873901ba0f3440d84a909c50f3603b81d90e72) (ReplayFast.packedGroup 6 0x12ec90340e3896612c483a894d20e102a600b813b0451029e83980651e52129c02480e509a600a480c800120c609d434880a91fda038c27288190eba481c053819505260a5c0fb81f520be1cac2a7814d085a391c7b640e3895e12b4258906b20da3c4483840a98d22009425380e50052406400080a90e624acc27584e520da41d42d584ab0962255483890671312376c1728195050a417a054c8190eba481c0ca819b02923db2014c00100523b140548fad02da3db40c380c900a65cd4835906920de0f9c231806501de359c7f6811302ae3ca40cc84a701c615bc31f415781523eb40b68f6d00523b140298001019241a4b9a906f030e41ac1f3846300ca359c7f68113012212bc0e38069003205040548fad02da3db40148ec500020324834973520de061c83583e708c603bc83984af04e241149a487ff103616c42714019a0e600048ea829302ae09c49658019208a417c20984150406089a0abd07320c609d43488303055227c200cc2712596411482f804f0bca080c00c4141812241cc83182750d220c0c16482c520ce20fc82f40e3894e2df2054d0730152262c2939531013200a47628001025e4dec064953f01c641ac834893920de119493a848910164a94a67885b208a25642f28d8b0c75038e077898b0a4e00049bd80c92a7e41ac834907112721194b4985af100e206c688887709c6418c345849d20ea5a9483640a980523b140008fed01523db40cb810d019241a4071802d003e02342308489090241bc839906b01de0f9c07a8125a0d601b425780011f3204bc08384d90036419c752905e820f41ac83a8d8b22e21a2ca0740f58002038c00f808d090241ac244906f095e03bc23080c920d23fb47b6819703b241c42d781471e5254343c540e3800203248348fed1eda065c92e907101c61184244848120de24e407785af028e3ca40288167258601ba071cf6d000203240ec92a520ba01940dd9073208a497483485e502ce0134293853d20d624e41f3846524ea23647ea40c9890e015c4ec8271299d02a60148ec50147045c03289088053076403b81732e0a3db408b91730051022e0328148805301dc0ec819f127241ac0b98f6d2e0a045c07381670a4e01946ae906911be010c7779274801b0f74836400b811e0a44326829320ea028c16b91f280071d6493b40018192000c364808b2032000479480f31d8a00a40ca800b02e6055c7b6833500b20502005c0011e5203cc762806701ee418c0069071011640640e5850520de16bc00584b100061ce406e926f0e9e1d543ac8799104246ec0f588771fda0bcc2c5402980023ca407b9063001a41c404590190a0a41bc2d784b10e7200a43c6879a80530004794802901ee418c079800d20e2022c80c81cb0a0a41bc2d7800301ba3d240f383c520ce0dbc0ab4001801a41c404590190a0a41bc2d784b10e72037404783fd09c6206440b881d0eba1e640718f49014a0004023803d0b864114762827120c60bbc05440e381c63db40459019001606540cc810681c71414837800d20e2022c80c85af09621ce406e80450342051c83480e3295e0292071c00b0a0a41bc067849f01c5022e00180cf019a23c40808f2920c6141c045875f019a033c4788f2901f63b14005850520de0abcab6906901c73ed4836408b81163db406680cf11e23ca407d8ec5001a41c40018739100e48445dc816f1f5a04840b380b70a4e41ac10795b901c5022e005800d20e25ccc7f681d10006022c10680cd019e23c4794808f01f63b1401e810120c61414837800d20e212c439c927719961d4416582c50eba41d482f82910c9a0a4cab6906c8117033406788f11e52023c07d8ec5007a0404831850520de003483884b10e72411493b8ccb05361d4416582c50eba41d482f956d0c9a41b2005c00d00061b3c2aa8565001606542e680028017022c00540b7824245ca045c00d041d002e05b901901f603d4794800d20e20494061800b011641ac071c0e320d9049606e850520de1ce40069071096203d479480b7203203ec762810120c604940a390690006164c293818f1f5a3efc83382c9084d04964158838816f03d4794850520de003483884b100061ce406e85af0396049483380b71f5a051c834818f0b2620e48ee88630a71063e0069071019e149c2948f4520d5051e25394af240d049600690710396141483785af03b203d4794800301ba04940f38f49078a418c07e8ec52e0a04840b3853d07aa41aa092c00d20e2072c282906f0b5e023c258873901ba1e4c3cd8835104216542718717093e41d4836864d059e002c407806d20d503d6282906f001a41c4258800301ba03cc07b80f51d8a418c80c80670b5e072c01480b720ce0f141648f490f2620d42c585931fda149c4c540b782420dbc7db40298a0a41bc006907101ea40642d780f301ba3eb4b8296ff0f2e48440f6400d80061ce4282906f01ba00342bb901907de02dc83480291d8a168415f80430e9e1d443aa87870eba1e640928fed028e481c90981e71e5216ac07b945120c615541e2818520ce044c1094147834a063a092c0b720d21ce428285770052168476282bf0e9e1fdc0a3800320de04940c893390799069605b90690e7214142bb80290b423b1415f874f0fee051c80c800320de06640d28fed20da04940c88555269900a60a385772032)))) (q (q (ReplayFast.packedGroup 6 0x5c0d98f6d036e000c83780011cda030c762803f2e6241ac00384fd09f612fc26286a120da41d483990630bfa3c3a003c0c30b0a000c83780292032005c0d98f6d01863b14b98906b090641a41f3907308c205bc7d6808102ae24e40d58fed02ba00fc048810d012e418c0748fb12506001c161894f1b15030e001935720dd02060149019000616fc8374017800641bc014800ba03200049624003802e000c01490192dce000400b8029203202040fa80d70176030c39583c31cda000c3c5800b20d60a4c9a082b30562418c7f8816281af005c001802920325b9c736800100524064001801701021e2c76280eb0e560f0c005906b095e01b41599341208a0aac15880d68103005c0149019000207da00bc00b20d612bc036800309a600a480c8001036606ac7b68fed002e3b146b7816f007e3eb404081fd02ba041c83483e7007e06dc414809702d6198c03a415d83a241c40abd25d0a76048c45585a2820f0f0c76280eb012239b408383cf0ff2419c83182c92d15041e02e80011f1e411405c90ff0556035e8318bb520bd020600180292032005c76280eb03563fb40db800b20d612bc03680011cda16dc2e090710e2a0744040906900ba3e3c87f91d502c6418c1559211048e417a040c003005240640d58fed03663db400b8ec50b6e41c40e885ab007e002c2698d6f021a024483583e701d612bc040928322b63ec43ac82c3093a001c41088f120da13a4265866b20e9005e0018029203206dc005906b095e0004736905d00a2118406b80171f5a03248349073020e16ac2db85c120e21c542949693100e206c68890ff20c5041e0008029203207f406bc00300a200a480c800b1cda01c4053d0ff0ff101c6839901920d612bc036906303563fb404881b703661a4403883d320ce073c164830280e309d473680d6802f00a480c800320ba118402881ab1fda06dc005906b095e01b40008e6d120a032496185b70b8241a4839816b20e21c541f3812f03a2041c0a082b10d3a25e2005c0030016120482e400b800600a480c800b05123db2005cec5001641a423880eb02de3eb429e8167131600d47f69073002e10e4481968920e241b483a8559093a4d34a62815c802f00a480c8ec502de3eb429e816b001641a40b380170006025c000844d04ce007647b827a802f262c7f68e6d02d62234238876724a2260c83684cd20e215ac2ac8d8f0b120ad2005c0030052406473683f105123db40b78fad0a7a11e49b8816b13162234a21876726be41c47f6856b20ea41b42ac9073025e11d43458d8d231a0a82001c00320d2007400580171f5a01a479480e5005240640008e6d01923b140b78f6d255a419c05381f52e1201c40ca81b50b6e17047f6871520e2044c0ab40a7800200a480c800320d2007400580171f5a0324762816f1eda4ab40538fff0115029e00e802920320f5c0058fad1cda00040019069002e0324762816f1eda4ab483381d300d23ca407281f7032a06a48928fed0226029c838815789623d54752906d0c8e417a053c0e5011e00049b8906b095e3a9482f82d90036262483a906d05ae47cc90e401786ea00a48df90188017000c834801d0016063c7628157014e134c6b7802920323ca40b3802d01c605ac0009073025e005c836818d20ea362c30e868b1b3e41946ce418f80521d4c80c415788c2029c014901900163ca400e8167005a038c0b5800120e604bc00b906d031a362c30e82dd0a921dec4564017893e005a053c00b2b123db4794898b1fda066c0b38109000641a423c83b50ece41c47aa906c801714f479480292032029c7638f6d008a54c47f6819b003a3edc01680e3003e149c07284d3000241ac036800b20da5884230808d1add002e01490191d8e3db402295311fda066c7db81090066055c83381cf1d4a417c16c800a82af3edc01683d1088a23da053c527003a000c8348f290052406437c833d014e3db40228157032a41cc012812f033223dc3bd85450a7a41ac0c784690bb6588416e906d0996362a0cccf29000641a400e80a702ae06547b68045067a149cb8b833b016e063e8398025000241ac234962120da24fc02b8ec506d6362c0c6c2df09964aa20abcf6d067a0d7c0149019000239b40fa83c307a2419cb8b818d06763fb40cd87e920be54dc32e95c081533b1401e80610a4e134c1fa83f707e60fc4a8f906d20d635bcb1f9162814f000c834806500ab045c6ae401d800641a401490190ea609ea00bc03d1aae1d443ae80e5014a456c0ca85ab03ed000e001801188de41ca001cf29094e012400880170006015404e906d07d2105c032802d003a24940a5813b1ed9015676284a7009200a480c80e32d56456c3a8875d0af2481a001c0111d8a3ca44008002802f004476290631e5220ac253875f1026206c42f92b3052e41d482f864d2d0a41b2008cf29094e0124053801d003e015402990451eda41cc2f280a90022418c98e92730ebe005cad44011802207a2054d0730bca129c024802920320004a6780e302ae1e7c3ff9349015210720abc4a701ca00a480c875f1036481c27181950b564502008c4a7009200a480c842f07ce004420c8d8b0ff6253440190712d2614a4293814d82ce3eb2053c029203241cc0128001011a029c0718f2904e24114253814d0ffe4d241f381e8829b129c072875f1036) (ReplayFast.packedGroup 6 0x51dc21142278a4e005c7b68003000212c429e8fad031613842d7820f20323ca40d58f24841f023c00b8f6d0006000408581d5235e0b0c4d2420d94da1d9a0c1c0171eda3fb40cd8ec5007e019c086809100060004834838320de12fc7d585bf0a0241ac46f83e710e62ee4839874f0ea2200c3c3872f0eba5a840ff820d20ea060c324869b050629dc148905e841b005c7b6819b000207440e7907120ce132447e88f7044d06e600091eb1ab2564a0d7c0171eda218c3bc875d09464c820d6d06b097e000473681ad1d8a1224ada84ff09fa41c40d78f2900a24754964878a835b06b483580171eda000c03b80e703da1d3c3aa88030f3206e40ca81a11e5256c4795855f11be41c4166877f1f5906e6000820d20d241ccaf9907508a606e44b4420d897e000c00083f309065a7c27e90710b560d820f6c0172eae3db20d6d06b03b2005c7b680031fda04340cb81c5035a3b1401f80e7041a1e5c3ca9211238e01fc0c281ed11bd08360ec906b035a3b1407380171eda3fb40e28197097e000c00081e70b5613f4230856d2b7506b67f684bf002e000424495b509fa41c40d68f2900a24cfc8e641b980060b7c17590630372419a0f6c555224d06e607692b0835f16ac0d785bf203106be04784b900da005c7b680030002072c07081a123d20b0c4b441ad802e3db4022808f097201b42d58003021a07440cd85bf20320384b2686a323d21e5414982c3238e06143d2855505025b8c5ae905e834b149c294898b1f59061e00084c511f9016e000833880af015c212405980b20fc402d805708f6109202dc05907e216ac83780171eda000c762803f01d611e422b84ab20e611d4971805a82bb127c212805d1e51016e012800109d234443459063293641d202cd0690b5641bc02d85b70b8241c425880591d8a12042a8895704b90166001800108e21eb407580610eb241b4410809d120613a402c907280b741a400b8f6d0a46016a054c52d04f5016e8379019002e3db483485ab0006016c83881cb01523b14240876720da12747ee8147a0ba3ca2064c1950f1502a607785ab002e3db400180010f5a01843aa906d0f321d9c0f38549032a068454b8f2927c600aa02dd0690b5641bc00184cd00b63eb40458ec500c241b4b018549152e3e6409790728117120492840618f5a49ec1b8405b899a41bc80c80ef002e3db4834804d000201a40e38cd5032a06840cb8f291fda3f8406d82c300c241b402d84710f163b12030c4cd0abe16a202dc095095a127489940598d16321483a4017811601bc2d58003000206540308f2900b206cc0d690191fda02440e2805b20d202a483780ef03ce1e5c90887ad1d8a061c00b80a320d63eb403683e7095e044c0ae40a980b641a40308f29036640640d68fed038a01bc0ca85ab00065cd476280e703d9016e0308f29036640640d68fed038a06e402c819500de0004054820f019216ac0018e6d01ce079c3cb87992422016c822926b20c61df4992405ba9b239b466182a900b6418c82f89392be902a600080a90193032476240a980c23ca40d99019035a3fb40e2806f0b56000c0ca906f01de079c3cb921124de41bc23a907280c301bc0ca85ab028e41a41068ec500c24064054906f034a11848ff8d6e834b037c0018bb9034a1d54838879906c102a60548fed035e051c834806f1cda120c992865b0845089e82f8fc320c5083e23b84c1239e10cc27f40a980c240641068ec5028e41a404f806f0b56000c0bd964d037e1e5c1ca9211177211848b44061841a051c8348061032a01bc0d48fed041e3eb476395890b7e41bc054910a841f16fc76285ab20de083c8394213839a000c3bb8787101e1ebc8ec82c307560d7c1dc9066841f073401e80df000611d40e08bb9093e1d3c3ac906d0f0e208489e85551f6a390c25590750d1613a2106c14720d207de00080c883d341d41659062828f051c07280df20de5cd47624147832a01bc2d5800103ee3eb40f49735030e561c837906b08c212bc0a341e9832a16ac0018ec5070641bc2df901903d25bfa0fbc06f032a16ac001811724ba41c40518ec5070641bc2df9019039607b60f381e98f2e48440f2d26720e507065dc80df06f906d6762800301050696077800317721d443aa875d0f324874b26855a833f03bc001830e8333000452882c920ea1364833418f9d8a000c8434163aeb25a4a0aec0ef00065bfc0a3879b1e52208400c84e282af0c9c6cd917a81d32a243138a8481870f9c40288070ffa206c9a4904504e2418c0788691060900a60149611157100a63138244802f0004231847120d6061c762400d8006168c54d9070800f4aac5dc4003800641bc0149019000216fc0fb819500524064001906f0b7e001c79480c31d8a39b400b81a9036a3fb407490691d7a0034230847d24ee41cc13d906b0e9e0f9c4019171085241d2006c0071e52030c762803d01be000c83780012272140c83884bf001903a6032848322d1005e0149019000641bc2df91e7002e120c448839101863b147b6816f1f5a001c001906f01a6130c25f80d70f12064c0e040d780ca01d40b54017805240640618ec5000641bc8f380071e5241a400b846108fa49dc839827b20d61d3c012895912a20f9c4018d8b095610f2061c00320de00a480c80818912005e2df8d6d09f5001e04080292032)) (q (ReplayFast.packedGroup 6 0x169a00cc537099a16cc23e8503229259542a54015802e3db400c9019002a3ca40d0815f013e11f4047960320e1027e00a8f290032406400b8f6d034206b40af408f803240640e580151e52005c7b681a102be12fc0708003000211f4b4785270a7a3eb49388768802b006480c801520d2005c7b680030002023c83780ef013e12ac26384c9099641ac83880c320ea118c0e585af03ce06540cb878b239a3fb4762801f0f5a1f8c0cf81910e9e21dc2aa88350cce165204fc08f20de006480c801520d2005c7b680e3013e149c29b853b20d63eb4257846324ea03d68a98862813f038c047906f0032406400b8f6d013e03d4835912f0ece3c442aa84811fda56ec76240f581c639b407a8ec50f164afc1cb81250b6a01ca092c0f51d8a4afc3c580e30032005cb1e96ce81eb023c8378019203216c4001808f20de12bc03680e30032406404e80171eda000406d82c301ea3fb42af969f006a467207ac091038a065c22440e380324064047906f01de005c7b6800320e2072c2d7933b0187005483480030f2e1e4c90881630f5a3b14061906b09021d9a061c79302c6027c001801520d21e5c90887ad1d8a201c83880192032005cb4981a5059a02a607a8fac813f0054834846108c61d9c835408f8032406400a9069002e3db400180011cda06b423e8fab20ae58cc8f5931b0cb240841a980650362278200cc0171eda0054834804d0002006425f85bf2e625c34280906b08c21224839809f20ea023caf9409f813a25ba047cec50006589a00cc00100060274837809f0032023c83584c7120602a47d6801520d23b143d69211003b41bc76280eb00ce000400e906703a609ec07189152cea417a054c16b01524aa2047c003002a41a400c8ec50f5a48440758067013e023c79480c31f5a059c4c5801f1fda024409281d120e213249694125895e0274000876b0586036c265907506ee0b2c82f92cb20c5030e257809f0176000c00a906900323b143d6874f0eee4844075806700024ccc83885b72c7a26247f682c3012207343b540bb802e3db4084810b029900660478f29002a41a404e800100a20234230848120d641cc03683e7095e006406181c1087a362c26589550176419c3bb812520c61a4416495bd05263d0c7f681cf0281049604e8003000206344a68fad266641c205dc3e7002e3db402687fb102e4d2420c90450c4a09c418280f120c50066000808f1e520144046848120d612bc00a906907ce01b48398461013a005c7b691cd262606547f68091021a006405d81d1039a41c40928fac827f000402880171eda41a402680032d26030c8e6931323aa06547f6938b021a2a7c209813e813f0054834800302c61d3c3d6809f1d89058e293801520d2200c3bb969320d614dc02b9070813f149c0478f29002a41a400b8f6d0006014482e8461090241ac839806d07ce5a4c25780c326263fb4048810d02c600647d681d10a7641c2047c01520d2023c293809f030641ac0cd906f02be03942539693095e118c0ca880710365a748a0419b897e16fc24488908307060c072820d20dd060e000808f0a7a3eb429b9071098e149c00b8f6d030606540cd92c51fda41bc258820e813f023c04f801520d2000c76280df036a14dc838805722a21d540f241b59d8a149c00a9069002e3db4001906b11be1aec3a788030eee49d406289392a520c4a0c1d73102bd023e00a80171eda023c7f6819b02be02040c184610ece237a0c1c017002a3db40478fed0336057c0408ec5013a000c43982930305023e00a9069002e3db4001898b1f5a042cb569071011e5a3c8358939266614a43c0880d24ea1194839408f93163eb4b56907103aa005c7b6810b00d2023c00a9069009a000c000906f01ca08a4258906b098e1d9c4d2846109020b0c8d181b48453118c257814fa66614a43c0880d24e9005600b8f6d000608ac7948015029e41ac114906f02be03940d0819b20323fb43a98ec51ade1aec3a7898b1f5a0b34b569070845308ac7948015029e12fc24182288457017400080b907e653b42154227832a3c92106c4c7000211f43b397312032039c0708ec51e5213f402892c283ef4aac03f415fa0de039400b8f6d008a000c0fb8ec502be41b483e921c82bf07dc762820d20de005c7b68045000600540a78d6f02bd07de0fb820da0de005c7b68045000641a4903875f100e1dd40e08523027d070600b8f6d021604347d68fed26f6262c2cb906a82bf12a40e0414f88f21d9a02bc0171eda000c293853d02be3eb200ac3f30a4e02740018001011e015c2308479090e120c8358ec5029e41bc83980eb177212bc3a788030876110400a8d8b0456132c7d6853b20e20954954405787e6149c00b8f6d0006089c10696030a7a41c47d681d52a5245443aa8bb900ae3b12113c22720de12fc114c1ad2e1a4062113c22704523b120a1ce430285089e29383f320d6089c0728003002e3db4022807f095e1d3c401843b002a08ac7d6853b20e201b4047809d0002091c26580db04ab2554161908920cd091e83584af0a4e000c00b8f6d008a039403f874f10061104122cd8b20e508ae00192e722a245b49998fed2d3e41c2114c3f300ad089e1f984d308c2015c6b7420d88c2580c2309071041a11841f984c722ae415c3b380011cda44bc79185550bae194c113906f2c62) (q (ReplayFast.packedGroup 6 0x201c48d403988c200c40748f29003641bc2d780ef0396000c0008487031e1e5c11381e68063006c0e5801520da005c7b68003007241a4026803100b21184244847d1d8a41ac073807f2422192a02cc031007241a400d81cb002a41b400b8f6d0006016402d8f2901c2128499080a90ebe1d6c3ae858323ba4b3c061886300ce41ac7d68ec50982015c045405b8072023c835805b26ae237a047c0c100620054836803920d20fa400b8f6d009a006c25b81cb012a000c0008e6d0166149c29e80571f5a4544034810b0eda1cec99b80e720c6023c762405b8062005c7b6803920d2013400d81cb002a41b4001805b0c96201c908811080b3030402c8031002a41b401c906907d2005c7b6804d003612dc0e5800301c63ca4087906b00b6192c061880724222044246840d022301fcadc80891d89043e00a906d096e005c7b68003000239b405985270a7a3eb40c585ab23d5038e1f484a1264252b424640b3a3fa008c01a84c101664c9c0714109898202cc99a91ea81675af405940e3a64a1c5428187210a95030e018801520da006c25b81cb012a01b402d92588183016400a906d007241a41f4801b002e3db47f685592b6e1e4440a921b0942103479495bb017b417476240a989423f7202dc0e101ce3ca49ab8ec480b3016401880171eda00e4834804d002a41b400d84b7039602540018ec501ce474a02cc03920d20054836800326ae3ca42508a7c8063016c762805909120004293808920d647f416184c10061022600d8581002e069429480a880b702f400b8f6d007241a4026801520da006c25b80030112118403f874f08fa41ac3f182cd1f5a016c8399063004a25646c54089807241a42d2803900b2149c161906900360004044906b098247f4018c03101b5022600180171eda013405e807f0e9e0b0c00a906d096e10bc3f182cd0bf63eb402d9063048a1a7c0444059817a005c7b6803920d2013400a906d000601647d680c11d8a030c071906b11be07da071c53d0b4a260a061c0171eda00e4834804d002a41b400d84b70006118403f874f100649d423e906a8183122402c8fad0036160400a80171eda0304084810d1fda064c3c48166818301647d6805b20c609c482280c1017a00e4834801b0396005483680171eda000c00080c320be0b3c168820320ce41d479d92532d221e6404c80970b563c4c0f340c380b23eb402d9063058600e4834801520da005c7b6809b12b241d4436906b26ae3ca4250907326423c6caf9405b80020b2416282cb20ce417c83a809b24a50166060801520da00e483483e9002e3db4026801b03960254001810b10c647b402c8ec5035e3ca4047805b20c5023e0288271208a080c07a405b85920b14165906720be061c83a4059a2a21d540f64039811e3eb400b8f6d0036016c43191dd0f2e00e400180c3017a5bfc2d5805908c200548368001035e3ca4a6c84fb09fa0c5426281e88187006c0478fad00b6005c7b6810b00b2118400a906d096e072c04a80031cda46bc99b80e101ce418c7948ec500a25364800877d062a38ba02dc5270a52016a047c059090a3b14839846d20d614f47c3405b9f0e41aa02cc03900b63fb404c8059002a41b400d84b70396005c7b680030002019c01f80e700fe1d3c3aa88030fee4b3c3cc82c303ce036c260906b07da56e42c1849080b7006c00a906d002e3db42ac95bb00b312147624039802e3db40ca81a11e563ca200dd07100b241ac00d80390d6a41ba01cc0e320e1006e838801b000256cc00180171eda41c402d8ec5007e039c03f874f2422030c02c906b01d23ca402e80391f5a071c0924039a0e2030c0748f2900ba025c00d808f13060164835801520da12d41f68003002e3db402d8ec5007e039c03f874f100610f4374921100da02540008e6d024a07141f781c91fda419c08f915d09b20dcc83a8fef0c0600e40ff872f021e044443795a6824b025c00a906d096a01b404a8001101e0b0c0cc80db20c6134483a837701eb4b2c82f405b8186006c02d40e9802e3db40d0815e81c7000400d95b28187000406184c3003603a427e40c3802a41b402c906b096a0fb400d808f20d203a4061881901c610f4036809520de03bca0b80f524b207140e3868481eb1a242fd82c30cd641d4268868681d341a400d801520da016483584b5002e3db400185ab0b6641bc077849d00c2138c76288190eba4c840a340e3811e006c00a906d00b241ac25a8805100e206c06185ab0b6641bc077849d09c5030e00a906d0002027c6ac906e813f20440a2934c811f0164835801520da005c0618f6c80370164835801520da005c7b684610036027c04780c38a4e14ecadc80f51f59027e00b8f6d003641a40268461002a41b402c906b07da12d400185ab0b66152483780ef093a138c40d88070ffe41cc8eb84190bf603a200dc461002a41b402c906b07da12d403680171eda000c0008483090e41bc762907301de00fc03f8025031e1d3c401843d1b16136483381c92cea006c82f408f802a41b402c906b096a01b404a8003000241a404784c309123b1483980e70fc6499c0128d8b0e9e114c40782c301b5023e02c9069002a41b4837849d01de41ac839808f060a206c40c88071022475c9a68d8b0aaa514a047c02500021a443459063164a41d202cc001003214dc02c8537099a) (ReplayFast.packedGroup 6 0x60058ec5001a41a42d2801120e2000400b8f6d00163b1401f80070006185402b4011800214dc0034001800e000400d906f003a004400c9070803b0034834800b0b4a3b12008c0171eda002c762803f0006020c4c1801520da12dc008800d20d20fa4001874f0fee12342c68a7a8023006c83780070022115c011800d20d2005483680011cda12840848f2880370054836800d20d2002c762800308e21eb4030874f0ea216ac3fb809f269a361c8384011801a41a40058ec5000e0054836800309821334837907108e21eb403089830e9e160c17e400d800e0fc4006852708ae13348388f8720de510c0058ec5002a41b40018e6d0022262c0b5888d1fda15ac2ac907308ea29ca008c007099a41c40058ec50a4e3e1c83780eb20ea12ac00b8f6d007e0054836809500063eb40ea801120c60b2c8e94011800e13348388fad03aa002c76280eb20ea03640338011203200548368095002e3db4001801b0e9e48443bb96990dfe419c1af92a68037002c76280eb002e3db401f800300f90036003801120320034b98906e801b41cc0058ec5000e11d44c1800d0a7a3eb2006c00300163b148398475002e3db401f80eb00fe1d3c3bb921109a600940038011203254a40ea9071099a0072005c00b000e004480c8015002e3db400184810ea6417479489f300ca057c517813d14f9002e0038011203211fc2df8d6d0491001e00890190016020476285df002e3db401f8007002a41b483580032c69002e003906b002a41b400b8f6d000641bc36c95b9101a1d640058ec5007e4042005c00b032a057c794801120321b6400681ab036e1e8400a906d000e41acadc8805236641bc00092c30ea604fc839400d8016004480c819502be3ca40d581b720de39b400680eb01e23b1483187a1014e2412006c01520da001c83595b9101a1d640058011203206540af8f29036e06ac83780171eda000c00095171d8a1e8448291d5062201c2005c00720d6004480c801520da005c7b68003001641bc00691411d8a35bc01f80eb03ed0036005906f000e41ac00a906d0b5600343c58f2901ca127c35a9622801b002c837801520da41ac25a8ec51ade0032005c011001500360089019002a41b400b8f6d000600fc075806100fe41a43ac882109c6127cb978f28800f003429380112032001c00b800102ce00b4091812101ae04a2006c52700224064003801520da005c7b68003032a006c762803f02ce02ec4c581231fda00342db85bf20e241bc6b781d10ab203acaae400d91d6003200dc527002240640038015002e0004736816b1316059c44691291fda00b400f808d00ea24142a485690022406400a906d000616dc83890730ab204bc5544007802a41b483583ed096a004480c80011f5a006c00385270a5241c42db818903fa0654018809700a241748a5846100ca01d4837907300e209cc4a690748063004480c8f290102057a003c007002a41b483583ed096a00c4a43877880630054836906b1f5a001c01883ed096a110c00b8f6d0216000c000933322da58748388fed20ce026426c82448063005483683ed096a521c402401b9f5a41ac00a906d002e3db40018ec5007e006c2f180392b71006e76280071f5a41ac293852920e216e400b8f6d007e0054836906b07da12d4001801b20de03ac03f874f0fee123a00dc011203216dc9bf4007802e3db47d6810b002a41b483584b500224064001801b20de001c83484a11e5200c476288df029e41c42dd804d0a4e4dfa026c04d24ea00e6404880d22a21d6409c9528806300448d89018800f3eb400d906f20d6004480c80391e5200c400a906d0022406400184830b7e06e42dc800680733eb400d906f002240647368f2b036e1d4c24185bf1d7a13ea00dc01520da004480c849f093a3ca4834805d2e5e4c4c0ca8fed003603ac018c7531d89006e0e684d3002e3db400a906d20d612d403680112032025400187531d8a35bc01f807f020e084c3a740118006000400d81cb006241bc07480ef0b5e3ca400890691e4a06540f38797011200c4837801120d2016401c801520da0fc40ae4059806203a4794803900b2019c05e4059803600c483785af01de005483684b70396025400b8f6d000601640d191e880b30044834803900b23eb402d8089011e41d4165808b20c5022601c803101d23ca4835808920ba35ba044c01520da0fb49088807006241bc07780171eda000c48d80892a2e3b12047c3f10a7a510a02dc03101d23ca4008906900ba025c00d906f0b5e03bc0e58581002a41b400b8f6d000600043cb881b03ce07ac8a18195032e0bcc0578fed20c60a94156811f275615cc901856280b300c400d906f0b5e03bc0e580171eda000c02c9063011641d402d91dd0f2e4cea02dc0171eda042c00890690072006c001805a811700c40748f29002241a402e82d101e9016600b8f6d021600448348039003600c483785af01de005483684b703960254001858720ea0164273881b23ba016e43193330a4e29ac835405980620f92008c03101d23ca400d906f0b5e005483684b70396000c24e80611d8a004407784e3103a1e6406481e68073006c018906f0b5e0054836800300b241ac01c906900c21204762405988c2016401c906880b3005483683ed003600c483785af01de12dc001849d00c2138c762881b0112))))) (q (q (q (ReplayFast.packedGroup 6 0x21ec88d8c01035a09166169198835b34fc00c8d450472350c4628b9b0cba351c1228d410c6231bc370870111061d1c43e87dd035a1a4c33287172c0e09fc90b8cbe835b00646a28d3f0472350c4628c6f064e351c1228d410bae18c4370870110f61f4c69389710962137c53181ad2dae3d4c33293d11a7106b61d783b10e2e06b493142458472350c3188c6f0dc21c0443d911b11061d1c4b8944727464e3404484b101e2075c1d78065035a5014600423980de09144128d1b048e35140288d3f047235041ad89ca848f1b4c12280511a7e08e46a08065104a4b246008d1b08460d6c0a48a010c523e2a122c0511a7e2e6c0328c01043e09046a282391a82419463793ed0f9e2124a4c85491a3509060328d3f0472350431386688473019403781e32caa351403780511a7e346c31a8c01081601bc39383150a2d08de36d8094841b00dc9b541fb824233ba052c0a5171104863578bf4814b019466b88af19b221e45f84037825e086409087b910d2023cb218689052600dc13f829d053e0bc417c81fb014a34bc11b8492814b040c10c8121112a04bc28c84070e0221f43e5834506961adc19581a7008a02920fdc1032c8608640908869025e1a4c332944905c207ec11b8d2e83f70484434812f0a32101c380887d0f9648b466294471991029609781030a32101c380888310a608bc1af868f095202943af875b242a094c30491132892356c4bd8db9041a447201bc12f2126086409781210f7221a404781fb0e66199411b869505e200da11bc65b080100de08196430432048444a812f06be34bc28c84070e0221f43e5922d068a0cac14587b30fce33246dc803722390486190887f02420d1211acc17075a2fc2048c091114508ae0488302845302448b742278122366210bc09123d1084e0488b56841f0244341420d81224222102c091107507fe048969883fb0244ae341f7812252aa0f6c0911d6507ae0488f9683d3024496641e78122469a0f2c0910e75074e0488770839f02443b641c9812249620e0c0910edd06fe048873c8373024439b41b7812222220dac091110106c60488258835f02443de41ad812246920d2ceb521c102a605481a50e4e04bc28687a710fa1f2c3ee838f043e00acb83831525920e5c94483b70d7e09fc14695d50cee48cc1c5812b02f63912054c0650a1604bc0d680a929d621f4310813b199906b66bf813b13b506962868219025e01940d281ad0f4e21f40d78b6f0baa2e920d7d3a9138d06b674292c8834b14340328641043204bc03287a710fa188468441a3ac0e0b720cfd6ed0337103c41641998c624c620cbcf4f0fe1064e0c984bd0962440a0c9d1010966441a0c8c97f1f420a64826418f8da615420c6c6b9246d062e373924481170244045418984724bda0c3c1191ab90246048818710fa02f40c4893d0af6250a0c4c18710fa445c048418780ca1f740c3895d26ea24aa0c3c7dd0af6248c9ba895a81230624048806e81270bdc1ac4091812201942a2872326de061c4ba88b9136625749ba87df0fae5c949fa8942812301bc0c4809101262d64485857b120d024e049857b0e3d02460c58091012723b42bf899a81231524007818b1256024424d89be81230244049821f272625720c5c549001e4dbc0c3c1870af622ca0c3c13b030e15ec4ad4189939215ec4d64187a0064dd20c1c065180105fe0328c1882c719942c081d905da3e540afc39707be251c13b413f8c6204fa074c14900fa053204ec06f005e1cd43088659063a1ca45fc85f7169e03a427c867d011a085c13a409b8136027406880d324fd03ce904808d01e606fa0aec651279e19520adc54300dd053e11a812c829b396438a4147a46645ec5bb402d945200b4579813b15a905063128629054104fe03281da827304fc3188139196504fe09f83fb02b2387209fc6270c560fec09cc159187504d60148065001a04ec5468aa52c1900a60148abd156a04ce31882dc82530194618412580ca17b2039c39700e5048e249936a8223044452a41218d6604bc380411f8642207c9f541118af6295a087c5ab00dd042e7ef841a82131b84a3d41078c621a4a07ac65d046d03a6393817e81cb11841a840e38dda056a070c7b70e6609fc88840d787420902064c81f284502ee63f80bb115d030e2bd8d1a817702ec060c52500dd02ee3e1810326d608ec05d80bd825e1c1205dc0b3054221f444187cb0e8e0cfc0978cd919762e2417b948501121994a248cd2816710cc0288b22815f0e4484740a9825e48e2053d71d130502863ee8b2a813f03b410240998dd6199c1d28822812b1c0443e88830f6e1d1c047d11101425212045c97309ea219c421911b0cce4e3442393a32622572434a40898cce18ac92f40839d26119c746408181be470c5ad407f9a5e4daa03ecae70b3e2782038c54500dd019e028806e80c317e42f885d31a5d0176575834a80b719045078437146501662bd8a8e80af1b8c97c40518e4e4dac36a905b0d4a2682026cd8b27c100e636a970a806f075c1d940318bae227a016c13502662f9a00ec5291439006e26a81bf01f2171200cc54900dd005e7e98a30802b1b744278608802300dc011824a801b31141c0400b874224a2003c3a525f1000e06682df2c750006000800b1d8a001c00a906d000611f423c906f20d21eb43a787f72e6d) (ReplayFast.packedGroup 6 0x226c2c893eb1ec2485c28892bd043a0b443d440b3815e05941d6832701321b8c1508667203e062c44988950f961f743eb93eb2466485c1b28367033a04341018251039a01bc05985550f5102ce32180b3174d059604c9707190627ac059cb59014902be05280af0542229404c80af054202cc05286e320ca05943a4812d18d62c8433292f7257a23040ec889315de0e5c17340b3914e0292057c099031202cc5cb8a43004e02bc05240b3813206245c48689074202ec0a080b283130294369818900e60aea0c4c0a50e462c8c05287250e461c344f589e902a7199c37181888167172433392bd1fe61fccb878893112a225c07681e90b6213d442887ab13a2181c41084a52c5502660a980b30542026405280bb212a087c192832918ae1bcc225421b85ee55d20a9c0650132030e5f180a50a4a279a059c099014a01948328be301660ca462b40b3814a4194032812d013a0a4c03388af0f8e2f8c2e486e301660d1204cc099018622bc2e480650dc602940a982a10282199ca4b891d046a2fc403892bd240a5c3c196818b1306224c110821b10e20454284850f09ea2744114c4a50451054e2e4806506be0a4c371812d013a2ff49f6832701671f3c3e487411092106c28f80b28133030c4578065014a0e9409680992776224c44a87cb0fae4fb40378545014e2fc204cc15300ca029406188af01320a8439083a50dc6009c33285ff0d4e0bb41e387ef0fe21f2c3eb93ed2b1a2fc20a9c3a507860d7c1dd90b28133189404c40c38dc6019c150866701860bdc00340c380ce0a840a9874b1136407c0618cba82a7029405480c3025a054c122c0711305054e193835f16423d4a061c0a5004e1c9447f939707220aea054c0a500ca08d45f8807113065c740964027871e009c32d88ae804f19740548bad004e34940618c870cb20a84590919281871c2c06140a9804e02a468c81530cb20a820a9c0a90cba054c5d1418987420624a744153843e19ec054870b014a4fd463d40c3a7ea0292054c65d004e029405482a120ca15ec09680b3814a2e94037824518fa087c2a28f6f02b2260a054c0a90e1602942bd93f50cba2e9417b821f284631f2054c0c3004f197405980a511ba310c32d88af0e2602a404e82a1001e1c2c0a98c870f8e009a0a9c65b115e02741508327212a5c1a059c00f0a1502a688280a580de1f0c0598153005e1f0c05980a902a602f444387f5115e0a840978065053a029460b8bfd0ee65b5c977944d142e0f1c332858116de07641768f9502be302a052d6770f8602cc45780a90542054c05e887d118a0a743ee87cb025e0a940528b97050a212c005820d0bae09fc33285c6854b054c4668397025e02f443e87dd0f9619dc106c79d03b2083214ec7c3016602a40a9812f00ca0a84457829d054a2cb456c8b0d16020054425800b07262c9a152c0650afe301c457829f825e19b214ec7c3016602a40a980bd110e22bc1508065014a0a742bf829f16de2eb43da8b96853f2314603429d9596231456c40a9816602a4468429b805e01ba142c065115e1f0c4808b6f175a2ea40528b970db60242054c7c3016601bc45780a9025908ee2bd81ac841b0e8418c40b38f86178403280b306be0a1410682a1086602ec10682a100a22c72106c0bd11061d1c43e87b7025e08349b58219011e08ea142c0b306be178405d806529da2dba11dc10317f902ce05980650f860a841428c7f04764dac10c86e10e060f0c43e88870f961fd49f583e128990a2e98881ec84771f0c032828518fe0a849b5821904762dbc5d6920b22fe1a34a11428580ca31fc142887d0f960a2c9b5821927d6279a145cc7f26d608649f58bfd180e126c68242858f86445c63f4283a83236fca5394ca850308641ef419192fe06445718f3084e74ddc02f8f0484cf05546df4259a7d648b462c425591b614aa124d4f5255108e66ae900683db4eec96a84bd074a0c9c3fa87d10e960f1c1e493eb22d603b40e581ec840b275471292d5074a24349dd84bd078e03b40e582cb040908066c08de8835b291c03780651a8e30040c183970472350c0d682451a8a02f4441874710fa1f743e5812f040235044bb942b1a7632fca759233043204ac471827f051a0e2c0bd85ef1c89060e0d680c1049234fc11c8d43173635144628182849306b41228d45017a21f43e58cbf00ca09549b54245818206b2100c1ad040203046a24201840234fc40f81ad017a21f43e58065180248b465f42019a8e06b411c8d43002a351412280191a3507a637186670c4a1724424885326f2080430440158cce18942e4835f017a00549da8089244e24a4441820110a61d1c90a8607288e12bc07881e8848b172411c8d430cce09220d6cd27048a35040d68d1b0472350c6a384dd0c5a30b4b874255aea63002129c1ad1a3608e46a182451a8218b463786eb0e0221f427a8d272ea234fc032936b118e3002122c1ad1a3608e46a182471a8a094c69f835b048a2e6c46b8182848b08e46a182531a7e06b468d82471a8a18dc63786e11a4e137449982ed06b64a2c10c859f1a8e1c0443d911b048a16041ef902e84a7060c1238d45047231bc6a181ad1a3618dc45a4249abba349a123d6eb00dd06b60d680191a8906b60d68c6f26d608640329231180106b60328d3f003235146a382391a8618c463786e10e02)) (q (ReplayFast.packedGroup 6 0x83a01dc03b00dd010600886d520f100ee00886d500823a0401d80271d0a11bc2348e7b20f239f201dce8508c2000c73880411d0203c401d85ab00221b5436986910902121c73e8e7b095e408c2748001103609b44038e6b23ae17942fd80971c7901060088489098a004407f84ff00771b54369803b09e6009c74284231cf619e407240118082004402184f300dd010e72586d50846009c73d84731d090106008803b80065852008c00304f600ec74080431c96004401d8003008239c4742809704c230a410480031cea1a4404282930dae1b54369800d04321afc387838d223209fc1548d131caa45f43ab9276810b1b4c36a8e3d0dae57c411e8e7a8083004435f870f086257e432840119d0a000c738803b00221a447404011810a0b2c2fd8e4b00760044230826504c63a040208e8710aa217430b88030eb239f46ab800910c10216725803b0022118412f826504c61b5c0018e750daa3a0413e8041108221743e0875905fe355c93b8293007e09ca020c461004a17ec01d86bd0e121c3c31c863d0082167c0378c0d032a23bc2d589811cce021c2c08699251e2b0a008c6d5004e021423a8010812f1afc387812f083e3f92041c625026502065ea863117b9018e36985bf0aa500ee01d8043800609f201dc03b1c9639ec0318e85008639f42368483004d010e36a91ce807700ec0018e711c963a1c7428ead08e61d3c01388032be611f473e403b800609ec26282e90076025c07c80da80770ba410480a5080a000c36a87110e121c3c36b80430152092c326805f007639c47258e551cde05340418297034e0202054c0030e221c3c32682bc808702a413485fb1d0a000c7388e4b1cfa39fc0218f0e81531b5436982651d0a395473f84a122c1029600186d50da609ec30b8e8508fa3652041c077010602949958e4e814b11942368e4c810b11cc2378e5280fb009c36a8e97008f118cb17401188463a2a001c0030022063a001c0250da63a1402380110006021404380fd04de000405482dd014a01f2054c011008e3a140018085010e1b5435f87090e1e04bc0b5952f1cc259fc0548138810b1b5438486d300520c3418f84f68007011c3698e671d0a118400880031c96021c07390e1010a04bc3aa816b014e1e647308195021e5bfa001c0030d7e1af413794b52cfd021e73387110e121c3c725808702e656240a640a58c0217fc73e84cf1d0d01f605280da808f1afc387952f0da61b5c742810100221b5435e87110e12036c0548c0d015e01f4023813500523a0c740814d044a56249e08e551cc204e46b186ad094e39ea03ec0cf01b21afc387895900f902be35f870f2c7102a606784ee808f1b0476d4011808e02a400886bf0d7a14f430f40478152011c35e86c306f502a602382650021021e0438e60808f011c008831b0152009494c86bd0e1e3032054c0110d7e1af40548619008d029e36a87110e121b4c38786d701d1011e00880470daa1af4742834f15d2009c1378e4b08e658a2023c0a71a5a00442fd85270d7e02bc001832301fa03dc059844f28e209ac7408e4b1caa39ac73e804706d502ce05380111a5a000c19180fd015e009c7428e8108ea392a001c6bf0d7a000a057cd2d0d7e1af408289592a360c8a053c0a7015e0c1c1df40af814e39e436a8b87185a01bc2a180270846104473d40a780221afc35e80a701a2000e06c8002814f029c00882650cfe00944c640a780221afc35e87110dae029c080826503ea3d5c06d80a988aa187a053c01104ca4f5c054806f0e12029c2e240a9820a02a406984fe81531afc35e89590c45029e00882650d7e1af494940a58d7e1c3ca9740879c9605c473340119d0a004436a86d302b63652008c6bf018e004407e86bf0e121c3c186896f0bba01f64b4864e808318d403780338a86009a008c0330da6004416e90e1062a3a1436a87110e121c3c36b82791c9600044a08601243239f4a8c814c802300cc18f830d0da60c5436a86bf0e221c2438786d71d0a009409782790022250490c814d00fa021c4c7815c80670c7413782db0e221c2438786d71c96010413480210066052c0a68fb71cc205bc1dd8a3f1cf1010618a826f0da60c74725826b1cd60104742831f05b6149c09782dd014a14f473e85fd08da3a1c6d18f331d0239fc07596da814b1b0caac40998dca0eb48bc40278132009c621404f874a0c9c1a387cb0fde0f242be804e8133091c052407580ca01d2045c3a706ae4ec2027c3a50faa1fbc449916b1ea6038c1e392d527760b54076858f042d009e027808b014a1c9401386d3224a48ea045c04f0116009c0528d93277e0e5c91d408b8116013c66c804f175a019460b832906be029483280bb212a0a82045c04f190e2eb46c9804f00ca305c69280a5011622bc03382a10a8a04b417b898316421efc66c408b814a4fb43e487d30a8a04b459080a719b1013e02780af00ca030a027c0af009e01945f8404f815e013c03382a1203e22543eb80a8809f0eb419680af01321b8c05288af009e02cc4c1806516de04b43a481590cca0d9ca7d92bc809f17241d680990dc60a840a08667203e48149a2970f0316224c035824f2c6e022c28f83eb022a013c11440b380e20292057c099014a02bc0b280b300ce22bc09682450b920eb419386e32e3a2f840ac87d50e9645d43e587dd2c6e) (q (ReplayFast.packedGroup 6 0x1f401494eb109650b410c84ec8053004c023802929da3292014c04100da49a41d08329008e00dc34494ed13ba00a2036c047179e53b4715404187420ca40239269002600dc2fd91ab04fe2a9c8be87e10fba086444d87ef26d63a9c6dc92472a462f3465284bd0396084c0204047800600dc93480bb0cb21b6c03e806f259234540238b9d12222e3c5ba809114d22f3a023c003008e01f401b92690176004c32c806f1a2a01b45f4832d18064b243448a69187e4f64051922680db011c93480bb006e01bc39386590db64ea410f94050c6a022c01381e31a99011e9348013006e01f403786591a2a317c9fd8bf6802749a405e88870fea21ec88d888310a621f43ee812f06be1b6c01b8689017601f40ca806d01662e744888b8f0f3a491c0058ea703960b2c07684bd008e072490f91c70026081c0c2953c816749a405e806d00fa00dc054808f0cb201bc43c8d152831023e43e87cb006e1a2405d8d4b00ca340461e922d0652028a036c00300fa00dc964806e808f0e8455383890d6e0ccc19881850f1e474441e81b1039e19d4036860a8087019461e403780ca010c62080bb1a9e49a401b80bd10fa340c3e58329068a028c6fc40378176010c6a78ca7006e38b49348df90dc2019462089df1a0602440be4043817634ac93480430186011c9d48df9247221ec88d8887011e087414580b3170224445c79239110e1fd443d911b10fa1f74ba0884b0f3a3a9c923800b03a20b4407684bd243d02ce9348df90186011c91c887d0fba1f2c03e8397041a02ca023c0c324d237e491c88870fea21f43ee804700ca02ec03e8c0301a20e5c32e80d917d24f6c5fb40d9808637e403280bb180649a400a8bf7187e002c069c2650cca5762068c0bb00ca300c9349239110e1fd45ba82f7248e2fda021cdf9006e019461e80bb1a96030c9348d010742010c42540c3a4d200dc05d812f0c62352c6528df90dc20e940618bcd018f065ca2640c3a4d204bc01b8631194a019461e80bb1a9637e41d28327052600ec680408fa4d200dc9059319194a02f443e87cb245a3402023c219006e01949348df90db6023c02380c3187a30ac9968c1a81874c646df4047a4d21b6c0978631194a30f41d2804727d5023e934803700ca02ec6a58199180500de05d902f1b864dac10c92690186023c6fc80c705ee00dc1d38c5e818f49a4a768b81025e53ac5c7408fa9da01945f48b75017a04bc43e88830f6e1d1c40f808e818737e4934806501860ae462040c3874a49a437094ed00ca030c0648b75289a001c9b587ef0cca086407040c3a4d253b403282f716ea047c9b5889504324eec346920a806348e443e87dd1e3a00c4ad740bb80fa0e440378d5102c102ce66e857b19d502be9b581231d8608bc0a140998dce0eb4b9d8099244a1c6c1a683668153174412a40a78cca199c0d140a58822009a051c8870fea21f43ee9523248e060455340a1853e167a04bcca500ce329a043c0ed035d00c63328030810b38640338e1a80fb2cc46d5857f168101a66cb96d10dee44ec584405786be167c58a805706be167c5b1405786be167c370805700ca01a4380887b110e446c0f6943080d31d1402b83a5222e57ac94793c310f61a3416581cb097a03b43e986750fd620f40e981eb00d60d8a02bc35f00ae17ec1d286e10dfa01940348007298219943f8887f0fae48e431785ff004e518caf7800c80d301941af859f00d2009c317802b0432482ca18406985da01941d293ad06be167c0318b5f03b64e9c55b40638cb24aba02bc59f1669011e3e487cb22361fbc6be871a80871b6c89093b729d650b4337804b052a3d7a01dc62b0db600ec6aa804110b20d5490b4041a8c62aac3ea8665014100ee315803b10b2518c55587d70d1a464201dd2170fb61f84346889b1b7100a6014801180ae0f1c2ff801080531b6c1768029058a00ec555918111aa12f407681cb035d00ee12685ff04ea08649d84029a42e45f43ef82190fae519413a40118fe21f5ca3140038076000c384870f0d4e00a4020803b00221204a0a86d50e221c24369870f1d0a04d4051814c808300a401d80110daa1c4438486d30e1e1b5c82e85510a7a50546ca8e991d2601f4b9a8063024e070c47a4029808200ec00880030daa1c24369870f00861a9ca0a8085008e1184243806f0b56150c2db80690052025c05280871ccd029600186d50da6397c73981390bfa0b72043c0971cc21b4c36a8029026a04e404382dd0bfa3a22034c03b00063a647328e771d2e3a4c7348069038e0b2c7d180f1095e20840e9409780763a1a043c0690d1a0b2c00887110dae03b40e3820f1d1e396c259822b024a0522023c03b282a000c38787090d4e1b5436980271b2a3a5c0238e92810b03fc2d985128087010400884812c061c3c01d86bf0c9d010601d80030e1e1c24353804100221b5438886d31d0a3984244973500c6053c0a6816d1ccd0106021803b00221afc35e87090da602140c7933d0082186c22a80cb0aa61714132826311de029a020c041004e00ec00187090e1e1aac36a86d31b2a3a6473b8e971d1a1a3c22340858076000c0088461090e12047448e931ce63a547318e911d1e064c34682cb00d2075407881e7094e08ac72b4043802210bc99e818f090e00ec0018e871cc23a0c7408e851cf639c416581d501e2) (ReplayFast.packedGroup 6 0x284040812f017a21f43ee887b2236221c3fa931901462e4c00a8b9101d2034c49440e980fa0284040812f017a21f43ee887b2236221c3fa931901462e4c17982fb002a2e4413288830e8e0d7c1d48717020e12c40da8000814706541d093b7109656847539247021a4cc43c792612335020603e85e1014618c40408b9300362e0a051c0a300fa03945639319043a1c04abe942d10fa21ec44380ed0f961f7488d8147068616f49779121039612f416580e916ee23ecb8f40e98516006c5c940a38db61b845c2407d814201bc32c8d1500fa02f4097810501d2529c07880a32a9a0482051c7cb0d120ca491680a30b7903c60788b9880fb04143e585e1001e01bc279865903c634541dd80e928ba03dc56381470256040443d888722361fd4084939903b20f24078807c821316047cc85b70e3a5d1c51341058bc221f405e800f00de078c080c0bd20c103de3e594a7043e4fb40978627245a318a078c5e10af60902074c0f117fe2fcc61380e9033e272c5348c2081d30e8427980e9025e189c0be8be481e3553c11d80f10fe221fc2bd80bd17ea006c5f340f181ee03c41d140f78bc2003c07b857b17e903de036924681e31a2409780bd10fa21ec2bd84f52236048449383a11d4e491c005879d01d212f417a82ef039613cc0e08027107a5d4433a40e5814204fc07280bd110e1fd403281db01e215ec61b81ad0242369c5b940f196e22ffc5f98da7184d039609f83bb00ca076c07280f1047e42ca078cc05000e2fba050c0650141039664586e10e0221f42f0806501c903ae5e48c37118a3852050c0a1138503a650b93e725dd031e1af83f91c19006e9e483a50fbe225400d8bb7233201fe2ab801080370f0c1d287df0fe222545db95af079246646dc817b04fe07642c086650aca1ccc03786cb00ae05d4328870b0e26006a003c0c717ae031c1d286e100fe1c6c00396d7112a0bdc719806529da047c5b6407f8dc2199403f868d0e0221ec443911b05160194aa5407f8dc2530497d87f10b0221fc4f294e50e0218c4719951d00fd031e37083370736031c318806528d21c04abe85bd10fa21ec0ec839709ea1f743e982e706f25afa063c875066e0e6c37094ed018e16f2072c0110ade0a0a071c40d004d038675585591dd1036e2a480270046493449b4073843e042a001c00300e50366001902081a3000c11640c380064b2205dc003133d02ce00189528153000ca7b40998006524a049c003104d02460018714811f000c368408b8c8a2c1409d8ad6809f48e42ec8700801f01940278027001e108c049808f082215ec045408f804e013c31a8093247221ec88d887d0fba13d404780990122322432e883101ae316a04cc027009e18d4049923910f61f4c43e87cb0846003c047806f0b56167c0ca83a5012e066c1dd90a8812f0e9436d93eb22f6088c68b942d0df655f2049c04f011e009c31a859f0e0a21f444387dd0fea024c6508c3727524c645e482190cba0e5c9ed8cf681271f2c2bd8c9315165294613409193622f9a047c027009e003c0d68411084615ec69b808b87760fe4854407d98da2ffc9f68b9880b3445c19383a510fa21ec44387cb22361f4c3fa81ed27764b5408494c1079219c4339923503aa0bd410b404f801e00dc023c0651a7900de023887b0fa621f43e5808b006e0a4c0278059193236240d6404f808e221c3fa887b0fa6446c52588c317da299c96a828b28c653041638226806f022c1a0804710fa1f2c0278195110e1fd443d911b006e292c4618bed1522287c53392d5078e343c92481cb05ea0bbc25e8575042d00de02388870fea21ec3e9887d0f9601640c18c991a2e24340b6917a801f003c01b815500fa022e6588abb1aee382a03ec15500fa02161bf8a9080fb099c0aa804710fa1f2c027819510f61f4c88d87dd0aaa01bc2d5807d19320c9c04c8cee80fb055402cc04710fa1f2c6bc404f93c2183c8bd8af8808f462c50d40418ade004201bc06f0006003c01b815517d61b840138c47275e220c3a38637008207c46ba8c1f09ba1a5c17683e28083003c0aa9430806f000c007815500de19646ba9430802302ec0088d2a805324dc013401180ca50640878010802718b401340118052011c0098df9002201bc01b868900ce025c4ee8df10276013c0204037806e01bcb758010806f01bc00980371bf201646fa8df30126325202cc01319160044014813b008e37e4a5281570f921f2c035911b0fde151402793bb040a199c042404780de011c0088723006e087c6fc80290a92009c1a48df50cf64fd464a4047802259540088037043e00a40238549004e0d24a4c8df2808f21343e8922d06120d2a021c327074a1f3201bc06f1bf2010c0238b81122216ac01480370021011e29280108087000c008872300e601f2020c5451c3100de5df813b009e15145e5402980b229fa009c0c1002337e401b80bb24d201f4009804700520a4c0548d4b194a0e940479239008638ac317802700ca30f402080111c5201b61768062808749a402380bb002600a4149807d006e02a46528d01065a352c1d291ab04fe4f2c1c2404180fa00dc93480bb002600a414980a9008e352c2d68ca48053011c0148d0129da0102014c041008e01b401494ed008501b602380bb29da352a020c047006e01f40548bcc80530e8493486db006e)))) (q (q (ReplayFast.packedGroup 6 0x1f2c19f8040800f0054032802b000e02f443e87cb103e5402003c02b002a014470a8ca1015e2cf424d8007030500ae0208015006206b424d8065005e4dac10c92290055011e2b2807e806300540288031002a01049b5821924623c0c62d4031802a4dac10c80410db604bca758b8d012a33ca00ac041001600c45e18e0b137a00dc69f80151932015c0ca806f0b56016200ac0310016333c05e88870fea21ec88d887d0fba1f2c0978031001600dc69f80411c16019400a81fa806f01bc0178046806300c4020800b006e00c4023c0471c4601ba018c06f005e0174018800b19c100c60208047006202f443e87cb110e1fd443d911b0fba04bc00a405d80160782023c00b19a101061b48065136a01bc032804703b60174a76804116e6196c24d818305ee02240948fa7043208dc0978be7000e5062020c07d00810206a7680ae80fb01f4332805d0ba20b8432d895f26d61ccca768ec304220a8c6e2407d80ba303c034cd1d04ee08bc9b5405d80ca002c69e4047801601bc02880468063002c43a402ba7d648b402e401b8016382c0d68c2f168a10846774015814648b2005c07d001601bc2cf80c3002a006c0158631027e323c6bb8a8680570054005859f00fa01bc0618155052600aca6e8c8f1bc626a46998701074a21f443d888722424bbc3ee87d30fea12f46728c152b1a548c88a9247038a027a015c015001605540158c6d1a6e01f432e8cbd2bbe00c4698402b802a002c2cf807d0cba0e5c149802b19261b84380887d10f6221c27a87dd0fa61fd467496bf05a64f6a015d239110e1fd443d87d3223621f43ee80150016167c03e815507f236e497786650b023e540158c592a46491c0ec82ed02be322a015c00b02aa00541fc93ad0db601f4149828b2d7e00aa00dc0150016167c03e806f018605541498253191236cc6db86e10c6248e4a70866710fa21ec3ee87d32d7e336a00ac57b002a002c2cf807d00de030c0aa85e104a630b4034863118c2006c70a406980160554129859f00fa01bc061804f10fa21ec44387dd22361fd42b883c700220bb40348ca1000e3852034c59f00fa197436d80d71d4e448c2c08280802b002c2cf807d00de030c0ca85ab02aa15ec1298c5b19ee33cc37086310e0221f443d87cb0fa6025c0328bf4801701a42bd80e90102002c03480bd10fa1f2c0498015064a0cd45f983470276295200ac57d16060104672801519c6175c37b808f00fa0e5c32e809b017a21ec88d812f0dfa1474048851b0e5a02a42f780ab07fe02ec3328f9502ea2664146904e817701f492f82ed13220f7a055ce5128ea159a054c5d70dee023c2b08e510fb2461a049c00b19d100ae0328bf2801701f432e800b012601ba005c069025e002c2bd8a8b12d602a2005c0690af603a403e865d013601a405e887b2236220c3a3887d0fba1f2c097806f0ade00440058a471a660e5c00a8d310dee175c05588e3005609fc146828f1d6e19947288499092e23bc05d8bff2466528c1c540bb866a379a055c219245a2ffc19a8231048602ea015c58100fa034c1ef400b80fa197405e88870fea21ec88d887d0fba13d40978ea72a46491c00580d70b02076417686650bd23e5410c815f005502a60328c2680d301a433280aa80d302a40748db31b6e00546d8807d19b602f443e87dd2c1209fc034921702fd01a603e80a901d236cc66d8db7002a36c405e887d0f960e641d081ad01e200ac034821901c902ae03e80a901d236cc66d8db7132e02f443d911b11061d1c0978293001624a475b810724be0b240eb81fc815301f4075839701d202f444387f510f6446c441874710fa1f74097806501561bdc2b8801100de35447ab81ad01ee4c6410c80ed0bae166c06980ef2d4602a407a40d3817a220c3a382ed01a64e92077c3970006238c1ef853f01dd03de03e80eb017a01bc6a881ad0ae2004403288870fea21ec88d8c3717ea491c0058ea702c6548a055c0eb00fa02ac078cd5100dd02ae03e80eb072e02f443e87dd0f9604bc0d680ab19e238441068128815703ac032807d072e02f443e80e900de3d5c2b88011110e1fd443d911b11061d1c3ee84f5025e272c86784a5043203b434b82ed0cba0b048dc83df015603be146813681db076c67980a31c2903ae015821900ca03aa074c06500fa01bc393800301d20864075c12f0a4103a603e802b01b30e5c33080d900dd039660c922d19b502862b1801080fb01f4040c29b02a901f6040807d014204bc9d480e48143020403e80a1118a537410f87432455028603e80e4810302045cc823b010301f40728081017a221c3fa88830e8e04bc03e80e917ba028417d83cb01de1a5a050c07d00ca020405e887d0fba221c3fa80e9172a0ca408087cb246603b409784f501e24c64111821d12322f740dc88830e8e03dc082807d00ca028405e887d0f962e5491980ed123204bc98c8223043a13d407881bf24c207948e887dd032a466c1c581850ade03aa082d3a503fe1a5a07bc0f712320ca40df9261050e0e12080c39f079207141c340f785e60e72078c5cb0bce148c07540ed826203aa074c07d010204bc98c80bd110e1fd443d911b10fa1f7405080a3172600545c880e901a6497a074c07d0142020409780bd10fa1f7443d911b110e1fd498c80a3172600545c886db01d2034c38c40e980fa) (q (ReplayFast.packedGroup 6 0x3c05a80af0076010c034834101621b9c2bd807f005e26dc10d80eb04fe196c053403b80d2003c05780b50082010c2bd803b0056014609d80c880571b9c14992330f92446c3e9920f29d25afa00dc0eb04320d6432d805c801f01bc031800f009e036404f400f80c600dc032805900a203ac39380870036087c01592f5074e0bb432c8517255e003a031c06501ea021c00d80630f9e1f24424911b241e02ac02880eb0af6027c061803b00fe087c2f5865901ad018e055809f00a203ac916821f0186020a00dc08700ca027c00d805901b2013c03184330151018e01b802b00ce03ac10f83a700da01ba00dc01b013e0364076806701d602ec0378413014a018c17683a7006503b6202821928e603ac20980ec81df496c10a40e98402163461c40d381a6047c0948ed481a704c476c40b580ca03da058c57b007501a62bd80688103404c8868559221101d677a85591df901ce85c8ed5024e430a02ecfa7017900be02e806900fa03bc33d8080802715ec027400d8266432a003c00700ea24bc04f400780ea001c185809f1ffe04fc1e0400780ea04dc00680b50dea01d418e872b005e004c0a88543016201cc00340b1820a1714058854080e702d42a1831d0e5601cc05885c480e7003405a86f5005e004c0a885410ade0412009c06500ea03dc069807500e6004c373832722f61f243e980f106cd034e03a80d1807615ec01b40b5816a01d4711809e801b003403a80d0801b196c00640af805602ae2bd8032810715ec03f407380ae010e2bd8080808315ec02e401b80ca03d2006c07506220c74176806501d602f4009801b01d2003404180ab00e5006e0758013003602bc0758041009e104c03f40418b924b6a00dc0eb13a213d4433801b25fe0104a4080428037006ca4081da812f04042f940758a8a025c496892f1ffe01d4932409da0524ca47de40978a8a152446e806500260524045cf8301163de4a688f7b023e04a474e8f7f01fe0ce2045c11d022a3dfc9278f7a802702740698065005e00b450a8013008f0eb4045401381a60194023809711ba283c0888e470026285447a86e3005e00b40f9871b112e1d1c34a82ed268a0934a67404780ca034c09588dd0a8a283c50a802f005a022c02383ad002e0274825901f112a1f5cb8e8ade808f034c095802f0222050404e8065142a00b446e8a0f11ea391c00988ff03161b1c86c817b008d050619480d300ca04ac454854511ba04440a0814300ea00b20a1c065142a1eec47a819d0315050609585450222237489f858100ca034c50a88a90282281c5a3902900ea05b47cc8fbc8283283c371813b00b62824acf8509105e20cc43888990b924e8c4f080511c8d04ae069809e822301940698549012d03e60c691748117022c08840db820a0282069c12b2ab6354439581f101b6171407c95650282150c2a292bf23aa58cc00f8391037a034c085853501410506017812b2ab61cac0f880db0b8a03e46a891d5004247dc95f8391037a457406988dd15e9036e06d813f925a24bc4a8859d00e9036e09581f1072206f406d95311aa2556c95f80d281b71cac6a8955b0a921514b9085b320ba475405c80da82733bfc5b08eb0826f07c404f41359f8205b48164133a1a615647fc400f817a003c0754131824a4352097c5510cae1c1a044c461011104b6230843c804f118c013412988d2009a093c467004d04962358026824711c4013407b80f6009a03cc079004d048623a8026823f11b4013411d88de009a08ac465004d043e2398026821b10dc013410b8aaa4672008c5670021042624c8010820f166400841058a2a0042081d5550491012602483dc820317841a940d1813e01bc1c880d081ef016407ac57b00f903c66b4809e810f01a42bd808680630ca4193803081df01f4076c21f00fd001e003942081d7001c0b440a7800e029a074c00717a503960038b4281a7001c0d240c9800e438205ec00705b902ee00387e4815f001cb2040ab800e08f2054c00704ad028e003811c813f001c59d4097800e2b9a04ac0071531024e00389ae8113001c31d4087800e3512042c0071b6902060038c9080ff001c5dd407d800e3092034c0071a6901760038de080b3001c61a4057800e327a027c007178d010e0038bda8083001c5ef403b800e379201bc0071c2d00ce0038ce68063001c633402b800e33d200dc00718a900560038e12801f18a4013400ba9ca0042003c00b29da001a005c00b010a002c43a80410db6003c48f800b1c65003e0378037000e0a4c020800b035a00541cb8cef18e60ca400d80bd009e003c64c88250076381a00dc87d110e0b9c3fa84f0802b00dc005806500ae326400d80bc800f01bc00a80070206126c6ec801526d608649188040800f00ac018923910fa1f2c00a800700824dac10c94eb069604ec0884031802a00ac0288041025e4dac10c803100660ae463b86df18c900ce5cf8b83122645fc0648f6f0086528425e82cb03aa021a018c031002a00ac00380410de24dac10c812f0afa15ec578867b161d00c600a936b043204bc015800700a2010404080690b0215ec12c83f9111d00ae00a804100564dac10c8031246231a2018c031002a00ac9b58219008248b43e888870e061c146518637006500c600a802b26d608640208051246232da015c0070af633a400a80bd10fa) (ReplayFast.packedGroup 6 0x44b96803d009a013c8288f352e8e422c14c8a20800f0024021905d00ee00dc03280070b6616fcb9a80ff0bda02349528397004647f400e80571d8601440218fbb217614a4031401d806e3ee4a9997472162007485540078012010c82e80370066019400280070006561c4849209293a4f0422d80cd023217142f682691f220e5c000829100d63b0c029894114920644015804903ee426a013d0a9004e42aa003c0050086417401d80671896001a01dc0090086012c854811d2165001e01c80050012010c82e8065000e42a479a8f772a66129caf68b70800f00ec2bd800680cf002401b80330b8a06ecba38b1113e6001a00dc037008600cc097801a80c742d419c8ed080c300dc03740558ece44fc0504007800e01546494051807602940284007800e031a02ec00706b9016600381f480af001c5324055800e0fe2001d6eb0005014e3dd800280a3001c5c3404f800e2de2025c007147d01260038ac6807b001c6d1403b800e30b201ccb59000500ce3918002804b001c69440198e0e000a008c3970386024405690fe801b065401d4009800e0eea002c0030032001c001800500ca00247bf8033002207e45168545001a117402d90c28023004485c8033000a4354012810f1daa312c8aa801f012e004e00180610bea1c2c204401180661d4c76a8195000a004cb4083f100723cf482181ab002100e6003855d0526108c92d8067092a09f2019c003000e01bc3918545001a17148a490c300664fd406983392a1e0d748574033800601bc00687230b8a4524861805121710036001854501a900260018009000a01949e0800d0dde1c1c38587230a9a14cc01990b912c6025a019cd5d250e046c01c400da1aa0024032914920ae00cc22d80cf2b0e3b5408780db2172061c0064033a7821162004d0c30006001c002806521aa034c08a80532b0e42e46ae8149023203cc38693f5147e534c8574005809e3b54002803d00121d9c0094009801240b4019804f2d8a01242db84d7002300340084049807a00142a6403d800e000c02780332d8a0194004902d0a8a53d49e080051daa43540099489021e116438580ef217100ce001807102d6000c002840280130014032804f1daa05cc52d8f7f00aa082c0144005800e000c0278ed50a8e15240128005009607e4a7a85a7032a002486980571f825b140ea81a903663fe479e8479022600f485c803300921d3c86587872d36061202bc00700065554a7a816b2d0e1bccb2f80b70131012e001854700ca013c76a902d02e6296c0258f7f13164fd408b81490e1a5242002c065009e3b542458005205a05cc52d80551efd001600380032186435400285fd21ae180400082e90bf6152401294f5054e1c840338bf900ae5a1c7e04009800e013c76a80dd01be039c79e902d020606ccb6240058006001c2a4804f00ba430c24590d5004a3b5402c85e10112215442e88030eb20014096800900665d3479e80dd01ce02e481682332712040c14481ab07b5001600190d50a92013c02e80590bc2022442e875910ae471c24581952186151c76a80c5017e12e425a974d21a6432c00281451fae06147fc405d800e01940278ed503f2052481681731efd01660018007009e122c03280250a92151c76a80571f8201547bf8173205a53d4aaa92d302d6059cb4390d30016597c0744057809e01940a896c527822b6a027c0030032001c032804f00ae04d47bf8053205a561c82e89d7019a3cf48508909293a052408c8ff901e60e5c1de8291215e4e148484057800601c4001801900061534292816a809f000c07d804f0e4615142a4808d0672008c85c8051218604bc22d4051822a4352027c0071209012e001807700ca05cc52d8f7f00aa045c93684350a8e01ca01dc03b00871524001403b808200ec02187a3000e01040d693a71bb1010e00380650dca06b45f38017074a05640ee80f9121a163c2c887f10fda1e0c3eb852f223605e41b38363021a4eec03d832f05aa06da020c0c1000500ee2bf806f1b5200de2a280028067037cba6401b81a6534400d402f805e048408e81291dcd00be0178eed004e3bca018c031006600dc01d810f00ea3aba01dd0f70ab2401201bc121023a0382019c0330242047477540339dfa043c87d4031827210fc0918080805f048c09290f4805742fc86b80272191006e768801381a6004c8634015a9a2493c8548123215d004e09090c2801f047c03c809c8007000c003c00700dd000e04f80d100ca00ac0178013015e003c001872d0cba026c07b8397005e021c00d80150ae2054c05e83a101ee00cc3f78893006100ce32e83970fba0b9c90b81ef04fe077cb0440318bae0e8432e92472a460bb40ec803111ce041c08280ad01420424059402f810e00ac007801b002a021403e8033012601fc1d083970cba000c396856f005e076417387ef1126491ca7482ed017a1bdc2eb8031020e041447380a1011e02b408489308063028caed86e525bd00be028944a8057021c00d82f7016a02bc1d38219043e4dac075401b801e039200ac0b5032a003c01880af012a00bc00a8037035a015c03785ab00360e5c015803b05da0bec021827f0081010e553917d0fbe1f7402587d70fde345c66a9522808319748dc80a713f100ee3ed8359288209fc3a680bc8037013c33d82f72326006a017c00f0082))) (q (ReplayFast.packedGroup 4 0x162005c0010012001c0028037008601947de8fb900b621ac02c8a60800301940028009005a283c50a8007006e010c0088001001e002c3008fc4801f001402185ab001e3ef2008d05d00ca10c4136826f03220adc4fd400fa0ba01dc8558f3910d6011402c8063205205b40d081c7140e038c171400b941e016c086860502da531c012400980ca00140a480370086022a003c065000a052401b804301162854023802c800b00240028003008600dc003800b001e022c00d85bf032a16ac0258ecd1f724c7c812400f80ca010c8b4400b800e001400d85bf0b66010c01b800329a206542d580651d6a08e422f825b0232002c00785ce800b000c01b8043000e00cc03280050022006401486c5007200740098eb5293a017c57a401d8bea17c48fb87132aa5004e0218097217a42d408f8ece8023010c0198176800b001c2df80050b6e000c01b80430066006401786c70ece116c02a8035021600c2003c011000e010c01b800304ba121419c800510d642ac09490b28023010c01b800304ba4174032800706721d4c06680fd0bda0e5c024805d1d7251bc14840078086032c01b80330012001c13889d7025e007c011845b00260044002802700ba014485a40118086275c0118037006604bc22d802101fa561c138826f0012417403285bf0bda) (q (ReplayFast.packedGroup 1 0x54766400180ca00140048a15000e00dc02185ab0002002c007801700b63b44855803f10d601648149329027a0032007c065000a05245308efb10d6) (ReplayFast.packedGroup 0 0x104030816b00de000c00380370086000412e845d20fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36559 : (runProg 6 (evenMask 217) (s36559,get4 s36559 0) p36559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h76 h79 h84 h92 h93 h102 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36559 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,Z7367,(R u1 Z3 1)⟩,⟨(R u1 Z814 1),(R Z4738 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R Z5342 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,(R Z5772 u106 106),Z2623,Z2623⟩⟩,⟨⟨(R Z164 u20 20),Z3861,(R Z7630 u116 116),(R Z164 u20 20)⟩,⟨Z1025,(R (R Z4852 u76 76) u102 102),Z1025,Z1025⟩,⟨(R u108 Z1853 108),Z5449,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2858,(R (R Z6550 u28 28) u92 92),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z368 71),Z4205,Z7824,(R u71 Z368 71)⟩,⟨Z1206,(R Z4967 u93 93),Z1206,Z1206⟩,⟨(R Z2080 u102 102),(R Z5560 u93 93),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6884,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z611,(R Z4474 u106 106),Z611,Z611⟩,⟨Z1461,Z5214,Z1461,Z1461⟩,⟨Z2401,Z5674,Z2401,Z2401⟩,⟨Z3430,(R (R Z7134 u28 28) u92 92),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3696,Z7428,(R u65 Z22 65)⟩,⟨Z883,(R Z4779 u76 76),Z883,Z883⟩,⟨Z1754,(R Z5368 u102 102),Z1754,Z1754⟩,⟨(R Z2664 u116 116),(R Z5806 u127 127),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z267,(R Z3974 u76 76),(R (R Z7692 u28 28) u92 92),Z267⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4873 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1931,(R (R Z5472 u106 106) u127 127),Z1931,Z1931⟩,⟨Z2920,Z6748,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z427 65),(R Z4270 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1228,Z4994,Z1228,Z1228⟩,⟨(R u46 Z2143 46),Z5591,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 Z3301 126),Z6940,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z663,(R Z4520 u102 102),Z663,Z663⟩,⟨Z1557,(R Z5246 u127 127),Z1557,Z1557⟩,⟨(R Z2449 u79 79),(R Z5701 u127 127),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3498,(R (R Z7192 u28 28) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R Z7477 u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z906 84),(R Z4800 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1790,Z5394,Z1790,Z1790⟩,⟨(R u117 Z2748 117),(R Z5862 u127 127),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4022 u76 76),(R (R Z7748 u28 28) u92 92),(R u7 Z312 7)⟩,⟨Z1128,(R Z4901 u76 76),Z1128,Z1128⟩,⟨(R u71 Z2010 71),(R Z5512 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2952 121),(R (R Z6796 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z472,(R Z4330 u106 106),Z472,Z472⟩,⟨Z1288,(R Z5013 u106 106),Z1288,Z1288⟩,⟨Z2241,(R Z5612 u106 106),Z2241,Z2241⟩,⟨Z3327,(R (R Z7000 u28 28) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R Z703 u110 110),(R Z4570 u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5270 u106 106),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u108 Z2499 108),(R Z5727 u102 102),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3547,(R (R Z7252 u28 28) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,Z7572,(R u65 Z70 65)⟩,⟨(R u84 Z948 84),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1818,(R Z5425 u93 93),Z1818,Z1818⟩,⟨(R u126 Z2813 126),(R (R Z6194 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4074,Z7770,(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z4946,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2048,(R (R Z5536 u93 93) u102 102),Z2048,Z2048⟩,⟨(R u57 Z3022 57),Z6850,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z519,(R Z4386 u93 93),Z519,Z519⟩,⟨Z1358,Z5045,Z1358,Z1358⟩,⟨Z2339,(R Z5654 u102 102),Z2339,Z2339⟩,⟨Z3376,Z7070,Z3376,Z3376⟩⟩,⟨⟨Z775,(R Z4648 u127 127),Z775,Z775⟩,⟨(R Z1657 u92 92),(R Z5313 u93 93),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2560,(R Z5750 u102 102),Z2560,Z2560⟩,⟨Z3596,(R (R Z7297 u28 28) u92 92),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3647,Z7377,(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R Z4742 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1717,(R Z5353 u106 106),Z1717,Z1717⟩,⟨Z2635,(R Z5777 u106 106),Z2635,Z2635⟩⟩,⟨⟨(R u84 Z183 84),Z3866,(R Z7641 u116 116),(R u84 Z183 84)⟩,⟨(R Z1047 u53 53),(R (R Z4857 u76 76) u102 102),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u108 Z1862 108),(R (R Z5454 u102 102) u106 106),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2878,Z6602,Z2878,Z2878⟩⟩,⟨⟨Z387,(R Z4212 u102 102),(R Z7835 u116 116),Z387⟩,⟨Z1210,(R Z4973 u93 93),Z1210,Z1210⟩,⟨(R u57 Z2086 57),(R Z5572 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3200 126),Z6895,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z625,Z4482,Z625,Z625⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5223 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2407,Z5681,Z2407,Z2407⟩,⟨Z3443,(R Z7143 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3713,(R (R Z7446 u28 28) u92 92),(R u65 Z26 65)⟩,⟨(R Z888 u20 20),(R Z4784 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1762 u106 106),(R Z5373 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2669,Z5817,Z2669,Z2669⟩⟩,⟨⟨Z271,(R Z3988 u76 76),(R (R Z7733 u28 28) u92 92),Z271⟩,⟨Z1108,(R Z4881 u76 76),Z1108,Z1108⟩,⟨(R u46 Z1939 46),Z5491,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R Z2927 u116 116),(R (R Z6769 u28 28) u92 92),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z436,(R Z4274 u106 106),Z436,Z436⟩,⟨(R u57 Z1242 57),Z4999,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R Z5599 u102 102),Z2207,Z2207⟩,⟨(R u126 Z3305 126),(R (R Z6961 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z679,(R Z4541 u102 102),Z679,Z679⟩,⟨Z1563,Z5253,Z1563,Z1563⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R Z5708 u102 102) u106 106),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3505,(R (R Z7205 u28 28) u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,(R (R Z7502 u28 28) u92 92),(R u1 Z42 1)⟩,⟨Z910,(R Z4806 u76 76),Z910,Z910⟩,⟨Z1794,Z5406,Z1794,Z1794⟩,⟨(R u117 Z2757 117),(R Z5872 u127 127),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4030 u76 76),(R (R Z7753 u28 28) u92 92),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),Z4922,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),(R (R Z5520 u93 93) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),(R (R Z6819 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z4340,(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5018 u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2285 108),(R Z5624 u127 127),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3337,Z7010,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z713 7),(R Z4583 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5276 u106 106) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z5732 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,Z7258,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3828,(R (R Z7589 u28 28) u92 92),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R Z4833 u76 76),Z969,Z969⟩,⟨Z1824,(R (R Z5430 u93 93) u127 127),Z1824,Z1824⟩,⟨Z2831,(R Z6342 u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z340 7),(R Z4081 u106 106),Z7777,(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R Z4951 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2055,(R (R (R Z5541 u93 93) u102 102) u127 127),Z2055,Z2055⟩,⟨(R u57 Z3032 57),Z6857,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4418 u93 93) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1365 u28 28),Z5054,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5658 u102 102),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3384,(R Z7080 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z782,Z4682,Z782,Z782⟩,⟨(R u1 Z1666 1),Z5319,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5756 u106 106),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3611,(R (R Z7310 u28 28) u92 92),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3663,(R Z7386 u116 116),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R Z4748 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,Z5358,Z1726,Z1726⟩,⟨Z2655,(R (R Z5782 u106 106) u127 127),Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,(R (R Z7647 u28 28) u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1070 u93 93),(R (R Z4862 u76 76) u106 106),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1897 u53 53),(R Z5462 u102 102),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2897,Z6642,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z396 1),Z4221,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1219 84),(R Z4981 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2099 57),(R (R Z5580 u93 93) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3206 126),Z6912,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4502,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u126 Z1542 126),(R Z5230 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2420,Z5690,Z2420,Z2420⟩,⟨Z3449,Z7173,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R (R (R Z7451 u28 28) u92 92) u116 116),(R u65 Z30 65)⟩,⟨Z895,(R (R Z4789 u76 76) u106 106),Z895,Z895⟩,⟨Z1766,(R Z5377 u106 106),Z1766,Z1766⟩,⟨Z2677,Z5844,Z2677,Z2677⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4006 u76 76) u102 102),(R (R Z7738 u28 28) u92 92),(R Z295 u102 102)⟩,⟨Z1118,(R Z4887 u76 76),Z1118,Z1118⟩,⟨(R u7 Z1986 7),(R Z5498 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),(R Z6777 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z450,Z4306,Z450,Z450⟩,⟨(R u57 Z1253 57),(R Z5004 u102 102),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2216 108),(R Z5603 u102 102),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3318,(R (R Z6982 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z686,(R Z4554 u106 106),Z686,Z686⟩,⟨Z1572,(R Z5259 u102 102),Z1572,Z1572⟩,⟨(R u46 Z2469 46),(R (R Z5712 u102 102) u106 106),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3521,(R (R Z7228 u28 28) u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3787,(R (R Z7522 u28 28) u92 92),(R u65 Z62 65)⟩,⟨Z935,(R (R Z4813 u76 76) u93 93),Z935,Z935⟩,⟨Z1802,Z5415,Z1802,Z1802⟩,⟨(R (R u117 Z2767 117) u125 125),Z6006,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4042 u76 76),(R (R Z7758 u28 28) u92 92),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z4931,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R Z5526 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6841 u28 28) u92 92),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z493,Z4350,Z493,Z493⟩,⟨Z1322,Z5027,Z1322,Z1322⟩,⟨(R u108 (R (R Z2292 u76 76) u106 106) 108),Z5635,(R u108 (R (R Z2292 u76 76) u106 106) 108),(R u108 (R (R Z2292 u76 76) u106 106) 108)⟩,⟨Z3352,Z7026,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z720 7),Z4594,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,Z5295,Z1640,Z1640⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5737 u102 102) u127 127),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3570,Z7267,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,(R (R Z7594 u28 28) u92 92),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z4839 u76 76) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1831,Z5434,Z1831,Z1831⟩,⟨Z2842,(R (R Z6494 u28 28) u92 92),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z344 7),Z4086,(R Z7789 u116 116),(R u7 Z344 7)⟩,⟨Z1186,(R Z4955 u102 102),Z1186,Z1186⟩,⟨Z2064,(R (R Z5546 u93 93) u106 106),Z2064,Z2064⟩,⟨(R u121 Z3047 121),Z6866,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z551,(R Z4429 u106 106),Z551,Z551⟩,⟨Z1384,(R Z5197 u102 102),Z1384,Z1384⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5663 u106 106),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3390,(R (R Z7108 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨Z800,Z4702,Z800,Z800⟩,⟨(R u65 Z1689 65),(R Z5328 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u116 116),(R Z5762 u106 106),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3616,Z7337,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R (R Z7413 u28 28) u92 92),(R u1 Z18 1)⟩,⟨Z864,(R (R Z4773 u76 76) u102 102),Z864,Z864⟩,⟨Z1735,(R (R Z5363 u102 102) u106 106),Z1735,Z1735⟩,⟨(R Z2660 u116 116),Z5790,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3885,(R Z7658 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R (R (R Z4867 u76 76) u106 106) u127 127),Z1082,Z1082⟩,⟨(R u117 Z1914 117),(R Z5467 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2908,(R Z6710 u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z418 65),(R Z4249 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1223,Z4989,Z1223,Z1223⟩,⟨(R u121 Z2125 121),(R Z5587 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6923,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z654,(R (R Z4514 u102 102) u106 106),Z654,Z654⟩,⟨Z1553,(R Z5236 u102 102),Z1553,Z1553⟩,⟨Z2428,Z5696,Z2428,Z2428⟩,⟨Z3472,Z7182,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3753,Z7468,(R u65 Z34 65)⟩,⟨(R u84 Z902 84),(R Z4796 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1777,Z5384,Z1777,Z1777⟩,⟨(R Z2689 u20 20),Z5855,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4011 u76 76) u106 106),(R (R Z7743 u28 28) u92 92),(R u7 Z302 7)⟩,⟨Z1124,(R Z4892 u76 76),Z1124,Z1124⟩,⟨(R u7 Z1995 7),(R Z5508 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z6786,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z455,Z4322,Z455,Z455⟩,⟨(R u121 Z1271 121),(R Z5009 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2221 108),(R Z5608 u106 106),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3322,(R (R Z6994 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨Z695,(R Z4562 u106 106),Z695,Z695⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5265 u102 102),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2488,(R Z5720 u102 102),Z2488,Z2488⟩,⟨Z3530,(R (R Z7248 u28 28) u92 92),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R Z7537 u116 116),(R u65 Z66 65)⟩,⟨Z943,(R (R Z4818 u76 76) u93 93),Z943,Z943⟩,⟨Z1814,(R (R Z5420 u93 93) u102 102),Z1814,Z1814⟩,⟨(R u126 (R u117 Z2800 117) 126),(R (R Z6130 u28 28) u92 92),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4058,(R (R (R Z7766 u28 28) u92 92) u116 116),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z4940,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2036,(R (R Z5531 u93 93) u127 127),Z2036,Z2036⟩,⟨Z3018,(R (R (R Z6846 u28 28) u92 92) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z503,(R Z4366 u127 127),Z503,Z503⟩,⟨(R Z1338 u92 92),Z5037,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2310,Z5645,Z2310,Z2310⟩,⟨Z3359,Z7056,Z3359,Z3359⟩⟩,⟨⟨Z758,Z4614,Z758,Z758⟩,⟨(R Z1653 u92 92),(R Z5306 u127 127),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u121 Z2547 121),(R (R Z5742 u102 102) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,Z7278,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z156,Z3854,Z7599,Z156⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z4846 u76 76),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u108 Z1846 108),Z5441,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u117 Z2852 117),(R (R Z6534 u28 28) u92 92),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z364 71),Z4116,(R Z7806 u116 116),(R u71 Z364 71)⟩,⟨Z1198,Z4960,Z1198,Z1198⟩,⟨Z2076,(R Z5553 u93 93),Z2076,Z2076⟩,⟨(R u121 Z3060 121),(R Z6872 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4434,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1390 u92 92),Z5209,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5667 u106 106),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3424,(R (R Z7129 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z4732 u127 127),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u65 Z1698 65),(R Z5334 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2612 u116 116),(R (R Z5767 u106 106) u127 127),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3627,(R (R Z7357 u28 28) u92 92),Z3627,Z3627⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,Z7371,(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z4739 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,Z5344,Z1706,Z1706⟩,⟨Z2625,(R (R Z5773 u106 106) u127 127),Z2625,Z2625⟩⟩,⟨⟨(R Z165 u20 20),Z3862,Z7631,(R Z165 u20 20)⟩,⟨Z1028,(R (R Z4853 u76 76) u102 102),Z1028,Z1028⟩,⟨(R u108 Z1855 108),Z5451,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u117 Z2863 117),(R (R Z6558 u28 28) u92 92),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4209 u102 102),Z7826,(R u71 Z369 71)⟩,⟨(R Z1207 u20 20),(R (R Z4968 u93 93) u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2081,(R Z5563 u93 93),Z2081,Z2081⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6889,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z620,(R Z4476 u106 106),Z620,Z620⟩,⟨Z1464,Z5219,Z1464,Z1464⟩,⟨Z2402,Z5675,Z2402,Z2402⟩,⟨Z3434,(R (R (R Z7135 u28 28) u92 92) u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3707,Z7438,(R u65 Z23 65)⟩,⟨Z884,(R Z4781 u76 76),Z884,Z884⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5370 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2665,Z5808,Z2665,Z2665⟩⟩,⟨⟨Z268,(R Z3976 u76 76),(R (R (R Z7695 u28 28) u92 92) u116 116),Z268⟩,⟨Z1103,(R Z4874 u76 76),Z1103,Z1103⟩,⟨(R u46 Z1933 46),(R Z5480 u127 127),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2924,(R (R Z6754 u28 28) u92 92),Z2924,Z2924⟩⟩,⟨⟨(R u65 Z428 65),(R Z4271 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1232,Z4995,Z1232,Z1232⟩,⟨(R u46 Z2154 46),Z5592,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3302 126),(R (R Z6949 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4524 u102 102),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1559,(R Z5247 u102 102),Z1559,Z1559⟩,⟨(R (R Z2450 u79 79) u127 127),Z5705,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3500,Z7193,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,Z7478,(R u1 Z39 1)⟩,⟨Z907,(R Z4801 u76 76),Z907,Z907⟩,⟨Z1791,Z5400,Z1791,Z1791⟩,⟨(R u117 Z2749 117),Z5866,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4025 u76 76),(R (R Z7749 u28 28) u92 92),(R u7 Z314 7)⟩,⟨Z1129,(R (R Z4902 u76 76) u127 127),Z1129,Z1129⟩,⟨(R u71 Z2012 71),(R Z5515 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2953 121),Z6800,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z483,(R Z4331 u106 106),Z483,Z483⟩,⟨Z1296,(R Z5014 u106 106),Z1296,Z1296⟩,⟨(R u108 Z2273 108),(R Z5614 u106 106),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3328,Z7001,Z3328,Z3328⟩⟩,⟨⟨(R Z704 u110 110),(R Z4577 u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1606,(R Z5271 u106 106),Z1606,Z1606⟩,⟨Z2500,(R Z5729 u102 102),Z2500,Z2500⟩,⟨Z3548,(R (R Z7254 u28 28) u92 92),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R (R Z7578 u28 28) u92 92),(R u65 Z71 65)⟩,⟨(R u84 Z950 84),(R (R Z4828 u76 76) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1819,(R Z5426 u93 93),Z1819,Z1819⟩,⟨(R u126 Z2816 126),Z6206,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4076,Z7771,(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),Z4947,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,(R (R Z5537 u93 93) u102 102),Z2052,Z2052⟩,⟨(R u57 Z3029 57),Z6851,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z535,(R Z4396 u93 93),Z535,Z535⟩,⟨(R Z1362 u28 28),(R Z5046 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5655 u102 102),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3378,(R (R Z7072 u28 28) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z777,Z4654,Z777,Z777⟩,⟨(R Z1658 u92 92),Z5315,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2564,(R (R Z5751 u102 102) u127 127),Z2564,Z2564⟩,⟨Z3608,Z7298,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3649,(R Z7381 u116 116),(R u1 Z11 1)⟩,⟨(R u65 Z843 65),(R Z4744 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1718,Z5355,Z1718,Z1718⟩,⟨Z2637,(R (R Z5778 u106 106) u127 127),Z2637,Z2637⟩⟩,⟨⟨(R u84 Z186 84),Z3868,(R (R Z7643 u28 28) u92 92),(R u84 Z186 84)⟩,⟨(R Z1049 u53 53),(R (R (R Z4858 u76 76) u102 102) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1867 u116 116),(R Z5456 u102 102),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2884,Z6610,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z389 1),(R Z4215 u106 106),Z7836,(R u1 Z389 1)⟩,⟨(R u84 Z1213 84),(R (R Z4978 u93 93) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2091 57),(R Z5574 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3201 126),Z6901,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z632,Z4486,Z632,Z632⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5224 u93 93) u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2408,Z5682,Z2408,Z2408⟩,⟨Z3445,(R Z7150 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3715,(R (R Z7447 u28 28) u92 92),(R u65 Z27 65)⟩,⟨(R u84 Z891 84),(R (R Z4785 u76 76) u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5374 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2671,Z5823,Z2671,Z2671⟩⟩,⟨⟨Z287,(R Z3990 u76 76),(R (R Z7734 u28 28) u92 92),Z287⟩,⟨Z1112,(R (R Z4882 u76 76) u127 127),Z1112,Z1112⟩,⟨Z1977,(R Z5493 u127 127),Z1977,Z1977⟩,⟨Z2928,Z6771,Z2928,Z2928⟩⟩,⟨⟨Z440,(R Z4275 u106 106),Z440,Z440⟩,⟨(R u57 Z1244 57),Z5000,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2210 u44 44),(R Z5600 u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3306 126),Z6965,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z680,(R Z4546 u102 102),Z680,Z680⟩,⟨Z1564,Z5255,Z1564,Z1564⟩,⟨Z2454,(R (R Z5709 u102 102) u106 106),Z2454,Z2454⟩,⟨Z3506,Z7209,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3782,(R Z7510 u116 116),(R u1 Z43 1)⟩,⟨Z915,(R Z4807 u76 76),Z915,Z915⟩,⟨Z1796,Z5409,Z1796,Z1796⟩,⟨(R u117 Z2758 117),(R (R Z5990 u28 28) u92 92),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4032 u76 76),(R (R Z7754 u28 28) u92 92),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z4925,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),(R (R Z5521 u93 93) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z6823,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4342,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5019 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R Z2289 u106 106) 108),Z5626,(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3339,Z7016,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z714 7),(R Z4584 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5277,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2515 57),(R Z5733 u102 102),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3564,Z7259,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3829,(R (R Z7590 u28 28) u92 92),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z997 84),(R Z4835 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1825,Z5431,Z1825,Z1825⟩,⟨Z2832,(R (R Z6362 u28 28) u92 92),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z341 7),(R Z4082 u106 106),(R Z7780 u116 116),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R Z4952 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2056,(R (R Z5543 u93 93) u106 106),Z2056,Z2056⟩,⟨(R u57 Z3033 57),Z6860,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4422,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R Z1366 u28 28),(R Z5056 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2347 u125 125),(R Z5660 u102 102),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3385,(R (R Z7085 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨Z783,Z4686,Z783,Z783⟩,⟨(R u1 Z1668 1),Z5321,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5758 u106 106),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3613,Z7314,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R Z7390 u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z4749 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,Z5360,Z1729,Z1729⟩,⟨Z2656,(R Z5786 u106 106),Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3882,(R (R (R Z7650 u28 28) u92 92) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R (R Z4863 u76 76) u106 106),Z1076,Z1076⟩,⟨Z1908,(R (R Z5463 u102 102) u127 127),Z1908,Z1908⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6646 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4241,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),Z4982,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2100 57),(R Z5584 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3208 126),Z6919,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4506,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u126 Z1544 126),(R Z5232 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2423,(R Z5692 u127 127),Z2423,Z2423⟩,⟨Z3469,Z7175,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R (R Z7452 u28 28) u92 92),(R u65 Z31 65)⟩,⟨Z897,(R Z4790 u76 76),Z897,Z897⟩,⟨Z1768,(R Z5379 u106 106),Z1768,Z1768⟩,⟨Z2678,(R Z5846 u127 127),Z2678,Z2678⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4007 u76 76) u102 102),(R (R (R Z7739 u28 28) u92 92) u116 116),(R Z296 u102 102)⟩,⟨Z1119,(R (R Z4888 u76 76) u127 127),Z1119,Z1119⟩,⟨(R u7 Z1987 7),Z5500,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),Z6780,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z452,Z4308,Z452,Z452⟩,⟨(R u57 Z1254 57),(R Z5005 u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2217 108),(R Z5605 u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3319,(R Z6990 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z689,(R Z4555 u106 106),Z689,Z689⟩,⟨Z1574,(R Z5261 u102 102),Z1574,Z1574⟩,⟨(R u108 Z2485 108),(R (R Z5714 u102 102) u106 106),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3522,Z7232,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,(R (R Z7525 u28 28) u92 92),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),(R (R Z4814 u76 76) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1805,(R Z5416 u127 127),Z1805,Z1805⟩,⟨(R (R u117 Z2769 117) u125 125),Z6010,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4046 u76 76) u127 127),(R (R Z7760 u28 28) u92 92),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z4936 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R Z5527 u93 93),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6842 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z496,Z4358,Z496,Z496⟩,⟨Z1331,Z5029,Z1331,Z1331⟩,⟨(R u108 (R (R Z2294 u76 76) u106 106) 108),(R Z5637 u127 127),(R u108 (R (R Z2294 u76 76) u106 106) 108),(R u108 (R (R Z2294 u76 76) u106 106) 108)⟩,⟨Z3353,Z7037,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z722 7),Z4596,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1642,Z5301,Z1642,Z1642⟩,⟨(R u121 Z2541 121),(R Z5738 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,Z7272,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3839,(R (R (R Z7595 u28 28) u92 92) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4841 u76 76),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1834,Z5437,Z1834,Z1834⟩,⟨Z2843,Z6506,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z361 71),Z4088,(R Z7794 u116 116),(R u71 Z361 71)⟩,⟨Z1191,(R Z4956 u106 106),Z1191,Z1191⟩,⟨Z2073,(R (R Z5548 u93 93) u106 106),Z2073,Z2073⟩,⟨(R u121 Z3048 121),(R Z6867 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z557,(R Z4430 u106 106),Z557,Z557⟩,⟨Z1386,(R Z5198 u106 106),Z1386,Z1386⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5664 u106 106),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3413,Z7112,Z3413,Z3413⟩⟩,⟨⟨Z804,(R Z4706 u127 127),Z804,Z804⟩,⟨(R u65 Z1692 65),(R (R Z5329 u93 93) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u116 116),(R Z5763 u106 106),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3617,Z7347,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,Z7417,(R u65 Z19 65)⟩,⟨Z871,(R (R Z4774 u76 76) u106 106),Z871,Z871⟩,⟨Z1736,(R Z5365 u102 102),Z1736,Z1736⟩,⟨(R Z2661 u116 116),Z5793,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3886,(R (R Z7688 u28 28) u92 92),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R Z4868 u76 76),Z1088,Z1088⟩,⟨(R Z1919 u102 102),(R Z5468 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2912,Z6725,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z421 65),Z4254,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1225 84),(R Z4990 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2126 121),(R Z5588 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6926,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4515 u102 102) u106 106),Z657,Z657⟩,⟨Z1554,(R Z5237 u106 106),Z1554,Z1554⟩,⟨Z2429,(R Z5697 u127 127),Z2429,Z2429⟩,⟨Z3475,Z7183,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z35,Z3754,(R Z7472 u116 116),Z35⟩,⟨(R u84 Z903 84),(R Z4797 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1787,Z5387,Z1787,Z1787⟩,⟨(R Z2690 u20 20),(R Z5856 u127 127),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4012 u76 76) u106 106),(R (R Z7745 u28 28) u92 92),(R u7 Z304 7)⟩,⟨Z1125,(R (R Z4893 u76 76) u127 127),Z1125,Z1125⟩,⟨(R u7 Z1996 7),(R Z5509 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6787,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z456,(R Z4326 u102 102),Z456,Z456⟩,⟨(R u121 Z1276 121),(R Z5010 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2222 108),(R Z5609 u106 106),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3323,(R (R Z6995 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨(R Z700 u110 110),(R Z4564 u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5266 u102 102),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2489,(R Z5723 u102 102),Z2489,Z2489⟩,⟨Z3534,(R (R Z7249 u28 28) u92 92),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,Z7540,(R u65 Z67 65)⟩,⟨(R u84 Z944 84),(R (R Z4820 u76 76) u93 93),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1815,(R (R Z5421 u93 93) u106 106),Z1815,Z1815⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6142,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4060,(R (R Z7767 u28 28) u92 92),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1161 71),(R Z4941 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2038,(R (R (R Z5532 u93 93) u102 102) u106 106),Z2038,Z2038⟩,⟨(R u57 Z3019 57),(R (R Z6847 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z512,(R (R Z4379 u93 93) u102 102),Z512,Z512⟩,⟨Z1339,Z5039,Z1339,Z1339⟩,⟨Z2332,(R Z5646 u127 127),Z2332,Z2332⟩,⟨Z3372,(R (R Z7058 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z764,Z4624,Z764,Z764⟩,⟨(R Z1654 u92 92),Z5310,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u121 Z2548 121),(R Z5744 u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,Z7280,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z159,Z3858,Z7615,Z159⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R Z4848 u76 76) u127 127),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z1848,(R Z5443 u102 102),Z1848,Z1848⟩,⟨(R u117 Z2854 117),(R (R Z6538 u28 28) u92 92),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z365 71),Z4193,Z7809,(R u71 Z365 71)⟩,⟨Z1202,Z4964,Z1202,Z1202⟩,⟨(R Z2077 u102 102),(R Z5554 u93 93),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R Z3069 u127 127),Z6873,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z599,Z4449,Z599,Z599⟩,⟨(R Z1391 u92 92),Z5210,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5669 u106 106),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3425,(R (R Z7130 u28 28) u92 92),Z3425,Z3425⟩⟩,⟨⟨(R Z808 u79 79),(R Z4734 u76 76),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u65 Z1700 65),(R Z5337 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z5768 u106 106),Z2613,Z2613⟩,⟨Z3632,(R (R Z7359 u28 28) u92 92),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,Z7372,(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R (R Z4740 u76 76) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R Z5351 u127 127),Z1712,Z1712⟩,⟨Z2632,(R Z5774 u106 106),Z2632,Z2632⟩⟩,⟨⟨(R Z166 u20 20),Z3863,(R (R Z7633 u28 28) u92 92),(R Z166 u20 20)⟩,⟨Z1044,(R (R Z4854 u76 76) u102 102),Z1044,Z1044⟩,⟨Z1857,Z5452,Z1857,Z1857⟩,⟨(R u117 Z2864 117),(R (R (R Z6562 u28 28) u92 92) u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4210 u102 102),(R Z7830 u116 116),(R u71 Z370 71)⟩,⟨(R Z1208 u20 20),(R (R Z4969 u93 93) u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2082 u102 102),(R Z5569 u93 93),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z6891 u28 28) u92 92),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z621,Z4477,Z621,Z621⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5221 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2403,Z5677,Z2403,Z2403⟩,⟨Z3437,(R (R Z7136 u28 28) u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3708,(R (R Z7444 u28 28) u92 92),(R u65 Z24 65)⟩,⟨(R Z885 u20 20),(R Z4782 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5371 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2667,(R Z5810 u127 127),Z2667,Z2667⟩⟩,⟨⟨Z269,(R Z3982 u76 76),(R (R Z7696 u28 28) u92 92),Z269⟩,⟨Z1105,(R (R Z4875 u76 76) u127 127),Z1105,Z1105⟩,⟨(R u46 Z1935 46),Z5482,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R Z2925 u116 116),Z6758,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4272 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,Z4996,Z1235,Z1235⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5597 u127 127),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3303 126),Z6953,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4526 u102 102),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1560,(R Z5248 u106 106),Z1560,Z1560⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5706 u127 127),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3501,Z7196,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,(R (R Z7491 u28 28) u92 92),(R u1 Z40 1)⟩,⟨Z908,(R (R Z4802 u76 76) u102 102),Z908,Z908⟩,⟨Z1792,Z5403,Z1792,Z1792⟩,⟨(R u117 Z2751 117),(R Z5867 u127 127),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4026 u76 76),(R (R Z7751 u28 28) u92 92),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R (R Z4903 u76 76) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),(R Z5516 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),(R (R Z6808 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4332 u106 106),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5015 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2274 108),(R Z5615 u106 106),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3333,Z7003,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z707 7),(R Z4579 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,(R Z5274 u106 106),Z1614,Z1614⟩,⟨(R Z2504 u110 110),(R Z5730 u102 102),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3550,(R (R (R Z7255 u28 28) u92 92) u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3826,Z7582,Z88⟩,⟨(R u84 Z952 84),(R Z4831 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1821,(R Z5428 u93 93),Z1821,Z1821⟩,⟨Z2825,(R Z6226 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),(R Z4079 u102 102),(R Z7774 u116 116),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z4949,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2053,(R (R Z5539 u93 93) u102 102),Z2053,Z2053⟩,⟨(R u57 Z3030 57),(R Z6854 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4399 u93 93),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1363 u28 28),Z5048,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5656 u102 102),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3380,Z7073,Z3380,Z3380⟩⟩,⟨⟨Z779,(R Z4672 u127 127),Z779,Z779⟩,⟨Z1659,(R Z5316 u102 102),Z1659,Z1659⟩,⟨Z2576,(R (R Z5752 u102 102) u127 127),Z2576,Z2576⟩,⟨Z3609,Z7301,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,Z7383,(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R Z4745 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,Z5356,Z1723,Z1723⟩,⟨Z2651,(R Z5780 u106 106),Z2651,Z2651⟩⟩,⟨⟨(R Z189 u76 76),Z3875,(R (R Z7645 u28 28) u92 92),(R Z189 u76 76)⟩,⟨(R u117 Z1053 117),(R (R Z4859 u76 76) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1893,(R Z5457 u102 102),Z1893,Z1893⟩,⟨Z2885,(R Z6622 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z392 1),(R Z4216 u106 106),(R Z7846 u116 116),(R u1 Z392 1)⟩,⟨(R u84 Z1215 84),Z4979,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2095 57),(R (R Z5576 u93 93) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3203 126),Z6909,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4490,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u126 Z1539 126),(R (R Z5225 u93 93) u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2413,Z5685,Z2413,Z2413⟩,⟨Z3446,Z7152,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,(R (R Z7448 u28 28) u92 92),(R u65 Z28 65)⟩,⟨(R u84 Z892 84),(R Z4787 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5375 u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2672,Z5825,Z2672,Z2672⟩⟩,⟨⟨Z290,(R (R Z3996 u76 76) u93 93),(R (R Z7735 u28 28) u92 92),Z290⟩,⟨Z1114,(R Z4884 u76 76),Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z5494,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2929 u116 116),Z6773,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z441,(R Z4276 u106 106),Z441,Z441⟩,⟨(R u57 Z1248 57),(R Z5001 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2212 u44 44),(R Z5601 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3315 u127 127),(R (R Z6972 u28 28) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z683,(R Z4547 u102 102),Z683,Z683⟩,⟨Z1566,(R Z5257 u127 127),Z1566,Z1566⟩,⟨(R u46 Z2458 46),(R (R Z5710 u102 102) u106 106),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3517,(R (R Z7217 u28 28) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3783,(R (R Z7512 u28 28) u92 92),(R u1 Z44 1)⟩,⟨Z917,(R Z4808 u76 76),Z917,Z917⟩,⟨Z1797,Z5410,Z1797,Z1797⟩,⟨(R u117 Z2761 117),Z5998,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4038 u76 76),(R (R Z7756 u28 28) u92 92),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z4926 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),(R (R Z5522 u93 93) u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),(R (R Z6839 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z491 u106 106),Z4344,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1319,(R (R Z5020 u106 106) u127 127),Z1319,Z1319⟩,⟨(R u108 (R (R Z2290 u76 76) u106 106) 108),Z5627,(R u108 (R (R Z2290 u76 76) u106 106) 108),(R u108 (R (R Z2290 u76 76) u106 106) 108)⟩,⟨Z3341,(R Z7020 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4586 u106 106) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1634,Z5286,Z1634,Z1634⟩,⟨(R u57 Z2521 57),(R Z5735 u102 102),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3566,Z7262,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R (R Z7591 u28 28) u92 92),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z4837 u76 76) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1828,(R Z5432 u102 102),Z1828,Z1828⟩,⟨Z2833,(R (R Z6410 u28 28) u92 92),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z342 7),(R Z4083 u106 106),Z7782,(R u7 Z342 7)⟩,⟨Z1182,Z4953,Z1182,Z1182⟩,⟨Z2061,(R (R Z5544 u93 93) u106 106),Z2061,Z2061⟩,⟨(R u57 Z3034 57),(R Z6861 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z547,Z4423,Z547,Z547⟩,⟨Z1378,(R Z5194 u93 93),Z1378,Z1378⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5661 u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3386,(R (R Z7097 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨Z798,Z4688,Z798,Z798⟩,⟨(R u1 Z1672 1),Z5324,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5759 u106 106),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3614,(R (R Z7322 u28 28) u92 92),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R (R Z7401 u28 28) u92 92),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R (R Z4750 u76 76) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1730,Z5361,Z1730,Z1730⟩,⟨Z2657,(R (R Z5787 u106 106) u127 127),Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3883,(R (R Z7651 u28 28) u92 92),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R (R Z4865 u76 76) u106 106),Z1077,Z1077⟩,⟨(R u117 Z1909 117),(R Z5465 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6650,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4246,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1221 84),Z4985,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2121 121),(R (R Z5585 u93 93) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6920,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z652,(R Z4510 u127 127),Z652,Z652⟩,⟨(R u126 Z1545 126),(R (R Z5234 u93 93) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2425,Z5693,Z2425,Z2425⟩,⟨Z3470,Z7179,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3750,Z7455,(R u65 Z32 65)⟩,⟨Z899,(R Z4793 u76 76),Z899,Z899⟩,⟨Z1771,(R Z5380 u106 106),Z1771,Z1771⟩,⟨Z2680,(R Z5851 u127 127),Z2680,Z2680⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4008 u76 76) u102 102),(R (R Z7741 u28 28) u92 92),(R Z297 u102 102)⟩,⟨Z1121,(R Z4889 u76 76),Z1121,Z1121⟩,⟨(R u7 Z1990 7),(R Z5502 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R (R Z6783 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z453,(R Z4314 u93 93),Z453,Z453⟩,⟨(R u121 Z1265 121),(R Z5006 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2219 108),(R Z5606 u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3320,(R (R Z6992 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z690,(R Z4556 u106 106),Z690,Z690⟩,⟨Z1579,(R Z5262 u102 102),Z1579,Z1579⟩,⟨(R u108 Z2486 108),(R (R Z5715 u102 102) u106 106),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3524,Z7235,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,Z7532,(R u65 Z64 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4815 u76 76) u93 93) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1808,(R Z5417 u127 127),Z1808,Z1808⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z6062 u28 28) u92 92),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4048 u76 76) u127 127),(R (R (R Z7761 u28 28) u92 92) u116 116),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z4937,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2032,(R Z5529 u93 93),Z2032,Z2032⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6843 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z497,Z4362,Z497,Z497⟩,⟨(R Z1336 u92 92),Z5034,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2295,Z5638,Z2295,Z2295⟩,⟨Z3355,(R (R Z7043 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z723 7),Z4601,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1646,(R Z5302 u127 127),Z1646,Z1646⟩,⟨(R u121 Z2542 121),(R Z5740 u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,Z7275,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3840,(R (R Z7596 u28 28) u92 92),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z4843 u76 76),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1837,Z5438,Z1837,Z1837⟩,⟨(R Z2848 u53 53),Z6514,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z362 71),Z4100,(R Z7801 u116 116),(R u71 Z362 71)⟩,⟨Z1196,Z4958,Z1196,Z1196⟩,⟨Z2074,(R (R Z5549 u93 93) u106 106),Z2074,Z2074⟩,⟨(R u121 Z3058 121),Z6869,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4431 u106 106),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1388 u92 92),Z5200,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5665 u106 106),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3415,(R (R Z7118 u28 28) u92 92),Z3415,Z3415⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4722,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u65 Z1694 65),(R (R Z5330 u93 93) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2610 u116 116),(R Z5765 u106 106),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3619,(R (R Z7354 u28 28) u92 92),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,Z7418,(R u65 Z20 65)⟩,⟨Z873,(R Z4775 u76 76),Z873,Z873⟩,⟨Z1738,(R Z5366 u102 102),Z1738,Z1738⟩,⟨(R Z2662 u116 116),Z5802,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3915,(R (R Z7690 u28 28) u92 92),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4869 u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1925,(R Z5470 u106 106),Z1925,Z1925⟩,⟨Z2913,(R (R Z6738 u28 28) u92 92),Z2913,Z2913⟩⟩,⟨⟨(R u65 Z422 65),Z4265,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1226 84),(R Z4991 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2128 121),Z5589,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6934,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4516 u102 102) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1555,Z5239,Z1555,Z1555⟩,⟨Z2432,Z5699,Z2432,Z2432⟩,⟨Z3488,Z7185,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,Z7474,(R u1 Z36 1)⟩,⟨(R u84 Z904 84),(R (R Z4798 u76 76) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1788,Z5391,Z1788,Z1788⟩,⟨(R Z2691 u20 20),Z5860,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4014 u76 76),(R (R (R Z7746 u28 28) u92 92) u116 116),(R u7 Z305 7)⟩,⟨Z1126,(R Z4895 u76 76),Z1126,Z1126⟩,⟨(R u7 Z1997 7),(R (R Z5510 u93 93) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),Z6790,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z459,(R Z4327 u102 102),Z459,Z459⟩,⟨(R u121 Z1277 121),(R (R Z5011 u102 102) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2224 108),(R Z5610 u106 106),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3325,(R (R Z6996 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R Z701 u110 110),(R Z4565 u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5267 u102 102) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u108 Z2497 108),(R Z5725 u102 102),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3545,(R (R Z7250 u28 28) u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,Z7546,(R u65 Z68 65)⟩,⟨(R u84 Z945 84),(R (R Z4823 u76 76) u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1816,(R Z5422 u93 93),Z1816,Z1816⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6162 u116 116),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z334,Z4064,(R (R (R Z7768 u28 28) u92 92) u116 116),Z334⟩,⟨(R u71 Z1163 71),(R Z4942 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2042,(R (R Z5534 u93 93) u102 102),Z2042,Z2042⟩,⟨(R u57 Z3020 57),Z6848,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z514,(R (R Z4383 u93 93) u106 106),Z514,Z514⟩,⟨(R Z1340 u92 92),Z5042,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2334,(R Z5652 u127 127),Z2334,Z2334⟩,⟨Z3373,Z7059,Z3373,Z3373⟩⟩,⟨⟨Z770,Z4625,Z770,Z770⟩,⟨(R Z1655 u92 92),(R Z5311 u127 127),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5745 u102 102),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3591,Z7294,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3859,Z7620,(R Z162 u20 20)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R Z4849 u76 76) u102 102) u106 106),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u108 Z1849 108),(R Z5444 u106 106),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u117 Z2855 117),(R (R Z6542 u28 28) u92 92),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z366 71),Z4194,(R Z7815 u116 116),(R u71 Z366 71)⟩,⟨(R Z1203 u20 20),(R Z4965 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2078 u102 102),(R Z5556 u93 93),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3071,Z6875,Z3071,Z3071⟩⟩,⟨⟨Z602,(R Z4470 u102 102),Z602,Z602⟩,⟨(R Z1392 u92 92),(R Z5211 u102 102),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5670 u106 106),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3427,(R (R Z7131 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z4736 u76 76),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u65 Z1701 65),Z5340,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,(R Z5769 u106 106),Z2619,Z2619⟩,⟨Z3633,(R (R (R Z7360 u28 28) u92 92) u116 116),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R Z7375 u116 116),(R u1 Z6 1)⟩,⟨(R u1 Z828 1),(R (R Z4741 u76 76) u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1713,(R Z5352 u102 102),Z1713,Z1713⟩,⟨Z2634,(R Z5776 u106 106),Z2634,Z2634⟩⟩,⟨⟨(R u84 Z179 84),Z3864,Z7637,(R u84 Z179 84)⟩,⟨(R Z1046 u53 53),(R (R Z4856 u76 76) u102 102),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u108 Z1859 108),(R Z5453 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2876 u127 127),(R (R Z6566 u28 28) u92 92),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z386,(R Z4211 u102 102),Z7831,Z386⟩,⟨(R u84 Z1209 84),(R Z4971 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2083,(R (R Z5571 u93 93) u127 127),Z2083,Z2083⟩,⟨(R (R Z3119 u92 92) u116 116),Z6892,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z623,Z4478,Z623,Z623⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5222 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2404,(R Z5679 u127 127),Z2404,Z2404⟩,⟨Z3441,Z7139,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3712,(R (R Z7445 u28 28) u92 92),(R u65 Z25 65)⟩,⟨(R Z887 u20 20),(R (R Z4783 u76 76) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1761 u102 102),(R (R Z5372 u102 102) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2668,(R Z5815 u127 127),Z2668,Z2668⟩⟩,⟨⟨Z270,(R Z3986 u76 76),Z7699,Z270⟩,⟨Z1107,(R Z4876 u76 76),Z1107,Z1107⟩,⟨Z1937,Z5485,Z1937,Z1937⟩,⟨(R Z2926 u116 116),Z6761,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4273 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),Z4997,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,(R (R Z5598 u102 102) u106 106),Z2189,Z2189⟩,⟨(R u126 Z3304 126),(R Z6957 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4528 u102 102),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1562,Z5250,Z1562,Z1562⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5707 u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3503,Z7199,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,Z7492,(R u1 Z41 1)⟩,⟨Z909,(R (R Z4803 u76 76) u106 106),Z909,Z909⟩,⟨Z1793,Z5405,Z1793,Z1793⟩,⟨(R u117 Z2755 117),(R Z5868 u127 127),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4028 u76 76),(R (R (R Z7752 u28 28) u92 92) u116 116),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),Z4921,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),(R Z5519 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),Z6812,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4334,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5016 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2276 108),(R (R Z5616 u106 106) u127 127),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3335,(R Z7007 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z710 7),(R Z4582 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5275 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R (R Z5731 u102 102) u127 127),Z2507,Z2507⟩,⟨Z3551,(R (R Z7256 u28 28) u92 92),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3827,(R (R Z7588 u28 28) u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨Z961,(R Z4832 u76 76),Z961,Z961⟩,⟨Z1822,(R Z5429 u93 93),Z1822,Z1822⟩,⟨Z2830,(R (R Z6310 u28 28) u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z339 7),(R Z4080 u102 102),Z7776,(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z4950,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2054,(R (R Z5540 u93 93) u102 102),Z2054,Z2054⟩,⟨(R u57 Z3031 57),Z6856,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4414 u93 93),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R Z1364 u28 28),(R Z5050 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5657 u102 102),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3382,Z7076,Z3382,Z3382⟩⟩,⟨⟨Z780,Z4674,Z780,Z780⟩,⟨(R u1 Z1663 1),(R Z5317 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5755 u106 106),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3610,(R Z7305 u116 116),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3661,Z7385,(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R Z4746 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1724,Z5357,Z1724,Z1724⟩,⟨Z2652,(R Z5781 u106 106),Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3880,(R (R Z7646 u28 28) u92 92),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z4860 u76 76) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1894 u53 53),(R Z5461 u102 102),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2888,Z6634,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z395 1),Z4218,(R Z7852 u116 116),(R u1 Z395 1)⟩,⟨Z1217,(R Z4980 u102 102),Z1217,Z1217⟩,⟨(R u57 Z2097 57),(R Z5579 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3204 126),Z6911,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4494,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u126 Z1541 126),(R Z5227 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2418,(R Z5686 u127 127),Z2418,Z2418⟩,⟨Z3447,Z7162,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,(R (R Z7450 u28 28) u92 92),(R u65 Z29 65)⟩,⟨(R u84 Z894 84),(R (R Z4788 u76 76) u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1765,(R Z5376 u106 106),Z1765,Z1765⟩,⟨Z2674,Z5826,Z2674,Z2674⟩⟩,⟨⟨Z294,(R Z4002 u76 76),(R (R Z7736 u28 28) u92 92),Z294⟩,⟨Z1116,(R Z4886 u76 76),Z1116,Z1116⟩,⟨(R u7 Z1984 7),Z5496,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2930 u116 116),Z6774,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z443,Z4278,Z443,Z443⟩,⟨(R u57 Z1250 57),(R (R Z5002 u102 102) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2213 u44 44),(R Z5602 u102 102),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3317,(R Z6980 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z684,(R Z4548 u102 102),Z684,Z684⟩,⟨Z1571,(R (R Z5258 u102 102) u106 106),Z1571,Z1571⟩,⟨Z2463,(R (R Z5711 u102 102) u106 106),Z2463,Z2463⟩,⟨Z3519,Z7221,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3784,(R Z7520 u116 116),(R u1 Z45 1)⟩,⟨Z932,(R (R Z4812 u76 76) u127 127),Z932,Z932⟩,⟨Z1799,(R Z5411 u127 127),Z1799,Z1799⟩,⟨(R (R u117 Z2766 117) u125 125),Z6002,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4040 u76 76),(R (R (R Z7757 u28 28) u92 92) u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z4927 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),(R Z5525 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),(R (R Z6840 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),Z4346,(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨Z1320,Z5026,Z1320,Z1320⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),Z5629,(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,⟨Z3351,Z7022,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z719 7),Z4592,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1635,Z5287,Z1635,Z1635⟩,⟨(R u121 Z2535 121),(R Z5736 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,(R Z7263 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3833,(R (R Z7592 u28 28) u92 92),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1002 84),(R (R Z4838 u76 76) u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1830,(R Z5433 u106 106),Z1830,Z1830⟩,⟨Z2834,(R (R Z6454 u28 28) u92 92),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z343 7),(R Z4084 u106 106),(R Z7785 u116 116),(R u7 Z343 7)⟩,⟨Z1184,Z4954,Z1184,Z1184⟩,⟨Z2062,(R (R Z5545 u93 93) u106 106),Z2062,Z2062⟩,⟨(R u121 Z3046 121),Z6863,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z548,(R Z4426 u102 102),Z548,Z548⟩,⟨Z1379,Z5196,Z1379,Z1379⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z5662 u102 102) u127 127),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3388,Z7101,Z3388,Z3388⟩⟩,⟨⟨Z799,Z4698,Z799,Z799⟩,⟨Z1680,(R Z5326 u127 127),Z1680,Z1680⟩,⟨Z2596,(R Z5761 u106 106),Z2596,Z2596⟩,⟨Z3615,Z7326,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,Z7405,(R u1 Z17 1)⟩,⟨Z859,(R Z4768 u76 76),Z859,Z859⟩,⟨Z1734,(R Z5362 u127 127),Z1734,Z1734⟩,⟨Z2658,(R (R Z5788 u106 106) u127 127),Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3884,Z7654,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R (R Z4866 u76 76) u106 106),Z1079,Z1079⟩,⟨(R u117 Z1911 117),(R Z5466 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6682 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4248,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1222,Z4986,Z1222,Z1222⟩,⟨(R u121 Z2123 121),(R (R Z5586 u93 93) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3231,(R (R Z6922 u28 28) u92 92),Z3231,Z3231⟩⟩,⟨⟨Z653,(R (R Z4513 u102 102) u106 106),Z653,Z653⟩,⟨(R u126 Z1546 126),Z5235,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2426,Z5695,Z2426,Z2426⟩,⟨Z3471,Z7180,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3752,(R Z7459 u116 116),(R u65 Z33 65)⟩,⟨(R u84 Z901 84),(R Z4794 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1773,(R (R Z5381 u106 106) u127 127),Z1773,Z1773⟩,⟨Z2683,Z5854,Z2683,Z2683⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4010 u76 76) u106 106),(R (R Z7742 u28 28) u92 92),(R Z298 u102 102)⟩,⟨Z1123,(R Z4891 u76 76),Z1123,Z1123⟩,⟨(R u7 Z1992 7),(R Z5507 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z6784,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z454,Z4318,Z454,Z454⟩,⟨(R u121 Z1270 121),(R Z5007 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2220 108),(R (R Z5607 u102 102) u127 127),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3321,(R (R Z6993 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z692,(R Z4560 u106 106),Z692,Z692⟩,⟨Z1584,(R Z5263 u102 102),Z1584,Z1584⟩,⟨(R u108 Z2487 108),(R (R (R Z5716 u102 102) u106 106) u127 127),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3528,Z7242,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,Z7533,(R u65 Z65 65)⟩,⟨(R Z942 u20 20),(R (R (R Z4816 u76 76) u93 93) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1813,(R Z5419 u93 93),Z1813,Z1813⟩,⟨(R (R u117 Z2771 117) u125 125),Z6074,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4056,(R (R Z7762 u28 28) u92 92),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R Z4938 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2033,(R Z5530 u93 93),Z2033,Z2033⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6845 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z499,Z4364,Z499,Z499⟩,⟨(R Z1337 u92 92),Z5036,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u46 Z2299 46),(R Z5642 u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3357,Z7055,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z725 7),Z4602,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1652,Z5305,Z1652,Z1652⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5741 u102 102),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3575,(R Z7276 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3841,Z7597,Z141⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4844 u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1845,Z5440,Z1845,Z1845⟩,⟨Z2850,(R Z6526 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z363 71),Z4114,Z7803,(R u71 Z363 71)⟩,⟨Z1197,Z4959,Z1197,Z1197⟩,⟨Z2075,(R (R (R Z5550 u93 93) u106 106) u127 127),Z2075,Z2075⟩,⟨(R u121 Z3059 121),Z6871,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4432 u106 106),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1389 u92 92),(R Z5208 u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5666 u106 106),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3422,(R (R Z7128 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z4730 u127 127),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u65 Z1695 65),(R Z5332 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2611,(R Z5766 u106 106),Z2611,Z2611⟩,⟨Z3620,(R (R Z7356 u28 28) u92 92),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R (R Z7424 u28 28) u92 92),(R u65 Z21 65)⟩,⟨Z882,(R Z4778 u76 76),Z882,Z882⟩,⟨Z1741,(R Z5367 u102 102),Z1741,Z1741⟩,⟨(R Z2663 u116 116),Z5804,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z247,(R Z3935 u106 106),(R (R Z7691 u28 28) u92 92),Z247⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4870 u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1928,(R Z5471 u106 106),Z1928,Z1928⟩,⟨Z2914,Z6742,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z424 65),Z4266,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1227 84),(R Z4992 u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 Z2141 46),Z5590,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6937,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u46 Z661 46),(R Z4518 u102 102),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1556,Z5244,Z1556,Z1556⟩,⟨Z2438,Z5700,Z2438,Z2438⟩,⟨Z3491,Z7189,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3757,Z7476,(R u1 Z37 1)⟩,⟨(R u84 Z905 84),(R (R Z4799 u76 76) u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1789,Z5392,Z1789,Z1789⟩,⟨(R u117 Z2746 117),(R Z5861 u127 127),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4020 u76 76),(R (R Z7747 u28 28) u92 92),(R u7 Z306 7)⟩,⟨Z1127,(R Z4896 u76 76),Z1127,Z1127⟩,⟨(R u71 Z2007 71),(R (R Z5511 u93 93) u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2951 121),(R Z6791 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z462,(R Z4328 u102 102),Z462,Z462⟩,⟨(R Z1282 u93 93),(R Z5012 u106 106),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2233,(R Z5611 u106 106),Z2233,Z2233⟩,⟨Z3326,(R (R (R Z6999 u28 28) u92 92) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z702 u110 110),(R Z4567 u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5269 u106 106),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u108 Z2498 108),(R Z5726 u102 102),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3546,(R (R Z7251 u28 28) u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R (R Z7568 u28 28) u92 92),(R u65 Z69 65)⟩,⟨(R u84 Z947 84),(R (R Z4824 u76 76) u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1817,(R Z5423 u93 93),Z1817,Z1817⟩,⟨(R u126 Z2809 126),Z6190,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4068 u93 93),Z7769,(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z4943,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2046,(R (R Z5535 u93 93) u102 102),Z2046,Z2046⟩,⟨(R u57 Z3021 57),Z6849,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z515,(R (R Z4384 u93 93) u106 106),Z515,Z515⟩,⟨Z1341,Z5044,Z1341,Z1341⟩,⟨Z2336,(R (R Z5653 u102 102) u106 106),Z2336,Z2336⟩,⟨Z3375,Z7062,Z3375,Z3375⟩⟩,⟨⟨Z774,Z4637,Z774,Z774⟩,⟨Z1656,(R Z5312 u127 127),Z1656,Z1656⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5746 u102 102) u127 127),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3593,Z7295,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z163,Z3860,Z7624,Z163⟩,⟨Z1023,(R (R Z4851 u76 76) u102 102),Z1023,Z1023⟩,⟨Z1851,Z5448,Z1851,Z1851⟩,⟨Z2857,(R (R Z6546 u28 28) u92 92),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z367 71),Z4196,Z7818,(R u71 Z367 71)⟩,⟨(R Z1205 u20 20),(R Z4966 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2079 u102 102),(R (R Z5558 u93 93) u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6881 u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z609,(R Z4472 u102 102),Z609,Z609⟩,⟨Z1393,(R Z5212 u106 106),Z1393,Z1393⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5671 u106 106) u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3428,(R (R Z7132 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z811,(R (R Z4737 u76 76) u93 93),Z811,Z811⟩,⟨(R u65 Z1703 65),(R Z5341 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,(R Z5771 u106 106),Z2620,Z2620⟩,⟨Z3635,Z7364,Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36559 ok36559)
