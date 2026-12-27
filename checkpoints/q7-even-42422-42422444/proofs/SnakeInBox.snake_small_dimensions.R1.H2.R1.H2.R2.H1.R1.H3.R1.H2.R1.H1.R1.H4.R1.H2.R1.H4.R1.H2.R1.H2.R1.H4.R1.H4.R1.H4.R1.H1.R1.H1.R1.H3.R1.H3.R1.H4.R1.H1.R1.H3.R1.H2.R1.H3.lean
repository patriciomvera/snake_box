import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s30040 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375473) (lf 90117) (lf 90117)) (node (lf 15101075601) (lf 900803493458673688) (lf 15101075601) (lf 15101075601)) (node (lf 14161600707) (lf 963870381587398710) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 6494001586253917896712) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7379382255801213173892) (lf 963856091224653852) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1450151) (lf 8486322014807327686684) (lf 1450151) (lf 1450151)) (node (lf 44535388921925) (lf 136347495645242) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 6272640659568023879692) (lf 811091) (lf 811091))) (node (node (lf 5570256915) (lf 1116992772206690358) (lf 5570256915) (lf 5570256915)) (node (lf 16174817457) (lf 810742499382820908) (lf 16174817457) (lf 16174817457)) (node (lf 1613973) (lf 1080973869248512072) (lf 1613973) (lf 1613973)) (node (lf 3547567) (lf 6494019608349008805910) (lf 3547567) (lf 3547567))) (node (node (lf 10268893321) (lf 9060728922) (lf 10268893321) (lf 10268893321)) (node (lf 9150449853405433594008) (lf 98962086772788) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1008928926440472734) (lf 1035951066443415642) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3424567) (lf 7305793452179133595690) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 8265105198911463276568) (lf 15235063971) (lf 15235063971)) (node (lf 47833655337027) (lf 8412724203990356328502) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040960171) (lf 882806691161735176) (lf 16040960171) (lf 16040960171))) (node (node (lf 95118293049477) (lf 819749699509993516) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994520700901422022666) (lf 864776896402423836) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7449731143) (lf 900825483691229248) (lf 7449731143) (lf 7449731143)) (node (lf 8523800679) (lf 5682272796012252938260) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182728842672787832836) (lf 105562176700480) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 169328347856932) (lf 1026915279751823404) (lf 169328347856932) (lf 169328347856932)) (node (lf 16577650887) (lf 8486511190180933402696) (lf 16577650887) (lf 16577650887)) (node (lf 3244303) (lf 7453376400973216923670) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897410068490) (lf 126452293746699) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956091) (lf 900818889976905780) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859683) (lf 1117015861346893920) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 909834889216999492) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 126452897726475) (lf 2483134469) (lf 2483134469)) (node (lf 11611185315) (lf 1080947481909264408) (lf 11611185315) (lf 11611185315)) (node (lf 1646665) (lf 1008911876090232890) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 8191246156226359771144) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 819754097288069172) (lf 1433739) (lf 1433739)) (node (lf 103915460059301) (lf 85767947386908) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843434569) (lf 105561572606016) (lf 62127843434569) (lf 62127843434569)) (node (lf 25233924214) (lf 6494019607249497178132) (lf 25233924214) (lf 25233924214))) (node (node (lf 30238247673875) (lf 109960223506504) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638307581975) (lf 8265042159511796252716) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040033) (lf 125351037190220) (lf 2040033) (lf 2040033)) (node (lf 3490073) (lf 6272640672762163413028) (lf 3490073) (lf 3490073))) (node (node (lf 10537312397) (lf 8264916047727113371672) (lf 10537312397) (lf 10537312397)) (node (lf 1581121) (lf 1116991671688183860) (lf 1581121) (lf 1581121)) (node (lf 195719848542244) (lf 7305541231908302716936) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391821) (lf 7674737355146901635140) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1105927) (lf 83572212580376) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 7379508363183486566428) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 6040420410) (lf 14027399365) (lf 14027399365)) (node (lf 62129856716849) (lf 7453151215494289850380) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731940489) (lf 1035926879402246196) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 1116978477548650524) (lf 11745452199) (lf 11745452199)) (node (lf 1080978823360086160) (lf 9150593972437638709312) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17249018049) (lf 7674755343157132083220) (lf 17249018049) (lf 17249018049))) (node (node (lf 118209782210711) (lf 117656804606038) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 94566456442924) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 630813) (lf 1008923970718351446) (lf 630813) (lf 630813)) (node (lf 3195179) (lf 855785095410728998) (lf 3195179) (lf 3195179))) (node (node (lf 10671579287) (lf 900803493190123544) (lf 10671579287) (lf 10671579287)) (node (lf 17248559289) (lf 1116992771199549494) (lf 17248559289) (lf 17248559289)) (node (lf 13208400238163494748198) (lf 7010438362724686807048) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490145)))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 1008911880251736208) (lf 8855337958876459368472) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 8338874188302428700867) (lf 1035927976699068470) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2040039) (lf 7674593206973476683784) (lf 2040039) (lf 2040039))) (node (node (lf 352267) (lf 1008892084880637963) (lf 352267) (lf 352267)) (node (lf 12416589989) (lf 864776894657544220) (lf 12416589989) (lf 12416589989)) (node (lf 44535388872717) (lf 1117015860944044090) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 7010528436916257636364) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 5100748811) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 8264961094718503436332) (lf 3959857203) (lf 3959857203)) (node (lf 47834326425623) (lf 8265105225299742343240) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227913) (lf 828759098526138390) (lf 3227913) (lf 3227913))) (node (node (lf 1253525) (lf 1035951068658057312) (lf 1253525) (lf 1253525)) (node (lf 1414164371814563866) (lf 7379562419573154644020) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122609909481630) (lf 1117018059967332442) (lf 122609909481630) (lf 122609909481630)) (node (lf 3440955) (lf 999900284157935664) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 1008889885857890328) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 1008906380545622070) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040681643) (lf 999900281473581064) (lf 16040681643) (lf 16040681643))) (node (node (lf 774704907479523466) (lf 94567060308012) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11611234467) (lf 8855301932278463594524) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 8412616123096857378880) (lf 14966989007) (lf 14966989007)) (node (lf 7986798647) (lf 7305586274501646270484) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147925139) (lf 1080969471201902603) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740181) (lf 94566456180780) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068439) (lf 1026930674659786824) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178773) (lf 6493992588950267789338) (lf 3178773) (lf 3178773))) (node (node (lf 86871888846986) (lf 136347898544139) (lf 86871888846986) (lf 86871888846986)) (node (lf 69823216705591) (lf 1035926877187440692) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913024067) (lf 1117018060370149476) (lf 6913024067) (lf 6913024067)) (node (lf 3162439) (lf 909835988728627270) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 810731504870522904) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565667) (lf 774704901707366428) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 1116998268757737530) (lf 44535120437257) (lf 44535120437257)) (node (lf 1648379043718676558) (lf 8781587002582412951560) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 1695879) (lf 98965375107124) (lf 1695879) (lf 1695879)) (node (lf 103915460010125) (lf 1080949679992700956) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192777) (lf 8486466149786613104704) (lf 62128917192777) (lf 62128917192777)) (node (lf 2039993) (lf 7674638249566820237332) (lf 2039993) (lf 2039993))) (node (node (lf 47832447000599) (lf 123154362794060) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512780695877238806) (lf 94564040409132) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2039961) (lf 8456454220) (lf 2039961) (lf 2039961)) (node (lf 3293467) (lf 855785095276511268) (lf 3293467) (lf 3293467))) (node (node (lf 846763051944411276) (lf 7379508360984463310872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 21475369008) (lf 1008905281033994292) (lf 21475369008) (lf 21475369008)) (node (lf 15369789605) (lf 6493920521460625080328) (lf 15369789605) (lf 15369789605)) (node (lf 3293521) (lf 8191264204709729747014) (lf 3293521) (lf 3293521)))) (node (node (node (lf 581639) (lf 1116976279532273688) (lf 581639) (lf 581639)) (node (lf 1324114369164140550) (lf 8412526031313100505116) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 13490495625) (lf 131948912148538) (lf 13490495625) (lf 13490495625)) (node (lf 202317723467824) (lf 6051207673089068548108) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1187977) (lf 98965107228724) (lf 1187977) (lf 1187977)) (node (lf 16040452263) (lf 9150593952646429409308) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 1026926276613275712) (lf 6107619411) (lf 6107619411)) (node (lf 1157561459784024256) (lf 828747003898052630) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 7896026205551489900678) (lf 1080981567373705302) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639157) (lf 9150620983040286703660) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701915) (lf 1117010363385856086) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391789) (lf 936849888703545382) (lf 3391789) (lf 3391789))) (node (node (lf 14966579351) (lf 1026904284635545624) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 864791190053584950) (lf 4765294659) (lf 4765294659)) (node (lf 16577847527) (lf 8191029983444245594120) (lf 16577847527) (lf 16577847527)) (lf 3424613)))) (node (node (node (node (lf 548883) (lf 3424627) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 83568924131352) (lf 2617548835) (lf 2617548835)) (node (lf 11953832472922519257092) (lf 8265105215404137693238) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2040037) (lf 7305676339897124077576) (lf 2040037) (lf 2040037))) (node (node (lf 1400971) (lf 1035913683047514123) (lf 1400971) (lf 1400971)) (node (lf 1515685) (lf 85767947239452) (lf 1515685) (lf 1515685)) (node (lf 5436465227) (lf 1117018059967332410) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 882806691430170636) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 123154362794042) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 9150404810258172526636) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672278) (lf 9150548940839411433544) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178765) (lf 882806692101259286) (lf 3178765) (lf 3178765))) (node (node (lf 1515673) (lf 1117015862219309152) (lf 1515673) (lf 1515673)) (node (lf 12953559197) (lf 8855301945472603127860) (lf 12953559197) (lf 12953559197)) (node (lf 15101321425) (lf 1117024657037197402) (lf 15101321425) (lf 15101321425)) (node (lf 3350935) (lf 7674737344151785357360) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (node (lf 55528357404707) (lf 8486511163792654336024) (lf 55528357404707) (lf 55528357404707)) (node (lf 98531217821735768159698950) (lf 1035927978309894198) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129757540335786) (lf 7674701293364533772296) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 647199) (lf 1008900883591462956) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 7896107269240841109532) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 900825487046672448) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 828752501322055700) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268876933) (lf 109960491532360) (lf 10268876933) (lf 10268876933)) (node (lf 103915996881045) (lf 8265006130714777223212) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761481) (lf 117653784674380) (lf 1761481) (lf 1761481)) (node (lf 3162391) (lf 828755800259641370) (lf 3162391) (lf 3162391))) (node (node (lf 15944730714125) (lf 8264843990133075312664) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372719) (lf 8265105214304626065460) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892579) (lf 1117024657439916144) (lf 1892579) (lf 1892579)) (node (lf 3293511) (lf 936859785516154954) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 864774700399067160) (lf 13221568645) (lf 13221568645)) (node (lf 15369347237) (lf 7895981168451274506268) (lf 15369347237) (lf 15369347237)) (node (lf 114912455614661) (lf 109957203165242) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175194343) (lf 6051198665889813790732) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600842271574581133446) (lf 900818890580885556) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707655931444491223180) (lf 8265105201110486532124) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553901350691461298487312) (lf 1008911876090445888) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17181802684) (lf 999900282278887444) (lf 17181802684) (lf 17181802684))) (node (node (lf 84023517438318590189256710) (lf 126452897726540) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642841255) (lf 1116987273641558060) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376087579) (lf 1117015860944044108) (lf 6376087579) (lf 6376087579)) (node (lf 3309861) (lf 7305793448880598712356) (lf 3309861) (lf 3309861))) (node (node (lf 6375596059) (lf 7084369463003828371480) (lf 6375596059) (lf 6375596059)) (node (lf 12953575609) (lf 900819985864540214) (lf 12953575609) (lf 12953575609)) (node (lf 1062975421309026468) (lf 7305577260705321746440) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3195229))) (node (node (node (lf 1630343) (lf 810733703893778460) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 819740897981153308) (lf 15503515811) (lf 15503515811)) (node (lf 14027399305) (lf 1008923970718318650) (lf 14027399305) (lf 14027399305)) (node (lf 16175194289) (lf 7305586270103599759372) (lf 16175194289) (lf 16175194289))) (node (node (lf 1712273) (lf 100064618446902) (lf 1712273) (lf 1712273)) (node (lf 62125695672337) (lf 1080949680932519964) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761491) (lf 9150666030031676768320) (lf 1761491) (lf 1761491)) (node (lf 3227907) (lf 828752501456273430) (lf 3227907) (lf 3227907))) (node (node (lf 153933305790484) (lf 123151745499147) (lf 153933305790484) (lf 153933305790484)) (node (lf 16711622839) (lf 7379517383576880857140) (lf 16711622839) (lf 16711622839)) (node (lf 52232909938767) (lf 8855446079352376918102) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244337) (lf 7305793449980110340134) (lf 3244337) (lf 3244337))) (node (node (lf 15100797085) (lf 83571339903000) (lf 15100797085) (lf 15100797085)) (node (lf 5033746499) (lf 8855301946572114755638) (lf 5033746499) (lf 5033746499)) (node (lf 15503777959) (lf 7674539163777948139528) (lf 15503777959) (lf 15503777959)) (lf 3359079)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 6644097059) (lf 1080947480969445400) (lf 6644097059) (lf 6644097059)) (node (lf 13490495621) (lf 1026920777310224438) (lf 13490495621) (lf 13490495621)) (node (lf 2040009) (lf 7231916385199915925512) (lf 2040009) (lf 2040009))) (node (node (lf 80999653353768227677749252) (lf 810742499986800684) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1515657) (lf 1116978477548388380) (lf 1515657) (lf 1515657)) (node (lf 5302214727) (lf 126452293746746) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 999900281742016524) (lf 8523817079) (lf 8523817079))) (node (node (lf 29138736029715) (lf 136348502523962) (lf 29138736029715) (lf 29138736029715)) (node (lf 12282388627) (lf 94563100737580) (lf 12282388627) (lf 12282388627)) (node (lf 14430134423) (lf 1080973869248626760) (lf 14430134423) (lf 14430134423)) (node (lf 3293453) (lf 7231979443291280621590) (lf 3293453) (lf 3293453))) (node (node (lf 50031738740763) (lf 1117018061242564708) (lf 50031738740763) (lf 50031738740763)) (node (lf 864795044384964764) (lf 900818887560986676) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17248821457) (lf 9150621011627589025888) (lf 17248821457) (lf 17248821457)) (node (lf 3473729) (lf 891817192172601406) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409359877) (lf 9060319243) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275589) (lf 8855464059666025971736) (lf 55528894275589) (lf 55528894275589)) (node (lf 8486430125394151096454) (lf 900825483422728250) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941677) (lf 7674728314962298044424) (lf 1941677) (lf 1941677))) (node (node (lf 1302673) (lf 1116987274648551468) (lf 1302673) (lf 1302673)) (node (lf 1351106279510458404) (lf 8486403079600620503068) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1712209) (lf 1026926274868248640) (lf 1712209) (lf 1712209)) (node (lf 1117028512710705334) (lf 828753600833699860) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12147990677) (lf 109960223211592) (lf 12147990677) (lf 12147990677)) (node (lf 846776247694688404) (lf 864785694911365164) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16711868617) (lf 1080981565829988428) (lf 16711868617) (lf 16711868617)) (node (lf 3293463) (lf 936849887898239002) (lf 3293463) (lf 3293463))) (node (node (lf 10537361557) (lf 6715389545532692463640) (lf 10537361557) (lf 10537361557)) (node (lf 105565935550622) (lf 1008905279020679220) (lf 105565935550622) (lf 105565935550622)) (node (lf 1859747) (lf 6272523563778688778248) (lf 1859747) (lf 1859747)) (node (lf 3162443) (lf 7674728344649111994430) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074183301) (lf 900803497686532120) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 8855211860285916020764) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399367) (lf 1080973869248479290) (lf 14027399367) (lf 14027399367)) (node (lf 16040911055) (lf 828743704692031500) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957261) (lf 1008905281637974068) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 1008892084881145884) (lf 11879702699) (lf 11879702699)) (node (lf 123709085524113) (lf 1116998268757950528) (lf 123709085524113) (lf 123709085524113)) (node (lf 1720444884563509310) (lf 7674728321559367811092) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 118207768879251) (lf 136348502523980) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802505322647) (lf 8412679162496524402732) (lf 135802505322647) (lf 135802505322647)) (node (lf 745549) (lf 126452293746764) (lf 745549) (lf 745549)) (node (lf 3260711) (lf 6494019617145101828134) (lf 3260711) (lf 3260711))) (node (node (lf 1302683) (lf 8486322012608304431128) (lf 1302683) (lf 1302683)) (node (lf 12953559225) (lf 1008906378532044854) (lf 12953559225) (lf 12953559225)) (node (lf 61029808136231) (lf 6051207670890045292552) (lf 61029808136231) (lf 61029808136231)) (lf 3277151))) (node (node (node (lf 79791760533807327459983364) (lf 85771235573788) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 7896026204447548293148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175202411205714526218) (lf 123151745499194) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16174948529) (lf 6493947545257412608012) (lf 16174948529) (lf 16174948529))) (node (node (lf 1812111379) (lf 1008906381149601846) (lf 1812111379) (lf 1812111379)) (node (lf 1369155863667154960) (lf 7379508371979579588652) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 14430134419) (lf 109957203198024) (lf 14430134419) (lf 14430134419)) (node (lf 3350935) (lf 7010510428015306260502) (lf 3350935) (lf 3350935))) (node (node (lf 10268893333) (lf 131950724382810) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 8412535051706494795828) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664121374) (lf 9150666042126304673878) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3424565) (lf 8191291208715307974694) (lf 3424565) (lf 3424565))) (node (node (lf 12953297041) (lf 8486367048604578218008) (lf 12953297041) (lf 12953297041)) (node (lf 13624713411) (lf 8265042165009354391606) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941383) (lf 6493992579054663139336) (lf 135805726941383) (lf 135805726941383)) (lf 3260783))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 155653) (lf 155653)) (node (lf 864778000343957648) (lf 900803494398197784) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 15235342531) (lf 100061598548022) (lf 15235342531) (lf 15235342531)) (node (lf 15504023753) (lf 828753600028393480) (lf 15504023753) (lf 15504023753))) (node (node (lf 1138699) (lf 85770967400476) (lf 1138699) (lf 1138699)) (node (lf 12416508041) (lf 8855256896282189807644) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921869) (lf 8456454202) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 828753600296828940) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 1116992772475125814) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827497320592) (lf 819749694074175532) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14094467220) (lf 1117002666804346952) (lf 14094467220) (lf 14094467220)) (node (lf 3383707) (lf 7010528442413815775254) (lf 3383707) (lf 3383707))) (node (node (lf 12416393367) (lf 9329164378) (lf 12416393367) (lf 12416393367)) (node (lf 34638576050203) (lf 1008905279020417076) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269340830) (lf 1080987063388209242) (lf 123160269340830) (lf 123160269340830)) (node (lf 3522871) (lf 882806693846089776) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 8412679151501408124952) (lf 11476983971) (lf 11476983971)) (node (lf 56629748359235) (lf 8486511180285328752694) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906463915) (lf 891813890416492552) (lf 15906463915) (lf 15906463915))) (node (node (lf 6346382602072256233604) (lf 94561892663303) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1342096881098178570) (lf 8265006121918684200988) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 7449862223) (lf 7896107289032050409536) (lf 7449862223) (lf 7449862223)) (node (lf 8523800663) (lf 6272568606372032331796) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268876947) (lf 1035933474257108999) (lf 10268876947) (lf 10268876947)) (node (lf 169328347856916) (lf 1035922479140782124) (lf 169328347856916) (lf 169328347856916)) (node (lf 14430036119) (lf 9150593976835685220424) (lf 14430036119) (lf 14430036119)) (node (lf 3260687) (lf 7674737329858134196246) (lf 3260687) (lf 3260687))) (node (node (lf 87421711769747) (lf 1117024658043895920) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356211743) (lf 98962086920244) (lf 35738356211743) (lf 35738356211743)) (node (lf 6913040483) (lf 9150621013826612281444) (lf 6913040483) (lf 6913040483)) (node (lf 3227973) (lf 936856486981271620) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 702645113813434392) (lf 4630618117) (lf 4630618117)) (node (lf 12148056227) (lf 1116976278928293912) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453701) (lf 1026926274868150330) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574823) (lf 8781541966586139164680) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695883) (lf 819754097556504628) (lf 1695883) (lf 1695883)) (node (lf 95119232770189) (lf 1008892084881031196) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 963875879414054976) (lf 53331750395977) (lf 53331750395977)) (node (lf 3080313) (lf 7010528441314304147476) (lf 3080313) (lf 3080313))) (node (node (lf 47830433718291) (lf 117656804573260) (lf 47830433718291) (lf 47830433718291)) (node (lf 65424633159703) (lf 8486403088396713525292) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843353) (lf 126450683035724) (lf 1843353) (lf 1843353)) (node (lf 3195163) (lf 828753601907441700) (lf 3195163) (lf 3195163))) (node (node (lf 12684861589) (lf 8486276976612030644248) (lf 12684861589) (lf 12684861589)) (node (lf 175926223028272) (lf 98964502954036) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603336999258325028) (lf 7674476113383164837896) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178833) (lf 8191246189211708604484) (lf 3178833) (lf 3178833)))) (node (node (node (lf 73735) (lf 1008889888475185176) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 810733699934355484) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027399365) (lf 123151745384506) (lf 14027399365) (lf 14027399365)) (node (lf 202317723713616) (lf 7674512144379207122956) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1187981) (lf 1080962875676033076) (lf 1187981) (lf 1187981)) (node (lf 12819226795) (lf 8412724189696705167388) (lf 12819226795) (lf 12819226795)) (node (lf 8855446076609906933904) (lf 1008911878103760960) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17248952545) (lf 8191291198819703324692) (lf 17248952545) (lf 17248952545))) (node (node (lf 6715326495144419672198) (lf 117657073041494) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 1008900882987483180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567305452923486236) (lf 1026938369496268886) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3244331) (lf 882806693175001126) (lf 3244331) (lf 3244331))) (node (node (lf 12819095707) (lf 83567984459800) (lf 12819095707) (lf 12819095707)) (node (lf 17248559281) (lf 7379562420672666271798) (lf 17248559281) (lf 17248559281)) (node (lf 16040911075) (lf 7231799291609604079624) (lf 16040911075) (lf 16040911075)) (lf 3514795)))) (node (node (node (node (lf 286731) (lf 3539313) (lf 286731) (lf 286731)) (node (lf 1008911880251703440) (lf 9150485864056349065240) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1613893) (lf 1080963973643862070) (lf 1613893) (lf 1613893)) (node (lf 1892553) (lf 8191102041038283653128) (lf 1892553) (lf 1892553))) (node (node (lf 614411) (lf 1008892087766876188) (lf 614411) (lf 614411)) (node (lf 11879620745) (lf 900805692213379100) (lf 11879620745) (lf 11879620745)) (node (lf 5436448781) (lf 123153758814266) (lf 5436448781) (lf 5436448781)) (node (lf 2023635) (lf 828759097855049740) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 117656804573242) (lf 10403111059) (lf 10403111059)) (node (lf 3557187619) (lf 8412535047308448284716) (lf 3557187619) (lf 3557187619)) (node (lf 52232641372183) (lf 8412679177889687191624) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260681) (lf 7305703369191469744150) (lf 3260681) (lf 3260681))) (node (node (lf 10268876937) (lf 1035951066443415563) (lf 10268876937) (lf 10268876937)) (node (lf 1414162721943142426) (lf 864790089602433076) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843297) (lf 125352782102618) (lf 1843297) (lf 1843297)) (node (lf 3211583) (lf 7305766433879904206896) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 1116976278525394968) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 1026920779055136822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857723248842) (lf 1071957875511640072) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 774704907278172292) (lf 963864887317676076) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11745452195) (lf 9150449837458353291292) (lf 11745452195) (lf 11745452195)) (node (lf 16040730831) (lf 8486403099391829803072) (lf 16040730831) (lf 16040730831)) (node (lf 7986667575) (lf 7674521155976508391444) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339658901) (lf 1116998269764829248) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996995733) (lf 7379562415175108132908) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804116066455) (lf 1035937873914544200) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195157) (lf 6272640667264605274138) (lf 3195157) (lf 3195157))) (node (node (lf 85772310036618) (lf 136348771008632) (lf 85772310036618) (lf 85772310036618)) (node (lf 69823216705567) (lf 1080962874132234292) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876195) (lf 9150666050922397696102) (lf 1876195) (lf 1876195)) (node (lf 3211591) (lf 936857586492899398) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 819738704125280280) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436579) (lf 7084324429206577840156) (lf 125906229436579) (lf 125906229436579)) (node (lf 1477224663142154308) (lf 105561572507706) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1648386740367253582) (lf 8781650052977196253192) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 1433759) (lf 864790093561856052) (lf 1433759) (lf 1433759)) (node (lf 130303739076749) (lf 1116978477548535836) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 8855401031261475225664) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105581) (lf 855785094202769428) (lf 2105581) (lf 2105581))) (node (node (lf 47832446984211) (lf 123151745384459) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091751) (lf 1008900880974053420) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950537) (lf 1026943867054456908) (lf 16711950537) (lf 16711950537)) (node (lf 3326235) (lf 936849888569327652) (lf 3326235) (lf 3326235))) (node (node (lf 1302559) (lf 810731500911099928) (lf 1302559) (lf 1302559)) (node (lf 106115691421873) (lf 1026919679543509044) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906676933) (lf 828743704423596040) (lf 15906676933) (lf 15906676933)) (node (lf 3342673) (lf 8191291226307494019142) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122439) (lf 83571944439832) (lf 1122439) (lf 1122439)) (node (lf 10847144912192639614982) (lf 8486313007608072929308) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490495625) (lf 136347495530554) (lf 13490495625) (lf 13490495625)) (node (lf 16175194349) (lf 6272568601973985820684) (lf 16175194349) (lf 16175194349))) (node (node (lf 11879456905) (lf 98964502642699) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 1008892086894460956) (lf 16040583343) (lf 16040583343)) (node (lf 5839151171) (lf 8855473088855513284672) (lf 5839151171) (lf 5839151171)) (node (lf 3162371) (lf 7305604289999667413014) (lf 3162371) (lf 3162371))) (node (node (lf 7896026205551422750854) (lf 1117010364392734806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107974297) (lf 1035922480751755308) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825498701911) (lf 117656200626262) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440941) (lf 999900283486847014) (lf 3440941) (lf 3440941))) (node (node (lf 14966841503) (lf 1035911484024504344) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 8265006136212335362102) (lf 5033730115) (lf 5033730115)) (node (lf 16040911047) (lf 828747002958528520) (lf 16040911047) (lf 16040911047)) (lf 3457381)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 1008889885857775640) (lf 2885984291) (lf 2885984291)) (node (lf 13490495683) (lf 9150548930943806783542) (lf 13490495683) (lf 13490495683)) (node (lf 1876169) (lf 7453250292487068925960) (lf 1876169) (lf 1876169))) (node (node (lf 1663115) (lf 1116978478555529244) (lf 1663115) (lf 1663115)) (node (lf 1351817) (lf 1008892084880883740) (lf 1351817) (lf 1351817)) (node (lf 5436465223) (lf 125352782102586) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 891813890684928012) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 123154631229498) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 819749698637578284) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419007622332438) (lf 963880279876485192) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195149) (lf 891813891356016662) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 123154363039840) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 864790092957876276) (lf 12685058221) (lf 12685058221)) (node (lf 17248821471) (lf 131949851967578) (lf 17248821471) (lf 17248821471)) (node (lf 3375425) (lf 8191246178216592326704) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894275619) (lf 8855446045267516456984) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023060679) (lf 9150666024534118629430) (lf 127008023060679) (lf 127008023060679)) (node (lf 130857051963562) (lf 8191210127429340741640) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 9961593097067841011718) (lf 1008900883859898412) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 26941055131661) (lf 900805693421453340) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 963875879145537600) (lf 14966972615) (lf 14966972615)) (node (lf 16577781975) (lf 7305649324896429572116) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147957909) (lf 963880277192015879) (lf 12147957909) (lf 12147957909)) (node (lf 846777897163571364) (lf 8486367059599694495788) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 2040023) (lf 1008923970718318668) (lf 2040023) (lf 2040023)) (node (lf 3211543) (lf 7010528444612839030810) (lf 3211543) (lf 3211543))) (node (node (lf 1946378261) (lf 8486204919017992585240) (lf 1946378261) (lf 1946378261)) (node (lf 106115691372703) (lf 8412679166894570913844) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007363) (lf 5460866824533992112136) (lf 15504007363) (lf 15504007363)) (node (lf 3342663) (lf 999913478834339920) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 900803493189844999) (lf 10000375941) (lf 10000375941)) (node (lf 12148056197) (lf 774704903854850076) (lf 12148056197) (lf 12148056197)) (node (lf 13490512069) (lf 1008916274136809530) (lf 13490512069) (lf 13490512069)) (node (lf 16175194319) (lf 6124985642184786214924) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 98961147199499) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486540) (lf 8486466129995403804700) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553901350691461298454544) (lf 1026926274868363328) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 69826438225983) (lf 7305766418486741418004) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517546404981246148614) (lf 126450682920971) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 100617327796375) (lf 94566456328236) (lf 100617327796375) (lf 100617327796375)) (node (lf 6107586587) (lf 123153758814284) (lf 6107586587) (lf 6107586587)) (node (lf 3162407) (lf 7674728330355460833316) (lf 3162407) (lf 3162407))) (node (node (lf 4228112407) (lf 7379517368183718068248) (lf 4228112407) (lf 4228112407)) (node (lf 12953575601) (lf 100060658876470) (lf 12953575601) (lf 12953575601)) (node (lf 1892455) (lf 7674512142180183867400) (lf 1892455) (lf 1892455)) (lf 3277149))) (node (node (node (lf 40133852209157) (lf 810733704162213916) (lf 40133852209157) (lf 40133852209157)) (node (lf 12282355879) (lf 7084369465202851627036) (lf 12282355879) (lf 12282355879)) (node (lf 1646729) (lf 1026938369496236090) (lf 1646729) (lf 1646729)) (node (lf 16175177937) (lf 7674521151578461880332) (lf 16175177937) (lf 16175177937))) (node (node (lf 14027202705) (lf 100064886882358) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446929) (lf 1116978477951549468) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728707) (lf 1080969472141819968) (lf 1728707) (lf 1728707)) (node (lf 3260675) (lf 7305649325995941199894) (lf 3260675) (lf 3260675))) (node (node (lf 1261021641035644936) (lf 123154631229530) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953526453) (lf 819754093328646196) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451415) (lf 9150593984532266614870) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309873) (lf 7674728331454972461094) (lf 3309873) (lf 3309873))) (node (node (lf 15101075615) (lf 7379562404179991855128) (lf 15101075615) (lf 15101075615)) (node (lf 5570617411) (lf 9150449851752004452406) (lf 5570617411) (lf 5570617411)) (node (lf 131407143526599) (lf 8191047997842755108872) (lf 131407143526599) (lf 131407143526599)) (lf 3424615)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 1116976278525280280) (lf 11208532131) (lf 11208532131)) (node (lf 15369543813) (lf 1035927976699183158) (lf 15369543813) (lf 15369543813)) (node (lf 1117024664420122824) (lf 7305703361494888349704) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 81000833945388945089052676) (lf 810742494416699403) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 828759099600830600) (lf 85770363158556) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6375989323) (lf 1117024657037197370) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 7305793435686459179020) (lf 8121147495) (lf 8121147495))) (node (node (lf 29139004465171) (lf 136348770959418) (lf 29139004465171) (lf 29139004465171)) (node (lf 819754100241744018) (lf 963864884029112364) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14967038151) (lf 1117002666804461640) (lf 14967038151) (lf 14967038151)) (node (lf 3326221) (lf 7305766419586253045782) (lf 3326221) (lf 3326221))) (node (node (lf 85231410240267290920763402) (lf 1080990363466727526) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 8265042163909842763828) (lf 1564735) (lf 1564735)) (node (lf 1843409) (lf 1035951068054077536) (lf 1843409) (lf 1843409)) (node (lf 3522881) (lf 936853188446388286) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 117656804573195) (lf 2483101701) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 1026904286380720152) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8486466154191170060422) (lf 105558217064506) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177957) (lf 8191237149027105013768) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433745) (lf 1116987274916986924) (lf 1433745) (lf 1433745)) (node (lf 1351104630041640972) (lf 8855337961075482624028) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535523156041) (lf 1035933474257207360) (lf 44535523156041) (lf 44535523156041)) (node (lf 2039929) (lf 7305658332095684329492) (lf 2039929) (lf 2039929))) (node (node (lf 12147925125) (lf 1008916276754251848) (lf 12147925125) (lf 12147925125)) (node (lf 846777897163456660) (lf 900814488574951468) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14430052505) (lf 1117010363385823308) (lf 14430052505) (lf 14430052505)) (node (lf 3326231) (lf 999900282681540634) (lf 3326231) (lf 3326231))) (node (node (lf 10537361549) (lf 774702702684110872) (lf 10537361549) (lf 10537361549)) (node (lf 105565935485086) (lf 1026919677798596660) (lf 105565935485086) (lf 105565935485086)) (node (lf 1876069) (lf 6493884492663606050824) (lf 1876069) (lf 1876069)) (node (lf 3195211) (lf 7674737351848366751806) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 83571944030232) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 774704906270769180) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646791) (lf 1117002666804314170) (lf 1646791) (lf 1646791)) (node (lf 16040911023) (lf 7010429357724455305228) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473609) (lf 1008905279020367883) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 1026906483659063324) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353681) (lf 105561572720704) (lf 132506252353681) (lf 132506252353681)) (node (lf 1720444884026638398) (lf 7453376399873705295892) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 100615985504407) (lf 136347495530507) (lf 100615985504407) (lf 100615985504407)) (node (lf 7010591510958326464662) (lf 963864886713696300) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 745501) (lf 1117024657037197388) (lf 745501) (lf 745501)) (node (lf 3309863) (lf 828755801064947750) (lf 3309863) (lf 3309863))) (node (node (lf 1302679) (lf 8855256894083166552088) (lf 1302679) (lf 1302679)) (node (lf 12953559217) (lf 1026920777309962294) (lf 12953559217) (lf 12953559217)) (node (lf 65427854647335) (lf 6124994647185017716744) (lf 65427854647335) (lf 65427854647335)) (lf 3318163))) (node (node (node (lf 9740205138888510980100) (lf 900805696441352220) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 819740900128636956) (lf 11879637157) (lf 11879637157)) (node (lf 12175256455500754599946) (lf 125351037190202) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9445818464107209818288) (lf 828747003226963980) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1812127763) (lf 1008906381418037302) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 810742496027377708) (lf 12953460909) (lf 12953460909)) (node (lf 1728709) (lf 1008916274136842312) (lf 1728709) (lf 1728709)) (node (lf 3449251) (lf 7305658333195195957270) (lf 3449251) (lf 3449251))) (node (node (lf 10268893321) (lf 136347495645195) (lf 10268893321) (lf 10268893321)) (node (lf 16711622837) (lf 864790088797077556) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424395685918) (lf 1080981566769725526) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3473717) (lf 7010555475006696325162) (lf 3473717) (lf 3473717))) (node (node (lf 15100780689) (lf 8855301930079440338968) (lf 15100780689) (lf 15100780689)) (node (lf 14161584323) (lf 8412616117599299239990) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 828752500516749320) (lf 135805726941351) (lf 135805726941351)) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 286725) (lf 286725)) (node (lf 1008893188419813520) (lf 8265042148516679974936) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 14161633475) (lf 1008906378532192310) (lf 14161633475) (lf 14161633475)) (node (lf 1892581) (lf 7231871349203642138632) (lf 1892581) (lf 1892581))) (node (node (lf 106507) (lf 85771235835932) (lf 106507) (lf 106507)) (node (lf 1515687) (lf 9150404801462079504412) (lf 1515687) (lf 1515687)) (node (lf 42336231399437) (lf 1026943867054456890) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 6494019602851450667020) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 105557411708939) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 7084369473998944649260) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 109959619117128) (lf 1761367) (lf 1761367)) (node (lf 3178761) (lf 7305676347593705472022) (lf 3178761) (lf 3178761))) (node (node (lf 10268876937) (lf 1026943869403299936) (lf 10268876937) (lf 10268876937)) (node (lf 1414164371814629418) (lf 1035926877187293236) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123160269275294) (lf 1117015860944044122) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359035) (lf 891813893100847152) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 8855401009271242670104) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 8855446061760190873654) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040878283) (lf 909828288926007304) (lf 16040878283) (lf 16040878283))) (node (node (lf 702640716170477700) (lf 94567060160556) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1342104577679573002) (lf 8412580074508629049372) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 14027448523) (lf 900825484630753344) (lf 14027448523) (lf 14027448523)) (node (lf 8523800631) (lf 828744804740546580) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516339626131) (lf 1035933474257109003) (lf 99516339626131) (lf 99516339626131)) (node (lf 169328347742228) (lf 1080958476085575724) (lf 169328347742228) (lf 169328347742228)) (node (lf 122609976631495) (lf 1008916276150272072) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293455) (lf 8191246163922941165590) (lf 3293455) (lf 3293455))) (node (node (lf 711654513434574986) (lf 136347898544135) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 69823350956087) (lf 1008905279020564532) (lf 69823350956087) (lf 69823350956087)) (node (lf 6778806339) (lf 9150666049822886068324) (lf 6778806339) (lf 6778806339)) (node (lf 3293509) (lf 999906881764573252) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483200005) (lf 774702707851493400) (lf 2483200005) (lf 2483200005)) (node (lf 15369281699) (lf 6641602571436743295004) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 1035933474257109050) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574799) (lf 7674755336560062316552) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1302663) (lf 98965106671668) (lf 1302663) (lf 1302663)) (node (lf 130303739125901) (lf 1026906483658948636) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418185) (lf 8265105220901695832128) (lf 62127843418185) (lf 62127843418185)) (node (lf 2040055) (lf 828759098391920660) (lf 2040055) (lf 2040055))) (node (node (lf 30238650343447) (lf 6040420363) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512784544503578662) (lf 900814491930394668) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2040009) (lf 131948912263244) (lf 2040009) (lf 2040009)) (node (lf 3244315) (lf 7010528450110397169700) (lf 3244315) (lf 3244315))) (node (node (lf 12684861581) (lf 8855211858086892765208) (lf 12684861581) (lf 12684861581)) (node (lf 21475369022) (lf 8412724202890844700724) (lf 21475369022) (lf 21475369022)) (node (lf 195719848296484) (lf 5534689829625983565832) (lf 195719848296484) (lf 195719848296484)) (node (lf 3211601) (lf 8191291225207982391364) (lf 3211601) (lf 3211601)))) (node (node (node (lf 188423) (lf 1035911486239457304) (lf 188423) (lf 188423)) (node (lf 1324087979878400006) (lf 810733700873879580) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 114912455598217) (lf 125351037075514) (lf 114912455598217) (lf 114912455598217)) (node (lf 202317723713584) (lf 8191020978444014092300) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 11879456909) (lf 1116991672695062580) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 8486511165991677591580) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898621072) (lf 8486529200181396406336) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17248952513) (lf 8781587009179482718228) (lf 17248952513) (lf 17248952513))) (node (node (lf 7895918115861830975622) (lf 1008923973335646294) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653868811560468630) (lf 9150611975841031946284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1035945568885227606) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 891813892429758502) (lf 3260715) (lf 3260715))) (node (node (lf 14966579355) (lf 963853888912834584) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595545776) (lf 864791189114060854) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007367) (lf 7305586267904576503816) (lf 15504007367) (lf 15504007367)) (lf 3375461)))) (node (node (node (node (lf 548875) (lf 3359091) (lf 548875) (lf 548875)) (node (lf 1008911880117485712) (lf 900803496814116888) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 55530236715075) (lf 1116992771199696950) (lf 55530236715075) (lf 55530236715075)) (node (lf 16712081637) (lf 6494019600652427411464) (lf 16712081637) (lf 16712081637))) (node (node (lf 1155211) (lf 1026906486007955484) (lf 1155211) (lf 1155211)) (node (lf 1450149) (lf 85767007715356) (lf 1450149) (lf 1450149)) (node (lf 12248998395249496195084) (lf 1035953265466703930) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023603) (lf 7010555458514021908492) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 6040272907) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 8486322023603420708908) (lf 3557187603) (lf 3557187603)) (node (lf 65427317907479) (lf 8486466154184659615816) (lf 65427317907479) (lf 65427317907479)) (node (lf 3293449) (lf 7674638250666331865110) (lf 3293449) (lf 3293449))) (node (node (lf 12416393365) (lf 1080987064931844192) (lf 12416393365) (lf 12416393365)) (node (lf 12953559221) (lf 864790090541957172) (lf 12953559221) (lf 12953559221)) (node (lf 6510338129) (lf 1117019159478976602) (lf 6510338129) (lf 6510338129)) (node (lf 3277119) (lf 7305793455477668479024) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 83571340165144) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 8855473083357955145782) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130857723248810) (lf 7231979435594699227144) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 253969) (lf 963864887586111532) (lf 253969) (lf 253969)) (node (lf 783720904639398026) (lf 864776898818342940) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 8855337980866691924032) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 6272631656766815633428) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537345173) (lf 105562176995392) (lf 10537345173) (lf 10537345173)) (node (lf 99517816152213) (lf 864785691555921964) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 9150666034429723279432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227925) (lf 828753601236353050) (lf 3227925) (lf 3227925))) (node (node (lf 86871821664394) (lf 6346382606463792283672) (lf 86871821664394) (lf 86871821664394)) (node (lf 11732417495893935570974) (lf 98964502839348) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15369789635) (lf 1080990362862747750) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 999907981276201030) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 819738704393715736) (lf 10000343173) (lf 10000343173)) (node (lf 12148121765) (lf 7379472334386467536924) (lf 12148121765) (lf 12148121765)) (node (lf 1477220814650114056) (lf 109956263641146) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 13503584177088541540430) (lf 5534689831825006821388) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1695903) (lf 864790088797028363) (lf 1695903) (lf 1695903)) (node (lf 6936768500368374268044) (lf 85770363306012) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553310987325458780586000) (lf 9150548936441364922432) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105533) (lf 891813891221798932) (lf 2105533) (lf 2105533))) (node (node (lf 47832447049751) (lf 123154631229516) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091735) (lf 1035922479140929580) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711753881) (lf 1035951066443415628) (lf 16711753881) (lf 16711753881)) (node (lf 3195173) (lf 999900283352629284) (lf 3195173) (lf 3195173))) (node (node (lf 2080595991) (lf 810731501850624024) (lf 2080595991) (lf 2080595991)) (node (lf 12953575613) (lf 1035926878798266420) (lf 12953575613) (lf 12953575613)) (node (lf 15906676901) (lf 7010429355525432049672) (lf 15906676901) (lf 15906676901)) (node (lf 3227987) (lf 8781587036667273412678) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1237127) (lf 83572212875288) (lf 1237127) (lf 1237127)) (node (lf 11745419427) (lf 8855247889082935050268) (lf 11745419427) (lf 11745419427)) (node (lf 1712329) (lf 8456339514) (lf 1712329) (lf 1712329)) (node (lf 17248952559) (lf 6493929530858903093260) (lf 17248952559) (lf 17248952559))) (node (node (lf 14026940553) (lf 100064886734902) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 1026906485403975708) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 9150620994035402981440) (lf 5839151123) (lf 5839151123)) (node (lf 3187075) (lf 6272631657866327261206) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 117656804900950) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 1080958477025542188) (lf 12953526455) (lf 12953526455)) (node (lf 53332690001951) (lf 8412724221582542372950) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178801) (lf 1071957877524906022) (lf 3178801) (lf 3178801))) (node (node (lf 10671595673) (lf 1080947480969297944) (lf 10671595673) (lf 10671595673)) (node (lf 5570601027) (lf 8412580088802280210486) (lf 5570601027) (lf 5570601027)) (node (lf 16040911015) (lf 7231817306008113594376) (lf 16040911015) (lf 16040911015)) (lf 3506533)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 1026904284635693080) (lf 2886000675) (lf 2886000675)) (node (lf 15369543875) (lf 963870384271835190) (lf 15369543875) (lf 15369543875)) (node (lf 2040049) (lf 828759097586614280) (lf 2040049) (lf 2040049))) (node (node (lf 1155085) (lf 1116978478823964700) (lf 1155085) (lf 1155085)) (node (lf 1515697) (lf 1035913683047759900) (lf 1515697) (lf 1515697)) (node (lf 6376005711) (lf 1080990361923141690) (lf 6376005711) (lf 6376005711)) (node (lf 135255098540210) (lf 909828289194442764) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7748434236364146507923) (lf 125351036928011) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 864785690750566444) (lf 12148170899) (lf 12148170899)) (node (lf 14967038163) (lf 1008916274136957000) (lf 14967038163) (lf 14967038163)) (node (lf 3244301) (lf 936849887629803542) (lf 3244301) (lf 3244301))) (node (node (lf 32437539397651) (lf 123154631475296) (lf 32437539397651) (lf 32437539397651)) (node (lf 12685058205) (lf 900818886621462580) (lf 12685058205) (lf 12685058205)) (node (lf 1843423) (lf 136347898544218) (lf 1843423) (lf 1843423)) (node (lf 3408193) (lf 8191291214212866113584) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 83571943604235) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 1008889887871205400) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 1080963974583681078) (lf 127008023044291) (lf 127008023044291)) (node (lf 1974509) (lf 7305793433487435923464) (lf 1974509) (lf 1974509))) (node (node (lf 1187979) (lf 1026915282100977708) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 8265042150715703230492) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 105559156686912) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 7674584206371291693076) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626117) (lf 963880280480464968) (lf 99516339626117) (lf 99516339626117)) (node (lf 846777897163571348) (lf 8855301941074556616748) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1761433) (lf 1026938369496236108) (lf 1761433) (lf 1761433)) (node (lf 3227927) (lf 891813891624452122) (lf 3227927) (lf 3227927))) (node (node (lf 1946378253) (lf 9150287705672744402968) (lf 1946378253) (lf 1946378253)) (node (lf 864796144030826654) (lf 8855401024664405458996) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007331) (lf 5534653800828964536328) (lf 15504007331) (lf 15504007331)) (node (lf 3457353) (lf 1071978769453793374) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074117765) (lf 900803497418096664) (lf 11074117765) (lf 11074117765)) (node (lf 15369412773) (lf 8264916049926136627228) (lf 15369412773) (lf 15369412773)) (node (lf 13490512069) (lf 1026930672914726970) (lf 13490512069) (lf 13490512069)) (node (lf 16175194287) (lf 6272559594774731063308) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140957193) (lf 963869285364187188) (lf 1140957193) (lf 1140957193)) (node (lf 8707709974640019669132) (lf 8855401011470265925660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573321) (lf 1035933474257322048) (lf 123709085573321) (lf 123709085573321)) (node (lf 1720444884563640414) (lf 7674701299961603538964) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 84023517546408279781031942) (lf 131950455947340) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 963864884297777196) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 125352782102604) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 7674737337554715590692) (lf 3211559) (lf 3211559))) (node (node (lf 6375596055) (lf 819738700165857304) (lf 6375596055) (lf 6375596055)) (node (lf 17248559295) (lf 963870381587251254) (lf 17248559295) (lf 17248559295)) (node (lf 61029808365639) (lf 8191020976244990836744) (lf 61029808365639) (lf 61029808365639)) (lf 3211615))) (node (node (node (lf 40133852274697) (lf 819740903148535836) (lf 40133852274697) (lf 40133852274697)) (node (lf 15503581351) (lf 7379517370382741323804) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 1080981565829988410) (lf 1663051) (lf 1663051)) (node (lf 16175177905) (lf 6051225687487578062860) (lf 16175177905) (lf 16175177905))) (node (node (lf 1204243) (lf 963870384875814966) (lf 1204243) (lf 1204243)) (node (lf 1369129474381414416) (lf 810742494819418156) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1728659) (lf 1116998269160849472) (lf 1728659) (lf 1728659)) (node (lf 3293443) (lf 7674584207470803320854) (lf 3293443) (lf 3293443))) (node (node (lf 153933305790472) (lf 126452897726554) (lf 153933305790472) (lf 153933305790472)) (node (lf 106115288703129) (lf 819754094268170292) (lf 106115288703129) (lf 106115288703129)) (node (lf 69825364418639) (lf 8486529212276024311894) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375413) (lf 7674737338654227218470) (lf 3375413) (lf 3375413))) (node (node (lf 10537345169) (lf 864774696439644184) (lf 10537345169) (lf 10537345169)) (node (lf 6644359235) (lf 864791192469504054) (lf 6644359235) (lf 6644359235)) (node (lf 131407143526567) (lf 6125057697579801018376) (lf 131407143526567) (lf 131407143526567)) (lf 3457383)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 83571340050456) (lf 11476967587) (lf 11476967587)) (node (lf 1026930679425286276) (lf 1116992771199811638) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040960227) (lf 7674638242969750470664) (lf 16040960227) (lf 16040960227))) (node (node (lf 81000834017446539126980612) (lf 810742500255236140) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 7379562406379015110684) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 131949851967546) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 7674728317161321299980) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004497941) (lf 900825487650652224) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 94564040261676) (lf 1482805) (lf 1482805)) (node (lf 16577716439) (lf 109959619231816) (lf 16577716439) (lf 16577716439)) (node (lf 3162383) (lf 7305793441184017317910) (lf 3162383) (lf 3162383))) (node (node (lf 85232590831888008332066826) (lf 1117019160485757030) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 8412616116499787612212) (lf 35738356244535) (lf 35738356244535)) (node (lf 2105569) (lf 9150666047623862812768) (lf 2105569) (lf 2105569)) (node (lf 3547567) (lf 999903583229689918) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 123154362793995) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 1035911485635477528) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466157489772093574) (lf 963875879145439290) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175177901) (lf 7453376393276635529224) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695889) (lf 94566456066055) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 900805695837372444) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434573) (lf 1080969471202000960) (lf 62127843434573) (lf 62127843434573)) (node (lf 25233924214) (lf 7674593213570546450452) (lf 25233924214) (lf 25233924214))) (node (node (lf 6641530511650192507012) (lf 1080973870792310856) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1499191) (lf 7896107278036934131756) (lf 1499191) (lf 1499191)) (node (lf 16711868569) (lf 117656200593484) (lf 16711868569) (lf 16711868569)) (node (lf 3408153) (lf 7305793443383040573466) (lf 3408153) (lf 3408153))) (node (node (lf 12684861595) (lf 7379472332187444281368) (lf 12684861595) (lf 12684861595)) (node (lf 864796144030826654) (lf 1035926877187555380) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 55531981545509) (lf 828739306377019400) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244363) (lf 8191246185913173721150) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221798021) (lf 963853892201398296) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436549) (lf 810733698726395932) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512009) (lf 109959619084346) (lf 13490512009) (lf 13490512009)) (node (lf 1080995317645164718) (lf 7231790286609372577804) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5435957257) (lf 1008905281906409524) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 1035913683048022044) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898670280) (lf 8412724209487914467392) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17249018097) (lf 7674737328758622568468) (lf 17249018097) (lf 17249018097))) (node (node (lf 118209782161559) (lf 136348770959436) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 1008900880974168108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794701) (lf 131949851967564) (lf 794701) (lf 794701)) (node (lf 3326247) (lf 828759099599880230) (lf 3326247) (lf 3326247))) (node (node (lf 1564831) (lf 819738703521300504) (lf 1564831) (lf 1564831)) (node (lf 12953526449) (lf 1035927976698921014) (lf 12953526449) (lf 12953526449)) (node (lf 13208400242012121219142) (lf 6493929528659879837704) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342687))) (node (node (node (lf 9740205143286557491204) (lf 85770967285788) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416508069) (lf 8264961085922410414108) (lf 12416508069) (lf 12416508069)) (node (lf 13893198019) (lf 126450683035706) (lf 13893198019) (lf 13893198019)) (node (lf 974947) (lf 7305604284502109274124) (lf 974947) (lf 974947))) (node (node (lf 3422740499) (lf 1035927978913873974) (lf 3422740499) (lf 3422740499)) (node (lf 16174686381) (lf 810742496966901804) (lf 16174686381) (lf 16174686381)) (node (lf 1728661) (lf 1026930672914759752) (lf 1728661) (lf 1728661)) (node (lf 3482023) (lf 7674593214670058078230) (lf 3482023) (lf 3482023))) (node (node (lf 12416393367) (lf 136348770959450) (lf 12416393367) (lf 12416393367)) (node (lf 12953526425) (lf 900818886352912436) (lf 12953526425) (lf 12953526425)) (node (lf 105785658223678075989245982) (lf 1117010363788755030) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522869) (lf 891813892698193962) (lf 3522869) (lf 3522869))) (node (node (lf 15101075613) (lf 9150449835259330035736) (lf 15101075613) (lf 15101075613)) (node (lf 15235326147) (lf 9150485880549023481910) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 7231862342004387381256) (lf 131407143297191) (lf 131407143297191)) (lf 3309935))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 548869) (lf 548869)) (node (lf 1008911880251736216) (lf 8486403077401597247512) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 15235375299) (lf 1026920777310109750) (lf 15235375299) (lf 15235375299)) (node (lf 1974503) (lf 7305658325498614562824) (lf 1974503) (lf 1974503))) (node (node (lf 221195) (lf 1008892084880637959) (lf 221195) (lf 221195)) (node (lf 1368201) (lf 819740902544556060) (lf 1368201) (lf 1368201)) (node (lf 5436448837) (lf 1080987063388209210) (lf 5436448837) (lf 5436448837)) (node (lf 1666396739890462770) (lf 828755799320117260) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013707411) (lf 109960223064122) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 819749695282135084) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470487) (lf 963880277460566088) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211529) (lf 8191120063133374562326) (lf 3211529) (lf 3211529))) (node (node (lf 12416393365) (lf 1026943867054456843) (lf 12416393365) (lf 12416393365)) (node (lf 1414164371814629402) (lf 1080962874132086836) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008928926440472734) (lf 123153758814298) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391803) (lf 936849889374634032) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 963853891597418520) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 9150593966940080570422) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040878251) (lf 936849886690279432) (lf 16040878251) (lf 16040878251))) (node (node (lf 774698310208405636) (lf 94561892663307) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745468587) (lf 8486367050803601473564) (lf 11745468587) (lf 11745468587)) (node (lf 14027448519) (lf 8265042170506912530496) (lf 14027448519) (lf 14027448519)) (node (lf 7986798679) (lf 7010438369321756573716) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537312403) (lf 1080969471201902599) (lf 10537312403) (lf 10537312403)) (node (lf 103916265447603) (lf 1116987273641410604) (lf 103916265447603) (lf 103916265447603)) (node (lf 122609976533143) (lf 9150611991234194735176) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326223) (lf 6272631660065350516762) (lf 3326223) (lf 3326223))) (node (node (lf 711654513434574986) (lf 136348502573176) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 69823350956063) (lf 1026919677798481972) (lf 69823350956063) (lf 69823350956063)) (node (lf 6778806307) (lf 1080989263351119972) (lf 6778806307) (lf 6778806307)) (node (lf 3342661) (lf 1071964475802632260) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 774702708119928856) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499043) (lf 6715389547731715719196) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453641) (lf 1080969471201902650) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438291535) (lf 8191291192222633558024) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433735) (lf 98959939239947) (lf 1433735) (lf 1433735)) (node (lf 130304007577741) (lf 1035913683047907356) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192781) (lf 8412679173491640680512) (lf 62128917192781) (lf 62128917192781)) (node (lf 2105593) (lf 7010555462912068419604) (lf 2105593) (lf 2105593))) (node (node (lf 47830836387863) (lf 9328869452) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512784544503578646) (lf 963864884029259820) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1646745) (lf 136347495645260) (lf 1646745) (lf 1646745)) (node (lf 3277083) (lf 7010555471708161441828) (lf 3277083) (lf 3277083))) (node (node (lf 103914386137229) (lf 774702707247513624) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028272) (lf 8855446060660679245876) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789637) (lf 6124985639985762959368) (lf 15369789637) (lf 15369789637)) (node (lf 3244369) (lf 7674755370644922777670) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 1080947482513244184) (lf 319495) (lf 319495)) (node (lf 1324114368157466630) (lf 8264952078723155656732) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1646789) (lf 126450682921018) (lf 1646789) (lf 1646789)) (node (lf 1657386792661942320) (lf 8781316788803793485836) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14026940557) (lf 1116991672963498036) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 8855446047466539712540) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 9150611986836148224064) (lf 1728595) (lf 1728595)) (node (lf 17248821441) (lf 6272586621870053474326) (lf 17248821441) (lf 17248821441))) (node (node (lf 7896026202252887867526) (lf 1008923973604081750) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719541) (lf 1026915281496997932) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690034775) (lf 1080981565830021206) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 909828290939273254) (lf 3309867) (lf 3309867))) (node (node (lf 12819095703) (lf 83568923983896) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 7896071254737473241142) (lf 1597507) (lf 1597507)) (node (lf 15504007335) (lf 7674521149379438624776) (lf 15504007335) (lf 15504007335)) (lf 3391845)))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 963853888912982040) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 100064014467126) (lf 55530505183301) (lf 55530505183301)) (node (lf 1974501) (lf 7231889363602151653384) (lf 1974501) (lf 1974501))) (node (node (lf 1269899) (lf 1026906486276390940) (lf 1269899) (lf 1269899)) (node (lf 12416491657) (lf 963856087936090140) (lf 12416491657) (lf 12416491657)) (node (lf 1695823) (lf 1080989262411497530) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 7674638245168773726220) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 9328869434) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 8855256905078282829868) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672326) (lf 8855401035659521736776) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326217) (lf 855785094336987158) (lf 3326217) (lf 3326217))) (node (node (lf 1253513) (lf 1117015861950873696) (lf 1253513) (lf 1253513)) (node (lf 12953559213) (lf 8486367063997741006900) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818512) (lf 126452293746778) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309887) (lf 7674728336952530599984) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 8412724187497681911832) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 9150620988537844842550) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130857723052202) (lf 7305766411889671651336) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 647185) (lf 94567328858156) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 900805692481929244) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 9150485886046581620800) (lf 14966972619) (lf 14966972619)) (node (lf 16712130775) (lf 6493992585651732906004) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516071190661) (lf 109960223096904) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447573) (lf 864785692495446060) (lf 103916265447573) (lf 103916265447573)) (node (lf 1843415) (lf 1117002667207360584) (lf 1843415) (lf 1843415)) (node (lf 3293461) (lf 6494019610548032061466) (lf 3293461) (lf 3293461))) (node (node (lf 1286173) (lf 702645110793535512) (lf 1286173) (lf 1286173)) (node (lf 11732696719070832541726) (lf 963869282344288308) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15369789603) (lf 1117019159881777254) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 1071965575314260038) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074084997) (lf 83572212318232) (lf 11074084997) (lf 11074084997)) (node (lf 11611185285) (lf 774704902915325980) (lf 11611185285) (lf 11611185285)) (node (lf 1477224663142137864) (lf 963880277192015930) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1648386740300070990) (lf 5682263784414951669772) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 1695919) (lf 900818886352863239) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486564) (lf 963856088204754972) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553901283135817486237712) (lf 963875881829974080) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1941693) (lf 936849887495585812) (lf 1941693) (lf 1941693))) (node (node (lf 84022336846697872777953286) (lf 125351037075467) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107859607) (lf 1080958476085723180) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867253129368) (lf 1080987063388209228) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3227941) (lf 7305766427282834440228) (lf 3227941) (lf 3227941))) (node (node (lf 4228112411) (lf 819738698957897752) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389105) (lf 1080962875072053300) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369543845) (lf 7231790284410349322248) (lf 15369543845) (lf 15369543845)) (node (lf 3359063) (lf 8191291228506517274698) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1368199) (lf 774704907143184412) (lf 1368199) (lf 1368199)) (node (lf 12282290339) (lf 810733703289798684) (lf 12282290339) (lf 12282290339)) (node (lf 14027399305) (lf 117653784674362) (lf 14027399305) (lf 14027399305)) (node (lf 16175194321) (lf 828744804203675660) (lf 16175194321) (lf 16175194321))) (node (node (lf 1450129) (lf 900819990092513334) (lf 1450129) (lf 1450129)) (node (lf 62126769446957) (lf 1035913684658733084) (lf 62126769446957) (lf 62126769446957)) (node (lf 12470404365078690807826) (lf 1035933475868033088) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3195139) (lf 6493992586751244533782) (lf 3195139) (lf 3195139))) (node (node (lf 13745439023113) (lf 117657073336406) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 1116987274044571692) (lf 12416639129) (lf 12416639129)) (node (lf 69825498701855) (lf 8486511197877514797142) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211569) (lf 7305766428382346068006) (lf 3211569) (lf 3211569))) (node (node (lf 12953313437) (lf 1116976278525132824) (lf 12953313437) (lf 12953313437)) (node (lf 6644342851) (lf 8486367065097252634678) (lf 6644342851) (lf 6644342851)) (node (lf 16577781959) (lf 7305604282303086018568) (lf 16577781959) (lf 16577781959)) (lf 3539301)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 3422871587) (lf 1035911484024651800) (lf 3422871587) (lf 3422871587)) (node (lf 15369576645) (lf 1008906378532306998) (lf 15369576645) (lf 15369576645)) (node (lf 1974473) (lf 7010555456314998652936) (lf 1974473) (lf 1974473))) (node (node (lf 42334217805837) (lf 85771236130844) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450121) (lf 1080949679992553500) (lf 1450121) (lf 1450121)) (node (lf 7449747535) (lf 1117019159478976570) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 936849886958714892) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 126450682773515) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 900814488306401324) (lf 12282388643) (lf 12282388643)) (node (lf 14430134471) (lf 1026930672914874440) (lf 14430134471) (lf 14430134471)) (node (lf 3260685) (lf 999900282413105174) (lf 3260685) (lf 3260685))) (node (node (lf 50031738724379) (lf 1117018060974129252) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 7896107282434980642868) (lf 12684992669) (lf 12684992669)) (node (lf 15101321425) (lf 1026943868799320160) (lf 15101321425) (lf 15101321425)) (node (lf 3440961) (lf 882809992917844030) (lf 3440961) (lf 3440961)))) (node (node (node (lf 872488965) (lf 100064618266635) (lf 872488965) (lf 872488965)) (node (lf 55528357404677) (lf 8486529178191163850776) (lf 55528357404677) (lf 55528357404677)) (node (lf 7896134315035445444742) (lf 1116992771602710582) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941733) (lf 7453367386077380771848) (lf 1941733) (lf 1941733))) (node (node (lf 1187975) (lf 1035922481355735084) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 8412616103305648078876) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 1008911876090331200) (lf 16040845519) (lf 16040845519)) (node (lf 16577650871) (lf 6272640663966070390804) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312389) (lf 963880277192015883) (lf 10537312389) (lf 10537312389)) (node (lf 828761849185206420) (lf 9150449846254446313516) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16711950551) (lf 1035945568885194828) (lf 16711950551) (lf 16711950551)) (node (lf 3277079) (lf 909828290133966874) (lf 3277079) (lf 3277079))) (node (node (lf 1946329101) (lf 702645113209454616) (lf 1946329101) (lf 1946329101)) (node (lf 105565935550638) (lf 963869284760207412) (lf 105565935550638) (lf 105565935550638)) (node (lf 1859779) (lf 6051162634893771505672) (lf 1859779) (lf 1859779)) (node (lf 3490121) (lf 7305793463174249873470) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221601413) (lf 900803493189845003) (lf 13221601413) (lf 13221601413)) (node (lf 15369281669) (lf 8486276978811053899804) (lf 15369281669) (lf 15369281669)) (node (lf 14027399367) (lf 1035937872303685690) (lf 14027399367) (lf 14027399367)) (node (lf 132507192058031) (lf 6493920523659648335884) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288473613) (lf 98965375369268) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 963856090620674076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353743) (lf 1080969471202115648) (lf 132506252353743) (lf 132506252353743)) (node (lf 1720444884563640382) (lf 7305793440084505690132) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 100615582834835) (lf 131950724382796) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322663) (lf 8265105209906579554348) (lf 135802505322663) (lf 135802505322663)) (node (lf 794715) (lf 1117019159478976588) (lf 794715) (lf 794715)) (node (lf 3227943) (lf 8191291207615796346916) (lf 3227943) (lf 3227943))) (node (node (lf 6375858207) (lf 8412535036313332006936) (lf 6375858207) (lf 6375858207)) (node (lf 106115557171377) (lf 100061598400566) (lf 106115557171377) (lf 106115557171377)) (node (lf 56631493189671) (lf 8781316786604770230280) (lf 56631493189671) (lf 56631493189671)) (lf 3244383))) (node (node (node (lf 9739988966106397196292) (lf 819740903416971292) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 819740899189112860) (lf 15503646887) (lf 15503646887)) (node (lf 99739700883462732043010058) (lf 117656200593466) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17248952529) (lf 6272586616372495335436) (lf 17248952529) (lf 17248952529))) (node (node (lf 1543675923) (lf 100064886997046) (lf 1543675923) (lf 1543675923)) (node (lf 1369155862660481040) (lf 7084360466799689891884) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14430134467) (lf 963880277192048712) (lf 14430134467) (lf 14430134467)) (node (lf 3318163) (lf 828753600967917590) (lf 3318163) (lf 3318163))) (node (node (lf 153933305774088) (lf 131950455947354) (lf 153933305774088) (lf 153933305774088)) (node (lf 136902151184565) (lf 8264961099116549947444) (lf 136902151184565) (lf 136902151184565)) (node (lf 105784551419033653416149022) (lf 1035945570495938646) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391797) (lf 8191246172719034187814) (lf 3391797) (lf 3391797))) (node (node (lf 12953297049) (lf 8265006119719660945432) (lf 12953297049) (lf 12953297049)) (node (lf 13356277955) (lf 900819986133090358) (lf 13356277955) (lf 13356277955)) (node (lf 127008828350631) (lf 6272631650169745866760) (lf 127008828350631) (lf 127008828350631)) (lf 3244399)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 963853889181499416) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 100064014581814) (lf 1630279) (lf 1630279)) (node (lf 16040960203) (lf 855785093397463048) (lf 16040960203) (lf 16040960203))) (node (node (lf 95118293082253) (lf 819749693805658123) (lf 95118293082253) (lf 95118293082253)) (node (lf 32438613270563) (lf 864776895462899740) (lf 32438613270563) (lf 32438613270563)) (node (lf 6375989319) (lf 136347898544186) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 7674737324360576057356) (lf 8121147447) (lf 8121147447))) (node (node (lf 29138736029701) (lf 963875882433953856) (lf 29138736029701) (lf 29138736029701)) (node (lf 29140480991253) (lf 1008900880973905964) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967038103) (lf 8412724213885960978504) (lf 14967038103) (lf 14967038103)) (node (lf 3211535) (lf 7674728322658879438870) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897477251082) (lf 1117019159478976523) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244511) (lf 8486403092794760036404) (lf 35738356244511) (lf 35738356244511)) (node (lf 17248821457) (lf 1080987064327864416) (lf 17248821457) (lf 17248821457)) (node (lf 3178821) (lf 891820490707484740) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 125353386082315) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 9150666008041444212760) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486466157489704943750) (lf 105559156588602) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676909) (lf 7674737322161552801800) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302667) (lf 94566456066059) (lf 1302667) (lf 1302667)) (node (lf 97318390292621) (lf 963856087936237596) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412361) (lf 1116998268757835840) (lf 53331750412361) (lf 53331750412361)) (node (lf 25233924214) (lf 8191102047635353419796) (lf 25233924214) (lf 25233924214))) (node (node (lf 1237015) (lf 1117002667811340360) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 900814489514475564) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843401) (lf 123151745499212) (lf 1843401) (lf 1843401)) (node (lf 3424537) (lf 7674737332057157451802) (lf 3424537) (lf 3424537))) (node (node (lf 86322065875085) (lf 774702703892070424) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015575691422) (lf 1080962874132348980) (lf 105015575691422) (lf 105015575691422)) (node (lf 195719848542276) (lf 7231754255613330292744) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342667) (lf 8191291221909447508030) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7231862348606289805445) (lf 83571944144920) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 7084360458003596869660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512009) (lf 117653516156986) (lf 13490512009) (lf 13490512009)) (node (lf 1974385) (lf 7305577262904345001996) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 1026919677798285323) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 1080949679992815644) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322158224) (lf 8486511185782886891584) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249018081) (lf 8191246162823429537812) (lf 17249018081) (lf 17249018081))) (node (node (lf 118209782145171) (lf 9060728908) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 1116987273641672748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794653) (lf 136347898544204) (lf 794653) (lf 794653)) (node (lf 3162411) (lf 7010555472807673069606) (lf 3162411) (lf 3162411))) (node (node (lf 1826975) (lf 864774695634288664) (lf 1826975) (lf 1826975)) (node (lf 141300197695665) (lf 1080963973643714614) (lf 141300197695665) (lf 141300197695665)) (node (lf 13208400242012121219110) (lf 828744803935240200) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3440993))) (node (node (node (lf 9740205143287027277830) (lf 85771235721244) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1368229) (lf 8412535038512355262492) (lf 1368229) (lf 1368229)) (node (lf 113263322349706) (lf 131948912263226) (lf 113263322349706) (lf 113263322349706)) (node (lf 974899) (lf 7010501415318493364236) (lf 974899) (lf 974899))) (node (node (lf 5570224147) (lf 1080963975187660854) (lf 5570224147) (lf 5570224147)) (node (lf 132504104607917) (lf 8855247897879028072492) (lf 132504104607917) (lf 132504104607917)) (node (lf 14161584277) (lf 1035937872303718472) (lf 14161584277) (lf 14161584277)) (node (lf 3514795) (lf 8191102048734865047574) (lf 3514795) (lf 3514795))) (node (node (lf 1253527) (lf 8456454151) (lf 1253527) (lf 1253527)) (node (lf 16711688377) (lf 98961147248692) (lf 16711688377) (lf 16711688377)) (node (lf 123160269340878) (lf 1026943867054456922) (lf 123160269340878) (lf 123160269340878)) (node (lf 3359031) (lf 999900283755282474) (lf 3359031) (lf 3359031))) (node (node (lf 15101075609) (lf 864774699795087384) (lf 15101075609) (lf 15101075609)) (node (lf 13624729795) (lf 900819989488533558) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 7305649318299359805448) (lf 135805189808295) (lf 135805189808295)) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p30040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44d625480d0a26706040b15131a17a0272897ca71074a2a22896c447099f1984267512b8112433a894c7a90e090f1e1e3879b0f3a202c7ee51278c0e1382889c063222544961b7835ca23b14142c4446388c61382852d0a501651eee41287baa14f03bc068471d80c602cc38e88230e0a01ec002907e8afb1b4c2be47ad8166429c0a8472181661c74390882310261c143d6911d0851448e1aa83bea24301bc16d80d0a23f11242665119839e021c88c511d800e01ea88dc4a90b11422e1a0908aa23303ec1a090cea22f0cf41df5115806e0272889c2f9205241f2887c49100c60fc4887511180c6443e223842aa21b1f0c2675083a10602ca885c0b30e3a208c382807a8e4f1c9c05951098e121f1a883c71d016541de83b82f8a0ff41fc13350fda1fa02ca882c1390a05203e413880f0d0d1c8e39180b2a203018c88051038e121dc203fc06300fd440601d8076a1ff018c84d50ada17a0262845c063215a1f6c3ad8265001e001484550ad80c61c3439c90aca14b429413450fd8e461e363fd878ca11f0054059908f0ddd1d9e3ed8766a1f701b40f4851f02c943e60e7808721f11e8e40987a28f671e443d950f9875a066c3c787db0e9142f685e80b28e3f1c7c0595091870602cc848819aa1ef43ac1e450f58e121c52879c2dd07750a8604482a0a1e30e841e150ef905a1e1e4138786a1db1fec3b250eb90321e5a37bc6f70f95413e3ed86f48f0b413c3c2481990362062392c7250165409e18483228ebf1d7c81382f4a0a70f0c829878484f709ec1ae50e9a0be0c82873c6a30ad61b62872c3090641438e0f183bea1c31df43ce88211fc1437e34c90c8a1bb07741dd50db861e0ea41c3509d81c64272414c82b10524192381c309070e1c0c3c250d98956034286bc4b70b091d4e0708752a0e702e405f9072a08f0c2482350d58166423c3b050d390461d7a868c0b3214a41f23abc8130ead1c264098708a18f019c86350cf80ca02cc8538154a19b1db417c50478642411c1c350cb819a0efa864d05f0d7d06160268184a18f00e403b4713904a1c4a83cd07905ed029e04680a6a18b3f943f250b58112019c10a90b50546430e3aa90c1904a1d82852d0a50ead029e07380a6a17f019c85a50bd8e3a208c38850a18b36137a3a9c08d0096028a37cc04b009a072237bc0b30df21c9a376c7530eb61bb437b87050f62428285dc72101654286850807aa173204c3d650b78eb61f6c3d850b5842a099a859c2af014d42c61f8850b086142be078859b041542b603b8003029d42ae04c82f50e261dbe412876ea153024c25280d0a147428c059473590261cd2853c735214b204c39050a38e46407c0a747738dee1dca850c0070855427e04680a6a13b02340e090728e63208c398509b80ee41d605990750e0942663fd8746a12f02340525087a10e1d4a84ac1cd029d424e41187528e8720943a147a990461ea2848c743211f209438f508d83ba0b741e983baa107420c39241a9811e06a239bc7370ff61d62845c14f00ee4226398908790461c12842c8250e55404e0259012a1070994840c6f70eb541fe3ad80b30dee1c920d6c08f035941f610a8264835b042c0d6507b85ea41e605990778eda41d6411871ca0e7014c05150718172201e05d83be8dfb1bf44034fe784aa40b23c1c08f03590ee634c8fe6876f0ee406583b68e031c043c15047a08e1e12112c225044e1a52837c41f0b421802836d05120d71c0c414506982ba0d82833c69b0d79419634c86d8a087410c3c2506386124186360832320bf205c3bbc8270eed1bee40c86fb0f2e0f0a3e7c7cf0e071c0c40a86c0a0bb1a9c212850ea0b70c4419a5059822e0c8a82bc6990d81415680b8032a0a71c0c3c950518d4a1b62827c7030f260f12826c3c5068e412e3c9877f90561dfa3bcc779078a1bec3cb50499052411e4158774a08b0c1c191481182920d1a3a0c8110d0d1bfe37f8740a08720ac40a50418df61e041a3503f90561f3a81ec81b0ef140ee33586d0a0731aac81bc1490a2140d617182aca0670bcc1e4479f882200543cf88230dd540c636a8663205f20a4415880089cb206440d87de89bb137405e84e48583087416082ac8a4b149c29281149ff70ffc7fd502d86e640ae1c68332a0531d4c813c8230ed940961c786d0a04702f40668204830b01ac0748185010140863d7901f8ff61cda80ec439203717942f78694a033030c0648032a02f087c1108694a02b01c42568436a02701ac078818f202311bc040500f896e0342806c4a92017077c2c0500989221342803c0e903b605ec102500581d201ac0c784690101083605b80c50411081e10680b9040d400e25484e2a0030f6c7ffc0ef06053ff616f865c9ff7024c256847e8b3f167c3684ff781260fe47fb4583894e01c422883f7087115fe2c180cd0afd3fe60ef859709521612232c06b01da11940404ff7894a11fa7fac25d049600ca7f9c3970da13fc61c886d09fdf088c1564fed8d7e17047f5c8170fcf209c3f344d98d261a2c0f081e306bd135626a84d901a13fa634c86010c823f9e35f86d7102a3f9641588289fc71a7436041a78226069a7f0c69f0d813f7e27984f5006519fe360867f06413f7617786689fb70c3c1ce83849fb3088c17082789faf130c7e84fd585de0ae27e9c4c5099235427e8c4250895) (ReplayFast.packedGroup 6 0x1b7436849178efa0c82448c89112a50e261d083889123268440b91d513161e1c2b08891124a245a8fac259067147ce1ba833aa3e31adc29651ef871a095419d51ed8dc61b424d0d057134147ae1c686d0a3d30c4419b51e78b5618aa492c9a1010e02241c483a103fa24928f2c2e30775478e40b86c0a3c31b9436851df8b5e16b401951dda3aa262a8edc6c103f743ac1e241f183f607c406851d982720ce28ebc309071547562ae8952a3a70bec1f250e385c6438a8e8c0670f6242e484090bb0016099a8e7c08b093a1ee28e6c08d01c603428e5c3f708a610da8e4c0e7238f015c84b43af87060eba8e2c7130f553a3e06e80d501b63a3a8e1c42b225201ea89ad1351bc2075c6f4513583a60754719502183be03c489a47f380ca142c3f9902102a947062d8862a8edf042c3b751bf83c2042c0d251bd822206928ddc1d30682053a8dcc10503b206e40d2517f87ee149c8bf51b781b2010c244809ca30718dc8c151b58e0a01ea8a7c057213d420e0438067039e420a7e7c1db07a6082a7e4c1dd04153f1e2dc914e8bf317e424a849f1f8d17e67e784931f9117ce2f985f90d2946ce239808088e311c40c244038806100434a51b18f6610a2848c089212146be1ca8332a0ef02241c19076a10f421c13351ad8322082a8d5c0f902410f6e1f183db0da146a622b843ca34f0f4c86e51a5842244048438264a3470c4419951a188ba02028cfc4b3087d467622a8438a33701b40f380d087af0f5c3685199806e11242448079232f43d404d519582fa080a1e7c3cf0769464e32f8648a323005c84b515b842a022403390bb0eae456a8c7c2fb0ea544f6036913c83370e0c0e7819aa26f0b740f59136a01f07ac807507f84260a8c83f823ca31b19748c5c5b10c6146261f484288ca7194c068518782ca00bc21b5185896e4592807c2eb201d460e2d58630a30318d4318517f896610da8bec309070945ee244809aa2f306c40905177894e10da8bac3210eee1e541e15171a2de45c28b9c4a709bd45c607184e0a2df19dc33986d0859702ec05c83ba85930b2c16486d0a2db146c21b516b806210728b4c12102a21cc439451678a160552886c7b922194596175865ca2c71f4432551618a3e05a28afc6310b5616e412f515d87ee10fa8adc265067a0ed28acc5570339455e80b825ea2a71c2403d513b896a0fdc21c5131835e0482896c59d0da1447e1e0820a85a3040c0b142cd85a21b3c166511581c6427a888c70900ed441e8a98076a16718e4169475f81120ac4109875ea113422403b50b18f360f121fdc3fd07f61a52855c0550596427a84ac07721124252852c2eb077941fe3a787629037035c02082b71035407607884de905720940b2482788b610f2052c0530149209635b835c86c7148c21b435b86b61a341b14823a1660bda40dc0852155204e0429130901b019c83f480980ce4292381c69f0e051ffe038901c8ffb037c89646ed80d21bb23fdc06d22751fd606e911e8afb128c2be47f3893642c23f8c49322211fae042911480f7018c03d407780c601da03ec06300f901e603180788337021c0cd426580ce099204ec08501390a8e04482a2833b021c0ce41a1810e0682216c069085910ae034842a8133021404c4479811611e2214c069085110c60348430885f01a4217419f810e067a135c06704d509a6033826882ab01940aa415180ca05420a9c06502a5053e032814e88ef022c23b409b810a026a152c089054911ee045847a8e83206c3a047e990361fca3c0c81b0f011cfe40d873e8fc7206c3f447c1904e1f023b4c8270ed113be40984ee8de3204c378474f90261d3a396c8130e591ee641191068dd7208c375479d90461ee23cdc79d0f351df63ce877c8fc31f8c3f047b78fc61eda3eec8090fe91ed640487b48fb720243f5468790561a1a3ecc82b0fe11e463c887fe8fa71e443ee47cb8f221f2a3d3c7910f4d1f463ed87fc8ea31f6c3a845638ff6158a3e6c7fb0fb11bd641286f48ddf209437747a1904a1e823a6c8250e991a1e40686868ac71f4c2b146f58fa2158a277c7cd09dd005637a80148de71bcc00a46f18de20052377c6ef00291bae3758014a2ab0e0c0e783aca0fb019c83e509581f6019484a5035812240d2160c091058111fe049847e81570234055427980de09e2156c09105593fbe0488fee887301c421c416380da058a0b4c06d02d105ae036816a810301ac04040a3811a028a054c08d0151059e036816682cb01b40b241a7811e069a0d2c08f034906ae04781aa887701c421d443d80e210f221bc071086d40561ff9014a00b01448024fd980de3f62052c1c101491d7e3af82a2a2a71c1c395c8250e5604828a8c06d03b605f40b1514f8b6e00ca8a6c6e90da1452e1c08291067145260299096a18f036c8635133871e0b3a3b7c06d03b644ca3b0c76f0ec140362cb900ca28f012c0709096814b023407180a4a1fb173c20e50b3811a42ca2b8c5730ae243f41d751458cde450e2cd84e2a283077c2ca8204a1db0f042ca8206887f01c421f4747a1da1d1a3c7c7db0f1d1efe3c887bea09f021406b82b7008202623adc015209e1d6a89fc08f03ca44da808c06b202144f60ed80d0a1ab055c08a5077a1aa0a92232c05108c902ce059866120ed099e0338266a27705ec3058080a273166c102513781e6)) (q (ReplayFast.packedGroup 6 0x3b467148f1702de3b427a2c0711f593d0629985869e670e948288f2f87863cae3cd88329e5324d40a488ee9e4f219442a842510b93c1e037806d06220d8243fc0c9016e21fa773c70b0f5e111c214800700f11bb637682669d8f07340e7904c9d87412c1e24eb783c2148c0c081649d4f08441334ea3899a454c3e340e1809603840404e8da03210e2744c4b508713a1617391229d030fe423f4e7b81de0f4c2ca82089cf3035c85d41a18aaa068273ac1cd01f605524d5c06503aa1c92203c4070d2905e60bc8164933306fc082499583a605524c1c7910c9125f60fd86c292df01b40b2802701a1259e40b87e70b7d258e27886b70d2925763739024922f103c2df491383ba4842481c31502520ce247bc3a5078902ae02b80aa91e7024c048918a91cf0f9446ec2ed0cc922ee7d38e2b088a3eba456ce031ec611147b247e38fc6201244ec9170fdd2256046809124b121e643c8674911f0234048863f04b20b5243cc08d01220bec12682cc90db093419d46758cea21b448981fd10f2156c4874873a10e01ea436c557121d19d633a85410cea07f4439884711762254046808f12ba025c436897c8ceb21cc33a890290db065c73d4675908e21b433a80c3017e0234048808f0a6622b42c08e991e763dfc1c182b31f3a0f4c7c44675911e0e44370886d0cea1b4243bc4c50cc519d63708565113a19d492880c3018200ac04886090c32197421c921b0d1e14b443b4675908e030405f867511430efc1f2489d8d5e21de4b189670ad225ba436c89d111e21dc282884724a2030c06080bf077e161c0fb8091011e3cec7ce83a9070621b40a48f06913b22744b9856b130522762b385731329223e05f80b50a920812442c1491e2d21fe33784e290ef223c42388f703fa21dc0cb88a1011a023c4798e7a90e721cc44e8999110a156443f48b39fca1b5a44ec1fd11f61a7c0fe8391011a023c0e481170272418c46e48738abe21cc44e855711092276046808f0722072408b81390aae3a8c46b48978c6218cc437c6350cb9213e32086d6909b205c3bb9026908f0dfc473884d109e26ac45088af108e07f42ab88b2908f0dcc44e837d108e0c3c44b886e93570bec4c849998ac2156c4a34991871e246e046809121651dee3ed877a909f0dfc42788e691db0e3c046809105fe4952464c307023a0c8a461c37d06e604f2430c08d011e0722426c37f11ce2134427c8ed06fa0dcc42788c9060e218443c8897823a4384191486191920c1c046808f07223f8440b877713220c8a426d251109a07f4430888f91f621ce2ab88f690c30dcc1ee83d110c202340488873111e0a1444b82b71cd60d0474048979e020d047ac488f811a02447bd82b71d1121ce1b983dd07a221840488873050a2662439c09301220abc00c8029111d21861578093011a0064048802913560e0c746888f1ce921361b9837d055e49440498019012200a41ee83d110e6213444b8027003204f404681970706218472d82b31d8d21361e883dd004e006409e808d0122246c461884d023a3954479c09711e5246e0138019027a0234048808f1cf2065c74288611caa0adc48d486190c2047446b491b92363b0c756834104fa3ada73cce771dce3cbc7998341056e3cac13e8f2690e721cc43b49ab855e024c00c80910052225e73c89ab111f460c12f48738126024444b83a9230621cc157808d00320244014825f111e08d473a8f449d4743848134ea187520ee2742c08d01223a140d88ec09d1b0ad41588e8c9cff205c3bb90e49cf3023404782b5056239e273ace7f05663d1a4cccf451dda0d047a04991822e072248dc91b07a23a9a48dcea307063a82355c6ab1021239e48d88e7132222540cb897c932307f4481c9910aae25f2473c37311ce240c92d88bb07ba024c04889ab046a460c4cc49ab811a02440478e751e4e0acc794490386e6239c481822f1356411a92dc08d01220f74166525985f60b322f1c5e30d29494e1c99252a4af1bf433152558c7a0b4a4d5c3a91355494e12682d4a4a302fc013924f82d614d40b1524d8d3e492a820d041105d1c063808346a4970d1c924c6c10e031c0441052478d3e0c3c1ce904ca48b08a41158694a487022439240a7814e0e5c84b52418b2a161a375c06704221baa8cec3f7233948fe24e83f10bb210c291ec08b09361ee291dc1d7217548e6108823aa46f1a8436b523581de48ce0ee80d0a46303bc0ef80d0a45f12d421e42bd85b20af4916c21d055947e67c28f9903ba47e2915c3dd07a23e2a914c3c50f2a1e5c3bb867f903219fa913c04f010120a64148814a44b17147f586bea4470774297820aa443199490fc6fd103948760fd8fe0a43711fc319521981e2038c7315217806e120c04d52158aaa11da909c711013117f62fe8278a223444438a521181220b8c068520f8882137a906c6ef0e0d1eb603287aca4170174019520981d2063c04047618b661ad434a42a185ea1d84150520784260ac415152058cc20be2901c1e1021605aa900c4b3087924962568924a3ff0c441ca8334a3fb078c17183b481cb0b1c072909ea3f740f43cb506d875241b28fcc2dd077d47de2d185c0a3bb177c8eac7d90fc92686095833486670934199499f82660dd419a498b8dc21b42082c105034922468ee88910a82267a4a9c6350da124961ff84388dbb) (ReplayFast.packedGroup 6 0x3eda4cbc0c5016e01c4334829124d2081410581af03820f0474f494980e2448c79e48b19e82263c30389890d36168c35e88170fce245c4a44771846a0e5c45845db8a2a1cfc038806b1c6a176c4c2840f1291176e038806b0882032405b860f09c6263471f8537898a252228ac50106871cfc2208071004a005c1a185151dba3d1429b8949083a1314307898c8a6f0d0c03885951dbd145603883431dbe164439f83430972110406480b709c6181c4c48f41131e1a6c35e881d102a1ed481f844b0816140c27384f120ba25921a1c3430e7e110428a8f7b088e031405b806f00da3aac7678ebd0a6e082c1e8836d1daa0d0447c453786fa22a228ac343088e165428a451da2de138228ac59b1dc50d0e3b883430a6e3d021a1c73f00d637543b885350a0a145428e852f00d601bc6e38dcb10c6263c31d8dd30926265c6e683430bb61af493ac81f0dfe05da1a1c83d068626226e6c0c5016e01ac06f8dc907ba082a4cbc06d00d6371406280b703a6260c6e6434380d601bc6e3806d1b8a018493683431bae0c142f1477180d63754220877107eb16544cb43f38432085c3434343a17642e4218801107ea0fcc867834324c949b62ec90bb217210c400883f507e6433c1a1833f24cb1af434388148ee3150c03592651ba91cfe22080c9016e01ac2c584cb0ee21cfc26f8dd28e7f162c39f525d9ef638fa8a9c021002e1b9436891eb072204f273dc5011c411f7e36188688e7f1dc47a084cb0b1e1f7c39f817710321b0c0c4886881ff1edc40f40fd80c21c7c392880d0dde42042ed85d701fa03fc132868722a6205435e88688ee3132c2208e7b0ee24974936844524e314047bd8e9d831a031405b88a9040a0f740e08f8f078206bc40d8e9c9d3f206c74f526d819203140388f7b0b0a3f2a92ec4411cf6132c92e8445052249a60388f7b1ea949763b884410a02132c92e8f7b1ea549761488e7aa4ab157c44952518c0e138a8d6c8a91f5e47828c8c77706491dc62658441019202dc038877109be3b723b8ce7b099611040128017088a3dec76c8771083922a606280b723591dc60378ebd018a02dc2dd85cf1d6a00ec10888a9055e08f43a7874d0ee21c1c14a8ec901b60bd403b83c124d122a605b8017213e398c45482b7052a3b22454c55d115142f60c88fae9cf7132c22080c9016e39ec26f8ece9e7b110403885011eb2382a73dc50100e211042658f7b1c173eac6fec4451f4518ee2208f7a838f071c05144cb80e201ac44c863b1c46448c92a863b00e222640358e231f5a01b4789806f1eca130c26584c9018a05bc01c80f71bfa1c14383870d0e621c4c842877323763e647058e931e7a44c473d4f3d80e202dc00b88231f09382e03580711c4600e4062802301361fac0d782af206a39ec7be82b31f0937f603580711c4600e40368f1302de01da6fac0b7232118ee0c8863b0882265e7a0854e8c77265c2248899097e130c26584c9088214146fa816d1bfa031405b807100de01b40128017040a3ebc10581b907c20f4431d841d1e3a3dc44aacfb722323cf231dc6d10c7625526fecdf502da265c22488990882031405b807100da3ebc10583e11c1605bc78e84fb1bf9382e44c8df5018a05b405b820b07c23ebc22080711e8a3b7c28a8dfda4a2172c3684df58a6a49726f9c6990da9265e0c88071113201ac0378e0700da379425f84cb08823d0406280b70a9e1414102820b07a238bc0e98341223237bc0dd81b91b82374404280f7219d260e1e8820a916f186c14885d31bfa2296108880c9133132444c84c312a9226622384bf0996132444c866d114922d61d09064914b0324062806f00da01ac03085851c1637a472585d9114a37cc04381cd13061c9a452c021018a1e0a44cc443088e0324062806b1132161471d4899888249c485e8443088e130c25c8f41018e01ac01186d124da0e5c1ca82ad052a0a44303860f0cf6226445286c3102e1f9c45a89971c1a0ad40e28dba916b22dc93388b4932f0adc15881c51b71229645c88e5046a265a44cc06b1bf201ac0378df50c82226440b882d0d8626742ed86d5134d22660358023072e031c1568df7072a1ddc93a889921ca229293ac2b3038a36da939c777064125464a1842512a149b62af887ca4cf168c2df484d909a1b0a85ec443088e12fc26184cb0882031405b806d00d6018401080171bbe38842808dcb1072499c93686e524e21b441c78391014606946de8deb007e06c404d81cd217949c6012801724df172c20e526d898613244aa526780d6499c714526b818a02dc934c16d0415499e06280b724ca14d41055265819203142c352638f5a20ec29a8834a4c3448c7115175a2ea23e28e1c013000a470a92fc4491e394976261885aa4b701ac7104f4580e23d1422384491dad3d16038806b1ba2110c6e74f418d923d0406480c50a6615142c38f4524b324ec2ab89389e8b3d1403584471c5149562808ecca4a3009400b918b883a140a8bac4c911fd454e0a28141211d448e22384491f3d438638287a9085142ce8e2809aa10f218c2648866a09b0c1c8ba489d913a47da812c7a108213d0606480c51e824092825c26b0e6e0552823c16f1e29409636485451ef63eca7d7c0c5016e3e76105839104093dee06480b709bd3d6606280b7041608141c880c922de138a7a3c37f0415))) (q (q (ReplayFast.packedGroup 6 0xd0e29788aa838f000c07e8219088201c4037806d00d6381c7018ddb1b8e3814285818d088638241a18ee3052214bc0e38295115625247004343819202dc28e400384321594220807100de000c1a184490a6e3d9475d8f75031a166c1ef45378a6e166c0648537016e483a29bc5370686112400180fd04321594220807100da3eac76e818d0d920a440c3854f09fa432429685d10d6646b430d4187830e44b22fcd1ed235914de1a184490006110403885f90a6e084443f82911ea917e61a1844901fa110406480b700e21dc470545db8e0a01da29bc6c9052a0d0c2248003088201c42118f9106861124036800300e211042118f230432159406d86350a6e174c30282672102176c4d5849b094617e430f8fcc813b0adc04e45db907e103c41c45378c6e186a1a1c00301fa086422080b700e201bc0368f9f1dae3c747b8818d03aa18ec7e080dd092a1b2429b81870b3a1b442ed8955052a18d47c6884104ca099c1a085d31f6e186c1e8863f24460d0a4aac07100de25547b845db843203f400180711f3e3b5c31d85371f8216740c386d1092a03740368f1d03aa01bc7b885db02922104132895584220a447a8484180e201843ab90812176490c0428f811d360b1484e45db81fa000c03882191f3e3b5c31d85371f8216740c386d1031a18d443384c510b514de0388fc10d92125406e818d0882153c282807100de3dc40368f1d018a02dc105820507a206e44aa4515903a1b0a1efc0c9016e138c364854f00e201b436484fd0a5a14dc8b786b7065e0e02001c447088a03f410c8441019202dc03683df0a2a000c42e8f270a16449c78f4003888203f422284470a2a0f7c2ed86c90a9e01b4001859b1e3d1bde19e8808800701d41ef85150882176c364854f088e111410c849f01fa01bc0ea850b10760a4414a859b1ee63d4c7c782110005176e22380fd0882032405b80712142382a28ac44101fa1114223851502da06341ef8447088a03f410c8441019202dc038806d1c163c442708f3d0cf23e0a1efc447088a03f422083df0a2b3b64211c59b1ef50f7e223844501fa11041ef8fa30a5e3a7428a40038006108c40643df819202dc29784de81fb3a940c88ea50d92110401280170a02107410c8ea9093e032405b806f00da018407e83df088e183c2708eab1d7a0754285883b12d621744b486c300ea2074936925687bf3a94364844101fa005c012841d0b9601ac2808ea9043201b46e2850b0bb6250c22080c9016e01ac2708969098a374a07ec0170882009420e85cb0b9e3a94364806b0a0213ec75482190aca032406380b700e201b4297852d09be1acc35b83df07020f5c307865d0dee374c6e48dd701fa19844cd46f7893e01bc03684471d563af475a8ec91dca075410880db0bb2210440643df84321594038806d0882009400b84fb0a5a1a34280852f083a173c7d7833881fb01bc0358dc70bb2375a001c0db00c2000c85d816d00e642e407e8431001e098c86743d787be0f5a268c6f709a1176e0c891ad0a5e21742ed896a9d67263429789689d533a9410c80710c76140476e807100d63744364806d1d52075424a80dd00de3aec2208061004a005c76d90bb0e121d3c3ab841d0b76173c759803b0422440411f826502da0c7419e834107020f44769527184220992934c1bb212d3b6e064807101163a0476d52518c861772864c07100da1a3c344852c9f8b190c1d292368c77166c31d4fc381fe112a752cfc300d6110410c80c9016e01c403685011b963b34752859b09c63d6433c816d0a6a3cf47624fc380e201ac2808dcb1d9a111c7674f3d893e01840ea850b1076000e06d87b90f5a1c1400180769dc7008400b8393072e04f276ac21510191dee3bd85c49d3f0a747ed48299052415a73dd26f0da1061e0c38021002e0cbc0e1813c9c1f06946f74dd58c7a1b420e3c0b7002e071a6e6c3b51c5d2526063806b00460abc15689491b6e0ac46dc49978d3e4324822494985660adc6fb434392d2247c17788aa843308642cd83428a6f19cc8a943438a6e0d0c03589971292391c22185011c7522de249806b1b9a383c04486350c6e22da6e6c06b0c6a18dc31188b7011638da4a4c9490431265e29b806b00e20864720894981920314297858891630a5470d4537843201c429b8449088a166c2ca8fca90ff032405b87718ce6138229bc3430432165429b84470a021cfe2cd8fc48a6f01c42808fc284330d0c39f8f41131e086429b8989084a1a6c4b286bd102e1f9c43f8447088a1dc429a8f3c8ee31104280818d05221dc474e8f528ee3032405b8021002e138c8b7860f065e261446c813d0b461dc42e1487f8e7e3d044c7853713121a6c35e881f0dfe0d0c43f818d02ee218a43fc73f0a6e262410c8343088201bc0358e030bb238ac43f8e27088639ea29bc3430a020d0c10c85370882032405b806b1162388422192511c4d22c67a08343031a1cfc43182190a6e263c2edd2750d8514de2808445088e110406480b700e2181c2718e0b24e214561488f528433176c1a185150e7e062410c89850c1e25247a0898f0882032405b84e3131a1b0c40e86fd132e14dc4c6421990c6252403a8f41131e20f422080c9018a02dc038806f00da22c4271898d0d86205c40e87e70dfa265c22484c11ee23c742df85a30432203410581d307a2) (ReplayFast.packedGroup 6 0x1cbc3a8823c87df000c01c80770e0e18ec00180ff088e01b478a80f7210a00e40628021047e3a5c09083ef035e069479c41bd8a1621720a7c1d50a16054207fc00300da01c40de8f1301fe05bc01c844108463eac06e85db037a03fc001806d00e23c4c0b780f70882108c7d580dd097616547d681d5092a13041cd8731029e0cf48fc807100de01ac030802305da16a225dc0ff037a01c4220800300da3c4c0b784231f56037407b806f1eca01ac030802309763eb40ea8495098214347c290c70e0a16a63dc8089010a3df4749829b058640d2286c1bd01fe000c03680711e2605bc07b84410072108c7d580dd09763eb40ea84950982031405b83d3041206bc88344cb8e561cca260c06d00e23c4c0378f6500c20d6c7cc8341106e428a25dc0ff000601b403881bd1e2605bc22084231f56159426588630192031429a9240874715440ce423f816e005c8989096814f032405b8017014e45c20dec441037a000c07f8295007201c403684230d920a4411f816f00ea3c8c7858ef307463c6c2608e711bea12ec0dd80f91dd51306036807100de05bc77d8191007202dc0308085056e02640d7811d228248e4792874f092a48ea04cc2b70422206c04c83c10e2a1d3c3ab923904ca0c7419e8380897701b4038844108463c8c05b8061002e37d40dd84bb1dd61d2484c8087039e1dcc39184c1104512ee03680710192031c0308023035e06ec7758087039e066c7828e81055a3c8415782c5092241ec1e08506874701b4038806f1df60a4477982110322031405b8025002e0f443948203067a06bc13287550e260264738926f0a0d026615b8098847f03fc001829500e21b240c8803900da143406e80770e0a1cc41d1823f1e1603dc8dd922b1f1622a43948595067a3e4c0ea814e874701c401c806f00da3bec07b806d00e201bc77d80dd032220d403080770e0a1cc41d18f6f03a61ee425d885a874701b4038806f1df60f4439488a9067a16540a781d51eed08fe06e8869106a00e4038806d218e1c14383870d0e62424c3a68773052217e419e869f0d7a207441087dd0f361ca43a2821104ce08fc78d80f70dd616a42ee83c5240908fe849821104ce20d4038806d00c20d041d185dd0b52168c375823d047e03e415b811b1dd639c40dd88428747481424b83a30f711d16038806d1de63d3c07b91ba8e53031c06283d1076917e6038806d10964694132836d06d23bcc0078851109246ec914450d81fe110403881bd08461b240c8886908160a540378f751f22112c06d87b5103a0a4435e8f550d3e46920dec003022e11043648191031a03fc03880030c761b240c8850d02de0a5401c80c5016e16742fc86d107b2080c2838395037a3a3c1c0885b067a425479f848b1cf917e607f80030c760644286816f0bf207f4311c8430ab6217a2fcc6cf01fe000c31d86c9032214340b7886901ee00e408b80c5016e080c0d786c3102a40fc09085030a5e1ca4273869310ba1cc434e850f03aa053c19e914a8a6f0bbc1e4450d80e201b492f8f228a0f031405b81911152080c2ce81c50da112fe05b8017213d0fce34e87cf0a1d03fe038806b0006388c07f807100d601b46f280f70882141c92e88a900d601c40368de507a238bc0e9806f1c0e0f7470d834107e6037c25f90cf223202146f781bb1b8112fe0c88faf097e13044c686350bf1141e035807100da379407b83f303fa166c2ca8e3f1c8214bc41d88b100d601c40368de503aa12540378e07018e031406f90cf067a0d046e643f3832201bc038806b1c0e01b46f280c5016e00848a08203040a39041ee83d10b36386c7178e3f01be125488c8e0e87df00fc8bc43df82421cb43a24219818a00840c3c1bd034903fe0358071043238fc0c3806d1bca388c07f816d0292051c2ce85951c8212541ef86d10c7212541f783f300de01c40358e07018e018401190bb0eae41f41568e1087e701c40358089011638443118e3c87df02dc038806b002e036484f8dc087bf01bc038806b1c0e031c06280b700c2008c1ec8203038a0e5c6e082ad010a03648688e1081ff01ac03882191c7e061c0368de507be165472081d50a1a141c24a854110d220d407f806b00e238fc001806d1bca03dc0378e071c46018402386bd052a205470d83f301be42ec85186f1067e0fbc34343df8a86061a10cc59b030d071e3478502830f01ac0388e230322061a07fc6bd01fe11320c3c5050882031405b8f470a9d000e22080c9016e061c26f8002831b153c07ec4f10a05000e00180fd00e201ac0c68e231c42110c713418d84321594036800300d603f41ef818d018a061c05b820b07a244d410281c1035e0f741e08291038e127c29b84d10c43370c2218dbe8a6f38642218e1c89a3021403080d7129241ea0e3c07100d6386c6e0881b1bfd061e00180fd043201c4036806b00c2162c0e385370ee238d46f28dd10b36061c0ea8e3f014a12546e080850086036424482951c36134440986610566390c3108e108ee31104036806b0ee2373c6f181d50b36061c71c80a50a8236fc06c88b68ee3166c1f48443093e0324063806b00c20f7c28e81d50a16061c0528dc3052a38743b887b30862174c2ec886f1c911dc604280d70e4d14de00180fd00e201ac7118e210886166c713451d80da01ac6f184431bcd0f7e0358f451ba5)) (q (ReplayFast.packedGroup 6 0x157c54f4e3f9a9615845714e3d9c7a354c2b08aea9c7b15742af8acc9c77365c2ae8d549c7338e45d2856114cd38e62ae8e378abe298a534cba70ac229a271ac05d1c3b0164281446b8c7a11aa37dc6fb0d7d386e18392649c332c4c5ad8149138d38462128e110d81384e3ec88149c2320743ee85dc9c1f168c34d8fec9c170c041f24e018d6a0d826ffc0cb0405375e6eb8fe09beb08d46f8c3070641101e20284069bdf09dc3004ded85da0b3a6f3c5bf1bc73fac82b4ddd8d3a333a6edd0b11065376612882ce9baf0c1c87448b7871e22da55bc197156d25464a886c09bab417c36143bd819a0ef2458c56b1ac51e2645887889ba70db41ad4dd1871e262a6e7c39d24393736001893e923b000c48e4dc9874a48726e3c19323ad371601687829b871b7c3684dc1a1ee1b020f6c1ed01a136fe1d09057208645f26dad0df204d26864b388b1105d267e32183b8933703c42714969a1d21b0a440c2fb1101259e35086430da925565c483a516e125468c88816929313e434a49458ae635ba46dc0df2219235687586be91a70e8436b48d18196082a45bc2fb05ad22c640c90569157190c91b489983b20342235c2ff08d5223e00188d09103094416b487f800621ea437c3a921b643bc36b485f81ba3a8a42dc6a520d921460e790909097073c83b48458d424942421c0dd1dcd21060428e78907f019c91d47f383aa1fca3fec4970ff920ee06d9112813b03bc7e74041808202720d0c1d1034120e606c917a906f0b7491a482383be4902409c0d923311fee07487fa8afb075c2be444f8922113a3f5c395134105e60ed81788fbf079c74247cf82163ada3b8c38d133d17f617485fc8e9f0e94828474986e647ba3a2c0d50fd51cfe31b91e68e5f0b8c160472b8726223a394c2e11fdd1bb62ab855d1289015602a825e8d4f17e448a463b82fe408a310c5d90a0d17e6043808923ad16a6259851b2395160646d855d11a5147634983608a1b0f449114507a3861bb20f5c4b703d61612272c21504d51346353869d0d4636ba265c5b5006512fe34c850c89770fdc8bb446b8dca19ea227c3eb090211da211c5eb1d110fbe076901087b3044c3c14343872e08fe3718dd4841b168c8fb864323b906f602b80a2834b0144235808081ff08144ae8202814f1a6c2d189670d7d02662ec82668007069405380ff0882009400b80030132108c25d81bc8133029c85e80038b36069407f8441004a005c0de926f0a86031405b859d0da2000c4ae83970405000e0d2800300da01ac05386c90a860a546ee82911bb212fc6da82b7117221141a1869d0d7a207c37f81748007110407f81a5037a029c0018039088e1b240368025002e0a442ce8ef5052a3c3493780db00da01bc77e8191018a02dc36883d90406141c0d780991ce506f6036851d088a111c78f41a581fe08fc0d28445088e06f42ca820d0e7d06f607f81a5047e000c0b783ef022e110407e81bc841b000c0d2816f01fe142c10641a5800603fc05383ef047e113c297806b0b3616540d284431c76142c4b08443019202dc0358025002e250c23f8e370906155431092691bd906962ca80c9018a01ac01280211c8e38e42858961128611fc7228555090a37c431081bb0349113e36484410a9e045c07e41bd837a153a11fc0a70d92134422083ef01fe000c2118291089e00e40b784cb047e13943ef44cb82de20d401c80f700de165410684210a163de47ab86eb0e0a431c14a8f94889f110405384230d92134420583ef01fe01ac22787b5103a132c2ca8e470a1614bc361896a847f03dc431858f047e053a0dec1bd1e81143683586d489a303fc1f780a709a214bc2c58441004a005c20e860f0c0a25442628eb3084a266a268c4410997009400b8faf097739ec1f088a887eb16442c043ef8322029a11fc55f0995029e00180a700d603fc220806d047e377c2238423208d08fe00180a702da03fc220806b02de0fbc11f85050a160fd471443ef80d6029c0b680ff0882496c2218e270b363d6211fc06b014e000c0b7816d0882031405b84231c4e0fbc6fd823f24d6080c2ce806b0192031c01280170046107429785cb12861b440e283971b7a22ac156848308fe0ad4709423f80d6029c001816f0882108c7138025002e12ec20e85cb047d12ee1e0806b014e000c0b784410846389c1f780ff092616540fe8e291bea07546de84bb07b6134470a44bb822e1b3c19d852f1102047446a423f814e05b47d7823e87df1104012801721f908fe8f0806f00d6029c001816f1c0605b40368faf0da20f541ad8e1f068245d2106c52f0a862172053c06b014e1104001806d1bbe03dc31d8e2701fe124c2218e21047e075428584bb1c2a0fbc3999085018a02dc0128017083a172c2e783db1bf6011409081af041a13062a18202897701ac0368ddf01be498a11fc0a700d603fc31d8e2700de01b4714859511323d044c784bb11f20d6c1cd823e89773d044c7806b00da377c0378e03068208fa1f7c0a700d603fc31d8e27000601b46ef80f700de380c8dd814f1c52165444c8f41131e08fe4148992814f0fbc06d80d501fe111c220823f1f0e029c745423f8882032405b823f0cf2138211fc44100e203fc2238e0b07de035474b800300da3c5407b806f1ed200e41468f4b042202dc0128017083a427c11f85bb055e) (ReplayFast.packedGroup 6 0x1a7435e8815207e20743ee8003127601c40368f130a260a5423686170d023c2c791898d0cc217724c9c8f92566263c92480c5016e264c95a807100de01b4789835b0bb24972952c81708164a92924c06f00da3bdc95b92b3131e1a741b7837911f2492446c52b780da01bc95b8ef6a573119c28152b7a566263c34e80c5016e4adc46c837304154ade959898f018a02dc92488f9256b0db4105520da41a01ea924c30724920d22959c0030a8a24ea958c30f073a0d12957c69509fa0ce2783c6b51e0d4ab617683e4a55718fc0e385d08eb708443ad927091030e3c440420d8d420832421c49310850ebe0e783aea4ef18d493b51ad872a46b2020c0d7008105e60818178a147019485150b78bb248fc85b8268a553112401e8078a54f013404052a58fce1712199c39306654a8e1c986d0a5430c2494fc11d20c14a7616f9230a53715a482852998c5a1ca43004efd87423bf294bc15f06c14a568fc8948a527055c1b0477986120e843bc52918d161a3408a528f87422df2946cff524f54a2e348868906bd4a262d7824504de08b2943c7430e0d17ee2fd8694a50b0e844e751c38836470a941c861025a3d3a91dc0bb11a147760ec87829b0b0c643c14d739ae647746c25113a47633d27e0c6b71f8113462689112824b0974092476186221d82940c65524c619ea93fc2b1078549f620a84f30a0549ee93d8c790ab2318a93dc5570aba318293ccb190aba2c7a93bc6510c5949d6158917ca4e72cb42ae8b309f4f0774165820a9b8b37141564fa59f2e3e943698fa6a4af024c92b4b03874a0e84581526d8952161a932c12b0415498e16c82df0c59497e16c82ac9fd702e47f5525d87360ee20f0c1e102c920e60218838a4b707840858162a4af0fe4019525181ee054210dc5030a5e1a2c34984f51fbe150c10d924186c20d740f381648ef31de419050c78172431a092c395024942561c190948347068c0ed8114a477327c1ce8c369feb0e841e2482b90560d6a380c6990e02415a092cff5240a04928f3c6b523f21a525f0cbe123cd04960928334a4730e845e8523587ee4812915c3612453043c34a49498d6e2522911c6310caa0ab2907c1250065481618983150065470e1ca8415238547e618b8319006547c625484dea38704e48e151ef83be3cf28f3cc4907522fca8eec56b1ad1469606e91a4a387240c19c8313006546ee09c833a9303264c4c0856712d9417635b84f906321a526ccc4e90ae6417236dc6db246e36342b48d98a0d31adc834415d82ba0d6a8d6c12b06754666349835c97ab0e841d28bd4a2f713147e8517987420e128bac39d13e1287e50f8a290ae628828b8ca2d144f159c513514b8d721a525f0c3a507422f8289ac16123e10426358912c820f041c084869498271a646095131817a0334105512d86320d720f6c1f503d9449e73f9056909708544255115874222aa889c69b1aed441e31c895c8ef71dec1905101973215645ca50fd9aba15646c950f98d321a7c61a4eb3846a3aca87bc559175528ae5158559143543be040829aa1d30fdc21d50378ae640da86fcf790d7925a611a851592d21a0c28a503789d240da868c40b014d304e35186a51825432679586d68f8b1eec3e250c7817a162285ec5572091425607c90f8a123157460144cb8d661a542d984ca9d3b3a7401945158a2a1702705c6e51c1541de1218253006541b67f6822f20591d0618386a50e8141ae27b85b31c8d417e27b8760a0b31e7438845158fb6145270dc69f1c3522ce45988009a6715cc6995011982e0e946c347ed846a40423dbc7b70fd9413609c8334a09315745a450478ad215ac6b34a1f8ad215ac50f43c785de0f1a39ec7770e7940c62ae8cfca0230c1c44e4fef8dfa1e627f5c0cd09bd3f3e08781669f9b0de43f54fc189ee1a527d7c56b12cd3e7e7c68f9580ae07227c9c6a11a193e4617786649f1f3bac90f90669f1b44540e44f8585de1bea7c1c3070d3e0d127c0c5d910193df625785869ef7000c42a4f798d321a7c34d8c309edf05941ad4f598b5e09142e84f57800649627aac12d03ea453c0e44ea39d46140a7a9cf531786159c5db4f538ad615a45d74f5186b61ae274dce9b0aba155c5d14f4f816a02fc1054f478b5e08b27a2c6c11e7f1a7c34e8be69e7b0724071820a9e5f15742ab8c029e4f0bbc1e14f218ab2360a78fc69d0d3e304278ec40900653c3682483229e0b15746984edd89ce1a1476e4efd9e5e1b5a77dc81d098a495a77ac5731be53bce91090569dd7190c3314ee7896a10da772c2b10cc93b8e2b584be9dbb41642814edb96ba15645a54ed9982e15646024ed7884a2112769c4c91d931a84321856b20613af611a86991d653aee0a4837f1e2d3ade177823520993ad66ea83249d67415c7f688170d0649ca458c56911613aae2ae85571a813aa61d290e69d4b157c5a04d519d4a15642ab8d509d4b36142ae8d469d4704b42a74e9d8d6a16d434a4d738ae615a46b94e9b974a15645dc4bc59776155c5e24e8f9cfa155c742c55d1a9139f66a985591b0d39ee73d8cb70ab2334273dc5570aba32d26a5cd4b0ab235fa6b6c5731ad939e63f485dc9ce7150c50e4e718aba2b92724c30d0645391e35986949c8b3914565855d15d139162b0855f1aa138fe71f855d0abe2b12721ce43196e15845514e438aba)))) (q (q (q (ReplayFast.packedGroup 6 0xa5c3328803100a1f9c3f485bf108a102c20f8445088622ec71384ab1ff914f641a8ae720ae2ba43048ae50c86184457185a30dc20dfc29e8a55107a21c4332888310c617041c687ef1526299c3be90e49107295411a82b70562299c1c6902d06760f94189909d206a3a1a438c80310021f9c7f291f7115608d41cd8a67071a0f9241ec83d15ce20d630a8834907b20f4572822f0c86415c574837f0dc2184457191f710921fbc3f3839b0efa200c33282ed07ca0e34432ca9321ca299a41ec609106914f61c782fb107a2b8c29e822f106a218e304837f0dc22b941f2839b109218545734849915643148fb453d907a2b8c17d838f05ae415c574860906fe1b8457283e50d42168c1cd80e303ba081429e8ad10c2a18645738ab51156190c2128e79105d20f63088835a0ae2ba23f0c36720b51dd61b391a28dd7037c24a907a8d5f017492b46878d4a4104828468587b6080a267c0df099d199e031910a8bab17c48ce458f833a4a1c03c454d89320fc4214422b855a08ac315451387aa0f34368450f83aa459a284c5ab0c59139e06d807a86931a74831417589ce0184038806f00da144c2a68fe3102a3f941a488e90ad6439c25f839b0c82157c438817511820d943488601118a23841d089671196238c276c391131d05d61a480610a2615344748965109215ac7f18815207e05d434290388693153428986670322144c2a684e70cce0d2428480611fc620547f286bb019203142c3854f130215ac4b384ed0c2e23fa284c50906da22a2284c0030d5d13b67f18815207e3f9440b87770d3a01c4037806d0ad6439c25f839b0c82191c1b283050a1217644c48f250a1e11b40e984ed1f9603742c7816f0645163e41a90a28693144c2a6866700c23f8c40a8fe5060e1bac754834902e91426038806f00da3ddc77f85d50a121a1a1a4c37d12ed05d628980610a9a15ac7f188151fca000c35d80c9018a161c038806d00d6153c0ba860b10ca259c30b886682eb3f8c40a856b097e207c3f086ff0efe1a740a483491bd23c944b084a10a0e05d42c746eb93020182333c0611fc620547f280c9018a161c375866713011bae03080c9018a161c4c08fe3102a3f94001807100de01b42b590e71f5a3dac1cd896106b61abe4c688fc8ccf01bc2b586af21cd15364a180608a27144c41e896a8a270184289893b11c9144e030800310c6153428980610cce269a289c7750a9a0324062858709ce0184036883d0a26240493586eb11060db478b488380d605bc1b68e288dd7269c351807100de01b476f8ebf0dd60f444418364907b24447a0477580c21dd441e85128eeb15340b6811709ce0184038806f00da3d044d388e50d46199c4808919204e1dd47f290e70daa0e6c1d0864106ca24ac3488601133a259c4d1863522a5220e038806f0d22246481387751fca1b5432085d90c022672333c8e5060e0524333885d8d46410487346eb80da1bac44289008dd723944d3806f00da0d6c1b0839b060a3c34873454d90ba1bac0308f410a9a236242ec06110d221747a046af927e3daa2ebcf2b1fe9139e2eb84e71e8225d46e644e78bae018427388830d5e20f6001883c910725ac2988dcc89cf175c030850509ce144a375c5471b99139e030850509ce000c375854d12d9175e27385d7123a220c298891e9107139c2eb888300c215ac49645d780c21a5c36088210f360f142ae899312be23c435b890b0bad257e03088830ad6257a4c9c6970d8220843cd83c500060e74483897589ce031405b85470415220e4ba806109ce264c44186970d8220843cd83c500de01b41cd836f06b5264e00189751326151c477499393261a5c36088151fca000c4ba874f0a8e25024c9c97509ce25de2a3891c92170e84485497589ce25b60628921816e082a441c5571241175e35b896c89cf01844c084e700c2175c44185570006182c49c48838abe12fc2ab89751106190c1c88977131f1b944a9498d8c1623ba43ec55f0aba21f24c4c07100d639042ec8e4a930b0c1c94f48f986120e1a273c06109ce23e24a1c55d128526062ae895e92cb151c44749618bb212fa49fc06d06823c5a49dcf410ad623a2488c06111f326042b5856912c1236600186ea90bb21ac2b5885c8baf139c03080030bae218e7a0883d8a8a1bae49a856b1281175e27385d706da000c49f860b0d71199e1d489188baf000c49f84e712d6018406480c7018a01b430b89a30b0e269c2898f170a8e21a40a489010d6a267432e86431f69144e4d3856b12d5139e001853124b10186001893b00c214c44b24427a43e1afa030c0611e162622131cf650a163daa030c06111f24acc4c7869d00061afc49d88170c261f9c4c291f7045e109c13188d8884f031c062806f00da0da4188835b205a0eea131d2b3131e1afc40b87e70b4616fc2058815122205ce3bb83091dba1a1a030c0610292218c001854712750186001893b0a8e264c030830f1221018678589890a26109c92485d90bae264c13192b310c6263c34e86bd103e1bfc40e86fd102e1f9c001893b101e139c27681731e46018406d86670c2e2632030c003127620f403086ea9e47000c49d883d00c205d4375c6eb241a00f42e1861313091bae01d86eb236905ce0b98117257105d606e81749e17000c305893a9327000c49d89930c162622289d2b3131e) (ReplayFast.packedGroup 6 0x156c6a046db8dae1a6436d4aed95da156c6c551138c7a0bf4792510ba0ce384c2f0496192c232641ce8c30a20730ac674839d1925310e8818bed0752310a881c3a507422f6a5eec961074a0e845ee50c98a42145c34a4b3996062c1458a83a916712c0e5818b13073a2ca2862c9d122ea27fa4e8c9d113b92f865f091129ddf3f846154e6d97d60ea462045e18b461782734ce69056a0ac47364e699cd20acc77750b38a561a52770d0b31dc2121473150b3891212047304ecb9d960b5284ec0110851274694289d0a0db0e841d28bd881db03b49535053874a48e263bcc77182a0e746674a799802158453c50419a4a15746824f938d463e4a81cca010aba2812816cbf70ac229d2723c4f11c8d3ff63cd90f0825704ac4304fed812602448c049739fc2410c7ed494d811a024492948818c7e22024a3c973129a155c4a349738ab215744b94ecb803200a47654fcb872a04e44304847818202fc42348f791ee1d3a765c2fd04bd3abe15a82b31d5d383631c88f29bf300dc894895e9b7746343174db982de3b2a423c3bf108d36de6dc8df91b6e0ac46dd4df985660ad46fc4847908e38327e1c0c1017e0eea44bc0c30182024c04888969eef00ac00c841c9c1b02340488675071e0bec6fb86cb05a537de1c791d2908f0db44234db99b7237dc15b8e0c9e8300c4017831a8dbb18f436e4c799e8231e42af8a909e83156c2ab8a929e57024404991829e4b0e4c12682ce9e470e84786d0c91fe93c2e07492269dff09dc30d4edf8c02186a75fc8ed0ce93ace07b81d502a1054e07b8152842f084410b83209cf31a0c1904aeba2521532073c0e7094a1382199c33315d539de06c854d090642ca725c279053539060e992509be703bc16b4ded81ba4aa26f4c48310bd37960b1802d04f1287e50f9171146902ce06f80b29bc718e42d8862c95d30e747ed83c3053a37b2571c51b20292b463bb840b1db92a8e205817294cf0d741b081e72456258c0b24a55803a45aa4d3d2950065268e25b929c933b12dc25791c0932714fc20e498d806e199a4c4c06300ca01a46f2498187520c3c1c249778b6249da4bac561008125b61b491a292cb1a2c8cc496199de31141d48bee8c431284310495f81aa01ea4a1cfdb073a414a47bcf2b11ed109e2138668927f00b409e493b8ab2294a496c0fb02a124ae07d819c923f4914156491d895e3a0248cc3fd083912ee2e787fa85eb440c17a445188a212ea488c03700f1242e05c80cd09c1238600d88e091fb00bc00d926e91d30c3c1c341e983d205a2473c05d006610543fd48e38112021c73b42a184260ac415048e1805e107246cc41d006200bc18d83fa919729ec2ac8a76918b0224158907a9183150c0d248bb9eca0d047cc48a981d2076c105488b83b63cf20f0c10b03c12226074820a910f12b41ff843e910b0034441c0131019142631b850890e3128c327486581c20a6a431c63d226520f60818166906b04cc19d47fb80ba097a3f1c13923fd1f562bb819d0e861f523edc6431d410e8e32191f710921f9c1cd880311cd0e2e33187e30b7d0cce5518333106a1f6c574861515ce2b0c36586cf15ca0e8c17686430c6e2b8c2d1866510061f9c2df840f07150e8e1bf83e5073622ac41883a30c222b8a3edc3330c6e2a8c19987db15c61aec3fd483595460ccc3ed86090ff6181457147fb8ff618e452a47fb95d2415c40b87870d323acc533853d152629f41d490db1052154456c47db954608bc2e68ae30fb62b943048ae90d324894561840f0c162ad23edc6cf0d961fec57387db0c2a2ba23fdc5a30d42190c8fb88490fce0e6c7f6880315d219941bf92ac8fb7378c8fb45758aea1c8a3bec39b04c20d723bac4c51dd5169e7e186bc8a7b0e343ba43a38c86168c3ed87dd0dfa16fc422866308860e2e30c8ab486672a8c29e8817103a20543f386fd1fca0ccc304837f0dc22b943088ae3071618545738643115647dc332839b05da0f941c78882871714f440b861115c6182457287e7045e47da199ca9306662b8c574838b0772183c1d18ae687170ccc571860f15ce0e2c1d1c6430c0a2b921c5caa306662b8c29e88170eee0ea453e85a714ce43943078ae706122ba46da83ab102a3f9440e86fd1112221c6f9838b0cc61bac779438b8f0e198c779849505e20ac438f838b0e8603e41d145a7871a09543ba433395462ba434c853d102a3f9440e86fd102e1f9c44488870efa2b9c1998a551d66299c1b9838d0ff6198c6f986d70cca12540eb82f10e3e1c4c5498ea114fa1dd43f0822f213a17048fb92250b4e2b94406883904ee3a0a3fdcae90d321df45738a551d66299c3fd83730a7a205c3c386410c862b942d8862d15260a74394838507360ea453e83110d6a0d723fdc683060a41b2199caa30efa2b9c57486990a7a20543bf8fe5102e1e1c3bb888b00c20abc1c782fb106a22dc167829d05522a4c3fd83b9115645f43208ae514ce16c48e083730666468c19d83050d1a0c5453e8053068a00cc13083ff0c011fee5518889110e0e6c1d483ab14fa0db441e864315ca09dc14d835b00961fea41ec8151fca207437e86631be61bac3324835845e093443247ef83ae1baa3bec53d102e1f9c30b8607156a2b942d18917158514f641a8ae720ae2ba4304837f0c2218645728ae3156a168c321853d05da)) (q (ReplayFast.packedGroup 6 0x7a605781830216393c0e782831ca6019c043810f021a00bc39181e91cca15e424984911cbe398429385f3110d15e6057810b1c9e073c04382831ca6019c0c18723004e0084326848f09ab486406841e9892a127c72f85f3221e3a220c1c021004e193406992c101a212ac73140af8216393c0e782831ca603d401080270c9a399c0c180d32582034473184a70952397c73285d90da602bc3fc8870815f4b0473184a91cca12947308555015e42643e6819d0af206bc2c5863a8307399c0858e4f039e0a0c7298067010e1354292872321761f3485c81830a0a07a472f85d9110610c20f4c5050216393c2938e650afa155491c41838216393c04381cf0506394c03385250e4e1efc39287d1005e060c73281e90bb2397c443843b258a398422a8e630aaa113c72e41e98da621c20c1c525005e467c72f8e590bf6060c0f445fb8506394c2ec810b1c9e021c0e786f68a4b043408584a3094212747328e5f1cc2149444344d59cce0a0c7298067021600bc01080270c9a17fc34486b30bf6123c2518497094239947318e5f0b0e13548bb45fb8ba6399c72781cf010e00b439287d10c9e1b4c7329253095e17ec4ce52538c9a16222ffc10f021a16c434a4283869e0a0a2fbc28724ee36ca141c10f021a00b413c82831cbe179e2fb85ff0d290a0e087810d005a09e42fa8e670216393c96482831b66494c2f381d11cca12a47319277850246022f3c5f5050636cc73384a100d2021c2f39276a5934a7401380210c9a0344069810f021a00b413c85f51cce1284034810b1c9e021c2f392c924ef49dc84d52c9804e008432680d103a2399490c92312301179e326816d02d21acc2f38694a23b19342878155223a39922fdc6330c720ab22fac5f50bf54b1e0eb817d069a396a962c45922ed39d628585d91ce94b0e864843aa577125c85d50d985be43628a2c17f215d446684084e48c9b209c95d91451cc6446472f80cd089239748ce85eb0c9a399a95dd1451cc64aec24a81df1cc94aee8a28e6325824aec8b88e530396459c0ec8db31c9e021c38e52c181ba209a95dc8270ba6446472f81cb019a4b0421c892507ee398472e808b25754b0688c845b1cbd4aee01e8666a233446495d52bf8886462288cd1451cc6124c8b88e5322ce07640ef81dd1b66393c7328e5b01ba142c88c52bd868249c28a2d145104d4aee0ed8e4ca28b033405c864d1cce11b48a252b788ae4052959c45712494a5606d8827a2ce36ca326d2b500c6076c0ec81df03ba39347278e651cb645c472c8e5325660a5494a86d3010e072c066872722321e44282850b0c9a397c2e98826a56b12842518497093a397c7328e631cc2115c57152b3819a02e432f82951cae198473192ad88da450a94ec2831b654a5606d8e56a4a7036c929528781ba199a942c4b5087d49de01d90faa4df1f2c39d526b81de44f292ec49107d611e2929c2811cad0a0e1418e588867395c14a8e5886c7399c330849701be174c067850508660d8c726806503a648a472982e11caa490c924c7d10c9148e67fd8e60a453074c0328341209642ec8678757001e09aa825c0090016412a814c66101be0b9c1718e531caa46d472890bf205215b21b1c43506c5487e16d82dd1ca6396c10a83411ceb09ac39b8e7491b7198446d520b8a363992901c10d245125be0b18e4c92931414285896e86970b9c016811106961a544a486b304f10d2e01682e70bea0d2c13c510f88ae398a17bc66105ed0f3e1e78e58a1f7396413e8e50851f0a3c7284de5888e1644731476f8926124424b8e5f1cc2399c2f5888687f705fc87d43ef87f6482a1aac21101be12dc2588e651cc2022c249806922ea0fbc3d890b9210242ec13281d503a20cf4726876f1c9d00368ba80691cae037c01d807b0e0a1ea4849800d1ca6084483c82651cce0cf425b84b11cca398491e854d03aa07442828e4d2406393a006d1751cae037c01d807b0e1e1f2c38287a9091e00342e991811cce12dc2588e651cc2022c2a685050a1639340bf8de503c20d547278e5b039e199a006c48f01be443c73084b11cce198400684d2a10703a490c8db322ea00ec906496f82d639321f7c3f10932153421583ef1cce17641438e5287df141490f896f1c9a076c1f7496f8a0a142c4118e6487df03a40bd816503c205a44b7801b1c9e0cf416f82eb05ca0ba41f78e571cb639547298e6301be0854841521f8a0a033425b8e650a1639340c7847302ca006c904520d81ba01ea8bac447088636cc8028e5c8adb0ac417b434f869e3962006c44709421fc4887842f001a39842b691751cc90d2e1a58e58a3a7405472f4ed580ce1c9c40687bf002611ea2edc0891da900061348809212600042ed51b5a0f246628d1c013013141e606f84470c41083e033880d20f2083c10a82af206a39528cccdb3051f0a3c72c48738002002c4395175892645d43fb90b908560fa448e8e5ca2eb19842498648a21b05f472c400d801a198406f849300d21c9c88687cb22e9460672b80df088e18847299181231b09f472c51819cae111c330849301be394401d807b0e1e1f2c26791758aba134a8b8c2851cb145868b083b5830639620bec1cb22a205f408581691c9e073c72d83d10a1a02ec1da516b8132397a8b3c2991cb1454e2ec83e9094210c22f1c5e90bc544ce22a8422a253) (ReplayFast.packedGroup 6 0x193406992c101a2398c25484a51cca1fcc730419b851e397c0578e4d010e073407a90cf0a163994851816d00ca1c943c7871f0e86066c8aa81af21d90a3e150828f0be2394a147d1671b660a842e9828f067a02bc726802f068211ec72d8e59015a07540e681451cca393c25983d123fa395485f90930e0a01fc220916c88f711ec15085d3015e393414783411cb61274147833d09b719341df449d85ba0b8c72b8e55252a176a23dc28f067a02bc726802d0c9a4ad472c8e670bfa394c170c34105c2396a22fce5b24223952215c0af1c9a0084013864d085510fe80f870b00f910ae89b80f31cb644841a08e52854300bc150845b08710b861e890a485430a3c19e80af1c9a03d4017802d019e02f424784b3095a129c13c8e651cc2398c72981d501164b041a08e5b1cb20a843d6816d08b6143421d42a1894e398c96080af1c9a019424784b31cca07542568e6101161ee4382828f005e14140a4843b08a6117472e92a91b650a3e0578e4d01ea00bc147848f096612b42538e651cc2398c0ea808b2582433c28282a108b610ea150c28f096639940578e4d091e07542538e63258212b4730808b00ca1c9484085d30be209a4729428f851e398c22d921921410a3e017845b086e482c960802f08b610e42e9843709f214140578e4d01ea075424a90cf010e412c7278e530222179a0ccc19900f506862738199800a09920bec73709c905661a08264815f02bc0ac8e6705d2394c0be82e51caa0b7c72b82eb1cb641f472c833d0216393c1c192950522394416682b116060a820bec0af02b2399c1748e530216393c1758e5b05ca39541c182150a55056605781591cae0b6416d8e551ca606643aa817d0ba642fa0bec1990eaa02bc0ac8e5705b6394c16c8e55042a45ac05781591cae0b6c729806702fa042c72780870332149438f92c11cc6033c0178459087106660858e4f015e056472b82dd1cb60b6472a838305b6394c10a852882b3066472f81591ca602bc067802f04ea148c21f419982b2394c8b38db300c6042c72780af05ce396c1708e5507064a5405d80f50c9a128442881af03320f048ca8e5883334a5415090fa82b34a540be80af019e042c7278087005e066473284a302b236cc1418e5f0342174c22f843883434a540d04283a52a17640d0c8a5051d05660be80670216393c04390bb21721c94840864d02b2397c2ec80991012004c002833d0862426c282816d02d105660be80670216393c04390bb0e1202bc067864d02b206842208523230d068638e86670ba600f48ce8e5c82b300bc0b6815900fe110421b4199805e066424b84a11cc6397c29392c483334a54413817d0216393c04380af019e00bc32681991cbe1764404833d22c10666293843f086e174c220871c82fb02bc06780bb0216393c087810d005e008401380ad03a2073c7328e5b201e459c41b82e71cce36cc72b8e530332397c3109079088237948f88e62815f042c727810f021a00bc0be842b1cbe02bc0e88e650333149c80d843e815f009c010864d02fa034490c81991cce49ac72b8661092e034c0578e5b0506394c0858e4f010e083c2158e5f034239842e98523110d10ae0cc8e67004e0084326817d01a20a0c72980d322ce48640f4d1750c4236ca0d0c64d015e396c0d0815f077d06860d08e5f0332399c24e8027004219340be80d101a602bc72d82831ca6042c727802f087e174c21585891cc906860cc8e670506394c2ec847a8333009c010864d02fa034406980af1cb60a0c72980670216393c043810f021a00bc2bc8e610afa068426d86950c4e0efc72a833d02be085483e87550eae43043dd90bb054a06640f441a18c9a02bc0d08e5a8afb1934086810f015e396c2bc8e610ba617cc23d8e5e8af318940d0869488f7009c010864d02fa034406982831ca612648b3921922ea141c6d9442b810e074488b880883d316c423d928507e2397a0d0c359077d05f60be80af1cb619349608e6322ce36cc06d8e5707a645120bec0af1cb6068472c834d02f9068624782831ca6019c0858e4f010e006c39290bb0e4e420485c87bf0342399c0f484ad094a397c73185d92346123c05e842b0fe211046d98181010107a60858e4f010e123c1418e5300ce1c9c3df81a11cc2399c247808700ce1c9c3df90bb21721c943e8873f03d2155473284b30952397c73185d907e2192421584c508f107a6247802f003611ec1f883eb1cbe3974229841c8343123c25a84b70962397c73281e91cc102be1418e5300ce042c7278087039e02bc0c181a1091e12d425b84b10e4e397c7328e610f7e07a62aa83f108f5068605781830216393c0e782831ca6021c087810d0c9a06842e985f31cbe15e472a81e90c523994730849f0aaa3b522bcc215070642fc295c7550a53430415241e98c4e07a434a41a1805e02bc0d081830216393c1418e53021a043c01380210c9a034426d80670c9a07a434a86270af107a62948588834302bc0c1810b1c9e021c0e782831ca6019c017810d021e009c010864d01a2136c39387bf03d2426407a8e650afa39842aa81a107063954313869508f60fc472f852b250915f672780670c5215e64258e5489b7136c732849f0936397c73092850c4a42ca26dc64d0af2397c2498e6309b6126473044db8cba136c31286950a52161a2bcc5272509))) (q (q (ReplayFast.packedGroup 6 0x866175864d039a07547278e65011e4614068866d0cd6086436843cfa2e2394c10a80890926459c6d9844708664a5403180990c9a1ee485d87210e0a1d5c282807f04ca05b40a48354869745c472982150112124c8b38db3088e10cc94a8063013219341a587b921761c8438287570a0a01fc132816d06820d560b28e4c8697124c8b38db3088e10cc8b88e53252a026432681d31c9a0b8c132875d21261c14273807f000e05b40b2850523610b8e0e98e4d067a443203dc03b00f61c14869920685bf166c85783c105f2197c26e42dd9cb24b1c0ea8e4c85b7111c90642bd8972112477083eb241a07a6382879d08f106660b68162801b397c72981991ca200347339079104d066603492c1091e026432691b51cce12c425b8e611cca022c1f8917503d21c943dc90bb21021c1485c842912920cf40cc919883d3026432681d51c9a459c0f48db30a9a1ec43d990810e1e01fc0cc816d0579003617680cf0c9a0d540068db2857b0cf40b142a1a52a018c2e988730f72125c2f58e66851f16ac2e840af815e3992144c0f10cde12ac956428387ee44ca0f4c0990c9a14140c1c17f02c905f607990d8815f1644247864d0b090266017828f1cbe0264247849903d1026601080270c9a05f473282830132399c25b80d124320a0c04c8e67093a05f4732818305420a24729828f1cbe02bc72680650042009c8b389a322ea36cc72b8721057a1ec43d990810e1e06840a2807e857b0a3c72f91750132399c0be8e65054212dc017854d03d311fc7304099850605f473280210132393c15e8e57227e398c1478e5f0512394c0c1916703d10af61478e5f0512394c0be8e65050600840139167204236cc83c8e6285070a841448e53051e397c0578e4d05b60af473385d92452396c16e82e31cae395481490bf1cc61d743d9923f22a60a0a16dc0cf05420a24729817d1cca0a3c72f80af1c9a03d405692c1252a398c72b842b05be0b640aa8e671caa1ce42ec9118857b0a841448e53015e393407a82eb05ca396c72a81d3068244aa150c17d1cca193428282a12582060c73180cf07e90a861478e5f015e393428282891ca605f47328021004e0a840e98e5b22ce165423d8db31cce0af48108e6320f2395c91883d32262064472c42bd819e208a150c2891ca60a3c72f834b1cb60a8417182eb1caa399c04482151f010a8628282db015e39341508149067a0d2c72d828f1cbe019485d8709079e0a2472980991c9e02bc7268065005a176c4068e55042240d48fe8e51057a0abc1e0907b1cad0f3e212807f104d0a86282817d1cca0a8423d8e6686970a3c72f80af1c9a14141448e5300ca0d041508e67093a42ec3848757069610949388199233239421a5c2891012394a150c2a10512394c1478e5f0bb2202416dc17d1cca0084013864d0116398425783ce854305f4732864d019e1622144d1671b660a2416d82e91cce05f4732828f1cbe46047fc8e62851305f473280991c9e044c08880af1c9a03d40108027005a19340c182a10512399c2fa849d096e09e4068833d219e074c72d834b0b0e08041dd428985120a1c6d9828f24ee397a150c289051e397c15085f71ccd0a860578e4d0542051c0a4817d1cca060c1478e5f00ca03d424e84b70e46407c88e42a1a53a0a3c72f80af1c9a1414144817d1cca060c07a802d09b60a840e98e5b08f6399c8d3918089cb12bc80544db82fa3994017808b1cc21356257847e85430194851872721fe0cf43d9800704f2174c3f8428982fa399401080272042398a141ce611fee39720c1c021004e193406992c101a212a4731417d82fa45c4729417d89aa395c1478e5f0306399c2ec817d015e3934326828905060a820bec28f1cbe02bc72680f505b20b7472a8e5b068205f4287418389aa395c0578e4d03aa0a3c72f850b01ea193416f8183093a433c141c33d0505066e2ec819a89ab4a54144c0af1c9a07541478e5f0a16066c2ec8e6705121276044808b1caa0b863148e60851302bc72681d51cb20a3c72f850b01ea1934867833d05c1066e8e88885086102660cd80991cce0084013864d05be060c85380991cce02bc72681cd010e0a3c72f8065091e12c425b84ab0e4e39847328e630f660fc428591750851066e0578e4d22e2394c14483411cb60cf472b819b09b50a2672b819b051e397c01080270c9a0a2472b92950132399c0578e4d039a021c1478e5f01ea433c282850b1cca11ee25b8822879f431c0684289891e124c26a419ba52a026473391711ca602bc726828f1cbe193417582e51cb639541a0819b093e124c7328e630b22435a04cd1711ca602bc72681cd051e397c2ec84a101320a2472b929509ca0d0424e8e5a85130264067828f1cbe45c472985d9015e393432682d905ba395472d8215243e0d0473a850509ca399496083f51cc502661478e5f22e2394c2ec80af1c9a193423d8099252a0a8472b828386820f3c72d4099851e397c25091711ca617640578e4d039a021c03287250e4e42043d984e50512395c14180991b66004c00284310292426a144c0af1c9a45c47298e59051e397c25081cd010e019439290810bb20a247538e5089cb0a3c72f84a1015e39340e6808722e2394c2ec880888f70a3c72f84a122e2394c2ec80af1c9a0734043833d10120a861478e5f015e393407a8021004e) (ReplayFast.packedGroup 6 0x1ee438280bd001a39740058e530682422c40481a102b201dc2e98073001e0b6c4ca8e5f0a0a4572005c0051c9a396c0e991671b66018c00080d300121ee4382800d1cba396413e80131ca1002672d80051c9a000405b80990112022c0058e551cc20024728821d0d5e39740068705212605648c68e52801b00048b38db303364862004c08b1cc200240028e4d1cb6074c00080d322ce36cc90c91711ca60d04938800d0eb2424c72e901f0e0a119c4ca90830a0a474a03fc59509c9004e00080bd002501de90c80008027420c2ea8e5e801b00f40cd84490cce1c14005909304c9001600080ef000a083c03b8e53000a141403f87050f52424c006816b05c2099c009842c82d70014282807f0e0a1ea400680771ca6424c04c8e63092610a40098265067a454472c400d80fe1c1403b8e53000a14148b38db3088e398c170851f001a399203fc0990c9a01fc1da816280ff395c03b8e53000a141419e807f0a3e399203fd1671b66000424f921922ea0b6c0d0800723621d7203bc0990c9a0ed41a78162801b127c3d4800122ce36cc21784472431001604c864d001900060008e5f0332001425982dd1cc900160cc81871cc6000472f807122e2394c21991671b6619340028e4d03a607340ea8e5b1c9e3994908808f201e3954733866100ee05b41a5883b0b2a447a03bc0011cbe10cc0cc80051c9a074c72d864d039a393c047807103aa39948078e67030e398c33092111caa4a5403f870d0ee615b472c82911ca1001610c81871cc601dc0008e5f22e2394c8b38db3013219340b58165067a05b403f87052126099413480050ba6221c8ae8e61057a397203fc219030e398c0008e5f22ce36cc2199295033601fc72e844107ee10da10cc1990002397c10c8e4d03aa482a10cc001041f148c72f4199830e398c03b80011cbe01c421991711ca6459c6d99295013219341448e550332397401e84490336199c43987050116002c2e990931cc224944438265095a0cf49088e5b0682393429d816283330a2472a8091030e398c03b80011cbe01c421991711ca6459c6d9929500c619341fb81992176022c73084ad2422034472d82e5041e174c1b1887308824052107c0011cbe022c73084ad233906661448e550122061c73180011cbe01c4219864d0432066421c921101a210dc72d82e506c5066610c81871cc601dc0008e5f086645c47299295096a12b47338e610cc2022c150843b0ba606641078e5a8543459c6d9806308664a540008e5f095a39842598e65247a1db40c38e63096a399c33082f907820a2472a864d0a0a0a848f28e5a854310cc94a91671b66018c03b80011cbe12b4730808b0e4e1f4c2598e65247a1db40c38e63096a399c33082f907821b4c2bd8e590b1606448984289830e398c03b80011cbe10cc8b88e5322ce36cc94a80630c9a022410a85db248642ec2e987670fa21c240cd8e5d07ee086474484391cce033c33080b3054a192c1e083a122b6396a10cd1671b66061c73187090336397400084531cbd066e01e84492419061e14482190002397c253864d0336026427091730ce6165c73281d11c9e061c2cf419b8336398404580011cbe129c03b8071086645c472992950c9a0a842ed819908bd0a8621992950336398404591671b66018c03b8e67239e1db40008e5f043219342e985831cba00f484d816d05bd066603b843322e2394c8b38db3252a018c04c864d101a2024002833d0682426c0cc8e4c8433000422b8e5e8337000472f92b30ba611b48b880011cbe10cc0cd8e5b00ee394c94a90150a0a48a42918e4c8337000472f83ff094e01dc038843322e2394c94a864d2422395422c92c5124a174c2ed852315c639340ea8e6480ef123c0008e5f00e2193495a8e6700ee399424a849b1cc6398422b90a9124a195c8a14077a56a399c0008e5f0b52146c72e80771cc6115c058c5eb245d01de8b38db3007a02c40008e5f086645c472984910892483473087050542221a000c0990c9a0004058821903361414006c3b502c9000604c864d00ee0cf4000924f1c990006000807705c6396c8b38db3086645c4729800d1cc60b8494a85070c9a07547328e591bca06444c1434b867a0264326816d028a25ba03bc001001a398c8b38db308664a548b88e5305c20a247338507088a3974134875d0f2201dc1a590b71cc212948c98462869705b404c864d0a0a051c1aa4077a2e2394c0068e6305c2459c6d9843304d2424c382875d0f66000494a80990c9a01dc00384310a0a060c72681d5201a3992000d1711ca6003473182e10866459c6d992950132193410c819b0a0a05ac0b2833d02da0002170c5d905c1066e0cd849f069639920cdc00d1cc610cc8b88e53252a066c170434b801a398c25491671b660d2c2208de509bd0d2e0068e63086645c472991671b664a5431082e084330034731821905c30a247334219886645c47298e4d001a398c94a864d0942066c282850b22363992006c41f086645c472991671b664a543269079001a111c2498e670a0e174c1a58e5501220b94068806d1c9a08641e7808b05c10f3e03187b92176199c39087050eae001403f814904c908660e982191cb50d2e8b88e5322ce36cc2198493252a111c28385d320f2399c20f800d01320d2c72d82eb079e0864726919b011e393c0e883fb1cc9)) (q (ReplayFast.packedGroup 6 0x26562b485671a25260e73f86bc91b7125c46d49779d5e00024bac1e702c503ce07984e292df0da48ff495f8d2613cc27a9077029925266ed88aa925b2b2c488c55915c12376154822c910f139c300484f8b7208b2088c111110d044e089852f109d078e1ce87851075044e08981e3109a237247dc55f125923e62ad88f886cb414c62e41138a5e0e5c1c98e38822306ac089802f0221078e2978393072e23ec71c41118d6e04440d491bf019a079489a81e306ca10e247dc53511f624441cb892d8aae157456049198aba2b1a488c55f11f714bc1cb88fb1452156c4d848fb872e14bc08e8ad911f3156456148e3951604744f048dd872e14bc63c48a9a3061424452c4b108fd1c0638083c4910f1a44347815f022922164428aa10ab22a7a442c55b0ac232d2441ca890ab630fa439c65b238121c62f3912e90c7090412780328bcf179c55683a914e5217634d910a909f14cc1cb8e44909715742b08ae690770e7447445e787420e7454343658bce0d92413d2a1153d20367ec827905d214223fcc1e323791fce62191028fe30e8447c4111822206aa3f0c55110511f4e1d490e68fa31a7c34c8c148f9b156467d47b78a6a151c21b9015019e3b9c3db47bf8d3a1a646b547b78d221a34349862b0c72247c31947b19ae636521b1c4c906c504c66bf840f1a7d048e09181310065178634d85e0899f125c267479189264afa005c18b00151e3e0ed91448307076c0c1477b81aa244217fc2ff10c51dbe01b895e8edb05ec45444d18d7613423aec08511c51d2e18c922a8e7b18d491147398d3a384239bc6a3206d1cd631a928089a31a6426847279a0e34742b58d148e4b038c8e3472381c649a2390c05920a91c760e6892c8e2f015c1fc841c8a3b1a2c28e470da4c23eaa385c6890d22117a380d0eb20ad1bde3db8fd68dbb18f47f94685873a1952335c14907520c3c42e4657872e1b7232ac30f0d55123691086be88eb11d4246465384ee374a0a3c6430d4217520a1c1470286423a326c5a3122d192e9588649a16a3f6a31dc52b1fc5189631f838f05f6376215ec38f0dca0af22ffc69b014e102c833881702e620522fec235113917ee6c9819715e117de3aa871312ea413a2fac82b02c517ce318862b05ca19722edc6e723d51756459866284d3190c13445918b36407204ac0951cd239aa2c4cf410805161e2a0827c8b070a6c17382788afb3a94526428f8c6e0a3a1fdc39b07f515ee187880e8af308d43f387771cf217022b6c5a10cfa213c316453ba0ae14ae410879b1fe914a61d090e68a4f3d0c7a483411de1149623684dc8a1f04dc2808f1c8a1b0c243bd450781de1a1227cc0712469025604a8e691dda0adc78044e7880610da272c0bb1bfd02a607180a889b70e741d48cb0896b129423f44af89364852256c2db09264382254c26f20d105761b782730762057224ec6391ba111ee18887611d3911de8ef82590321118e08e81710e7a411222fc40308751166371895288672f545f344319ae63682217c379235910b632a865288570e348f9436b871a14f402c87e0825f0c441b5812f066d0fee14e838487a31a641e843f58d8605c437f881e87bf0c441b5906887a3361c1e7c6990d3a14bc6b543b5872647d21c5c393049a25b21b1c4c51a7d09ee1c683110a7a0d9c13d83e486bf2b642b08d3e86ab00bc00f813c869f1b2c36783e486973c54767816f1c4d0d262b38d7a85f335942b58d8085c7360c8238d9285c307947be42df83ca1e0a16ec68b0d260d7a15ec2ff07c90a862d885ab0c350a2614083e484fb2d042ab8b3e84d3168c1c542198c6a1cfc48c862a832318fc2e841878c8214220a5c1871d1e1acc35686970d1a052c63881910432045c09c90631761086634592b88323086482b88170eee43945d8839502720cd40c8854e843306bc117814d17620ea4187854f10524934831816d03aa011407b9168829b0e548ec414ba4f6061c74781af0d660c3c1d4820f04d2415c9268829102e05340a585730eee1e1c10c8bb9069223e4872819d008a0f7a134c3a9143e20a2133c98121b60a8c3a3819c84331a347e6420f87520c3c0d0c1490e01061e74786b520ae205c3f3860518420684584896916ee0e54346868b030d068635a86b318221a2c0d0840b0431068635a86b318221a2c0d0860518423a3c82b881d0dfa205c3c387e7041e0866281811702722ddc1a48bd8841f18e47f98547072e1acc35a8419082616fc34185c5045e083c3728c2504ce08645ec42678c72378c167864111b908661cb88fb00c21a34345829d055200cc28081a3120605a45bb8dc72521083e35a86ad17d61ba44bb829d17b241b41c241a18d6a3a3c3598c110c723fcc0d086e517d641b44148573182d068631c8ff30d5a1ba435986ad033307dc2a7418782720ce4117816b8a06102c2e24159a4aa0182057c6910d120d7204cc49503ae1ee203bc2eb246501ce1c891e08027274486283a50752277a006c0f706821d6a005c04d2341001e24a80d9090615540ce874b21321efc38b8477000e026a004c38d0fc1001632e84b10c61000600080050012397c90c876f092a482a004c493093e02bc7314005800a00241e88e588013001400080bb0c9a0eea002c001000a03bc72b40058002034c8b38db300c600147268e5b03a6002485d87570e6a) (ReplayFast.packedGroup 6 0x32c44148551194930fe61f88ef83fa23ba61fc365157525064a08c11184b07f44734c1198ba2f441b28c1118a1308617d8865116d21b61b9886c9823415c40a8fe510524a6c2b98c530a5e313a5f1c29d0ad92e7e85a8f8297370bbc7fe4ab7956e345a59fc6bf20ae1a7c5ff4abb97fe2ff43808be289b7196432d80d086cb0d945f1836509b630e21b2c365073a414c5ff4187830e47023ffc4030ffd2abe470800293471dfc34249938ac233da4b5c0c712d517fe2d185fe92df05b42a7493d927a2aea0acc13302b1132e27884ca92d72acc2ac8aae92bf29d42af8bf892b32a2c2af8c5292832a2c2b08c4c927b15846804935953a1584650492f83b605a2490c0bd019a080a260c4c10411244e0fe81f903ee02942a7914f01f9241e48389130906120474849139f42122474a49079d2e3ec42428fa2920347740e448ff9a06156468d48f59a32156468040c9819233f2477cbf90aba2fda473cb3f18a52396650855d194d230e1ce8ec30ca9028e0518d209177340c2ae8d2291732e6c2ae8b94914331546938ca91b9e2fea44cc4f10a9d222e0f0888a9127496c445488f827225ba443ce0f173d21fe3478693110d1e2e8188d1e8007000c3c5487d800622623b0c0030ec11c86001872090f7000c4af48638006218a091c0030245143e001850e88ef000c23b44cb8006132a23dc00308f510b6001842c87df000c1f746af80061aba0bec00302f901de001807690eb000c8f3486b8006477a434c00311cd219e00189a283db000c0f648558006495a10dc003043504960018124906f000c90248198006470a311c00323f11236001907688c7000c489442b800620da1eec003239907c600181f081a3000c0684033800600ca19fc0031fbd0bb63048a06830f40543004175872a254a079c5b1253103262ac8d16818f15842ad8cf8818b1acc2a740b7812e1a52051c55d19fd025e0018fc680e314dc7f78f9080df0a740c3406d8c721b42035c397162d01860018135241d009677d86bc8047040c0b24021a4060592001cc11000618647ab4017888a3dca001c0031242005c1b988ba802f000c45d84631242005c1c8813910e9000e490801703fa248423183dd1b9a118c490830108560bb4001886710aa421c33488051032415c43540038006118c49083d31b9a005c037806d00d60d6c477869f00423c3c7b08e1f13a20cfc0b7813920c2223a010cdcd00da01bc1ad88ef0d3e118c4908301127a032407982ed00e201ac0108f131dee377c78a80dd0c421232010c06100da01bc1ad88ef08c62484180893d019203cc1a08f69098e24ba00bc0170a5e0184298887e802f005c04b806d016e01bc4908463018a188c1e9835b11ea05d418080a311fd005e490842b018a05d400b8021027a118c1ed80230d1e21a2011c09700da02dc037892108c60f4c1ad88f505f60bb406480c7004a008c156921b0c821232434c503004a005c31b89928c4710ac062886902e902de21580b70c4521a629f8f7a816f025c490836d11ea000c0628175014614fc47740a3800621ec4c288bb111d025e00b80210856031409e80b708c6248417d80a310d222e444988e5023a025c00040c588c624841c68373018a21d6146833a818b248423180c5051a14f2062c42b002e24841b980b708c60bec051806d018a21a445c889312d624040a48e6f012f025c4ac417187d21042062c8f50d82207c37f88750856188c08b8171018921ee29f887a82e3000c0b881490a7e24d2062c42b016e0314102446390fa14fc231487d88c6119c030892111420dcc446887c914322ec231cf5711863734297854311422484037806b00063dec447893508c623bc1b6829b1282241c117912688c7000c0a484629143248437380c7018a0e3400483731141230e6e681171eae248401080171842150c0fe813d118614bc12a8c2500063dec79483f4984b24841c68f0708b2186a461c9210042005c4614c21822e2484037806b05360db41b9800311de223c34f9063120d3056099854e97cf2f6419c493982722f9a0a2c14503ae4932231c92103fa118c43d4921927214fc062842b1241304629f893897cf05345ecc6930a0524e6001892f0ab224e25dcc63f1fe52c0e126814c94f30e7493f8fda8857000c2a3842a91e302b403c487590ea158447848bb8a6214fc0ba487f8abe21fa446c139072a1dc62818693066910ae2a1925886fb168c21285bf23aa21121bac8bb1e3505ae02d8f9482b30df41c6877108560dd482d8693062a08bc2a185490a6a29e483b81f700c2056447a86bd02d6223247ac69d0d3e23d20b5c8170fce05aa446c55f111929e60fb85490a8639141be81f70a6a0e3482d8b030d3a1a7c53c4b038856094c0fb80250a8608bc1ba8b031c7e1af4952878a86eb0e34099837520b621e25d8c27f1dbd0b96315863105ca247a59fc55d18992c0e18987709363120c3a24899811e22624d3cf5313622ee2059c4970165136626c8e9701be3a2a26cc0d701b23e1a082c4d902091f4634e87d08f173f7c28147619f82269a1d7c1cf075e0e0c3c58743033d1016202876089a7125c33084d295cf16ac43985f2866715742b083328547085415149d19b72387a436c39310d9212e4258ac90abe353a438c791238a46da2f3c8710bce2a6a4d8cbc90ae62ec24cecd6d1b2d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9e7a18e83056a3d6a00bc0170e4d139e2f784e69bb302ec0658204932b1ad48924103871a0c4435a835d07660c4435a8102880717bc201901909cd1c9e6ec8e0886cb0d9439389951a49376670284431c0d005e00b8449088e3dc200bc0171ee9374e01c80370001160e2c183e49ba31a1c1f24dcd9af236442b98db09a87489c040813b06751c363868d431bfa389a1a4c1590a9d0b8e1a482e28b671a442d985b51b3f23bc19a4d718986356a171cd711b3e15cc1714349a08e0d241714d43a246110c7104d19819e432a68ac5cf1a3240aa13dc6b1062214f43708377071a09ec1d9827f020521ae435862312c5341e6958dad16d636cc6ac4bfb9c261afa55fcd310ab62afa50bca171a86155c6a64ac797f62b1a5a4cab115832b042af855b1a7d24ee5a4856112752d26527855b16912a4668385611521341e630855b151931c611782ba95b308bc28a42d58122023416a42d38c7a02440468ecb05a52a462ac8a90956315842ac855d15b11cae06e807884b3096468343b598be157463842598ac2345209ac72b04b204d41da927d083620da4c9c9931561272e2ac89ca824b22347e584150249371e09b812710d52b0e30282510c7e184c4324a73958629ca6dccf2f1db112b61f484ac969713245a54cfd9fb20a6a465d0d10b5921ee67e88ca8b5b099c88241918c7e09440c892ab1eb216b409b887a849709541254d27a3da153a432c2cf05ae3f6443241a382ce05a408681a2958715845f24ac195862b0260cc63d072647b209ac393120604d409d8be690333f2c693434d8d1a0d32269c0df09a505661c68158849720647e5824a930b3f2c60c414380ca050a287c4fd0a1d0036033800c8eb7019c3ad47d583a21f52256c447095911de34f8984800f074400341358e5611da092c1250269103620685a50b7d36ce2628fdc9a2b156c5d1415986e634540ac48199f9620626d0c68b10fd34be35986911a5e20da6cbc69309ea13cc24683369b032ab42b08cc09adb38f453b8dc91c85352e7e58c190a9d35161ca91ba9a5f10d43004d2986221ad41b4827706c2057c82f848c9607094c02d833a92bf23bc246833a88332c0c49c8903062610644af4c859d56352a12ec4eb101d092e09c89390a060974125447b88f615848944bdd9aba15845784ac38aae2b0a4cecc85174d25862b08a96916322c44ce494597ba258217cc2f90ad22512693c373183304e41ca888d066a104e20c8413106d2d8e5a9855d16c52fd6645855d18d929f650e8d3d0d0a31b24ffcbf5199e312c32a89fe80c304d4129824300c104d61ca91af067604d441b4061872a018441b833494ef306453b855d14f934862b08e70942f15642ae8d809367285c4d9424b84960cfa68fc6bb018d346e65e855919ad2b2668d8ac90ab22b7a68dc5610ab63512605ccbd0ac22aa22fdc5fb19392a0e605856115052eae5d5856114d910be12a842e9a33105418988ee9a2f1b0482189809a2b095441a4d0794c615645324cfd8ac2156c6014c198abe15846024a87981e15845434c07980e156460c4bed97da30ac29d8bda990b15645dd4b3f967e321253fca7f0ac2301a057c6990dad00860578020942f158450b4ab98ac22ae267cc4f3195313d46214c558a863a8a629c6e71fe1314612a896c9887095c1228032987f0ec41ad4c25872a47b2608c39908b12fee2ad85611a8529862b08a60956f16ac82e491992322ada104c0bd019a08225e4ca6b0ac22ea25ced05710421e6c40b87870742449c93a90f0967f15746324ab7956e2b92562d245059d2aee2ae8d36956f15846a649198abe2462552c4f10a5926764ce8d7e94eb05e41ad422b845618ba081c10306c1017e20c805e949b2eb42ae8bc8809b01342814875867e21d21a9c05305ad0d3634983530a59040e188834d02ca040c19a48ef827623ba469c64111a5201e4038cdc92bf104c01949598ae622d24a0c3670fc523be094803288f72b6c2ac8ac4825f1ad413b836f11de04bc23d4913954a156c66948ef86324a4a471d0e523f643c2450c5591aa921ee0938032900f157465c474b8e964902097c253025d1e2e050841c8e0729342b08b3a8d0f0774403820486cb1c9c2b485731a11099e7e5887a842b31342ac8c50818f031c5fe8d2f1a36316c18783a90aae348c29785431a22282c0a485730d0d031e13380c706ca1c0c3c5830f11420ea459f88170f0e23a43bb830f042a156c0d983231731228634f8abd174241842af811d1a4a150c506478b86ca2ffc5b88a751b6a257c08e854313a51c0e6948bfb173a0ea455b870286cb2f445be869f060e41844ac854311c5099e0d780c706ca30943c588ef18a608561d4830f0d3e2cfc4148817102a1e1c3bf898121b60d1c1a281d101f60854133478b83fa1e2a1b2c1af018e0d944508b3f102e20543c3877f18222aec34f830f11d20e141a38345039a03ec10a8c4304cf20a4474855117323af413340c7987e244c4a08c55018e0ea4559cabd0ac23412063c15919521a7c35e8829102e1e1c4748551018e2aca654cabd141a2cfc2af88151a4a1dfc32a852f1a25315661f89131282373c49a4c43a43a32c261fd02d122730fc4a08c430d3e04e41ca86bd102e1e1c62990db03260724436891298a707f48204c43987e25041b2869f0d7a205c3c388e91b9e) (ReplayFast.packedGroup 6 0xac32c865b03e10ef609c80128257033c1de40c58026040c062812a819744c441140c5803e00bc01880c50026040c2db85f30c561d2431c82ad0176032c84f9265120117ce3d88012818b004c08180c5025701840958f4e818b004c062858587ee2232217c255051d0316009898501890f966458ce3073a30a2133c5f3019e156a062c01307ca0314308801304ce2c0c4708139081347747c64267911a004a130c0bb017a19720f6c0970c4e18740608260818b099c00980c50fd61a44349890b03da182c2338409112e01820f6c013018a10bc30d888d1eee196432d81ec87fb16dc39e40c58206004c7a7806107ca004c4c280c5003e00bc0188013111a0ff443642678cda40ea062c013018a2614009824b0c3503160098985020600bc00980c50a9e04e444682671f3e224c29684b703ca1612485c013012601843d8c3f9111910ce63b843307522f5461e42f985f21ec2483ce331f7a111c7df4697a28e33f2009c0130a861a5a41acc911b4a339c6d491151b45131e7e984c68ee30a3c31b885505c91a5e00986970a92391234bc013026620d412a822f0a6a1f443b8840b244a38fa33ac68f112e0cfa2d9c0970ca2452a009c0130c2e004c2a2853f0b6509ee61981491af1004e13d80128be32a44442839d10f5004e0098103082702fc201c0b5040505f68e4890b02fa0492009c0130cea0cd62ce86392545004e33a81030a5e1504009833b066a1dc41178255062a102c0b383b708062f841468a2a88071f44912847a802719d42a0852f025204ec27e85010b36167408183b70da2139404b89530c6e3ffc06385f1045e090c19686950d2e1ae420182b50826004a2f8c0c70536186c2f8870c8827179c3f989070ac2104a483d2250d7a103c40a8a91110a21ec4d18abe91fb167c38646ad8c2a391221cc5331c89031635680c4845710e47448925019e08aa43cc66f0c5d1cf631a873d0c5521b642a873d0431206606580b906051d8630a854e8b0b058c2c28aa48ceb040c103461f89ba1c320accd5f0ac22bca081c1590205156e156800489f32b2c209c55b1a8d0e364da856114350dce0ea8f3a8207040c29f80e482070dcc081861f049a03941c68335001219d434984130a05040e07286170272040a21ac8970ec109862db862f20321972081c37309f210d4081861f04aa0e34130822f07aa212c71e8e3f0746285a130c22f02f20d6c130884b1c7a38fc1068a1689f3039430b84f88e9316dc31944f990321d24072854509f1206640c80e485f30be46c785671aed1ec617c8d9a886335cc21887b10ace35f230fc0e50c2e039440c80e50c32187a3a4c60b01c9187e29e80e50b67182c27cc84b1c8a36e471e8c790fb6285a21ac53101cb0dcc07241258c720b5a072c15901ca0e3413d40e581ca2504092408d81260234483893081cb0394092837307cb09346a240e5824a0e341b9904d024a07dc18a868d0cea04941b980e5071a04e444684f91f3e496c16f8aa4851b27447874125824a14bc072412581ca14cc092838d18a20f9430d831103d60392092c1250a660392092c373024a10d41f28879071a0a3430d833b1a2a0a3a21ac87906e603941c6861f086a16cc72383150626257a30fc125051a0e341b983e509ba0cec28086051c4104961f2837301ca187c3a4861b071a0cec1298879048621b413f838d066a0c54348868d067613c40ac80fd0d5e04941a782e4824b20dc18a89750249187e0ac83e506e6187c189832d053623f46ec827891fb0f9430f8373027621e441b80e509ba181421a80c70a021c3230fc129027621e40728fe70996186a1f2c30107c913e658184f887cb05641c686e506e60f940ee80e5040a02d430f800906d60c444b18129012d187e1c686e506e637421bbca03141a15a450242b586ee0ad422284491f750dde7dc8e2d088e3eda1a4ce810be507ae2d88e46824b1a34697843503d62a92072c0e506921b841bb838d027222346a2812511c247ac0fc90ab12010d2607281fd0691131e6968d03098e348a072c37301c917b60a480948bb7282450084c714090ad671784431c6103960ac838d01ca09ee0748d4281cb0e344c780e504f60ad22c3c5ed05350ad61508159071a153c28086e70bb6080419d800910da1d247bb88fd04860a3435783e51a32384a13dc0e5071a09ec280833a84eb286451984c51425039607282a1056a0a3c30d838d20560c4c19d813b0a7a21e4699868d0d2605642a785db0c7209d414d925f1c0a102430f860084eb080414081f304e90ad6072815904aa367c30d838d0486094c43c8d33005e056412a854f0b361dc419684031c4103961c6860904f614f4815833b0d220c4c09d85410a4a381c24e898b01ca497c6fe870d0b0e0d942bf82b49bfb40546fe427b871a1b840ac828d04f60f942a08686877f4054917873e84f7056413d42e785ce0efa6f2cde51c0539360b78f12820709dc0814e218e1a031a6cfc61b04fe040a699c8371b3d286626184c914310d8e1718363099234ca709d03500ee18ca708c639116d3826943866701aa3a5a6ffcd1f141509d613a8dff01a234641a74e078dc218242c14e05a02a17ac31942b59d323d3415a8f7e9bff136c13a91c108fa03426fed22f0c6537967b284471ed10016002862c9bb740542f5873e8c5f18b43178093012d)) (q (ReplayFast.packedGroup 6 0x184115826704f60c5618a870084f72fc462389fb041e14c4665426782061afc40b881d102a20843f386fd1fca1e6c133827b0b4616fc20585ad1b020ad61e28537167109ee3f9827a84cf040c77588ab0fe6029c243832c84573de44a2826704560ad2133cf7911aa099a115c3270d7e20843cd822a864f31144fc8bef041e14c4664431587420e945ef42b5992a30b46e78cea84f733a47938b6684cf33bc5b58dad128a3c9a115c3c305de2c346e78b22844f182c03041eb8a7e39120beca990ac231aa030c00306f6018430d4167924a44ec31540ed8c723c92055c70b1bf90186001829901da0cd40558061072a000c148813906720c540f540ab8b5a018204ac09502de36da030c10300060a4419483b706f60cac5f080ed0a5e031c14282950ba60de415a84fb11c229547bb8167044e19042f185e90bd6196c182832700c218e49518f250b260a74055817d1b9a241a055cbe102b2304c36b85d5105a13143c3838518d501865f083b70156247c1de8267045609ec60986d70baa20bc262878118d630340308a1a844f13ec2d8852f044e1a3419c86cf072618b427282ac844f16c41138600856b16c42818be70d1613cc27a86cf02ce061c3208423056a130425c822b04f6304c2ea432b81da14bc081800306f60de41ba800302060a44194833b09f6040c36188210f3603b4297833700060de44708167020616c41488285052a174c19c868d044e18047f4865b09fa18e41958f2489fb1b0c40a877f13fe20843cd83b70156247c1e182671c320bbc5ee42278b6217ac80a91cb030e18cc067822686771b0c410879b17ce0cde1c983368653000c14880ed02060dec1bc8329065e031c1db852f107a13f428085b10bc64abc2f784ff17c20ad42cf863909822f8419d44ff89fe378c195c29d065513fe36188210f3617c419b427b84f628fa260cf191bc2111478d43ef950a1584606433b927628ac43d8ac9110a05241e384c5157d08ae6be822b14850cde49d8ac91e4e2212195c87b152225cc442422b829230da113c639123d03b6001837b01da186a0f5c395044e0cea076c00306f20dec076832703d6153a104c6391fe503b6076800306f6040c0a6c6e900d903b60018291050a040c1bd837901da031c104813912720534182868d0d2208ac6a842679df2025485a8f0284571b0c410879b103a1ed440b87871f3e064c205838717ea20a47f4841f089616346438b1f0a6e3102104c1390a9e224c5f08139029a1a3449c8fcb12060824697822780ae2402104c64105062a942b284bf07ca07c65fa855d19820e7460740ed9ada3912001c0030a8e03b2009c925045600c41fe4003800603b4099860f002614d41c983950d9e040c0f88f7714aa23846cb85430a92181c35c83370d220b941048e8083e304cc08181f081db000c30b822701da099c001810300260e4c1ca86cf0c2a183c7bb8a5511c2365c27f852f0d720cac19bc3ef066d0cae34889211d020b92113c0ed0206004c1ca81f183e202d405f84c081db140427f852f0026150436780030a7e04ec094832b0d9a089c0768297010219ec05a84fd0b65089e13384ff0a5e004c2a086b902061b3c1ca80030a7e0cc430780c7027604a419583b70be213f411386950c5e024404b42278c2e19c42c2829b05d2089c13c45858cde0ad4864922e89ff040c0098395040d0c0e028808084cf181c00140f38d5e07b4133400381e6119c00140f380061514079830304e309c4281824304a619d2181c01301e6000c19586cf0a6204ec09484fd0d721a540f6c5b903d903ce30580038606095407980030a82186a181c0030a820c0c07980030542186c44b841b082a20dc19b84ff06271a5429786b8860703cc217861a84e32f6419b41f19b2e140a079c60500261b3c479839303e2365c28180f3048609c447086ae84e316c4439922d0c6103ce00981f10d9e23cc6cb8503000614bc08185b107260cdc3468313062a0b9442a901500a203cc2c3865b1ffd07c600986cf0726000c19583310206150c09d8303076e09c40f88a551f2d07c600180130a86040c30481f1072a0dd62f385610b0909c600180130d9e150c198813b07260cac18182710b6208b4081860903e2031c1ca847b107a103c2c284fd076e49142f785ed06ea110c2f98b51197e0f1c6ad45f3a43a22122f6cc0d12fa2f922c2cbe108663f8c40a877f065a2a1c53e8d80865b0cb41d483a518750cb65e983a117c90c0e2d888f3067e178c3168729055a497c05d90ee80c31a1469d400380260e4c030825504a6090c19886cf0006088c160c6750a05088e20e88e110aa16dc133400384aa094c12183310d9e23cc2d8800311c221543188873058107c619581ea80c3040c009839500c2152410341ed812e07b4048862e80c3018419b831506261a44346869300260e4c36782e503e2088c30d90150d9e03cc32d850310aa0144800858684471814147880d0ee2156c0289263053507c60098103072a14d4103406180c23052062c0cf017a0014181822305350186009832b03d6186c280828e8027031422c8013209a004c0f88691112e018400f832d1a8a004a204d25f05350ef65f989fd166e17b4666432d865a093419dc315081107c6009904d002607c47e5806083e3004c2c2860b0c121814348868d018a004c1de833b1762) (ReplayFast.packedGroup 6 0x10bc30985ab00b6183c79586cf020610544778349017a0204062403b80760b6a0dac6bd102e1e1c43d8a911fb622120a2c9771d59018603086070289065671e8e430a7631e20a2c1450486094c0248071036a078c0ca80610c6a1aec0f8815905820cc469341f18c2e01820f1c25304860c4408186b7086a0d841ae85b702be3f0c24641b584fe05120cac14504a6090c03081330a8e0b040acc41d11c221541fe4145828a012403891e9062246bc0818159027604a44b18413012d05660a2804900e247a403086350622040c09d81290222025c0ca8197036a00c40ac41b588e210240be41978c6a1ca443c4195809201c48f481290276040c0a28111012e0c448d7896d0d9a018431a8735032a00c413781b30c82065c29f867124120a6a0d9c62b08fe03341dd882a832b012403891e9025204ec08181450222025c4b686cd00c21cd418891af0c6a00cc39e82ad07f20ffc3178641032a05f40cb853f2411065e26886bb0d7a20547f28c791d1e22141d086da832b185c143870d12d505f631a924105361a24338862c82eb1b34140867a828b01c40a2804882b312d4337862a828b04cc8f44111817e3f0c44b8165251503ce424877d04190186024831100e2018435a82770b621a54533813320b6365c36788f280c301c402481590486040c129822f0fc60c44079812900c2258c04b852f128d018644284d10d7a20547f2881d0dfa205c3f38061028a2bb2030c5c523ee2b2449d8061158d03ce11787e320b61b3c160840b01e6044426886bd102e207440a87e70dfa3f942e28aed028a244a088c11120b905160ba81450a76323a0bacc8d0c7635d20b3c53f0c350566024896d0d9e01c48f4812902761f8c188810303da258c26886bd1592221449d88210f3614da088c5310221051688a86431f222c820a0c6431f2102ce305887e80e30da40244061890e3f72024c0490c1e040c0308049016618d461285f080c3051402480b30dc601840ba807080c3000c1bd814500c230341bd8559183901860598167035e0564030858b02fa0c3c35283c503c623dc79187970aa2128c3c08655068e05043ea417d80060dec0a28c6b0ab232020b3c00306f605141f7815900c2000c0a2804901660dec31a817d125a0c3c352858b078a078c47b8f230f2a1e5c3c98ec7032a065c25187e70f0e1e047f289810caa0a742bb856d0fae36242df857b07da13ba0acc0b3009205641ca845882b3000c1bc837b071a051602480610c0e051490e8c3103f6419a0a2c70100c302cc0248635184a0514081800306f601820a2c0b30092040c31a8c251b0201240598c19009202cc0818635184a29cc0818049016618d461281450f1223a40ac87e1154105660818003009202cc31a8145184a1e2447481b3036a116419780a90001051661288828167040c0ac80490166444c14e800306f6040c0a281671912309c0f88ce082cf051402480b322260a7408181670456322c4b98c288457040c02480b322260a740a2870102cf338c6208beb0d32345a0a2c00306f6059c0a241f18f0a3f6a0b3c10312fa39ea059c103016605660ac83e520da39b20acc1f10aba0cb2059c00306f602cc6a841458aba155c6a340b38166185c02440b380060dec08181451ef202cc063815912fa1b0440b87e70206059c2ae864d19bd059e08188cb197505667bc86c110421e6c1e28806828b181c02441358aba32ca076d01119a102ce001837b020601243038e451ef202cc35f88171042390c5488a77142e24ec3c3879b14f2383a059c7f317da4874489407180060dec0ac4061997e158455540498092040c001837b0c0a01840388dab19e230cc6d88c9b0d423fd479187950c821e1c74f850880e3018408183270206000c02486051ef201841db8613085e16ac31b8167052a102c1bc83150d7e20543bf8fe5103a1ed46568ceb17e2311c49389fb12523a841d49051061e05141a285d9089602cc7c5406182060edc02486130c0a10bc2d5863702ce000c14c8285052a0dec0388be100c2327c67a8c37061e08ec5b780ed053a1e141c240618206000c1bd807117c20edc02486130c0a10bc2d5863702ce0a6414282950456140409a806104770bbc1e383c31ebe385c7c5879901ba111c37e86211f2101865b4864300c108ae5f08caf19da190c45588310dfa21dc65f407180e2040c02486051ef21afc410879b085e140409a82b4844f01bc1dc4211967225f2038c1030092092c442406180c201c45884061874a2522024c22700c2040c001837b06f208ac024824d072618e44a6841903d50126220831d009228fc6788c33193614c44618d7880932f840248c9f1b5e26a46d48b6f134a33d461b85a305de0f1c354894307860a7c3ca87e70f0e15ec8fb926711d20fb411b848702021e7a024cbe104f6099c194832b0d42190c45585a3109220b441788310baa1f9c3f486fd24ce177c2ee8f910092121c108817104761d443d2432b985e2da418782ef21e23ccc3ca8787070e15446c64329992e2c9c32188ab205e3e42133c8351922099c5b2427b99da339c5f98b371892190c4558849061e20b441887870dfa3b941c24267973620ca115c06100060dec081822b0c724a8c29f86e88457089c7bc80610206000c1bc822b04ce09ec193cc9d19e6373c61a427b8206000c1138f7906f2))) (q (q (ReplayFast.packedGroup 6 0x5062b08a6e825329142b08afa82233d0420340cd8c0a0012046c70d011900163098111051e001406686bb0282183c3748bb90816056c0944141822207ec307828f082e00140ad840b019a04a600184d10d7e20843cd88151fca207437e87b5028204a40f18dc103d614dc0c98b168283079c68390fd0a6e2d6c5a9917b168904a629d8d1b044e05043218128844f15646528cc322f633520c9cb2303c6064c33088770499078e0f18c468327064c3348f8f03c60bbc591419398ea32547e88c5882b73cac1478ab702f904ee410879b04e104460888e3d022200142d58f2b051e105420d862312c61344066860f0d7e20547f284170816000c09d8253067e00cc4258e4302b6064c67b8cfb1f5e33fa0c9c5ab12c61afc40a8fe51c86056c40e86fd102e1e1c7958227045a048c86a822b03261fc46318faf18cd056e35f881d0f6a15742b0826d04ce45ec572413b89a21afc40e86fd0f6a08ec09d884b1c8624648bd864302b5044600285ab1e560a3c20a841b0c46258c268860f0d7e20743da84170816000c12181110a86092c13a856118da4a8450e4275975a2e845e6917b176d092e5e78a41254232720f3c1e719e5090e00285ab1e560a3c20a841b0c46258c26880cd0c1e1afc410879b102a3f9420b840b0006150c1138243049609b4626911519fd09b635f88151fca158455c91151515092e7fa8c58848727cc5c48c3925422a72113c2430d7e20843cd88151fca20743ee87b5044e092c12a826d04e33fd4633426d884a44544228b7f151a278c341929e84ab3fd4634424b9876092c41389f4844f090c35f881d0f6a205c3c3825504da158454a822714d509b68bd826d12c2089e184822684db18ec5c34255849609548bd81e313f24a845534255955227ec9508c4684871afc40a8fe5103a1bf412a822d126a313c88a8d0c845b090c1168267898a15847c78ad284ab31d456a8bb525422892129c26f11b909365a79115163105065a68c6717522e7465d413b8d7e207437e824d0276340459d814119fd04ee35f881d0dfa24f409d8643157109366568ca11956190c09d424b97222e2c8bd8b8e8477134435f881d0dfa08ec59e8d0f1a1a0504651423b89a21afc40e86fd048608ec69c8b47028234da11dc23b0ac236cc56a4243999633243ba8cb2847729442b08b46845b34dc88a8c5e845738dc5d24227a2f20e8411341998d1e371c281417d883610544354133803604dc48040cd8c0a00142d5828f082a3cac20d862312c6105c06686bb033200142d5828f082a3cac20d862312c6183c06684171c7a04cc4258643142d04ce26886bd103a1bf425f82e306ca198c0128362819b0334002411195de2bc455e8ad7159a131421285a6819b0db431b86050c1e0a3c20d8f2b082a188c37386d112ba16ac1118349022204cc066802d0796150c415413386da088c1a4829b017a2302097c39705f607dc5614005800a04bc6dc407397ca2dcc5e98dbf181d001609980730c7e3fcc35d860f025e1ba4147813300e618fc7f9860f0c0a0bec00283e102f9057e85e8eda80e701cc097869f0d7e20843cd8e7b251a3a3a039c13300e60e4414785ab0c6e1814002834902be044406780bd019a3d1c6e28ff11eaa0f8c0d283e1053508a65d68db3174104be097813303f716745dc41eb98fe156463441e799de3304658917b199d078e61d8c39187a45ec62240738c6e01ca075c0eb05ad06d6100842c830f18fc16b41338266061c31f8605116e183c2d5828f238e02f41a441b38c7e25720cbc4c9032d001631b85ab1fb220341368004832f34942628d52830f2d24097c6bb051e183c30286370b56057c097417da00a0a6a099c1330c6e05f408986bb0c1e14bc8a6417d851e105445487d1053a06d2099c6050c1e04cc14786370b56057a0b0ca970ac231a20afc3490222033c114800482b7198c7c88b4a82b32bfc52c8b0f1192271209dc8770e063e4449a41338c6e1aec0018399229a16ac14786bb025f13ec1894129996a3bd465941039632158452440b3a0fa430c15140718b62061a02dc69f061e492a024c6031bb5000e001805b0d66040c0248369062209dc1ae80711f86000c188836904ee38040af813b099501c6081800300b60124188836904ee38040b083df23fe47a42018d2880b7000c30480710006040c02d804906221ad413b8e01132a056c7e183bb025e033c17580b280b7016c0388d4b03f6016e2a1804900061ad4188807104ee0d7470081e70c0a1d2c92080230b6a009c00d81e2800701c402d888f0005018605a808080b7016c030852f0871016e02d80610c3207aa088c55b019e0d2202dc06102b2016c31a861502220cc48f68e44822301c4001838b00b6056409d8103026604a40888097062206cc436817d032e25ac143807100060e2c31a80130e1905f627282ad030a05f20d9c635006209bc11682ab036619c40c2829a80b7056409d810300e2000c09981290222025c1c5805b062208ec121867504561a5211dc00306220e2c4b686cf04461d2c115c6b10c35088e13782730ab5056603880030716016c82d91e90d9e090c129827102b2088a106c68f0b6e462a0fdc0611c8907c627c85611221078e29f8aae80c301841c58048818b09d42ed406180c21814030804900b709541b491e9026609541b491e918a2) (ReplayFast.packedGroup 6 0x18d418081f30dce0804216819285d70c6494b42db91c2453c280890085131b840f78391051204220b5c13702d6140a084c1091edd0b3e1d586ea85830c5c1379017248a213a15ac6b1053f1a3c349874a8533103c37b864c852b22cc7c84285968a08d45d0427b898e36746b88d2c84eb016412f4271862e12a2136c6991bb90286050813284cf18e470684db00e10956016831704de4902120c25f043a457a0f1d0f50edd050e001814283430e441f1891a832b1b9436e417782ee0dcc7744177839a074478b417381be036c713414382e63a3c0ca81a1055e050c2ae8557180605dc63041a1828615745b98b7f0342216a0bbd057102a1dfc40b878704a9050e0b99057102a1dfc40b8787032a0abc0a18177180a0954631417782ee05cc0ca824103c509561d485ff173e45f2120d057103a1bf440b87c10fce1a641e0813b035e16ec31c82411a3e103c48b84c510ee48942d084270c82206c23a862a8483211c09d8267045e093c120922508160952133c13b0c72211c17d83911c220b3c05082a908ce095619f86bb0a0614c4093809706361a540a586b883c73c846a7414382e605dc0ca82af178e2ddc82b88150efe205c3c3869917060ea41878142834315a42ae8ba2832b05cc0afce9b12d2057a0bbc4ed027505ce0fe813a82b3168c39c414393021f6c85a83448277000c03a8258820729543fd407595b201ce0f1800302b206540398075175a2b34636830902061a742978d3c8207418408e8e7280eb150c0ac807302e60684081905710421e6c40f86ff103a1bf440b87e70d3205047fa85151212278c11c8233023a418434180750b7e0954819852f0a7e317c626817707ea103422481430c8a198a03ac90920ae207c37f88170fce056422c811318be185c626860702ee0fd420680750276050c32387388207415c410879b0732116412a82671fea040a133d05710421e6c75e82ef21e22dfa0d0cb8b187636d408e854313e905ce82b88151fca205c3f3869902b22a7c53181730c722a341368aa30b7d05ce1338a62828314ec5bf4073800601ca094c11d109901ce12c8173025205042ff81a100e638f46908dbf07420a741dc86411bc501ce29f81410bfe158431c80730a5e1b0c40b88150fce3f942df867d04da2bbc35a82770c0e01c45ee8641004a2aca136cdbf07422f8a0d0c40f156214fc4b541418ac2157431c807315362a4c82b881d0dfa05040538a950d6a09dc297853f0c0e2a2c038824d152d0506207853f151504a60948969127504a60b98159073206840a086990ac20e8471c81291f0a116453641a18ac229720b9c15900e605cc0d086390ac2390c52f85ff154e1ad413b8d810a5e415c29f881d0c0e24d403886fd18160936320887683431584544417382b2158452f89691495059e14e917880e701cc53b869f02b2390c0018e3902ce14544b486bf102e20543c381730efe029c3258c7882cf056403980031c7215742b08a771c861a7c4b486bf102e20543c3877f15264ac42ff864880e709b40b38003048601cc0ac827480e7056428a869920ae093440b88150c721f9c3c38fe502e60cb42df86830ada0a741c280731b9230ea0b3c1670006068434c869f150d06862b0815904b216c435f88150efe0684543852f0a862ab456b89b70d0a2a6a0d0c969019a068435f881d0dfa05641388dc9110909c62b08159150629cc52388770c7219043168a71053a36fa0b9c777081616f40b98edd101e0c1c5e94167819a1aec0b3413b827632ea126d057102e1ddc75e8543049909b60ac826d04e209d66078cc11b9e31b2138c0cd0c2e347c303840f014e1584577426d8a86056431a86e3000609b419683b90c8209c417e819284e30564608426d82b2000c82b88170fce18d406685610da2185c30383991a3e044c3268ad3150226cc1078a9482b305641e083331581099e4b48a4e8497168c76b423b898a245c0fdc6b504ee1904837844a82b305640f1c0cd08f505660f18159019a1aec11d853f03f508ee125823b12d22d4c2b08a5a8477056429e823a84a7190c39c424b82b214f412c41fb86da0bec0fd8eff053507ee8a38e1083c7033423d824b02b214f4297860703c614fc268825303f6478a129cebd0e06094c5a685ff0205094e82b88170fce3af42b0864d14ad092e0ac853d0a5e078c29f823b176e1a7435e860703f6205a0f1c36d0dce23b417f8df704020ecc231842d09ae11aa0d0c53f1a3d05662a180cd08f6078c0ac8243220e03344b4852f0fa2092c35f8817102a1f9c3bb903f049a14fc0d08d1e849b26fc58388c9149d06862b08917004a26b45238a510d021a0c0a481a10da61442125cb1314b611dc4e34243800609620acc003220e43e45d591e30eee15e40ac423ba0ae205c49d857904b1078e30381e3071e08fa0dac1f3036905d6367817483d714d40f541e78c6e079a116c55711f108ae093850e844f000c8ab400d808a00320f5c54918a9079e0678ae680f7036c03d41e3819a079c30b81eb0006078a0fdc7e7044d07ae71f8f790d7a205c3f381fb03d5079e066853f000611ec7bc86bd102e1f9c0f38227844e15e40f54227975a2f343268ba083f73de435e8817000607ea0f5cb6b03d62d120fdc5791c7107ae3268b5283cf24ec23d8ebd04b1078e71f893b1d7a38e20c9c59b0cf5)) (q (ReplayFast.packedGroup 6 0xc03080510d6e2adc03d815b188613dc02f82e480f73cac001806100a209140ad40618c2200a41b680610c1e181409f8637062e4a241558f59048a055c03d80058afe00120abc57f0e7e3fdc002c00504f504fe030836d0c1e181431b85ab064e055c0c140618c6e16ac1b6860f02ba09c4302855a80bf3cac309800300a21814492815b18861abc13f80031e5601441b6860f0c0a017c1ad836d005218440018f2b00a2183c0ad822f09ba04fc149870d0a06045c45d83f51d6a272202fc3b10c6e16ac1b680311f82156c1a8805e8053000c2a180290a5e0142014c54305f2000c00c8027005607f4795813d211a264401486171fda10740e3402985f207f479580190006150c84680290762097c030853f012602443198019004e04f4795820c80c3030c1b6865d0c1601842c342f98a5e07fc1b6800300a2009c05f81652516194c44b427b886209ec7d9412f8c0a189444082fb04a204bc34b42dd8bae14a2165c2cb05b90b8e16d8dd685970b8c685860f05c6342c30889931a1e344c68882cb1a1a415c40a8fe5103a1bf417c8ca3065207f468442f985f2344a18ec25101990be662782cb1f260e8478682e31a160b2c68686410c86343c284829d0c1a36fc68842e3859634346898c4f05c60c5417c8d0e862b0e844a442f99a26313c171853b0c2a3442171cc4f06120b2c2dd8d131f26343449b893319460b8c68880c70d7e449c75e8817103a08bc59e836d0f0e1bf41c782cf1a1e382c1fd82fe859f2684321866307720b3c77942e3989e0c241658d0d113a08d424e8b3c8597182416542dd80062e5a165cd1305f2343c16e82af0596190449b89331a221a6477983b9097e1afc0eb881d0dfa198c17186ea85f3194416542e38742313a16ecb3d00062e5c3028d0b1a263af43048d10859718246888003172e0b2c59e860512d2342a16dc22f01990b2e31c86050c12344468f86b504ee01c2030c01900c10ad635f90570d3634aa14fd28f1711096e1968bac8493096c12480328513374c03c42739c4a38a42aa8dea84df02ec916421d843a000c12f41678d06059c2b641e7a306079c91642679ffa202a130c2230f8a113a111c49109021fd210dc79d089d080639887a90a16127c84e814e836744c413088d10cb906a6898901c832f44c44cd40ab80c601a4711405580aa153c15a80510156153c02680b905960422055c05100aa153c0d480ab032e1b1c10440ab8d6202ac1cb888b06b60d840ee8d851e7902ae30a831d015506a60288206832f1ac412a861504ea02ae14d881921e6042202ac76101560152092c1d30ccd02ae0288287050209fc10380ab072e029409240ab872e222c26e857f01560d2c768836505c60ce40cb405584ee186c358828704de014402a8693067e117c5a48137015613742bf868f04ee13ec386836504463b44367888a815715fc26e80c5143e3eca03dc4ab0cb90156028827304de0ab413b80ab09ba09fc14082870afe0154280870d06ca38a47c48f7f00f63d3202ac27304de0ab413b850311c244c486e81830cba3a04945863280a3008430980210c1e014401081b300aa1814002836d04ae17242e685cf03fa07cc197821a80a30144010405f84a2308202ac02100a207f4198802080a318442a740238bee49c2010c0230a7e0082011c02108e600843058023004201441b6817325720f4c1b68a7480a30a04011c0210c320db402a8617053608bc02883b3076211040b992b900be008c8dc81f9038203442bf848f02ee06a421882f9134e134470788b11306324a0d4ce291f123a6406d80851319017e117805e82e71a2c14f405f8736408c10281a922ca03c4722857f00be3e247d98fb51e7620a433085fa80bf0be4707831480b325a4526405580a20d5c1a8826f0766008430c836d00aa017c052805880bf0f04394827500be04dc093833f016d017e10280f10afe05cc039843080ab01441ea835706a209bc1d983b10736008402a8ff10c721ca430c836d0782185c13f857f0a4a35440b982f905c6267c7474055a0460f7402a405984fe384202ac7df04fe017c0d4833f05110146010836d00aa2594028835a80ab01540f78b4880ab008402c836d00aa0b74139834f04fe4ae445b81c120460f7202cc36d00aa4a2c1a78617044501560ed8165021e01460bc92b88043015413b802107660b6c1b6820100a20db401083d300aa1ad412a827707660b6c100829b04ce0db41d9825f0976006c02c833a80a30614040805100360cee0b2851d0a05064e7b2849f1ed5008616d836d03e6015435a82770042194a02ac2db00aa064c30d42db8a9e01562a080548513045405b405586da1b8414482db056a2d247f881f9009a0e441b6863900aa0f4c14d404d8102069402642db85121ac430486e106a20a1c13f828108be2d247f8836d072207e435882550c2a0f0431c84dd206a15fc16d870d06ca05ce7c4817306750a261b6828916910cee7c48f7f0ebe3d3219cc2e3098a0d8a19bc63f0b5e09242e8433584a2056a166c86305990bae35b82ea86670a4c2e843318c2207c2197c13d004600b4193432b8c6e314a194ceeb0b1a259a193c223187e156a0ccc5c703310c76358853304aa0ad4099c25f0ff6387202ac6b10a66095412f805502650c564588aec8627157c8ac4001800225dc15b8ec08327) (ReplayFast.packedGroup 6 0x3d942498069059203fc7a182c5058e02e205ec09d005a3d94034800702da02c41028207039607640ef83c11e5a3dac04380bd0ea6463c15786eb1eb902f6058816d013a0814052c1db1dee001c701804182de010204ec02d1eca124c00384b9038206ec75c8f2d013a380c6f2816f00723bdc05280bd03a23dac28f857e817b380c043928681733d744628f5a814b001c0dd8f2d03823ae404e8e030b2a3dac0e88039005a12e46f280871eca03742498666813b001c0b6804f88e60382016c00702da00b422e80e0805b001c0168041814a3ae2016ce03005a3d8c0b6816f1dee076c291845b03c23cb42249015230e0b2c7b384b31ed6155468e856b04c100b6003816d014a3ae40b78ef703b6148c0f1845302d205cc80d90e8800f02c40b680411ec6001c77b81a501c5001e02780411ec63a0c06c84b902da076c05e817902d205940f08eb9067a00b40138f2d007e05140d880071eca01a48028de501e20b2c04e854f0b2a3dac0e8810906b23d8407780b882134234896409d83b605a40848541013903c602084671ec5001e05e81791d723a0c0b681e11e5a06c40ed816501ea01047b1845322fe40547b580071ecd02f62918e8303b605b405e804f02c6009c0a280d91eca01a40ed816d05a23ae401f925b1e5a06c40b180f5005a03c47b081cf10a23d6c077c2d901dd03c60ed8163004e0f4c095842a817b3a0c0208f63009e02f407881af1d7200fc28280d9010a12e40b680b1034a380c03185230a32147c7b28de51ed6064c73b8f6701260fe40ab815b1ec204fc0eb805d0f721c9c909415b8a5e02720abc1af1d063ae401f86b705b249148d38f6103ae03ba078ceb905d60cf40ed816d0162080c1e083d31ec217d40d583171e5a06c484a8f5b24be18e428340bd808209c2027c0411ec640140208f630536173c02e8e03009e3a0c0b680b108ce140475c816f1dee076c05e8f65092603c42418157083903c601b920d0e0e1c4c06c809b10be06bc2c58204817b0fdc0f1852309f603c2027c4b902da02c422081a51c0637941fb84fb0a023ae40b78ef703c6148c07840419d0603640b680b10912013c220844308923d94701829301020a5c7a1801f1eba0adc02084230e323db43b982f6809f3a0c2448043009e056c05e815d01263d9c1f5841082bb380c2448043028a066c42f87070e26157c41c40bd809e380c74187a70179056e0278e031eba3a0c0ae84890e2a1ef43e38745099e0acc7b68f5b0c5249747b340f1a03610ea027ce8301e2007c027815b1e85067e0c18ef682b712240218473052e3d7402087150e361e8c3e584cf1eda108c0b88f6481e305b40784145892e12547b688671ed5049605881a51ec6078428287cf08e60a4c14b8f6501c23d0c7ae8e83056e21c200dc01b236503c605891b280c301847b340b981723d6a077c085055a0abc85640d387d237e421440bd8e1e1dba05cc383010e15c41c18087033e0ebc84c8574816302c405e80b901760f740778e831eba04940698715017202ec05e83dd1d0603a470180f11ed246dc4d88f631d023d9a069c1f51d7202e405d80bd07ba3a0c0748e0301a63dac058814521721c243bd816f1dee04340c181e30a0a3d940e3854d02b507d60698f6b23723cb40e880b9017602f41ee8e83010a03a4701803701e23da40698f6b092a051470441e3821a148c0c1415b84f63d9a069c0d3218d055e1fc8f66824b0abc15b82b31e863d6c10f82ac81a703a428280d31ec603c47b48e030a363d9401e84ac81a703c47b480d3092616a47b240d38a0a02c40788f6901a6146c28f8f651dee04940748e031086407c2ca871d1e5a1fe40fa81f91f4d049607480e39c0605bc0ab40d39ec2038c74180e91c0600dc042814501a6147c0928ef6816303a40718e8302b63d9470180b101e23da4249814501a6078c3b742ab8a0a1e420f1c0370e0e1c3c38987cb0136157c26640b18162038c74180f11ed2120c7b38489123a3d8a0adc0b1017a146c22d84e7240102c605e815b038e3d9422d81e3016210f46d0901a83c7116c29085170ffd071e05c80bb017a3dac1ee8e8305563d9c0e382ab1ece02e405d80bd01e23da41ee8e83010a03a4701806301de3d7424a814503c60acc7ad86291eda198446d87fd0ade458c3e441e3817202ec05e83dd1d0603a4701814503c61d12155c0f11ed202e405d80bd07ba3a0c0748e03092a0fc40788f690906051423c815d0f79056e7b580e31d0603a413d815b1ecd09ee0748e03006e03c47b48495028a217c0e3c0f11ed202f424481c684e314047b141c79d023d8a01dce0300763d0a0aec7090edd056e701803701e23da424a8de9028b056c07880bd02ba17ac074814482bb056c05e815d038e3d8c8ce91cb0ba6148c77b827101de3d72138c27101c63a0a138c0f11ed23db43308f6b092e034c04292491355071e0788f69089203a4701415d81e23da40ad8441017a16a428d8f63086e112400f92091c05056e07880e91bc9055e2808eb8828b380c7b48de5089246747b141159242139443e913d022904fe3118824813f1b2c1cb809f1be502566c685591aad01ee4aa8ba080c30fac24284af20b2026a000c0950002051202fc01d127d0016002833500bd001602f860f0c261814128861100520db426e800480bf184c31b85ab1e56)))) (q (q (q (ReplayFast.packedGroup 6 0x4477b8f650a0a142c7b581df0b2a00f49368de4807b002c75c8039001e3d9c7b283f10932001c8068f6901ba07a403c401180163ae477b80f7001e3d9c7b28499000e014c7b4803d1ec6121474190131c0622b40088f6b03be165c023850524d9011e023918900c71ebc3d9901f0e1e23c4928403d9dee014c7b48f6500ca3a0c01e806280fb165c8f8403d81aa002c75c80f7001e3d9c24c808b000e02c4230859b23e200f47b581d50f59019677b80531ed247240e284610b360292029c00f1ece120c2408e831ec6015c3918f2d00a60374031d0051c05014e25c800b1d72003c7b38f65093201a40458007200a380c6f2803900f202e4382400f80a63da403e800f1eca116c80a400f800e003c7b180651c0637b438480dd00c601f40568ef7006e3cb404380d103a2039a068c493217502b6249807d00fe001c0078f6300ca380c6f687050e621c2406e8063029e3dac2ca82e11e5a021c0e690ba80ff002c75c80f501ee067a025c0b10096002c75c8f63008e001c84b8723035e46ac796407d801e3d8c003807d0e0a37b47018065831e019203ec505001e3d8c3d487310f223d9428d80771ed50196032804f1d050196007800b01fa002c0078eb900ca3cb40d8809d015a01062cd818f08de01042a74065810a002c75c8007006e3bdc07b807f1ed6075403292b71eca064c28587ad01aa035c70182971eb9019601b8ef700fe3dac0ea800b1d7203dc0328085001e3d8c02380071ed2036406884951eca4054220845d20ea01f2068c443092600460a7850b0e761ecc8c4400f80163ae4003800f1d0600440688f651fee3da404e80d903623cb48028e031bca0a2438280371dee0804073c07f1ed500de0858182801f002c75c8007016200dc02b9097035e40147018039001e11042308f6901ba01e438390850a8e048407b80f91dee0784796400f80ae02c484b914f0e2e2ee40078f69094a166426f400f8162453c02b909707f21c5c2dd800b1d7240147018039035e00dc0688f65055e024c003844701ba01e438390850e9a048407a800f049208f47a140e395d601e2069c4d70b2102767b480d900163ae401f800701c6380c04e8f672222485a04ec0e31c06034c7b4800b1d7200fc003801101a2379404e40e3a00a034e7b4800b1d7200fc0038f63102620e4701871521721cb4090800b1d7203dc07c8ef71e5a06043e781e105563d9204ec48b013903462299014817b0fdc2a784fb0f6e1a5203bc00b1d72001c28285231d663bda01bc0070a5e14c438b85350c1e039c01b401188ce3fec0088f69094a1642008c0b1002202f470140118a0a0fe47b280d101b2001c0058eb9007e01e424987050f5210a400880d31dee147c7b58069010a024c058817f01c612c403b80ee81c73d94249800700163ae401f80d900f21c1403480851eda038c077c0991ec1038e003800b1d7200fc06c80790e1e1f2c384815b1eba134c420856f1419034e0038843203e053c26a8f6a81a312e40588de5017b14d40d240ad80163ae479681b11c06001c7b188131ed2014e252846d0b2100f6058917323e2098a01dcded2212088a005c271001600ec05680bd0162002c01e8e0300a612542488f6b15c63d9a05ec0b1001600f47018f65017a3da4249805304e102f62cd800a815b14fc0054053815a002c2c5800700a637b488487f4815b02b40e08e82815b02b413840b9839a1ee2056c00b035e001c058803d1c06204c01d403d8a7e00f204ec77b01aa465a03ece03000e01f2030c4b701a1014e058848922923a0a01ec18b254d00de0628f688017014c01b8f69013a00dc7b485011ec6002c00380610a6a062c701803d1bda1c1c3d0817108223d941f590151ecd018601b8f690a023d8c0058007016228149538e03007a37b438287070e621e840b884111eca00441f58f67202a2b8c50685050a463dac2b781511ded002e058844308923d940058e0280a7014c2808f63006e3da400385470a62121c50740538a023d8c01b8f69000e1414029844108b63d941f4809d08e6380c01e80611bd9027628084871ec5014e2808f63006e3da400380b100a63d9400590151c063d9c224803d1bda12041f5806080a714047b180371ed2110c0c4805280c340943834053800e02c4500854f018a122474180532292195c84f4037800e02c4280803722e647c47b58471115a0d9429a8376806f151c298802d800e15fc50f8f6a800f00b4741809d1c06001c7b4816d0162166c01b82052282076c7b58ef700c2110422b84611eca064c7b1850b01a50186058816d000e3da42cd80371fd6081201bc1af000e3da42cd80ad0372070c79685011ec645bc236802d1d060274701803701aa001c7b480b12006138c7b584a500c102b60038f69013a380c75c816f1dee1e3c1c8809d1c063ae40b78ef703b600b40d681c88153000c0288168813b001c7b4816d08ca11bc238859b031a01062cd861509b900b6020802d038a001c7b4809d014b45bc26e409d800e11b47b44041800e00ee2cd8f68805b001c7b4816d016244e48a38e0303b6010477b4007813a001c054816d0162027405e80a5040602e405686e70782001c8a3802d1eca0abc07f82c9058e3d7417a803a814b02740039147014902e604e8007015202c40b68007013a02f40f991471c06037437383c1005a) (ReplayFast.packedGroup 6 0x44c2788503039221541618630811f017418c831709e2023c01980b703ca44d41fb8502816f361402ec1210a6202dc4b184f10a06017406e41218a6202dc4b185b70b56048420e80fc824302dc4b184f10a06044c31c85330a62015c09082d6816f258c2db85b900061adc09580b70a6214cc090c2fd054102de08984f11236048c05b8137024104ae09381258a5e2d22090c63912360d543908353027903fe07f8e9a80c3077c030406780ce1ee208ac5b10bd63fec315410d8d6a01c2084c291051d03fe872927a81e315e43ca853681df011c2a0927a808f03bc4f289f113ce15cc4f789f101e2011c4f681090c8627ac2d8864101de279427486b507e6107c6f740f193de03fc4f480f1102a3f9407789e513e2273c0a189df0e9e15cc4f3410b80060e02084c9ef01e227c440a8fe501de279477a89e681ff184c058804713da03c440e86fd13c627c43ba860513d5011e307927b0c6a1b8c4f489ef008e26ec951804113de3fcc03a404792d2011a078c9f120ae27ba077c52f24f503461b880030a66151402a40a9815222aa058c0d111ea02c430780c8816303bc05889bd01e227cc0728041141a3af450540b181e227cc0728041141a034447a80ef1416050c82b89e1102e449c3c3822f016103c607880ef141503d630a88f481e3283429d89e081a3011c0688a0b01e20324506905710421e6c40e86fd1d7a26f431c8dff10ae214c28a822f13c23fd44f982cf06da308413b8a0681e3034450582db01a2282c6ea90e513c1034630880d10dc2014c4de89e101ca010418480c90bfa0bb2068c9f301a228341d280030082215c429861101923adc3048a071f8a168c416882f0e822b4403440d193e603444de82ef000601044f08a0d137a27cc471823501a903464e9800300822164068837101e2044c2a0805481e318e46e1903881df150481c40e7872e0282071c1cd125503762d5820c81b716c40f640138c6a004a06bc3a102cd035606480b901a3184447f8005019a0944302860f11ea0ad440b8777017a317461c8b1705de01943028c56817b0b6c87240b981922ffc05c8bfd019a08bc8938bd081732fdc2ae854117f102c637282ff053a45f41cd80ad86da37da054c5a30c8620b441788310fce1fa437e9267108a110c331409d8d52190c1d2829480ff1afc40b881d0ed21bf4037cfd500de3e4203ec0cf08fd01e61cb814c80ef1a7435e881d0fba1ed440b87e70b4610947e885c30bc246942264069a4ce1f9c40187e51fca190c455826912ce3f143f7866480cb190c77940638a8a14fc6a84053871e01b2027c22f00e5012e50789f513aa3aa450e4047800601064e589cc807b075c1d6403b907a3f3c0d14039a1ee2efa01bc57319a500b634d8bfb0bbd006e018801f04bd004622a90e8801f151c0f5400b8226061a003c00708b60042003c01b1c0600440078f670116002c75c8007016200b47b180370a0a00ec7b5849b007211247b48523094e166c77b84e301ee075433c87ad01b63d7201cc03b1ed600dc0058eb90036380c01c8011000e10fc03b403b806e146c0084037802200dc21b8401005a002c2814037805a3d8c00d8e030022003c7b38007094e12cc7b48f6b089237b401d82cb0e0a159c10d402d80220fdc0168505086e43a401b81e302fe24bc0b9901a806f00442598f6b0036380c28284511ed20374247800b1d7200e40078f670116001c77b81d521fd00b60058eb90036380c01c8011000e00b47b480dd006e16a47b5908900ed00de01b801121d217bc2f28609017900de2c5801b1c0600b47b480dd001e3d9c008803709663dac020865f008e00f4804926f00ed011e0168f69001e3d9c00882830082120c7418057043101060168f69000e14bc165803d0a861314512403d800e150c507403780220fdc2978436805b0044058859b22e5006e00d801100163ae4058845d031e0384741809d035e06c479681d9034e013200dc00b200a03f40204011803600440ed817f0162166c7ce859b22de149200dc01b1eca003c7b3800b1d72001c7b480370a9a1ecc387802d1c0600e4395402d805a06bc04e8e83006e003c7b3801b1eca15343d59085200a012a01bc02d035e027474181c5037611046f286f9241100b600d80111eca003c7b3800b1d72001c01b8f69005a401c7018de500720374071402d806e3da4008800b1d72162c016817b228e3a0c04e81b1024a3cb2016c0371ed2003c7b38f650932380c6f2802c806f166c00881db016205fc102402d801e3d9c0058eb9000e00e406e803b00f23d8c38787cb099a120c3928e828037006c282801103b6002c058818302fe009c087810d0152045200dc5050022003c7b3800b1d72001c0d7801b1c0600e40bf807f006e3cb401685950b363dac7b48de503a2155406e858e8037141400881db016205ec00d816480233d940588ef7007a0044282850b1ed6063c8a081af009e3a0c020809c802300440078f671eca0fc424c8053001e3d9c7b28ef700220fc424c803d00163ae407b80690116001c0a9871d1c820cf47968f6105263d0c02284790f7a1bc410990e31eb500f677b8f65001e3d9c0058eb9000e380c01c803d008e018c2a6404780163ae40088ef701ee003c7b38f6507e2126400384411bca011c7b5814f00a71ccc3dd8478808f02c403e403d9c06)) (q (ReplayFast.packedGroup 6 0x1e1c04488bf1302229a019c059000600ca02cc8170ed2022404282bb045e1e1c2fc801f0286033448a4033803e050c40b8769010a022446f8c71019a007a004c01f0096016400480290025002640b804b00b21e1c02d88170f0e00242fc910724f5002640b87e700b2002488385808043017401040098106021c045808506d60d9c188853d0012091c11791f70b8222442d086b50d2a00cc79b8e95037e0412019c6b5020e1014019405b8b76021c0428089114e17e444d836b06ce14f4004821d1d0e3cc44cc81bf20e5016640b80050f0e000c35388de8097016440b87870006012a02cc6c3003d012e46685f9120900be2858432803f007c2a0897b0ab2256a00fc6ed12e215644a5401d91da00ba00dc01d0aba006c35d8143009604ec00f8397250600c4751840b014e18e478f927b0d7e205c41087e70f0e1e6c2e2822f00b2337c5748c2280b300742dd801b0d76050c025813b003e0e5c94180311d46295447080c71e3e1afc40b87e7122e16840a580b70d29012e00e80130286006c02c8b3116122d0434f840f0d7e029c40b88150f0e1dfc02540598aba00760098143003a2c1c5968dcf1631007600d85bb0d76031c09d80e702761aec00d81430b76007c1cb928300623a8c205805914aa238431c8855012e18ac3188641053a016c77181591982007463389731811007609d820902861aec00e405b9966317c4b98c00806313d4279803101ce00ca02cc0a70026050c00f8f1f0d7e20543bf88170f0e301465b804b8c9649ea00dc04b0286006c2a380590aba2fac93d89f7041e338a02cc143003614c47a288151fca012c65b8be518761f4c660404b828614c400d81351989006e298804b076a006c2ae804b0a6204ec0a180130d762d5c31c8ff30a8e042c4c28e9b0bfe00746b7404b8036004c93d855d0096016402d85471381016e09d81430d7618e47f985470216261474d85ff003a28c202cc149248d012e09d814300261aec58485470c723fcc08589851d3617fc611801d8c0e1ba200dc5310036168c83388170eee00740258bd300062dfc70d84671db9012e83388150efe205c2d1869b027606bc009804b000617fc5b9404b8f0e0e747ed883b256215ec02d82a309d21d1c071401b8a62006c00ecc011b9e317a00dc0130d3a1afc40b88150f0e1dfc00d8b070c962c6200dc6bb028604ec03c869d0d7e20547f285310286181c6338c091a9a151c461804a8027000c02c80031d7a3a6a000c301000200a40098ebf0c6a1b940da867a8027000430b80d28003000427686ac800313b430a8001000a185c372805312de1adc27882c1026601ca000c16d060213b430a86170c1e024c30386e500a6000405d801300be09d47254013800205b430a86170c1e0c0404986070dca014c050850301760242000c16d0c2a13b430b860f0602024c30386e500a6004c05080ab1d7e18d41e0865f0a9e006c28181bd204637648a0868710fa44f47688177051a023c29692910d12030400e8001245a09043ae8ff709b20d2c04c90cc800318d414d8fd90c5a1d74000866f0dd60d2a060c8691c9502860b68898812703a444c804c812329540818e4a811f3b14784816f1c29018614d82250b05006e3078617018e01841e681dd0c0e0c04289916f0c7a006c173829a8037006c13a81030442087c961870c80c3181c30b860f0602382c15e839100be09d414d8279019e0ba42c88174805f024404980c1018636ea00fc125001714c402e811309e214d4005802f0a5e140c0e4801f0d66023c44991ef0a5a01841fb80a0811f14c4072801f0d66002c089802f09e2140c0b5805d0c0a236200fc00b022600bc0e4853109e205ac281852f0a6618e403680dd011e01843748717003d023e29881130c7201b429a805d07b60f844328531005e002c08981c900da0f8431c84f10a0605ac06e805d058618c40978716805f017401780db076d00be28081130a62002c278816b0272049c299805d011e065417d81c1108e00bc02e84f10d66132c18d8f41248a0b3206dc19500161404089853109e205ac09c81270a66017431c806d01b6068409180c701fa048401740fd8a6214040ca8639022601b40d0818507ae03f2091c139024e14cc2788113001605ac298805d066e00cc18d906b005d048602e811309e21acc723831b043e2b1207ec6390a5e14cc29884dd0e1a0454017408f8a0214bc08985310a6a061409c81170a660174085806d0dd2183c063808f17c21fcc303894521be168c40b87e7122e096c196884d18d9023e7cb8e1f089219dc7cd402f8322186a005c00b024e477200fc66d0c55002e005802f23b9002e298801f09e2140c17d80e7083a09440dd800a80c314cc29780611771007e29984f10a0614bc298811300da1ba4307808f003e0fe4075c66d0431023e27885030a62023c20e4031806218e42dc82a9013d02de001831a81431e2c28140618c1e1ba202ec05d0a5e000c0308117060a14cc6a886c3102e1ddc1918e9a80c301840478124813f18b44528630811f044c05040618a5e017418c83170d2218e408984f1011e0b54019853101fa21541fb862b0c6214d415380b7024a3fcc04f8901057e03ac090806107c20d3414d4121a3de44d479e40eb86320b7c89a8782816f03840758080811f017418b83190a5e1a440478b490c72) (ReplayFast.packedGroup 6 0x2042002c05d000900c60018050800b001430480a3007e00c401e800500a62c5c03585410af901ae13e831503fa2caa029c053041225aa029c0050dc21b7c473831511c900f6035805311ea00f400280d50bfa08d4182830917a21ac41b880f280d7000c88040678a823a6a02cc2ef1df900f6035803d0192168c00186a1000a01ec47a86430fda233c0338b7d0a6648dc4248147061e0164165882d046e08c4407810109d61f9c9338487016d01ee00180050a9202c400087ed171101ae002809d01e901762a0800480a71854002403d8c220012018c0f5000b23fc00280c90062000c01e80131172145411780530dd201cc104827c80a7410468f836d019223d400186c3102e22e428a822f0466004c3c38777067a00b403988e7014606bc8138277000e02cc135917d23ae1d541d580f90e86067418987cc807b23fc0028d1f005200f401fcd050ab2016a01ec8ff007a32842ac8ca4807b14ec10a4031800a23fc68f800511fe00fc018803d00a623fc36188151fca01ac2be805d059601ec5458ab50a522a7203dc55f24f614ac653406b80d623fa029c031156500f6372805311fe001401f80290afa00c601888ff000a181c035803f0106000c064803d11fd00c647f80050192181c01f8003006200f657c8b430bfe00f2018c12d00060e5c16980310a06238431a8ff31202039c38b80ea80d703240358543016100fe361881700060324009857900d6150c020400591fe000c03d80b9000a183c47a40058d86207437e88170ed200fc066822f00de001205cc07b067a16ec06a88ff00060c7457c4005800a2e2203dc60f000623fc47a810301720414066822f0d3e1b041e0881710421ddc3cd8df100f63c9a082c8ff000602e4066822f04a2375c57c40b98b7602e2081c8ff000616ec05c8103102e1ddc08280cd045e37c445c41058b7602e4066822f1be22e245ca832b14c1040e47f80030b763f8405c40fd83aa142c04240e384ae033206fc97314f241fa06ec2591bae21ea06dc6370665034e36188170eee013c87240c780062f1205cc0b916e1030619290e5152a04744f540af9a6e15646b24093874a42c2032c541157635ba000c37f000100b632185a3067a1b0c01689a100ca383c1dc881d24e21f7437e8757108a3bac24980df0125026e1148b92807f005c066403d962e000c62d80c918ba3af45be4017845e03043b5880500de3cac4b4865f055e005c14e82b905760bc404d84b9007a310c06381e6807b001411780c1105e2adc13686bf102e1ddc19083250d060c2c0db803f0079026e0028f2b045e0304402865f0cc61904302873f0136184c621847d018e09bc270409b8182201455b826d0d7e205c3bb90e5188a3bac625403d800a2adc13686bf103a1f7419e86610916026c38a87110eae09942ef860519de248c0578099097d005e11780c10ed6201403780051e5625a419e850923061904332866305e212e40638c43156e09b435f88170eee0c84192830b007a0aec24581b7007e026c38a875704ca173c00b403d845e03043b5880500de25a48c185090c82198c25c80c70079005e30980d508460a4c13f8016818f0cf41ff83f90c260a44149870d01a900f60028257048a16ac795822f018220bc19e8c43156e09b435f8817103a1ddc3ee90e506421a0c18582a50ec61d943ab878d20fa177c06380af007a12fa063c87519dd030681e867e80cf2e841d48b7c8013002403340b780121e7a006c0090019026600480988157002495d40a180121d6a04bc009211d024e004883e81230024379408f80121bba045c0090e3d0056004801481130024378408780122022042c009219d01ae04380850dc6000c03582850dba31740948abc80d718d48f68085010e08d401480890dc601cc104806b0a762caa043c607056a20547f2802900062e2429782cb17322e844ac8b7c810b145400180870c0e0212044c607045e000c0428515010f000c5d08af9220e2e2414f897c810b25a4443408380ba153a01bc03719d101de0018e9a80d32b6c2b08d4080bf14fc00d405b80b6347429f806880b7016c6ca854900ed016e02d8d9300be181c6c7405f80b6364c36188170fce183c6c5864d1a91016e03b805f067a000c5e180830c0a362c02d840f1a91020e6c7800317861b0c410879b0106336c29b8b61063a362c2ff8c8280bf000c5e186bb00ee307c02f8dd705b6362a041c07703fe3a3a03bc06900ee365400183cf0d82205c3bb8bc30106362c066822f21ca320a041c00900062f0c51680830232047c03b8d95079e1b0440b87e712fe352428a864d081e10341198d8f0de2181c3fb8d93098a00942d384a10c9d020e03b8d9500060f3c36088170fce2f0c4a89061045e1a0c0668d8b122e352203cc4dd1e2901de2a080699d0a361a02fcd950a86006a02dc009088205b44bf8c1f0a9236544b48b6100ba35ac3df80771fc6363c40b881d0fce1bf431c92250b7e103411982390c0e0dbc13b86831b26043400390610c8209ac33180250eaa1d6426486ef0236158a010c00300410166352886e80970024034401f8c5a1cbc7a84009803e0024019c8170d85002601987870012021c0448003118e0e2447540338f0e17e448485591219002600f86c300960024019801f0286016488389870aba253a02cc01f063a00ce019889f102e))) (q (q (ReplayFast.packedGroup 6 0x49c149822b0c0a09fc62188fd0e1a1b0c25c8817103a04443bb86fd003e0c9432086630071012602483be807b033401b403b8c1e00de01b801b0a86016401e803b1b9214ec5e940598ab2000201ec03b000200f436188150efe156453e8c0e807b00dc297801a8077000c01d80370002006c09d803d00a31674104403d803614bc79f86bd102e1ddc2ac8be5171637d45964037807600f4403803b007a1fcc01b852f198d00de67480371051011671a8226807b000c0288059179600f46eb8997102e208402287870f36037c64940599b920146001805118562c2c5bc8b9d17b5014602c805114fd016600587d100b2476a02dc573000101663f9803b82860004450803b007e050c82b80590002205481f852f0ab234d439b8a1480b3050c603403f8286321201ed0571ddd00ee0fb803b028601cc1178dd714fd00ee07281431339005e2ab8001807a005c299806900b201c40b68063002e00fc01d806701ca001402d8c171ac2052403284c50002360a032c071007e005c03180e506fe000403c405b80b600fc2bf807100ce018c0728005002e130c03280750ad60dfc00084dd1f6501d600b86111ac501960338063000a130c02d8071002e039420780750c12000403282691acd01d60338063000a005c02d803f0afe01642b5829900ea182460d407580d20164038816d002e00ec75d4071802e15240384067802e1504033406f8e1a0012033c0170a66152402c8c0318c234fc5088d310cd6016a02cc0170c12016401f8a1680b3005c01e86150c2201a402c897903ee07f40684059802e14cc01e80170c221b840318003000a016c02c8baf18de358c18480a90bfa0e6c0568b5480b3016c00b861100c6001476980590a8204c41be4059802e00f4308807500d100f601e807b1986005c30a8cd700b2335403180050a823344769805a80b3182400b403d800600f40338016807b00f42a48016807b0164037805b046a1de403e803d18fd01f602c80f100dd016603e8069001600fc1e08f4f00b2005c068807f1e0a01fc02d856b11ee424203fc03f00e20f046b0807f182e03b41838ec30d5501fe00b803f07823d3c02c80d080fb00fc02d8b5d00f62d5416e8b1c80f714cc00b40719422005c2ae8541145101be01f80591909018e2a2801680b3184400b403f8a82005a01ec615002f016c01f8063002e016401e80690c6a01bc5978ebd002630945c6406f807a018c03880170c6a00f4034803f1d7a004c612853b170100fe01f860f002d018e00b8069072e1164031803d00db14ec93d4063802e01a41cb805908b239ea00bc01700b2335c01e86c318fe14ac02d401780d2016401e801700c625a40378b2f072e01b42ce8e7a80df00f400b806312d2016c03780718a762c72037c017007a016c82b881d0dfa01a431c853b00de00b46308c7d04ee1ad4005860b000a0934038406f807a016c82b853b1042024c5eb4063807a016c82b88210f36205c3c38063000601640348b8d00de0e5c31c807b16ea2ba45c0407b802e016c0378639000601645c6803d005a2e045de83a10b6209dc35a81151fd101be02c8003171a00f482b88210f362bf417790f11701005e02d8017007f000c5dd805919a600f463d83a1007e36fa031c22f00c600f400b85150d86205c3bb90e518f5018e117805b00062e8c00b8bbb007a1a64912840f000a14fc74d40178006016401e831d00c6335c5c68b2f00de08bc00b8dd717d1018e01e80cd007a018c36188170eee000c5df822f21ca31fa031c06f045e00f4031805b0d3201fc01e831d224e2c72037c0cd0079018e18e800315fa1b0c40b881d0ed21bf416d806e80bb16ac31b809f0c1e48b403e81e680b3016402e806900c601d60fe8d7e80c70164755805d80d207f401e801300ba41245ae405d80d2017401e814300b2008202ec03d0006016c03481fd11ae243c0099127115e08bc44a402183ee008202cc03d00b6000c02c80cd045e49ec8938e9a80b307f40344053881e01aa01ecd5100ba014c60e8c8100b601a403a800b1ad2000c5e083091aa200f43c0879703fa3fd466c405380b601d4031800500d2002c03d87d900a6020c04a405380d2002c6b483971aa201646c4824b00a5020e640807500d2002c031807b1fca35a43518d510d6a09dc31c802900e2234c66c407b800a351c02c8d890fca200432680950c0e09dc6c884c50cc6190431c810c80eb01d40358d5080eb351c02c8d89081e000c5e08b5f046a143464040599902181404a860f1b2201646a8910719b20c5402d40599902016c0348d51065633645af860f1b22351c03a84c5000a180c04a86430d42016203acb5f0c1e36440348d5106563364177805b1902099c7ee406980f601a403a8543135d01d62b0806900f6150c508406980f601a4035c53f000901a604181f100d2090c08e807b0b160f44027895080d301a40418ae100062994302807515b501a6041809d159e2b8456e8069067a109403d858b07a21b0440b87770fce000c532806b15b6168c48b885d042e099437a875480d701a40018a650c1e2b7c0668251002e294a034c00314ca01ac034409d8a5e01ea041c54100f723ec1af406b85c629ea034c13b00d101762a18a2a80a711646c84051800604ec039822f1bae29a201fc6991b6a449c37d8045056241fa01ec6a30752) (ReplayFast.packedGroup 6 0x6e00585010a8a011c3048011006e02941a54015802a289c51a40158ae615a451040138c12002a007c6150017002c00980008017002c00780590029003e000800f008e156400d83a100a1003e02c800e80a31a8c2eb805b0db100762bf8fb28017002c00e403f837200fc000404f9bf63bc40b78eb0806f00dc7268ecc809b1c5c02b81bb000210742bf83f7007e09cc01b8fad1e6a15547d440478a66011a024cfa31c4e00e47d540478a5e007201fc03f1f61004e2ac8012801707f42a0800a807f3ecc2aa8f38807b230c64c40058842001201dc443000900e62228004806f111c002403388920012016c4c9000900a62128004804b127c07e4021894e46a200fc4730099002e00581f0803b002c6a8401b801634ea00ac00b197d004e0058d5e801f31ac005c047005a002c039800f045e1b0c40b8777000614bc29f85430c0a001400e8013017a007c0608325064204743418a8f04a62a6a009c6c3102a3f9400580290006008401c400f8092002e3618013001614bc00d400b8026002c00a800f000a03347958ab70b56183c0be81e71886042406d852f07fe187a009c015000a00cc009802d063a03342d586370c0a00ec1df810901b623f2009c013072e00dc01e802500b23552012c0150c0e00141cb86c3102a40fc0278025007e00a4009853b19c90096014800300262ecc0128b58809f0054303800500261b0c40a903f18e6323401fcd99000100f600a804f007e000201bc0330a860e5c3678015000a03342d5860f0c0a038c122855b077e02ec06784e101020d24084870c8067005436186bb00661b3c1cb801b019a3cac2d5860f0c0a038c122855b067e033c1a48ea2806700cc01486bb0c1e18dc8a6401b902a3f9440b8787002638ec01b8b3f003600f2027c6c3103a1bf400280290026369c6aa8b671b6633a2023c60f005900fe00980030ab22e9c0148cb90d8620547f288170f0e006c632403d8052004c40340378026031a00ac0290d8620547f288170f0e184c00980030a7e2cfc00a8cdd1d36006c71d401580520052016c00100521b0c40a8fe5102e1e1c00980030ab232e46328ba700363552014c029005a00ce0098c84805b00a436188170eee000c066822f01fd00a6014800f0a7e003c309803e804b004c6638b9d18e500860108bc90ac229bc52f911514b900865d48bad16fe44545c5401f8d86205c3bb90e502c1007635d804721ca010200ac0130aba38ec59f853b1971004e02c801f0026005431c801d028616ec010401f80e608bc28a8003002a004c8838e38802b04ec00a865f0026082435d86e900a2004a00ac0150026007c1cb80250c7a06548f68e7a804b004c00f80150b76255c65e80210285007e0018a9101a6096200ac01f002a31b200fc015003e357430385ff1ab1007e00a80031759005682b88210f363fd482b8817002631a493d823f06860e4c0398a8d16fe08bc2a19191023a03ba009c0130286000c014815e80270054009803312d200da00dc7f1007a22d200ac01524e600545968033002a000c57b8b1500361b0c40b881d0f6a1f9c59a85ff0a5e014c29f8b3304da16fc002805d0049006e00a85bb00362c142c5801e802b00cc02780370d8620843cd8033005a2db481980330d86205c410879b005a2ca4032804f0eee409c02f87e700c6145411c8233117a2db4044881d0dfa025c03380150cc612f45a9401582761b0c40b87771652409c02f88bd0a2a08e411987e700c600543b3809121321e1c0d784a30942481c8eb819d0aa60fcc2978b5a80cf1994055866880cb0e7c1e24063881a01aa02fc1190a86271a016c6c310421e6c1e486bb0066013c10886c3102e1ddc40a8fe50a2a14ec1198b25114600b459182770d3208e43f3833d05e6018c83286d5074e1914043808b0c16001c002836f081a011c04b805f1c91018e36188210f360f1401986bb009e162c10886c3102e1ddc28a853b164a0bcc0168b2304ee228c34c82330472207437e87e7067a0e9c3698663013212543e180870116001c1b7804700be0c8c341830d0b7e023c243840d0999017e451823304720c7c08c808f0a5e169412e8b1a809f01b45b14033827600cc00992790066004c03186c300ca01da019c53f000a18d461286c300661f9c027857900be019458c864d0c0e2c8a032c52b0bfe181c5b5405f80be25a458a86070bfe2cca031c01324e5017e001804f8c0e018c0278b8b00be2e3a031cbad179a017e02980a6809f050429f8005081e1b0c0538de7102e20545c286350f0e3f9406b403780061b0c40e86fd007200dc580853f013500de01b86c3102e00e440e86fd0f6a1f9c34c802d0a7e0014027853b17162e3c01280530475017626281fa809f2bd45bd8db316fd012600186c3102e1ddc02780fe806f16ec29f8036807b1544000401f867a00dc02f833d006e14fc66e400f8006003c01e822f01b9003e01e80371e56007c096927d009232a40074049806e173c01e401f806e00f42e7801e8077105402e401f807600dc00f832b09ba16ac01e80030d7600140c682910091007e01b85ab007a00ec00186bb000a042c00f84dd0b9e0634024c12705261c3402490c9043e0c6a00fc037007a173c01b803d048a00dc795803d19f200dc29780490d76042c31b85ab1e5600f4117803b00060014281892f022e)) (q (ReplayFast.packedGroup 5 0x402380110036009421e8021035e007401b800f004e007c0709005005e001c7d2401f9da20a343698e2a800b006c00c80110009005e008801700260064018816d003e00a40078e7d186a00b40158000803f0064008800f008e39f400f8d7a80630064004c00f001100a60b685050052052478980250879005e00b8013003628f200bc017002630c401e8047015d007e016801e802f006400b401f89ba000200bc017003d002600d801109ba0314000400780763c4c7498fad03a6036441c8495050e1c440048006805f3e5c01d8f98802b41c400a4005800a06a2015c005032d009e00281b2804b00148984023800a082a010c005040d002e364800a803f0014671401d800a032a00ac0051f91000600585490016011c2a08001003e005400e401f803e0044010834b008e008c80a85010091008e0058541000a011c010801f069605b41039131201600fa010c00b0a66001400581db02da05944978027021e0c6435886950a82081c0cc80d0803f001400f816d004222243b681dd050e0d6a010c00b003e0cf40b6854b1e16038414382971e963a5c00380231f0d007e0058541001600140b688890eda077c0ee8f151f663e6c00f80e10a7211740178faa803f05b40748e97003e00d4021808108d23e8a00fc01f050e001a00fc0050eda3c540b6888903ba3e6c1a0913101d248ec43e8f3901f6077c7d981cb200a3e8c00f8f4b0516489c26c845d004a3eaa00fc34101424af41f383e90eb23eac80f845d086e14140aa401b8a92002a00cc5410015004630c800a800b00040058541000a08b2006c6110015001600583910a8a15240fc8005003e02040f783d90df1001600586150a8a150426e800b001a011c2a280050d92182436280e500de162421d400d80161b1436486150c1200142a285490a82011c01882550032009c01580c31d1a266c046400580160e444c5800b0c2a002c2e58609008e004436286c90722140443084fb0816151407285490a8207e40188303125e26240028041001a00e417d828107a6006c0108033145e28e451b8a23147600b47644033846a27144e1804b138d00864dc823513ad006e00586e10a4e27744eb89db07462762006c00b008e15241c8850110c200c42e586c509f615140728045049e2362002c00b008e15241c886c90a022184018892f0a8a07e418185410066172c30480110d8a13ec010801b069601346de8dcb1c4603642498005009e12740224005801603dc36286c9045e00e41e9828113a2001c00681d306820014042403980161b8403040338ce61372010c00b0a8a011c6ef80511e2200e40198f131e2a182401040519bbe) (q (ReplayFast.packedGroup 1 0x64023801b001a0044000800300aa02d405f80228003011c00d892f0032002400d8011008e005c0098019004a005421e8005000214040c2806e8003) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30040 : (runProg 6 (evenMask 217) (s30040,get4 s30040 0) p30040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h23 h28 h30 h46 h64 h80 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30040 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z804 80),(R Z4838 u102 102),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1700 65),(R Z5455 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z6807,Z2665,Z2665⟩⟩,⟨⟨Z189,Z4086,Z189,Z189⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4961,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1925,(R (R Z5564 u93 93) u109 109),Z1925,Z1925⟩,⟨(R u57 Z2945 57),Z6959,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4362,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1226 84),(R Z5207 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5660 u102 102),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3339,Z7227,Z3339,Z3339⟩⟩,⟨⟨(R u108 Z581 108),(R (R Z4646 u109 109) u127 127),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1443,(R (R Z5332 u93 93) u109 109),Z1443,Z1443⟩,⟨(R Z2449 u109 109),(R Z5818 u109 109),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3575,Z7660,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),Z4869,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1767,Z5488,Z1767,Z1767⟩,⟨(R u117 Z2749 117),(R Z6840 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z290,Z4196,Z290,Z290⟩,⟨(R Z1044 u23 23),(R Z4983 u109 109),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1996 7),(R Z5587 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3029 57),Z7037,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4438 u109 109),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5229 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2223 108),Z5688,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3385,Z7272,Z3385,Z3385⟩⟩,⟨⟨Z625,(R Z4707 u127 127),Z625,Z625⟩,⟨Z1557,(R Z5362 u127 127),Z1557,Z1557⟩,⟨Z2507,(R Z5852 u127 127),Z2507,Z2507⟩,⟨Z3633,(R Z7742 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3955,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z891 84),(R Z4902 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1818,(R Z5514 u93 93),Z1818,Z1818⟩,⟨Z2825,Z6866,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),Z4254,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1107,(R (R Z5004 u102 102) u109 109),Z1107,Z1107⟩,⟨Z2036,(R (R Z5607 u102 102) u127 127),Z2036,Z2036⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7107,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z496,(R Z4510 u127 127),Z496,Z496⟩,⟨Z1358,Z5251,Z1358,Z1358⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z5726 u102 102) u109 109),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3437,Z7489,Z3437,Z3437⟩⟩,⟨⟨(R u80 Z689 80),Z4777,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1606,(R Z5395 u109 109),Z1606,Z1606⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6724,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3672,Z7798,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z88,(R Z4020 u109 109),Z88,Z88⟩,⟨Z917,Z4940,Z917,Z917⟩,⟨(R u108 Z1855 108),(R (R (R Z5534 u93 93) u102 102) u109 109),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2888,Z6895,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z361 71),Z4294,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),(R Z5034 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2079 u102 102),Z5636,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u126 Z3303 126),Z7158,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z538,(R Z4590 u109 109),Z538,Z538⟩,⟨Z1391,(R (R Z5291 u109 109) u127 127),Z1391,Z1391⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5789 u109 109),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3519,(R Z7588 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z742 71),(R Z4814 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u80 Z1651 80),(R Z5429 u93 93),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2637 u52 52),Z6755,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 Z808 80),Z4846,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1706,(R Z5459 u102 102),Z1706,Z1706⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6813,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4095,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1007 84),(R Z4966 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1937,(R Z5570 u93 93),Z1937,Z1937⟩,⟨(R u121 Z2955 121),Z6973,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4379 u93 93) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),Z5215,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2204,Z5673,Z2204,Z2204⟩,⟨Z3353,(R Z7238 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u108 (R u80 Z585 80) 108),Z4654,(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5340,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5826 u109 109),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3593,(R Z7694 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R Z4876 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,(R Z5493 u127 127),Z1787,Z1787⟩,⟨(R u117 Z2761 117),(R Z6845 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4210 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u117 Z1056 117),Z4988,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2012 71),Z5592,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3033 57),Z7046,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4459,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1317,(R (R Z5234 u93 93) u127 127),Z1317,Z1317⟩,⟨Z2234,(R Z5697 u127 127),Z2234,Z2234⟩,⟨Z3412,Z7309,Z3412,Z3412⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4731 u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1566,(R Z5368 u102 102),Z1566,Z1566⟩,⟨(R u57 Z2521 57),(R Z5862 u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3642,(R Z7748 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3986,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z897,(R Z4923 u93 93),Z897,Z897⟩,⟨Z1831,(R Z5519 u93 93),Z1831,Z1831⟩,⟨(R (R Z2848 u23 23) u53 53),Z6877,(R (R Z2848 u23 23) u53 53),(R (R Z2848 u23 23) u53 53)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4260 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1119,(R Z5009 u102 102),Z1119,Z1119⟩,⟨Z2047,Z5620,Z2047,Z2047⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7123,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z503,(R Z4526 u102 102),Z503,Z503⟩,⟨(R Z1365 u28 28),(R (R Z5260 u102 102) u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3447,(R Z7522 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z703 u110 110),Z4787,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5402 u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2590 116),Z6737,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3694,Z7820,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4042,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z942 u20 20) u23 23),Z4946,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u108 Z1859 108),(R (R Z5539 u93 93) u102 102),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6903,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4310 u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1174 71),Z5040,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),(R Z5642 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3315 u127 127),(R Z7178 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z544,Z4610,Z544,Z544⟩,⟨(R u84 Z1422 84),Z5305,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2404,(R Z5794 u109 109),Z2404,Z2404⟩,⟨Z3528,(R Z7592 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z749 71),(R Z4820 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),(R Z5435 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2644 116),Z6761,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3837,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R (R Z4851 u102 102) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u42 42),Z5474,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6822,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4103,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z4971 u93 93) u109 109),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u7 Z1981 7),(R Z5575 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R Z6993 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4394 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),Z5220,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2212 u44 44),Z5678,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3372,(R Z7249 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u108 (R u80 Z591 80) 108),Z4668,(R u108 (R u80 Z591 80) 108),(R u108 (R u80 Z591 80) 108)⟩,⟨(R u126 Z1542 126),Z5349,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 Z2485 108),(R Z5835 u109 109),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3613,Z7713,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z871,Z4884,Z871,Z871⟩,⟨Z1791,(R Z5502 u127 127),Z1791,Z1791⟩,⟨(R (R u117 Z2770 117) u125 125),Z6851,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z4226,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,Z4993,Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R Z5597 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),(R Z7085 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u106 Z481 106),(R Z4472 u102 102),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1331,Z5240,Z1331,Z1331⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z5717 u102 102) u109 109),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3422,(R Z7333 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z657,Z4744,Z657,Z657⟩,⟨Z1584,Z5383,Z1584,Z1584⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5872 u127 127),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3649,(R Z7754 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3998,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z903 84),Z4928,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1845,(R (R Z5524 u93 93) u109 109),Z1845,Z1845⟩,⟨(R u117 Z2852 117),Z6887,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z333 71),Z4266,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1125,Z5022,Z1125,Z1125⟩,⟨Z2054,(R Z5625 u109 109),Z2054,Z2054⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7134 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z515,(R Z4534 u102 102),Z515,Z515⟩,⟨Z1378,(R Z5266 u102 102),Z1378,Z1378⟩,⟨(R u46 Z2299 46),(R Z5736 u102 102),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3495,Z7539,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z720 7),Z4800,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1638 80),(R Z5419 u93 93),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2611 u122 122),Z6741,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3743⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4058,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z947 84),(R Z4952 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u116 Z1863 116),(R Z5552 u93 93),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2911 116),Z6910,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4326 u102 102),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1198,(R Z5055 u127 127),Z1198,Z1198⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5650,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3321,(R Z7205 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4623 u109 109),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u84 Z1429 84),Z5315,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2412,Z5799,Z2412,Z2412⟩,⟨Z3547,Z7605,Z3547,Z3547⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4825 u93 93) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u1 Z1672 1),Z5440,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2649 116),Z6774,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),(R Z4856 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u106 Z1753 106),(R Z5482 u109 109),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6831,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z268,Z4190,Z268,Z268⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4977 u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1990 7),(R (R Z5580 u93 93) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),(R Z6998 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z443,(R Z4414 u93 93),Z443,Z443⟩,⟨(R u121 Z1277 121),(R (R Z5224 u93 93) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2219 108),(R Z5684 u109 109),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3378,Z7257,Z3378,Z3378⟩⟩,⟨⟨Z615,Z4688,Z615,Z615⟩,⟨(R Z1547 u93 93),(R Z5355 u109 109),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u108 Z2497 108),Z5845,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3617,(R Z7734 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3931 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z884,Z4891,Z884,Z884⟩,⟨Z1814,(R Z5509 u93 93),Z1814,Z1814⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6858,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4246,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4997,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2030,(R Z5602 u102 102),Z2030,Z2030⟩,⟨(R Z3069 u127 127),(R Z7097 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u106 Z485 106),(R Z4482 u109 109),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1339 u122 122),(R Z5246 u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u108 Z2276 108),(R Z5722 u102 102),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3428,(R Z7357 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u80 Z679 80),Z4769,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5390 u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6719,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3661,Z7771,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4004,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z908,Z4934,Z908,Z908⟩,⟨(R u116 Z1850 116),(R Z5529 u93 93),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u117 Z2863 117),(R Z6891 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z338 7),Z4286,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),(R Z5029 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2074,(R Z5630 u109 109),Z2074,Z2074⟩,⟨(R (R Z3234 u61 61) u64 64),Z7147,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z523,(R Z4546 u102 102),Z523,Z523⟩,⟨Z1386,Z5279,Z1386,Z1386⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5746 u102 102) u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3503,Z7567,Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4808,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u80 Z1644 80),(R Z5424 u93 93),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2632,Z6750,Z2632,Z2632⟩,Z3754⟩⟩,⟨⟨⟨Z163,(R Z4068 u93 93),Z163,Z163⟩,⟨Z969,Z4957,Z969,Z969⟩,⟨(R Z1894 u53 53),(R (R Z5559 u93 93) u109 109),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u116 Z2923 116),Z6921,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4342,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1207 u20 20) u23 23),Z5196,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R u121 Z2125 121),(R (R Z5655 u102 102) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3328,Z7218,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z573 80),(R Z4640 u109 109),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u84 Z1434 84),Z5321,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2425,Z5814,Z2425,Z2425⟩,⟨Z3566,Z7624,Z3566,Z3566⟩⟩,⟨⟨(R u80 Z798 80),Z4833,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u65 Z1692 65),Z5447,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2656,Z6795,Z2656,Z2656⟩,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z805 80),(R Z4841 u109 109),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u65 Z1701 65),(R (R Z5456 u102 102) u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2695 116),(R Z6808 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z194,(R Z4090 u109 109),Z194,Z194⟩,⟨(R u84 Z1004 84),Z4963,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1928,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1928,Z1928⟩,⟨(R u57 Z2946 57),(R Z6961 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4364,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1232,(R Z5208 u93 93),Z1232,Z1232⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5661 u102 102),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3341,Z7229,Z3341,Z3341⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z4648 u109 109) u127 127),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1461,(R Z5333 u93 93),Z1461,Z1461⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5820 u109 109),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3579,(R Z7689 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z4870,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1768,Z5489,Z1768,Z1768⟩,⟨(R u117 Z2755 117),(R Z6841 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z294,(R Z4197 u93 93),Z294,Z294⟩,⟨(R (R Z1046 u23 23) u53 53),Z4984,(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨(R u7 Z1997 7),Z5589,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3030 57),Z7041,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4449,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5230 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2224 108),Z5691,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3386,Z7273,Z3386,Z3386⟩⟩,⟨⟨Z626,Z4722,Z626,Z626⟩,⟨Z1559,(R (R Z5365 u102 102) u109 109),Z1559,Z1559⟩,⟨(R u57 Z2509 57),Z5855,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3635,(R Z7743 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3974,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z892 84),(R Z4903 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1819,(R Z5515 u93 93),Z1819,Z1819⟩,⟨Z2830,Z6868,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z326 71),Z4256,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1108,(R Z5005 u102 102),Z1108,Z1108⟩,⟨Z2041,(R Z5617 u109 109),Z2041,Z2041⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7109,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z497,(R Z4518 u102 102),Z497,Z497⟩,⟨Z1361,Z5253,Z1361,Z1361⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z5727 u102 102) u109 109),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3443,(R Z7491 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u80 Z690 80),Z4779,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5396 u109 109) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6726,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3689,Z7800,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4022,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z932,(R Z4941 u102 102),Z932,Z932⟩,⟨(R u116 Z1856 116),(R (R Z5535 u93 93) u102 102),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6896,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4302,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1169 71),Z5036,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2081,(R Z5637 u127 127),Z2081,Z2081⟩,⟨(R u126 Z3304 126),Z7164,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z540,(R Z4592 u109 109),Z540,Z540⟩,⟨Z1392,(R Z5297 u127 127),Z1392,Z1392⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5790 u109 109),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3521,(R Z7589 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4815 u93 93) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u80 Z1652 80),Z5431,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 Z2640 116),Z6756,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3832,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u80 Z809 80),Z4847,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1712,(R Z5461 u102 102),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6815,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4096,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1008 84),(R Z4967 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u46 Z1939 46),(R (R Z5571 u93 93) u127 127),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2956 121),(R Z6982 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4386 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),Z5216,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2207,Z5674,Z2207,Z2207⟩,⟨Z3355,Z7241,Z3355,Z3355⟩⟩,⟨⟨(R u108 Z587 108),Z4655,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5341 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2454,(R (R Z5827 u109 109) u127 127),Z2454,Z2454⟩,⟨Z3608,Z7698,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R Z4881 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,(R Z5498 u127 127),Z1788,Z1788⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6847 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R Z298 u102 102),Z4218,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u117 Z1062 117),Z4989,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2013 71),Z5593,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3034 57),Z7048,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z478,Z4462,Z478,Z478⟩,⟨Z1320,Z5235,Z1320,Z1320⟩,⟨Z2235,(R Z5701 u127 127),Z2235,Z2235⟩,⟨Z3413,Z7320,Z3413,Z3413⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4732 u127 127),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1569,(R Z5370 u102 102),Z1569,Z1569⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5866,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3644,(R Z7749 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3990,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z899,Z4924,Z899,Z899⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5520 u93 93) u127 127),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R Z2849 u23 23) u53 53),Z6882,(R (R Z2849 u23 23) u53 53),(R (R Z2849 u23 23) u53 53)⟩⟩,⟨⟨(R u71 Z330 71),Z4262,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1121,(R Z5010 u102 102),Z1121,Z1121⟩,⟨Z2048,Z5622,Z2048,Z2048⟩,⟨(R u126 Z3201 126),(R Z7128 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z509,(R Z4527 u102 102),Z509,Z509⟩,⟨Z1372,(R Z5261 u102 102),Z1372,Z1372⟩,⟨(R u108 Z2285 108),(R Z5732 u102 102),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3449,(R Z7526 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z705,(R Z4788 u102 102),Z705,Z705⟩,⟨Z1634,(R Z5407 u127 127),Z1634,Z1634⟩,⟨(R u116 Z2598 116),(R Z6738 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3696,Z7824,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4046 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z943 u23 23),Z4947,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u116 Z1860 116),(R (R Z5540 u93 93) u102 102),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2905 116),Z6905,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4311 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),(R Z5041 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2097 57),Z5644,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3317,Z7181,Z3317,Z3317⟩⟩,⟨⟨Z545,Z4614,Z545,Z545⟩,⟨Z1423,(R Z5306 u127 127),Z1423,Z1423⟩,⟨Z2407,(R (R Z5795 u109 109) u127 127),Z2407,Z2407⟩,⟨Z3530,(R Z7594 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z751 71),(R Z4821 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),Z5436,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2645 116),(R Z6769 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R Z4852 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1740 106),Z5479,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6823,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4114,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4972 u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1984 7),(R (R Z5576 u93 93) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R Z6994 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4396 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R Z5221 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2213 u44 44),(R Z5679 u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3373,(R Z7250 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z599,(R Z4670 u127 127),Z599,Z599⟩,⟨(R u126 Z1544 126),(R Z5351 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 Z2486 108),(R (R Z5836 u109 109) u127 127),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3614,Z7715,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z873,Z4886,Z873,Z873⟩,⟨Z1799,Z5506,Z1799,Z1799⟩,⟨(R (R u117 Z2771 117) u125 125),Z6853,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4228,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1079,(R Z4994 u109 109),Z1079,Z1079⟩,⟨(R u71 Z2021 71),(R Z5599 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3058 121),Z7088,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4477,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1336 u122 122),Z5242,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5718 u102 102),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3424,Z7334,Z3424,Z3424⟩⟩,⟨⟨(R u46 Z659 46),Z4746,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1585,Z5384,Z1585,Z1585⟩,⟨(R u121 Z2547 121),Z6713,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3651,(R Z7760 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4001,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z904 84),(R Z4929 u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u108 Z1846 108),(R Z5525 u93 93),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u117 Z2854 117),Z6888,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z334,(R Z4271 u102 102),Z334,Z334⟩,⟨Z1126,Z5024,Z1126,Z1126⟩,⟨Z2055,(R Z5626 u109 109),Z2055,Z2055⟩,⟨Z3231,Z7138,Z3231,Z3231⟩⟩,⟨⟨Z517,(R Z4535 u102 102),Z517,Z517⟩,⟨Z1381,(R (R Z5267 u102 102) u127 127),Z1381,Z1381⟩,⟨(R u46 Z2302 46),(R (R Z5737 u102 102) u127 127),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3498,Z7541,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z722 7),Z4801,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1640 80),(R (R Z5420 u93 93) u102 102),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2613,Z6743,Z2613,Z2613⟩,Z3746⟩⟩,⟨⟨⟨Z156,Z4060,Z156,Z156⟩,⟨(R u84 Z948 84),Z4953,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5553 u93 93),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2916 116),Z6912,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4328 u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1202,(R Z5056 u127 127),Z1202,Z1202⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5651 u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3323,Z7208,Z3323,Z3323⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4624 u109 109),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u84 Z1431 84),(R Z5316 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2413,Z5800,Z2413,Z2413⟩,⟨Z3550,Z7607,Z3550,Z3550⟩⟩,⟨⟨(R u80 Z794 80),Z4826,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u1 Z1674 1),Z5441,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2651,Z6776,Z2651,Z2651⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z4857 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1758 106),(R Z5483 u109 109),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u116 Z2713 116),Z6832,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z269,Z4191,Z269,Z269⟩,⟨(R u84 Z1017 84),(R (R Z4978 u93 93) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1992 7),(R Z5584 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),Z7009,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z446,(R Z4416 u93 93),Z446,Z446⟩,⟨(R Z1282 u93 93),(R Z5226 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2220 108),(R Z5685 u109 109),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3380,Z7258,Z3380,Z3380⟩⟩,⟨⟨Z620,Z4698,Z620,Z620⟩,⟨Z1553,Z5356,Z1553,Z1553⟩,⟨(R u108 (R u80 Z2498 80) 108),(R Z5846 u127 127),(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,⟨Z3619,(R Z7736 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3939,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z885 u20 20),(R Z4893 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1815,(R (R Z5510 u93 93) u102 102),Z1815,Z1815⟩,⟨(R u126 Z2809 126),Z6860,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4248,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4999,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2031,(R Z5603 u102 102),Z2031,Z2031⟩,⟨Z3071,Z7100,Z3071,Z3071⟩⟩,⟨⟨(R u106 Z486 106),Z4486,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1340 u122 122),(R Z5247 u102 102),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u108 Z2277 108),(R Z5723 u102 102),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3430,(R Z7359 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u80 Z680 80),(R Z4770 u93 93),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5391 u109 109),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2560,Z6720,Z2560,Z2560⟩,⟨Z3663,Z7777,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4006 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z909,(R Z4936 u127 127),Z909,Z909⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5530 u93 93),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u117 Z2864 117),Z6892,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4287,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R Z5030 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2076,(R (R Z5631 u109 109) u127 127),Z2076,Z2076⟩,⟨(R (R Z3235 u61 61) u64 64),Z7152,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z525,(R Z4547 u102 102),Z525,Z525⟩,⟨Z1388,(R Z5284 u127 127),Z1388,Z1388⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5750 u102 102),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3505,(R Z7568 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4810,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u80 Z1646 80),(R Z5425 u93 93),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2633,Z6751,Z2633,Z2633⟩,Z3756⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4074,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z997 84),(R Z4958 u109 109),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1897 u53 53),(R (R Z5560 u93 93) u109 109),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2928,(R Z6922 u28 28),Z2928,Z2928⟩⟩,⟨⟨(R u1 Z398 1),Z4344,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),(R Z5197 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5656 u102 102),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3333,Z7220,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z577 80),(R Z4643 u109 109),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u84 Z1435 84),(R Z5327 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2426,(R Z5815 u127 127),Z2426,Z2426⟩,⟨Z3568,Z7634,Z3568,Z3568⟩⟩,⟨⟨(R u80 Z799 80),Z4835,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u65 Z1694 65),Z5448,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,(R Z6796 u28 28),Z2657,Z2657⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z806 80),Z4842,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u65 Z1703 65),(R Z5457 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6810,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4092 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4964,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1931,(R Z5566 u93 93),Z1931,Z1931⟩,⟨(R u57 Z2947 57),Z6971,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4371 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5209,Z1235,Z1235⟩,⟨Z2189,(R (R Z5662 u102 102) u127 127),Z2189,Z2189⟩,⟨Z3351,Z7231,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z583 80),Z4650,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5335 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5821 u109 109),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3589,(R Z7690 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z4873,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,Z5491,Z1773,Z1773⟩,⟨(R u117 Z2757 117),(R Z6842 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4198 u93 93),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1049 u23 23) u53 53),Z4985,(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨(R u71 Z2007 71),(R Z5590 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3031 57),(R Z7043 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z472,Z4451,Z472,Z472⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5232 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2226,(R Z5692 u127 127),Z2226,Z2226⟩,⟨Z3388,Z7275,Z3388,Z3388⟩⟩,⟨⟨(R Z646 u93 93),(R Z4729 u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1560,(R Z5366 u102 102),Z1560,Z1560⟩,⟨(R u57 Z2515 57),Z5860,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3639,(R Z7745 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3982,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z894 84),Z4921,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1822,(R Z5516 u93 93),Z1822,Z1822⟩,⟨Z2833,Z6869,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z327 71),(R Z4258 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1112,(R Z5006 u102 102),Z1112,Z1112⟩,⟨Z2042,Z5618,Z2042,Z2042⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z7118 u28 28),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z499,(R (R Z4523 u102 102) u109 109),Z499,Z499⟩,⟨(R Z1363 u28 28),(R Z5257 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z5729 u102 102) u109 109),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3445,Z7503,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z692 80),Z4781,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5397,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6731,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3690,Z7809,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4030,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z938 u20 20) u23 23),(R Z4944 u109 109),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1857,(R (R Z5536 u93 93) u102 102),Z1857,Z1857⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6898,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4306,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z5037,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2082 u102 102),Z5638,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 Z3305 126),Z7166,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z541,Z4594,Z541,Z541⟩,⟨Z1393,Z5301,Z1393,Z1393⟩,⟨Z2401,(R Z5791 u109 109),Z2401,Z2401⟩,⟨Z3522,(R Z7590 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z746 71),(R Z4817 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1654,(R Z5432 u102 102),Z1654,Z1654⟩,⟨(R u116 Z2642 116),Z6757,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u80 Z810 80),(R Z4848 u127 127),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1715,(R Z5462 u102 102),Z1715,Z1715⟩,⟨(R u116 Z2703 116),Z6818,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4098,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z4968 u93 93) u102 102),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1947 u54 54),(R Z5572 u93 93),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z2957 121),Z6983,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4391 u93 93) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),Z5217,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2208,Z5675,Z2208,Z2208⟩,⟨Z3357,Z7243,Z3357,Z3357⟩⟩,⟨⟨(R u108 Z588 108),Z4662,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u126 Z1539 126),(R Z5344 u109 109),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u46 Z2456 46),(R Z5830 u109 109),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3610,Z7705,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,(R (R Z4882 u109 109) u127 127),Z859,Z859⟩,⟨Z1789,Z5500,Z1789,Z1789⟩,⟨(R (R u117 Z2767 117) u125 125),Z6848,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4220,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1070 u93 93),(R Z4990 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2016 71),Z5595,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),Z7083,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u106 Z479 106),(R Z4466 u127 127),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1322,(R Z5236 u102 102),Z1322,Z1322⟩,⟨Z2241,Z5705,Z2241,Z2241⟩,⟨Z3415,(R Z7322 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4734,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1574 u23 23),(R (R Z5372 u102 102) u127 127),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u121 Z2541 121),(R Z5867 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,(R Z7751 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3992,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z901 84),Z4925,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5521 u93 93) u102 102),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R Z2850 u23 23),Z6884,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u71 Z331 71),Z4263,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1123,(R (R Z5011 u102 102) u127 127),Z1123,Z1123⟩,⟨Z2052,Z5623,Z2052,Z2052⟩,⟨(R u126 Z3203 126),(R Z7130 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z512,(R Z4528 u102 102),Z512,Z512⟩,⟨Z1373,(R Z5263 u102 102),Z1373,Z1373⟩,⟨(R u108 Z2288 108),(R Z5733 u102 102),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3489,(R Z7528 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z716 7),(R Z4791 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1635 80),(R Z5411 u127 127),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2599 116),Z6739,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3701,Z7826,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4048 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z944 84),Z4949,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 Z2909 116),Z6906,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4316 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,(R Z5046 u127 127),Z1182,Z1182⟩,⟨(R u57 Z2099 57),Z5645,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3318,Z7203,Z3318,Z3318⟩⟩,⟨⟨Z546,(R Z4618 u127 127),Z546,Z546⟩,⟨(R u84 Z1425 84),(R Z5311 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2408,Z5796,Z2408,Z2408⟩,⟨Z3545,(R Z7596 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u80 Z785 80),(R Z4823 u93 93),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u1 Z1668 1),Z5437,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2646 116),Z6771,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R Z4853 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1746 106),(R Z5480 u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6829 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z247,Z4116,Z247,Z247⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4974 u93 93),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1986 7),(R Z5578 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6995 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z436,(R Z4399 u93 93),Z436,Z436⟩,⟨(R u121 Z1271 121),(R Z5222 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2216 108),(R Z5680 u109 109),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3375,(R Z7252 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z605,(R Z4672 u127 127),Z605,Z605⟩,⟨(R u126 Z1545 126),(R Z5352 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u108 (R u80 Z2487 80) 108),(R (R Z5837 u109 109) u127 127),(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,⟨Z3615,Z7724,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,Z3895,Z35,Z35⟩,⟨Z882,(R Z4888 u127 127),Z882,Z882⟩,⟨Z1805,(R Z5507 u127 127),Z1805,Z1805⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6856,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4230,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,Z4995,Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R (R Z5600 u102 102) u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),Z7090,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z483,Z4478,Z483,Z483⟩,⟨(R Z1337 u122 122),Z5244,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5719 u102 102),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3425,(R Z7355 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u46 Z661 46),Z4749,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1600 u93 93),Z5387,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2548 121),Z6714,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3656,(R Z7767 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4002,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z905 84),Z4930,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u116 Z1847 116),(R Z5526 u93 93),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u117 Z2855 117),Z6889,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u7 Z335 7),Z4278,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1127,Z5026,Z1127,Z1127⟩,⟨Z2061,(R Z5627 u109 109),Z2061,Z2061⟩,⟨(R (R Z3232 u61 61) u64 64),Z7140,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z519,(R Z4542 u102 102),Z519,Z519⟩,⟨Z1384,(R Z5277 u109 109),Z1384,Z1384⟩,⟨Z2310,(R (R Z5742 u102 102) u127 127),Z2310,Z2310⟩,⟨Z3500,Z7547,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z723 7),(R Z4802 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1642 80),(R Z5422 u93 93),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2625,Z6745,Z2625,Z2625⟩,Z3752⟩⟩,⟨⟨⟨Z159,Z4062,Z159,Z159⟩,⟨(R u84 Z950 84),Z4954,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1871,(R Z5556 u93 93),Z1871,Z1871⟩,⟨(R u116 Z2917 116),Z6918,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z387,Z4334,Z387,Z387⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5194 u93 93),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5652 u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3325,Z7210,Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z4630 u109 109),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1432,(R Z5319 u109 109),Z1432,Z1432⟩,⟨Z2418,Z5802,Z2418,Z2418⟩,⟨Z3563,Z7613,Z3563,Z3563⟩⟩,⟨⟨(R u80 Z795 80),(R Z4827 u102 102),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u1 Z1675 1),(R Z5442 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2652,Z6793,Z2652,Z2652⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R (R Z4858 u102 102) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1761 u102 102),(R Z5486 u109 109),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2746 117),Z6834,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z270,Z4192,Z270,Z270⟩,⟨Z1023,Z4979,Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R (R Z5585 u93 93) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),Z7011,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z452,Z4422,Z452,Z452⟩,⟨Z1288,(R (R Z5227 u93 93) u109 109),Z1288,Z1288⟩,⟨(R u108 Z2221 108),(R (R Z5686 u109 109) u127 127),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3382,Z7265,Z3382,Z3382⟩⟩,⟨⟨Z621,Z4702,Z621,Z621⟩,⟨Z1554,Z5357,Z1554,Z1554⟩,⟨(R u108 (R u80 Z2499 80) 108),Z5850,(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,⟨Z3620,(R Z7738 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3947,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z887 u20 20),(R Z4897 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1816,(R Z5512 u93 93),Z1816,Z1816⟩,⟨(R u126 Z2813 126),Z6863,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4249 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,(R Z5001 u127 127),Z1103,Z1103⟩,⟨Z2033,(R Z5605 u102 102),Z2033,Z2033⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7102,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z487,Z4502,Z487,Z487⟩,⟨Z1341,Z5249,Z1341,Z1341⟩,⟨(R u108 Z2278 108),(R (R Z5724 u102 102) u127 127),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3433,Z7370,Z3433,Z3433⟩⟩,⟨⟨(R u80 Z681 80),Z4772,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R Z1604 u127 127),(R Z5392 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2570,(R Z6721 u28 28),Z2570,Z2570⟩,⟨Z3665,Z7779,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4014,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z910,(R Z4938 u93 93),Z910,Z910⟩,⟨(R u108 Z1853 108),(R (R Z5531 u93 93) u127 127),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2876 u127 127),Z6893,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4288,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R Z5031 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2077 u102 102),Z5632,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u126 Z3301 126),Z7153,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z529,(R Z4548 u102 102),Z529,Z529⟩,⟨Z1389,(R Z5285 u109 109),Z1389,Z1389⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5751 u102 102) u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3506,(R Z7578 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4812 u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u80 Z1649 80),(R Z5426 u93 93),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2634 u52 52),Z6753,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3757⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4078 u102 102),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z998 84),Z4959,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u117 Z1909 117),(R (R Z5561 u93 93) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2939 57),Z6925,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4350,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1221 84),(R Z5200 u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5657 u102 102),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3335,Z7222,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z578 80),(R Z4644 u109 109),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u84 Z1437 84),(R Z5328 u93 93),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2427,(R Z5816 u127 127),Z2427,Z2427⟩,⟨Z3570,(R Z7645 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u80 Z800 80),Z4836,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u65 Z1695 65),Z5452,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,Z6798,Z2658,Z2658⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z807 80),Z4844,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u65 Z1704 65),(R Z5458 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6811,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4093,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4965 u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u46 Z1935 46),(R Z5569 u93 93),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6972 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4374 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R Z5211 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2202,(R Z5672 u109 109),Z2202,Z2202⟩,⟨Z3352,Z7235,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z584 80),Z4651,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5337 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2452 u127 127),(R (R Z5822 u109 109) u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3591,(R Z7692 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R Z4875 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,Z5492,Z1779,Z1779⟩,⟨(R u117 Z2758 117),(R Z6843 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4199 u93 93),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u117 Z1053 117),Z4986,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2010 71),Z5591,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3032 57),Z7044,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u106 Z473 106),Z4457,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1315,(R Z5233 u93 93),Z1315,Z1315⟩,⟨Z2233,Z5696,Z2233,Z2233⟩,⟨Z3390,Z7308,Z3390,Z3390⟩⟩,⟨⟨(R Z647 u109 109),(R Z4730 u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1563,(R Z5367 u102 102),Z1563,Z1563⟩,⟨(R u57 Z2516 57),(R Z5861 u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3641,(R Z7747 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3984,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z895,Z4922,Z895,Z895⟩,⟨Z1825,(R Z5518 u93 93),Z1825,Z1825⟩,⟨Z2842,Z6875,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z328 71),(R Z4259 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1118,(R Z5007 u102 102),Z1118,Z1118⟩,⟨Z2044,Z5619,Z2044,Z2044⟩,⟨(R u116 (R u108 Z3114 108) 116),Z7119,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨Z500,(R (R Z4524 u102 102) u109 109),Z500,Z500⟩,⟨(R Z1364 u28 28),(R Z5259 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z5730 u102 102) u109 109),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3446,Z7513,Z3446,Z3446⟩⟩,⟨⟨Z695,(R Z4783 u127 127),Z695,Z695⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5400,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u116 Z2589 116),Z6735,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3691,Z7818,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4038,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z940 u20 20) u23 23),Z4945,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z5537 u93 93) u102 102),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6900,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4308,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),Z5039,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z5641,Z2083,Z2083⟩,⟨(R u126 Z3306 126),Z7176,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z543,Z4596,Z543,Z543⟩,⟨Z1421,(R Z5302 u127 127),Z1421,Z1421⟩,⟨Z2402,(R Z5793 u109 109),Z2402,Z2402⟩,⟨Z3524,(R Z7591 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4818 u93 93) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,Z5434,Z1659,Z1659⟩,⟨(R u116 Z2643 116),Z6759,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,(R Z4850 u102 102),Z811,Z811⟩,⟨Z1724,(R (R Z5463 u102 102) u127 127),Z1724,Z1724⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6821,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4100,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1010 84),(R Z4970 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1977,(R Z5574 u93 93),Z1977,Z1977⟩,⟨(R u121 Z2961 121),Z6987,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4392 u93 93) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z5219,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u44 44),Z5677,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3359,(R Z7248 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u108 (R u80 Z590 80) 108),Z4666,(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,⟨(R u126 Z1541 126),Z5347,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R Z5831 u109 109) u127 127),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3611,Z7707,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,Z4883,Z864,Z864⟩,⟨Z1790,Z5501,Z1790,Z1790⟩,⟨(R (R u117 Z2769 117) u125 125),Z6849,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4224 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,(R Z4991 u102 102),Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z5596,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3047 121),Z7084,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z480,(R Z4470 u102 102),Z480,Z480⟩,⟨Z1326,(R Z5239 u109 109),Z1326,Z1326⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5707 u127 127),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3418,Z7332,Z3418,Z3418⟩⟩,⟨⟨Z652,(R Z4743 u109 109),Z652,Z652⟩,⟨(R Z1579 u23 23),(R Z5382 u109 109),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u121 Z2542 121),(R Z5868 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,(R Z7753 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3996 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z902 84),(R Z4926 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5523 u93 93),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R Z2851 u23 23) u53 53),Z6885,(R (R Z2851 u23 23) u53 53),(R (R Z2851 u23 23) u53 53)⟩⟩,⟨⟨(R u71 Z332 71),Z4265,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1124,(R Z5021 u109 109),Z1124,Z1124⟩,⟨Z2053,(R Z5624 u127 127),Z2053,Z2053⟩,⟨(R u126 Z3208 126),(R Z7132 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z514,(R Z4531 u102 102),Z514,Z514⟩,⟨Z1375,(R Z5265 u102 102),Z1375,Z1375⟩,⟨(R u108 Z2293 108),(R Z5735 u102 102),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3491,Z7532,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z719 7),(R Z4799 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1637,(R Z5416 u127 127),Z1637,Z1637⟩,⟨(R u116 Z2602 116),Z6740,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3716,Z7834,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4056,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z945 84),(R Z4951 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 Z1862 108),(R (R Z5551 u93 93) u109 109),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u116 Z2910 116),(R Z6907 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4322,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1197,(R Z5050 u127 127),Z1197,Z1197⟩,⟨(R Z2105 u42 42),(R Z5646 u127 127),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3319,Z7204,Z3319,Z3319⟩⟩,⟨⟨Z548,(R Z4620 u127 127),Z548,Z548⟩,⟨(R u84 Z1428 84),(R Z5312 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2411,Z5797,Z2411,Z2411⟩,⟨Z3546,Z7598,Z3546,Z3546⟩⟩,⟨⟨(R u80 Z787 80),(R Z4824 u93 93),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u1 Z1669 1),Z5438,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u116 Z2647 116),Z6772,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),(R Z4854 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 Z1752 106),(R Z5481 u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6830,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z267,(R Z4120 u127 127),Z267,Z267⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4976 u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1987 7),(R Z5579 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,(R Z6996 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z440,(R Z4403 u93 93),Z440,Z440⟩,⟨(R u121 Z1276 121),(R Z5223 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2217 108),(R Z5681 u109 109),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3376,(R Z7254 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z609,Z4686,Z609,Z609⟩,⟨(R u126 Z1546 126),Z5354,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u80 Z2489 80),(R Z5842 u127 127),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3616,(R Z7733 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3915,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z883,Z4889,Z883,Z883⟩,⟨Z1813,(R Z5508 u127 127),Z1813,Z1813⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6857,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4234,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,Z4996,Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R Z5601 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3060 121),Z7095,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u106 Z484 106),Z4479,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1338 u122 122),Z5245,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u108 Z2274 108),(R Z5720 u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3427,(R Z7356 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u46 Z670 46),(R Z4750 u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5389 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6717,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3658,Z7769,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4003,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z906 84),Z4932,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 Z1849 108),(R Z5527 u93 93),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2858,Z6890,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z337 7),(R Z4284 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1128,(R Z5028 u127 127),Z1128,Z1128⟩,⟨Z2064,(R Z5629 u109 109),Z2064,Z2064⟩,⟨(R (R Z3233 u61 61) u64 64),Z7145,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z522,(R Z4544 u102 102),Z522,Z522⟩,⟨Z1385,Z5278,Z1385,Z1385⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5745 u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3501,Z7558,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z725 7),Z4807,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1643,(R (R Z5423 u93 93) u109 109),Z1643,Z1643⟩,⟨Z2629,Z6747,Z2629,Z2629⟩,Z3753⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4064,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z952 84),(R Z4955 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1893,(R (R Z5558 u93 93) u127 127),Z1893,Z1893⟩,⟨(R u116 Z2921 116),Z6920,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4340 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1205 u20 20) u23 23),Z5195,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u121 Z2123 121),(R Z5654 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3326,(R Z7217 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z4638 u109 109),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1433,Z5320,Z1433,Z1433⟩,⟨Z2423,(R Z5810 u127 127),Z2423,Z2423⟩,⟨Z3564,Z7615,Z3564,Z3564⟩⟩,⟨⟨(R u80 Z796 80),Z4831,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u65 Z1689 65),(R Z5443 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2655,Z6794,Z2655,Z2655⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z4868 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R (R Z5487 u109 109) u127 127),Z1765,Z1765⟩,⟨(R u117 Z2748 117),(R Z6839 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z287,Z4195,Z287,Z287⟩,⟨Z1028,(R Z4980 u102 102),Z1028,Z1028⟩,⟨(R u7 Z1995 7),(R (R Z5586 u93 93) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),Z7017,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z454,Z4434,Z454,Z454⟩,⟨Z1296,(R Z5228 u93 93),Z1296,Z1296⟩,⟨(R u108 Z2222 108),Z5687,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3384,Z7267,Z3384,Z3384⟩⟩,⟨⟨Z623,Z4703,Z623,Z623⟩,⟨Z1556,Z5358,Z1556,Z1556⟩,⟨(R u80 Z2500 80),(R Z5851 u127 127),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3632,(R Z7741 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3951,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z888 u20 20),Z4901,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1817,(R (R Z5513 u93 93) u109 109),Z1817,Z1817⟩,⟨(R u126 Z2816 126),Z6864,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4251 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1105,(R Z5003 u102 102),Z1105,Z1105⟩,⟨Z2035,(R Z5606 u102 102),Z2035,Z2035⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7104,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z493,Z4506,Z493,Z493⟩,⟨Z1355,(R Z5250 u109 109),Z1355,Z1355⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z5725 u102 102) u109 109),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3434,Z7378,Z3434,Z3434⟩⟩,⟨⟨Z683,(R Z4773 u102 102),Z683,Z683⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5394 u109 109),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6723,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3670,Z7788,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z87,(R Z4018 u109 109),Z87,Z87⟩,⟨Z915,Z4939,Z915,Z915⟩,⟨(R u116 Z1854 116),(R (R Z5533 u93 93) u102 102),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2878,Z6894,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z344 7),Z4291,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),(R Z5033 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2078 u102 102),Z5633,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3302 126),Z7155,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z535,(R (R Z4550 u102 102) u127 127),Z535,Z535⟩,⟨Z1390,(R Z5290 u109 109),Z1390,Z1390⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5752 u102 102) u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3517,Z7579,Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4813 u93 93),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1650,(R Z5428 u93 93),Z1650,Z1650⟩,⟨(R Z2635 u52 52),(R Z6754 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3760⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4080 u102 102),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4960,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5563 u93 93) u109 109),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z2941 57),Z6950,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4358,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1223,Z5205,Z1223,Z1223⟩,⟨(R u106 Z2171 106),(R Z5658 u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3337,Z7224,Z3337,Z3337⟩⟩,⟨⟨(R u108 (R u80 Z579 80) 108),(R (R Z4645 u109 109) u127 127),(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,⟨(R u84 Z1438 84),(R (R Z5329 u93 93) u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5817 u109 109),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3572,(R Z7649 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u80 Z803 80),(R Z4837 u127 127),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u65 Z1698 65),(R Z5453 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,Z6799,Z2659,Z2659⟩,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30040 ok30040)
