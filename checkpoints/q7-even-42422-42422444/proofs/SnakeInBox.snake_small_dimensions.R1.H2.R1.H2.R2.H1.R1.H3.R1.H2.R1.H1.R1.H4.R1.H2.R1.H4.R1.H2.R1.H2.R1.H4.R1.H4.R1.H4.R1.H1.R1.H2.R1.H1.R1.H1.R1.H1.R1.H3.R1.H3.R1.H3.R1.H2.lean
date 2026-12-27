import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s30831 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15033171975) (lf 90117) (lf 90117)) (node (lf 26940786663461) (lf 9150666023434607001652) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 6272559594774731063308) (lf 44535388872717) (lf 44535388872717)) (lf 62129856929895)) (node (node (lf 112711552835717) (lf 9150503880653881835548) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125901) (lf 131954281152576) (lf 130303739125901) (lf 130303739125901)) (node (lf 48384216432660) (lf 7969876222341210996748) (lf 48384216432660) (lf 48384216432660)) (lf 7986798647)) (node (node (lf 10256777031044682629126) (lf 11275108392) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 134152566751396) (lf 9150548943038434689100) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101305037) (lf 8560172040397571784730) (lf 15101305037) (lf 15101305037)) (lf 3195173)) (node (node (lf 6375858207) (lf 8855392013067104190508) (lf 6375858207) (lf 6375858207)) (node (lf 4362592289) (lf 6272568599774962565128) (lf 4362592289) (lf 4362592289)) (node (lf 128108608643271) (lf 8191264189316566958122) (lf 128108608643271) (lf 128108608643271)) (lf 1008892084880637963))) (node (node (node (lf 1597603) (lf 123152013983755) (lf 1597603) (lf 1597603)) (node (lf 3288670217) (lf 12214632502) (lf 3288670217) (lf 3288670217)) (node (lf 8707854109071898132676) (lf 6272586616372495335436) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129856913457)) (node (node (lf 3288473613) (lf 6641602578033813061672) (lf 3288473613) (lf 3288473613)) (node (lf 1958059) (lf 9150548936441364922432) (lf 1958059) (lf 1958059)) (node (lf 4353827965996922093590) (lf 7231817312605183361044) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 136905708437736)) (node (node (lf 14563942549) (lf 9150548923247225389096) (lf 14563942549) (lf 14563942549)) (node (lf 1107989974220161190) (lf 1080980466318475348) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332690018385) (lf 7969885240535582031904) (lf 53332690018385) (lf 53332690018385)) (lf 3309873)) (node (node (lf 2886000675) (lf 100067638165556) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 6125057697579801018376) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 7969885257028256448574) (lf 1908841) (lf 1908841)) (lf 819749693805658123))) (node (node (node (lf 13221568645) (lf 756690506016423964) (lf 13221568645) (lf 13221568645)) (node (lf 1044931881915957412) (lf 1116992771199893558) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1712209) (lf 6272631652368769122316) (lf 1712209) (lf 1712209)) (lf 1085498367919587504)) (node (node (lf 12013723795) (lf 810740298614734888) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645356941328) (lf 136353133035596) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1777753) (lf 7674728322658879438870) (lf 1777753) (lf 1777753)) (lf 3260675)) (node (node (lf 102265051635858) (lf 7084360466799689891884) (lf 102265051635858) (lf 102265051635858)) (node (lf 1405189058061565992) (lf 1035951066443448416) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 1013431976446263456) (lf 7453340379872779288612) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162439)) (node (node (lf 55528357404677) (lf 9150449850652492824628) (lf 55528357404677) (lf 55528357404677)) (node (lf 117111747289221) (lf 8781397851398063046664) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789404841) (lf 8560262142076933308496) (lf 132506789404841) (lf 132506789404841)) (lf 1116991671687872523))) (node (node (node (lf 1188972292462395396) (lf 8486322014807327686684) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 15772115115) (lf 9150539925943575281722) (lf 15772115115) (lf 15772115115)) (node (lf 14430150867) (lf 7969759128750899150860) (lf 14430150867) (lf 14430150867)) (lf 1859795)) (node (node (lf 14295408787) (lf 8855274917277769089064) (lf 14295408787) (lf 14295408787)) (node (lf 3959840803) (lf 128657893703776) (lf 3959840803) (lf 3959840803)) (node (lf 14967087307) (lf 6494019610548032061466) (lf 14967087307) (lf 14967087307)) (lf 3326223)) (node (node (lf 121506840682637) (lf 7822284272944942678060) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564735) (lf 1103509463061299236) (lf 1564735) (lf 1564735)) (node (lf 57731139264581) (lf 8560145025396877279270) (lf 57731139264581) (lf 57731139264581)) (lf 3244383)) (node (node (lf 1368103) (lf 954862083760619572) (lf 1368103) (lf 1368103)) (node (lf 15436792007) (lf 8560172030501967134728) (lf 15436792007) (lf 15436792007)) (lf 130307900137643) (lf 12885426183)))) (node (node (node (node (lf 155659) (lf 15435874315) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 837769592960401462) (lf 3288670247) (lf 3288670247)) (node (lf 43985633050636) (lf 7305577262904345001996) (lf 43985633050636) (lf 43985633050636)) (lf 7584211023)) (node (node (lf 112161729912964) (lf 8265105201110486532124) (lf 112161729912964) (lf 112161729912964)) (node (lf 130303739076749) (lf 8486421113790339317824) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 8781541968785162420236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16712130743)) (node (node (lf 12282159251) (lf 136350717116456) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 8855473095452583051340) (lf 1499191) (lf 1499191)) (node (lf 14832738461) (lf 8781650062872800903194) (lf 14832738461) (lf 14832738461)) (lf 3227943)) (node (node (lf 10625612834976808796176) (lf 9150548925446248644652) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691323553) (lf 5903651732698609958920) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805324288199) (lf 7969849220534656024624) (lf 135805324288199) (lf 135805324288199)) (lf 819747494782369803))) (node (node (node (lf 1409359877) (lf 128649974808587) (lf 1409359877) (lf 1409359877)) (node (lf 3837138962656239321096) (lf 136351656640566) (lf 3837138962656239321096) (lf 3837138962656239321096)) (node (lf 8707854107422429315212) (lf 7674539165976971395084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129789796400)) (node (node (lf 5435957257) (lf 7822194198753371848744) (lf 5435957257) (lf 5435957257)) (node (lf 1071961176731369638) (lf 1080969471202197568) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 119311441649815) (lf 8560036929110215540756) (lf 119311441649815) (lf 119311441649815)) (lf 2007277)) (node (node (lf 118757994446996) (lf 8855446054063609479208) (lf 118757994446996) (lf 118757994446996)) (node (lf 4362526773) (lf 9150621005030519259220) (lf 4362526773) (lf 4362526773)) (node (lf 53332622901328) (lf 6494001601647080685604) (lf 53332622901328) (lf 53332622901328)) (lf 3227961)) (node (node (lf 15235063971) (lf 102266661453876) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 8560027915313891016712) (lf 15235342531) (lf 15235342531)) (node (lf 66528037642343) (lf 8560262132181328658494) (lf 66528037642343) (lf 66528037642343)) (lf 11543085063))) (node (node (node (lf 11074183301) (lf 7084324429206577840156) (lf 11074183301) (lf 11074183301)) (node (lf 1044931881915941000) (lf 864793389747929146) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12396644407632502292496) (lf 7453223273088327909388) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 974947)) (node (node (lf 7748434236364146507923) (lf 9150395800859894513704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460905) (lf 126458065109076) (lf 12953460905) (lf 12953460905)) (node (lf 66526963769429) (lf 8781623039076013375510) (lf 66526963769429) (lf 66526963769429)) (lf 3211529)) (node (node (lf 15944730714125) (lf 810742497637990444) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 9150621011627589025888) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 8560172045895129923620) (lf 7181475939) (lf 7181475939)) (lf 3293511)) (node (node (lf 99517145063587) (lf 123157382692916) (lf 99517145063587) (lf 99517145063587)) (node (lf 116561454579844) (lf 8560054936911655288840) (lf 116561454579844) (lf 116561454579844)) (lf 1117024664621465768) (lf 1008906378532012043))) (node (node (node (lf 106507) (lf 7822284264148849655836) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 1035930175722520634) (lf 26941055131685) (lf 26941055131685)) (node (lf 1761491) (lf 7674638245168773726220) (lf 1761491) (lf 1761491)) (lf 2040053)) (node (node (lf 12147990677) (lf 7822284270745919422504) (lf 12147990677) (lf 12147990677)) (node (lf 12148170899) (lf 15704342628) (lf 12148170899) (lf 12148170899)) (node (lf 14966939803) (lf 8191120065332397817882) (lf 14966939803) (lf 14966939803)) (lf 3211543)) (node (node (lf 990879889489084556) (lf 112161729380396) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362592311) (lf 6051162634893771505672) (lf 4362592311) (lf 4362592311)) (node (lf 55531914428452) (lf 8781587019075087368230) (lf 55531914428452) (lf 55531914428452)) (lf 3309929)) (node (node (lf 88859811120682653817520134) (lf 8265105214304626065460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291179273090748661770) (lf 7969930263337716285448) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1071986469458690218) (lf 954868679756480523)))) (node (node (node (node (lf 548883) (lf 16643981323) (lf 548883) (lf 548883)) (node (lf 7046766631) (lf 7896071254737473241142) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082829) (lf 8191020978444014092300) (lf 114912724082829) (lf 114912724082829)) (lf 13503521126143666995278)) (node (node (lf 253969) (lf 9150593952646429409308) (lf 253969) (lf 253969)) (node (lf 1062944631225090188) (lf 8265096213702441074752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1761367) (lf 8781559983183671934988) (lf 1761367) (lf 1761367)) (lf 1117028512710705334)) (node (node (lf 117659959222418) (lf 8265096200508301541416) (lf 117659959222418) (lf 117659959222418)) (node (lf 7986405415) (lf 963886875201421396) (lf 7986405415) (lf 7986405415)) (node (lf 6510338127) (lf 7969741125347505913888) (lf 6510338127) (lf 6510338127)) (lf 3162411)) (node (node (lf 12953329821) (lf 1080958476085919788) (lf 12953329821) (lf 12953329821)) (node (lf 106115624206496) (lf 6493947543058389352456) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407143297191) (lf 8560226095687728234544) (lf 131407143297191) (lf 131407143297191)) (lf 11274616843))) (node (node (node (lf 2483134469) (lf 1117021358502264843) (lf 2483134469) (lf 2483134469)) (node (lf 97318121824393) (lf 954863183272247350) (lf 97318121824393) (lf 97318121824393)) (node (lf 6376005711) (lf 6051252709085342334988) (lf 6376005711) (lf 6376005711)) (lf 132507192107185)) (node (node (lf 1204243) (lf 9150359772062875484200) (lf 1204243) (lf 1204243)) (node (lf 35737416605713) (lf 9150666030031676768320) (lf 35737416605713) (lf 35737416605713)) (node (lf 135804653068439) (lf 8560226080294565445652) (lf 135804653068439) (lf 135804653068439)) (lf 7919747166)) (node (node (lf 1269787) (lf 1116985074618499112) (lf 1269787) (lf 1269787)) (node (lf 8120705079) (lf 1008923970986836054) (lf 8120705079) (lf 8120705079)) (node (lf 123710025179345) (lf 8560036937906308562980) (lf 123710025179345) (lf 123710025179345)) (lf 3162431)) (node (node (lf 15235113123) (lf 105565196386356) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 7010510420318724866056) (lf 1613893) (lf 1613893)) (node (lf 62129454227497) (lf 8560226106682844512324) (lf 62129454227497) (lf 62129454227497)) (lf 94564711235595))) (node (node (node (lf 73735) (lf 9150359765465805717532) (lf 73735) (lf 73735)) (node (lf 10994736873683535806474) (lf 123157785346106) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 131956429430988) (lf 8781388846397831544844) (lf 131956429430988) (lf 131956429430988)) (lf 679987)) (node (node (lf 46732801122323) (lf 7822239234749645635624) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030833321) (lf 123159664394326) (lf 132503030833321) (lf 132503030833321)) (node (lf 136904298930391) (lf 7674566195271317061658) (lf 136904298930391) (lf 136904298930391)) (lf 3326217)) (node (node (lf 15944663597068) (lf 100067101294636) (lf 15944663597068) (lf 15944663597068)) (node (lf 32438948806682) (lf 1117019159478976612) (lf 32438948806682) (lf 32438948806682)) (node (lf 6913024067) (lf 6494019617145101828134) (lf 6913024067) (lf 6913024067)) (lf 3244363)) (node (node (lf 99517145063557) (lf 131953475846196) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736546106338197510) (lf 7674638242969750470664) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 136355549880488) (lf 1116992771199516683))) (node (node (node (lf 1155085) (lf 116558702215196) (lf 1155085) (lf 1155085)) (node (lf 216197523944275980) (lf 9150639005135377612858) (lf 216197523944275980) (lf 216197523944275980)) (node (lf 1728659) (lf 8781442889593360089100) (lf 1728659) (lf 1728659)) (lf 991351)) (node (node (lf 14295670933) (lf 8486367057400671240232) (lf 14295670933) (lf 14295670933)) (node (lf 12550824099) (lf 131956831289446) (lf 12550824099) (lf 12550824099)) (node (lf 122060556288154) (lf 8191147086930162090010) (lf 122060556288154) (lf 122060556288154)) (lf 3195163)) (node (node (lf 2214846487) (lf 11543543852) (lf 2214846487) (lf 2214846487)) (node (lf 11732417495893935570974) (lf 8781280757807751200776) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 61029942616135) (lf 7969786166841337839658) (lf 61029942616135) (lf 61029942616135)) (lf 3309935)) (node (node (lf 127004935774371) (lf 1008905279289163828) (lf 127004935774371) (lf 127004935774371)) (node (lf 129206375243971) (lf 8781623031379431981064) (lf 129206375243971) (lf 129206375243971)) (lf 16175177963) (lf 105559827677195)))) (node (node (node (node (lf 1335429) (lf 963886874261880843) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 112162400469046) (lf 57727649128485) (lf 57727649128485)) (node (lf 121510062301325) (lf 8781325796003048243212) (lf 121510062301325) (lf 121510062301325)) (lf 16040943847)) (node (node (lf 647199) (lf 8855473069064303984668) (lf 647199) (lf 647199)) (node (lf 1564849) (lf 9150539929242110165056) (lf 1564849) (lf 1564849)) (node (lf 47834326425623) (lf 8560262104693537964044) (lf 47834326425623) (lf 47834326425623)) (lf 8121032793)) (node (node (lf 10805764233) (lf 9150539916047970631720) (lf 10805764233) (lf 10805764233)) (node (lf 100617327796375) (lf 1008922871475208276) (lf 100617327796375) (lf 100617327796375)) (node (lf 12913153249393488019486) (lf 7969786161343779700768) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3178801)) (node (node (lf 123158188531868) (lf 8855491092258906521644) (lf 123158188531868) (lf 123158188531868)) (node (lf 5033730115) (lf 8559982879317617229832) (lf 5033730115) (lf 5033730115)) (node (lf 8781695141208057757862) (lf 8781695110963702595632) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 1080956277062172683))) (node (node (node (lf 4630814725) (lf 6715371533333206204444) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289445) (lf 9150548930943806783542) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449731147) (lf 7453205258689818394636) (lf 7449731147) (lf 7449731147)) (lf 132507057856689)) (node (node (lf 10134659219) (lf 7527082322370501181480) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132547092496) (lf 13691027532) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9076798002144061571222) (lf 7969741119849947774998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3187075)) (node (node (lf 102814874558611) (lf 8855491090059883266088) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120606761) (lf 1117010363385938006) (lf 8120606761) (lf 8120606761)) (node (lf 123709890896033) (lf 7453277329477995986980) (lf 123709890896033) (lf 123709890896033)) (lf 3350935)) (node (node (lf 29140078370853) (lf 864790091213045812) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042021381) (lf 7674593206973476683784) (lf 55531042021381) (lf 55531042021381)) (node (lf 13282196222757368004648) (lf 8560262136579375169606) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 864790088797028363))) (node (node (node (lf 1122313) (lf 8486313007608072929308) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 131953878499386) (lf 102815948431523) (lf 102815948431523)) (node (lf 1728595) (lf 8560036924712169029644) (lf 1728595) (lf 1728595)) (lf 2007219)) (node (node (lf 10182836931262867980292) (lf 8855256902879259574312) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466419) (lf 131955757547606) (lf 1466419) (lf 1466419)) (node (lf 15101272277) (lf 7010510430214329516058) (lf 15101272277) (lf 15101272277)) (lf 3211535)) (node (node (lf 121506840682651) (lf 7822257251347178405932) (lf 121506840682651) (lf 121506840682651)) (node (lf 104466155454618) (lf 9150639029324633423974) (lf 104466155454618) (lf 104466155454618)) (node (lf 15504007331) (lf 8560081975002093977638) (lf 15504007331) (lf 15504007331)) (lf 3211601)) (node (node (lf 774711505958748292) (lf 8855355988668131672116) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127008023044291) (lf 7969849198544423469064) (lf 127008023044291) (lf 127008023044291)) (lf 60480320978986) (lf 102261292744715))) (node (node (node (lf 81000833945388945089052676) (lf 126454307012636) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26391299260428) (lf 123158187999296) (lf 26391299260428) (lf 26391299260428)) (node (lf 48933972254741) (lf 7969849200743446724620) (lf 48933972254741) (lf 48933972254741)) (lf 974951)) (node (node (lf 117110136283269) (lf 112161460944936) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557187605) (lf 136355548954736) (lf 3557187605) (lf 3557187605)) (node (lf 1810645) (lf 7674701303260138422298) (lf 1810645) (lf 1810645)) (lf 3178785)) (node (node (lf 4228112411) (lf 918828888695078956) (lf 4228112411) (lf 4228112411)) (node (lf 12819325111) (lf 5682272789415183171592) (lf 12819325111) (lf 12819325111)) (node (lf 4353927054535982596166) (lf 8191210146121038413866) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 3219847)) (node (node (lf 127005875298467) (lf 1080962874132430900) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 5682263784414951669772) (lf 1679437) (lf 1679437)) (lf 16175177901) (lf 13690830855))))) (node (node (node (node (node (lf 155653) (lf 15033171979) (lf 155653) (lf 155653)) (node (lf 2751782949) (lf 7084387493895012302902) (lf 2751782949) (lf 2751782949)) (node (lf 43985633099844) (lf 6493920523659648335884) (lf 43985633099844) (lf 43985633099844)) (lf 7584211051)) (node (node (lf 112711552966797) (lf 7896161312436369653788) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 136352327729216) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 8560172032700990390284) (lf 117112149942421) (lf 117112149942421)) (lf 7986667575)) (node (node (lf 10256777044238822162438) (lf 126455112319016) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 134152566751380) (lf 9150593979034708475980) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101304989) (lf 8191246166121964421146) (lf 15101304989) (lf 15101304989)) (lf 3309861)) (node (node (lf 1318945) (lf 9150539918246993887276) (lf 1318945) (lf 1318945)) (node (lf 35738356162593) (lf 6493929528659879837704) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608643239) (lf 8560262121186212380714) (lf 128108608643239) (lf 128108608643239)) (lf 1053928081825431563))) (node (node (node (lf 106663500726404) (lf 1053965465221333003) (lf 106663500726404) (lf 106663500726404)) (node (lf 7046832169) (lf 126456051843126) (lf 7046832169) (lf 7046832169)) (node (lf 8117504253868195217548) (lf 6493947545257412608012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129856716849)) (node (node (lf 5435957261) (lf 6715389554328785485864) (lf 5435957261) (lf 5435957261)) (node (lf 1564839) (lf 9150593972437638709312) (lf 1564839) (lf 1564839)) (node (lf 4353854987594686316566) (lf 7231844334202947633172) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 136905708437720)) (node (node (lf 14563844233) (lf 1008898682219397160) (lf 14563844233) (lf 14563844233)) (node (lf 1107989974220161174) (lf 1117009263874310228) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332690018337) (lf 8560262115688654241824) (lf 53332690018337) (lf 53332690018337)) (lf 3326257)) (node (node (lf 11208532131) (lf 7822239241346715402292) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 7231862342004387381256) (lf 15235326147) (lf 15235326147)) (node (lf 62129454243941) (lf 8781541996272953114686) (lf 62129454243941) (lf 62129454243941)) (lf 837764092583575563))) (node (node (node (lf 10000375941) (lf 8486258964412544385052) (lf 10000375941) (lf 10000375941)) (node (lf 8560081976655523119240) (lf 9150620988537844842550) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62128917192783) (lf 6493992581253686394892) (lf 62128917192783) (lf 62128917192783)) (lf 1085498367919390896)) (node (node (lf 14161207443) (lf 8486313014205142695976) (lf 14161207443) (lf 14161207443)) (node (lf 11879686313) (lf 117661971955796) (lf 11879686313) (lf 11879686313)) (node (lf 53332287348821) (lf 7969876227838769135638) (lf 53332287348821) (lf 53332287348821)) (lf 3318163)) (node (node (lf 1286173) (lf 98967589650476) (lf 1286173) (lf 1286173)) (node (lf 1405189058732671016) (lf 1053965465221365856) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 1013430876934635680) (lf 7674701308757696561188) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3211591)) (node (node (lf 55528894275589) (lf 112162266251316) (lf 55528894275589) (lf 55528894275589)) (node (lf 116561924366530) (lf 6494019600652427411464) (lf 116561924366530) (lf 116561924366530)) (node (lf 136904835915945) (lf 8781623070961850581072) (lf 136904835915945) (lf 136904835915945)) (lf 837769590141796363))) (node (node (node (lf 1188972292932182022) (lf 9150404801462079504412) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 129205167022243) (lf 9150548933142830039098) (lf 129205167022243) (lf 129205167022243)) (node (lf 1745107) (lf 8191120057635816423436) (lf 1745107) (lf 1745107)) (lf 1859763)) (node (node (lf 99516339626131) (lf 9150422822457658785832) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 131956428636256) (lf 12282405043) (lf 12282405043)) (node (lf 14967087259) (lf 7010528444612839030810) (lf 14967087259) (lf 14967087259)) (lf 3227925)) (node (node (lf 121506572181645) (lf 864785693166534700) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356244535) (lf 5460866824533992112136) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731139018789) (lf 7674728331454972461094) (lf 57731139018789) (lf 57731139018789)) (lf 3318163)) (node (node (lf 56628540153895) (lf 8486457135990288580660) (lf 56628540153895) (lf 56628540153895)) (node (lf 126458200121538) (lf 8781532959386884407304) (lf 126458200121538) (lf 126458200121538)) (lf 131407411765419) (lf 12885426187)))) (node (node (node (node (lf 286731) (lf 15704342539) (lf 286731) (lf 286731)) (node (lf 26940786663433) (lf 9150422830154240180278) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082885) (lf 7453151215494289850380) (lf 114912724082885) (lf 114912724082885)) (lf 7449960551)) (node (node (lf 112161730035853) (lf 8486466129995403804700) (lf 112161730035853) (lf 112161730035853)) (node (lf 792728653582860428) (lf 8855355995265201438784) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9002984002601856041108) (lf 7969903243938975268876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577781975)) (node (node (lf 14429642899) (lf 8265060171711282511912) (lf 14429642899) (lf 14429642899)) (node (lf 4228309031) (lf 9150621000632472748108) (lf 4228309031) (lf 4228309031)) (node (lf 1826911) (lf 6125057710773940551712) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 10625756950164884652048) (lf 1008900881242652716) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115624206496) (lf 6051225685288554807304) (lf 106115624206496) (lf 106115624206496)) (node (lf 128108608413863) (lf 8560145030894435418160) (lf 128108608413863) (lf 128108608413863)) (lf 837761893560287243))) (node (node (node (lf 2483101701) (lf 131948912345099) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824421) (lf 918834386253217846) (lf 97318121824421) (lf 97318121824421)) (node (lf 8707854109071898083468) (lf 7969687071156861091852) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129789599792)) (node (node (lf 3288604689) (lf 7895981175048344272936) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 1116998268758032448) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 7453250299084138692628) (lf 118211661586583) (lf 118211661586583)) (lf 1941725)) (node (node (lf 118757323341960) (lf 9150593959243499175976) (lf 118757323341960) (lf 118757323341960)) (node (lf 3691421737) (lf 8855491114249139077204) (lf 3691421737) (lf 3691421737)) (node (lf 53332622901280) (lf 7231871364596804927524) (lf 53332622901280) (lf 53332622901280)) (lf 3277113)) (node (node (lf 12013854883) (lf 837768493448773684) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 8781388844198808289288) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243881) (lf 8781623061066245931070) (lf 62129454243881) (lf 62129454243881)) (lf 11543085067))) (node (node (node (lf 13221666949) (lf 94568469331996) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 9150449853951027707962) (lf 1400875) (lf 1400875)) (node (lf 12396716465226540220432) (lf 7674584201973245181964) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 974899)) (node (node (lf 1220629) (lf 6863008542915004121128) (lf 1220629) (lf 1220629)) (node (lf 16174686377) (lf 128657088397396) (lf 16174686377) (lf 16174686377)) (node (lf 123709622509781) (lf 8781695096670051434518) (lf 123709622509781) (lf 123709622509781)) (lf 3227913)) (node (node (lf 18143888187405) (lf 9150395803058917769260) (lf 18143888187405) (lf 18143888187405)) (node (lf 34088820293674) (lf 9150639026026098540640) (lf 34088820293674) (lf 34088820293674)) (node (lf 6778806339) (lf 8560226089090658467876) (lf 6778806339) (lf 6778806339)) (lf 3342663)) (node (node (lf 99517413499043) (lf 12080414772) (lf 99517413499043) (lf 99517413499043)) (node (lf 116561924366468) (lf 7231916385199915925512) (lf 116561924366468) (lf 116561924366468)) (lf 131957033582760) (lf 100062269456395))) (node (node (node (lf 221195) (lf 8486367050803601473564) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 1080966172667314234) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 7969786150348663422988) (lf 14430134467) (lf 14430134467)) (lf 2007253)) (node (node (lf 14295474325) (lf 7896071247040891846696) (lf 14295474325) (lf 14295474325)) (node (lf 12550856883) (lf 16107044964) (lf 12550856883) (lf 12550856883)) (node (lf 14161633435) (lf 8781415875692177211418) (lf 14161633435) (lf 14161633435)) (lf 3227927)) (node (node (lf 990878240020267148) (lf 116559775957036) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592287) (lf 6124949611188743929864) (lf 4362592287) (lf 4362592287)) (node (lf 57181383196708) (lf 8560262118987189125158) (lf 57181383196708) (lf 57181383196708)) (lf 3342697)) (node (node (lf 10847144912192706764806) (lf 963869283015376948) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12175328513094859710474) (lf 8560226073697495678984) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 1071986469458493610) (lf 963875879145439243)))) (node (node (node (node (lf 548899) (lf 1008918473160097803) (lf 548899) (lf 548899)) (node (lf 57727112241161) (lf 864791190724673590) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793849485) (lf 8559955859918876213260) (lf 121509793849485) (lf 121509793849485)) (lf 132507192090855)) (node (node (lf 647185) (lf 1035913683048103964) (lf 647185) (lf 647185)) (node (lf 1062946280693858444) (lf 954868680830386240) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775721031) (lf 8191291194421656813580) (lf 52232775721031) (lf 52232775721031)) (lf 2039929)) (node (node (lf 10805764245) (lf 954855486690852904) (lf 10805764245) (lf 10805764245)) (node (lf 34638307581975) (lf 8486466160781729382484) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338079) (lf 8560036935707285307424) (lf 6510338079) (lf 6510338079)) (lf 3195179)) (node (node (lf 15100813469) (lf 1116987273641754668) (lf 15100813469) (lf 15100813469)) (node (lf 12953452704) (lf 7305604282303086018568) (lf 12953452704) (lf 12953452704)) (node (lf 135805189808295) (lf 8191327243009885143088) (lf 135805189808295) (lf 135805189808295)) (lf 1008898681950502923))) (node (node (node (lf 4630618117) (lf 1117024657037197323) (lf 4630618117) (lf 4630618117)) (node (lf 128104984289447) (lf 8486457137089800208438) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449747535) (lf 6125039685380314759180) (lf 7449747535) (lf 7449747535)) (lf 132507192074449)) (node (node (lf 1543675923) (lf 6715425583125804515368) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 116561923440716) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804116066455) (lf 8560262109091584475156) (lf 135804116066455) (lf 135804116066455)) (lf 7919747134)) (node (node (lf 32437673631771) (lf 8634112146776456478760) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120623145) (lf 8855446079352376918102) (lf 8120623145) (lf 8120623145)) (node (lf 123710025179297) (lf 7453250307880231714852) (lf 123710025179297) (lf 123710025179297)) (lf 3244351)) (node (node (lf 8338730055520019054755) (lf 7527136372163099492404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412128323) (lf 7231871349203642138632) (lf 46734412128323) (lf 46734412128323)) (node (lf 66527500738601) (lf 8560262135479863541828) (lf 66527500738601) (lf 66527500738601)) (lf 1116987273641295883))) (node (node (node (lf 188423) (lf 7084360458003596869660) (lf 188423) (lf 188423)) (node (lf 10994736881380117200906) (lf 12483067962) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15034097868) (lf 7010510422517748121612) (lf 15034097868) (lf 15034097868)) (lf 64877763379250)) (node (node (lf 29139004465157) (lf 8264961092519480180776) (lf 29139004465157) (lf 29139004465157)) (node (lf 132504104607917) (lf 14362116182) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101272279) (lf 6125057707475405668378) (lf 15101272279) (lf 15101272279)) (lf 3195149)) (node (node (lf 17594132365324) (lf 7822239236948668891180) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015911276699) (lf 1080992560946430052) (lf 105015911276699) (lf 105015911276699)) (node (lf 6913024035) (lf 8560054953404329705510) (lf 6913024035) (lf 6913024035)) (lf 3293515)) (node (node (lf 99517413499013) (lf 136351522422836) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504384708614) (lf 7969786148149640167432) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1925227) (lf 864793387331960843))) (node (node (node (lf 42334217707533) (lf 117658213859356) (lf 42334217707533) (lf 42334217707533)) (node (lf 26391299309604) (lf 112163071557696) (lf 26391299309604) (lf 26391299309604)) (node (lf 1744981) (lf 7305766414088694906892) (lf 1744981) (lf 1744981)) (lf 8121147495)) (node (node (lf 99516339626117) (lf 8633941009990616088616) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824083) (lf 136354877866086) (lf 12550824083) (lf 12550824083)) (node (lf 120960373571738) (lf 8560081968405024210970) (lf 120960373571738) (lf 120960373571738)) (lf 3244315)) (node (node (lf 4228128799) (lf 126455380754476) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405495) (lf 6272559592575707807752) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029942616103) (lf 8560081977201117233194) (lf 61029942616103) (lf 61029942616103)) (lf 3342703)) (node (node (lf 12282306727) (lf 8486511179185817124916) (lf 12282306727) (lf 12282306727)) (node (lf 15772262603) (lf 8781650052977196253192) (lf 15772262603) (lf 15772262603)) (lf 15906726093) (lf 1080969471201902603)))) (node (node (node (node (lf 1597573) (lf 1117009263874179079) (lf 1597573) (lf 1597573)) (node (lf 2751766537) (lf 116560447045686) (lf 2751766537) (lf 2751766537)) (node (lf 130306155323533) (lf 5903651734897633214476) (lf 130306155323533) (lf 130306155323533)) (lf 131957436268774)) (node (node (lf 9961593097067841011718) (lf 9150620974244193681436) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1958065) (lf 8265105220901695832128) (lf 1958065) (lf 1958065)) (node (lf 52232641372183) (lf 8781623033578455236620) (lf 52232641372183) (lf 52232641372183)) (lf 66528373178456)) (node (node (lf 14563942551) (lf 8265105207707556298792) (lf 14563942551) (lf 14563942551)) (node (lf 105015642742935) (lf 8486511196778003169364) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321431) (lf 7231979448788838760480) (lf 15101321431) (lf 15101321431)) (lf 3211569)) (node (node (lf 1335331) (lf 9150638997438796218412) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 8781343808202534502408) (lf 5033746499) (lf 5033746499)) (node (lf 9076843046387410583718) (lf 7674728344649111994430) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 1116985074618007559))) (node (node (node (lf 9463472261) (lf 7084306414808068325404) (lf 9463472261) (lf 9463472261)) (node (lf 128104447385737) (lf 1008906378800791606) (lf 128104447385737) (lf 128104447385737)) (node (lf 6375989319) (lf 7969714092754625363980) (lf 6375989319) (lf 6375989319)) (lf 132507057660081)) (node (node (lf 10403094675) (lf 7822230227550390878248) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333661736) (lf 126457528238156) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9076770979996205891734) (lf 7969786155846221561878) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195139)) (node (node (lf 10537361555) (lf 9150638995239772962856) (lf 10537361555) (lf 10537361555)) (node (lf 8120705065) (lf 9150621006130030886998) (lf 8120705065) (lf 8120705065)) (node (lf 1013431976714764496) (lf 7969786163542802956324) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178821)) (node (node (lf 55528357437477) (lf 8486367063997741006900) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953868503918561476612) (lf 7969741112153366380552) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13282196226605860044840) (lf 8781695123058330501190) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 12080021515))) (node (node (node (lf 9740061023700435124228) (lf 9150395794262824747036) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129204227498147) (lf 136351925076026) (lf 129204227498147) (lf 129204227498147)) (node (lf 5839167571) (lf 8781397853597086302220) (lf 5839167571) (lf 5839167571)) (lf 2023651)) (node (node (lf 10182981059645553156100) (lf 9150404808059149271080) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3691421747) (lf 136353804124246) (lf 3691421747) (lf 3691421747)) (node (lf 16711885013) (lf 7453232287984164061210) (lf 16711885013) (lf 16711885013)) (lf 3244303)) (node (node (lf 86322065875085) (lf 837764095402262572) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466155389082) (lf 9150666050922397696102) (lf 104466155389082) (lf 104466155389082)) (node (lf 15772442819) (lf 8781442903887011250214) (lf 15772442819) (lf 15772442819)) (lf 3244369)) (node (node (lf 810740302977712260) (lf 9150503893848021368884) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14362927298) (lf 8560145008904202862600) (lf 14362927298) (lf 14362927298)) (lf 60480320782378) (lf 1053944574500093963))) (node (node (node (lf 81000834017446539126980612) (lf 131951865233436) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 12885721152) (lf 97318390292621) (lf 97318390292621)) (node (lf 48384216547396) (lf 8191210129628363997196) (lf 48384216547396) (lf 48384216547396)) (lf 974935)) (node (node (lf 7822230220957683957892) (lf 116559507521576) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557072917) (lf 8486457149184428113996) (lf 3557072917) (lf 3557072917)) (node (lf 1810637) (lf 7969849208440028119066) (lf 1810637) (lf 1810637)) (lf 3244321)) (node (node (lf 6375596059) (lf 7896161321232462676012) (lf 6375596059) (lf 6375596059)) (node (lf 105565935583414) (lf 5903633718300100444168) (lf 105565935583414) (lf 105565935583414)) (node (lf 4353927054535982596134) (lf 8781505956480817807402) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 837755296490422283)) (node (node (lf 15503646887) (lf 1116991671688265780) (lf 15503646887) (lf 15503646887)) (node (lf 44535388921925) (lf 5903624713299868942348) (lf 44535388921925) (lf 44535388921925)) (lf 15906480301) (lf 13690830859))))) (node (node (node (node (node (lf 286725) (lf 819207) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 102266795671606) (lf 22542605918217) (lf 22542605918217)) (node (lf 43985633099788) (lf 7010429357724455305228) (lf 43985633099788) (lf 43985633099788)) (lf 62129856929871)) (node (node (lf 94568470126724) (lf 8265096193911231774748) (lf 94568470126724) (lf 94568470126724)) (node (lf 130304007577765) (lf 7822338327135587500096) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307415701) (lf 7453376395475658784780) (lf 119311307415701) (lf 119311307415701)) (lf 16712130791)) (node (node (lf 10256777044239291965446) (lf 128654135607336) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1098977826827436180) (lf 1053954470105088076) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832804045) (lf 8191291202118238208026) (lf 14832804045) (lf 14832804045)) (lf 3162407)) (node (node (lf 53328528793629) (lf 8265105209906579554348) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362477601) (lf 7231799291609604079624) (lf 4362477601) (lf 4362477601)) (node (lf 135805726957799) (lf 8781695107665167712298) (lf 135805726957799) (lf 135805726957799)) (lf 1116978477548142603))) (node (node (node (lf 1089541) (lf 1080987063388209163) (lf 1089541) (lf 1089541)) (node (lf 57727649128457) (lf 128655075131446) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707800064226900869260) (lf 7231817308207136849932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129454063665)) (node (node (lf 2214731785) (lf 7084324435803647606824) (lf 2214731785) (lf 2214731785)) (node (lf 1958055) (lf 1035933474257403968) (lf 1958055) (lf 1958055)) (node (lf 122610110881991) (lf 7453223277486374420500) (lf 122610110881991) (lf 122610110881991)) (lf 1121531563521933528)) (node (node (lf 14563942537) (lf 8486511172588747358248) (lf 14563942537) (lf 14563942537)) (node (lf 1107986125593821334) (lf 8634112170965712289876) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332689952801) (lf 8781623044573571514400) (lf 53332689952801) (lf 53332689952801)) (lf 3178809)) (node (node (lf 11476967587) (lf 8264961099116549947444) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 7453223270889304653832) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 7969903271426765963326) (lf 66527500755045) (lf 66527500755045)) (lf 864785690750451719))) (node (node (node (lf 11074117765) (lf 9150341751067296202780) (lf 11074117765) (lf 11074117765)) (node (lf 1044928033423917192) (lf 105565599039546) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192781) (lf 7231862344203410636812) (lf 62128917192781) (lf 62128917192781)) (lf 1085498367650955440)) (node (node (lf 12013756563) (lf 8633886966795087544360) (lf 12013756563) (lf 12013756563)) (node (lf 12953460909) (lf 123159530176596) (lf 12953460909) (lf 12953460909)) (node (lf 66526426882133) (lf 8560199059796312801302) (lf 66526426882133) (lf 66526426882133)) (lf 3326211)) (node (node (lf 18143888236565) (lf 7896017206044386557996) (lf 18143888236565) (lf 18143888236565)) (node (lf 1405189058732654632) (lf 1080987063388242016) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1859683) (lf 7969849213937586257956) (lf 1859683) (lf 1859683)) (lf 3227975)) (node (node (lf 88253503491431971867082756) (lf 116560312827956) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 954875284410613892) (lf 7453250292487068925960) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136905372803241) (lf 8781695128555888640080) (lf 136905372803241) (lf 136905372803241)) (lf 864791188308672523))) (node (node (node (lf 11342520453) (lf 9150422815860589019164) (lf 11342520453) (lf 11342520453)) (node (lf 1053944578930204834) (lf 1008908577824047162) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14295916739) (lf 8560054939110678544396) (lf 14295916739) (lf 14295916739)) (lf 1728691)) (node (node (lf 117110136283283) (lf 105564391079976) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550840499) (lf 136354475212896) (lf 12550840499) (lf 12550840499)) (node (lf 14832787611) (lf 7453250302382673575962) (lf 14832787611) (lf 14832787611)) (lf 3293461)) (node (node (lf 720662262378037388) (lf 8486367059599694495788) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356244511) (lf 5534653800828964536328) (lf 35738356244511) (lf 35738356244511)) (node (lf 57181383442500) (lf 7969876236634862157862) (lf 57181383442500) (lf 57181383442500)) (lf 3178857)) (node (node (lf 10846928731713944436742) (lf 8855392017465150701620) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1663051) (lf 8781541966586139164680) (lf 1663051) (lf 1663051)) (lf 129207851638955) (lf 918839882200645639)))) (node (node (node (node (lf 548875) (lf 16107044875) (lf 548875) (lf 548875)) (node (lf 57727649128487) (lf 105565330604086) (lf 57727649128487) (lf 57727649128487)) (node (lf 121510062301387) (lf 7674512144379207122956) (lf 121510062301387) (lf 121510062301387)) (lf 61030076833871)) (node (node (lf 918828892453707908) (lf 1008892085149630492) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062946280693907620) (lf 9150503900445091135552) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002017000365523092) (lf 8191264172823892541452) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577781943)) (node (node (lf 14429905047) (lf 9150503887250951602216) (lf 14429905047) (lf 14429905047)) (node (lf 4228309015) (lf 9150639015030982262860) (lf 4228309015) (lf 4228309015)) (node (lf 6510338135) (lf 7453223284083444187168) (lf 6510338135) (lf 6510338135)) (lf 3309863)) (node (node (lf 87046201075363972919820304) (lf 8634085127377715462188) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953567408) (lf 6125012661583527231496) (lf 12953567408) (lf 12953567408)) (node (lf 131407143526567) (lf 7969876242132420296752) (lf 131407143526567) (lf 131407143526567)) (lf 864783491727163403))) (node (node (node (lf 4630585349) (lf 136347495727115) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 7896161326730020814902) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465227) (lf 8191048000041778364428) (lf 5436465227) (lf 5436465227)) (lf 62129386946608)) (node (node (lf 5436088337) (lf 8264916056523206393896) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605737) (lf 9150620994035402981440) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804653068487) (lf 8560081965106489327636) (lf 135804653068487) (lf 135804653068487)) (lf 16376496348)) (node (node (lf 118757994446984) (lf 1035920280117870632) (lf 118757994446984) (lf 118757994446984)) (node (lf 8120623157) (lf 9150639019429028773972) (lf 8120623157) (lf 8120623157)) (node (lf 53332622835744) (lf 7453232293481722200100) (lf 53332622835744) (lf 53332622835744)) (lf 3309881)) (node (node (lf 15235080355) (lf 8486340042399976734772) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 6272640657369000624136) (lf 15235375299) (lf 15235375299)) (node (lf 66527500754985) (lf 8781695118660283990078) (lf 66527500754985) (lf 66527500754985)) (lf 918828887084204043))) (node (node (node (lf 13221798021) (lf 774704904525938716) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 116560715481146) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396716473473078771728) (lf 7969732107153134878732) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 811091)) (node (node (lf 29139004465171) (lf 7084369471799921393704) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174817457) (lf 131955623329876) (lf 16174817457) (lf 16174817457)) (node (lf 136903762043093) (lf 6272613645666841002010) (lf 136903762043093) (lf 136903762043093)) (lf 3260681)) (node (node (lf 17594132414484) (lf 6863008545114027376684) (lf 17594132414484) (lf 17594132414484)) (node (lf 34088820293658) (lf 9150666047623862812768) (lf 34088820293658) (lf 34088820293658)) (node (lf 6778806307) (lf 8560262117887677497380) (lf 6778806307) (lf 6778806307)) (lf 3162443)) (node (node (lf 99517413531813) (lf 126455917625396) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 7305703361494888349704) (lf 1630279) (lf 1630279)) (lf 136355080093864) (lf 1053942375476805643))) (node (node (node (lf 352267) (lf 9150449837458353291292) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 1116994970223149114) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 8191147079233580695564) (lf 14430134419) (lf 14430134419)) (lf 2007221)) (node (node (lf 12147925125) (lf 8265006128515753967656) (lf 12147925125) (lf 12147925125)) (node (lf 12282388643) (lf 16643981412) (lf 12282388643) (lf 12282388643)) (node (lf 122060556353738) (lf 7674638252865355120666) (lf 122060556353738) (lf 122060556353738)) (lf 3277079)) (node (node (lf 990879889489035404) (lf 117659287601196) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4228341815) (lf 6493884492663606050824) (lf 4228341815) (lf 4228341815)) (node (lf 1892455) (lf 8781623047872106397734) (lf 1892455) (lf 1892455)) (lf 3162479)) (node (node (lf 10847144912192639614982) (lf 8486466143189543338036) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175328513094792527882) (lf 8781587002582412951560) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1062978719843958954) (lf 1008911876090232839)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112156897542155) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 8855301946572114755638) (lf 3288670245) (lf 3288670245)) (node (lf 130305886871693) (lf 8781316788803793485836) (lf 130305886871693) (lf 130305886871693)) (lf 16175194347)) (node (node (lf 253963) (lf 1116978477548732444) (lf 253963) (lf 253963)) (node (lf 1450155) (lf 8486457142587358347328) (lf 1450155) (lf 1450155)) (node (lf 52232775720983) (lf 8560226075896518934540) (lf 52232775720983) (lf 52232775720983)) (lf 8121147497)) (node (node (lf 10134659209) (lf 8486457129393218813992) (lf 10134659209) (lf 10134659209)) (node (lf 4353710854812276670486) (lf 8855401042256591503444) (lf 4353710854812276670486) (lf 4353710854812276670486)) (node (lf 6376054863) (lf 8781397864592202580000) (lf 6376054863) (lf 6376054863)) (lf 3244331)) (node (node (lf 123708011454621) (lf 8634112148975479734316) (lf 123708011454621) (lf 123708011454621)) (node (lf 1597507) (lf 7674539163777948139528) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394310) (lf 8560262124484747264048) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 92365687947275))) (node (node (node (lf 2483200005) (lf 6346436651858344083484) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402121) (lf 8855392018564662329398) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302214727) (lf 6493974566855176880140) (lf 5302214727) (lf 5302214727)) (lf 132507192074417)) (node (node (lf 1812111379) (lf 7084360464600666636328) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446953) (lf 117661435084876) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002144061571270) (lf 8781695095570539806740) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7919616062)) (node (node (lf 32437539397651) (lf 8855473075661373751336) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362510377) (lf 1035945568885309526) (lf 4362510377) (lf 4362510377)) (node (lf 123710025113761) (lf 7969759141945038684196) (lf 123710025113761) (lf 123710025113761)) (lf 3277119)) (node (node (lf 1351717) (lf 7822284277342989189172) (lf 1351717) (lf 1351717)) (node (lf 55531042021443) (lf 7305658325498614562824) (lf 55531042021443) (lf 55531042021443)) (node (lf 66528037642281) (lf 8781695121958818873412) (lf 66528037642281) (lf 66528037642281)) (lf 819754091852234763))) (node (node (node (lf 319495) (lf 98966515908636) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 126456320278586) (lf 12550774955) (lf 12550774955)) (node (lf 16107839692) (lf 7453232280287582666764) (lf 16107839692) (lf 16107839692)) (lf 2007267)) (node (node (lf 46731190509573) (lf 819747497869492264) (lf 46731190509573) (lf 46731190509573)) (node (lf 132504104607913) (lf 126458199326806) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711885015) (lf 7453223280784909303834) (lf 16711885015) (lf 16711885015)) (lf 3244301)) (node (node (lf 88521223397525) (lf 7084387488397454164012) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911211163) (lf 1117021358502264932) (lf 105015911211163) (lf 105015911211163)) (node (lf 15772475619) (lf 7453277330577507614758) (lf 15772475619) (lf 15772475619)) (lf 3342667)) (node (node (lf 6641602578041397330052) (lf 918833286741590068) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736550504854511622) (lf 8560081958509419560968) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 61030076604459) (lf 954865381221548043))) (node (node (node (lf 42334217805837) (lf 123155772080156) (lf 42334217805837) (lf 42334217805837)) (node (lf 26391299309580) (lf 116561118134336) (lf 26391299309580) (lf 26391299309580)) (node (lf 48933972369477) (lf 7453340366678639755276) (lf 48933972369477) (lf 48933972369477)) (lf 8121147479)) (node (node (lf 117108525670533) (lf 8855301938875533361192) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 131957099724906) (lf 1482805) (lf 1482805)) (node (lf 122059885199514) (lf 7305766421785276301338) (lf 122059885199514) (lf 122059885199514)) (lf 3277083)) (node (node (lf 6375612447) (lf 131952938975276) (lf 6375612447) (lf 6375612447)) (node (lf 12953575611) (lf 6493920521460625080328) (lf 12953575611) (lf 12953575611)) (node (lf 57731273252903) (lf 7453340383171314171946) (lf 57731273252903) (lf 57731273252903)) (lf 3252619)) (node (node (lf 15503532199) (lf 8855446060660679245876) (lf 15503532199) (lf 15503532199)) (node (lf 15772246211) (lf 8781695088973470040072) (lf 15772246211) (lf 15772246211)) (lf 15906726061) (lf 1116998268757737479)))) (node (node (node (node (lf 1335443) (lf 1117009263874179083) (lf 1335443) (lf 1335443)) (node (lf 7046766629) (lf 117659958689846) (lf 7046766629) (lf 7046766629)) (node (lf 121509793800333) (lf 6051225687487578062860) (lf 121509793800333) (lf 121509793800333)) (lf 1974385)) (node (node (lf 1140957193) (lf 9150638988642703196188) (lf 1140957193) (lf 1140957193)) (node (lf 1400999) (lf 963875880085143616) (lf 1400999) (lf 1400999)) (node (lf 4353854988144777773126) (lf 8781650055176219508748) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 136905775456473)) (node (node (lf 14563860617) (lf 963862685945610280) (lf 14563860617) (lf 14563860617)) (node (lf 135802505322647) (lf 8855446078252865290324) (lf 135802505322647) (lf 135802505322647)) (node (lf 15034212566) (lf 7969849211738563002400) (lf 15034212566) (lf 15034212566)) (lf 3244337)) (node (node (lf 2617548835) (lf 9150666019036560490540) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 6125039683181291503624) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266164902) (lf 7969876249829001691198) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1116985074618007563))) (node (node (node (lf 10000343173) (lf 92369446043676) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289417) (lf 1035927976699265078) (lf 128104984289417) (lf 128104984289417)) (node (lf 7449731143) (lf 8781370831999322030092) (lf 7449731143) (lf 7449731143)) (lf 132506789224625)) (node (node (lf 14161191059) (lf 7896017203845363302440) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914660876304) (lf 128656551526476) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798002144061472918) (lf 7969849206241004863510) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227907)) (node (node (lf 12550643867) (lf 9150666016837537234984) (lf 12550643867) (lf 12550643867)) (node (lf 1405158271735988264) (lf 9150639020528540401750) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1013431976714764448) (lf 8560081973902582349860) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3195205)) (node (node (lf 55528894308389) (lf 8633941016587685855284) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940561512599404548) (lf 8191102041038283653128) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196226605860028456) (lf 8560262138778398425162) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 98962757812235))) (node (node (node (lf 1188959098322862084) (lf 7084369465202851627036) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129205167038635) (lf 918836585276473402) (lf 129205167038635) (lf 129205167038635)) (node (lf 5839151171) (lf 7305676342096147333132) (lf 5839151171) (lf 5839151171)) (lf 2023635)) (node (node (lf 10537312403) (lf 7084387486198430908456) (lf 10537312403) (lf 10537312403)) (node (lf 3959857203) (lf 15033204832) (lf 3959857203) (lf 3959857203)) (node (lf 16711950553) (lf 8191102050933888303130) (lf 16711950553) (lf 16711950553)) (lf 3260687)) (node (node (lf 121506572230797) (lf 9150422824656682041388) (lf 121506572230797) (lf 121506572230797)) (node (lf 102816283967642) (lf 9150666053121420951658) (lf 102816283967642) (lf 102816283967642)) (node (lf 15772442787) (lf 7453340380972290916390) (lf 15772442787) (lf 15772442787)) (lf 3293521)) (node (node (lf 810742502000967812) (lf 7896161325630509187124) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15436669122) (lf 8781505937789120135176) (lf 15436669122) (lf 15436669122)) (lf 58830449360938) (lf 1080966172666970123))) (node (node (node (lf 95118293049477) (lf 136349911810076) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577771) (lf 126456722931776) (lf 130304007577771) (lf 130304007577771)) (node (lf 48384216547348) (lf 8781505939988143390732) (lf 48384216547348) (lf 48384216547348)) (lf 974903)) (node (node (lf 1237015) (lf 117659019165736) (lf 1237015) (lf 1237015)) (node (lf 29140413874196) (lf 9150539935839179931724) (lf 29140413874196) (lf 29140413874196)) (node (lf 1810589) (lf 8781505947684724785178) (lf 1810589) (lf 1810589)) (lf 3277089)) (node (node (lf 4228112407) (lf 8265096202707324796972) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 6051207670890045292552) (lf 1581121) (lf 1581121)) (node (lf 4353900032388126785574) (lf 7674728333653995716650) (lf 4353900032388126785574) (lf 4353900032388126785574)) (lf 10469212171)) (node (node (lf 1035927981128999074) (lf 9150620987438333214772) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535388921869) (lf 6051198665889813790732) (lf 44535388921869) (lf 44535388921869)) (lf 1080994218401956012) (lf 14227767303))))) (node (node (node (node (node (lf 548869) (lf 819211) (lf 548869) (lf 548869)) (node (lf 57727112241189) (lf 7896044233139708969014) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336164282380) (lf 7231790286609372577804) (lf 42336164282380) (lf 42336164282380)) (lf 7584211047)) (node (node (lf 112160656171140) (lf 954848889621086236) (lf 112160656171140) (lf 112160656171140)) (node (lf 130304007577741) (lf 7896125303430559924288) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834406084) (lf 8191246158425383026700) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16712130775)) (node (node (lf 84023517546408279781031942) (lf 131952670539816) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 134152566636692) (lf 1117004865827799116) (lf 134152566636692) (lf 134152566636692)) (node (lf 14832803997) (lf 8560262112390119358490) (lf 14832803997) (lf 14832803997)) (lf 3211559)) (node (node (lf 53330676293661) (lf 8634040091381441675308) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738289045536) (lf 8781325793804024987656) (lf 35738289045536) (lf 35738289045536)) (node (lf 131407277777095) (lf 7453340386469849055280) (lf 131407277777095) (lf 131407277777095)) (lf 774711497837576203))) (node (node (node (lf 872488965) (lf 1117015860944044043) (lf 872488965) (lf 872488965)) (node (lf 7046766601) (lf 131953610063926) (lf 7046766601) (lf 7046766601)) (node (lf 8707854109071898132620) (lf 7305604284502109274124) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129789796432)) (node (node (lf 3288473609) (lf 94569274638376) (lf 3288473609) (lf 3288473609)) (node (lf 1958079) (lf 1053947873035321408) (lf 1958079) (lf 1958079)) (node (lf 135804653084887) (lf 7453232284685629177876) (lf 135804653084887) (lf 135804653084887)) (lf 136905574121688)) (node (node (lf 87970997764232) (lf 8634085125178692206632) (lf 87970997764232) (lf 87970997764232)) (node (lf 1107989974220062870) (lf 8855473099850629562452) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287299617) (lf 8781695102167609573408) (lf 53332287299617) (lf 53332287299617)) (lf 3211577)) (node (node (lf 12013838499) (lf 9150404814656219037748) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 7969732104954111623176) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498665) (lf 8781587032269226901566) (lf 57731273498665) (lf 57731273498665)) (lf 864785690750451723))) (node (node (node (lf 13221601413) (lf 6641602571436743295004) (lf 13221601413) (lf 13221601413)) (node (lf 1044931881915957384) (lf 7896071256936496496698) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 62128917192721) (lf 7305649320498383061004) (lf 62128917192721) (lf 62128917192721)) (lf 1085497268139327664)) (node (node (lf 14161240211) (lf 8855247895680004816936) (lf 14161240211) (lf 14161240211)) (node (lf 16174686381) (lf 14227898452) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769431) (lf 8560262110191096102934) (lf 66526963769431) (lf 66526963769431)) (lf 3178761)) (node (node (lf 18143888236557) (lf 8264952087519248678956) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 1117015860944076896) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 8781505953182282924068) (lf 6913040483) (lf 6913040483)) (lf 3260743)) (node (node (lf 95119098552483) (lf 117659824472116) (lf 95119098552483) (lf 95119098552483)) (node (lf 112163408068740) (lf 7674611221371986198536) (lf 112163408068740) (lf 112163408068740)) (node (lf 136355549880550) (lf 8781695132953935151192) (lf 136355549880550) (lf 136355549880550)) (lf 12214255623))) (node (node (node (lf 11275411588) (lf 105563585773596) (lf 11275411588) (lf 11275411588)) (node (lf 1417261) (lf 9150593969139103825978) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 7453277316283856453644) (lf 14295916691) (lf 14295916691)) (lf 1108019663920054450)) (node (node (lf 10537312389) (lf 7527136365566029725736) (lf 10537312389) (lf 10537312389)) (node (lf 12148170915) (lf 15435874404) (lf 12148170915) (lf 12148170915)) (node (lf 14967005339) (lf 7674611231267590848538) (lf 14967005339) (lf 14967005339)) (lf 3162391)) (node (node (lf 990879889489084564) (lf 9150449846254446313516) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362592315) (lf 5682227753418909384712) (lf 4362592315) (lf 4362592315)) (node (lf 57181383442468) (lf 8560226090190170095654) (lf 57181383442468) (lf 57181383442468)) (lf 3228009)) (node (node (lf 10847144904496058220550) (lf 9150539922645040398388) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12175202411205714526218) (lf 7674755336560062316552) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1071986469458690250) (lf 918839882200645643)))) (node (node (node (node (lf 286739) (lf 16643981319) (lf 286739) (lf 286739)) (node (lf 2751782921) (lf 7822284278442500816950) (lf 2751782921) (lf 2751782921)) (node (lf 130306155323595) (lf 7969660049559096819724) (lf 130306155323595) (lf 130306155323595)) (lf 7449960527)) (node (node (lf 139275) (lf 8486511165991677591580) (lf 139275) (lf 139275)) (node (lf 1062946280693907596) (lf 7896161332227578953792) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834291348) (lf 8560199054298754662412) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16577650871)) (node (node (lf 118209782145171) (lf 7896161319033439420456) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691307031) (lf 9150666036628746534988) (lf 3691307031) (lf 3691307031)) (node (lf 53332690001951) (lf 7453232291282698944544) (lf 53332690001951) (lf 53332690001951)) (lf 3326247)) (node (node (lf 10625756967207516225552) (lf 9150593961442522431532) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953567392) (lf 6272586614173472079880) (lf 12953567392) (lf 12953567392)) (node (lf 127008828350631) (lf 7969930285327948841008) (lf 127008828350631) (lf 127008828350631)) (lf 11274616839))) (node (node (node (lf 1409392645) (lf 1080992560946429963) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402149) (lf 8265096208204882935862) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465223) (lf 8781343810401557757964) (lf 5436465223) (lf 5436465223)) (lf 132507192107241)) (node (node (lf 5436219409) (lf 774711501595705384) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672361) (lf 9150639008433912496192) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976533143) (lf 7674755343157132083220) (lf 122609976533143) (lf 122609976533143)) (lf 7449862207)) (node (node (lf 118757994430600) (lf 1080956277062664232) (lf 118757994430600) (lf 118757994430600)) (node (lf 4362526761) (lf 9150666041026793046100) (lf 4362526761) (lf 4362526761)) (node (lf 53332220182560) (lf 7674593222366639472676) (lf 53332220182560) (lf 53332220182560)) (lf 3326265)) (node (node (lf 12013887651) (lf 9150422829054728552500) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 6494001586253917896712) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642341) (lf 7969930296323065118788) (lf 66528037642341) (lf 66528037642341)) (lf 963864884028997643))) (node (node (node (lf 7231862348606289805445) (lf 8486276978811053899804) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994520700901422022666) (lf 117660227125306) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 132506252353741) (lf 8560027917512914272268) (lf 132506252353741) (lf 132506252353741)) (lf 811059)) (node (node (lf 46731190509587) (lf 100066832859176) (lf 46731190509587) (lf 46731190509587)) (node (lf 106114751766697) (lf 136353669906516) (lf 106114751766697) (lf 106114751766697)) (node (lf 14564384981) (lf 7231844337501482516506) (lf 14564384981) (lf 14564384981)) (lf 3293449)) (node (node (lf 17594132414476) (lf 7084369473998944649260) (lf 17594132414476) (lf 17594132414476)) (node (lf 34088820228122) (lf 1080990361923141732) (lf 34088820228122) (lf 34088820228122)) (node (lf 7181492323) (lf 8781695104366632828964) (lf 7181492323) (lf 7181492323)) (lf 3195211)) (node (node (lf 95119098552453) (lf 128654940913716) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027664488512300269574) (lf 7453277314084833198088) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1117024664621465768) (lf 1080963973643681803))) (node (node (node (lf 614411) (lf 112160655638556) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 9150620990736868098106) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728707) (lf 8560081960708442816524) (lf 1728707) (lf 1728707)) (lf 2023543)) (node (node (lf 14295408773) (lf 864783494143279144) (lf 14295408773) (lf 14295408773)) (node (lf 12282388627) (lf 128658296356966) (lf 12282388627) (lf 12282388627)) (node (lf 122060556353690) (lf 7969786158045244817434) (lf 122060556353690) (lf 122060556353690)) (lf 3293463)) (node (node (lf 2214846491) (lf 123156845821996) (lf 2214846491) (lf 2214846491)) (node (lf 4228341791) (lf 7453115184498247565320) (lf 4228341791) (lf 4228341791)) (node (lf 57731273482311) (lf 8781695105466144456742) (lf 57731273482311) (lf 57731273482311)) (lf 3285391)) (node (node (lf 100616656707747) (lf 9150548929844295155764) (lf 100616656707747) (lf 100616656707747)) (node (lf 13758980291) (lf 8560262102494514708488) (lf 13758980291) (lf 13758980291)) (lf 1071985919098699946) (lf 1008911876090232843)))) (node (node (node (node (lf 1204357) (lf 1117004865827602443) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 9150449851752004452406) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323589) (lf 5903633720499123699724) (lf 130306155323589) (lf 130306155323589)) (lf 16175194343)) (node (node (lf 647179) (lf 8634112140179386712092) (lf 647179) (lf 647179)) (node (lf 1450151) (lf 8855392024062220468288) (lf 1450151) (lf 1450151)) (node (lf 48934106488855) (lf 8781587004781436207116) (lf 48934106488855) (lf 48934106488855)) (lf 8121147481)) (node (node (lf 14563860629) (lf 8634031081983163662376) (lf 14563860629) (lf 14563860629)) (node (lf 105015642841239) (lf 9150548947436481200212) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376054815) (lf 7453250305681208459296) (lf 6376054815) (lf 6376054815)) (lf 3309867)) (node (node (lf 15101075617) (lf 9150620983040286703660) (lf 15101075617) (lf 15101075617)) (node (lf 4765294659) (lf 8191047997842755108872) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 8781623053369664536624) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 1053934678895296523))) (node (node (node (lf 4630683653) (lf 6641584557038233780252) (lf 4630683653) (lf 4630683653)) (node (lf 97318121808009) (lf 9150539923744552026166) (lf 97318121808009) (lf 97318121808009)) (node (lf 6375989323) (lf 7231844329804901122060) (lf 6375989323) (lf 6375989323)) (lf 132507057856721)) (node (node (lf 1812127763) (lf 98967321215016) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446929) (lf 123158993305676) (lf 62126769446929) (lf 62126769446929)) (node (lf 8191327264458147414166) (lf 6125057705276382412822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162371)) (node (node (lf 10404224882845061103626) (lf 9150620980841263448104) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8120705077) (lf 1080981565830103126) (lf 8120705077) (lf 8120705077)) (node (lf 123709890961617) (lf 8560054952304818077732) (lf 123709890961617) (lf 123709890961617)) (lf 3309887)) (node (node (lf 55528894275619) (lf 8265006135112823734324) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042086981) (lf 7453232278088559411208) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282160193960349040680) (lf 8781560015069509140550) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 837768490630152203))) (node (node (node (lf 581639) (lf 810733701544968220) (lf 581639) (lf 581639)) (node (lf 15772000427) (lf 128655343566906) (lf 15772000427) (lf 15772000427)) (node (lf 16107962577) (lf 8191102043237306908684) (lf 16107962577) (lf 16107962577)) (lf 2007251)) (node (node (lf 46732801187861) (lf 8486322021404397453352) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080969475564863656) (lf 128657222615126) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 136904298930389) (lf 6272640667264605274138) (lf 136904298930389) (lf 136904298930389)) (lf 3162383)) (node (node (lf 88521223397517) (lf 102266124582956) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466155454634) (lf 1117024657037197412) (lf 104466155454634) (lf 104466155454634)) (node (lf 15504007363) (lf 7969786164642314584102) (lf 15504007363) (lf 15504007363)) (lf 3178833)) (node (node (lf 810742502202319010) (lf 8486421107193269551156) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 98531217821735768159698950) (lf 8781442887394336833544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 60480320979018) (lf 963872580610506763))) (node (node (node (lf 80999653353768227677749252) (lf 10469802012) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741830492172) (lf 117660629778496) (lf 24741830492172) (lf 24741830492172)) (node (lf 46734814781461) (lf 7674701295563557027852) (lf 46734814781461) (lf 46734814781461)) (lf 8121147447)) (node (node (lf 117110136348821) (lf 9150449844055423057960) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187621) (lf 136355146301546) (lf 3557187621) (lf 3557187621)) (node (lf 1843421) (lf 7453340374375221149722) (lf 1843421) (lf 1843421)) (lf 3293467)) (node (node (lf 2080595991) (lf 136350985551916) (lf 2080595991) (lf 2080595991)) (node (lf 12953575607) (lf 7674512142180183867400) (lf 12953575607) (lf 12953575607)) (node (lf 61029808136231) (lf 7969849217236121141290) (lf 61029808136231) (lf 61029808136231)) (lf 3187075)) (node (node (lf 127005875314855) (lf 9150593965840568942644) (lf 127005875314855) (lf 127005875314855)) (node (lf 128656552321218) (lf 5534689831825006821388) (lf 128656552321218) (lf 128656552321218)) (lf 16175177933) (lf 1116998268757737483)))) (node (node (node (node (lf 1597587) (lf 1080981565829988363) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 123157516910646) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886822541) (lf 6125012663782550487052) (lf 130305886822541) (lf 130305886822541)) (lf 62129856913489)) (node (node (lf 2214731789) (lf 9150666010240467468316) (lf 2214731789) (lf 2214731789)) (node (lf 1564843) (lf 8486466149786613104704) (lf 1564843) (lf 1564843)) (node (lf 4353854988144777773078) (lf 8781695091172493295628) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 1121531563521933528)) (node (node (lf 10805747849) (lf 8486466136592473571368) (lf 10805747849) (lf 10805747849)) (node (lf 855784546461073558) (lf 9150593983432754987092) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1843297) (lf 8560172043696106668064) (lf 1843297) (lf 1843297)) (lf 3260721)) (node (node (lf 2885984291) (lf 7084369478396991160372) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 7969714090555602108424) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 8781532989073698357310) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 810742494416699403))) (node (node (node (lf 11074084997) (lf 8264898035527627112476) (lf 11074084997) (lf 11074084997)) (node (lf 792726454291169416) (lf 1080963973644058678) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449862223) (lf 6125057699778824273932) (lf 7449862223) (lf 7449862223)) (lf 1085498367919587536)) (node (node (lf 10403111059) (lf 8264952085320225423400) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333628944) (lf 131955086458956) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 9076798001593970114710) (lf 8781505945485701529622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3252619)) (node (node (lf 12550627475) (lf 6715425585324827770924) (lf 12550627475) (lf 12550627475)) (node (lf 1405189058732671028) (lf 9150666042126304673878) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 1013431976714698912) (lf 8781442902787499622436) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3227973)) (node (node (lf 55528894341157) (lf 8855301945472603127860) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 8560036922513145774088) (lf 117111747289283) (lf 117111747289283)) (node (lf 136905372803303) (lf 8781695125257353756746) (lf 136905372803303) (lf 136905372803303)) (lf 1080962874132037643))) (node (node (node (lf 9740061023700435124228) (lf 100066027552796) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12550758563) (lf 8855392020763685584954) (lf 12550758563) (lf 12550758563)) (node (lf 5839151123) (lf 7453250294686092181516) (lf 5839151123) (lf 5839151123)) (lf 2023603)) (node (node (lf 12147925139) (lf 102265856147496) (lf 12147925139) (lf 12147925139)) (node (lf 3959873587) (lf 126458870415456) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454570708) (lf 8560036932408750424090) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3293455)) (node (node (lf 88521223348365) (lf 105564659515436) (lf 88521223348365) (lf 88521223348365)) (node (lf 855786745484361882) (lf 1103463281961631756) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1053968771877191842) (lf 7969849215037097885734) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3342673)) (node (node (lf 810742502202318980) (lf 8265096207105371308084) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 126458200121538) (lf 7305793433487435923464) (lf 126458200121538) (lf 126458200121538)) (lf 131407546245323) (lf 1116994970222805003))) (node (node (node (lf 112710479093893) (lf 8486421093999130017820) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739125925) (lf 128655746220096) (lf 130303739125925) (lf 130303739125925)) (node (lf 46734747664404) (lf 7453367388276404027404) (lf 46734747664404) (lf 46734747664404)) (lf 7986798679)) (node (node (lf 10256632915856606773254) (lf 123156577386536) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 99517816152213) (lf 8265105227498765598796) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305045) (lf 7674728324857902694426) (lf 15101305045) (lf 15101305045)) (lf 3293473)) (node (node (lf 6375596055) (lf 8486457131592242069548) (lf 6375596055) (lf 6375596055)) (node (lf 4362592305) (lf 6124994647185017716744) (lf 4362592305) (lf 4362592305)) (node (lf 131407277777123) (lf 7969876238833885413418) (lf 131407277777123) (lf 131407277777123)) (lf 918820090991050763)) (node (node (lf 1384489) (lf 9150639001836842729524) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 6124985642184786214924) (lf 42336231399437) (lf 42336231399437)) (lf 1957999) (lf 14227767307))))))
set_option maxRecDepth 524288 in
private def p30831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dce02b8e6c81ff05c407f4771885e3a723b7c0691d3d016e028805a80c3014403041e580aa079203dc06900f509460368250826f01ac09b43d380ae0f4a1e8c05707a101de034807687d301bc1f443cf80ae0f3a1ebc05707ad0f5602b83d483d301540f441ed80aa07b20f3c05503cd07ae02a81ea820f014c083410180a60402081c05302050416029810487cf01bc1f343eb80de0faa03cc06900f1100e222840284a701b412943ed80de0fb235ec7750d791d9e3ba87668e531dd439446e38eea1b8a3b6c7771d291dae3bb876c8e9b1ddc3a647398e721dca3b4c7390ed51d7e39c875e8ec71d8c3b8473d8ec61da2396c7630e591c0e3b187028e571dbc39546fd8ede1bf235dc7790d751c063bc873c8d8b1de438040158d8a0052360c6c100291af635e80148d771aec00a4e69814a01447344ed5869205e41b84e2980aa38a2723c0b700a6391a703c5071c0d1a8e34386a29bd319a46f443058cda0c12244c66b0911123e335848e891719ac24544878cd6121a246c66b09190c0e3368302860f19b418346a18cd21a82352c6690d491a7e342869e9bdf19b46f74ed3874a0f6a388c71104a139a6734805a9da3156c0114ecf8be61ab2766c41b1bb53b2e2fd828c9d9302ac1c182b89cb30c2c38447139cb21c4a744c17900aa0c4c7444ec7803e0f72749c20b1d253b1628e8e9188d213ca39bc7630e6d1c2602a81791d221c247144ebf84123afa761c1771d830c3c38647098e121dd43994ebf841e2f3a3aac7390ea925361b3894c9d7b005c03340ff816603fa75dc01900cd378e01f8de29d73068c0ec4eb78cfa194a75ac26f0142389a759c51f1d63187422b46dd8b82019a04dc6dd01353abe0ff80669d5b08f40334eab8c46112a74bc7410d8d21661cd8e968e9f216404d47438e861b5e3bc874e80bf014404d86d70eee1b1c02f800503bd394e04d8e53020124e649a860b12713aa60cb83909d4f01140464ea58ada0f72751c3130e193a861898e669d3f009c03d4e4f885a01447274e9d80a20f4274dc02d1c453a6604d86d70eee1d5c22546e18dc2026a74bc5d507d9377e2928dde9d2b1b5c04d406380a2018a0efc1df03cd3a4e053870c91970d9c4654a0786d2281a748c34906e10176028805c9d1f0144016805c9d1b0e0c15f4e398a4a1132386c0511cba1d8c38681e5001e001471c4e5d80a21b3c3778e5c90b321640f547358ede1cd236cc01501361b6435d47178ec61c5a39fc7750e7d1d2e39c874a9bbf026c2268ddf0dad39a673481889d171b2c36a4e89816e03fa127c349049d3a1e036824e9d0b00f40334e838b160f82726c2831c993a060cb85429cff060c1c74df78bfe165a36fc6df01351c463888df7057139f60fb83209cf719ec73cc50d0d6939de164838c9ceb06440b64e7385be0db41a64e7185ba0d32737c7770e2139b60d0857703d939ae3ba87089cd31bec365c7750d95399e029809b1ca6041a732c719057d397e3898e5905791b4e3bc86d29ca3389415e4e4d808a0212449c7790e2521667288708909f015472f470580760212361c84f10b206fc44946b98e0a1c3435c86c30d8e1d2472646db8db6026a726ce4d00bd398e1cb809b07a21b6c3a2c7750e89398638687630e91397e0d081e69c9f0e6c1e846eb80a6393a35fc053014e088404d86d70db61ae435f86c70dd6397602d800301fd378601f8de09cb700fc0334e598ef21c6a72bce530135393e727809a9cab1dd43754e538dd639463ba86da9c9f1b746f980fe8e431b0c3904e4d800e0f42725c15f1c411b9e3bb86e69c47016c04d8e230d8d1bd63b786f49c9306441c94e379c6e1c12723c17701fd391611680669c870e1415c4e418eee1c12378c7790de11d063bb87408db31de436c4e3f80aa08241c281e503121c143bb86f89c7b062404d8e230df138ee01d80668ddb1bb43b7870a9c7303fc02d86e71c6f1ddc3634e358cf21ac2719c05301fd00d617d8035038938c6361870c9c5f15242eb4e2d85460c92715c2990725077e386809b0d861b7a0ebc1d70032077a714c1a103c9389e15c8e2581361c64711c7770dad388602180849c3f19c43594e1d8082019a70dc19707251a8e33584cd0d4506ae0d581ad0ccd386626d873a9c2f19ac3564e15821a0c92709c6710d6938460748e0f8cda0b8c1814e0d8d121cea34fc6690d3d382e6f680229c0f19a423084cd1c0d382633e86b49c0f03dc2444e058cd20b941814e038cd61184267850701d61222700c66b05ca03c41814dff8d0e135439dc6690d451ade33485bf0d0a1a8234fc5bf0d3d0eee1dd80150e761ddc35b4dfd8be613ec1f98420834f069c0d2835c9bf70d6414f835c860319b41804df9857a1c146fbc7770e311cc63bb87309beb0f7434583da9be71dbc3764df18b0216243334def85ca0c026f6c1a70352199a25bc68b07ba12da6f5c63f0536191a6f4c6850d49379e2fd86ac8d4f19a43534de58ba2172c34286a29bc708dc0334de18476019a6efc7770ead377606f81cb004512f625e865d096d376e29c86ac9bb30e741ee46578cae375e28486ac9bab14043564b338cca19740fb8324962b2c5458e84c516652c5626384c91629374e23284670045374616f83630695373e53b84c714f1373650e8dcb898e287a46cc331067623626e4c2b304e5) (ReplayFast.packedGroup 6 0x1662849c5051f1542465fd817117ed423e33886b0a11b0fcc2f3508b8bf6020c215508986ce384a843c39b07cd3fee0bb8ffaa10b06fc2b550838bee17c41fb50818026001474b507f8a8e159283ec4fb1f0941ee0c1852aa0f319ec35a50778d8e1d041e750758d0e1a82839c45b08f53d061cb8f40a0e307b43768106a0df1a24350506d89fa1ab2835c5e30bca16527a4c1731e911ae635c81e6a0d3198433281b2a0cf0bac1ac5065833a079a831ce950eb5418600d80211ba6122a71ec173070238f282fc37f04460afa82ec177016e041a82dc157010941660be80b31e6d415e23583ad0ccd41560be8106a037406c30850538cda379a828c3e50bad413e3478666a09b11941e3504b8a921592824c10d0d1e11a42768fa5097d411e338869aa08b193423b8568a0871aac0b4816700860222820c3f3085140fe03a8408a07b17ec041828ea07713647ce50398b961a8281bc53508a540d6183811f0725356e2ea8d5aa04f0b7c81350338a8e194a77fc16f1dfd40c634286a0a05f137439d44d189a23e7a816c197025140ae16a8e1aa053065c1c74fd386da3f4a813c36d200540961db8564a04706d42b55021876e11ea80fc2d50be2184c320501d89fe132c7c5501b8ec61b7a80cc5490acd405e2d88566a02b009c02d457f8afe199a809c1bb1f8940462ff86b2a01f378c1c94e8b99f634740a38c7880bb009c02e8e8b0edd40360c8838ea0170ec42b5422b84563ae2804c0470111401e0868461090e376425d50058c163fc2801c24d069506be0d781b10ccd400603686de8e8710d41cd83d70e860fb27ffc5330a393ff62bb83d49ff702dc7294ff987ee13ec7d94ff780de10dc3b64ff5840a06740e24ff381da0c1a7f8c6790d653fbe31e845497ab3fbc5ea820f1ab13fbe111820904422efa7f6c5af15e13fae2d485a515d512b623584ad0752199a7bbc4691eed3fa62a4856887fb0ff41fd8c069fcf17cc2f44e5380a6394a7f2c26b03423a1a7f1c5570d1a199a389c2b90e263a1a7f0c19f04d209427efc43d0ae20f427eec623057d3f6e05f81109fb312941f04e5782e2395c0824fd78bb23f561b0824b06ad3f4e12686031af53f461b982eb06ad27ee284808302d923067e888c1119216c44fd48c18b6a16bc4604fd19402231c2d989f89f9f13743534e7f86c239fa7e6c30d19713f2e30386289f93065c7d14fc788b6130c23e4fc58a8e159a7e1c4dd0a0614f27e0c1911f453efe07483029edf141c7b74fbd8cbe3ee27ddc5b30d353ee607883029f6f197c1814fb589fe121a7d9c46909dd3ec605d81409f5f180c3594fad86c239ea7d5c463090d3ea626b8f9c9f4f17c43564fa5874a0f727d1c39305320e3a1e5c04b078d0f0e1e1801b07953e8620884509f3f1a1c39d4f9d89f2118c2444f9b836a0c1a7ccc46309193e5e1b3834e9f2b0b941824f9385ca0c0a7c8c68f06453e3e16a86409f1b11842454f8b88c212227c4c2e306093e1e347810d06453e1633686ac9f0709741ae4f818a1613ba2edc6030bb53dfe0ca838e9efb13ec1f984ec9ef713f47bb4f798d1e043426784b89eef04f42774f7585aa0e4a7b9c1cd1e3903d607a848c9ee3118c2764f6f81d612227b6c2b304e93dae06b81509ed30b4c1c94f6784ba17a27b2c25d06ad3d8e17283569ec30b4c321435185ba0d427afc06f00d23d627aec06f00da3d527adc2cf07193d6622284049eaf01ac0348187029d3d562a485dc9ea701543a487451c621b6c7a8c00b03cd3d3e03784390ed93d3627d84f29e97011c0434c69815202740538c689d2f0f4474b805a9e930e0c1b84f47805a029c112805a9e8b15542f34f438a0605b27a0c02d07a23a5c02e4f3f8076021a79ec0bf02813cee2fd84289e73187c2b886109e6f0c347194f35818a0b940a04f3380823ab2798c38302e639a2797c46909ee146c2764f2d817605540a04f2b83ae076417383029e53028c019840100f5397e134819f1cbd3c9e363805a81b303647144ed18aba3b42792c5051c2d3c8e28386ac9e430ea41d386669c6f38dc0f34e8986263a2437681e49e3f083c7144f1d85c60c0278dc20f00c53c667208f0e9e2f009c200805d1d1601e278ac1610d593c4e2f985ec9e2310cc74c4f0f861638a231dc63b0d593c3604e802700b93c2e29a81989e1314143564f07872e0f3a782c0b902213c0e014805a9e030e841e44eff804e051c7344efd83ce004c1e84e61873a0f6a371c5730c42184206cce6107a901de03b80d90dc61b5277dc6ed03d53be625783e09db73b6c7144ef7861e391a77ac2dd06953bce30e85ca9de3100403c4eef8a0a1222776c4af07b53bae31b86ac82c7058c20c80869dd300841e34ded9bda0762773c6690d5937e62b986211bf2079a772c49b020d3b8e1ce83e29dc312442b683e29dbf37b40ee4e6d9cda1c5276ec39707a13b6e385872b0679397e72f82509db30c3c76bce290dda391a766c6e71c8d3ad61ce83c69d3f0e741e4471180da09a40cf87109d3b021c766819887430e8c1d0866685130a243564e958d96016a736ce6b1c510c9e71886cf00c50c7e18f865f064d38fe73083d09c731a641a14ddd815638fa42cc0691d69077e02a81de8e9f01543a746b980ae1ae225bc4b709711de60768ddc849f01b41274777886238e23bac06f10b1)) (q (ReplayFast.packedGroup 6 0x27ea88dc67d06d21aca88cc68b0969445e101857aa22b1324570511389922b8a888c5a1208d443e19b8a94a21b194423e50c3830e054a85bc5470b461592845c6790c0e1ac2820c549202d401e8038b2aa06f1a142ca50078c0e2c927fec9b106d226827fac6030c162bc27f6c6030c162c9a7eec4c715853f0e2368666934b0ccc4d24f77866e2bb279cc1870a553cde19a833712753c5e840812c9de319c47dd4ec386ce39ea760d0eb15e93a361ed859e9caf13ec3564e43809a10aa71bc0d708f9227e44f80d7165d37e63038ff09b030a541c64d5d80a6395a6a0c1870a5d34e643e85af10f534ce2648aec91e70ce44794d2d89922bda68bc0d71139343e0c3814c9a1b130c53b4cdb8986271a66ac2d3071932ae26484c315b5329e26489d2994b268419889d2991b083c7614c7f841e3b02628c0af1fb9311e2679006988702ac7214c41887a3ce25e7c20d1bf1128633a84a0978b17d48614ba589f641025b4c1931f8520ae0158ff4905310f47fe48158b4a3fb2406c0a31de1202e0be8f368f4f028c78b4777815a1dda3cac0ab1d191dd621a87748edf13f463f43e7885a0f9a36ec50921151aa62d18fc48c730da4704462f89fa3dda07fc05301fd081604e876e82c7010c0b1408f8bc2105414087b0805300a42f88829101900a61028029011e01a4037806d18be323414f82a118ea1abc648424385420a54322408f8f7620a440a83f9221e17f404787bb102a0fe43d380290f7620a4887881507f201a403687bb07ee00840ee8c41100e06fc3d5408f8f7620541fc806f00d21e9c04784410809023e3dd829d101620541fc808f05420fdc1d2824300de01b431c8599179d090e037806d0c8a1b745e7408f8f7620541fc82430f7620a4887829d0052202c40a83f9011e025c03481dd05420a541fb8645074a1aa43178c4718a22da461f8c430aee082c35c462f8c5e1e52354c06f00da343a121c02107ed062e2bb86b880531eec41482051056202c887881507f217f440a86ab0d520fe404480450076022c0a1808f00020254035806f00d201b40148d8119ca34cc5e281570c5e345c02d86cd0dfa062c292840480530fe40448043008a00ec045829d053e0a8414a80290c5e1e545d28eeb04852e961fc808b011200ec02280430052329c3224029828601ac0378cd51a722e946528d2d1a82055c10580291a19329e037806d0c5e343c3ca4c7f827a13c2415c7bb105220541fc910f0f6302243d3c01b07ed18be0de81b90f610e46035806d06a1081640587bb105201a40369115040a0e440da827722210e46036806f1a6601a462f881510560fe4317808d00860e42317c06f00da01ac672806918be056c1c8c2fb195508163dd8815105220ac14e911522260fe4005806f00d2081485b829518ce0e440eb81a503fe18bc0ee8c8f007e01341508b6f18fe32447a385731c6d0e46034806f189242dc63382010f2a18bc1508645053e40dc037806918ea319c61c8391070644343d3462f80d201bc2e0862f1012182c6484205853a20541fc806b00de022c044803b008a010c14f8295194e336c66a82051aba1e52653c14300de01a40368157194e08146ae87870f2a09da6aec06f00da090c687c5c1179f445c40447958f2a06fc3c34205840a2e941058d38840b08041028bce994f34b46ae8ca71aaa343c5db8217005144563dd8829102a20ac1fc806b00d201b41fb802100360eb41d284e9222a022461051178a9e177288ac06b00d20a74132829f054202241ac8c2f184e307c32f85770b3e2022889c81510560fe42fe482b8bf23d7441551118f56443e2fc880c90531eec40a806900de101c414806f00d2205420383b11ebe200c26c84631f6944360df87f0a217065c29e5103876e101a414c807076e1ffa40ad103102a17dc2f9882b10524426037806d0bb5440e88187ab0bf61fea883c2eb0641405e0de9016a20b060c1558392a20701a40369101837e09da87fc5c3206143f62d086a0a027169c80950fb803a005c0ed50f9834607f287bc30f21e53cc63328324805300a479850f585ca0d62840cf05025d1ae684086b8a1e7067410181e4a1e306840f650ef876e3fa2250c4c508b61282876c4ff091143ae303860315dd16ae2d585a90b6a240a2d5c9090b562bca874c9cb158e035c43b50e78d1e12bc19250e595da16d448050e3876e23e2870cb29076e2c2a86fc5a30b5e2bca7f5caed1fd62b9a86ec09903ca1bb408250db8aea07a4385870f1be61d2c082809907a943660d281d8a1af118c27750d58cce0e84869c55900454346264869a87cf0e641fd83e6a19f161c1ee50cd86161d3a865c0a500b5213601c85630779211e2f9855b07e2179a41bc8372196211c0de884ca19706e40dd8856906f20d442081bf106d432628190a2a18f00a4862c0a700b5430e12e828ca183011c04250bf8aee079a85ec50902d942ee282848ca173055c043509f833a427a85bc06900de315285ac40b1f3a0f12859c6610bd142c60ce81e4a15f181c1b48ff0a15b15dc83250ab9932051c68350a98342077a803c68f200d429e362871aa14b00441eb50a38bf21ab2850ce6b03cd427e10081dea13b05c40c75067827a419a84dc7470e8a37cc36d800902014266248851ca12f198432d84baa12b19b46eb459d8dae1c1a2ccc59d0cb6) (ReplayFast.packedGroup 6 0xf72964c10d063d4b1e0748306a58b19941904a0786ce281a961c337065228a2960ca8314ea132453c52bf8326150295ec37f0702346295dc36706952f56348866693cf246419a89e694170da41b38a0a975f2f54113822304222eba95cc5031dcd4ade3388a38a277142479d4aa389fa13b2476d13b11da2a8a4dbc9f7117e0cec4db52b586ce37e2905c47109dd236e45988da934f17d435648db91b6269a459d20b11654ace4af833712854ac619b89d0a55f0de48e9514ba2962b2a956c40f0d594aae3458596a5530cdc2d78a80a537092c94d52a7827a13ca952c65d090d4a8e28186aca5430ec4842529f8cf22cea94ec3f709e54a6e1f285dc9e6f3cdc4ff5299837e06f445852978326150a94ac65f0e754a4e2d985af120d4a46512832d139d4a3e8d68942a2ef19c48bb869aa51b0cc4945c33713414a263468596a50f19d434d5259a47a0c0291bc46b20ae0eba821d2372086496292ac3b71581410e91d85030cb21ab492a9042a4b348dc32c923b0a064a14332923b0a064962821d23b027a064c8215259827a4962942c5fd0d594a0e05284351e814a061259238a4ff180c57c4a398cf619f451c527d86ea0d6293dc32d139549e614e8f62a4ef14349085275a2f649ce2638b10a0f741ec1c75271837e0bf2937c66108ca47d2936c68b0cce434e2ab90d2a4d706fc2b35269a3a2008a933c3bf0919499602683c724c700840ec50d58d16435292ec60324b9389e0578e2692f7131c264897aa47b07240e88022a47748dc27e813d0cca197c7bd84f324760fdc89f801b133e02240b48121247949863478e14a4bf0cdc4f0525d8b5e496e80c862904d248e292cd23b09e5495e1258272a4ab17dc6eb5253876e2afa928c3b7156d493e1948a1ea49b01fc85e523b89fa04f41f7923aa497142c35a5249898641ca923c50923c1491611786a0a4871114297523385660e1c91692331b9149063019238a47f03ac26d8488a47b044c25d523b85e6039c03f816a9ef714747bd4d6783c6359a91cc5490bb148de09e8dfaa46b271c0df896ca46706d46f75231819648be260847ca45b0d841258f62a4570b947df5229855e18a2913c46b0ccd488e911847ca44b0acc315522381960c0a8c1c67b0a1a460a910c4451501487e2228acca43b3c842cd521b8cf22b5290cc2b30c51485e301867d0d61485630186b0a42711a48fa52119c260e04295515b83223dd24cfc08902d522ce459833122b522ce459833b133d483e1578272a41b0bc41ab48d3865a234a653c9c9194e271246dc8db06520cac47b520b866e0ce419688cc9fbb0cdc19c88e89957482c6558fdd159d097e12f81b2a4172b1457284c515a148261ed8598a3cf141c07584db23ce1222903c4451385481626389c6a407153c30085d8a40319dc34d49a7934e27028ffc35905e70bc4179802291b7236c19a8a16a3fb136c3534fd78a9e182c7eb8ff0a3f703ac73a4e7d8d1a39f28fcc68909b61a928fbc6070b52189a8fac3db0b35474e17591d2a3e7180c33d86b2a30b0dcc7e8868f230947c62e18de8a3df1114202c075080947b61b9838ea3d704841c751e9837e15a28f3c65d1c31479633c86072349478e57a85af15d147862fb8ee6a3bf0e7c1fb51dd898e2b5a8edc2cb047d47160df91c4a3b30da473d51d7837e06f445651d58c9e0bf28e9d18506ad474634685590ccd473e1b486b4a39b0cc46e651cb866226828e4c50701d61232784c66b0bee3c228e3c66306ad471617e91c50ad10f2e27c8463090e3e741cf83caa38b0ec4065848c9c2f13e470b51c38d1a43528e0c4f908c60134024848ca37f0b341c64f618bf23d828dec329145d46ee1688292a37306fc0de88a4957b0edc55e51838d62460c29445618ac2194a71ac60b1c6946de1b9917183ee45c28dac2f90ca546ce17c90450ca546c60568e3ca35f01c41258290a35b0cb44a851ab837e40628d4c4c1208d46262809188a34f1cf43a451a58a1a1ac28d1c2db0d02194a8d0c373233f0b541c6519d8d1a0c928cdc4eb0ccd46661b086b4a32f3f441b99184a21b443417e51958d1e043425c519385aa190a8c8c2d5231f0dd41c6518d859a0e4a8c5c68922f94626227853a9fab3f543595187889e18fa8bcc68d22f1461614e9106a30711042ff863e93730cc44dc50fda1fa159a8c0c65f0d4145fe1db8f55080e09b4877517d8b8a1a828bdc4c509922cc28bcc5bf0d4145de2d090110c7d45d61508598a2e70b6c17e51718d1a441a8b7c4c5208d45b627b8ee6a2d701d413b516980ea101a476c33911d944ee19b913aa2cf0a348b2c28f22c7011404351618c1626ea8afc2ab070d45762868e12a2b70ccc45a48f3866e23ca8acc2491e7e0a4a8abc335121945560988fb2a2a70ce447348b9867622e28a8c0710525453e1b0838ca29b0b44323514b898a2b5a8a4c45b08f941ce1db9072a28f0edc825514585d63f8a8a1c18722831434295513f874a0fda89ec66506b144ee19a892a934f232419789a69113131444451398ce219e45a85137866a211289ac50508163eaa899c6850b3d44c632182d10b9944be2d789d09e6f3cdc557512d8b5e2bda07ac505078203d2895ca7b06622882894cab1066a24f2893c33b117544961678292a24711ac0115121890211ec17d9044a23f16842b2511d8196))) (q (q (ReplayFast.packedGroup 6 0x198c2ca540b83ee091a352c6890d49502635381231f6f3edc350540797fa158c603540589ee13caa01c12306052eb65d685d51781500623484f4a7ff073496353fd8bf23b9a7a6c01f08de05047a653fb832203ac4fd53f9810e0a429fbc1cd05194fd66f78f9300924f329f9c59f1da6179a13dc27b0e094fc60da8248a7df065c26f53ed8cda4fae4e585a513992a8619988b691d72a8419b88eaa7d3035c42f48bb93460ccc45d49a586722692059c0b30205475e334866d11b5251e45f89f10376251a0dcd1d7131606e44914837867223420a5c14b106d4f9e2088454a7cb0bec7e253e384ba3f429f0c0d710e54f7e0548e8ea7bb035c43e4d3395ba34cc56353db86da1ad29eccac70b5e2b329ebc2cb03e6091a9eace3b025d4f4e30b86409c4b02bc71253d18cfa0db435953cf8bea15542f453cd84ba098c0ec534585564d12899ced322653c8e3358f22a7970a8c2cf53c9849a37229e3c1bb20313ba600c8ee8a78b0b9c18052d7a5ae008a3b7c3f30edd470e96991c2a78713ec27650a782ee05bc5bd41c5814e067c0158269042e0ae485381c4a78311849dfc68f021a12ea9dec6ab051d4eee01d8088a77301140444f7988c23de29dbd01d09fe132c9dac04b090d4ece1b682df06954ec6086812aa337466c1ae52ab8aaa4aaa996c50709194b163098f449ab30c2c0f54d298cba4b12667c5752719062e21e818a9947328c111821d042234a2651cca3040608546ac4ca39a7a08246984ca183ee090261bc505091d30962e286a6969f15d42bb8cb4828b2d3c0a48145186d2d3e612814b199d24d61ed801b00ce0ddc996492f9942051c651492d980e2ffc604843d033a0e5c71f45ab887a38fa2d4c5a90b5516d616480668b5316d449a892f0b5224b249ac5a50b5e24d22dac5ad0b6616d45a745ab8b562be29d7c47915914eb61128062831b06349d5c6fd0e3d02de05b8100a7531c8415c53a784d60ae29d2c6fd031d4e8e1958950a74319dc33a8a1ca73f05049ccc01727310d3616f834ca73b0c6c1c54c2180da01ac6104e259c4a3142389c19f04d21c4a9cdcc0317fa1c446005399803e0f1a9cbc2c907254e561d283e2a727075c75c939185c60124181538f8ae6419438787690b6d4e367a983d12717003400981dea713189c1f38e2e8afb16942be53878bf20a329c2c3f31e994e0e30485110d6136061ba8d811ec54e06086812ca6ff4dd49699260a6fb10b4225537b809a07729bcd18106014dde96a802301be0c0a9bac55707b2166a9b9c45b098a11f29b8c2e31f214dbe2d7936d8d3619242b3536b89fa3b9a9b4c6650cbe12e2985c66d26154d9e2f98ee6a6cb03c41835363a67e3eba9b0c37707194d7e0fb831ea6bb15542cb535b88620604713533f86c24cfa9acc3f509d94d5e14e8240a68b15249a28566a6ab013497c53538a52187c3584eab815e3aaa711c0511c4506ae0d581fca6a3162c6ec4f1f861e3c7a9a7c43507360f3a772c17f1dc94d362988452a1af13e486b534b8aaa3d9a89ec13d22794d2621e819d1c7d4d1e331865b06494d1691c81b504960a329a1c5f905a619029a0c08705254cfe155838ca67b3d9c12e91c69ecf17d47b3533b9c1e076a749c30f1d254aae2f892aaa64b1704992513b810644ea953c4fd254d48fe283923e974b17cc5d252ed89ee4bb2905c4fd24153eae27c8faaa1b71a24817509b892e436a212c0532135108e21286ab08454ce618590b0a66f1b7c390905e9c7f15dc71f90be9ff701ac7fd5335807e382a999c1cd06010f1602583c4a66304441748302a1db1364876532f839a37ba885c4d922154cb6164838aa22b452c28d911515954cae2f4829d0b3d4ca608783dd09754b5e96992d693ff0bec4ff532782120c92992c2cb0c2e1912991c68d03ee47d2990c12502d94af695e8d89070a3472946d28d263f26c41968a0ca63b198c32d8322a63707bc0d9529f8ce24a7a98cc123048d4c5e346859aa62b114c32251ff804604e48ff531388d60eba988c2eb24c1489e3479226a61f1434294530d82aa37ea96ed30d06764b72986c9b1067223928abd15713b5454e8a989b2a6170b8c7f153098c2a4bf432153078c2a17a2982c24d04e54c0e53a84c514ed4bb628d8fb2a1ab118486a52ab8c2617a27e1c68b1f8534d614e92aa98c3092c9764c4d989a35c4635826d1a753136626826904de3182626cc4d04d634d24a6c36912994c061b3834ca427197490952ab8b324aac769520b8276482a827c469209d4bfe9559208a5fb0a5414d85e8901b00cc40652fb834a099297cc39f00454bde52884c914994bd608080090ed94bce1698292a5e3199418152ef82ba1ab2976c5ff0bd14bae134895ea53f19ec94f4f91821a49841518f90a5d3126c7fd52e79cf623fa972ca1b143e132451452e388a6191a966c68d25a6199a505ca0b25994b861b38a04a5bf4b547df52dd866e22da893c39d25a9232e96888cb11992a864908335154123ae19c88ea9fbb3f7489389b4a5b736246a282691aed4b6619280c30ccd27fe4d7824d13fd4b5e3478fc281c7038c01152d585ce0ba401152d385da0bbc01152d186d20db446e52cf9b0636a41a48d06a59b292c1b68a16a2c30d9c35a49b7a2c226f2476c8ed136d336e66d89c4a597329c19b92c0a32b04348ca84bd08d6) (ReplayFast.packedGroup 6 0x304218ec11d063938fe0868e3f06124182384c5310a390c760868b5f02321c246028317063a5144604843d2859514679083da8e131c240975061812610f460a82a10536300460181a104160c9c0f2470997f604341848c0f070224d46048435087610f46058c11182a0a94150829b17fe300460182090e1250c249ac93507b639841f0801b20c2019c98191f11505511e0b8811d17ed1dae0568057085a01bca238c030ed61d6c36d817302e230145fb944f28365102a27c6232859511e22083e51e66108c1fe823d1bc223e45fe820321314d3ea238c108ed710b41cd874507a24d3c248876b02e605c40b78c0517ee2fe47ed831b17fe15dca16c2a718291daea16805700de10b4155839b1cd6060c3b58385042a38944728c15054e0e2a3b5c1ff046a1dac5ff8c15267251361538c04a8971be4a24c385031d511e24d849317ee510608e8c0e87ab0f54226543398022ff4601828b04d2086445750b5887a3102783c4c11e0e301c020934f079e302c1ca90b4a1bb42945ff8e1d180e082486e942d9bc22ff286ec30f033a43cc86e870f0e963c1a852c74718830a9460a4747a66a04645fb942d180642945ff8235266a04645fb942d180642945ff843d1c3a301c78387471be650cc1868c40a86704140be8c40a14b10f4a1b8577061e07ac385870f1be61d2c8528102a85b4cd421e8f33180e3c1c3a387491be638c414b8bff0aee0c3c0f6800f02054e3614b8bff285224b299acdf5092e393a8d3c0a900b542a61528bfea1330a5c5ff4fdf815e18942264e4f824a303a3b5d42d28662d8a287c22106fe0afa1eac43d0ee2393c1ea876b1816143c84c8c108b6f15c4a038fdf234e16da71fced318110aa603690a8802737846098621286e15dc21e82a901562fec0928c0f0d3216ec3b287411c82004a154cde11826188421e8577286e477c38e82ab271a0afc1b58c05266a38fc1cd829f0552302aa1bc20d0402082c6098bfd1bc22d8a06cc2090c4602bc0da8577087a4e348ef871d0eb6314415e844d06d6144c35a867b0cfa036413b51df8aee10f43a28e6b00270f4400990be8553300c1548b63014e062a74cc40b23bd0aa66018c01034215dc0f3870f0bfe07846f08c1305521d2c2bb843d1d323044a1b8bfb024a303c24983d4a86f02ac0ba94449d33510474c943717f53a663a58e98a88306842ba820d03ce1c3c3a5806d0e7a10f4a208c0d01562fec74cc5351d3137d608c8bf68dc702442b9820d109e1c3c39c86e30baa37d460546e386c21b8c21f93350c4215cc10681e70e1e1da470985baa88b15cc1069441288701b4850544183be4cd60d090a1853e30026fac20d013251041d286210ae617fc1068b5f053e30040d0884f179e1c2c3878e4104d237cc39c86c717fa18442e9913f0816301c7a38b6307b642846fa849108d22fdc99a830f0162040aa20c6210ae60264606873d18120e94a1f8c05053e3004427870f0ebe1ce4755861107f2174c1fb543f830205e4a1ed431182150ee7498bf69d473a8c5fb543782de50c62748bf8a13313a45fc817918813a6684c88288ed7003431180af085e015c3b58e9898830a8c602476b87360e5c203473d8ed61cf41118c508e7b088c2b88623015e10bc02b943107a21d243a2873d0ec61d6c2db85bb188211347ae94370db550c631180af0ae210bc02b800d28620f543a487450e7a1d6c36d85bb089a50de1b585131c2550c60068623015e10bc02b94310eb61b6c226850f0cf60dac35a5431872e301c00980070c4602bc3b582bd04ce15c43658e6b00b6079c5b18bff008250dca188bfca86f08b475c476b885e1c7438c87230e8a1dac3af8fdf18823aac1ca839b0ba60fe41fb8c0aa0bf300c31181ff015e50cc60994390e42417ca1b8c04a8731d243678fdf000e016aa1bc18b286b0a8c5ff5433815e07fc0c58bff0c4608bc5fe802b00b61b3c39082bd286309a4a17c29d180150b60ff823504762ffc9a48bfca8570afc1c28bfaa853378ca13c20317f909460d082511812082485f4251834237845fe820104d2079c2b68fa51816175412888930e3604646218bfaa84b0f6c9c7c4af0d5e3042850cc1507b612bc60890a125ff1abc60250a1982a0f6c2578c11087e12a460783dd0ada124414f8c0125fe162c6f08bff17fa068408c8bfb02ea148c28c820321421d8297fcc15053e30041ed84af182210fc1ee856d095637d45af8c1305460a645ff92ff180606842aa820d03ce1c3c39c86110baa302c7fc913f017e102c99a8bfd280e4e3a2c2c577072e10f41eb418d9d920e0c0b9818c8aff16142bf542381d63ec2a10c4891ede3ec29fbc5f905a24fda504c95514260db4524495586d20d9c504494d929a253c1b689548afb151c2be537d953221b406b89c0995f4df465783ff18194df620083fb1815418e054906326f9507e10e8900a83b43845a8541b885e149c226405d813a0172a0cc3fb26fa17543ac86d707d14df61fd937ca82f23ec26488fe9d1306747445415967616cc48f535d873e0f225dfc61326b90046729842500220f3a5d0cbbf1a62089c5d04bbf843608745df541381ae273229cc53908a54b860628140a3730da497048b5916a46e447754118be24bf430a8640a43719ec90d45dd849a177283cc36720f1375e2fd8dd6a81f0d9c359540d8cbe)) (q (ReplayFast.packedGroup 6 0xe94605806f073a301c1ca801b015e2fec3b28c0d084632bc80d842d0e7e3f64a23856d0ff20a5c14a806717fe30040ff82a88ff31fe4606901b0b42300c3129337157e301415386448e7f303480d85a1015e2fec6078527156e11243ad873f109a2ff46f18c030c4a2afc83885428ecb08341d283a7073a007c0578bfb16be10a4607876517ee3be42578111126a3f8c1c0831718091d96106839d074a426c214c531269a115c2fb84fb085108361ee92ad17fe162c0fa8c131c3a396c14e82970ec9081e103820d17fa378c60152ad815e2fec1ed84af17ee05c424883dd0ada437460a82a7180a0c4c08282a10dde300471890f0a1bb02bc5fd8bf702e2509ca2d501b815202b480d50a59bc62ff284dc0af01fa04a2838c6ab0c8d417605580a720372fec0578b62988709a46214f27861a30126aecd5d00da50ba733c621057d39867308c069c9f1db40028f268dc70a7c151829918022ffc601806d034241c405386e303bd391e0338b628b6f301c1cb85b68e8f08c411a8c030e7a304a10ec21d180a080ca1a421d843a30340c4c057015e2fec0b8842f015a1c7c5ff830d070206243a38e55116b4184a174747815e2fec0b880571c66002404d4189815e2fec05681711be6062238fc30d033a080c0f2870b1cd637cc36d8709801238ca10ec30d015e2fec0b8821d17fe067410181e50e1637cc082849109361c2210ec0af17f60d8410e8c071c3a07fc1188c0307161d1c055830d070205c41338ec90e3a1c7c72a81898dfa391c0a881888e8f0e04975942e843b0c340578bfb07020d840da87471f12087411a82970716300c10a81b5116a38e614e828a843b02bc5fd838106c2304c10e8563120229ec118838a8e8f02bc14b838b141912561868bf6846f0a5c60140af846e07fc0578c13043a396c5fe4237823208dc1518c05015e304c5fb8747182204946078297180638e418684949c7308dc1528c15052e300c1518c050e521c7439286e702fa0c341bf8c51020a30342488df58a6a14723a3c237054630143a386af18291d96a0394328e8f0a9411bce4f17fe08dc1508c010e8e372a2ddc299259108de0578c131c720494607869917fe04645fb830f1bea010460a857303fe08dc5fe819d20ca1c3c3b4909b0b76302430e861f073a30341e483db203a115a11bc125181e02bc6098bff182a15cc6fa81ff046e300c31087649c7302bc6098bff182a15cc6fa81ff203638e23b2c6990b761d947208e66a03702bc6098bff0ae637d40ff8621180608dc5fe940720ca1c3c3b48e4f0d3216e26facbff1bea305480d8c03015e304c2b981250232303c5fb82110d320c3c0f5870f0ed238742b985b91bc6501a80dc0af182615cc10686211c730494607811917ee1a6418781eb0e1e1da42dd4df597fe0a6c6018125181e0a846008747834202bc609820d02322fdc18781e50e160a9c3958c05092b0dfc71c40af892a30243a3905d182a30140578dcb8536300a24ac49517fe310611a94550036019a24acde117fa078480d8c051bea07fc11e8c0306164ce41bf870b1cd637cc395871d1882305415090cf18020e94134812505720464607945d092a2fda620cde117fa37d40ff901b180a4ce4735871d0e161cac6f9823d18060dfc18581e118a2303408c8bf71882303c24acc0501fa05f418f8343020a12546e58535182137d680d8c0503c2019c08c945917ee0c7c18988ce815f42945ff80af266a43746fa511597fa501ca0f4efb9df6041272ecfa5181531fe1ee839d180d12962528ffe988305f41bf812516c6029c63f822117fe397439082bf053a300403686bf0c123102057cde117fa07fc99c8e6b0e3a08f4601837f0e8e305405782bb85423002057c7471bc22ff42d0826905760ae40578626a037406c604905d8e8e50b280dc29f180237845fe9115047a300c0ce81ff03c2406c0f2870711263f841538c150baa302c769846909223e942b683a502322fdc82e8bf909d2049425b5115853e30046f08bfd0532080c601828b04d2229a838c5732859406e5ff830f1be9399e42781eb18021d8e18584e1853e30120f6cc150c4610cc057856d0922406c5fb805302fa003c5ff829d180240043b186110baa1abc60584e11821003e0be8053062641c436d8e671cd6003c0f650718012002c838501b87b250927fdc06d0342427c0ef8bfd03fe082c72d8b6289c30f64125869f182a12442b6806d095e146c2748bf717f2014c0bb91151806138422983f7181a174c31180af203513862b684e917f2445460184e116be3fec9568c0ca22b0a5c14c8bff180a0684189905c9ff702bc7fd505d83da1bb482e469f982a10cc21e843f087230346048c1118161294607869f2556146c22b469f894a44fc849851b08ae1a7c307911515ed518630e862308ae3032a2fc4af1821377e2188ddea8bb302c60680af18063ccc11e842307fa23e2a2dc49128ba516c2b98c131bc243dc5fe545d8e1637cc1878104a8b70c3c0f5542783fe396ca135459807e509a97ac75b0eae395497a545783fe37840338bfd003651541018bfea8ab162c1ee545382e61db2830c06d0db538fe184831d16c638fc604843d20c242a68548c149c7f04341f0831d16c6024c1849453182a10e46058e3f03f62ffaa29c56d054216446008bff21e2083c19347098e12) (ReplayFast.packedGroup 6 0x10f40858c0320ba004c0bd8b630626043c602410b818a302404d8bff017e2fdc0bb80b1052a0a646008c0506920c4c0858772813708dc12880bf17ee0a8c04d8c0484a3031485a8c08846f417411b417b818a302421e80bf17ee01ac0bb810381621baa04dc17700d6014c058809b1be605e471940c5820602fc5fb80c502f5043e14c829f1806300482e820b055103161288b63021e3b1c08180bf17ee014c2c8858b052e0a7460a8c1318063004151862120ba0894602817d018a40041b1835f8e420afa128c103017e2fdc79380bf17ee02bc5fd8171021e3b1c75e856d053207d414f8c0317fe300482e8ffa821f040c05f8bf71e4e3b1c00f829f054e043a127c0bf17ee0a64602829706262ffa0bdc30f17fd040e05f8bf7003e005c1ed83dd092215b40818b63015e2fec033817103fe07d477d8bfe8207040c0bd8c028207007c1ed81030dde37cc71886cd04a2093c5ff4251a0ba3a3c9d68c0726a2304a127c20b105200140f24103817e2fdc0588491020505ee05f8bf70162007c14b8299052a2ffc6028c0107b60f74248856d20aa031e37690f0818b031460180c7213105e605f8494818f02fc5fb831303420314601817d00da014c058801f02f61c5436d82530c1e1cfa062c0bf17ee05f403680530162007c0bc8bf9049e302c0628bff062605ec39986db06e23d24216843706fa2fec6068c1102763c2a062cb5f02f22fe406280c70b263b1a127c17917f2031c062801f16be093c5ff859307b9093e0bc8bf9017e2fdc0be806d00a602c400f81a1062605ec38a87330db63a1c1b882ad09d238a4608870b0a2a37cc82a417b9caa39ac0838ee121e105e605f8bf702fa02c409b80bf17ee05f4125806d00a6007c37a809b01862ffc1ee82a5003e043e34f83da81871bdc39b87170de639ac0d08313049e07941568ed4817f030c60a829b18060a945ff8209054e30141508c011e1e030c60a80bf17f20a9c60282a118020d240bc80b10217042c38340c38186300c14c8295052e30146008bff021e1c1c0bd856d061643c20bdc10f0e0e030c601829717fe0a64602829518023b1c604830b0ee5043e05f8bf90186300c14c8c05052a30041a481790162042e37881368187030c060801f003a2d7c0858bff02f63024128859307c6043c0fe425182f630240858bff003e07d41ee417b816202fc5fc810b17fe0a8c602829d18020d240bc905d00d605ec5b18051087a026c37a813682f702fc5fc810b17fe0a8c602829d18020d24060835f002e3abc60280af17f60e0c82e82ab0e262ff4116838b11b9042e00b810b03fe082c723410ba0ba05e405f8bf900d6007c0bd8c11087e042c5b1801318123a9482e82a918020a7c8668c04802741742bb909f17fa03640098c0c821705e402a80bf17f201ac36f8e310216302472790be8217007c08583da82f7007c0bd843d1dda30220bdc05520ba05e405f8bf900d6030c060801f0dbe38c40bd8c0502f202fc5fc806b003e3bb46048577219905ee82e829f288a300460981a104a242fc5b18df1181105e605f8bf90186030400f8091013205ec0b7817918222fec60282a7015e0a641518c1516c6300c5ff820b1be2062c6044df196be1b8c2578c131be20f8a3fcc3f709f613ba2c9c58f0b26199a255c02116be1fe417691d109560f6a3fcc01d022212bc3fc8c109cc7406c78d4b4f980230143638e41041e3c3a496c43d0aee0f42414c20b21891d5e0578bfb181e149c220829b1806142c0ba85410862406c3ab8fa50ada16445ff8803213d1d5e2208c0b0eae2ffc2c883dd073a108c1fe8ab68eaf01bc218901b00aa427c7fb856d0eae0f741ce83fd08911c265ff819d181242fc387874b10524d3c5ff8c09033a42fc3858df31cd610f402a80af17f6081c606901b125a303c08e944717ee1b6c1878708925b406c5ff8c09033a42fc387875f015e2fec496941b0c46187c6018f33182521361038c11053630543fcc29925fd1d963878e410e961b1c1e8800700c11d6680d8057015e3ccc5fd8c0702ea398a39fc29b182918ce14b8bff0b6f0a6c2bb8c148853378410a8bfc840f083460480af17f610a46098633180602ac2db82a7054a0a846028bff180205cc1c182070aea213c3858e6b0dfa1c740c78eb3057d16de6018c1318123054310873f1c3a396c5fe82190b6d1cfe6098c09182a15c4601873f053a08b40fa8c0105162ff413489728e7f302460a8c0317fe004c1204633982630240578bfb052e0a6414d8bff180a2d3c2cc820712060b241c08a7c885308346048de117fa10a46018f33180e0a5c1cb829b17fe3054a139348885337845fe820d181202bc5fd80ab085238740ff823517fe0e1439f8c15054e18cc602845702e64ce428f93a50e151cfe0578bfb070a067405590bf0e1639ac37e871d18860afc6009461053e147c6028173031d10a61558de117fa08340578bfb070a08542148c15125a08d4151838b11c910a60578bfb070a0aac5fe82a705420e2c600828b25d508360578bfb041a007c00d839d074a1cfc6098ead18060f9c2148129181e0e14257893502210f9e00d8ead180602bc5fd80ab074a302c037839d180e3034657842d0eca303c29384490eb21b5c1f34765815e2fec0558fd9288e161c2c58c1517fe188c02a876d070a0824732473f841a)))) (q (q (q (ReplayFast.packedGroup 6 0x2fec09b8bf700a605c415d8c0d203600440ff823d046a08ec6018bff17fa0e1418790f30e1639ac7188df30dfa1c7471983fd057e002422186de80230aec606901b015e2fec09b8bf702e2014c10e8c0301b230540088c090b0e433c7d283e7181630447fb85252895004615d8c0d015e2fec3b58c0b026e2fdc008849b1822041c0359430820f0874601813717ee014c0578bfb02e20aec606901b085e1db437c80110936304424894490a3e1472008c0af17f604dc5fb82bb181a406c21781710022042c06cc21d18060aec606901b015e2fec09b8bf702e2014c2198623020e302406c8c0f2836125c97a40d998120aec606823717fe50dc06c421d815e2fec15d8c0d203604dc5fb817100a60a6c60a84331bc6019c5fe801b0252087460494550849087615d8c0d026e2fdc1e68237043a1c2215dc3e30b42040c60a813717ee02bc5fd8207182210fc6f08bfd02e2014c82e82bb07ae08d4212cbff061e43cc38f8e6b180a510c36d43d78b42040c60a8107826e019c00d83db28aa041a15dd05d0b42040c60a813717ee02bc5fd8207182210fc0b88c090576126c00c8041084a301c2c2839717fe0f5c11a856d1aba0c240fe4137a882168409b8c0d020630541038c11049e37845fe80af17f6148c4268c03042a0ff437f87211886300435784e087fb4174a2442bb8b42040c60a8de117fa019c0ff82350e11093e0578bfb02ea084e1038c10826f084c0578bfb049e05d40b78c1117f212bc604876b026d093e109824f18063ccc15d829b07fa305460884af271a429215dc0af17f6302c3b582bb18110ff6285824f180602bc11e82510882084c14d8c1507fa12a475683a50a82515447f945917fd0ff6218850b049e300c7998c0704a2406c2208213092202bc6048397079e1d143ad844d0c0e1d6408e85411005084e00981110852303405783fd18122fec3b58c0b086e093c601829717fe3ccc603901b063a18cc10994291ea510de5fd817502de50f2214c3fd1812004c088831d023a303c0578bfb040e30440ba8523092610a4601905d070a063c37d87451e0d10a62d08103182a37845fe8f3327190ff60098111023a303c0578bfb041a3b4c60881750576303449a838507c7213460142bb981611041278c03047a3ccc21183fd28ae23e2127c251015e406c220824f181204741068c110a8210c40578bfb070a063c37c82ab05761db402a87ed17fe0e6e151838a857701b43f78c01053e0e2a128c0af17f6149ca20424f823a02bc5fd842f00ae406c6078527070a093c0c78bff0df61be410491df0eda042e0858c14849f02bc5fd8385055608d4214839311c908de1e68297180610a406c4213885e3b7206ccc09015e2fec11b8bff01b215dc5fe90651cd61c741094237815e2fec311842f00ae406c3a382370e4204745fb8171070a1b7c3cc918d0f1908de0578bfb04270e14628417b868e3d220bccc07005a082ca2790631cb9043e5fb817d1d45041e86e8bfe816300ac82e805b0d8e39bc7f0818b01623002081c29b1826300c82e82a705420a946028c0117fe0c2c1bf82091c5239ac720871d0d8e0ae41348bfd1bc2018c5b140c7a8762d8a049c4550a02115a001cb6320ba300c049829b052e0a5460a8bff180215cc109884f00061d94604400396c64174601829717fe084c14d8c150ae60a54600884f1c821b1c38787690e161cac14c8c05014a2fec001811b181e0c2c0818699068216e403082f5038600940168bfd03b6031c603400397ee4174601829717fe084c14d8c150ae60a54600884f1c821b1c3858df305323014405800300c1040e5b180a517f6168411b824517fe0c2c82e8c03012607fc14d8c150ae635643858e410e561b1c161811b181e1a6403083410eca009401682f51812301c0ee80c789563762062c37f1ccd02fe3a680bf01871dd460040bf873610e43a083d10aee02c614e8bfe81231b3c39086c700a20a5c15282a318063054602905d044a3d3c1b58e6680270314604801317f2024421d8435026e3042048c103021e2ffc0618c1100262fe405f8bf7016213a4605806f0122031c60a82a7180a05f475040c78122004c5fc80c3182213a46058103021e2ffc0628c09017e2fdc2bb800f0e8630142ea90a08123040c0618c11017e2fdc058809120ba300c127829b052a041c60a8c010dd21b5c0634103821e2ffc0618c11018a3024081905d1806093c14d8295182a30042bb90f10b3a031a081c0c5181202fc5fb8497181e12440618c11020605c47ff8bfa820702fc5fb810f17fe0c3c0618c1100262fe4081806f026f13a46054103817e040c5fb410f8186304414e8c01054a305403682971806417405f8bf700a60a8c602817d0dc21d54063c01317f2031460484e90eea302a061c0c317fe0a8c0618bff046e30140628c09016202fc5fb81791dca39540618bff02fe014c45a40c38186300c0628c09021e30542bb80c5181202fc5fb80b1052a0a646008c050626031c772410f9b96030e05f8bf702fe0314604849b016241740618c151ca6042e03682ba8187417405f8bf702fe0314604849b0aee50dc7a9938b07ad026e21d92e88027004c04d8c028027004c39f409b8026305404d8bff017e2fdc0bb80b1054e0a846028c010692030c09b401381362ffc05f8bf702ee01ac0628c090aee) (ReplayFast.packedGroup 6 0x3004427870f1c821d2c36383d3000e20a2012c00300222ffc00480c68023000c0048b63054a30540578c0d01223024008856d04420092008c00916c6000c82e82a5182a0a7460082a3180a02bc6068091181200445fe82ab20be0624603802d0442002402d8b62812302bc60682a3180a0a7460082a5182a000c82e800916c602449a8858b180e3e940168c0b0342030a048c2a5182a000c0578c0d0c460a8c602829d18024174155800916c6304c3228225120e00440fa8bfd1f4a024202dd1a70d9e0dfc3908c50804b0aac0048b6320be188c0498024802301b4028802b042e09a40cf805b0d8e1b3c73787211fc23a1c00882b906ca18143b640af853a30041528c15000641740048b63015e304c112862101622ff472f80110ba6175438e8c0b0d963a647a38c068163000c1528c15015e304c310800916c608941518c05053a024405f80b1120e4aac7d289030ae2302205fc00916c608941518c05054a305482e81f51f4a30240628721287102c60048b6320ba3a646038f470d9e1c8428740918346000c0048b63044a0a7460082a5182a004c60585d501223d1c603804d00460e741d18c090bde15c448281f515dd02be14e8c0100da0a8c60282a5182a000c0048b6316be02bc604858b1d060f747d283a9181610e42ea80b1045e43e4184922706322fdc0be86be8163300482e800916c62ff410b837f0e2102be14e8c0100da0a8c60282a5182a000c82e800916c6014421e80bf015e302c74c839f0816174c1e3943f009a1b7c5fe87171fc102be1518c05053a30041528c150006417415585d5015e07fc117837f273502be14e8c01054a30542ea80bf026e000c0048b63015e06240588bfc8313068c026933b21f102fe1528c15000641740048b63180e00b40c48c0b017e1b1c110805a834341740048b6303fe08bc02d8bfd0d9e0dfc13493a8831300245b18c07005a0a9460a843d053a300403682a3180a000c110905d00122d8ca1f8e22826f0a9460a843d053a000c82e800916c615b42c181f5026e302c0bd8c07005a0e5c0578e9682f7042c9558e98826f305460083e50baa17bc48280af801208845b14025a0ba00245b191a7004a001c015877117fa1d240d1872103b2099c15e40938c4610bc0048b6320ba1b1c36887410ebe0f52001cc03213200245b1820f0126300460180af109e39043638003181a00247318b6281270a54601400398060a5c5ff8003182618f40818c15052a30040498fef07f202bc0d08299026e301420784171816301c21c85d507320fa43a887531cd61c5c878836d04a504de5af86ac8217102c22a41079cd643c2057c29717fe02bc2db8c08815f000c609856d015e303431e83e108ae13442e340d9888232bc8318399234e1804363874d07d102be0048b630006304c057823917fa00ac0ff829717fe0a548d38299169d02be14b8bff0ada000c60980af053630542bb8c091f4a0364606863d1fde376416b80931e75036614a901b0006304c14d8c15052e2ffc2bb8c090ada3e946058c0118fe030e21c83991de65062057c2cd000615b42e58c12812f1c0c3674003a132000c2b9873e800700245b1822700122d8c14b8bff052a30040018057864e213a029d45f17ed004613482bc8013004470e80091826396c88a40118022300c029901b109a3032029c011180608c45ff81ff0012304c0578bfb05360a6414a8c15180a30042b98173055210cc21f8213181900460ff8009182602bc5fd905d002230340298057182a025c1168bff00aa15cc1c2824f041a399c608871d0e4210fc7358f510dbd025e0048c1300ae30543108011181a417415581ff015e2fec5fe809717fe0a7415181f5071630041458385049e01b41348e5f0f4a39443068964812f0024609862120ba02bc5fd8573033a079c5e78e6b04d21c74600879509c1015e0578bfb054e30140b98383054a2ffc1508c01034207fc009830b1cb207946ee8bf90e16050c39a817b0281014e82e81ff015e2fec604805700a6305415282a1054e2ffc6008c0500da06841c1817303be10d421d8c0b182213a472c8bf880a7014c0088c0d03fe002460980af17f618841038c1102ea03649d583fc80a7302402b851f00a5015e0048c130aea15c485440539812004460681ff0012015c029806d1012300414e917480af10ec1094053815e2fec0298c0500ae4174a2987191d620362029c05720ba002460980af17f6510c1538c150c4210f406c871b0e321b5c3b6817502de30445fc84e9053e030c605401183fe002460980af17f600445ff822d17fa0e1404b8bf702e2014c604873d0312513460a40538012304c312905d015e2fec029818f06be1bfa029c0af17f61494029409784a202bc5fd801117fe0e141168bfd0012304c312905d03fe04746078699012e3024a0d875b0eba1ca43b38721068a16f40df82c0812f11040578bfb041a30442a0843102ea1d5c40188011c4a3052008c009182618940ff80af17f6004c0088bf704a2025c60480d90e461d7c7ef8777182212bc18e811081b34174057942a812f10bc2ba8fdf0eb61d147358efc802341740ff8009182602bc5fd8171002230242178cce802300440578bfb02e201540048c130c4a41746ef8053841a3042008c06f181601b4600809720ba3b4c7d284910ada003c2704009815e)) (q (ReplayFast.packedGroup 6 0x13e47b846cf82be087235fc5f125891ae60348c208d3f11849db42f18cd6435212fc2f104bd1a0617792d88c6f1a14746463388de484a318c5f12611184617691d08c1b0e741d3848c8c0b012470540b782ee02da2dec5010a8516e632e8f308b6f03c4049459d8b4a2bba2cac2ab088218b22c8c5f91e45105e20b93428b0f14349ed45858b4a1a6a2b8c1f9036514d60c981668a4f38ac7bf450f89b23dba270c37f0c51135e1bf8df8899b1a1439d44af89fe442a255c92706762d2a254c463238237b224ac4550a751136151829d06ad10f60df8fc4886f3cdc47988c5067626f2218c43116b6182c5ae44318c06181c5ac442b821e4dda214c07504f11096334868708d2199a20bc2a7233d0ff62f682a10bcd0f8e282848687af0f5c4a183e312a20ff4194895f1bfe1a9c4b684dd024225bc7d6838e87fb0f8c4a883fd114e170c4b989710b8a25d42d0840f8a8e181c207830b1bf1103e340857a87fb0f5c4a183e327450f9e13181b287c70f8c1f3895e87d70b7417e43e79c1a13041f384cd09ae25bc4b683e98a1a19ec8cc907a87cf032c4b590db1bfe25bc7e3896c87c71a2439d90db12de13541f1896d05d639ec1b3895687c7436c4b7868909aa045c4b68fad06450f5e6ff83d687b70a8c11f43d781e225ac4b6845b019648bc1ead29506010f4e9dd81268753148484543999c1e3c740768eb8872f151432490110bd10d9602886612709082e009859683db082c0f6435fa4a62b32193c6310d5900c61688640804f009c018803317450c6618c8900863b012c7804319a1c623ea160c5c320dd0afe60f8cd704da334a15ed1a7085e41da15dc1690086059a0b5c049008a05aa154c24d240509be64c8dc11b661e9c5f740bd817a448a134c1f306ee4b22129c1971ed1094627f80f1091219942328467247a0c12127c2a1054e0d5a11bc2e3261649a2116c5f91c2d08ae7d88e90843b010c04342138d1607dc70a92c9021a199432c866309760f64966829900ca031c11f420d940e2842105c2111741081e5418a290652274a0f6cba1041e080c5d441eb8be642320f3c02104ca0a8442341df88323baa0d0c01d002e07620cfc4450c4d06262fb8dd482f717e40e791ba82f31184232932282eb17e41698646826f0f0485d410fa7223c72081c2e301da0c1206cc55707b21652063c049007e04aa062c2e324c1030e2fd8292817f0b8c78e8e0f071a0c84024822a816313fc2a140af88821502008c01118de313c1348c64813317e42fd84548127133c7c540918bfe3f9a02fc4c520e5016e32f8fbe80af17d412e85ec80a7008c2ae826300a30fcc78940258046374c1df932c8027198c32d8320802300446b9826d1a790046137826b1a6d003e20887b0801317ec27d842a800f3fac40a90df15f1001626384c9151d000e0048b6300222ffc028800317ee05f4602829f1802015c3638e411e3d000e029800f181a00940038c09000600445ff800916c6082c00981110612015c3638e411c5207940f58c01000a15b49ca8ee31816301c15080d91829015e029800f181a001c604800916c6000c0088bff0416016c730405380122d8c001801117fe082c82e8053180a0a7c600805f0ada015a02fc053180a003c6068007181200245b1800300222ffc6ec817880a701440038c0902fa06040294051801e3034012800300222ffc0048b63041641740288c0100be301c016805b1c461b1c0058e410ec6079202fc00718120e740288c01001e30340038c0900060f7414f83db180a0a840f64051801e303401280071812000c0088bff00122d8c105905d00a201b415486db0ada1b2c63f805b805a469a007c025000e3024001801117fe00245b1820b20ba0144007810305423004036805b0db60aa4365856d1e8e31fa02dc00f000e3024153805a801f001c604800916c6000c0088bff04164174049856d1bb2301c016800f1d2a1d42007c0071812024c2b683dd072a0f840078c0b182a017c02d829f180217540488c13004a2d7c1f483f908aa114c31b8099182205d46ed8bfa813312bc29a90908127003c6058c15000e302402f805b053e30042ea801117fe0094001800916c6082c42787070e1e1b5c39c86110c3a11541fc83ea80bf003c605806f00be000c0088bff20ba003c605806f00122d8c0288025000e3024105856d1bb23a6c603405f804a000c0088bff00122d8c105905d00bd02460078c0b00de30540038c09004a000c0088bff00122d8c105905d00a215cc3718c0500b63d3c3a783690e32399a02dcc0502fa06040b98bf718222fec2578df4801f001c6048fa50ada305402d8c05000e30247698025000641740088bff0922003c9c78bf680b7001c604800916c6000c0088bff04160a7c6008fa50ada05ec4278c071c8200b43638828804b001c604805b004a305421c8e5c804b001c604805b182a10e4605800300222ffc82e800916c6082c012810f180a0a7c34f8ed280b7000c0088bff20ba00245b1820b004a043ca264025800e30240048b63000600445ff820b20ba004c71f8111095e304421f8c1502064eb415382a10d8e301478c8c00800f004c02d8099004a001c2488e3f0221016e0088bff00b6000c0048b630416417435c405b8aee15d40818c14800f000c0088bff00122d8c105905d0316305408182a10aea) (ReplayFast.packedGroup 6 0x301c5024e0b8cda06226fac555265537c66218a7a9bbf14249b34bf7859e2fdc3ca4ddd9c1a48c47074ddb94a616bc52c4dd592a226840df908526de11e41f54dc99b92159c12585450bd10a462fd80830521372e9a286289b870d849644db7944e16bc5144dad950216bc5414d5d866e27326acc1b50dd9354e19689c49a6f487c5624cdf866e270a66bcacf199f29d41988a1a80a70efc1e08052995f09748e3805686b717841ad45eba27a4a9a1aac5eb06aa4e122f5c5f307e60a9c2f54c7f836a032c7ca4c6581963e4a62fcacf24aa2bb262ec47126b2008a029c3c7270a04fc0294c43866e272a610ced10ccd100e5788403157530561f983ca982713dc29e4c11a7ba2b3a607c4cf1f39303606f925898170edc53a4c09839248f42ad8862980f0cb44d44c0589f63b3a601c3bf07c52ffe7368fe481c703cc0714bfd83f24a225fdcbfb1506283419680e913612fee5fd80e919492fee17a8337040d2fe62f985011f092fde09083928a7314e48c9442f89f23e621e7c42f079d030e04180c28ac3158423d4ba981ee4bc49964b5f899a172a5aac5f91f092d3e27b8fa69473217c1968854930b3ee418382e9247a2e8426784db09b213045af8307036a3ee433287951c1e07443788b55147216844c28b4f17522fdc2d7887715722b744b88445085244142974bf7944e2b8c56c8bc98d06161a5d4ce0f1742133c26d8a2915b61a0c5d44b4f97420b547ba812503ea091a51ccba1099e136c7078b4f14722e8426d84cf1c1e28a456d8ba99742136c26c8b5f0b0e2b925a7cba1099e383c9d08ba109821a6a4c2c5a1000e261416a8f75024a091a141c2831f721994078830709f22d3c2464b9992122bcc2d38aec969f013479542839f720ba43328b4f01e20c1c0e980230de20a0c306850717320c1c14c9163053e4ef25ccc2c507190a0e7dc80f105d20c1c3ca8ba109822d7c32f8e190cc6383c7008ba9179e43e45fb9343133a2fe414a8283050a378c2f48bff17f62ff40a083891792300c5cc820f19bd300e1a49047180310c46d64bc99aa6083c5e44bfd81e20c1c5fc8fb917420ba46f18e0f099e2ff25ffc0f10a0e39d25fdc0f11f72197c3318e1917421e545d48bf726862fea5fec111024d2fee4ce84c1208e24225fccfb90cbe198c70c80f1060e1e545d48bf71c1e2f3c87c82e9169e074c1c981911cb62ebc1c6866500461bc48b19343036a0a7c9de88ef076226742b5890097ef0b143bb4bcf8cc6197c2cd82a528192ea62e885cd19aa0a9c9e54ba38ba2166a5d0c0f11f392de6574900312e12d7e0788fb90cca2d7c27c848c96bf38047dc865f1c32296c70080f11c1e2d7c3ca8b6391be0ccc5024b5f96be38045294b5f9c023ee432f8e1914b603c418383b1036a2d7c34c856a96bf38040788307169e383c7dc804d03b2449c0da8a050cee4dbc34d8a590b4216948cf8a55054e50325aac0f11c1e141c701899f032205b41e9cfdb07a52d3e1738fb8969b141c2474b3f8c02175c3134985854a0a5c98a497b92f62614262897c928f22dc19d89b0837306e44a346258c3e18946cb4afd94822742547ca150e6e16bc520c32d144d28564e58a11865a28824dfd1e316aa44b45ae49bd89aa37a24cec99d25264394575499d95f243942d889088ee71dcc4bb4957807e391249ac0ab070a427411186fb0e520cf2493c331114512ee34784bb212e199446e42b5855a0ad44ce491b80da01a40378c5e91e713fc24748ef9ba61232204c3b70811237691392d6813701ac04d48c58d1a0c8a45cc70f09150c8e171832290db0eac21548638cce11c6238846f0045217642e8a4111aa0cec509485d90ba24c41978aaa90bb0ccc19888ee907720ec431885d066621b2431c32f0676218a41dc839108a0cc441d43ab87564c2a45ad157151910ce26284c9123510b62178433085a36da440c3331429213649e88b1056623da414c21b219520563448e1890032a049588af88fdb2c545a68b3f09862cba3d2cb450a1a2cda3ccd0a7171205c45bc425b8bea157412d85e88f2b073418340c988e203221a9c35325c1062e04e818a8eef0a9c1c647758ab6157438745d787f6175a3b9c4c912dd12e623484b88ee3156c1fa85ee8c43370c3108d8e816b0dec1798dfa80ef00bc050826b016a052403b476b89fa05b23b4c06d00d231723b3c501089e10823b2c4e71f62138c24444278cbe198c2cb4421884e43042104763a26e21b23aec25b0aba4c6a3adc4450c591d662308093099e1bac387839d090d1d5e038828a8ea71a4c653475184964f3a3a6c24b25551d262d98a7a8e8f071c0e780228e8b02ac15c93ab031d1d0e05082b88e7f027480a473d88c23ed2325c3670d6a192c9804739813e01ea1b1c36306991cde89789d28e6b181c0cf4723937e0cac47a4721a2a60cdc45c4647889e191a38fc51b23111c6e739850b22a91c6657e80d7110112de2348fb31e7a12da38bca7b1eee272a38ac1311f01030606081108e270504279471189b62b92387c0e101de008a384c109238500c62e280308e0719ec8d246ff87de3d3237cc0a1274d15f6339857c8def13549d846f588663aaa319c6610c6510d621a90868de717ec83e40d98d160362378c50524cd1bbe0d4937a8ddb0b4c9c346eb899e4f02371c68b26e91b862fc92f28da3))) (q (q (ReplayFast.packedGroup 6 0x11a427d8f7d1f6613b409883e50a82343c06587948a8328942a485dd12a112de50d83c31432391c1db90210b420e1c2408d1b0556411409293f080bf3994103840900be0cc41998a4511ca094425b84c1199e3bb225bc4b71ce5017e1038a0d0676233c02f825189b2094202fc4091cca3b741bd81011436017c2628f0680bf286c2a083c314320edc02f8d9d09a628722a0c5f7089e45da29ac5f70c8d149e265873c8a27146c25c44f18bee41f225bc13114ea15849768a76887f113c2de44099f82040476e82071cca2fec963866d069a1024701843f066229e48ae8a76887f287c8ae8a1c88132fec10392c70cda3efc174834d0cc60b6476e843f0cee0cc41998a45258223949ff923d12be400c2c28a7f081229f221fcbfb040e4b1c3368fbf05d20d3433182d91dba281450692e50ce20cec46793ff247a25448018585144a288c204c5f10c2610161fa85e6869b064c7a190c903124ee209ac5f72129040608081351452296c115c36d1c12142c1a6813121ad04d609a822b1df21464202431589f2118c18a440584563be409a927a862b12bc0cb84d90eca150c2799135079508ae202813502020c5460384090cee0db419689d108c613e421f90470d6a130474c850b09123eac115839f096d10fe27c846309b212bc2858765242e13cc60a89ce8813301c50a840906c210fc82384c11b9a13e47ce8fab04560ec41e583f32096289221fca2709fe065c26c85430b2a0e2a204c9a106720b74513867110be1f1c1be904709823e740658fc9143e1ad428885130a461484316815310b20bf2202c135151e040409a8315080a0cb47018fc91d32411a202ce031f9237348234315840e04d60808283062a3b84080813524020c560808a211b6e411c09ac4c11741040609a810115da2be45148a5b13a60b7c18a8c1127a217fc303860305fa4ecc5798af70ea23a3a18aca2906da0c54739813109fa19f45768acf0d6a142c7d784ef09e23ecc57b845919560fcc0c98408862b2bb456784fd06290d961258396820304d421f8365026a2854293851906ca04d450a8527130a04d41b28405142a149c08090468a4f19c451389a11b6e0ce486888cf143e081c6ea8495859e386a21fcd531435101609a8495087e101428cc32d0e6d101609a8495208e0cb42028206892b10fc09a8db7208e149c103443f826a2852202c195194d0d966038135826a2b3c5768af91452296c73993b30262092c202887d27a217fc303860315e62bdc2aa83650bde4f3c92a8ac107ca45a44bb4405959e19f41b68e73026213f418a840524963eca202c53519550c561b6867d1ce64ecc098824b0d6a142c7d984ef1f5e2b6c3308af720e6014456041358a8204d40038ddb27b219c418a85af080a444c26084c515b21a2c976851b1e7a12e2202c13527b215046ed8671062a34e42d78ef9133a0cc477e856115b20db435a850b1ce604c47d9940109f60f943ab835f157e45a44ba43159df20db40038aeb10ee1acc7d785ff0c3e26fc2aa81eb27662ae412585ef279e0f942028970826b150482384c10ce23bec09a8a1b10e24ecc1258e7302620db456686b527a2142c2ff86070c062b2456585550bde0d949e785e907ca2acc4b586ab23de125456241358a82411c77d84c1098a3c1c0809113199e2b62080c36d05be131426486711ce64ecc0988f0f27a204cc09a86b5087e181c19985190ec239547358101109e0c52787ce7525da21d2783c4c125ca2874667c4f7199d3bee2608a4d25ee131427b8a4f199f4bb428d8f2f096e3cf41d284bc8a8313f477d85411df20cc46678efd9b5a39922a0cefb09fa411c2a08527199f06440748167026239ca2a0cccf208e13142a08efb1ce604c477e833125813bf627e853581d214d22a0c4c125ca150450e4efb949a376c77d92011409372e3018dca8ee71dcc4b54efb8982131497b8a4f0a83064c074851b1e5e3d0c9f385408a4f4b940cac1950a4d3b867708e649df336dc5104ef394ea434453c4e759cea21c2776c33126053b9628090529dbb46e476e8a0c9dc30cc46d64edda3720db45224ed5808a076a0d7c1af04c93b1e19a89ca9d7b0cb44e64eb38762032c7c645ad8b5a2b9a758d28b14193abe1258050930b0cb44e8428381e226141414aa1954226823abc2cf039a0c047ad879507260b641b080cb03060d2c0a9824b0ead3ab60788f889d5703c47074ca5826e008a103cca5040d3a9675288b68dbb165436e4ea5837e229a652cca5263d3a8e19689b081eb03d40124ea192e606fc4e64e9b82620d8a74cd20513913a5e1e586d08807100c56f4e95822204aa747ce8f13a53a4656f84c715a9376e6ed8a5a82f319840bc4e8f837e25da273c5070a1e03ac26c81930a7a139c0b34e878b6616944814e8395a643a48a44e7590fa13144394e6f90f2404c4254c7f890231fc2b44ca5866e3292204cac118be140c736847b019613047a1854300e211042044e6d98be11fa733ced11ecd39968958aec9c8b2be45608c5f1c8a2b92731c45b098a488a730d2b11501397e1f284f49cbb38446214e538cda3e9a2b0c67508b60b7c2b0928699bf337c5394e518bf63b9a727c66d05c65142723c3b721a219242b24e45888a36ba71fc669031138ae7e289029c53137494b4e258982388e22785011d01385697b8a5a980f) (ReplayFast.packedGroup 6 0x18cc349871709431a340fb82ef0cda040c11b420b8d1a0a6414d820a85df0bbc993449d893a06542b0449d9c2237c2064c13b019105fe22d86730ade154c2a884a1093a1b040bf8df31c651f1e2a28df68ecb17fc10546958cd6470476f46479f5e2a9a2b0c693133a1d840fb8aeb0d2a191c56e8ae90ac22b4c6e18fae8ec31a4c0034757a1a64c5c79093228e3706d406583ea8c8f1a4c2d0899d000e1a342aa81f70c32165a2b0c6950d3214349a9454388b638da081c1d1020514661718e0f08131de418042f385e6283419988e485e70cc419d88ce845708ac77c84090202094c4ce80070a3216bc7c980cb05e22b6434c828322924f62178cf9305ca0c040e481d10cda0b7e05e80df24d908ae2a18afd0a8608ac947840905be497494842df8a8608ac947840904a604042b0864714723f24338869b09821c6c0df8e9908c20b7c1f1909307620f041df80e1216e0bcc178843e85bf27244e1920705be01d47ac91f7207e17fc1f2843f07623d143a8c6ab090d1c6e338869b098215ac328c3b11f55191e0c880eb0a0e380c0b38fdb235204a22b0c5430ce2094c34d84c10ac2187e6538585865a4b922b0c1971c360e3c15583610c5a02bc35a45438202360412940af8a1602ba257c46b24d90a1669b8ab2845704041158a27065a0ccc4e8932f120d08ae204810104a608ac14292910ac2180c16f85fb1b950b7e2a18584845719c40808253095e158416f869b098208ac1968333194e3a6445b850521261184167848701c22f141df8746845708ac50f86270a42423a16fc253020212bc2b085d30c3e0cb44e189c9088a067c8fb85ff05bd187e11585859432067c50f45618ac20cb41998495116d15864d083391c360b3c4674543865a270c0cf89c8850b19c433682e5265e37bc7c981b503a6072c06f80f1050a1a6c9728cab066602f493686a912050a166f7866d1c360a142a0c4f70d5912be6f78f930ef2156c1fa8056887f3af451144178c06067a204c10104a62884204899d000e0cb434c89cb0cda0b941808f930506074406580df158e11f4731845924da2b4a204ca2115d619c41298101065a0ccc4e589010cda0b947c98def03a2072414180cb01be2b1c34d93731a662b4c81480bd06c249b46fc8ae684a7081c12981010cda0b942048a7b1b5a0ccc7008f931bde239453a80cb01da037c0da81c926e629dc05e8fc524da29f2204c33104a50b7e4e6934b139d094e0808a211b6e28341298e01040d094e513867114361a6c19b833b098a26844678a1d0cda0b947c98def03a2072406f81b5017a49b43548a22845717fc303860314464d2c512410180be28a452d822b00be10fc43e810114520d8c1298ae514b60b7c5768acf0812274c60884af087e017c0808aed1452296c1b1887d04a62b94567840913a630442fc84170d5a13ec92a8e6d0c9a4f442ff911f2685105e08085f900be2bb45148a5b06c610fc43e825315ca2b3c20489d30caa0cac66a8909082e1684153829f0dda17a40da8539a0322bda204c36d0cfa19b42048977204e161c35a8af715b6142c60284691ce6495456081311cbe45a2204c6f324aa4f442ff9343276616841258d590ad5094e52d8aed062a0b7c20489d31822094c257ce8f05f9102627b8408887f04041b1805f1452296c21f89d30656456c484443f89fa10267298b5515ee409c4bb436380be28a4576810115061024572843f040e296c43e832f1212061c1b6867d27a20e1c2c386b50bfe0aac56d850b045611a41b18dd1159e04c412584ef27ee1aac27d89770c8649545608441207d10fe02f840915ca2a0c52d8a2906da19f42c386b515b6142c27e8e9b1f651026103810100be296c5148a8305be0db433e84f716aa25dc9e886b5200617fc2858af706c637442f88131049642cc277405f8202017c204832d066610fc25789a9139622dc1158ca7138a15844e3836d208e4f442a185a10bfe1aac7c744af887e1024199867700be040414184af0b0a15046559417233e3dd4153836d0a861aac27d85388a83187c47d854109e223e230fd19f054e44442cac2d51f1e19142fb84528b0b2d8c70a8a511eea060c2c2852f14aa110499244af8202017c21f8409066619dc5298add12020db416f919f0d6a142c28682a7053e2b4c9fb846916f23df42f88453232510fe7e4805e8813017c20481011442281421f84af050626842ca84c10d3208b47d592a112a1165619c88cf05ba19c4231822d09f225442c291c5208e288c2a485a1203e289225bc6131f1d12be42f8a0514364b9425789a101ae411c240856307d512be50284af06c2467c77888ce895f12bc35584fb08a645da257c66d1f4e3e145aa8a250bee12dc4a8443f8812217c5028a210202017c21f84af0a1619c48cc9028887f286c2ca84c104a6065c8158951072610fc46782ab143217760dd84288b2b1774814836109ee16522eec9a105ba035c0cb8f6924e225422cac66d16aa3e9c0c48951144a12de50c90030ca2408202fcedd040e399402f84b7066229141158a4514ea4b042b08a770a8229cc27d85438e36384a2a0c3b7204212040658f9b208912de02f8e65040e102476e837b140a217c5068a1f0676233c25b80f1181e373493b8a1c896f287c0c3867114364b9473d86b5143a142c2a083c3143212dc1db8d9c8a83)) (q (ReplayFast.packedGroup 6 0x30347c948d9832e3c5a440c8d9110223d2632c1d11fe5096612c81b293d3132426289e89887065c0974b219642131459b40b9825e02e409649e193e213244f04c0780fa05ea376c5f922ca1bb2204c2e508123e4a2d7d17b0b5d2d8e16a8aff848e2bf6151838c954f11a47d984ed1e7a44fc25e459d86a610fe7d8830281c703cc0e881c901c503ce180830701e64b52071d2d501c60c0a103c3b7207d017e3498207000e081c21f8aa7019e1a4c02f859d15fa2bfc588869300be0b94573897315762d8c7008ac896c7398c8bf8c4315a92bfe067869300be2bfc588c54f0c16401491685d895ff2b9c56f8abb0a92380456483b7099231fa57ec4f1087d2a9e2d085ad27ee073416893568b3b081c2ce8ae8887f081c9f58207019e10fc2d28a10840f033c349820704551cf64a38f9c840f033c349805f040e1cf4700928c8e7b033c349805f2322081c141873c953717ec79243d38a0e380c075819102da0f4c0b34a6b899e11842828c030e1e024a524c963154e409c5244a1589b2388a4dcc32d119d11b627b8712840f033c349822b0d32033c103869308da2b4c02f8ac71442116c196847d18ca272a1a6c66d01d20d3496346178c2e467a236c2070b66033c349805f08da285417289b91f26032c8c8833114ea4dcc53b4a15819e1a4c02f82e50ce223ec7318afc9373286c7318a1c88db11b4067928c88db1cf406786932322017a103c20708da033c349822b00be0b8499782f2910b0cb44dc420788da033c349822b05c2081a236c0cf0d2611b444282f100bd185e1bd902b0c2e1652444d02714d5221644280cf0d26017c1ba8206910b11b406786930456467c103446d910a11b2443d0d30b2d221634980cf00be0dd4179473d8e7a16cc43bc33913951cf645b832d110d11b623681d710ee3d8c86c80491f2511b6067869308da221439e8f9500bd221634991bf133911b623680ed110a0c02443c0cf119d22162d08bcf07b24b5243bc0cf100f1a4c02f446d819e1a4c4ce91bf11650c562368314900b11c4276453f9ba61d9a29dc53f024214ea219c1150b7103e621980f88ecf1c3c87647378992131457f46bd853a0a942f445618d1a185c0fd8596800b001454d84c515210ece4448884862b1a3c9944041808204aa170c5a105634d0c1538cd484a31a7c2fb8b110ecd033e15880cf110e2d8c50a82511be10ac62b08a1516c6221c06785a504a205fe6ae8a7c81ab0edc24040cf980e34dc6038d1b158e333c56984c508b620144038671142a29ec4438b63062a0c2434985a110ee1c5c1718f7312e21cdc55c847d08f6032c06a80cf07663e4c182817f14a606d4329908905c245ac21485170a2a1af415890609a6f384469b4ccf980e333a69bca151be1346e2b08ae7180f0c5444385610b4216946038ad51592131422d90210e6e2aea603c5610b4a346c6038e111399346e2b085a515920c544438b6310f2301c4e68f7312e618cc55d83b722d2310e1f28f2e980f158450a85a5066e29f2588c5ff20a1221e6038add1a82221c69c8c071c02310a443cc0715ba35046038d1b24ea34dc6ac8b11110e384492f48878a1a3ce44434d59980e39741758c07066e35642868e631e72215a6accc0715a5350668d8d39180e35041b38d539cf62b4a6a0cc0714a534e66038d37942a29ea68dcc07199f2d8c50a8a7b066e272c60ac1f30189304619b89ec980f301c1758b630ac2169456f8a1514fa1a6419b93ed139a37bc7c98e110392032c43c842b030e48448a08d0f0a162b54098868f20ae5002603c5610b4a2b7c52a85a50ac2285453e8367062a1a6419b89cd1c2221e40c38d41228214ac220917715aa142c355904897f7008400d81d8977f0ddc8cf4a1586ee28525bcc113063d2d8e2b085ad9d0e16b44804afd91fa3eec569449d832e1272547c12914733a1409640b189b2065c058448d824e387424645618ac20ddc2b08a15a37e0c52502d1dd15c126a6217939f21ad26161718f1d27260c824a3c46309f21c4c05d84f2921f374c3334871a5560a745df4859808e05b2427c66b08c6199a2d7d273163103e648784c71221039607c80e48ac30c5430b85610d1a16840fd85ae900314144008489090e0efc38748018a0a11946e9870f0782123a3b2c5590cc2155c38784888ec30a3476a828e8eaf2b4c2628ac68b1b23f426288fa8ac3158433682e30eae49842c6904e8eaf168406c85610eae07e42154757818a15862b0873d8e7a0cdc4a3469f8bee461a34ac69f0d291d269da84888e7b1d2447246338b421cda2b0c3150ac218ca39bc5f7089e37aa360c6ab0c811a561e3873c8ac307dc2d0856124c118ce18a85a10c2e07dc34685af884e165c2cc865528a103d607580f48adf118c34a45618c2e109a18ac693000e1a4c4ce831504d2158218ac693133a158418a85af03ee1a4c06288008ac31a4c0038693133a158418a869303ee1a3417785a10e6e19b417181030ead15862b785510ac115be95483148ac31d8418a85af0ce22b8c349899d03ee2b642d0850d0d1a1ad41b087650e050c563498007062a1584349899d0aa7134c10940e581ca008a18ac3150ec115461bb82c91d510c565698693062a267224ec37703f6082c1c543158aa212742b081f7236e1684319831509424f642628e828aa31a4c4ce81f70b42) (q (ReplayFast.packedGroup 6 0xa8c15393cb1da61c041e7890723e623f2380c0610e02233c48383111f5d1c0610486f99d7e2f5c2ea8bc2883b0f0c829841d27791bd61518f2b00360a9c31b444b804e172a04dcb71170e2e6c5f68be517e6028c04d444996d62ee40518078885b4b9c47e43cf8442083c1decd511ab6355203ccb7f171a2ed404d8bbc80c32eb45db4027804e1a8432f83030d4e04849cb40279716009c019ca9f08ad009e013802f83fe0df417a8c65068a1cac3668f0d00c2018c015802f010e376c042402f815231a411c8c4a804f168401383d5047208bc1ea81cd06fa0e3414f873b0cbe0c0c1c98e4b03a206d487f861b03fe0bd454f8621068a1c9c392872f0e521c043a086e70ebe1c745c48d81072a0e4c089861b06fa3cb428e8b6507c200bc03c83cf006610b420083bd15761aa455f442d872a0fe480c83bc879f2f7c5c28497079d01e65e886f9178d00be1e1839f07f22e7421680a30892112c29090eb17e5009e5bb85a121fe186c0ff837d05ea31945fb8345010a1c9c39287290da61b9c72086fb005e0c0478e8def060e0b9c1328121022e47ac1eb836105460d4c04f8b6507c22a1454b8075004d00be394871d0e4a1b9c3a08c6517ee021487f81ff06fa0bd411c822f07260e34090811b053e3814181859d05d22d9491e83e100ee2dcc1ca802f08022f7c5f1892d176500be01780a30e5e1d7c39386d300f205245cd86f517212dde1be804b07920e7c1e185a121fe186c0ff82f509ba2fdc1a280850e4a1cbc39486e70ebe1bec38e8b7706023c746f7830716ea4b8428e81e70242045c8f5823316f62d945ce809f06c22a1454b8525028e2e5a5bbc04b17ee02141e4839f07860fe487f8ee30d3a16840ff837d0cda08e41178393071a048408d829f07423cd47078b9d16ca10b40518b73089643ac54b814917351e661a287250e56390436690cb0e7e30c460b90f71865027e3cc83450e4a1b9c5bd8b65013e063a5bac3db0719013664586cd0e560d12025c04b009a0c1a5b9cb730df22dd203bcbd1172a2f1c03b8b76971708ec39cc3d502460c1a15fc02d1889009e5b28b7b004e027c39c8079028e0afc5cd8b93215a2e2a5b2cb6516d63bdc5b34b9d97da2f9c2ea8bc697132fa45e98c5117e12dee5bd8b9d1dee2e22645cc690e7e3c0c0014b3f8c06189a072c3bf01c9096612c8dc71b2a188c6e04b2b8cc60eba55bca230b462882553c24d13052a7e70d90db09ba0f546f188d8952f217c33e8646950b39ec56c4a6989820a0c6ff873b1c1a0f5432f830310de2364524cad71596130c5704a1395ae39ec570486f823e403a289c68f09a60434289454f956e2ad48a1886e8927153c3058e35092615e24aaca93098a2a72287c0eb0a1d13ce2318e15073e13ca474c2eb0dfe4b4a473cfe321a64b32442c6730cea2a7a38fcb351d8629a22ecc6750bb10fee1fd840119151766263869a88eb176423a8a248bb34a3423a86930e3e284c42e8617147a153c30585d9200a092c1b08f6312a91c7e946805f110a406223ac33108ea29fa33bc5650c9a11fa2dbc0cb1cbd11d61988d3908ea16dc11584d30e3d16de946805f0cee34e423a85b71de510fe79a843e910b06d4403cdef100d16de28285b68a37133c23083e288eb0cc469c84691c52146c2698f2f227e44643128475110a2a9c0da805f20322922442c19301d23d0c2698f2f0a36003c95f462586623a8a23ac331251a2214714867700be1a4c595869b0666239c30b932f1ca64ccc54b82d90c4a1524825865308ea2a1459f8a9491cf2174474914711cd2cae9ff8e0916552a9e27b851b1bde2a9a595c0e90cee0ccc4408f9325a23eba54bca971552451c54548859c5234e429383b11656017c82588849c530cc47148693258234e419689b101e2303a69cc3311a7130368ff8c0d0045398e4e384c513891c5679c87151a1d27a64f489dd098e277a72fc3b1085d3976262869a9ca719b42fc8795039a0b440c480ed268134e669c867700be4c0c34d4d399d46350433b805f1a7138ce1cf8aa28a1f064c281816d00fa27ec28784d9209a2d32714c05f2401039607283029c2b118c94e4e0989ee2d52148cdef1ec606d492b40c381860a541484df78c064e22606c13901692c4615192788dbb1b740614a49954a2c4452440e58cca03925ccc2e51819082e14b820a8b5b16b45cc4bfd8ab22ff2414c5031c510c5e0158828806317e401840c1862e0302378c4650de112a6347937e846f19b411b418d8cd612a2055c0ab031937ae231942091070a4494d913a87670ecc26484c71105376e3ca81cd059e3b2c14e829f047e047c1c5494787ee251a6d6c2c304810f1633383a109060f1230bc4a11b5a376c8cf83750b82185a6edc80705e238046f781b50ce2017c34d914b1dda375680c8a209a7334e434d4dd180fe013a6dbd0192295297e52f8a349b5b08ac250c2e30d1a07dc190832509423e2414c8d5d822a08fa250c2e30d1a07dc19082ef0206128491e90d3074e3566153859e84571a4c1154d4181e24bc48764d39a39a373a69bc41f1e85346e172866d1e020c740e88f9481cb0b9c072813725a931fe6c18edb1ad5191e30193630c51189650486468c434b5463f42598c4a18820f8c1f104b1333e301870298ff4ddc00e9258965703c480e4a5f965626048138a5e981b) (ReplayFast.packedGroup 6 0x18415c81df0c8617dc104820f17962f445e68bd716da10042bb8aba8573082410786f880c301840ef90830c85077e0ef8eea80c3018411083bc83bf10341fb4079871a19b403c40a38982383478b8389237d01360da8a9f009a383439d805d0cbe0c0c78b811301460e341b081c5885a043e0878209041e2f4a087cbbb0442355a051c5a10712375404fc09f061e0c2c65e409f9f9a357a03cc5f905a60a7c153828f22ce077c7b0404d804e16fc54f804d034201e470283031e56199400d81410a3a1fe427a409b804e0a648df4079804e1a742df804d036a1684065804905fe07640d4866d0cce116423e9019158d013601382d31ed2072c0e985f919aa04849bb83030cca198c14f93fd0dda10741478413005f0f841d74027805e00cc013804d00f20c1c08f83930b6a2bda03cc027005e00cc02681c515ed01de72d84a4809b00bc026823b047a40d2026c02f094a396c017403388962e2ca04402f805e1cbc087402f805e043c01982c9049100ce0138a490066137c087802f137e013408081cd18ca07fc1be82f505ca37ec7c98f171e0a416c663875f0d9a1cac19e830f089a35aa026c1cd18ca07fc1be82f506120cf439586cd010a1d7a019c02f004e1b2c353402f821e00bc0198a9f1c36065c496809e806700bc78e83071bde00cc1ea81008067009c364402f925a009c57b804d021e07fc1be82f5004e24b41a287290e3a08e470d8a490066133430d802f1711013608781ff06fa0bd449683450e521c7439286e70472386c0e6822f03a2137c01990ff07260e34042812102360a7c702804d0b3a2d9403b80a30c3614741f0807901360afc628830f1705043e300802705ea23647e4849d0c02043c78b8a9711b2009c4df80b8821f009c46c860110da009c46c8a970c02292418e868d05c6043c1be82f51d7226fc4c2832505722fba54bc8d90ba1295e998812a91b3180452b431d8c02009c17a8a57063a127678e83071bde23642e889bf02ee1ce218ec31d0c02295c01389bf0ba21274542d14b15ed127630d849c90db186c4df85d1149212767608dc6863b180452b8027137e174405c81cb1e2e15b43008027137e174405c812f05fe19b4346886d1c9e0c74542849d19552a165f78d231b7236f49418db294af2d7c35348e1a4c60f2237dc4811659180626080270c02017c9438ad68d971a8432f83030d9347ac1b08a128c0313040138af715ae2b2c26e845b15c211f40658ddd1c0a28945e48a568737383c1719393022e0c9202ec29715f9009e013805d0736071418380ed023e019c2da838b054609022dac1c5060e03b42da41c580be1a4c1be82f5007e378c4ab8e1b1956137c6b58d950412396c0e681c50c42007c300838b1b52047c1858f9325f631fa300cd6b053e044463f830f198d07164ab837d05ea0c247078c7f022a0a7c18f405d804e017478e822a82ef0df40cb81211e5a044c6558d07198e2fbc6a68177043618046ca81c51d26360c14e8d6a8c030e2414b8da91d1235aa21fce1b0e710e6e49680268637180431442bf867a3b6c3928b811d9a2e3a15cc309053e0c6c6b5820f18fd081633682e510c50176013805f0d260df417a892d00ba065c65584df017207fc0e881cd010a1d7c366872b067a0c24310801f0222331c187830d1ad60a8c6d440b9832e137c6558bef06fa0bd405c8d95044208140d082b90222031c6638eb921b20afa15cc37d05ea0c24087939321b231fa102cd95014e08840cb837d05ea099c1028d6b05721c7436587291e060cf4659830f0226331a102c2a3053a2c4421f82a5259e115c12c88e08173065c26f8cab17de0df41c482951ec636a46c1843f1a0e0a5c6b5820f1cb10176013892d00ba0b241cd824680bb3f24542812f009202e40968027125a017c349837d05ea32ac5f7805d21b23ae46c18d6b041e3b6c184811080bb01741c583771e2d0176133802700be24b43498cab17de393464c820507860fe402e4205995632645f786fb1b661b243698f29040a37041fc8450950b009c260805f208d24b634985c70c2e17423ccccc7057f35ac1878c7e804f009c15f47419bde0402013c741004e1cbe1648e1a879f0dd40804027804e32ac397900f004e137c3a083cf025a1e64123939d1e2d1e6616487408ebf2fbc39f8c988e830f3c013899d0ebe396c0cb8cab09be2fbc3a0899d07120a547b1843f259e296a3afc027133a3f241c9837d004e0f3c72d8cab09be2fbc17a82970e7235ac184820f052a31fa3a0cd950442242237dccab09be32647868bee879f0f3c15fcf1d1bde009c08040c19c96313204fc2cf18ca0214119823d0b8e07fc1be82f5068a1cac36687290df63c7418086630cbe37bc39c851f2052167406082a7013e167c3cc873f1d3e0afa39cc4df1e2d0f3e01383cf0472386c65583930e5f060c380cadb22822b92252ce85060d0f3e2e88027804e112c1e786a10cbe0c04181906f206243e43538a9f23d60d84252861b1fea10b45fa8211178112961b0861b1fea10b4113820f1add112e72d8738828f086c1078d0b187e34bc6958cd3028e1e9a15fc02b057d0f3e22586850e760f3c380838f23d63814181843f0cca198c14b829b0d0a167c76984a509e91c0614c83ce824f0c0c0608126879f112c342873b004e0e4c1c6812106c20c0c7078663053e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41d415f800910de09ba16fc22b15f237e4579426f804e37fc3a0400984de384400442c995de37e457a42b988d6415c33384230ab617f2141ca5d14562c14813897884df00247df802705ca37fc0804203a4a22b120ecca3b14ca2d0c7e9898a8357264451f888916a5049e2658527073a1a52004c0091c36049c1c48fa2824f40a4004407786ee3352004c0271bfe06ac10182cd001201dc15c834480ef0afc013826f0012049c024807707b21de42e88eb90639049e01383d903bd01de336807700920bfc0e481d90b02163c12340778492162c11f4009857e01dc141826f08ae00247d281271c9a012474f8422824f0b24093400984de0a0c03b80270cda1a2c1ec8457077a077c726804905fe0b7c780800885bf0bfc024866d034211a4936426f80ee13c413780bf817e0c040da822b15f22bcc3548aec84df01dc27880270d160ef41cd826f0606012416f81a903462e8a137c3bd04dd0b7e33682ff05bd0e6e137830080ef01dc0d5d371004d0136513804d143101de03b8dff004d02fe172810080ef0e6c0d582cf017e0a0c115816300ed0ba617484be83bf0c0407692d483570e6c0ef80bf052e06aa093c5cf079e049a0efc02707360aac05f85d1052e1b8c080840903bd0f3e14b81ec873702fc1cd82b907360ef601382f102010e6e05f85d1024e2bf45d743458b9e1d0487c831d975e049a174c11709690ae62e38afe84df17445e740bf804e37fc013826f05aa0b4c15c868f017e0e243478f1d07364e0215fcf9302010ae61e791be84df0e341bb8203a31e04020efc12704562bb443e8ac10bba25da0eccfc3095e008a0d5c5ad0b9a114411581271452058c6b38af2824f08ac48440278356049c01383071bc639220d5c0e9004d039607b80e482ef143447f417588a239120b1caf91582111457241478a0e14241e14127804e064407481268173184c6fa40278506009a03cc5df0b3d01762e682b0809b111450f40339fea3b02013c05d004e00cc78e8740804f017402681cd0e0a08ec6f1803f004e00cc70d820309be32ac03c83c301720fd431040b99c36114401980b9000e37046d983fb208e2b0203cc23b0406378c70d803f08ae04bc21183c9071a156c03c412f87e2188205cc555071a01e614f82a70bdd01de576887d159e25dc1038ac080bb013402e8b7500ba37bc78e810100ba0f5402e8307024201346328301052a4b54013838f054e1dc202ec04d004e017481585f118ca188430a9193108e114a02ec04d00ba2bfc164804c80bb013411782391c3601dc2e384df19560e4c0c1805d05fe044c8ce822b0e0101de0268c65004e43fc310855b00f21cec03b83c326ba026e2f983fc80ef0f8432e807680f3009c0268c6504720e4c310855b071a43fc09083030cca0f8414f807907864d747894079804e01de2ad83f5075d013603b804c80c34aac2e6404d80c2009c2f8837d00f2051c076809b1e3a077c1808def26f2013478b8393071e197c33182e70b3a137c14b887107fa4ddc5fc808503da16b41cf83190355026e0308079028e037c07680270be20ac430a809a80f3009c03085f100f20c04183866305ce03b49bb8615080901e6097866d1f4e02e40cb93ef00ba012406f81630b9a17c430980790d7d058e2f882d30c6a026a097c5f1025e0c0418383d50cc604841c98635052a17a2097ca9f0cda3e9c2f880b902c6048439d865b025d01e603c864282c719b47d385f10606198c097c6150bce17a403c82950c8502e62f88393024e3da431a804901be026e86c817480c3018478e802706fa0bd41838def01da026c05c899d02ee10fc14b81ed0e722fe481483c3010e0c642ce81aa8173174404dc061060e026c1ea4097812e20aa030c061004e4fd41ba8f6280c304bc0308163133a02e2097c393057204b479e806102c6009c726812f0092267416288e103b2157497e85f31f921144655826f2156348a15cc06102c63f2426f41759da217a20b1c6a70d42197c181809b82423e8a030c5d10cda37947d18061004e172c2aa838d02420c0c37a829f0bea074c8b385ed07e24b52030c027052a1744030812116bd018618182970cc60a6c2f791330b9501360ba86e102c62d52013c027009a026c03082039bc6396c70d838d054e165204dc04d01363c741808def0cbe1a8408041df8602051c6f7865f0d420bd40bb85ad237e0a8c0e2c2a7084d06ae68f8d0119063bfc5f0409b804e01340a38b630135051e181865f0d42049c0cb84df00b9049e093838e8137009c8df8027009a026c09086a7032e044c02480cb05ea0ac414f838919560df475c8baf0f32017c051c92b12323f1c490409ba31a009a03cc40d08a50136013804d1bc20186183803d023e3dd4033404d809a009c2e28f75030640ac65585a1208e1c0202ece0f14ad0136026809b1c36137c655838d06c20a8c0e2404d8b42009c3368a9f0b7e013478e83011bde0c1c1ea86650cbe0ba417380ed024247ac08b81ab00463da41c9836106a618f40428a1307c20d84216851d00ba1bfc1e1405d80ba083c1018b7d061e375202ec1470891013654f804d14d2018402e839280c32a7c0268a6905320e3c02ec18315ae4504570404d804e16fc54f866d009a130439d805d0cbe0c0c02480a307260e341b0807903b2238486c8e4b00420f7c21682a70b7e) (ReplayFast.packedGroup 6 0x2f628e84ec811b00ac6328f93173202fc02680cb1c024cbc004808d0cb619bc3439313076202f40918115097a142c130817525ca473c960417588ea12040ba426184c20afa05ec00918ca00ac9978b99009a02347c98021017a02fc15c84fb09da12c417342b9817e00ac5cc8c65265e01340468f93004202f425393c2817f013401583ef173102367c98021017a0b9433683a105d237ec27186ad010a17dc22b82b8809b01340158def036a2e6470082e5001219b405f83a51e420fdc17886a7011a3cbc34886bf08ea2bdc1cd8ace87ef00ac172866d17323c841d2858907ee13441f043f79e5e1a42129c4d309ba1a4205fc02b1c020f0c0268def036a2e647c9932f05ca002404682a904a60bc422680bf1bc6047c08a840919ae4adc216836106ae0fdc1258e75089625dc8b58ac088974c0c2628369143910b635986b50bfe142c360853c883b0c3c49a4409a12e12f498984e91bf502fe046825300560b9405f42f184a6013404682a900563e4c0658def036a2e6400f8e0105ca3194004866d0982134c17885370c76113498c42f199ae0bc423a8af707372bb48778ac085e317c431f842d08b211f2129c04d011a0aa40158e011bde06d4004866d0b4213dc7d3847507fe2bb2046c02b009a37bc0da932f0012094c7e7808c84a700ac7008def036a00242d082530b860b7c178839595ce2bac51090af14f5094e0158def265e06d4004808d84a625dc43e8ac115062be41598428809b00ac7c982e5009a023461285c5024602fa173c19902590236046802b05ca01342268e0100123e4c6f782e70246378c08f811508a619142ff839525ca446c9604395854e0fda173c08d00560b9402680bf889a0b2c123408d805601340468e0100123e4c0658def036a168466b80bf25ca4b0469983311f8a2bca05fd04715da4954240408d88a64c92026c02b1f263804004808d017e013406582e685e30e542b542e785be1a9c26084d5090211f422d8ab5076e2b4a026c009265e2e64172866d009a3c8434383e0809b168470083c31f26032c6f781b505ca19b416f82e70a8a193423f804d05e20e5453d8ad323b22b721cac39b0d520edc55d42f18d0e48da026c95110be2884026820714310b9e204856715ce2bac8578a2085bf2b245668a75215e286a05fc08d017d0af620e82de84af15ac5ab408d80562e640108c650aae02340e6c685040905d654c8639146d023601582f10012380426f8cab078605d2015c08d2666319401582e708d500ae04681cd087e0f54004808d039a4d943ca80cb2666197c21f917d0896319412b90ff1dba0dec0ff84c10246045c15e802b072a188215ec4d507c100ae30d84510066351c5ee8da71b4632fc0158285057a126423e444b89ba0f5212bcc65011a07342fa825727f10c762e380070862186c6da41ab8b8e001c600408d811a06ac21f82a989ba30920efcfe908d906ae04681ab025e00240ef828309ba0f5435381b50b420c745738ae914a625c41548aea863b3b74164d01905910a0e004831c8357023463281ab09ba0f540e4866d0a820bfc2fe41ab83be00240d58a09050611265368b5715564ad45a8428385060cc45548df915490a0e51e8df9147d06ae0468d41001206ac0ef8283063a0f5435381b50b420ffe80c856b157a2b2a18ec4750862282c7f8849c85ff1884238801f05fd0a0e0d58c65011a10fc39d865d0cbe0c0c31080df05fd09b67f489be83bf06ac8f8843e8357002404684dd06c5023604681ab03b307240e8846a83570234183830101be03b4173831c811b10fc0ef844900120dec04681b51d4e4bec1368c2523e2114430d8edd07fe06ac0ec8283088a00cc6d343ff8c360f0c01982c918fa367c717901907fe0d7c2d18aba84db10fc26a826d22fa19bc2258ad315ba28842c38a52889710fc136917d0d0a1354260808d036a077c22480091dba284c2a484090a9e43bc8028ac884db10fc26a84c103be023497d81b5089200241bd8edd095e186c13681ab03b229ec6fc871e84db186c76e845107860dec01982c91b4e367c2a485d70a9e1022046c43f03be00241bd866d060e0c0407686650cbe02340d7917d089647c476e861b00660f5c6a38d7b04da31f2225c43f0602197c8be800905b20c1c065844903be130426a8123095e3b7425a85a1142600cc1eb844b2006294a225d25b089512d61248297048912be87f843e8897297c1af848083bf077c097c12f060e0c0407686630895077e0ef843f096a37fc8f884490786156c25744b5896a077e0ef81c903a24dda0efc1df060d12d621f84d508920f0c2ad90ff095f0f841fa846f075d12960048edc893b11d42188aad2236290a236cb2d161a41cc59e446b8dfe4dda097c1d1039204bc04d855b26ed112e097809a889303c4181865f1c3210fe0048362885b3b443098bd4884f2d242868b3a883b094c54183691451104e6d28d770baa36aa206c4751415102653d8a73181615a21fdc5c12556155435f86131a6905d6129817487ef027c95e8a0c879f17c430a85e6877b007c27c83f50e250e6e2b58fc5076e2c221c4c295053a091a06ac7ed165e2d5c06a8b0e868b2d7480c8b56863b1bfc01142ff87ea11b215fc3f11e2509be28e84ee804f0edc59740098012009c78e886f1c1d009e004826f1cb6002413780270476)) (q (ReplayFast.packedGroup 6 0x3c740e881c91c1e0b946fd84fb08e202ec92c83ef017904fe28e8f7c81ef0354015837901aa00ac7078f6303e60c7c08a85c70711035606a80f6820711c41f7851d154503de04d81d90591026e04d80d59c2200aa04dc02b182a00ac07b8f9301960b9404d8009028e37ec0988103027e03548c582611fae0e6c1ca40d5820604fc07b8def05ca4ccc0a38f930056032c0da809b01aa1a248e983610066486c35940d58862035494f8fd4827f03dc6f782e51bf607447c98103027e48f401581c908e219b427b817107860b9c775837903e60c120b8c09b028e040c01590db0786317c18e4147820603dc6f781d105ca3e4c3368b9901be0fd460483c307c2051a06ac17101aa5074354839482e30d8c583889522d6264a081ce0101ef00ac07b8689068a0e9c16440f781360e7462f80f7059206d41d740f7868a037c04d802b073a040c00482c9036a07240b885f10c2a03da1d9c115063d0ebe1a68aec875b3b0c59e43a7a48a0e8634482e3064a045c7064171800e05c4a0e8fc508910e76078834487372cec5948b0b24922d221cacb3916463f1c5a34027804e2c3a1b1c5690c9a151c23f8b28828b2cec59484c31691000e0a2892f00050d362b48fe90a8e2d6219ec99b2096264a04dc09b1ee600aa182c31f022a4f5a173cdfb09ee14ec1f084e9075e196c95742b9845e3c7204dc02b1d5600ac60a802b019e026c16481b505ce0ae216fc325022a091204dc02b182a3aac04d802b0ce2033c33682de85ff0d8435942df8be21a4c2a08cab0d350a4608d831e81ef3b442028022813700ac755802b0136185c0fb868d0cda155434082e301ee48f479086190b3d03de17183211f120a6416f409b8572130401582e30cda040c07b8def17320724238809b0d1e3c849df409b813600ac07b8def036a0ae406782e681ef00ac08182b909820b8c33680f70d1e0314086829103de12ec790802281ef002401580cf0572026c07b82c9036a36da15ecacd098a2b6207bc95516420af407b84c516690b9e6db875685230b8c06f82e70609026e17f8b990ab60fd404d82ff1bde07447c980df0392002415c81b50cda00ac17180cf1c222e642ad88dd069a13dc62e850b08e20fd4a02813101960d1c18481ff05ea0a444aa833d0e4a1cc4709856706e2151c0b9814d10d50a461fa8def036a0d347c980df09ee31742858471280a04c40658e1306c20dfc1c08291029a212a1a6c5af000a0ecc58a897b05661aa4214873715f50d16707802a85ff00ac15c8693182a0b240e481031c220bfc65542f18d2632aa173c10905de255c09542df9aba0c92164cf1d00550af695a86072432256a15cc02b0507033c82340f781ee48644ac92b512fd09b61e5873c84c32abc44e8d0f1695094e7d286d107ba12b41f0420d89fe3ed43a48eb4840b0fcc1fe41f182763b420d5c55903e104d62448f8b0cba49ba050cfa501420f72097c4db1849038e20583ca80b709b42b5404b80ca08fa015c02b00960d3402d82e51f7e00aa02dc02b01c604bc02d804b005619b409a84d108de15041f081ab0f2a0c0c2fe865f07de1cec55181750a6634da0d5c0e9005504d602d8283025f012c01580e300364ffc0748193025e02247a1405b805648ac257404b805648ac01580e3001200ac025805b06c502368258b588097012c046802b026a12bc252800906f6211c23a81ab23023efa0facb2d154e298209ac4af00120e54252804b011a211c25785a1026a06d41644135a58e00aa07bcfed200d0236257808d00120f846ff82bc811b00ac09a808d0cda03da046c08d005605d47df41478cba196c1d740f7828e0f0c07b8795250905d63328b2a811b012c1d6843f011a00ac1cf8ba907ca04d400484a506f600cc16f83951c5e2af46cf41358036007c010804b0056156c1fa85e70d5611bc62e83af0a3a10fc70383c2811b170c81b404b809610fc87f8dff07c1012e015808d026a012a072c481208a11ea025c175011a00ac21f804b21fe186a025c1f5009603941e483a3013507d689d80e303cf156c0f382be82eb023401583ef01c5016e02d917c811b10fc046802b18ca3efc3328663247e0f0c1d792de82e315ac22440bfa7764c82050c55b079d0236015843f01d23edc21f802b1f7e197c8be80e30b860fd430d404d841a0db45038a468057002433682f503fe319401582e5265e38045cc8def009a02fc046839d074e3c8433781750a3e14047058ecf08ea37ec04284231e5e13b47858fdb0a1614c412783e107ee3c5c2b690ff0b26378c0508a8524fe1ac2050c1f5014249fc4df40a19b7a331c6b58c991a463654037843902e20c3c050874e83eb35b46648d971b8e10746924175811a00ac5cc82e50cda05d4256851c82eb00ac5cc808d074e02fc9e1804c811b02fc026802b17320b94632808d0a02382c797846f09da05d412788470a1607d48f8873b0cde00cc35841f5801211d415e850b173211bc7c980cb1bde06d40108e010aae07d410283af0b3219bc1d885a10d62094c1308a8484a7098437d4175809a023428080bf00562e6400482e508de13b42858e0b1f26032c6f781b51c024cbc632866d098213742988ecf08ea021421183b11a361bec337825303ea05d42cc85a10d620986301834482eb07d414d857f2631023605f804d00562e6404684fb08de) (ReplayFast.packedGroup 6 0x275442b894900ea033c4d58277049609344e792ab208e02844f040d98022240402ec011015e0c7478e80d900ba033c19c89d103030ce434985d108a20f7431682151a95017606c8339063a3c7403b89c3063a033c78e80d9067201744a1885503764f1c8b5874d139d036600888f90022017418e81810492033c72386930bb223ec483819f0bfe174447e80d917fa1c3c6074249815e004447f4181863a01dc00888f9063a033c008805d1e3a22dc453883d00ea46ac880874d1209017600880af0d26092418e8f1d00ba033c133818108020ce4067904713a20ea44e6440184ce033c1be8401120d0ea61d491f68803240c3c8878f096d06060c0833913ea27cc33883db8c0e151c88b8fc4830322fc41f890b124a06044944249802202bc34984010b520c7478e83db0672411c12484c9098e11542538f790a16241c845890287b73c7434985a907b622dc4a189d1095e270a200c011015e1a4c18e8f1d019e100419c8438894f22ac21e891e88ab245421e88a888731734453883d11f2022c2784401819e411c1ed84c7087246140678401208d10e645e8945202627b2200c4c7099213044e389c5014211521edc1b91f8a27ca18ec011100e0fd215ec5f1053e4c1a124c1b91f8a249419c89f280230c7415e80110976411a008c011059e0af405785c10bf24b8a008c2bd0ce2004425d869a80230af41ed802b05aa1704279824904823cfc14e8011235a252215ec0af07b60af4015904715ba131c4e58ad3065a10e451043db894e1a6420083db094e12ee26084bb05791006200869307b6171c276c2cf0492090479f8e38896f181c8fb8df921164d6c3144401896e0f6c25384c1057a10044b484bb037e3f1455d4401894e0f6c26082bd080212ee11591b704d910061ed84bb096e1a4c2e3808b080225d439a8972880306fc2788fc510f1060630391f7216e13146fc908b0c5210040c08152897702bc25b84a709820af425d896e896f0f6c25380af00563a64134822a87b712dc3708f3f05aa0f6c66a44b7896e129c27a84c709da0af48d6896d09e610e227ac0af12de13b625384c1057a12dc25dc651210912de253802b015e0af425b89cf20960ec4260802b1d32385c230875081433a6405086ea896f17c470b44a7a08e0c7606780af063a08aa216c5f10859112e2f889cd085b170425b42bd857a10b422580cf1421112e01589ca885b0af40578693069734cc82342bd86960af4067822a857b0af419680af208e1a4c655826925c90af61a5802b225e0af21a5c0af0d2610b4699834a885b02bc18e82bd085a02bc3498cab09820c7422584f32342043497b84a70dc23da479f86cf0255129e3498773037e15ac7e293af07d5112e05786930b0910b6057834ba08e0c7616a85a100be17c497142bd815e00ac3498ca7208d02be0cb84ed23da0f2c05784ed019e3c7422482bd06720c7448e916f12250c7605784ed1e3a10b415e8339032e47b422480cf0d2617441e1831d063235248259047071e0bdc54284a706c20d2c2fa8365097510b605784ed085a1124225833909ea2474420891301ae4dca27ac4ed015e10b4225833900ee1124067831d863219c4842831c885b065c8f683cb89b20f2c216444b89da3c7405782bd8892033c20e42318bfe0c12057c4ed205608c42258197019e19c481483610d36130415e8e1b1c260aac057862c883b398c8234231832e3c7434784d3083a4e0470d803d0462112c17780fa89e70b542e08ca089e306fc03a8c4e89db08ac1668e1a8357071c0d543e78aba0f9a1dec4630779138e27c84f2862b007c18a443f8ab210fa15fc55b057d132e2328c02898b16949f243a187423b7a25fc2d30dd912f639088b489770ce418c8564896b4d0c30988c28963275c1db89e2895f0abc3ad44ad8dd6162c93044a7949a131452744a581d6064c26c8b4d20123d0a1c1d2f9100906060c083828943039c42c445988da128419b89cf13a211641bf8fae894329dc53f849314f912766e783371d311266387842e8913118426788b888e313fc623446f83de0f9a236c6750ce63044442446b8d264b2a22fc10d09a604aa002c005067603e21cfc73d1f3a3eac1cf894688b3180c314440988c613e420443cf88c613e41e7884e88ab1bac89f873c889b141c8fd444b88aa02c2224c197021a10742698a38887f0bb42b8443989f2311a216c4d90e7902fe09180be884737649df441d832e134c205c10d025110266f5826e880b27944ee91e513bd0eee41b89a284ef0eec13b43f7934a234c45f43f595420ce44dc43dda40e272211ecc43047a386a1e7d2e104dd0e0e1c1874487934c0c19b8e628777085413a40b98be202e215ac2b510990ebe19281171c1d08de2388236874f149431643a1805619b46f6439d899e3e32182c55527e50ad615a8ab1056a0c121cdc0df01da008a1c4c32f14510d165338a610986298a0b5c16b133d0c764548e5d11550c16157896685cf17e4163829f22ce0a3c20c8642859317a414e93f2857306ec2b341d9805607f487c93c483a3117c1dd41c9876e41fa0b8cb3d1696130c5964147921a21344588429108903de49388a481ab374c87640bd86f245c204dcb1f076e2c0a015c09b094200aa04dc09b00560d1483782b90742026a05dc6072431026e0158c150056035407b809b1c16))) (q (q (ReplayFast.packedGroup 6 0x4dc41e643e187c2117c1e68f1d036a383c07880cf0a320eac238cdb7208d0eae1d586be800b001434d4041821a133c37585cd095a0f6417692d309121c3c02043cd879a0f8403b92dc88bf1a4c1e685cc87c30f3434985d0879b0f341f0852705a217042fc869309a60c5422f84710476004414682a108a9117e269819309ea4e0411a9260847717e401581cf045e08ec930845f09ea03ea293c6930b8e0f842a983cc87c30f8413483cc8a3707cc28bc29f25910f86015839f07c20f34282851b0dd63de462383bf0782162c96990e687c30f8418ec0cf00560c721f0c3e11c060f321f0c3cd0056033c00881b5045e0f84235936c87c3133c988826c8207040c01143c987920a0a1e6c3e108960f8401580cf079a145628783a8879b033c01583cc8a1307dc03280eb1f3a04748ce85b925a6147471991c888db00ac067846c89eb1964951446d879211b434d44ef8bea13ba1f0c3e1059e4d821f0c02b019e0f841d444f18bf613be30c8304898b00ac0678011036a12ee1e4936c87c300ac1f0844f090e12de26c84cb0a0a07dc3468765094f129c25ac2a71d1912c60fb919d025a019496944a783ee39f469482ed0ecd121e06783cc88df19ac23186ff0c221c3c652444f8056033c1fe84ff09b200440e781c7036a033c1f8cdd32016121a1f0c6930b8e17e423784a7089e115426c85bd054e40ec0f98b788103020407783c1009d00be1df83f1005d05d66e9866b004630841df83f107c205d2253c02b093b12742368493819e1a6a246d347057911be34985c7005619ac23784ff214511be06783fd893a0f4e00881b526d907860158011036a033c0f085670ad6151c25883b7221d098e32d9281036504e6284813883e317cc28483f308c60ff40f8826e80ff142403f8e4282cf06940ee4139887204e4131405f801209240b385a50b6608ac02f832d22b6233a0b3c167049206447b4822a82cf09240ca824902ce0f4c25a904682cf0924237822b0a1217dc32b80eb0322380c8ad81671fb61232237c249032a09240c8846e827304e406e816688df08ac7ba8492840b17cc102441f81d6113420f84632175112e1678e4884c7211c7f38263004510e6073924c81f303e419c89e8877714241f9876f027a3b1202fc05f089622da124c22b0776017c2d0843904910fde26c846e87770fdc01583bb05e50fde1dd862507763ac2093c12720650eee1dd84a704910eee25b9047097600241dd84c907ed12ee0159047096a12de12490471c4a08aa25ac6930c3d129e784822a86eb0dd473b40539e1219ac2f9854108ae014a249c3f7208e13241ddc3bb065a22ea237c73d226a02c222cc1bf04e5115622791310d3d014e23180531bf910e6602865528210d561f98057195e19841aa441d8bfe092c7f342498492107401582f2883b00241244401855610a2124c401065a092450c44019386092612483372396092612485a508020cb4506801104560cb402f85a10562075c2168a22880326c412485b30b4a017c00886930802112c89744018b42230425a81d687eb3ba49bd4249a63e00440da824907ea0cb480c8a2487eb00440da82492032273a124c011036a0924196936d0ad6159c26083b1076e193c17e80cb07ea286c7c68dcc87eb23cc50d4249880209241fa4401802206d42b3854713990926216822a81434dcc48940118492004419b80a113950f760f792608023004453d80a1849202820f0c46d0e4207fc0f0833713ae276430384e11c3d07863f387e513662a1c5448a8b0c0e1aa435886270c5206fc28a85171c4d028600880a119bd049e17b85668143028478e81270142033c00881e1079b127482341e187ba049c050801106760cdc067831d0dd63de41e6850b116e384c1b083671f0e4b2417581e103ee15f44d643dd824e02840678011208e1274050801107ba3de42858e1306c24b2496e86eb079a07842be81f714f90f76008812701420e7e067831d88d6411a13bc7650b82166c0bc820c824f049c124cf1d0141049e00892dd0142033c82384c10492049c0088277063a45c41b08e130a163a5a18ec0cf09fe19ac23890470ce211648518439066e273c4e68493138d09de05080cf208e13041248127073d092605081270022033c12486931fba451c21b424981420044067904709820f240868f9126d2060628583dc824f004496e80a1049213fc20081810022049c13b8337019e411c26082eb139a41fc1d88487091e1984232846f0e1d049e33582eb0d1a15540fb9171024e199c1b084651c3e17fc7464277819e10e2124c01125ba02840678011208e10040c082eb04920cdc18e80cf208e1304175841d1f0e0d84709850b2329092605080cf0022411c124831d04ed100605080cf208e13041368400824f049c375443994fa26c421e92b28803028400880cf0a260ea21eece1303e6370a1d4c3c9208d09de13b89610392259218ec1f724c20f2213bc31d037e09dc1b9d1d50acd0c764da81c9137509de06b84c5152909260678249066e2152124c86910a621241db908483030bac7b28299178903662aa92cc815f0d9c1b240a18022028440388b281430044015928c80bb1984277401180ba004418e80af01b2028478e833913f2033c0c040a1815e0c7478e805d01b20ce44f880cf00ee02841b982eb1f0e17644f540a18672) (ReplayFast.packedGroup 6 0x3ac28381cf038e23bc6e98f6f2732380c335828902da3ffc1c140bfa3ce00940758e03017e12b42178ee92732141c2e38c070a3a0e0a05fce0301d63e74283866b03ee142411f82990d5a0c7c08d828702d9009605f80250a0e19ac20f86ac817f009422680892012006400d8498804b02fc00280db004a16848fc80eb036a00ac217856f02ce0ec4377868d00a20d32012c0db004a02fa064c1bf0ad2151c579402581d61bc40e292d30b4247e433584630192239c012800681b7001401583c90302380c283800508c6070406d826e838303ac3888f9c81b704c40758f9d09b6380c2318f7b005600140e080db05ba296a0e0c0eb1f3a136c70184631ef600ac283813101b647142a383f115e506ce0e0824481b727044f789af0a1a192a05fc0bf01b606cc0da80eb201610ba0d9c005036625da0f8c6650cc219740fb84b51cf907160758065078237420d9c4db247e200407ac1ef20d20a7c69440db81d602fc701802b000a3e7421784db0762036c07a82f082eb2abc1d68a70804b03ac21783c10de24b4c70180f502ea196c28e802481930424064402581d61bc421783c125a63e74905802503de0b2c0d9823f053e070608e831e82eb03ac21783c108c63e743788e030cd607c4333855f03de0c9408e91da81b703ac05f81c5085e0ec481180eb085e0f047ce84db08c6380c0a1847303fe001418483cd0b8e05d432d82050c3610c46a78cb5037e070406d83410e5a1b920bac0eb0de24b4c701866b0056199c0ba81af0c3610c46c28d4f13fe32d20bac55d02e90bc6842907f13f902fe00282f1017e0f260758f9d09b625da178c02b030303ac1fa842e817f001405f818083c30e0473d40bfa31600ac075842f076241fc84280bf13f9060601580eb1f3a10bc26d83b1210a28044e082b302c618b20bfceb306e503e60fb919c802342144e7400582fe002407c817f030200140f081d70022065c8f6851307ee0a0c73183390b1907860bf855101f1038e05884d9032e47b47d580e30e7903e6178818103c20a0c00280f9021a1a3c34b84c103ae004406784b90a161ac470985ff06c24c740f5875306720f2423888a901ae20d2238c339079242148d58479122d078600283bb03020bc40eb8011019e0a0c34b8e990672078445684c7115507860df81e101960dca204c1bf06e50bc60bf828305e206040bf800507760a0c2608409236e3f4412581670022014c7488a050c1648e20b3d1c102cd0f764ca898d23ca261a1cfc11b03e60c7a0c0c17f032a06040bf8191000a033c349828309820e7c07c810d0252032c65383c986720dcc0dc81bf099222a21cfc19101d64f54226418182fe06540c0817f05060bc613482f08303033c8d480eb1f3905fe0bf800503020316062839980560e620c0d2dd02fe0e7c269855303024652176c2ed07b90e7e002817f073e0eee1dd848914d60bb40fc92608777380c755868f0ade00420bfc3bb0ce205fc981849282ff05fc01583bb05060cec2c643bb9d5605fa0f0c69b0ad613041d88c3682ff05fc1e441c58776410a0bfd2dd02fe07140f083fd8cd606220f0c49d02fe071406785c1235207820bfd2dd038a1a4c24384d9100207bc25b85c7076606d41fe81c509b20cdc4e8817f07c634a41b0846d9bf227321d9c24102f20ecc77743fd9cc21aa453e41798482091408a84a8826f19ac231846f026e4514308870e826f19ac231846f026e0bac47340b98d7e3b4c05c40f581d61bc434681f70b8205e499182ef0ab203d21e9c6191fcd0f3607586f10d1a0ff40fb83c105de00949698e7d053e10fa0e2c0cf038a11b4708802b002206d41e683d288db0f240e2c005038a136427f846d00563ab40789265091d11b60e28005094a0044227c4d907ea3eaa0e2ceab038904d62f89306817f141c07585c103ee091405f813487fb07dc34691c90cc2119425a8d28838b0014067849d07fa071496e83f18a0e1a340fb82ef089e08fc1f8846d08e2128408d84a985320c7a238c50701d61a3486983c70c1a0a6c2cf446d87663dba227c50701d64eec05f816d1ede046459943f1a3920ece14c8d28838b0014346856e800b07140678f1d26e219b400283f108660ecc0da8470886714044d343f1838a002406781c51e3a4dc41d981b500564db41e6d30306760c642b543b3800a35040e24005838a002406781c50056383c078867126e200121d4c2c51c35031e37583d9099e043487d80c7004607e425441e18996141434681e0838b0f840e2431d83de071c120412b9c3a04aa0f0c76523ea07e440041c5a5ba07840fb83cd063a4b240e29260863b121c1f8848703c2033c1d484b7089e13120f0c31d0a264b7418e81e109ce11b20f0c31d079a07841688535019e00440da84bb063a0f340f082d10a6a00440e781c70bf2190415393d703e60ecc06a41e1863a07841f8c0cf0a29078696e81e1019e0ea41f88081839e02021f8c3cd063a136426585010a7e07bc0e3824507e205fe1d88e61216e05fa1f8c3e30866123a0f0c011038e073c0f08011036a0c7406784d909fe0fc218ec31d25b9117e28d903c863b121c22f8e030639117e22f92dc895b07cc6d6445f88be0a0a235c1f32621117e243846b08be12262828c4688bf00440e384f90eb105d60ba81f305dd0206032808087c30b149b043cd87c2)) (q (ReplayFast.packedGroup 6 0x9418e824700ca01e406a402585a2009403c90ed08ce00ba012c5c121b60b4411f81c7039e009406a404b800a008c01681f309b200ac025807908c63ed402d83f50489016e02d807480f3139c26c8115011a0c7a03ac02b0b42436c0b6405b89b213fc34682768097436c01584d909fe43b4247846507ea0f1c03282450b4217040b6402d80460014016804b0102136426592d310020e7417681ef038e436c25b861b0862001c2e383df1b76371c12280f521da016c08a82631996125c59e404b800a008c016804b21b6136427f80070b8e01e407780871ba601d47da408d86f209b2043c021038e3ba4952805a80f3136427f848f00eb0ec40d9404b89b213fc346855303ee1d9428782c303e23ed410683b11e964c5c2cf85a10ad606d40c0402f89b213fc876848f08ca1d1c02583c6805b008c002802f00ea436c26c880103de00b4065802b000e171c1d981b500f101d626c880105da12da017c005005e008a023cb9f1a4a344461d818b1a4100be01790db010d00be26c81f7005a03bc07090d3005e1a34335804700ea0454599820d1ab101d601581f7089e08fa023c1f70d1a0c7c6948115074208fa017c68d05320a6c694820d0b3d00b686d84d909fe123c1d8802b038243b423286610cba40740fb84a68047011c5df8022804b032c05f40238046011c40a800503fe0c241be83430e561b340128075059e023407c802f0c3610c400385c7063a2004091848502422fd46da8d27005a432a07cc2cf01961a340fb820b09e204dc091811f022a132c258408d902a03fc04693e3077901d6011800503fe0c24023837d06861c9472087270dae009403a8109102a03e430d843107f203bc40a866b03fe0c2400385c711d2094c6dd84351b7e0fbc387819b03de07946b740f986ee03e209bc1f70056502c1c1823e81f307dc9af8d29022e03e41f14109804a008c03a8047102a001407fc16701c203bc34691b70416434c1e74075804a008c0238815000a01d404340bf805608fc19e8246810f00ac06d4075841601d2011c047004a008c04382d506ee07cc694838b073e3bba043c08719aa0a7c25f4087827e0b54015868d03ee13cc2e0826905de091c03281dd21a600849914023810e011c40a800503fe0c241be83430e561b3439286e7004a05ec16780bf0de2020409b80070b8e186c218831d196a36644008023218e04245fa8ccb024a03fc693417b800a2054012802b02f604dc0e2417b810e011c0128005017f20540b3868d03ee46dc17784f9181e050405f4087808e0094043842d1e1204fe8d082f10a3a26a2043c0870a0a1bc4049817b01024b4c1ce8dd3027d05ee04380250be614141f984570841021e0238025010e0b3c1338815000a07fc184837d06861cac36687290e3a11440b1817b000e171c6588d91218e2fac79f8743192905ee34681f704d213ba043c047102a0094002802b181e0a1c03ac68d236e15541e7405b81de1c3c96981ef05bd011e03a8a9b008d00be2448775011a1194017404780b6011c03a802502f600ac002918b05a203bc06585f9010e459c229829305420cf4322417b800a009403a804700b605ec40a81678c36114400385c70862059a0bdc0e101de02341de82eb1eca0a9c733408d81c203bc387874725a61d7202dc02500ea011c07780e121a60234105805a811b1a3433582eb0356243a02dc68d079d011e03a8a9b00ea016c120918b004a0014023842f05a217e41d8834d036a45642d0907f0119011e03a805b004a10bc9cc8ee9008e3b4401192f900ae0ef2023c04702f5090616885f90d1a07dc2e082ef04821d1c37892e280b701d454d805a81eb071c07a439d838e1d7202dc05b000a20540038e5f036741fc579418185420a2a02dc0050486009434681f705de01d433584631f3a10bc1d8839d09c6016c0da8af7209616840d9824506a606021cec4f90cd6269a1c1c5a1036a40641b989ce81f303bc33583bf09064b4c38480f8867b06d42d0807882f3147486b407582f23c2403a417980ea0014012881502f10b2e4e781bf07ba26620bcc1370596032c015800700f206d40bc42cb88c600ac7ce90bb09b60ec40e0c007038104de34681f705de04da121c4db23e1082e17686eb07b21c3a008d04b00220cf206dc00702d901d640a807480f33f141b989fc80eb0094002802b00f201d406d84f908c6032c0b685a115ca082c7d584c115061c5443e420b89f20384077866b090a3ba41c183c704da142c22983a305d6090c1e2866f23320d5a0b6c2cb15e5036e07080ef005605b42e090d3264600840ee820a80eb01e400280250056036c03a82f188c2133c211839c80eb2b945418adb13a62b0443e89771cf601d40df837f04f10b2e7478fc4850f10bc1d88af30a8e274c8f48976841707dc105824081b71a340fb82ef0b8219ac01584f90ade09141208065064e221a03cc025000a036c03c80ef005613e4623817907ea07747d581ef022e0c7c56d8fad15c905e62e381f302f101e607081f702da13e403c41f188ca07c206dc0050056036c0e2c0071cbe0706178907f132d060603288e681b7009427c80da82db133c10940db8d1a07dc177809300f31a3433584631c2e17f42aa866705d61c4c7698078817f118c1374025804a02fc283866b1bcd02fe01280db017d059e0b18dc481b7) (q (ReplayFast.packedGroup 6 0x115206ac00700fd02fe032800321b600145418a5b15e64ad457c40b78c0e1aca03fd07f007227f2032c02d00ca17e416885c127a5019634681f70006154c86d80230056001402d80650b42296c54189d315b60d9c16e867b08b61acc3e3865280cb00140118003005a016c86d81f70aa61a340158a8313a6296c56d8af906ce19ec01c86b318be17fc30185fb060a2bda01cc56b05f619da016c00321b600ac00289d3000a008c001802d0072016c86d851314b62b6c579921b05ba116c819405ba1b62b3a01cd0db0056274c1fd8a8314b625dc57b836700b500b600190db005600144e980050006436c01580db000a000c86d855315b60014001802d21b6296c00280230006436c2a9867b03ee1a34541897706ce016c57b8555007216848088596807306fc01c85f318be421202dc2dd200500e69e4921904622bda016d0db15f1000e0018269000a008c016918b00062b3c65581ff06120df41a187250dce00e2016c00304d200b2017c191087100b600183e1000a07fc184800306fa0d0c39286e7004600ac02d806500fe41bc70685a10982036401680d5005e2b52016caf10a8e00b44e8407f95ca2bcc57c91e515b501960158acf20de1684032840513c501965628ac90a8e01948f28ac280cb49ac4c0405b8046000c00281ff06120df41a187250dce43fc6558acf00732b9456d802f9cf63f1c22d850d0cf6416424f4003800600bc02d80392316008c015800500ca17e41688a8313a62b9457980b718be01fc43e80d7218601c4149828f036a0fac17e910d14b60b6412e8fd71a5902de0028003231600bc02d8af315ca00ac4e98a830046019416885f9007202dc03f887d01ae0d8c0da9151218502de2a38005158207242d08569036a12b203fc2d108bd0196001918b005e016c01c802b000a2bcc2a389d312ee19e40df91b307d611ac52d405b821a07dc2e093470ac100e601180050006462c567402f8006462c017400380fe37fc001402da4d625d2001c065005a000c011802b016e00e405f805b01b32b7c56889c908b619fc04340bf817e168c8f2802514ed00e61fc8ac915861ffc4e287fd007102de05b80231599035635491e5246902fe53e808d15a902de56c8ae315020236261801280ff019403f40878a8e049a01cc5a30a8e19fc2b38039036e0bdc819845d03a1020622d91b5229101fe0028af9000e2a0c0128af280f32a0c57980bb12ed019616081f7005a000c002802f021a4b24930931116660b6432c80650bf6395a032caf906c20ec414f8a8315ca296c4bb82b3070e400c0c38af710fa17cc15f80d908ae019403f80e71ba100be011800519562a0c572801315b500b6017802c80b7168c56f404f8aaa079c8fa40258c0e009201ac5a3159100b6002802d006a42dc57940358046001456780230056001401a912113a500d62608213195500b60028af88007008c001803506be0b0401685a304063f2c02783b709ae29ca027c735156500d6001802f80460b046ff8035009e15ac04384c1005d013e01590b7009e021c2608ac922422732027d0b70aca19340278ac908fe0bec02d404f8aca193423d8ac8806b00ac578907f010e1304027402589c237e2001c023000a317c1e1845102c600d401280030982039456740358b8e001c6d84003800a008c62f83c308a2058c001826703fe0c242b681f7004a358c26084df033a124408692c9262207a466083610e0e1c2c3628df30e5600d405b8341090239c4530407580ea0edc9218a9903c22c5a03aca8d1602004e73d83812281000e0028023000600ac01280750102021c0098c5f06be00b43528547046a08bc37b856707ae01e47e540138026021e2d086a5000d004e01580128103009403a810d0d1e4b242dc9347053e4efc1538fa50bde1cec0b34075805601d41af802d0a8e168c10185671f9601e44b6896b249225a203cc1bf056626c203ac02b00ea1a940e040759c1a171a02dccdb13e5009622883c3042647c462f8cab02c636ba001c023000607dc002802b004a135406d402589be0094837404f959a44844e8402583ee130401585a1002600b42a38567004a06fc20281c9138500964b6896b20e625a2009d07f12e642144e64003800a008c009802509be000c837402f81ca15a42a38ac8804b11441e181ff06120434964926109aa0a7c1a98c5f02c633046b18cff1dae35f2001c5a10046004c01583c309be1a742e1802502461c14092811d063e0c941b08353009e000a012c02309be170c2d08025047e06d402540258046137c34e82ef0b8619a42d0802b0026022c11c802505d6441c1928361022e00bc027c02d1bf20d7a017c3c3009e00bc1f38ed110c5009604582ab05de0a640a0831f022e046c012835f1f9600b2012c02b0786000e001856b20fe1b0a009c01302464eec092876a8027008c00982470b7641bc26f4013800a008c2d08013047e06d401285c3009715ac7e2802c804b317c2b540138b42008c2dd84df0b860a6c01185bb055600ac14c8013052a009435585e907fe00bc165835f063600b2012c0230b76137c334829900260a54012402f87fe412c165402580560aac356829b0bfa17bc1f2802506be00b42a382030c5a159c2228285240e0bec7e38ab4805b2aec1db8ac8804b41fc2014023804600b41fe8023005a001402581f305a2) (ReplayFast.packedGroup 6 0x114499d8cb105f6352a00ac0150082000c016800501a206f44844041800600b400a88ed000a44a401b804111da2a6c25e819f0eb6105c2ff82ab086e096c2fa825d0ec1031e26780f8808301040de8136808300b4001800511ee238c01282dd1d864aec49b88eb0496010426780c704da10fc400407b8ace4064326889d02e238dc5964015805a001403d8003002a24f444f80b3837a0dca00ac02d000a01ec43e802d000a000c1848121037a410480b83730ad63f14324864d0a96153406b80d3019a2c7c40d881d165a005435d93830e961d5437483ed02662c5c059810d0ba2317c1f98cc48267143473d880b07a2128a090c02d000a000c484407b806e04dc016837d0006001418481bd05f624f41a188450e4e1ca444986d70da601ec4718fd127c6092c920893a80f71c740de892b0f3a1e6c0e18267024218b43ad8443088e1b6c03d81850266053a090c1bd024224ec6fb904a82430aac0da82670ba617d47f082931dea01c47648152806f00b4002803713ee000c464894b037628041579019139e18a425785ff13b617cc0908dc9138104860168005000606044644037805a001400181d7253200dc0bf40d186e64df44f3833501ae211201bc13f02420014016819106fa000c94c830902ce40640a183730ace15ac06580370a8a152c2a6854701a2041c5ae8027217a01c47579100820f0abc907862d04f220343d386d5020e08a2068c3430f361e7448c872701a21aea0b3c02d000a25da090c13f000a00b41be8003061204847e8824b2532059c1b9889f241e211406b891882cf05ec1b94121a5320dcc09090190ace15140bd889f241e059c68b81f482cf483c1578167049618a42ff8fe70e3105ee4c180d710a104fe01680050006075c09f8a011192252c15781bb03160b5c0bd418b800a00b4001813f119228040c0c30906fa0cfc392872b01ea3904366894b03760abc2b5862d04e64f7c878822882ff0b5c15a817b8ba234f209fc005005a000c09f4167855e12bc2148890827f4a6409bc3730b6e15aa090d29906861e6c3ce88b1108a1c9c84283730ace00dc066854b0a9a1aea08ec5a10b5a1a34438411b8d1a02e207fc93b049a0b74801933f08b103e60bf856a81df07ac4ed402da1b600b2070c6691bad0206769906a80ff1a2403f873a805b1a2439d802d1c1e1a2403fc11705c638b41914057876e00e2016c07f00062054016805702361a2439d84c11bfe0b4c72480e080af1a24016873b098237fc03f86b700ae03bc07c808101fe004c4d840ff9bfe020434486a10b421cec260833514fa19a40e48a730a86375c43340f981de015c40a813681df00b403b807e81b306f480c40578d1200b439d84c11bfe01fc00180ef1bfe000c66a83611cf623f2016cdff102a01fc001802d01b2046c09080ff027e03e402b811d1a19015e02b8081938e0cd453b40578d1219a4009867b0a1a26c40de921514fe155404082eb04ba466c02b408180261f844d887e30a1a19ec522856b2282020429491490d6a0dbc1dc83b5015a153422180d10db104fe0908137938a0cd453a4121800604840778127898623f2090c00311f5036640a80d91c1a130440a807f01c20b1472440d99c1a130409081271c1a130406c83e9138d049e70684c1024d036670684c120de16840de83e901b24f841b9412787d22b0a090c00307d223f2084c689207103d62d880e58cf20f6a05fce7f0d6901fe03f86890e760b8c3448399075d02461cb856680ff01fc05f80911bfe1adc34486a10b421cec26080030242042407a80e4824303bc47f409180061a246ff80910e75047619a8cda8123024408dc8ff021329e419a89c881231304077809101ff16c407cc9d1066a2a02048c09101eb0cd400989c681232a044af82af203209cc3168567049648842a2862914e6024453f40ef91ca004c47e40e788c218443ac40e59f8a29f203fc07f06ee403206cc56b20322b5c1db8ddf156902fe001805a80ff000c03f80bf1c1a1a2470c8dff0982036483740e190ea2b444e485431589036e80c804b0ace151432685471206036c23e94131cdd036e1028b2481b300242d080d90ace1934562847d10ea035c4e440d9801216842b3864d071e0d8473d89c710e638dc56140bf8012016e02d8ea480ff01fc05ec377237d01fe001906f0b960ddc03cce0d023607ec18f405b837606f44a1402da0de000c2e540238bea0fac0da829300e2054a001c0030aa200b403c807f05a2016c2d0802280b717e4175824f0c81008e0028023000600b405e807900fe016c2fc82eb21b602fc1278454817f2b040e48af280ff000c86d80bd000e00b403c80230056001456780bf0bf601fc064c2eb06f23d9203cc0bd005a0bac00190db004600ac0028079019203561bc8f868193274c56780d5019218cc62f40c9819225da06ac9d3010f2b6c579929f08b6021a03cc0bd0006436c002800700f22be205fcc5f01a902f605e802c80ff2be4032cdcb15ed00b601680bf05a217e4001806521b6001403f85a10c8217fc2898a8314b6486ca07407f817e0194016800321b6008c00280d901b6317c03f40db89a60c5416885f921b6115429a82a104760a3203fc003000a008c032805b21b600ac03f40d9800a008c001802d00ca02fc02d90db0bf22a0c52d8af324360d9c0e48ac12022))))) (q (q (q (ReplayFast.packedGroup 6 0x6d40118011002a00b43368003000a2fec02b80f1073606a40208027031200e2020c1b5169e16a4102856b0ace151c87040398b5a012a013c5a90b920ad416b8040802b00449b88011002a3c740e581d31c1e01d40088e0f019600b4001800500a203c405185a7282a2d247e38b28802b00440628011002a16840138023005a19b4001800500f61a3402781b503422fec04380391f2618141cc842b019603b42dc8887034e028c08a84e5064e2eba01cc02d000a000c038808100724c14111807d1255021e755801080fb030c490407b8006005401685ac802b00440628003009e2fec0da802d004600140088e11004e406400a80711f2610ac06581a5034e4aac098826080e31a340168005000602e40384015805a004400280030046009c027807d036a01ec00a8f9280f7406403d80810ace15ac324854721c201c455684270bee0ab4063408192ce263c4c48ec312b901f60da8e0100fa1a340c6407d8ace151c5568b4916763b0c537407b9f8a24da013c01126e200b4001899d0022384400880271c1e3c740e981cb00a201d606f823680a3004478e81b51c1e00b400280f1002b032c00a40418c360102013c02d0022008c171866d0006001415a804f036a2fec0d080510d1a01ec065804901e20e6486c90d306424064302807506ba466c09884e504c23b3c2f785ff0c52009c12b407586c240642b3856b0c9201c41e98027013618b435a852100e901ee0168003009e01445fd807b03f60a9c2e8920880f700441718f93004600b40028003056a0b5c02780510d1a23141908f3d1d720a7402285d118de32b46b98d8b19e60d240a4886480e305d42558aae80af383c0084051809e06d40118005005a00442b38547155a226c5a48b5b1676265c0c38ec32466296a027cf1d002101062188d988073299c1a28a4b0026298a011c009002100562b3864d0a8e2ca40a2847c802300b400289d3002a00441d48011032a00440168003000a010422480232532075c07180390d1a02e40274041805a000c4ce8011000611240018005005a4a6400881d7032e47b407180570d1a0104027d01900e1010694c85d100821554027829d00a1015e0438ace8047168494c802300ae01c42a4825118be15a2038ca85113a2cf42a18b2c80af065c8f68a15079500e62e680390083317c1e18d4880732d840c44011805a001400889d2804716842d6868d2556020435f4015824200b40028090802300b4008800501220482008c003002a004401691970d1a16b200ac011005a000c4ce82e1000600b4008899d023a0014001802d002a088c4bb8af714b6093422c4015916203fc4714011800a00b44e98041000600b400888ed0046005401c82eb015e03544754039800600b421b8549000a01ec4758e0300e2279c01c805720320ec425e81b5110501ee002802d000623b433d850d00f60cd48b088e280f7000c0168005086e01c606c88f6802b008c020801505d604f47c1401580820054038810d00f60a8c246407b821a17e4964931d0d7901c60088003005a23b400288eb00e20cd40614071802200b400188eb000a008c525802d002200143fb87f5000623b4286867b002a18740388a990986116c35a86b10a564084294836f015a3c42038c0410b220052011c011000600b400a80410bf223b4002876300460bac0648437203206d40de82fb11ee343c8618187026201c41ac829306c2457a011c003005a004447680050ec6005402085f9004610dc80c81b5037a0bec17b88f711c6430c8d792ba80470014001802d0022010401180d1000a000c0168011008204dc011c8ed0ec606f417d88f711c6061c1b3915f00450106001802d0022005400280411192252c0dd89c1055a01ec03e923b0ace09cc2a3824b255627f2063c56704e61ac42a28c6080fb06ec4e082ad135e0d9c80c89cf0be2159c1b28272808300540088003005a23b403e80052532010491d85f105d600b40018567015e23ac9888f8706c20a741cb40af9cf60d8483340418022000c0168005008202bc8d58436818723dc76188e2815f004400a85f1000a000c0168041253210242b382f9015e024619a8a8280fb0014001802d0022010494c8409210a16dc068404191620cd44b34011802a00b40018005002201dc464894b0376010403dc94b10b640642b389cf0a8a151c4fe92ab0c26092c8b580ee802300540088041859a3922008c015005a000c00283e1002100de06b84088023004494c803720320dcc2b38547008201ec44e80d7165901ee955829d0a2d00de94c803700f5010659480d7113500de655811b01b5004694c80c7253200dc00885b706e500de08d816c802b001400a802d13a5005601b8041002a0bac0168003024206f480c84370bea3d9412e83610121005601680410006005401b800500fa030c80c83730ace15ac21b82f9076217d4057833515320edc25e8083174902be47b88e3015e4aea061c1b5037a246401c80c3076e12f203ec041006e005401680031c0623ac283866b000a44a4476867b0a1a269c90a8436808300540c891ed006e00540208005005a0644001807d127a06f42b58373223a009a03ec005000600b40c8807d037a15ac1b980cb13f6317a03ec91911c600e41d883b7121a1b7438d89fa808311349fd807d08c603ac0168003000a4cb42e88ee902c6) (ReplayFast.packedGroup 6 0xc01582f31506015c4728a7b01ea29f403c81cb03a64ddc03d855703a6072c0e6407b8056239400180f514fa19f476e8faf14fe000c01582f315061a146ff861900c501e6001802b05e62a0c342867d1bde0c1c1808a451dba03b433292d517921ad4025850b07b20ba203bc02b2452239202bc00300ee289c4e8805700122a0203bc07715f2000c520407780f619f403b8ae300f237fc73c804a80ef2bac03b8a810012274426e84cd0d4e2bc42d085cb092a10f44ba407f8d0a172a03ccaeb00fe2bd42a48003144e0da4540800913a201e44ba81bf06da296487e865f0d0a3f5c578407f8cd201fc602887b157e2bac0018a2706d22a0400489d100f225d40df836108020e3203fc003144e0db452c836109fa3b9c2f5813d06b501e60018a2706d22a041b08f5b120e002403c407d89aa102a03dc003144d01e619589d080ef000c513805780ae0ca44e84057805600244838a8100060cbc513404f80060dea025c04f0096271a027cad300ee000c0808a1d065229dc527836d009e23f402b921b15aa01d405b8ad880ef015c56a8003009e287447e832d06522b6c53b807515b21aa40da81bf12da0b3c03b8bc515ad01de02b8ad50b46486c3234075984a17147ba812516c501c62e282b080c717d49e7829d0609015e02589c700ae23f40018a1d065a43fc56d40578096271c027c00306562872025c003005623f40048a77065e2872020c041005f000c01740418672000c4dc403980062682017ca2912120cac4e9402d8006236a013c211044e2ec2011c0a500c5005610090b0800f48a420e8272800b0a647b1400380064dc40024003802a001434682e3009e03b406f90d3000600840fc8038800700140158007002a000c8bc80f10196015c1cd8f1d1c122fea001c005009e037c00a80ed21a61a34171802b0cda009c28c80030046174490e402383f60052001c015000a013c346873b0006436c08b80231189009e00180050056013c07880cb004e00bc00382d7002a0b8c2e88399005a4672013c005009e005434682e30082009c8ce40418732001200ac0051c220052016c115175d009e08b873a802b00140158007002a0104013802d1c1e032c7048056805b009c0028015000e00ac001804f019600bc0258003000a00ac00a8027009e032c0178041000e015c016889515560ab403881b50852382c58340719e3a001202bc00300ae012c1ca4057923a248c7e38912809f383c0024041800a0054003802b0006383c06580f1005e0104025c33b153a4dcc5494041800a00ac2d4800316a22aac0128b56805f24740508930805b258c457833b1325009e7558004802b001403f8e0e800f0024002c003000e001486d801480470d846a98adc802b01045764005800e000c011802f000a001c00180271bfe26746998003009500160038003008200b4001800700460014001906f1c1a1684260801115ba015c0c18393071e0aac1b080150a52013c73d8b3680af14ac297804f0f49004627d8e50800f01c4003805709a20042038c057092a001202bc0570006033c3498007004e0d2a02bc00315da37fc003c003000e462c38b8007005f01dc002401180061c5a003c00700220012003c00315d6000c569800315ba14340018007009e00bc5638051898614a2027c445157100be002802f102a000c2258716805f000c40a871700062bac0028007102a00bc34681f7236e0bbc0a08178805f0b3c00185c709da0c740e7802f09822b9c74b850b211500be2e38451000605e4017804f0c360962017c4f927c6508c1de83c711dd00460018010800f000c00280070023125486d8716800f000c5758003000a001c01780110e2d00be04185fb032200bc89289fb038e0374081401180062b4c0018add0582000c8f28ae6800f000c0038717102a000c56e8ad3158e43a47e34007800a000c0088051000e46dc34681f705de050427d826f06ee34a2003c0071956012a028c0050022014434681f7236e0bbc237405180060b3c2e3831d1002013e57684c1000e44e434d404ba08e2bb2008c2cf0006383487f8f5b09820042002c003009e37c400280510892012a028c2690097000c027800500961d5c141404f800a436c016404b89ce038a020c87712010016002800315b9001600180050ce2033c8688ac7077617645694005800a00b60018aec804f19ac27c80e7188d008e4808ec714f500166ff8003000a205456e8003158e2b4c0468a7a800b000c0028e0d0d12386487f86b71bfe15b4260906f0b420c240118143201a0d846a98b1916622d140dc89231316116c083847a804738343448003000a38646ff84c10046009c1b08d52804f01e41c74023963227c444685431661001605e8005021100561d387a4800b000c83780150466008c1b08e0d000a37fc26083e915a5008e7068291071d00560018e0d1bfe13041c6801187260d840c1800522822b4a002cb451bf22d02001c01126e2004400a802d0cda001401180411c1e14640788f1d00060eac0c481b50095000e001802d002200540208005009e383c0788f1d036a009a027cf1d0cda10cc0da899d0a710106011801100060104027404b98be15a40ef8549150901065fd82e3073210ac0d4868d007312d4190402798be26742b54023802200540168003009e06d40118e0f01e23b9401c4023809e)) (q (ReplayFast.packedGroup 6 0xca44524099803e13340fe40458132007e030829d11b60a8c7b188cb0142068c87c829712ae0a942b68d8917b236ac053804503a64f3c9bb84751276007c209860f26aa0e946ce8f411b410116030829d11b60a8c7b188cb01420a5c6c48d77013609ac63c80451d71028646d92c700c20a741518f6311960a5c96d809b05163b2c10e8306813703dc4584061852e0a7404d88db05463d8c03090f9014a086c10a80a280c30a7404d88db05463d8c05080a3042a088c0528957015a2f645f780610819029646d80a510b902b614e809b11b60a8c7b18957054a2f64505847511024f3c157894c814b4b1c6a282491415028e14e88db05463d8c5e98d8912ae282c963824910b9028614e809b11b60a8c7b18221044e36546b88d89054a160c5058d9706760ccc23a86af140617bc6c9834909d233ba04dc2970136088410d80991a75026e04d84cd1d7607f204dcbd3042a2e9c04cc4cd21f1020e0018099145e02c40414099814a2a42041c9110146026c54890ff010625f403880991631026e488802b0142277a041c003145e02dc4ef80b9015a2c74195808301362c62051cb1f000628bc1968333014502b60568a91015e00ac4ef8003145e01d405cc32d163d02be0578003145d02be48880af016f02b40048a9081630024057c32b13bd02b600180a5945e0ca419780a393be00ac48840a1800646f204ccb1b163a028404c897c8143404c488802b13be026e0df86a881332c6c2d1809901ca244204cc6070cf20bfc7ad407b80f62712049c003065e24fa048c09101262fd410b8d4e8127089410c8baa812336645eb821f1a7d023630386031265021e20d80990111020e48890ff1635020612a828e80f30cac03bc003145101ce1b488ce80cb000c1c4406380060bca029c3290006286201acf9f00950096001822b00ae014c0128ac1006a000c51482db000e0024020810115da19f4031897700ca0d840398fc915c901ce0df84450d6a142c28682fd0096032c607862f159e081c43e4065804a2bb401a8057000e0024020805300060404514867d00c625dc0df8ac12052114457281630d522bcc0328d431cf60fd40258d9b0d1615bc62f4065837e000c514867d1022203c2229383071a0aac214862b04f21abc0398e3d0a59018e167914f1bf21acc7d78af30bfe4d2c57b4053806a0094001822b14520b6c02b8aed000e0404004804100c62b3c2828fc915ca019417e80cb0126012c667805315ed01960da81bf12ee0b3c2fd828d178a092c9208af680c7000c51482db0cfa0024020806321be019417e81b5037e158c4bb9121092a0b3c2fd8ae5051a2f14696824b2481019617d80d7236621f42a2854900c9018e0048041000628a433e8063081e0bec06b91b320322bcc43e854500cb2bdc0c886190271018e204837312ee06d416785fb178a019201ac025000e0024001822b13a50096003800900ae01e42d08025006a1a146ff902f139201dc004800321fe22dc6ff804b0d0a40bc4e4850d134219f415582af242a250c4e7877700c501de3ad8629138617fc30189cf0aaa17cc1644035800e009403c80570012000c4d089cd0b42103c4e54025804a37fc0254025800e009487f84cd098213741f48003143e0cac47f402580ae001c04082db006a01dc04184dd09b62b1422d802515b9020e26e8ade80ef130428f91e509b62b9c03b8ac8806f136c47d403580ae00d4003873b0cbe01e404086830922002400185cb006e2b9c28686b10d6a2f242ff803306c20c2c1868a55267a0d5c1ac8ea1071a0a747ed8239196d00de01a91e500ad00d6003805701021a0c01a800700f2168402b85cb006e2b7c3038082806f479c39d865d1f6a02c408583750e7900d602b803500ae001c03c8081065616840438adf120612540ca897310f200dc573408780ae001c04086830c0e001c03c85a100ae020e3598361071a0aac31440818006288c84591e50a16287c0cb84dd182501e600386a10d0e012c818800900ae3f3c03c89cd00ff47944e4407b8006286c19588fa806b000c5638ac9006a103c50d4079800e47f47e786a10d0e012c35384c100f20fa456240799f9e1a84343804b0d4e1304818807707d22b7203bc45b00060fa450f8adf05b600962a38eb6800f015c003807700fe01e40129075009601fc0018a0d1f9e29e419588e50cfa1f843f1850d00f629d4261845b0d621ad4295930f1c6e18248d8407b9f9e29e412191e514f900960018077065201fc03c8fcf143e01ec5118ab7004901fe00192c3000628341968a8280f3168403b800300f2283419588e50b8629ec2078a7c80f316840018329066a233c2e18025144501de00189b113420cbc19888b713a601dc2e190af139901de00189a10662274c1b48fcf139201e426d84d500ee271203ccde908d9001e001800700560bcc5148a0d119e01e450f8057144203d403f84cd144501fe00184db09aa01dc50d407b9bd226f42608013009501e6001800700560bcc03d8a28800f000c01582f3000e0cbc484807911fe01ee26e902f00fe1a9a03cc007065e00ac03c8903215e015a03cc02b00060bcc003832f12121a1439d802b09b6135447d8077811a012a003c00300560bcc02b88e5150629ec07a85b114fa1a148178a7900f2257c0dd82af00ee180c53f85550c5a11140038a7280f3) (ReplayFast.packedGroup 6 0x1cc030802d0d4e16847cf8e0d145a28d40428a31087a1aa44a981bd092a2342042d1e5010502060398061099a383451980d71f822182039c0cb1f3901860658e0d0e76197c18189a0805b1cec32f80cb060638344d080cb00c2008e353873b0cba3bbc24593990b8a3e7c70680231d2a046401640619c1a286c70680610d4e16842668e0d144601140e48a1880c3035c923885e805b383401640558b46015a020c5f90b8a453201bc2f50081007e15382e6802f134426e90db002e3c5a00ec01f003a479c01b401d80c223fc00e88df00aa012c47d812702ee41e41f488e480c300dc0c98055006e007c86d84dd00c2137486d850302d238ec78b406180aa3f6c547401d806e007c0308503257220a40c9813d0039018602a804b00064b9c01b836100e64034472405b8092015c00f8f1d00122394039805b120a401435b890280b7007c0248057006e01662f8936a809318740124037806e000c467403780b200dc02488e502ee18e202cc04b00ab37fc00f40378092239400f90db119e00dc19488b6806f007c26e803707a9012600f804909ba012400f805509aa012a02ac8ff107a002445b805511f6035c7e340558092136c00f40498012007c26686a71206168401280450092065c7b4805b1f89012600f84cd12061a9c01280450a8e16846ff804b1c1a233c33e800902ee1ad42b3836119aa3a9201bc0370006012201bc003003e23ec351803721f622dc0da88cf05b60bf40658111004501264678037116e20f40da80d722e500de00188cf0012009441e88e5036a0114039867d006e01242fb85f111f243bc4824037803e23ec01b8ba08093002447286b30bfe0154024915f0c81015600f85a10b7e38aa024c00911ca007c0c38fcf11fd007e00f8009008222da013c02717b6083c6b04045808e01144e5404780062884015800912020cbc53d4045800628840128329065a0cac53d8aed00ea2402021c2c7010100fe06b80828047386426d812b0cba122a00fc063121100760b482bb010d001e0748007003e007402288cb1abe008c5ec811f022a011c04f8cbd1072037c0a08cfb1d163b6413d8d768047001c00f801d008a232c6af8055007e36240538049257a3474466878d013e0c4479e8cfb02de008c36386cd0eda1bf40c785110d6900fe00e80451196001c00f82ab007e060c089809f070e233201fc059000e007c00e80451196357c17a8d1d00c200fc349883b025a3cf4745403f808a0074465800705ea007c6af8d1d00c231e439f86cd0e5600fc04f8340807f3cf4021803e80c339347108d4504ce025c18b4049814e044c7968cbd191a33ea023c007003e047c08a92bd013e2332022c01d000e007c7428edd1abe083c5ec403f800e20ec5058e8a803b001c7b182951f2637bc024800705ca007c8eb801d1b12355c185803f119a4af41b5811f02264c345e98cbb0e1a02a404e8d8f1d3a31aa01fc007003a362400f8d5706163e4c065834705ea043c08f8115257a346465d817306e21ccc7008e550e52283c0829373067d007600390f502623e4c06582e5003e00fc104801d257a0e14089930d013e053441c401d9f2637bc02480071ec6007c466809f1e0a00747cf88f6807f3e4c6f78049000e3d8c1a382f5003e357c1bf8045003a00fa022c6930086001c00f8d5f013e32e40be83710e661ca419f40439f3e3c1201fc8f7142e043c08a809e803b4f3423a4007803e0dec00e8def000a001c72d810e800f00741bd8f9301be0b946f780050092475c003811502264204153846924da00fc7cf804308ea24ec47b89370c160112021ced1057900fe1bd801d05ca3e4c06f8007022a044c8408def0092475c7df846924da0a9c14f8005036a010c6cb803f1da23f9c7338c21084a19bc0a385a90d35010e00382a706f600747c9811306c2010c6928385119a19f4359404386f600741728f9301be001c08a8113210237bc02491d708d249b4153829f003e00fc0218ed11fce399c6108385011212cc023404391ea181c4784007800e0dec00e82e51f7e0a7c7008def000a0d1c00f91d71cb604b40cc8e090312022c18c83c31afe36346618d6519020c3c5ff403f811a24e2002c295000900ee7cf801780ce005c01e802d822204a200ec01d053e0a64033803b007e0a2c626809b005a0cd4049402d92820cac4a7401d805a007c14f8299021e00740308043010a005c04c408580c2007414c829f005a0dec04281db05163b2c39d90b90cbe37ea042c37b053e0a6400f810f003a018415381d501363134042808903263034423923a8087010c05081d50182026a050c1db05163b2c367406180c200b2021c04900860a2c05140999f3e3a5200ec01d0032007c14c810f005a0dec1b091d7014223340528f171d2a026439d819901f6196c34284ff04be23c40eb90a31bf21c8a052cf9f005902860508329003e0a64087802d06f61cec353865b0d0a168412f88d7036a3f1446a40a1803a006400f8299021e00b41bd836123ae01847cf8e950e76196c342825f118602640cc80fb09fe075c6fc90a3118d0266010801902aa02d2030cf9f1e2d01166cb83851a49007e151801f008a0f54022801f052e018414e809925b6026c39d8685054a07f46d5825b011a4e1c49c409980c2232c05080988147313404d40a1853a483204dc8a11146))) (q (q (ReplayFast.packedGroup 6 0x6010800f000219ec8b0800300da013a000c06d0042003c000806918c6056c0ab804d0fd601f4027c37b0f8a0db46bc404d804201b40078367009e35e2010cdff004100ee3e283670f85008602d806b00da14343eb8f970fd5003e000800d0cd201a414e82a1053e003c09d84eb035e1a1c344868502224e54404802100e600ec3578c530aee31ca01dcc7d1912306424d804c804313f40478ee6801f000402c82a10bca003c0108631053e01a463d8c9d192601fc311829518d9008600782a1053a01a404284570d6e20247d28072801f003c22b924708a5003e2f286310076003c2f08001052a016c14f866900d2014403185250042188c02e8c348043016c26a802080c701a4028852118d631e4311807e80a301a43578c768077178401d8000801f1784000866925de0004007806900b617841508051010230f2028c2a100d2148c26a8c9a801f01a4006805b001e1784150805900c611040438c3d0112008435b8809272a014464f863d0b8a31c41c282090f19022628687af244a1faa043c5e1010305647734063854219a40348c970a4a30f402ec1590d5901662f0803b8cd24bba010c50d103d003e150829d18b6055c0428d150a4a35a2000c00f05420034007829d00d60004132802103623fe431b8809272a00ec02c829f00d633f402d850d00c5016614f829d00d601642bb86af19b1016614f806b0d5e33d201dcd0919ba15dc6814001801e01ac03485e10bca00046168d09010a341431892fd19e2188c01d4001801e178414e8059052a050c035806900ba021460f8c23183605940008c2b0a46016a000c001012a01ac034812316ce0e141048e6880bb19a4035806908ae1adc78a88091f4a307c6178577184d016600785e50bc219a4035806900b230a497e8ced00ba3c54668405d80d6000c1c2837b0f8a1f4c1b68cf880b3003c2f2800d00b60164318803a80b3111402c801b03d61f9a02cc1eb0f59006e034806d1ed9003e035806d0d7233a4040800f00ba339c007866900b6006c02c405d9f4217c42f484fd00b9016635c806b00da149466680291e29006e036806b19d61ae4006802b00b23e8416b8ce719c2188c02b400f80da01ac675800f10461abc301860b19c62094404917906f5003e035806d0d7200340078ce70cd21494666816102be3c540148415011205ac00d408180d601b467486b9001a19a4035806d0102177c78a8ccd00b6149467380858822114a040c6b900d601b40078ce700b614946668f15082a1ec2006c0e1001901fe3f983670fb9018e3f583670fad003627e93fd0019016e3f7806b00da3e5c528403b80d601b43f98f970fb9003640187fb1ebe015a005c66900d601bc036850300c64ae4005828905020034672815b0101003628193fd27ce20a2005c00b0d7201fc48d400b80d201bc01d92b904fe312413e8c6704ce147c0a1829f18ea002c642800d0156064c61c400d80de01a41008217043231545b78c41191d002e034806f00160a7462a400b84020034005806f00d20a842d58c9080774ae413f827d00d601a403f8c23183a0a7460f8201007600ac02d4081860e00ea03fc4e916d101ce62b8c9d0aee321a031c02d007600ac031401b803603ca031c06900da1f8c3d5801d055a09d2030c67d22c100fe3e987c3065e1e2a016c02d1022137400f403b80524ae2016c02d10060024334803b007e41b43be403b803e13040148e170f7600ec6ff83e91031014603485730aea32242f18768807f0024014402d801200b43c2803f005204f427e86ad0cb249f201fc0090f820e443ef403580061f42016c02d00121f02016c035005a1eca01ac03b006a207201dc06b00d23daa01ac82700de01a4036822d10663d6440b80350bb620c201ac06b00da0d541a887de805b01a403691011059008e001805f0046000c94640238006017c0158062803f1a9c01285c5003a1a9c01280090b8a008c01685a10076007c02285470572250a011c025008a1a9c2e2803b00461684706801f006a10249d1401f99aa007c9fe40358b8a0072016c073003a00b401186a70b4213347068035016628f201ac32b005b133400489cc804700d439d865f01960c0c26689cd010a008c03f80350e7619bc2668061007e020c57d850d005a2c9c22280bf0a5900b6011803f099a00d401686a70b8a020201fc035099a1a9c06b803f0b8a00ec43c403f81ae008c030808500fe00d42668fc1113200fc43f84450a1a0142042c023006a032c35385a10e7619742668f9f1c1a3f04042803f0a02388c8168e811fb61104a0283f3010e035c564408791322cfc44b403f807e223a042c0231f8201fc01a802d0e76196c26686a7010a021c06b88990e06180c1028896810f133401a8023159102162e2808101ae0cac42140818656245203fc035019613347cf807f1f3a2c4a03fc73b0cbe032c1818f9f099a00d44f680d71f82222a01ac03500e7309401240358e76197c0658303006a01ec011c0cb0046009201ac03500c3032c030823d0d4d01860cb8016806b018401a403b9f3e383401d406180c201cc016807f0656007201dc19100763c5a03fcc2500ad01ce39d865f01960c0c4e4850d0986116c016873b0cde127c07e86b506c20c4c7e682970719018639d865f01960c0c03f80d71f82479443a402d9c1a3f0403093e90102) (ReplayFast.packedGroup 5 0x404c4e6400b803207fc00f85cd19aa0b4c008829f0015007e00b833303fe007a00cc017066607fc00c801f8d6e00ba00cc017001a0cbc0ff8003003e0a7415182a503fa43e414b8019035a04d48df8067136e024200fc017065e00344d881ff003e17e40eb82cd1945007e00b800d06660cbc0ff89b1005e07fc15881d703da3874033803d085e38ec334801f1bfe3f3c8368125139200844f6803513c500860ff81e30042169c022402183ae34c462c8ca90296344a00bc02100ee0cec0018a0d0012005a010c003002e008401286b71446011480986f312a1008600b8003001e009450c804514361adc51185a70391006e14a8f62802f00e4006c3390019001e0038302801f3ef470c400d80f207fc17a800f004a003435b832b0006011403d8a230b4e151c21e902512a2004450c400f866a000c1958a0c801b136c00f400b8bf24dac8b34001800600340058001066e0cec3da802b0f11003600083310017002c00480030002017c3e5832d0f79002e000800300161f143dc833300561e32005c00100060cb43e24001801a002c000800f00061e82007c0010016003c3cf802b065e1e1a007c00b0002000c19487a0800301a40368f6d000200ac3dd80011022003c0108329104a462c3e4400f80022044007801b0652436c15487ce801f0004408802b09ba47c43538c251012168405d87be8003000400780290306061c3c98017102100a6000806b00d2053a007c003001e06ec19787ca801f0ab4034806d04e1002e016800f001617d440886691c2e30143f487e70fe201bc0349102801f003c010cf57000300043be400f801617d4408802d001e45b43f7400f801617d44088001001e0d548b6881310421e04035806f00d2101c0a883b1076e032c2178082801f002c2fa8811000200843bd8a5109ee3e143db806b00d23dac3ea815101963ea2005c8110002002c006800f0076442441184f71dce00a401590db0f2e0cbc3e6403b9ebe3d5c3bf400f801a2044000800f0f0620bc9fe84f71eae208a01ac4c32305003e7ae8044801b00b43f1400b89f639444084001800200d401680010fee002c3e0802b00ca1e72005c02d00020ca43fb4001805a002c000922b00524daa000c00300020034035806f00d201b41bd800f00761e8c3e1836919ee35d463a815d007e1f7415982951b0d00fe334806f00da3e9c3ec8f550fb500ee007802180d601b47cb400f80d6003a000c06b00060004007c7d31ce61f12000c00300d601b4000802b1f2e00fa000c0030002142c00787b700c21ed2007c00300d601b4194803b069e1f0a000c06d001e008400087d300060dec3e183691af1)) (q (ReplayFast.packedGroup 4 0x130402580131391003e0028019003a003c012401b80aa10f200cc00b12be01142a380191362404c21e81bf003a01542b4918b141a0b6c8d182fd08ee04bc53a4019808a257c0158018802b151c30386790af210ec845400d801a005c005804900ae17c400a8011139e273400d918b1ffa401200dc0150092015c00b89cd0bf2250c0228019a026007200bc00b00921adc02b4015808a004400a801714e617dc0124017802a1aac005804900ae47840294015800e002c02480570b8a004400a86a10d4e1a1c260812f0096004c9248a74802b002c02480570b8a462c0088fcf249e29e2008c04900ae001c007c0750017011401180250016274c006c02b000d002e001810114520ca45419191006d002633c86070b46151c35480150af5001e002801c8003000436f4005804a002c004801706660cbc541800b001a197c00386a728061adc003800b000600140ec8bae800b002c0018297000a006c76e8026800b00141bd4007801a1a74005865f0d0e003c00b832f03fe000c53a801114f23434003401180221adc00b832f14fa151c005800f14ea16848128e3f14e50046023800a801b002c02386b7002e0cbc53e80170016003c1978a750a8e005c00586a10b420cbc8128a7320261bcc4af400b802e003419789b1001a007c022800b1286) (q (ReplayFast.packedGroup 3 0x7401589cc800300040068679001215b4003800b00e23d6c01982fe801b00940038003001e0004006800b0cd20b4402080310bfe3fc41508edd0086428c20c9166801f00040058005004a007433482d1008200c486482a1207a114a004c025000e002c000861500610006003804500321ea4009800f00160ca44a8918b00ae015400a86070c5237e415b800906d638c40004019808a004c007800d001610f400d85a10652462c00c85ff0c16190451282ab08b2092c2f4865b22f90066005918b065219e435880191f9e287a00cc00b0a1a41d40254013801e00ac4a1801300ae015405d40138056002c6128dff09ba) (ReplayFast.packedGroup 0 0x6005c0008a23002229f400080050652)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30831 : (runProg 6 (evenMask 217) (s30831,get4 s30831 0) p30831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h63 h64 h76 h87 h94 h100 h109 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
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
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30831 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4485 u36 36) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z971,Z5415,Z971,Z971⟩,⟨Z1937,Z6889,Z1937,Z1937⟩,Z2826⟩,⟨⟨Z292,Z5010,Z292,Z292⟩,⟨Z1112,(R (R Z5595 u36 36) u100 100),Z1112,Z1112⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7012,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5132 u36 36) u100 100) u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5723,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u126 Z2388 126),Z7375,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3489⟩,⟨⟨(R u7 Z725 7),Z5274,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u28 Z1612 28),Z6752,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2642,Z7675,Z2642,Z2642⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4651 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z987 28),(R (R (R Z5448 u36 36) u100 100) u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1971,Z6920,Z1971,Z1971⟩,Z2885⟩,⟨⟨(R u7 Z337 7),Z5057,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5623,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R Z2213 u171 171),Z7060,(R Z2213 u171 171),(R Z2213 u171 171)⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R u76 Z585 76),Z5163,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1389 u92 92),(R Z5776 u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2459,Z7470,Z2459,Z2459⟩,Z3550⟩,⟨⟨(R u1 Z823 1),(R (R Z5315 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z6793,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,Z7778,Z2666,Z2666⟩,Z4195⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4915 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1018 u92 92),(R Z5497 u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2030,Z6947,Z2030,Z2030⟩,(R Z2926 u128 128)⟩,⟨⟨(R u65 Z427 65),(R Z5082 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1208,(R (R Z5661 u36 36) u100 100),Z1208,Z1208⟩,⟨Z2242,Z7267,Z2242,Z2242⟩,Z3323⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5195,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R Z5838 u114 114),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R Z2505 u128 128),Z7533,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3642⟩,⟨⟨Z883,Z5350,Z883,Z883⟩,⟨Z1756,Z6817,Z1756,Z1756⟩,⟨Z2699,Z7844,Z2699,Z2699⟩,Z4307⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4961,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u87 Z1064 87),Z5549,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u121 Z2112 121),Z6978,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u76 Z470 76),Z5112,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1253 57),(R (R Z5689 u36 36) u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u109 Z2323 109),Z7332,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3390⟩,⟨⟨Z693,Z5237,Z693,Z693⟩,⟨Z1553,Z6394,Z1553,Z1553⟩,⟨Z2563,Z7603,Z2563,Z2563⟩,Z3753⟩,⟨⟨Z917,(R Z5376 u114 114),Z917,Z917⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z6861,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,Z2755,(R (R Z4421 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4495 u36 36) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z975 28),(R Z5425 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6894,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u63 Z2833 63)⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z5022,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1121,Z5603,Z1121,Z1121⟩,⟨Z2185,Z7021,Z2185,Z2185⟩,(R u121 Z3048 121)⟩,⟨⟨(R u76 Z522 76),(R (R Z5136 u36 36) u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1341,Z5744,Z1341,Z1341⟩,⟨(R u126 Z2394 126),Z7396,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3501⟩,⟨⟨(R Z779 u12 12),Z5283,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1640,Z6764,Z1640,Z1640⟩,⟨Z2647,Z7701,Z2647,Z2647⟩,Z4131⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4679 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z993 u148 148),(R (R Z5452 u36 36) u100 100),(R Z993 u148 148),(R Z993 u148 148)⟩,⟨Z1975,Z6927,Z1975,Z1975⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z341 7),Z5063,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u87 Z1177 87),(R Z5640 u114 114),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2224,Z7105,Z2224,Z2224⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5175,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1395 28),Z5781,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7490,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3583⟩,⟨⟨(R u65 Z847 65),(R (R Z5328 u36 36) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),Z6804,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2671,Z7792,Z2671,Z2671⟩,(R (R Z4205 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4924,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1022 u92 92),(R Z5515 u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R Z2052 u36 36),Z6953,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z2939 57)⟩,⟨⟨Z436,Z5086,Z436,Z436⟩,⟨(R u87 Z1213 87),(R (R Z5667 u36 36) u100 100),(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z2254,Z7289,Z2254,Z2254⟩,Z3352⟩,⟨⟨Z657,(R Z5202 u114 114),Z657,Z657⟩,⟨Z1461,Z5845,Z1461,Z1461⟩,⟨(R u57 Z2512 57),Z7544,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3649⟩,⟨⟨Z892,(R (R Z5356 u36 36) u100 100),Z892,Z892⟩,⟨(R (R Z1762 u100 100) u114 114),Z6827,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R Z2714 u114 114),Z4343⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4981,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z5572 u114 114),Z1077,Z1077⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6987,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u76 Z478 76),Z5117,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1271 121),(R (R (R Z5694 u36 36) u100 100) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u109 Z2336 109),Z7340,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3424⟩,⟨⟨(R Z702 u94 94),(R (R Z5247 u36 36) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u63 Z1560 63),Z6717,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7626,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z3799⟩,⟨⟨Z941,Z5383,Z941,Z941⟩,⟨Z1894,Z6874,Z1894,Z1894⟩,(R Z2767 u125 125),Z4431⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4507 u36 36) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z979 28),Z5434,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1954,Z6898,Z1954,Z1954⟩,(R Z2848 u23 23)⟩,⟨⟨(R u7 Z304 7),Z5040,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1127 u94 94),Z5610,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2189,Z7026,Z2189,Z2189⟩,(R Z3069 u127 127)⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5150,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u28 Z1350 28),(R Z5755 u114 114),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u63 Z2409 63),Z7419,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3517⟩,⟨⟨(R u76 Z796 76),(R Z5300 u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6768,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2658,Z7725,Z2658,Z2658⟩,(R (R Z4143 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4715,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1002,(R Z5467 u114 114),Z1002,Z1002⟩,⟨(R u7 Z1986 7),Z6932,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2908⟩,⟨⟨Z387,Z5071,Z387,Z387⟩,⟨Z1196,Z5650,Z1196,Z1196⟩,⟨Z2234,Z7165,Z2234,Z2234⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z599,(R Z5181 u114 114),Z599,Z599⟩,⟨(R u28 Z1401 28),(R Z5796 u114 114),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2485,Z7499,Z2485,Z2485⟩,Z3606⟩,⟨⟨(R u65 Z856 65),(R (R Z5340 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,Z6809,Z1712,Z1712⟩,⟨Z2679,Z7810,Z2679,Z2679⟩,(R Z4231 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4935,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1046 u23 23),(R (R Z5525 u36 36) u100 100),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6958,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R u57 Z2947 57)⟩,⟨⟨Z450,Z5092,Z450,Z450⟩,⟨Z1221,(R (R Z5673 u36 36) u100 100),Z1221,Z1221⟩,⟨Z2274,Z7302,Z2274,Z2274⟩,Z3359⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5210 u36 36) u100 100),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5855 u114 114),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2521 57),Z7567,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3665⟩,⟨⟨Z904,(R (R Z5360 u36 36) u100 100),Z904,Z904⟩,⟨(R Z1788 u36 36),Z6834,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2718 u100 100) u114 114),Z4363⟩⟩,⟨⟨⟨Z247,(R (R Z4992 u36 36) u100 100),Z247,Z247⟩,⟨(R (R Z1097 u30 30) u150 150),Z5582,(R (R Z1097 u30 30) u150 150),(R (R Z1097 u30 30) u150 150)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6991,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u76 Z482 76),Z5122,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1279 121),(R (R Z5699 u36 36) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u109 Z2345 109) u125 125),Z7350,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3443⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5252 u36 36) u100 100) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1574 u23 23),Z6730,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2619,Z7639,Z2619,Z2619⟩,Z3824⟩,⟨⟨Z947,(R Z5397 u114 114),Z947,Z947⟩,⟨Z1903,Z6880,Z1903,Z1903⟩,(R u126 Z2800 126),(R Z4447 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4555,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z983,(R (R Z5443 u36 36) u100 100),Z983,Z983⟩,⟨Z1965,Z6916,Z1965,Z1965⟩,(R u87 Z2864 87)⟩,⟨⟨(R u7 Z315 7),Z5048,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5615,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2204,Z7032,Z2204,Z2204⟩,(R u28 Z3091 28)⟩,⟨⟨(R u76 Z577 76),Z5155,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1381,(R Z5768 u114 114),Z1381,Z1381⟩,⟨(R Z2423 u45 45),Z7440,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3545⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5307,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u1 Z1666 1),Z6777,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2662,Z7732,Z2662,Z2662⟩,Z4179⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4906,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1009,Z5479,Z1009,Z1009⟩,⟨(R u7 Z1993 7),Z6940,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2917⟩,⟨⟨(R u65 Z415 65),Z5077,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u23 23),(R (R (R Z5657 u36 36) u100 100) u114 114),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2238,Z7223,Z2238,Z2238⟩,Z3318⟩,⟨⟨Z631,Z5187,Z631,Z631⟩,⟨(R u28 Z1409 28),(R Z5805 u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2495,Z7516,Z2495,Z2495⟩,Z3613⟩,⟨⟨Z875,(R Z5346 u114 114),Z875,Z875⟩,⟨Z1732,Z6813,Z1732,Z1732⟩,⟨(R Z2690 u36 36),Z7828,(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z4263⟩⟩,⟨⟨⟨Z141,Z4947,Z141,Z141⟩,⟨Z1054,(R (R Z5529 u36 36) u100 100),Z1054,Z1054⟩,⟨Z2083,Z6969,Z2083,Z2083⟩,(R u121 Z2953 121)⟩,⟨⟨(R Z461 u12 12),Z5099,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1235,(R (R Z5677 u36 36) u100 100),Z1235,Z1235⟩,⟨(R u76 Z2281 76),Z7323,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3384⟩,⟨⟨Z682,Z5225,Z682,Z682⟩,⟨(R (R Z1496 u94 94) u125 125),Z5864,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2548 121),Z7586,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3690⟩,⟨⟨(R Z913 u114 114),Z5370,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1805,Z6852,Z1805,Z1805⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4399 u114 114)⟩⟩,⟨⟨⟨Z269,(R (R Z4997 u36 36) u100 100),Z269,Z269⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5591 u36 36) u100 100),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2151,Z7005,Z2151,Z2151⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z486,(R (R Z5127 u36 36) u100 100),Z486,Z486⟩,⟨(R u28 Z1291 28),(R (R Z5705 u36 36) u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7365,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3469⟩,⟨⟨(R u7 Z719 7),(R Z5262 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u87 Z1590 87),Z6748,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R Z2634 u179 179),Z7657,(R Z2634 u179 179),(R Z2634 u179 179)⟩,Z3868⟩,⟨⟨Z958,(R Z5405 u114 114),Z958,Z958⟩,⟨Z1924,Z6885,Z1924,Z1924⟩,(R u126 Z2813 126),(R (R Z4469 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4487 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z972 28),Z5418,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6890,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u63 Z2827 63)⟩,⟨⟨Z293,Z5012,Z293,Z293⟩,⟨Z1114,(R (R Z5596 u36 36) u100 100),Z1114,Z1114⟩,⟨Z2171,Z7014,Z2171,Z2171⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z517 u12 12),(R (R Z5133 u36 36) u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5736,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u126 Z2390 126),Z7380,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3495⟩,⟨⟨Z758,Z5275,Z758,Z758⟩,⟨Z1614,Z6753,Z1614,Z1614⟩,⟨Z2643,Z7683,Z2643,Z2643⟩,Z4107⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4659,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u28 Z988 28),(R (R Z5449 u36 36) u100 100),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1972,Z6921,Z1972,Z1972⟩,Z2888⟩,⟨⟨(R u7 Z338 7),Z5058,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5636,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R Z2215 u171 171),Z7074,(R Z2215 u171 171),(R Z2215 u171 171)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u76 Z587 76),(R Z5172 u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1390 u92 92),(R Z5777 u114 114),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2461,Z7484,Z2461,Z2461⟩,Z3551⟩,⟨⟨(R u65 Z840 65),Z5317,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),Z6798,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2667,Z7781,Z2667,Z2667⟩,Z4199⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4916,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1019,Z5501,Z1019,Z1019⟩,⟨Z2038,Z6948,Z2038,Z2038⟩,(R Z2928 u128 128)⟩,⟨⟨(R u65 Z428 65),Z5083,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u87 Z1209 87),(R (R Z5663 u36 36) u100 100),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2243,Z7268,Z2243,Z2243⟩,Z3326⟩,⟨⟨Z652,(R (R Z5196 u36 36) u100 100),Z652,Z652⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z5839 u114 114),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R Z2506 u128 128),Z7534,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3644⟩,⟨⟨Z884,(R (R Z5352 u36 36) u100 100),Z884,Z884⟩,⟨(R (R Z1759 u100 100) u114 114),Z6818,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2701,Z7845,Z2701,Z2701⟩,Z4315⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4964,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1067,Z5557,Z1067,Z1067⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6979,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u121 Z2962 121)⟩,⟨⟨Z472,Z5113,Z472,Z472⟩,⟨(R u121 Z1265 121),(R (R Z5690 u36 36) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u109 Z2325 109),Z7334,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3415⟩,⟨⟨Z696,(R Z5241 u114 114),Z696,Z696⟩,⟨Z1554,Z6713,Z1554,Z1554⟩,⟨Z2576,Z7607,Z2576,Z2576⟩,Z3756⟩,⟨⟨Z926,Z5377,Z926,Z926⟩,⟨(R (R Z1817 u67 67) u103 103),Z6862,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,Z2761,(R (R Z4423 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4499 u36 36) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z976,Z5429,Z976,Z976⟩,⟨Z1951,Z6895,Z1951,Z1951⟩,(R u63 Z2836 63)⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5024,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1123 u94 94),Z5605,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2186,Z7023,Z2186,Z2186⟩,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z523 76),Z5141,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 Z1346 28),Z5745,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2401,Z7398,Z2401,Z2401⟩,Z3503⟩,⟨⟨(R Z780 u12 12),(R Z5292 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1653 u92 92) u94 94),Z6765,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2649,Z7703,Z2649,Z2649⟩,Z4135⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4683 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z997,(R Z5458 u114 114),Z997,Z997⟩,⟨Z1976,Z6928,Z1976,Z1976⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z342 7),Z5064,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R Z5641 u114 114),Z1182,Z1182⟩,⟨Z2230,Z7112,Z2230,Z2230⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5176,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1396 28),Z5783,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7493,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3585⟩,⟨⟨(R u65 Z851 65),(R Z5334 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),Z6805,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2673,Z7793,Z2673,Z2673⟩,(R (R Z4207 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4925 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,Z5519,Z1023,Z1023⟩,⟨(R Z2053 u36 36),Z6954,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z2941 57)⟩,⟨⟨Z440,Z5088,Z440,Z440⟩,⟨(R u87 Z1215 87),(R (R Z5668 u36 36) u100 100),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2269,Z7292,Z2269,Z2269⟩,Z3353⟩,⟨⟨Z663,Z5206,Z663,Z663⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5848,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2515 57),Z7559,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3651⟩,⟨⟨Z895,(R (R (R Z5357 u36 36) u100 100) u114 114),Z895,Z895⟩,⟨(R (R Z1764 u100 100) u114 114),Z6831,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R (R Z2715 u100 100) u114 114),(R Z4347 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4986,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R Z5574 u114 114),Z1079,Z1079⟩,⟨(R u121 Z2123 121),Z6988,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u76 Z479 76),Z5118,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1274 121),(R (R (R Z5695 u36 36) u100 100) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u109 Z2339 109),Z7342,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3425⟩,⟨⟨(R Z703 u94 94),(R (R Z5248 u36 36) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u63 Z1563 63),Z6718,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7628,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z3800⟩,⟨⟨(R Z942 u23 23),(R Z5384 u114 114),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z1895 u45 45),Z6876,(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R Z2769 u125 125),Z4435⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4527,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z980,(R Z5437 u114 114),Z980,Z980⟩,⟨Z1959,Z6899,Z1959,Z1959⟩,Z2852⟩,⟨⟨(R u7 Z306 7),(R Z5042 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1128 u94 94),(R Z5611 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2194,Z7028,Z2194,Z2194⟩,Z3071⟩,⟨⟨(R u76 Z573 76),(R Z5151 u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1358,Z5756,Z1358,Z1358⟩,⟨(R u63 Z2411 63),Z7421,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3519⟩,⟨⟨(R u76 Z797 76),(R Z5301 u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6772,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2659,Z7727,Z2659,Z2659⟩,Z4163⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4723,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1003,Z5468,Z1003,Z1003⟩,⟨(R u7 Z1987 7),Z6933,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2910⟩,⟨⟨(R u1 Z389 1),Z5073,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1197,(R (R Z5653 u36 36) u100 100),Z1197,Z1197⟩,⟨Z2235,Z7168,Z2235,Z2235⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z602,Z5183,Z602,Z602⟩,⟨(R u28 Z1403 28),Z5799,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2487,Z7506,Z2487,Z2487⟩,Z3609⟩,⟨⟨Z859,Z5341,Z859,Z859⟩,⟨Z1717,Z6810,Z1717,Z1717⟩,⟨Z2681,Z7813,Z2681,Z2681⟩,Z4247⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4939,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u23 23),(R (R (R Z5526 u36 36) u100 100) u114 114),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6962,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z457,Z5095,Z457,Z457⟩,⟨Z1223,(R (R (R Z5674 u36 36) u100 100) u114 114),Z1223,Z1223⟩,⟨(R u76 Z2275 76),Z7307,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3373⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5212,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1485,(R Z5857 u114 114),Z1485,Z1485⟩,⟨(R u57 Z2522 57),Z7576,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3668⟩,⟨⟨Z907,(R (R Z5361 u36 36) u100 100),Z907,Z907⟩,⟨(R Z1789 u36 36),Z6835,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2719,Z4371⟩⟩,⟨⟨⟨Z263,(R (R Z4993 u36 36) u100 100),Z263,Z263⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5587 u36 36) u100 100),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2136,Z7002,Z2136,Z2136⟩,(R u57 Z3020 57)⟩,⟨⟨Z483,Z5123,Z483,Z483⟩,⟨(R u121 Z1280 121),(R (R Z5700 u36 36) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7351,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3445⟩,⟨⟨(R u7 Z713 7),(R (R Z5253 u36 36) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1580,Z6736,Z1580,Z1580⟩,⟨Z2620,Z7641,Z2620,Z2620⟩,Z3825⟩,⟨⟨(R u87 Z948 87),Z5398,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u109 Z1905 109),Z6882,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u126 Z2806 126),Z4459⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4581,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z984 28),(R (R Z5444 u36 36) u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1966,Z6917,Z1966,Z1966⟩,(R (R Z2872 u103 103) u127 127)⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5049,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5618,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2207,Z7033,Z2207,Z2207⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u76 Z579 76),Z5158,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1384,Z5769,Z1384,Z1384⟩,⟨(R u109 Z2428 109),Z7453,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3546⟩,⟨⟨Z811,Z5308,Z811,Z811⟩,⟨(R u1 Z1672 1),Z6778,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2663,Z7771,Z2663,Z2663⟩,Z4181⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4908,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1012,(R Z5488 u114 114),Z1012,Z1012⟩,⟨(R u7 Z1995 7),Z6942,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2920⟩,⟨⟨(R u65 Z418 65),Z5078,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1204 u23 23),(R (R Z5658 u36 36) u100 100),(R Z1204 u23 23),(R Z1204 u23 23)⟩,⟨Z2239,Z7244,Z2239,Z2239⟩,Z3319⟩,⟨⟨(R u109 Z632 109),Z5188,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u28 Z1412 28),Z5809,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2501 u128 128),Z7518,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3632⟩,⟨⟨Z877,Z5347,Z877,Z877⟩,⟨(R Z1734 u36 36),Z6814,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2691 u36 36),Z7832,(R Z2691 u36 36),(R Z2691 u36 36)⟩,(R (R Z4267 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4950,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1056,(R (R Z5530 u36 36) u100 100),Z1056,Z1056⟩,⟨(R u57 Z2086 57),Z6970,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z466 u12 12),Z5100,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u57 Z1239 57),(R (R Z5678 u36 36) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2284 76),Z7326,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3385⟩,⟨⟨Z683,(R Z5229 u114 114),Z683,Z683⟩,⟨(R (R Z1497 u94 94) u125 125),Z5866,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2550 121),Z7587,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3691⟩,⟨⟨(R Z914 u114 114),Z5371,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6854,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4407⟩⟩,⟨⟨⟨Z270,(R (R Z4999 u36 36) u100 100),Z270,Z270⟩,⟨Z1105,(R (R (R Z5592 u36 36) u100 100) u114 114),Z1105,Z1105⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7006,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z491,(R (R Z5128 u36 36) u100 100),Z491,Z491⟩,⟨(R u28 Z1302 28),Z5712,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7366,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3471⟩,⟨⟨(R u7 Z720 7),Z5268,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1602 u79 79) u127 127),Z6749,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R Z2635 u179 179),Z7659,(R Z2635 u179 179),(R Z2635 u179 179)⟩,Z4067⟩,⟨⟨(R u87 Z961 87),(R Z5406 u114 114),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1925,Z6886,Z1925,Z1925⟩,(R u126 Z2818 126),(R (R Z4471 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4489 u36 36) u100 100) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z973,(R (R Z5419 u36 36) u100 100),Z973,Z973⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6892,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z2828⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z5014,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1115,Z5598,Z1115,Z1115⟩,⟨Z2177,Z7016,Z2177,Z2177⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z518 u12 12),(R (R Z5134 u36 36) u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1339 u94 94),(R Z5739 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2391 126),Z7389,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3498⟩,⟨⟨Z762,Z5278,Z762,Z762⟩,⟨(R u28 Z1623 28),Z6756,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2644,Z7687,Z2644,Z2644⟩,Z4115⟩⟩,⟨⟨⟨Z35,Z4663,Z35,Z35⟩,⟨Z989,(R (R Z5450 u36 36) u100 100),Z989,Z989⟩,⟨Z1973,Z6924,Z1973,Z1973⟩,Z2897⟩,⟨⟨(R u7 Z339 7),Z5060,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5638 u114 114),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2220,Z7089,Z2220,Z2220⟩,(R Z3121 u92 92)⟩,⟨⟨(R u76 Z590 76),Z5173,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1391 u92 92),Z5779,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2463,Z7485,Z2463,Z2463⟩,Z3581⟩,⟨⟨(R u65 Z843 65),Z5320,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z6800,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,Z7783,Z2668,Z2668⟩,Z4201⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4919,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1020 u92 92),(R (R Z5509 u36 36) u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2044,Z6951,Z2044,Z2044⟩,(R Z2929 u128 128)⟩,⟨⟨(R u65 Z430 65),Z5084,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u87 Z1210 87),(R (R Z5665 u36 36) u100 100),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2245,Z7281,Z2245,Z2245⟩,Z3327⟩,⟨⟨Z653,Z5199,Z653,Z653⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5840 u114 114),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2507,Z7535,Z2507,Z2507⟩,Z3645⟩,⟨⟨Z885,(R (R Z5353 u36 36) u100 100),Z885,Z885⟩,⟨(R Z1760 u100 100),Z6823,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2710,Z7848,Z2710,Z2710⟩,Z4319⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4977,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1074 u69 69),(R Z5566 u114 114),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 Z2117 121),Z6980,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2963 121)⟩,⟨⟨Z476,(R (R Z5115 u36 36) u100 100),Z476,Z476⟩,⟨(R u121 Z1268 121),(R (R Z5691 u36 36) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u109 Z2328 109),Z7337,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3418⟩,⟨⟨(R Z699 u94 94),Z5242,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1556,Z6714,Z1556,Z1556⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7608,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z3793⟩,⟨⟨(R Z938 u23 23),Z5379,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1871,Z6868,Z1871,Z1871⟩,Z2764,Z4425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4503 u36 36) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z977,(R (R Z5431 u36 36) u100 100),Z977,Z977⟩,⟨Z1952,Z6896,Z1952,Z1952⟩,Z2837⟩,⟨⟨(R Z298 u69 69),(R Z5036 u114 114),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1124 u94 94),Z5606,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2187,Z7024,Z2187,Z2187⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z529 76),Z5146,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u28 Z1347 28),Z5748,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u63 Z2407 63),Z7405,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3505⟩,⟨⟨Z782,Z5294,Z782,Z782⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6766,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2652,Z7708,Z2652,Z2652⟩,Z4139⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4687 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z999,Z5464,Z999,Z999⟩,⟨(R u7 Z1981 7),Z6929,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z343 7),Z5066,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1193,Z5645,Z1193,Z1193⟩,⟨Z2232,Z7126,Z2232,Z2232⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5178 u114 114),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1398 28),Z5784,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7495,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3586⟩,⟨⟨(R u65 Z853 65),Z5335,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),Z6806,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2675,Z7796,Z2675,Z2675⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4931 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,(R (R Z5522 u36 36) u100 100),Z1032,Z1032⟩,⟨(R Z2055 u36 36),Z6955,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z2945 57)⟩,⟨⟨Z446,Z5089,Z446,Z446⟩,⟨(R u87 Z1217 87),(R (R Z5669 u36 36) u100 100),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2271,Z7295,Z2271,Z2271⟩,Z3355⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5208,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5850,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2516 57),Z7562,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3661⟩,⟨⟨Z901,(R (R Z5358 u36 36) u100 100),Z901,Z901⟩,⟨Z1765,Z6832,Z1765,Z1765⟩,(R (R Z2716 u100 100) u114 114),Z4355⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4989,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5575 u114 114),Z1082,Z1082⟩,⟨(R u121 Z2125 121),Z6989,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u76 Z480 76),Z5120,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1276 121),(R (R (R Z5696 u36 36) u100 100) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u109 Z2342 109) u125 125),Z7348,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3427⟩,⟨⟨(R Z704 u94 94),(R (R Z5249 u36 36) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u63 Z1566 63),Z6720,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2613,Z7629,Z2613,Z2613⟩,Z3818⟩,⟨⟨(R Z943 u23 23),Z5385,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1897 u45 45),Z6877,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R Z2770 u125 125),Z4441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4531 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z981 28),Z5440,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1960,Z6900,Z1960,Z1960⟩,(R u87 Z2855 87)⟩,⟨⟨(R u7 Z308 7),(R Z5045 u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5612,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2196,Z7029,Z2196,Z2196⟩,(R u28 Z3080 28)⟩,⟨⟨(R u76 Z574 76),Z5152,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1367 u155 155),Z5758,(R Z1367 u155 155),(R Z1367 u155 155)⟩,⟨(R u63 Z2418 63),Z7422,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3521⟩,⟨⟨Z800,Z5303,Z800,Z800⟩,⟨Z1659,Z6774,Z1659,Z1659⟩,⟨Z2660,Z7728,Z2660,Z2660⟩,(R Z4167 u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4904,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1006,Z5470,Z1006,Z1006⟩,⟨(R u7 Z1990 7),Z6935,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2911⟩,⟨⟨(R u1 Z392 1),Z5075,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1200,(R (R Z5654 u36 36) u100 100),Z1200,Z1200⟩,⟨Z2236,Z7172,Z2236,Z2236⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z605,Z5184,Z605,Z605⟩,⟨(R u28 Z1405 28),(R Z5802 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2489,Z7508,Z2489,Z2489⟩,Z3610⟩,⟨⟨Z864,Z5342,Z864,Z864⟩,⟨Z1720,Z6811,Z1720,Z1720⟩,⟨Z2684,Z7817,Z2684,Z2684⟩,Z4255⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4940 u36 36) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u87 Z1051 87),(R (R Z5527 u36 36) u100 100),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z6965,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,(R u121 Z2951 121)⟩,⟨⟨Z458,(R Z5096 u114 114),Z458,Z458⟩,⟨Z1226,(R (R Z5675 u36 36) u100 100),Z1226,Z1226⟩,⟨(R u76 Z2278 76),Z7314,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3375⟩,⟨⟨Z679,Z5222,Z679,Z679⟩,⟨Z1487,(R Z5858 u114 114),Z1487,Z1487⟩,⟨(R u121 Z2544 121),Z7582,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3670⟩,⟨⟨Z911,(R Z5367 u114 114),Z911,Z911⟩,⟨(R Z1790 u36 36),Z6837,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2735,Z4383⟩⟩,⟨⟨⟨Z267,(R (R Z4995 u36 36) u100 100),Z267,Z267⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5588 u36 36) u100 100),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2138,Z7003,Z2138,Z2138⟩,(R u57 Z3021 57)⟩,⟨⟨Z484,Z5124,Z484,Z484⟩,⟨Z1288,(R (R Z5702 u36 36) u100 100),Z1288,Z1288⟩,⟨(R (R u109 Z2347 109) u125 125),Z7363,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3446⟩,⟨⟨(R u7 Z714 7),(R (R Z5255 u36 36) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u87 Z1581 87),Z6737,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2623,Z7654,Z2623,Z2623⟩,Z3854⟩,⟨⟨(R u87 Z950 87),Z5400,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u109 Z1914 109),Z6883,(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u126 Z2807 126),Z4461⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4583,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z985 28),(R (R Z5445 u36 36) u100 100),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1968,Z6918,Z1968,Z1968⟩,Z2878⟩,⟨⟨(R u7 Z335 7),Z5052,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5619 u114 114),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R Z2210 u171 171),Z7035,(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3105⟩,⟨⟨(R u76 Z581 76),(R Z5159 u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1386,Z5771,Z1386,Z1386⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z7457,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3547⟩,⟨⟨(R u1 Z814 1),Z5310,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z6780,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2664,Z7772,Z2664,Z2664⟩,Z4183⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4909 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1015,(R Z5494 u114 114),Z1015,Z1015⟩,⟨(R u7 Z1996 7),Z6945,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2923⟩,⟨⟨(R u65 Z422 65),Z5079,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u23 23),(R (R Z5659 u36 36) u100 100),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2240,Z7261,Z2240,Z2240⟩,Z3321⟩,⟨⟨(R u109 Z635 109),Z5190,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5812,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R Z2503 u128 128),Z7520,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3633⟩,⟨⟨Z879,Z5348,Z879,Z879⟩,⟨(R Z1735 u36 36),Z6815,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2692 u36 36),Z7838,(R Z2692 u36 36),(R Z2692 u36 36)⟩,(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4953,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1058,(R Z5536 u114 114),Z1058,Z1058⟩,⟨(R u57 Z2097 57),Z6975,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u76 Z467 76),Z5102,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1242 57),(R (R (R Z5687 u36 36) u100 100) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2287 76),Z7329,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3386⟩,⟨⟨Z687,Z5233,Z687,Z687⟩,⟨(R (R Z1498 u94 94) u125 125),Z5869,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2551 121),Z7599,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3694⟩,⟨⟨(R Z915 u114 114),Z5373,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6855,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4411⟩⟩,⟨⟨⟨Z290,(R (R Z5000 u36 36) u100 100),Z290,Z290⟩,⟨Z1106,(R (R Z5593 u36 36) u100 100),Z1106,Z1106⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7008,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z493,(R (R Z5129 u36 36) u100 100),Z493,Z493⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z5715,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7369,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3472⟩,⟨⟨(R u7 Z722 7),Z5270,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,Z6750,Z1606,Z1606⟩,⟨(R Z2637 u179 179),Z7662,(R Z2637 u179 179),(R Z2637 u179 179)⟩,(R (R Z4075 u36 36) u100 100)⟩,⟨⟨(R Z967 u67 67),Z5410,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1928,Z6887,Z1928,Z1928⟩,(R Z2821 u114 114),(R (R Z4473 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4491 u36 36) u100 100) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z974,Z5422,Z974,Z974⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6893,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u63 Z2830 63)⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z5015 u114 114),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1118,Z5599,Z1118,Z1118⟩,⟨Z2183,Z7019,Z2183,Z2183⟩,(R u121 Z3047 121)⟩,⟨⟨Z519,(R (R Z5135 u36 36) u100 100),Z519,Z519⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5741 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u126 Z2393 126),Z7393,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3500⟩,⟨⟨Z774,Z5281,Z774,Z774⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6763,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2645,Z7699,Z2645,Z2645⟩,Z4123⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4667,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z990 28),(R (R Z5451 u36 36) u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1974,Z6925,Z1974,Z1974⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z340 7),(R (R Z5061 u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5639 u114 114),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2221,Z7101,Z2221,Z2221⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5174,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1392 u92 92),Z5780,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2472,Z7488,Z2472,Z2472⟩,Z3582⟩,⟨⟨(R u65 Z845 65),Z5325,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z6802,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2670,Z7790,Z2670,Z2670⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4921,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1021 u92 92),Z5512,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2050,Z6952,Z2050,Z2050⟩,(R Z2930 u128 128)⟩,⟨⟨(R u65 Z431 65),Z5085,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u87 Z1212 87),(R (R (R Z5666 u36 36) u100 100) u114 114),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2248,Z7288,Z2248,Z2248⟩,Z3351⟩,⟨⟨Z654,Z5201,Z654,Z654⟩,⟨Z1447,(R Z5841 u114 114),Z1447,Z1447⟩,⟨(R u57 Z2509 57),Z7538,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩,⟨⟨Z891,(R (R Z5354 u36 36) u100 100),Z891,Z891⟩,⟨(R (R Z1761 u100 100) u114 114),Z6824,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7851,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,(R (R Z4321 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R Z4979 u36 36) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1076,Z5570,Z1076,Z1076⟩,⟨(R u121 Z2119 121),Z6986,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u76 Z477 76),Z5116,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1270 121),(R (R (R Z5693 u36 36) u100 100) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u109 Z2334 109),Z7338,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3422⟩,⟨⟨(R Z701 u94 94),Z5245,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u63 Z1557 63),Z6715,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7625,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z3795⟩,⟨⟨(R Z940 u23 23),Z5380,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1893 u45 45),Z6869,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R Z2766 u125 125),Z4427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4505 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z978 28),Z5433,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1953,Z6897,Z1953,Z1953⟩,(R u63 Z2839 63)⟩,⟨⟨(R u7 Z302 7),Z5037,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1126 u94 94),Z5608,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2188,Z7025,Z2188,Z2188⟩,(R u121 Z3060 121)⟩,⟨⟨Z535,Z5148,Z535,Z535⟩,⟨(R u28 Z1349 28),Z5750,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2408,Z7417,Z2408,Z2408⟩,Z3506⟩,⟨⟨(R Z783 u12 12),Z5296,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6767,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2655,Z7723,Z2655,Z2655⟩,(R (R Z4141 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4711,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1000,Z5466,Z1000,Z1000⟩,⟨(R u7 Z1984 7),Z6931,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2905⟩,⟨⟨(R u7 Z344 7),(R Z5067 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1195,Z5648,Z1195,Z1195⟩,⟨Z2233,Z7158,Z2233,Z2233⟩,(R u63 Z3231 63)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5180 u114 114),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 Z1399 28),Z5786,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7496,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3587⟩,⟨⟨(R u65 Z854 65),Z5338,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,Z6807,Z1706,Z1706⟩,⟨Z2677,Z7808,Z2677,Z2677⟩,Z4219⟩⟩,⟨⟨⟨Z87,Z4932,Z87,Z87⟩,⟨(R Z1044 u23 23),(R (R Z5523 u36 36) u100 100),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2070,Z6957,Z2070,Z2070⟩,(R u57 Z2946 57)⟩,⟨⟨Z447,(R (R Z5090 u36 36) u100 100),Z447,Z447⟩,⟨Z1219,(R (R Z5670 u36 36) u100 100),Z1219,Z1219⟩,⟨(R u76 Z2272 76),Z7299,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3357⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5209,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5854 u114 114),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2518 57),Z7566,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩,⟨⟨Z902,(R (R Z5359 u36 36) u100 100),Z902,Z902⟩,⟨(R Z1787 u36 36),Z6833,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2717 u100 100),Z4359⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4991 u36 36) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z5579,Z1088,Z1088⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6990,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3018⟩,⟨⟨(R u76 Z481 76),(R Z5121 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1277 121),(R (R Z5698 u36 36) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u109 Z2344 109) u125 125),Z7349,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3428⟩,⟨⟨(R u7 Z707 7),(R (R Z5251 u36 36) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1569 63),Z6725,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2616,Z7632,Z2616,Z2616⟩,Z3823⟩,⟨⟨Z945,Z5388,Z945,Z945⟩,⟨(R u109 Z1902 109),Z6879,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R Z2771 u125 125),Z4443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4547,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,Z5441,Z982,Z982⟩,⟨Z1962,Z6902,Z1962,Z1962⟩,(R u87 Z2858 87)⟩,⟨⟨(R u7 Z310 7),Z5047,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5614,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2198,Z7030,Z2198,Z2198⟩,(R u28 Z3081 28)⟩,⟨⟨(R u76 Z576 76),Z5153,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1379,Z5759,Z1379,Z1379⟩,⟨(R u63 Z2420 63),Z7428,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3524⟩,⟨⟨(R u76 Z803 76),Z5305,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u1 Z1663 1),Z6776,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,Z7729,Z2661,Z2661⟩,Z4175⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4905,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1008,Z5471,Z1008,Z1008⟩,⟨(R u7 Z1992 7),Z6938,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2916⟩,⟨⟨(R u1 Z398 1),(R (R Z5076 u36 36) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1202,(R (R Z5656 u36 36) u100 100),Z1202,Z1202⟩,⟨Z2237,Z7202,Z2237,Z2237⟩,Z3317⟩,⟨⟨(R Z625 u45 45),Z5185,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u28 Z1407 28),(R Z5804 u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2491,Z7510,Z2491,Z2491⟩,Z3611⟩,⟨⟨Z873,Z5345,Z873,Z873⟩,⟨Z1729,Z6812,Z1729,Z1729⟩,⟨(R Z2689 u36 36),Z7822,(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z4259⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4946 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u87 Z1053 87),(R (R Z5528 u36 36) u100 100),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6968,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,(R u121 Z2952 121)⟩,⟨⟨Z459,Z5097,Z459,Z459⟩,⟨(R Z1234 u72 72),(R (R Z5676 u36 36) u100 100),(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨Z2280,Z7320,Z2280,Z2280⟩,Z3382⟩,⟨⟨Z680,(R (R Z5223 u36 36) u100 100),Z680,Z680⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5860 u114 114),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2547 121),Z7584,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3689⟩,⟨⟨(R Z912 u114 114),Z5368,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1791,Z6838,Z1791,Z1791⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4387⟩⟩,⟨⟨⟨Z268,(R (R (R Z4996 u36 36) u100 100) u114 114),Z268,Z268⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5589 u36 36) u100 100),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2145,Z7004,Z2145,Z2145⟩,(R u57 Z3022 57)⟩,⟨⟨Z485,Z5125,Z485,Z485⟩,⟨(R u28 Z1290 28),(R (R Z5703 u36 36) u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7364,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3447⟩,⟨⟨(R u7 Z716 7),(R (R Z5256 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u87 Z1584 87),Z6743,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2632,Z7656,Z2632,Z2632⟩,Z3866⟩,⟨⟨Z952,Z5401,Z952,Z952⟩,⟨(R (R Z1920 u69 69) u103 103),Z6884,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u126 Z2812 126),Z4463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4611,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,(R (R Z5447 u36 36) u100 100),Z986,Z986⟩,⟨Z1969,Z6919,Z1969,Z1969⟩,Z2884⟩,⟨⟨(R u7 Z336 7),Z5054,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5620,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R Z2212 u171 171),Z7036,(R Z2212 u171 171),(R Z2212 u171 171)⟩,(R Z3118 u128 128)⟩,⟨⟨(R u76 Z583 76),Z5160,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1388 u92 92),Z5772,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2454,Z7466,Z2454,Z2454⟩,Z3548⟩,⟨⟨(R u1 Z817 1),Z5314,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z6789,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z7775,Z2665,Z2665⟩,Z4191⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4914,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1017 u92 92),(R Z5496 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1997 7),Z6946,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2925 u128 128)⟩,⟨⟨(R u65 Z424 65),Z5081,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u23 23),(R (R Z5660 u36 36) u100 100),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2241,Z7264,Z2241,Z2241⟩,Z3322⟩,⟨⟨(R u109 Z644 109),Z5193,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u28 (R Z1417 u12 12) 28),Z5814,(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R Z2504 u128 128),Z7521,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3635⟩,⟨⟨Z882,Z5349,Z882,Z882⟩,⟨Z1743,Z6816,Z1743,Z1743⟩,⟨Z2697,Z7842,Z2697,Z2697⟩,Z4303⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4954 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u87 Z1060 87),Z5548,(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R u57 Z2099 57),Z6976,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u76 Z469 76),(R (R Z5103 u36 36) u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1248 57),(R (R Z5688 u36 36) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2289 u100 100),Z7330,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3388⟩,⟨⟨Z689,(R (R Z5235 u36 36) u100 100),Z689,Z689⟩,⟨(R Z1499 u125 125),Z6030,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2556 u114 114),Z7601,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3696⟩,⟨⟨(R Z916 u114 114),Z5375,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R Z1815 u67 67) u100 100),Z6856,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2748,Z4415⟩⟩,⟨⟨⟨Z291,Z5007,Z291,Z291⟩,⟨Z1109,(R (R Z5594 u36 36) u100 100),Z1109,Z1109⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7010,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z514 u12 12),(R (R Z5131 u36 36) u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1322,Z5718,Z1322,Z1322⟩,⟨(R u126 Z2386 126),Z7372,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3473⟩,⟨⟨(R u7 Z723 7),Z5272,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u28 Z1611 28),Z6751,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2640,Z7663,Z2640,Z2640⟩,Z4079⟩,⟨⟨Z970,Z5413,Z970,Z970⟩,⟨Z1931,Z6888,Z1931,Z1931⟩,Z2825,(R (R Z4475 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30831 ok30831)
