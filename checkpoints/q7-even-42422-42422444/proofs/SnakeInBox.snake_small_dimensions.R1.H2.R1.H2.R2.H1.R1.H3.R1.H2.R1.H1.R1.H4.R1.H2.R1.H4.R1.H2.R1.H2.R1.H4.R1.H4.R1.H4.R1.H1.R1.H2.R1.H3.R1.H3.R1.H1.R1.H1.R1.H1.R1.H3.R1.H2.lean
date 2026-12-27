import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s43532 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227943) (lf 891817186803892286) (lf 90117)) (node (lf 88521357631641) (lf 9150359765465805717532) (lf 88521357631641) (lf 88521357631641)) (node (lf 14161633475) (lf 8855419040162426601526) (lf 14161633475) (lf 14161633475)) (node (lf 193520556818520) (lf 1130512368859136032) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 80999653353768227677749252) (lf 3375457) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288670247) (lf 98967321215016) (lf 3288670247) (lf 3288670247)) (node (lf 129207314784459) (lf 125358016593996) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642343) (lf 138003608305758) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46732801155093) (lf 13691314252) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 9150404810258172526636) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 9150612001129799385178) (lf 6107619411) (lf 6107619411)) (node (lf 202317723713584) (lf 8191210129628363997196) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 50031738707987) (lf 100065759117336) (lf 50031738707987) (lf 50031738707987)) (node (lf 991285) (lf 8412670159695316156468) (lf 991285) (lf 991285)) (node (lf 119311441764505) (lf 1103463281961631756) (lf 119311441764505) (lf 119311441764505)) (node (lf 2056411) (lf 8191327230915257237530) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1335431) (lf 3211569) (lf 1071965570348154950) (lf 1335431)) (node (lf 1368227) (lf 8486322014807327686684) (lf 1368227) (lf 1368227)) (node (lf 14295801989) (lf 126456051843126) (lf 14295801989) (lf 14295801989)) (node (lf 1859683) (lf 137999850209318) (lf 1859683) (lf 1859683))) (node (node (lf 647185) (lf 3359083) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 8265096200508301541416) (lf 1400875) (lf 1400875)) (node (lf 13758980293) (lf 8265123246295321624660) (lf 13758980293) (lf 13758980293)) (node (lf 13355992209000575352874) (lf 7305604282303086018568) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 99516339626117) (lf 16644104312) (lf 99516339626117) (lf 99516339626117)) (node (lf 62125695672337) (lf 8412670155297269645356) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308436063486623764) (lf 126458870415456) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 811059) (lf 792718200033984534) (lf 811059) (lf 811059))) (node (node (lf 981871590655615122) (lf 8265105198911463276568) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 137451705688218) (lf 8412724202890844700724) (lf 137451705688218) (lf 137451705688218)) (node (lf 1794139) (lf 76974069186572) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 8781505950983259668512) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 15369412777) (lf 9150539909450900865052) (lf 15369412777) (lf 15369412777)) (node (lf 14430101703) (lf 117660227125306) (lf 14430101703) (lf 14430101703)) (node (lf 1603345245998456930) (lf 972874284387729456) (lf 1603345245998456930) (lf 1603345245998456930))) (node (node (lf 1695903) (lf 3252619) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 8634085125178692206632) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 7449731143) (lf 8855491114249139077204) (lf 7449731143) (lf 7449731143)) (node (lf 15906726061) (lf 8191210127429340741640) (lf 15906726061) (lf 15906726061))) (node (node (lf 18143619768341) (lf 9150341748868272947224) (lf 18143619768341) (lf 18143619768341)) (node (lf 1080961228892078224) (lf 9150611975841031946284) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232775721031) (lf 9150639029324633423974) (lf 52232775721031) (lf 52232775721031)) (node (lf 958517) (lf 999890383049900054) (lf 958517) (lf 958517))) (node (node (lf 86322065875085) (lf 9150593950447406153752) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341791) (lf 131953475846196) (lf 4228341791) (lf 4228341791)) (node (lf 9224362949183415074970) (lf 87969184874518) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195149) (lf 7969885243834116915238) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740061023700435124228) (lf 3391829) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811084653856798556166) (lf 131951865233436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 9150666026733141884986) (lf 1663051) (lf 1663051)) (node (lf 131407143526599) (lf 1130534361105285182) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187977) (lf 819738704125280280) (lf 1187977) (lf 1187977)) (node (lf 15906218155) (lf 6862999537914772619308) (lf 15906218155) (lf 15906218155)) (node (lf 1974479) (lf 123159664394326) (lf 1974479) (lf 1974479)) (node (lf 132507192090831) (lf 666609717644263436) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5972893705) (lf 8264952076524132401176) (lf 5972893705) (lf 5972893705)) (node (lf 65425170161703) (lf 8633895980591412068404) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108007568621101254) (lf 1130480481410842632) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 16577781943) (lf 972886377069330454) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228112407) (lf 6641584557038233780252) (lf 4228112407) (lf 4228112407)) (node (lf 499745) (lf 8412670160794827784246) (lf 499745) (lf 499745)) (node (lf 12913153249393756454942) (lf 1130500273828397082) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326231) (lf 7305766433879904206896) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155659) (lf 3408169) (lf 8191327250706466537534) (lf 155659)) (node (lf 123705863938201) (lf 7822230220953321111580) (lf 123705863938201) (lf 123705863938201)) (node (lf 55531042086981) (lf 8486511180285328752694) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556769312) (lf 1130525562998865952) (lf 193520556769312) (lf 193520556769312))) (node (node (lf 95118293082253) (lf 3514795) (lf 95118293082253) (lf 95118293082253)) (node (lf 7046766631) (lf 8264961092519480180776) (lf 7046766631) (lf 7046766631)) (node (lf 129207314768067) (lf 126457528238156) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129454227497) (lf 138004682096744) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 86321931657363) (lf 1035945568885194763) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 8043618180232095678508) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 126458467762266) (lf 14295916691) (lf 14295916691)) (node (lf 16175194289) (lf 1071933684510949388) (lf 16175194289) (lf 16175194289))) (node (node (lf 85232590957989897410068490) (lf 8043699234030272217112) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 991257) (lf 9150539922645040398388) (lf 991257) (lf 991257)) (node (lf 16711885015) (lf 1130488178260787212) (lf 16711885015) (lf 16711885015)) (node (lf 2056429) (lf 8191102054232423186464) (lf 2056429) (lf 2056429)))) (node (node (node (lf 1597603) (lf 3522869) (lf 1071975465952804952) (lf 1597603)) (node (lf 15235080355) (lf 100066027552796) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 9150666024534118629430) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 1130507971483648042) (lf 15504023779) (lf 15504023779))) (node (node (lf 385055) (lf 3162479) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 9150539916047970631720) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 8486511196778003169364) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411962059) (lf 8191075019440519381000) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 6641530511650192507012) (lf 7895909108658213191704) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318524526761) (lf 8265105209906579554348) (lf 97318524526761) (lf 97318524526761)) (node (lf 121510599237843) (lf 9150666047623862812768) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056437) (lf 765699900402040854) (lf 2056437) (lf 2056437))) (node (node (lf 1286173) (lf 9150548914451132366872) (lf 1286173) (lf 1286173)) (node (lf 4094124085) (lf 9150593965840568942644) (lf 4094124085) (lf 4094124085)) (node (lf 50033349713947) (lf 1130488178797658132) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260675) (lf 8781623044573571514400) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221666949) (lf 3227975) (lf 13221666949) (lf 13221666949)) (node (lf 15369347205) (lf 119857237147676) (lf 15369347205) (lf 15369347205)) (node (lf 8486466157489704943750) (lf 119859250413626) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1099008066820260036) (lf 96765278486576) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1140957193) (lf 3473785) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 8855464068462118993960) (lf 1417261) (lf 1417261)) (node (lf 1827023) (lf 131955623329876) (lf 1827023) (lf 1827023)) (node (lf 15906676941) (lf 666609712141336588) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214797335) (lf 6862963498122637312024) (lf 2214797335) (lf 2214797335)) (node (lf 1482805) (lf 9150638997438796218412) (lf 1482805) (lf 1482805)) (node (lf 52232641470487) (lf 136354877866086) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007221) (lf 882802288551657494) (lf 2007221) (lf 2007221))) (node (node (lf 990879889489084564) (lf 9150611964845915668504) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 105015911309471) (lf 8633913996089433210934) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832853197) (lf 138000520839190) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 999890383721447462) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10268844169) (lf 3539285) (lf 10268844169) (lf 10268844169)) (node (lf 100616656707747) (lf 6862963506918730334248) (lf 100616656707747) (lf 100616656707747)) (node (lf 58829040083011) (lf 9150539935839179931724) (lf 58829040083011) (lf 58829040083011)) (node (lf 135805726941351) (lf 1130514570432561222) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1204243) (lf 10470088732) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 8043591158634331406380) (lf 1433647) (lf 1433647)) (node (lf 1679505) (lf 125358687682646) (lf 1679505) (lf 1679505)) (node (lf 131407411994831) (lf 891789696731103244) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 119307817394313) (lf 9150395792063801491480) (lf 119307817394313) (lf 119307817394313)) (node (lf 135252682399910) (lf 9150422829054728552500) (lf 135252682399910) (lf 135252682399910)) (node (lf 66526426882133) (lf 1130491476527284232) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121032793) (lf 999910174259494934) (lf 8121032793) (lf 8121032793))) (node (node (lf 12819112095) (lf 9150341751067296202780) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 116560447045686) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195679) (lf 1130514567479771162) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277083) (lf 8781505959779352690736) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548883) (lf 3260715) (lf 8781650082664010203198) (lf 548883)) (node (lf 1008894837821505688) (lf 8633886960198017777692) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14295802051) (lf 123157516910646) (lf 14295802051) (lf 14295802051)) (node (lf 123710025179297) (lf 1130496976098770982) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 112711552966797) (lf 3457381) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727649128457) (lf 8855256902879259574312) (lf 57727649128457) (lf 57727649128457)) (node (lf 1053962173263995074) (lf 131955086458956) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 13282196226605860044840) (lf 5903624711100845686792) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 117108525670547) (lf 14630838362) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040583343) (lf 8855274919476792344620) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 131956025983066) (lf 14698569923) (lf 14698569923)) (node (lf 974965) (lf 7969687075554907602964) (lf 974965) (lf 974965))) (node (node (lf 102814874558611) (lf 112160387203096) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638710399003) (lf 8634040095779488186420) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711885013) (lf 1130494775330652172) (lf 16711885013) (lf 16711885013)) (node (lf 2007261) (lf 7969786161343779700768) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 1409359877) (lf 1409359877)) (node (lf 15369314467) (lf 8633913981795782049820) (lf 15369314467) (lf 15369314467)) (node (lf 12027664488512300269574) (lf 8633995063081749282874) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772475619) (lf 1130522265135022122) (lf 15772475619) (lf 15772475619))) (node (node (lf 1187975) (lf 3342703) (lf 1187975) (lf 1187975)) (node (lf 90068884532267569981440010) (lf 8412679160297501147176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758931085) (lf 8486529211176512684116) (lf 13758931085) (lf 13758931085)) (node (lf 9224444023324234498250) (lf 7969741112153366380552) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 7822230220957885309060) (lf 85772107743256) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030833321) (lf 8412697176895033917484) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311307415701) (lf 9150621013826612281444) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023635) (lf 891800691847462934) (lf 2023635) (lf 2023635))) (node (node (lf 15944730714125) (lf 8634058094784834912280) (lf 15944730714125) (lf 15944730714125)) (node (lf 499757) (lf 9150611980239078457396) (lf 499757) (lf 499757)) (node (lf 122610379350219) (lf 1130496974890811412) (lf 122610379350219) (lf 122610379350219)) (node (lf 3514795) (lf 7969786164642314584102) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 3195211) (lf 319495) (lf 319495)) (node (lf 1026915284316078212) (lf 8855464061865049227292) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 1777863) (lf 9150611983537613340730) (lf 1777863) (lf 1777863)) (node (lf 61029942616135) (lf 1130511271360757822) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288473609) (lf 3375485) (lf 3288473609) (lf 3288473609)) (node (lf 1351112876781576234) (lf 9150620980841263448104) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 16040714443) (lf 8634058128869695373398) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 6272559594774731063308) (lf 1957999) (lf 1957999))) (node (node (lf 5972893719) (lf 8412490000317058220056) (lf 5972893719) (lf 5972893719)) (node (lf 1499191) (lf 136350985551916) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 136355548954736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 96764002959382) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302559) (lf 9150620972045170425880) (lf 1302559) (lf 1302559)) (node (lf 105015844126878) (lf 7822338321638029361206) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101304989) (lf 138002265882646) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 7969849217236121141290) (lf 3293455) (lf 3293455)))) (node (node (node (lf 106507) (lf 3359067) (lf 106507) (lf 106507)) (node (lf 127005875314855) (lf 94569274638376) (lf 127005875314855) (lf 127005875314855)) (node (lf 99739700883462732043010058) (lf 8265123241897275113548) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108016365720846502) (lf 1130522267282505802) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5570256915) (lf 837769590141796359) (lf 5570256915) (lf 5570256915)) (node (lf 7449485359) (lf 8633886968994110799916) (lf 7449485359) (lf 7449485359)) (node (lf 1974497) (lf 9150639020528540401750) (lf 1974497) (lf 1974497)) (node (lf 8855513644349823500462) (lf 6493947545257412608012) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118757524668552) (lf 7822239225953552613400) (lf 118757524668552) (lf 118757524668552)) (node (lf 450613) (lf 8265060178308352278580) (lf 450613) (lf 450613)) (node (lf 66526426882073) (lf 1130507969201946632) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058410315284696) (lf 1071978764487606294) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14966841503) (lf 6862963500321660567580) (lf 14966841503) (lf 14966841503)) (node (lf 6644359235) (lf 8486466144289054965814) (lf 6644359235) (lf 6644359235)) (node (lf 1008928926708973774) (lf 1130534358689366042) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3490077) (lf 972874283515314224) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3440941) (lf 972886378143219782) (lf 1204357)) (node (lf 1335331) (lf 7527091322972686172188) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 9150611981338590085174) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101272225) (lf 1130512369261789222) (lf 15101272225) (lf 15101272225))) (node (node (lf 918828892453732493) (lf 3178857) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11342766217) (lf 102265856147496) (lf 11342766217) (lf 11342766217)) (node (lf 182524098199620) (lf 8486466160781729382484) (lf 182524098199620) (lf 182524098199620)) (node (lf 61030076604459) (lf 855758700152012808) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117108525703317) (lf 1117019160485757030) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288703017) (lf 9150503889449974857772) (lf 3288703017) (lf 3288703017)) (node (lf 48933972369477) (lf 9150612004428334268512) (lf 48933972369477) (lf 48933972369477)) (node (lf 1007715) (lf 8191210134026410508308) (lf 1007715) (lf 1007715))) (node (node (lf 120407194820755) (lf 8486457120597125791768) (lf 120407194820755) (lf 120407194820755)) (node (lf 94905178124558541550665770) (lf 8265123228703135580212) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272217) (lf 1130507969470382092) (lf 15101272217) (lf 15101272217)) (node (lf 17249018081) (lf 7305766425083811184672) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 12148121769) (lf 9150503880653881835548) (lf 12148121769) (lf 12148121769)) (node (lf 98531217821735768159698950) (lf 9150539925943575281722) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442787) (lf 1130534359763107882) (lf 15772442787) (lf 15772442787))) (node (node (lf 1302663) (lf 3482023) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 117659019165736) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302214727) (lf 8634112170965712289876) (lf 5302214727) (lf 5302214727)) (node (lf 9224444022773874507946) (lf 7969786148149640167432) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 84023517546404981246148614) (lf 7822176175558769311768) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1080961229026328744) (lf 9150593961442522431532) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9002984002601856041108) (lf 9150666049822886068324) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1126035163149254866) (lf 87967909806102) (lf 1126035163149254866) (lf 1126035163149254866))) (node (node (lf 10478020865789331144716) (lf 8412724187497681911832) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094009373) (lf 126455917625396) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 1130514567077117972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 7969849215037097885734) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1630343) (lf 3391821) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 126454307012636) (lf 1368103) (lf 1368103)) (node (lf 1613961) (lf 126456320278586) (lf 1613961) (lf 1613961)) (node (lf 61029808365607) (lf 972881981371777086) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 11879456909) (lf 3473789) (lf 11879456909) (lf 11879456909)) (node (lf 11879686315) (lf 128654135607336) (lf 11879686315) (lf 11879686315)) (node (lf 1695949) (lf 8486511197877514797142) (lf 1695949) (lf 1695949)) (node (lf 61030076833871) (lf 7305577262904345001996) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 48929945329673) (lf 7527082313574408159256) (lf 48929945329673) (lf 48929945329673)) (node (lf 3691307031) (lf 8043600170231632674868) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061571270) (lf 138000118751274) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130791) (lf 972881979022753814) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375612447) (lf 9150666008041444212760) (lf 6375612447) (lf 6375612447)) (node (lf 516145) (lf 9150503894947532996662) (lf 516145) (lf 516145)) (node (lf 8265136760400524181660) (lf 138004682096662) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211543) (lf 8191327239711350259754) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155085) (lf 3490139) (lf 1155085) (lf 1155085)) (node (lf 8486285992611741450374) (lf 8412526037910170271784) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113813212455107) (lf 9150593979034708475980) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076870067985174806694) (lf 999917872787210328) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 115459056894099) (lf 12214919222) (lf 115459056894099) (lf 115459056894099)) (node (lf 4228243495) (lf 6863008545114027376684) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069697327248) (lf 136353804124246) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1974385) (lf 720652913172807692) (lf 1974385) (lf 1974385))) (node (node (lf 32437539397651) (lf 8486322012608304431128) (lf 32437539397651) (lf 32437539397651)) (node (lf 991287) (lf 9150503893848021368884) (lf 991287) (lf 991287)) (node (lf 66526963769369) (lf 1130525561388253192) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007723) (lf 720660609754202138) (lf 1007723) (lf 1007723))) (node (node (lf 53328528777241) (lf 8412490002516081475612) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235326147) (lf 8265123229802647207990) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926440472734) (lf 855771897982861344) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244321) (lf 7969876249829001691198) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 8781541996272953114686) (lf 155653)) (node (lf 123705863954589) (lf 94568469331996) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235375299) (lf 9150566945342316298294) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457315872) (lf 1130514567882424352) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 81000833945388945089052676) (lf 3408225) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26940786663433) (lf 6863008542915004121128) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416439491) (lf 8634112166567665778764) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129454243881) (lf 1071978764957499486) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 46732801187861) (lf 1035944471588290644) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 100067101294636) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 125358956118106) (lf 14430150867) (lf 14430150867)) (node (lf 202317723664432) (lf 855760901994168332) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 85231410240267290920763402) (lf 8633913979596758794264) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120606745) (lf 8486457135990288580660) (lf 8120606745) (lf 8120606745)) (node (lf 15101272279) (lf 666609718919331852) (lf 15101272279) (lf 15101272279)) (node (lf 2056379) (lf 972862188887408666) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597575) (lf 3244337) (lf 8191327257303536304202) (lf 1597575)) (node (lf 1400995) (lf 8633895967397272535068) (lf 1400995) (lf 1400995)) (node (lf 15369543813) (lf 8855491097756464660534) (lf 15369543813) (lf 15369543813)) (node (lf 6913040483) (lf 1130534359494672422) (lf 6913040483) (lf 6913040483))) (node (node (lf 253963) (lf 3391851) (lf 253963) (lf 253963)) (node (lf 32438747504683) (lf 8412670153098246389800) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832738507) (lf 9150566961834990714964) (lf 14832738507) (lf 14832738507)) (node (lf 13355992207350703931434) (lf 7969687068957837836296) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 117108525670533) (lf 6198808653873847435288) (lf 117108525670533) (lf 117108525670533)) (node (lf 7583703081) (lf 8486457131592242069548) (lf 7583703081) (lf 7583703081)) (node (lf 102762974708232082422267924) (lf 8855491120846208843872) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 679987) (lf 855768595756695574) (lf 679987) (lf 679987))) (node (node (lf 981886983952629915) (lf 8412679151501408124952) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1126004372998013082) (lf 8486511179185817124916) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 52232909905995) (lf 137998105378828) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195139) (lf 891800694129475616) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1155205) (lf 3178821) (lf 1155205) (lf 1155205)) (node (lf 15369314437) (lf 116558702215196) (lf 15369314437) (lf 15369314437)) (node (lf 15503843527) (lf 8412697184591615311930) (lf 15503843527) (lf 15503843527)) (node (lf 1603345245797105732) (lf 972874284790382640) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 1695919) (lf 3408249) (lf 1695919) (lf 1695919)) (node (lf 1053944579064430763) (lf 9150593959243499175976) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7449862223) (lf 9150639019429028773972) (lf 7449862223) (lf 7449862223)) (node (lf 16175177957) (lf 8781541966586139164680) (lf 16175177957) (lf 16175177957))) (node (node (lf 13745439023113) (lf 92369177608216) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691421747) (lf 125355869110316) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 128658296356966) (lf 52232775720983) (lf 52232775720983)) (node (lf 2040053) (lf 91266444738582) (lf 2040053) (lf 2040053))) (node (node (lf 121506572230805) (lf 123155503644696) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228309039) (lf 136351522422836) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956382669815962) (lf 137999446966294) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 8191246172719034187814) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740061028098481635332) (lf 3424597) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 88859811120682653817520134) (lf 136349911810076) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033081294923) (lf 131953878499386) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407143526567) (lf 1130514570298343492) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879587985) (lf 981868290710913048) (lf 11879587985) (lf 11879587985)) (node (lf 11879686285) (lf 7527082324569524437036) (lf 11879686285) (lf 11879686285)) (node (lf 16175079631) (lf 8486529212276024311894) (lf 16175079631) (lf 16175079631)) (node (lf 132507192090799) (lf 8781316788803793485836) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 88520954912905) (lf 8412526029114077249560) (lf 88520954912905) (lf 88520954912905)) (node (lf 65425170161687) (lf 8855256909476329340980) (lf 65425170161687) (lf 65425170161687)) (node (lf 1108007568553951430) (lf 1130484879457419272) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 999907975236206614) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375596055) (lf 6715371533333206204444) (lf 6375596055) (lf 6375596055)) (node (lf 401441) (lf 8486457137089800208438) (lf 401441) (lf 401441)) (node (lf 12913148743045081579550) (lf 1130507970409906202) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162395) (lf 7969849220534656024624) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286731) (lf 3162411) (lf 972881980096708670) (lf 286731)) (node (lf 123705863938193) (lf 8264952078723155656732) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953868503918561476612) (lf 8634085132875273601078) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101321437) (lf 87969185464352) (lf 15101321437) (lf 15101321437))) (node (node (lf 112710479126669) (lf 3375461) (lf 112710479126669) (lf 112710479126669)) (node (lf 57727112241161) (lf 8412535045109425029160) (lf 57727112241161) (lf 57727112241161)) (node (lf 981897982156300482) (lf 9150639015030982262860) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 66527500738601) (lf 5460866824533992112136) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 99516071190675) (lf 14362402902) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 8412553061706957799468) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 9150639022727563657306) (lf 14698602707) (lf 14698602707)) (node (lf 16175177905) (lf 720657306387398676) (lf 16175177905) (lf 16175177905))) (node (node (lf 87421711769747) (lf 8265060162915189489688) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120508441) (lf 116560312827956) (lf 8120508441) (lf 8120508441)) (node (lf 14564384921) (lf 720652914045222924) (lf 14564384921) (lf 14564384921)) (node (lf 2056413) (lf 747685506053357600) (lf 2056413) (lf 2056413)))) (node (node (node (lf 873787397950718084) (lf 3277113) (lf 1071978764487688286) (lf 873787397950718084)) (node (lf 15235113123) (lf 7822257242551085383708) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182341) (lf 131953610063926) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772459235) (lf 1130511270018580522) (lf 15772459235) (lf 15772459235))) (node (node (lf 647199) (lf 3244399) (lf 647199) (lf 647199)) (node (lf 90067113590792198824411146) (lf 116559507521576) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871693) (lf 8855446078252865290324) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407411962027) (lf 720650714149552136) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7822122132367603810436) (lf 8412417942723020161048) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849709) (lf 9150548925446248644652) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530389) (lf 131956428636256) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007251) (lf 792721498568917014) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236565) (lf 117657945423896) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094124077) (lf 123157382692916) (lf 4094124077) (lf 4094124077)) (node (lf 12765696389844703002698) (lf 720657312494387220) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3318163) (lf 999887085186564128) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1613957) (lf 3260743) (lf 1613957) (lf 1613957)) (node (lf 15369412741) (lf 8412724189696705167388) (lf 15369412741) (lf 15369412741)) (node (lf 1630405) (lf 9150593969139103825978) (lf 1630405) (lf 1630405)) (node (lf 1892455) (lf 138000521297968) (lf 1892455) (lf 1892455))) (node (node (lf 2214731789) (lf 3506553) (lf 2214731789) (lf 2214731789)) (node (lf 33538393350187) (lf 9150611973642008690728) (lf 33538393350187) (lf 33538393350187)) (node (lf 1958095) (lf 136353669906516) (lf 1958095) (lf 1958095)) (node (lf 15906676909) (lf 5682263784414951669772) (lf 15906676909) (lf 15906676909))) (node (node (lf 48930482233367) (lf 7822194189957278826520) (lf 48930482233367) (lf 48930482233367)) (node (lf 3557187605) (lf 128654404042796) (lf 3557187605) (lf 3557187605)) (node (lf 65427317907527) (lf 9150666053121420951658) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023543) (lf 891809487940616214) (lf 2023543) (lf 2023543))) (node (node (lf 990879889489084556) (lf 125354526933016) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 860289795624386718) (lf 8855274924974350483510) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832853149) (lf 138001460477974) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 8781650069469870669862) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11342585993) (lf 3359063) (lf 11342585993) (lf 11342585993)) (node (lf 127004935774371) (lf 8633850937998068514856) (lf 127004935774371) (lf 127004935774371)) (node (lf 58829979623499) (lf 116561923440716) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143297191) (lf 1130525565549002822) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1543675923) (lf 11275395112) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 8264952087519248678956) (lf 3288719403) (lf 3288719403)) (node (lf 16175079629) (lf 8634112172065223917654) (lf 16175079629) (lf 16175079629)) (node (lf 131407411994799) (lf 999876089398607884) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 87971199090824) (lf 98966247473176) (lf 87971199090824) (lf 87971199090824)) (node (lf 16510337207) (lf 102266661453876) (lf 16510337207) (lf 16510337207)) (node (lf 48934106603545) (lf 1130494775062216712) (lf 48934106603545) (lf 48934106603545)) (node (lf 13872496543863466164312) (lf 999917870841004054) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14966595743) (lf 92369446043676) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 8043744286519220420662) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162959) (lf 1130522264061280282) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293467) (lf 7969885249331675054128) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 548899) (lf 3309867) (lf 1071961172301643838) (lf 548899)) (node (lf 1008894837821505680) (lf 9150395794262824747036) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15369543875) (lf 8486529194683838267446) (lf 15369543875) (lf 15369543875)) (node (lf 17248821471) (lf 1130500274633703462) (lf 17248821471) (lf 17248821471))) (node (node (lf 774704907479523460) (lf 3506533) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7046766601) (lf 9150404808059149271080) (lf 7046766601) (lf 7046766601)) (node (lf 1053962173398212802) (lf 136353133035596) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925227) (lf 7969660047360073564168) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283283) (lf 1035951068658057312) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715651750) (lf 9150422824656682041388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569875) (lf 136354072559706) (lf 14698569875) (lf 14698569875)) (node (lf 1007735) (lf 7010483405318030360596) (lf 1007735) (lf 1007735))) (node (node (lf 120407060603027) (lf 7896161310237346398232) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576115739) (lf 8855401024664405458996) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564368537) (lf 1130496974353940492) (lf 14564368537) (lf 14564368537)) (node (lf 1941725) (lf 8191147090228696973344) (lf 1941725) (lf 1941725)))) (node (node (node (lf 4630585349) (lf 3244351) (lf 4630585349) (lf 4630585349)) (node (lf 12148121763) (lf 8855274910680699322396) (lf 12148121763) (lf 12148121763)) (node (lf 12027736546106338197510) (lf 9150503897146556252218) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007363) (lf 1130525563669954602) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302673) (lf 3408241) (lf 1302673) (lf 1302673)) (node (lf 96218878664867) (lf 8486466136592473571368) (lf 96218878664867) (lf 96218878664867)) (node (lf 15906480269) (lf 8634103163766457532500) (lf 15906480269) (lf 15906480269)) (node (lf 9224444023324234498218) (lf 8191102041038283653128) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 47832447000599) (lf 6641584554839210524696) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030833297) (lf 8634058105779951190060) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510330671253) (lf 126459138850916) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056419) (lf 909815090625380374) (lf 2056419) (lf 2056419))) (node (node (lf 18143888187405) (lf 8855419023669752184856) (lf 18143888187405) (lf 18143888187405)) (node (lf 499741) (lf 125356405981236) (lf 499741) (lf 499741)) (node (lf 121510733439179) (lf 1130500273425743892) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178761) (lf 792724800862027814) (lf 3178761) (lf 3178761)))) (node (node (node (lf 581639) (lf 3244363) (lf 581639) (lf 581639)) (node (lf 1026919682362589316) (lf 9150611967044938924060) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 1630345) (lf 125356808634426) (lf 1630345) (lf 1630345)) (node (lf 61029942616103) (lf 1130512370872401982) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288604689) (lf 3391869) (lf 3288604689) (lf 3288604689)) (node (lf 11068316686594672508940) (lf 126455112319016) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14966972615) (lf 9150566962934502342742) (lf 14966972615) (lf 14966972615)) (node (lf 62129856929895) (lf 6493920523659648335884) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 18143619751945) (lf 8855211858086892765208) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228309043) (lf 7527091336166825705524) (lf 4228309043) (lf 4228309043)) (node (lf 122610110881991) (lf 137998105485324) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 1071953475719790614) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214846491) (lf 126454038577176) (lf 2214846491) (lf 2214846491)) (node (lf 105015575691422) (lf 7896125297933001785398) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832804045) (lf 138003205521430) (lf 14832804045) (lf 14832804045)) (node (lf 3326223) (lf 8191210146121038413866) (lf 3326223) (lf 3326223)))) (node (node (node (lf 221195) (lf 3391835) (lf 221195) (lf 221195)) (node (lf 127005875298467) (lf 6715425583125804515368) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 9150566957436944203852) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071983720075411622) (lf 1130525565817438282) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10403094675) (lf 1008906381149601846) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 8855247897879028072492) (lf 3154468903) (lf 3154468903)) (node (lf 1843345) (lf 128657222615126) (lf 1843345) (lf 1843345)) (node (lf 1080995317913600174) (lf 7969687071156861091852) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 118757994471560) (lf 7896026202248525037592) (lf 118757994471560) (lf 118757994471560)) (node (lf 8120623157) (lf 8412634130898297126964) (lf 8120623157) (lf 8120623157)) (node (lf 66526963769429) (lf 1130512367248523272) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905708437720) (lf 130849266532374) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 999903581619609754) (lf 7527046286976412385308) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 13356277955) (lf 8855401025763917086774) (lf 13356277955) (lf 13356277955)) (node (lf 8265145767599913156766) (lf 1130494776672829472) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3522845) (lf 999895881279586352) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 8781623065464292442182) (lf 1335429)) (node (lf 2886000675) (lf 7822239228152575868956) (lf 2886000675) (lf 2886000675)) (node (lf 14295867589) (lf 125356540198966) (lf 14295867589) (lf 14295867589)) (node (lf 141302345441441) (lf 1130514568285077542) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 918828892453707908) (lf 3211625) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318121824393) (lf 9150503887250951602216) (lf 97318121824393) (lf 97318121824393)) (node (lf 182524098199564) (lf 8855401042256591503444) (lf 182524098199564) (lf 182524098199564)) (node (lf 58830516477995) (lf 972852292208476168) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 99516071190661) (lf 15436144742) (lf 99516071190661) (lf 99516071190661)) (node (lf 26941055115281) (lf 112161729380396) (lf 26941055115281) (lf 26941055115281)) (node (lf 46734814781461) (lf 125359358771296) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007699) (lf 8191327227616722354196) (lf 1007699) (lf 1007699))) (node (node (lf 120409073901723) (lf 8855392002071987912728) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178124558541550665754) (lf 8634058110177997701172) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904298930329) (lf 1130512367516958732) (lf 136904298930329) (lf 136904298930329)) (node (lf 17248952545) (lf 7969849211738563002400) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (node (lf 11611218053) (lf 112160655638556) (lf 11611218053) (lf 11611218053)) (node (lf 13893165251) (lf 116560715481146) (lf 13893165251) (lf 13893165251)) (node (lf 8634112179769926238370) (lf 1130507971886301232) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1433735) (lf 3359091) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 8265123222106065813544) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989323) (lf 8855473099850629562452) (lf 6375989323) (lf 6375989323)) (node (lf 16175177963) (lf 8191147077034557440008) (lf 16175177963) (lf 16175177963))) (node (node (lf 84023517546408279848181766) (lf 7895963151853741735960) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8855234388183685070992) (lf 123156845821996) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9003002017000365523092) (lf 131956697071716) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 991349) (lf 1071944679626637334) (lf 991349) (lf 991349))) (node (node (lf 10478020867438799912972) (lf 8486511163792654336024) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1564735) (lf 9150639001836842729524) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 1130525562193559572) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293449) (lf 8191210143922015158310) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 30239321546787) (lf 9150638988642703196188) (lf 30239321546787) (lf 30239321546787)) (node (lf 14564237449) (lf 8855491099955487916090) (lf 14564237449) (lf 14564237449)) (node (lf 65428391780391) (lf 1130522266477199422) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1187981) (lf 3506557) (lf 1187981) (lf 1187981)) (node (lf 97318390292621) (lf 9150666016837537234984) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101190349) (lf 8634085150467459645526) (lf 15101190349) (lf 15101190349)) (node (lf 110620845065368920025317422) (lf 7453151215494289850380) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214797321) (lf 7822230218754297856024) (lf 2214797321) (lf 2214797321)) (node (lf 34638307680295) (lf 8264961099116549947444) (lf 34638307680295) (lf 34638307680295)) (node (lf 999917878962176198) (lf 138002266234954) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16712130775) (lf 999903577189629974) (lf 16712130775) (lf 16712130775))) (node (node (lf 2080595991) (lf 131951596797976) (lf 2080595991) (lf 2080595991)) (node (lf 516129) (lf 112162400469046) (lf 516129) (lf 516129)) (node (lf 1826911) (lf 1130491477735243802) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 972870984980430890) (lf 3227927) (lf 3227927)))) (node (node (node (lf 24740152582149) (lf 3539291) (lf 24740152582149) (lf 24740152582149)) (node (lf 8486322021408760414342) (lf 8633886966795087544360) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120410416455883) (lf 123158993305676) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129454243941) (lf 118755511042136) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1220629) (lf 12214255627) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 8412535047308448284716) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 8634085152666482901082) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 792710507210866700) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 50029725442067) (lf 8633895965198249279512) (lf 50029725442067) (lf 50029725442067)) (node (lf 8120623129) (lf 112162266251316) (lf 8120623129) (lf 8120623129)) (node (lf 123709622509781) (lf 137997836943368) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007707) (lf 792718203792261146) (lf 1007707) (lf 1007707))) (node (node (lf 6509830173) (lf 8486276978811053899804) (lf 6509830173) (lf 6509830173)) (node (lf 13624729795) (lf 8412697182392592056374) (lf 13624729795) (lf 13624729795)) (node (lf 1004422578034032798) (lf 855771898385514528) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277089) (lf 8191237178713918963774) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 7969903271426765963326) (lf 286725)) (node (lf 123705863954585) (lf 6715425576528734748700) (lf 123705863954585) (lf 123705863954585)) (node (lf 8338874188302428700867) (lf 119858981978166) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 193520556818464) (lf 1130522264463933472) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 81000834017446539126980612) (lf 3440993) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57727649128487) (lf 7822239234749645635624) (lf 57727649128487) (lf 57727649128487)) (node (lf 129206509461699) (lf 8855473095452583051340) (lf 129206509461699) (lf 129206509461699)) (node (lf 66527500754985) (lf 1130534363252768862) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 83417800140907063963435012) (lf 14228185172) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 7527109346167288709164) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 8634112174264247173210) (lf 14698586323) (lf 14698586323)) (node (lf 16175194349) (lf 8191327223218675843084) (lf 16175194349) (lf 16175194349))) (node (node (lf 85232590831888008332066826) (lf 9150422813661565763608) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 335897) (lf 8634031088580233429044) (lf 335897) (lf 335897)) (node (lf 136904298930391) (lf 1130484879725854732) (lf 136904298930391) (lf 136904298930391)) (node (lf 208915397509180) (lf 7010510433512864399392) (lf 208915397509180) (lf 208915397509180)))) (node (node (node (lf 1335443) (lf 3424565) (lf 999917871512141912) (lf 1335443)) (node (lf 1859747) (lf 8855256896282189807644) (lf 1859747) (lf 1859747)) (node (lf 125908377247941) (lf 9150639002936354357302) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181475939) (lf 1130500274902138922) (lf 7181475939) (lf 7181475939))) (node (node (lf 385035) (lf 3441003) (lf 385035) (lf 385035)) (node (lf 58827026571307) (lf 8486457129393218813992) (lf 58827026571307) (lf 58827026571307)) (node (lf 15906480331) (lf 119860995244116) (lf 15906480331) (lf 15906480331)) (node (lf 131407546245291) (lf 7010483398720960593928) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 117110136348821) (lf 6346382606463792283672) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695639569) (lf 9150539918246993887276) (lf 62125695639569) (lf 62125695639569)) (node (lf 12544308434414017740820) (lf 9150639026026098540640) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 111830139851395718072385586) (lf 1071941381091704854) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981886983818403986) (lf 8486466127796380549144) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 137451504222362) (lf 8634085131775761973300) (lf 137451504222362) (lf 137451504222362)) (node (lf 52232909905947) (lf 1130534357749841932) (lf 52232909905947) (lf 52232909905947)) (node (lf 3219847) (lf 8191327234213792120864) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 13221601413) (lf 13221601413)) (node (lf 12148121733) (lf 9150548916650155622428) (lf 12148121733) (lf 12148121733)) (node (lf 15503909063) (lf 8634058113476532584506) (lf 15503909063) (lf 15503909063)) (node (lf 1603345245998456900) (lf 1130522265537675312) (lf 1603345245998456900) (lf 1603345245998456900))) (node (node (lf 927837191354318982) (lf 3424633) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944578930204834) (lf 123156577386536) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1695947) (lf 128657088397396) (lf 1695947) (lf 1695947)) (node (lf 16175177933) (lf 8191327221019652587528) (lf 16175177933) (lf 16175177933))) (node (node (lf 1677910037) (lf 6641602569237720039448) (lf 1677910037) (lf 1677910037)) (node (lf 3959857203) (lf 8855473077860397006892) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 9150666050922397696102) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007269) (lf 855777391849848854) (lf 2007269) (lf 2007269))) (node (node (lf 88521223348365) (lf 8486529178191163850776) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732412989545260630046) (lf 8043618185729653817398) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101305051) (lf 137999849668630) (lf 15101305051) (lf 15101305051)) (node (lf 3260685) (lf 8191327237512327004198) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740061028098951421958) (lf 3473749) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 88859811120685952419553286) (lf 6641602578033813061672) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829174317131) (lf 136351925076026) (lf 58829174317131) (lf 58829174317131)) (node (lf 127008828350631) (lf 1130525565414785092) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1319057) (lf 1035911486239457304) (lf 1319057) (lf 1319057)) (node (lf 15906250925) (lf 7822230229749414133804) (lf 15906250925) (lf 15906250925)) (node (lf 1843405) (lf 8634103164865969160278) (lf 1843405) (lf 1843405)) (node (lf 132507192058063) (lf 720652908340887564) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 119307817394325) (lf 8486313005409049673752) (lf 119307817394325) (lf 119307817394325)) (node (lf 135802505322663) (lf 9150404814656219037748) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 137997836271624) (lf 1777753) (lf 1777753)) (node (lf 1117028512710705334) (lf 108858631045142) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6375858207) (lf 6862945485923151052828) (lf 6375858207) (lf 6375858207)) (node (lf 1441185969645944864) (lf 8855392018564662329398) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 123710025195735) (lf 1130511268944838682) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195163) (lf 8191210149419573297200) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548875) (lf 3195179) (lf 8781623061066245931070) (lf 548875)) (node (lf 123705863905425) (lf 8412526031313100505116) (lf 123705863905425) (lf 123705863905425)) (node (lf 11953940561512599404548) (lf 8855446061760190873654) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101321433) (lf 137999447556128) (lf 15101321433) (lf 15101321433))) (node (node (lf 95118293049477) (lf 3391845) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288670217) (lf 8486322021404397453352) (lf 3288670217) (lf 3288670217)) (node (lf 1053955576194228418) (lf 128656551526476) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 66528037642281) (lf 7969624018563054534664) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 117108257235091) (lf 14362001419) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226791) (lf 8486340038001930223660) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 128657491050586) (lf 14430134467) (lf 14430134467)) (node (lf 17248952497) (lf 855765297221779476) (lf 17248952497) (lf 17248952497))) (node (node (lf 102815008792731) (lf 8412634115505134338072) (lf 102815008792731) (lf 102815008792731)) (node (lf 11511308763640348606488) (lf 8265105214304626065460) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 15101272277) (lf 720652914447876108) (lf 15101272277) (lf 15101272277)) (node (lf 2105581) (lf 7010528447911373914144) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1089541) (lf 3359035) (lf 1089541) (lf 1089541)) (node (lf 11611218083) (lf 8264979100320919928860) (lf 11611218083) (lf 11611218083)) (node (lf 8412670172895966150788) (lf 136351656640566) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789635) (lf 1130512369530224682) (lf 15369789635) (lf 15369789635))) (node (node (lf 647215) (lf 3285391) (lf 647215) (lf 647215)) (node (lf 90068884478223274941366282) (lf 8043744278822639026216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832738501) (lf 9150593983432754987092) (lf 14832738501) (lf 14832738501)) (node (lf 131407411765419) (lf 6494001586253917896712) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7822230220957885309074) (lf 8855139800492854706200) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132503030849705) (lf 117659287601196) (lf 132503030849705) (lf 132503030849705)) (node (lf 117112149942421) (lf 136354475212896) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056439) (lf 855771894291628054) (lf 2056439) (lf 2056439))) (node (node (lf 18143888236557) (lf 8265123213309972791320) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094124061) (lf 8486529193584326639668) (lf 4094124061) (lf 4094124061)) (node (lf 12765696389844703002650) (lf 1130491477332590612) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3350935) (lf 8781650066171335786528) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3293511) (lf 73735) (lf 73735)) (node (lf 810742502202294404) (lf 9150593952646429409308) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 14564253893) (lf 123157785346106) (lf 14564253893) (lf 14564253893)) (node (lf 61029942616163) (lf 1071953476190060592) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 3288473613) (lf 3187075) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 125355600674856) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 8265123247394833252438) (lf 13893198023) (lf 13893198023)) (node (lf 15906480301) (lf 5903624713299868942348) (lf 15906480301) (lf 15906480301))) (node (node (lf 1677910025) (lf 7895981166252251250712) (lf 1677910025) (lf 1677910025)) (node (lf 11363716799950764785684) (lf 9150666019036560490540) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 52232641372183) (lf 131957099724906) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 909823886718533654) (lf 8121147495) (lf 8121147495))) (node (node (lf 990878240020267148) (lf 8634112137980363456536) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 105015844192430) (lf 9150422830154240180278) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101305045) (lf 138001863180310) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 792726999885283370) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11342651529) (lf 3408215) (lf 11342651529) (lf 11342651529)) (node (lf 100617059377319) (lf 8855211866882985787432) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829979639883) (lf 9150548943038434689100) (lf 58829979639883) (lf 58829979639883)) (node (lf 135805189808295) (lf 138001997692998) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812111379) (lf 1080962875676033076) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 8412526040109193527340) (lf 3288719399) (lf 3288719399)) (node (lf 15101173905) (lf 9150621006130030886998) (lf 15101173905) (lf 15101173905)) (node (lf 1080995317913796814) (lf 1071933684510277644) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 972865490711117960) (lf 6863008534118911098904) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 16510279846) (lf 7822338320538517733428) (lf 16510279846) (lf 16510279846)) (node (lf 66526963769431) (lf 1130496974085505032) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410315284696) (lf 118754235842582) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12819095707) (lf 6641602571436743295004) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 8265105215404137693238) (lf 5033746499) (lf 5033746499)) (node (lf 123710025162911) (lf 1130525562596212762) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391773) (lf 7969903263730184568880) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 1071964470836527172) (lf 77978150488493595035746308)) (node (lf 1008894837821472912) (lf 98966515908636) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117111747289283) (lf 8634103147273783115830) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321377) (lf 1130507971215212582) (lf 15101321377) (lf 15101321377))) (node (node (lf 918820095555379332) (lf 3539301) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 10920940892388331929608) (lf 100066832859176) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1679437) (lf 8265105231896812109908) (lf 1679437) (lf 1679437)) (node (lf 61030076801099) (lf 693629111150755848) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 86321931657349) (lf 15033491552) (lf 86321931657349) (lf 86321931657349)) (node (lf 1450033) (lf 102266124582956) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 8486529217773582450784) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974947) (lf 7969714097152671875092) (lf 974947) (lf 974947))) (node (node (lf 120409073885339) (lf 8265096191712208519192) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576050203) (lf 9150548929844295155764) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762026649) (lf 1130500272888872972) (lf 136903762026649) (lf 136903762026649)) (node (lf 1153058959936815324) (lf 792721502327144480) (lf 1153058959936815324) (lf 1153058959936815324)))) (node (node (node (lf 1409392645) (lf 3277119) (lf 1409392645) (lf 1409392645)) (node (lf 15369347235) (lf 9150422815860589019164) (lf 15369347235) (lf 15369347235)) (node (lf 12027736550504384708614) (lf 112162668904506) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15504007331) (lf 138000118644778) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433745) (lf 3441009) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 8855401018067335692328) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854107422429315212) (lf 9150611997831264501844) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 747672311913824264) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84022336846697872777953286) (lf 6715371531134182948888) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030800529) (lf 9150566939844758159404) (lf 132503030800529) (lf 132503030800529)) (node (lf 9003002018649834406084) (lf 9150639028225121796196) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056403) (lf 972865486348091414) (lf 2056403) (lf 2056403))) (node (node (lf 10478020867438799962132) (lf 9150566928849641881624) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4094074925) (lf 8855473082258443518004) (lf 4094074925) (lf 4094074925)) (node (lf 121510733373595) (lf 1130507970007253012) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211529) (lf 8781442903887011250214) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122439) (lf 3260747) (lf 1122439) (lf 1122439)) (node (lf 1026919682631024772) (lf 125354795368476) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 14564253833) (lf 8634112156672061128762) (lf 14564253833) (lf 14564253833)) (node (lf 65427989127207) (lf 1130514569895690302) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 9731940489) (lf 3416479) (lf 9731940489) (lf 9731940489)) (node (lf 1351112876580225036) (lf 8855491090059883266088) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 16040714439) (lf 119861129461846) (lf 16040714439) (lf 16040714439)) (node (lf 62129856929871) (lf 7010429357724455305228) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2214797333) (lf 9150359763266782461976) (lf 2214797333) (lf 2214797333)) (node (lf 4228309031) (lf 7822239241346715402292) (lf 4228309031) (lf 4228309031)) (node (lf 122609976631495) (lf 16845283350) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798647) (lf 882809985133166614) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214846487) (lf 9150638986443679940632) (lf 2214846487) (lf 2214846487)) (node (lf 860289795624386718) (lf 8412634131997808754742) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832803997) (lf 138003608223766) (lf 14832803997) (lf 14832803997)) (node (lf 3195157) (lf 855777394668585002) (lf 3195157) (lf 3195157)))) (node (node (node (lf 352267) (lf 3440987) (lf 352267) (lf 352267)) (node (lf 127005875364007) (lf 7896017203845363302440) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385855918090) (lf 119860458373196) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1108012517094375590) (lf 138002266128458) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14161191059) (lf 1035927978913873974) (lf 14161191059) (lf 14161191059)) (node (lf 4228243499) (lf 9150395803058917769260) (lf 4228243499) (lf 4228243499)) (node (lf 1974417) (lf 9150666042126304673878) (lf 1974417) (lf 1974417)) (node (lf 1080995317645164718) (lf 7010483400919983849484) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 972865490711117960) (lf 8264961083723387158552) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 450601) (lf 8486421107193269551156) (lf 450601) (lf 450601)) (node (lf 53332287332377) (lf 1130514566271811592) (lf 53332287332377) (lf 53332287332377)) (node (lf 140754200461528) (lf 7010483408616565243930) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 1318945) (lf 7822194192156302082076) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 9150548930943806783542) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926708973726) (lf 1130496975696117792) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178785) (lf 8781650074967428808752) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597573) (lf 3522861) (lf 999907975907491910) (lf 1597573)) (node (lf 3422871587) (lf 8264961085922410414108) (lf 3422871587) (lf 3422871587)) (node (lf 15369609413) (lf 8634112154473037873206) (lf 15369609413) (lf 15369609413)) (node (lf 17248821409) (lf 1130522264866586662) (lf 17248821409) (lf 17248821409))) (node (node (lf 253969) (lf 3309929) (lf 253969) (lf 253969)) (node (lf 11879653513) (lf 112161460944936) (lf 11879653513) (lf 11879653513)) (node (lf 1495237412451287052) (lf 9150548947436481200212) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13355992209000575549514) (lf 999873890375352328) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 117108257235077) (lf 15435874315) (lf 117108257235077) (lf 117108257235077)) (node (lf 62125695672361) (lf 7896161321232462676012) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972254741) (lf 8634112177562782056544) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007667) (lf 1071938082557460500) (lf 1007667) (lf 1007667))) (node (node (lf 120409073868947) (lf 9150539907251877609496) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 9150566944242804670516) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711884953) (lf 1130514566540247052) (lf 16711884953) (lf 16711884953)) (node (lf 141303889133792) (lf 8191210140623480274976) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 10000343173) (lf 10000343173)) (node (lf 15369347241) (lf 8412670146501176623132) (lf 15369347241) (lf 15369347241)) (node (lf 14430036163) (lf 8043744288718243676218) (lf 14430036163) (lf 14430036163)) (node (lf 1876069) (lf 1130512369932877872) (lf 1876069) (lf 1876069))) (node (node (lf 1695879) (lf 3424627) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 119858042454056) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731147) (lf 9150621005030519259220) (lf 7449731147) (lf 7449731147)) (node (lf 15906726117) (lf 792708308187611144) (lf 15906726117) (lf 15906726117))) (node (node (lf 84023517546408279781031942) (lf 8264898033328603856920) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1080961229026328720) (lf 8486529189186280128556) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9003002018649834291348) (lf 136354743648356) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 958565) (lf 891803990382395414) (lf 958565) (lf 958565))) (node (node (lf 88521223397525) (lf 8634085116382599184408) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228341815) (lf 128654940913716) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675162) (lf 1130534358286712852) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326217) (lf 855775195645329446) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79790579942186610048679940) (lf 3490125) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540153895) (lf 128653330300956) (lf 56628540153895) (lf 56628540153895)) (node (lf 1777801) (lf 9150639005135377612858) (lf 1777801) (lf 1777801)) (node (lf 61029808136231) (lf 1130525565012131902) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10805715081) (lf 3539325) (lf 10805715081) (lf 10805715081)) (node (lf 130304007577771) (lf 131952670539816) (lf 130304007577771) (lf 130304007577771)) (node (lf 16174932173) (lf 8855446079352376918102) (lf 16174932173) (lf 16174932173)) (node (lf 13503521126143398363182) (lf 7969660049559096819724) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 48930482233353) (lf 7896017195049270280216) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638307680279) (lf 8412535051706494795828) (lf 34638307680279) (lf 34638307680279)) (node (lf 1108007568621101266) (lf 138003608412254) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16712130743) (lf 104460584468502) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228112411) (lf 136349643374616) (lf 4228112411) (lf 4228112411)) (node (lf 4228259873) (lf 7896161326730020814902) (lf 4228259873) (lf 4228259873)) (node (lf 53332690034775) (lf 1130494776270176282) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 8781650071668893925418) (lf 3277079) (lf 3277079)))) (node (node (node (lf 24740957921293) (lf 3277151) (lf 24740957921293) (lf 24740957921293)) (node (lf 8486322024707295297670) (lf 8855247895680004816936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 8855464088253328293964) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500755045) (lf 1130534362850115672) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 29139004497941) (lf 1053944576446644282) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 8633895976193365557292) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 9150593986731289870426) (lf 5839167571) (lf 5839167571)) (node (lf 202317723713640) (lf 8781442889593360089100) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 50031738724379) (lf 8855256894083166552088) (lf 50031738724379) (lf 50031738724379)) (node (lf 434217) (lf 7896161325630509187124) (lf 434217) (lf 434217)) (node (lf 14564384981) (lf 1130534357481406472) (lf 14564384981) (lf 14564384981)) (node (lf 1007675) (lf 7969849208440028119066) (lf 1007675) (lf 1007675))) (node (node (lf 6509830169) (lf 8633850931400998748188) (lf 6509830169) (lf 6509830169)) (node (lf 14161600707) (lf 8486484158687564480566) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 1130507970812559392) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 7969885257028256448574) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548869) (lf 3326247) (lf 8191264200311683235902) (lf 548869)) (node (lf 88521223381137) (lf 6862999529118679597084) (lf 88521223381137) (lf 88521223381137)) (node (lf 1613893) (lf 8412724203990356328502) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315872) (lf 999887086461632544) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 81000834017453136398098442) (lf 3490145) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 2751782921) (lf 7896026211044618059816) (lf 2751782921) (lf 2751782921)) (node (lf 129207314800843) (lf 9150621000632472748108) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642341) (lf 134706147213416) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 83418980840614172431630340) (lf 1035945571099918422) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11745452199) (lf 7822257251347178405932) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 9150621008329054142554) (lf 14295916739) (lf 14295916739)) (node (lf 17248952559) (lf 972854492306014220) (lf 17248952559) (lf 17248952559))) (node (node (lf 85232590957989897477251082) (lf 102264782405656) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 991273) (lf 8855392017465150701620) (lf 991273) (lf 991273)) (node (lf 123709622509721) (lf 137998104707084) (lf 123709622509721) (lf 123709622509721)) (node (lf 2105595) (lf 7969741125347505913888) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597587) (lf 3506485) (lf 8781650096957661364312) (lf 1597587)) (node (lf 11476983971) (lf 9150404801462079504412) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 128655075131446) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181492323) (lf 855777395541000234) (lf 7181492323) (lf 7181492323))) (node (node (lf 647179) (lf 3457387) (lf 647179) (lf 647179)) (node (lf 58827831877675) (lf 8855392010868080934952) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758980237) (lf 8412724220483030745172) (lf 13758980237) (lf 13758980237)) (node (lf 130307900334251) (lf 7969714090555602108424) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 117110136283269) (lf 6715317487938654404632) (lf 117110136283269) (lf 117110136283269)) (node (lf 91882494582086001678942224) (lf 116559775957036) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12544308436063486509076) (lf 128657893703776) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023669) (lf 747685501624123414) (lf 2023669) (lf 2023669))) (node (node (lf 981886983952621714) (lf 8855401009271242670104) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 499771) (lf 8855446060660679245876) (lf 499771) (lf 499771)) (node (lf 52232909840411) (lf 137998641578004) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 972865487422292000) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1220741) (lf 3211591) (lf 1220741) (lf 1220741)) (node (lf 15369412781) (lf 117658213859356) (lf 15369412781) (lf 15369412781)) (node (lf 127008023044291) (lf 9150566947541339553850) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676933) (lf 1130525564072607792) (lf 15906676933) (lf 15906676933))) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (node (lf 1053944579064422562) (lf 8486529186987256873000) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1695943) (lf 9150666041026793046100) (lf 1695943) (lf 1695943)) (node (lf 16175177901) (lf 972852293282758664) (lf 16175177901) (lf 16175177901))) (node (node (lf 18143619768329) (lf 6715389545532692463640) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959873587) (lf 9150620983040286703660) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470535) (lf 131956831289446) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007253) (lf 855780690384781334) (lf 2007253) (lf 2007253))) (node (node (lf 121506840682645) (lf 8855464059666025971736) (lf 121506840682645) (lf 121506840682645)) (node (lf 105015911309487) (lf 8486340043499488362550) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853205) (lf 138000118136854) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 972868785957175334) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92919001391241) (lf 3490133) (lf 92919001391241) (lf 92919001391241)) (node (lf 88859811120685952352403462) (lf 6715389554328785485864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50032947060803) (lf 8855392030659290234956) (lf 50032947060803) (lf 50032947060803)) (node (lf 135805726941383) (lf 1130534361507938372) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1450129) (lf 10201653272) (lf 1450129) (lf 1450129)) (node (lf 1062946280693907596) (lf 7896017206044386557996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1974477) (lf 9150611998930776129622) (lf 1974477) (lf 1974477)) (node (lf 132507192058031) (lf 792710503452557324) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 119307280490633) (lf 8855247886883911794712) (lf 119307280490633) (lf 119307280490633)) (node (lf 12752183462) (lf 100067638165556) (lf 12752183462) (lf 12752183462)) (node (lf 53332287348821) (lf 1130488177992351752) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 1071965570347876374) (lf 2039929) (lf 2039929))) (node (node (lf 10805829787) (lf 8633832917002489233436) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 9150539923744552026166) (lf 1597507) (lf 1597507)) (node (lf 123710025195727) (lf 1130512368456482842) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244315) (lf 855780693203468336) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286739) (lf 3244331) (lf 999903577860980798) (lf 286739)) (node (lf 725166411895472272) (lf 8486313007608072929308) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 13758931139) (lf 9150593966940080570422) (lf 13758931139) (lf 13758931139)) (node (lf 141302345490649) (lf 1130534359092019232) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 112710479093893) (lf 3424613) (lf 112710479093893) (lf 112710479093893)) (node (lf 7046832169) (lf 8633895973994342301736) (lf 7046832169) (lf 7046832169)) (node (lf 1053962173398221003) (lf 9150666036628746534988) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 13282196222757368004648) (lf 666607513118081032) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 99516339626131) (lf 1053962166686400519) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 8633913990591875072044) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 9150666044325327929434) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837104) (lf 999880487445118996) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 120407194837147) (lf 9150503878454858579992) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 8486466143189543338036) (lf 1531963) (lf 1531963)) (node (lf 123709622493337) (lf 1130491476795719692) (lf 123709622493337) (lf 123709622493337)) (node (lf 2105565) (lf 7010555469509138186272) (lf 2105565) (lf 2105565)))) (node (node (node (lf 872488965) (lf 3506491) (lf 872488965) (lf 872488965)) (node (lf 12148088995) (lf 8412553052910864777244) (lf 12148088995) (lf 12148088995)) (node (lf 1630279) (lf 8043699252721969889338) (lf 1630279) (lf 1630279)) (node (lf 15369789603) (lf 1130514568553513002) (lf 15369789603) (lf 15369789603))) (node (node (lf 81605370723245044590002182) (lf 3309935) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267570048622602) (lf 8265105207707556298792) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15906480325) (lf 123159530176596) (lf 15906480325) (lf 15906480325)) (node (lf 129207851638955) (lf 7305658325498614562824) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7822230220957683957892) (lf 9150287705672744402968) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318390276241) (lf 8265123224305089069100) (lf 97318390276241) (lf 97318390276241)) (node (lf 121510599237781) (lf 8855473108646722584676) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023651) (lf 882793492458504214) (lf 2023651) (lf 2023651))) (node (node (lf 33537319477275) (lf 8412697165899917639704) (lf 33537319477275) (lf 33537319477275)) (node (lf 499765) (lf 8634103146174271488052) (lf 499765) (lf 499765)) (node (lf 12765696388194831515674) (lf 1130494775867523092) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3482023) (lf 1071944679627227168) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 3342663) (lf 188423) (lf 188423)) (node (lf 1026919682631073954) (lf 123155772080156) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 13356277897) (lf 8634103149472806371386) (lf 13356277897) (lf 13356277897)) (node (lf 57731273482279) (lf 1130534360165761072) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 2214731785) (lf 3219847) (lf 2214731785) (lf 2214731785)) (node (lf 33538393350157) (lf 8855473075661373751336) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966972619) (lf 8412697199984778100822) (lf 14966972619) (lf 14966972619)) (node (lf 8855504637150434525356) (lf 6124985642184786214924) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 48929945346057) (lf 8264916047727113371672) (lf 48929945346057) (lf 48929945346057)) (node (lf 16376045716) (lf 131952938975276) (lf 16376045716) (lf 16376045716)) (node (lf 65427317907479) (lf 136355146301546) (lf 65427317907479) (lf 65427317907479)) (node (lf 8121147479) (lf 999895880608120854) (lf 8121147479) (lf 8121147479))) (node (node (lf 990879889489035404) (lf 8855473066865280729112) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 105015844192414) (lf 102266795671606) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101305037) (lf 138001997414422) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 7231979454286396899370) (lf 3260687) (lf 3260687)))) (node (node (node (lf 6198790635083801870468) (lf 3424599) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 9150359772062875484200) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829979607107) (lf 117661435084876) (lf 58829979607107) (lf 58829979607107)) (node (lf 1108016365720846534) (lf 1130534361642156102) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1812127763) (lf 12080701492) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 8486313016404165951532) (lf 4228259887) (lf 4228259887)) (node (lf 16174915729) (lf 126458199326806) (lf 16174915729) (lf 16174915729)) (node (lf 1080995317913796782) (lf 6272586616372495335436) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118757994471572) (lf 7527091320773662916632) (lf 118757994471572) (lf 118757994471572)) (node (lf 135252682399910) (lf 7896125296833490157620) (lf 135252682399910) (lf 135252682399910)) (node (lf 53332287348761) (lf 1130500272620437512) (lf 53332287348761) (lf 53332287348761)) (node (lf 140754200477940) (lf 1071975465952673814) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14966579355) (lf 6715389547731715719196) (lf 14966579355) (lf 14966579355)) (node (lf 5570617411) (lf 8412679167994082541622) (lf 5570617411) (lf 5570617411)) (node (lf 122610245099679) (lf 137999044902938) (lf 122610245099679) (lf 122610245099679)) (node (lf 3440925) (lf 8191327243009885143088) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3375405) (lf 8191327255104513048646) (lf 1106053)) (node (lf 1008894837687255184) (lf 6863008536317934354460) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 125907840311491) (lf 8855464076158700388406) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101304993) (lf 1130511269750145062) (lf 15101304993) (lf 15101304993))) (node (node (lf 918828891648401540) (lf 3359079) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879653543) (lf 8633913988392851816488) (lf 11879653543) (lf 11879653543)) (node (lf 42336231399437) (lf 8412679184486756958292) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076801067) (lf 720650709317632008) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 99516339658901) (lf 15301927012) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719401) (lf 8265060173910305767468) (lf 3288719401) (lf 3288719401)) (node (lf 1744981) (lf 8634103170363527299168) (lf 1744981) (lf 1744981)) (node (lf 974931) (lf 8191075026037589147668) (lf 974931) (lf 974931))) (node (node (lf 102815008776339) (lf 8412670144302153367576) (lf 102815008776339) (lf 102815008776339)) (node (lf 32439015923739) (lf 117659824472116) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711950553) (lf 855760903269236748) (lf 16711950553) (lf 16711950553)) (node (lf 17249018097) (lf 8781442900588476366880) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630618117) (lf 3309887) (lf 4630618117) (lf 4630618117)) (node (lf 15369412771) (lf 102265050841116) (lf 15369412771) (lf 15369412771)) (node (lf 12027736550504854511622) (lf 8412670162993851039802) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15772442819) (lf 1071950177655177258) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695889) (lf 3457393) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 9150548923247225389096) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 125358553464916) (lf 1695823) (lf 1695823)) (node (lf 9224435015574619766954) (lf 8781397851398063046664) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 84023517438318590189256710) (lf 6862945483724127797272) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 797232803100295312) (lf 119858310889516) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9003002018649834406036) (lf 128658162139236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1859795) (lf 999887084514967574) (lf 1859795) (lf 1859795))) (node (node (lf 10478020867438799962124) (lf 119856968712216) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094074909) (lf 9150620987438333214772) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066907) (lf 1130512368053829652) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 7305766428382346068006) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1368199) (lf 3342667) (lf 1368199) (lf 1368199)) (node (lf 1026919682631073924) (lf 9150620974244193681436) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 1777861) (lf 9150620990736868098106) (lf 1777861) (lf 1777861)) (node (lf 57731273252903) (lf 972881980969123902) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10805715085) (lf 3441021) (lf 10805715085) (lf 10805715085)) (node (lf 1351112876781576204) (lf 9150638995239772962856) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 16040845519) (lf 8412724221582542372950) (lf 16040845519) (lf 16040845519)) (node (lf 62129856929839) (lf 7231790286609372577804) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1677893641) (lf 94568200896536) (lf 1677893641) (lf 1677893641)) (node (lf 4228309015) (lf 7896026217641687826484) (lf 4228309015) (lf 4228309015)) (node (lf 135804653068487) (lf 137999045009434) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986667575) (lf 891817184522125334) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228128799) (lf 128653061865496) (lf 4228128799) (lf 4228128799)) (node (lf 4228358193) (lf 8486421108292781178934) (lf 4228358193) (lf 4228358193)) (node (lf 14832738461) (lf 16845176854) (lf 14832738461) (lf 14832738461)) (node (lf 3162391) (lf 8781505956480817807402) (lf 3162391) (lf 3162391)))) (node (node (node (lf 614411) (lf 3473755) (lf 614411) (lf 614411)) (node (lf 6715398561535624495238) (lf 8264952085320225423400) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233317385788735498) (lf 8855446073854818779212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108016365720617126) (lf 1130534361910591562) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14161240211) (lf 12214255623) (lf 14161240211) (lf 14161240211)) (node (lf 7449468971) (lf 98967589650476) (lf 7449468971) (lf 7449468971)) (node (lf 16175079569) (lf 131955757547606) (lf 16175079569) (lf 16175079569)) (node (lf 1076488969238724782) (lf 7969714092754625363980) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1269787) (lf 8412535036313332006936) (lf 1269787) (lf 1269787)) (node (lf 450585) (lf 8633995059783214399540) (lf 450585) (lf 450585)) (node (lf 66526426865689) (lf 1130522262853320712) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056315) (lf 7969714100451206758426) (lf 2056315) (lf 2056315))) (node (node (lf 2214830105) (lf 7895981168451274506268) (lf 2214830105) (lf 2214830105)) (node (lf 14161584323) (lf 117659958689846) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708908190) (lf 1130500274231050272) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211553) (lf 1071953475720249392) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 8781650087062056714310) (lf 1204359)) (node (lf 6644097059) (lf 8412535038512355262492) (lf 6644097059) (lf 6644097059)) (node (lf 15369674949) (lf 8855473083357955145782) (lf 15369674949) (lf 15369674949)) (node (lf 9445746397716005191840) (lf 1130525563401519142) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 385041) (lf 3342697) (lf 385041) (lf 385041)) (node (lf 96768366002312) (lf 7896161319033439420456) (lf 96768366002312) (lf 96768366002312)) (node (lf 182524098150412) (lf 117661971955796) (lf 182524098150412) (lf 182524098150412)) (node (lf 13355992209000575549482) (lf 74773770190856) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 117110136316053) (lf 15704580202) (lf 117110136316053) (lf 117110136316053)) (node (lf 7583703085) (lf 8265096202707324796972) (lf 7583703085) (lf 7583703085)) (node (lf 12544308436063486623812) (lf 9150621011627589025888) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 811091) (lf 720660604922314774) (lf 811091) (lf 811091))) (node (node (lf 837756402579759250) (lf 116558433779736) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 137451705688234) (lf 119858847760436) (lf 137451705688234) (lf 137451705688234)) (node (lf 9150593986187843240088) (lf 1130525561656688652) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3162371) (lf 855771897110446112) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122437) (lf 3522881) (lf 1122437) (lf 1122437)) (node (lf 12148088965) (lf 8634031075386093895708) (lf 12148088965) (lf 12148088965)) (node (lf 15503777987) (lf 9150548933142830039098) (lf 15503777987) (lf 15503777987)) (node (lf 13134604255219359170628) (lf 1130514568956166192) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 1433759) (lf 3506547) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 8412724196293774934056) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6375989319) (lf 126458065109076) (lf 6375989319) (lf 6375989319)) (node (lf 15906726093) (lf 7969849198544423469064) (lf 15906726093) (lf 15906726093))) (node (node (lf 1253401) (lf 8412471985918548705304) (lf 1253401) (lf 1253401)) (node (lf 1080961229026295952) (lf 8855464070661142249516) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1761367) (lf 8855491124144743727206) (lf 1761367) (lf 1761367)) (node (lf 958549) (lf 972868784883023894) (lf 958549) (lf 958549))) (node (node (lf 88521223397517) (lf 8855446045267516456984) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228341807) (lf 9150666023434607001652) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029609626) (lf 137999044263958) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178765) (lf 8781505954281794551846) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9739988966106397196292) (lf 3375445) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88858040197222780681601030) (lf 9150666010240467468316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118760544960648) (lf 128655343566906) (lf 118760544960648) (lf 118760544960648)) (node (lf 108203214782563847118798918) (lf 138001460822078) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11879456905) (lf 3383707) (lf 11879456905) (lf 11879456905)) (node (lf 11611234445) (lf 136350717116456) (lf 11611234445) (lf 11611234445)) (node (lf 1843407) (lf 9150593984532266614870) (lf 1843407) (lf 1843407)) (node (lf 132507192090855) (lf 8191020978444014092300) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5972959257) (lf 8043591147639215128600) (lf 5972959257) (lf 5972959257)) (node (lf 34638307581975) (lf 8486322028001467220020) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270019068102) (lf 138004682154094) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16577781975) (lf 909835981346619414) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375596059) (lf 6346436651858344083484) (lf 6375596059) (lf 6375596059)) (node (lf 499761) (lf 8265096208204882935862) (lf 499761) (lf 499761)) (node (lf 52232909938767) (lf 1130496975293464602) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293463) (lf 1071950177185366058) (lf 3293463) (lf 3293463)))) (node (node (node (lf 42334217805837) (lf 3318163) (lf 42334217805837) (lf 42334217805837)) (node (lf 1384489) (lf 9150395800859894513704) (lf 1384489) (lf 1384489)) (node (lf 129206375243971) (lf 9150611993433217990732) (lf 129206375243971) (lf 129206375243971)) (node (lf 57731273498665) (lf 122054045925470) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 46731190542357) (lf 12483354682) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 8855256905078282829868) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 123159932829786) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792662138928) (lf 7969849200743446724620) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 50031738740763) (lf 9150404799263056248856) (lf 50031738740763) (lf 50031738740763)) (node (lf 434201) (lf 8265096207105371308084) (lf 434201) (lf 434201)) (node (lf 136903762043093) (lf 666609718516678668) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056427) (lf 8191210137324945391642) (lf 2056427) (lf 2056427))) (node (node (lf 87046200935750735069642768) (lf 8855211860285916020764) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235342531) (lf 8634058111277509328950) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018337) (lf 1130511269347491872) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211559) (lf 8191246185913173721150) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p43532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa341478d7aa2871e24399872900de10fc22a844f005605bc324810b04a5450689987330e5a37dc6f08e251b92391c17b804f01de052426181350fb61e9c3e680af019e35bc229866ea27f1534668513d851a359a89dd1391bda078c6df513983b6077c6ea5137800e10ca89ac6991ba144ce03980751bbd44c646687d6a21f013c88750e580ba02bc599d0e50f651e9617b80750f021dfc25e869916660ab440687a50f9602bc0698ddb0b4e3822897c78301660f42896c7830efe089c163512b8c9610e2894c783224f07b41e8512586120f42890c1e906da0f5288ec2ed00a21e0c05787cd0f4e0f34400835104bd43d61a883cc828343d40f48140a1ff1e0c87f5103a2061ff20a0c1411c1d445e3c19114a21b076c09a50f5879e1e0c39690f4a1df06fc88942a3888619ba0a0c14105460b8c87750eb919a1ff2154c05500dd05066d282a321fa446c70780cb060601c43c591211c72445c89280b903e207b47428dd91be2072c0d682a9027e051c0a0911c855303bc02790df21d61dfc88680af05e6388c14b827706a204d43ec87a50fca060c1548a5ca24b0a8c88c90fca23b36f46be8047210d445e15190fd0606445c6d282a321fa446c7078025221637c40d691211c72088471182f300a200a406590eb00e21e043bf80c103e2124c7428dd91cee437c07785a72239448e46787e4a2430a8c16c90fd8f121e0c3bf82e706121fa2867c0b3219d1fa611182c6854743b471c90fd0546446c72782cd1b4a035c8768e390546446c72790fd059a36940218093037e37c40d490fd21da38e4151911b1c9e0b346d280430126025c3c087e9094e39dc2d390651d09447e46688448fd3393c1668da50fd2129c73b511d830a02bc3f288cf0f951fa672782cd1b4a07146de80ed00ea12543c0906509623a1473390df03be1fa288dc1e922331e0c42ac30307a10a8e87e90ed1c7201d470790eb223202cc0f881ed1d0a37646f890df0292438c07782a30196033c6d28d7d0076025c24a84a7096239dc73385a70fd30fac0c284710fd222b442a42a3809e01d43c1877f221a02bc15182a518bd4436077804f221943e687c87d0a233383c1f191170606393a88bc78307a1445618683d0a2271e0c3c081a2a1b71cb402b836d21b544463d087b300b9443e07780af221b1f243e587cd0f421e943d387f50fca1f6c0ff81850bba04da885c1ed219544263ee88ad1005441e09a805d220b1f5c881c8cd0f65440646787d4a1fb43f43c08b36a1fb1e0c87e83d1061a43fe86483cca1fb1e043bf87350e5a07c40f68e851bb237c42d38e77210a39bc2b1854d165943ee253848ea1f3097c87bc7ab100943d61e890f3861a0db2451c8d5114543c640280af0f561f42877c3e31c9d43b63c1877f04af0c24161424f849e006c12b50eb83aa3762874c21b04bd439e057881f21cb23343e450e3835206ac0d68dbd1b4a43860208092a1bf1e043bf84bf0976437673790851ced436e3c180b901760f5286cc057061a435e1108276a1ab1e1c39687290edd434e02b830d21a3088413c48b78dfe1ebe3d788b6a19f02d41e850cd8f161cd4394841f0a69432e3c18781034d4326396836c879f1e0c1e6c3cf017e0f32863c7830efe0c4437b80c107a143163a3841b0ba614d2114c2290e71430e3a185910ed91ec63d888caa18301b414f50bf83f2180a85ec17d036942ee08b90ab8e920d3a853c1f121560f423b9c7430b121dca302c7850c0a429c46950b98eba426a85bc75d216542d63a187970ed942ce3a18772a163010c12850ad8e86140c2bf90aca15f045c85450ad824a14da855c0c30bf142a63a1834ea14f235444150a58e8e140c2c085d5023214da851c747023e0d3a45ec8bd0e4942863f78863918e218a84fc7430eb21dba84ec85f10e3237c438509b8e861db2435c8df10d50e863c183a0904b231c4125099804a009c31d408b8bae022c10581caa12f1d5c2b781330aa1425618482bea1270c1c16050918e8a19243c98534a11f088c1d2508d87420e94111908b86120b02844c55501f1421e02a80df053a01ba2b0c3fb0ac1421626683fb09251dd63cc8774874b1e0c1d25083816602dc2fb5081909641fe45687dca0fb02f4015507b8e7a191483cc785111e231c46b5077844a1ce283ac75b0be141ce26b80c4a0e303d428a506f83d617ca836c7590ee5085e05880b90425084610b80b3042141ae2cb8774a0d31d0c3ba5067817e084a831c77f0f06317a30ec10b046600aa30bc3050de91586266848a8ab71584398855a8c27187430b87948c17184c30587948beb0fd483145f18bea03042f8506583d6185426485f6a0c71284262848aa0c3092c11b802aa0bf175c3ca505d8ef611ac82dc5ab0f0a21c482cc8df11a1415e11382bea0ab230c446c8d51119414e3bd905185a2413e3c2881b117223622e7c5cf0f2941363bd846b0b5d412e3958121069d412607a80f70391411e26f84f30189411607b81a0a0871cdc39886750cde0c3c13b4caba08632ac2b48cdca08715b42b98c9aa0830e9c1d98a32a07f0ec44ff503d8a0e142401546d78b26259a36ac6d50dae02ba81dc31f0e0540e63be8347077a0e9c1cc5037844e0c1c13e50358ef6177428085aaa0670de41c38a890ada2a1a818c379205f0e1c548502d863e0b423b5c73b0ed5) (q (ReplayFast.packedGroup 6 0x1dfc1e78ad890c3235443043cf879e431c864912923ce2bf48f6cdfd07c638ea57ed1e71b96013c71d87810efe1e0c0f381a7034643bc012802701e606a46cc8db500e2033401a80810f82233c3e58afd058e030c174830b0926398472a84bd015e41940f18e5c95fb1ca439687890efe0b9c1b5834f15fa0dc457851eb858e38a28f3c72d23bf0dac8cbd19720c544a68638de121920f646f150c9a18e44a48648de0a18f0f3c8638783079a1cb414b836ca32f0ef48cb50c78efe431c1988b4aa18f1cb41b590630efe431c1de8c26a18f1cb41b587290f0e1dfc6e590c715fa08f43b78e5f182a30943438c22a18f0d6414b8e14879f0f3c83147d5a3da378a1e7c77f079e309c3ea872d06da0a5c86347d5a3ce0f3e8f583cf0faa0d448ef91f786b2372a8f9ce55097a39828f2c77f0f0647ca3eac35123be372c02782c90efe1e0c70a829904420a5c6b882c51c76478c0a68e2901a20b3402e8d990f6a47844678db50faa03ac1b891e4a3bf1e0c8ef91f583da0f521e7d1eb1bc60d441e751f3858a0b0c01280bf219547c607981a6a3df00cc03051ed87b237828f5c3bd0776479a8f4c1e721dd479e396877f06d6309a8f2c7810f0647846da81050352068c0d280b30032024a8f0c7810f0647828f1c7810f0600bc0188d991b6a478607981c1034944a689491df86220c0c8b251dd86220f428edc147028636b48778d84a3b312c404b51d78faa233c3da51d1a192474453851d59bbe1a646f451d1862a47443d28281051e38828e8c783062247441e851d38f0241928e8d0c903d229c414783e31c1946f61478e80a1931e0c1e691bd2191473e399872d0efe473633a86f6a397132c06251c985d60bb470851c789ae17da8dec315218f45943c183cd04e2431a6b9c04f238e0bac8738d73237a35e28e3c04f1ada46f60a380649ae712fc25d8d73237a39a28e2c03d2381469625f84bb234945de06a9176a1c302cc87051c3a38647146c281ab1b1147160d981ad1b51470e6d68ddb0362363a8e0c05501c201ba8cdd19b1b7e074c6e151bf8c1a157a8dec7810efe42148cf8dcf005e051c02e51bb8f021dfc71790851c59447610d911ca3731e043bf848f233e12540178082a36f086c32e8266a36b014487482650cba38b28d9c8c1100146c66e38db11ada46be0a18134a35b03440668d60a35723043db51a98f021dfc6ba90851ae5465602882832329469e3c0877f097a13048d2ce1b210a38628d1c04f015e453409e51a18f0214fc2a685fb1c3d20b646f882c983b0d6460e519f8f021dfc842848f094e366a69fc6511a7d467606980d11ad1466e0ea81db1bb520864068821064d46662a18cd0a32f1dfc613519580620172890c7830e5a44828c9ce1b0cba39a28c8c8cf0f81439e8738326a31f43ec6c8518d8cba194c736518b8f021dfc6ee8de90cba42146f351899c3241663288e2091771c943c290591175461e06d91858086024a8c1c07500a2086c8b382ad0ffe4606467880ca2ff114c6ba514ba29620028bec05122cd45ee0e981ad015e020c8bcc7c9119a1efa8bbc03b012544de3c18c58a1f7131487d47ad897a130473447ab909e02bc3d687d28f431ff440287a10f561ecc42691368f4f1e9c8bac7cd015d45ce05787c90f9a1e843d387b3109244de89b8060a2e302bc21987cd22df2304424516d85be0b0a8b5c80510fe21328b4c219058d459e10d8260a1f71e043bf90faa2cb1e9487f516187da153421c51598ca6392a8a8c65d0865453e01282c6a28f0c241635141a1de37da896c7810efe12f426091179c7e421471e4ad5a0ca37da3d2c783061a45640a0911722822b54186878322aa43f41868783079a0f441a881f103da1e948968d948f4b0bdc03a827f22c20b340669151228e130c02780af0f921f343d087a7103e1f6c19387a50df6453a8aed0851cd5445e56a90fd21da05046c9915d222d45660e883d0a2832b5487e90ed061a05043c191411b26455488b51538fb604d2885c0e901de442c6ef51179c4a033403882f1061a1e0c6fa83d103a207c40f68dc71c66445c6ef514182822b5487e830d00ae1e0c03a82f722b245741e683d106a202cc0e881f103da45848a884c3019a0b348a3804f05ee01d405787cd0f4e1f6c8a081350f4a03bc6f65141827e05140a48dad2282454a3d2c04f0f021dfc09a813b001e03bc2a687a522c7379c8428de8a2c3363c6c38d9f1b12034c02781490986457e0779144a2bb0c343c19154a2b7017400181349043233c410515982822b5418687831b2a44b48aac1e907a1450601e806ea25f1314062512d85ee01d418687831bee0f4406581d103e207b46e48e471bc2445e0a484c3035a443a56ac30d225a05043c1912f222e07440f881ed03d20f341a88ad5053245046e183e31b9145068a084c32266013c8aa8df71bc238946b7814901de0bdc0679144a2af45340575155a2660bc41f19153809e376c6b480ef01a205348a2d145015d450e46087daa28345447234ad5a28644b4110805704f22b548a0515187c6382256ac7870f121e043bf87330e5a1c3c337908507c637d47068e030df61a6456a514f9bae0524706514d8fb6452e46087cca28744b4110804300ae09fc13c9143228145261f18ddaa28f0f8c6e151458f9e41fc09a514384fe1ccc396866f2286) (ReplayFast.packedGroup 6 0x49661ab8e54a4af03043c0877f24ab139c24751e786a245a40f6804d23ce0d5c895c0c1017e02e43c0877f1caa42142498e5300520f9c2a6912b04f9494e2a68c40a3cf45248b48177079e07b48f3869924a30d5c71451e786a245a40f6804d23ce192c8b092430cd60d5c729524386ae39828f3c0bf0172088413e516983da372c0f387c787b6370a234c64b04f1096e05980bf0dba1be419f40a582ee0f3c0f381ef03da074405f804d0f021cb43c1825906de029412d8dc31b96375406782f90f6a1f1c92191e7015e361c3e487cb005e233446787bf0f4648e46e3821b08d206940d48081054e2f3a3e3c1ed04b6372c0f38dc307ba372212dc1e700b6096c3e38da9819e46746fb47c784b602940f6872d04b20dbc0bb83cf03ce07bc0e880c1017e01343e382831c8e37dc91d923d115a1fec92747c7814a079c0f781d1018201343c0878324a20be436a8da9028e36b470491e101e6363c0d280710352441c402887f0f8d441e05f877f0f0643a412f91691be91b56026915b10fe201412f800f000a441a12dc0a503ce07bc0e880bf009a1dfc3c1825b24a20be492986d51c12051c8ad887f100a43a412f91691c65456e02687bb0fbe456a929c25b24a20be405281e703a202fc02680cf0192363c8f092311b5a37d40a180eb21d2442409a46d584b6494417c80a503a2030405f804d0efe1b5445687cf1006097c132800b0c9602bc37b88fb8986437a36ac25b24a20be405281ed0e5a09641b78177079e079c0e880c1017e01343bf92530ff62a5447d925506621bcc6158e0f0da61b548a5d14b04c949563c18bcf23ca2c0c1538df4a4a702940f6872d04b20dbc9275251814a07b4396825906de079c0f7804d0f02478c6fe8e5d019e051c02e87b9115a1fec602425b817e079c145825b014a07b4396825906de05dc1e781ef03a20304026924b247a22b492781e703de38343fd8e80a49f1e04602524d9c06421470047fb8ff61f740e8804d0f021e0c0a38135027603a42ee81a5035207fa925d2391c6949263e79247915a20d2922d2391be9096e0678e0c814b07b412d835f014a0a2c72f425b83ce07b46e18dcb04b60f7491f425b83de37543da81ed1b960be40f38dc3019e05dc1e781d1018202fc02687810efe1e0c92180af0f9223343df91e71b0e00bc12d8da91b4e03cc0d281a90106020424a82c9091e47946e88dc70d3247f46ec425ba3ce361c01781ef1baa1ed40f68dcb05f2079c6e180cf03a2013405f9243015e1f2c46787a30f9223343d987bf02ee0f3c05987810f06017413f825b08d206940d4808105920cda234c1e71b8603043c0877f004e03a40798493002a369c6e884690366020a8f3c1ef1baa1ed40f68dcb05f2079c6e180cf03a2013405f9243015e1f2446687b323c2369c018815300ba09fc8f39184a48701d40388dc72462361a3dac7810efe12ec25f8dd1210a373a052c1e703da02fc02687810efe1e0c1af91e31bfa033c0a3805d0f661ed446688cf0f921f5c3e09241014a0bb41798e3b1c52479491882c705923664012808103520692920c1ed03ce37f40a380cf03de39740e8804d0f021dfc9208db501d604dc2a68e53210a395403b84bb015d49060f681e71bfa033c0f78e5d03a2030402687810f0647840798d99034a01c40d480af097612fc8dc8e54a47f38ec1af8dc8a47b0bcc10d80750efe1f3c40180af04ce192c36c86f721be3a12409c87f102548ee3bf87830fd2389291bd2371be148e611191daa46f0e5471c5235892638fa919c7d3086e213e41c884ea4631dfc3c182db058545e68bc80aea3af1f2c05741058062013406781ab00be475c08251e9819e03246f991e91b2148be71283951c7548b62099060a3b71dfc3c191da9b53050c6d44e05a4023812915c047245308841265227872a060a911c04d0192488a912c0b3066d488e040805f23561f0a910c0ef0269487e1ca82aaa43b14042ee85aca437177468d521980ae47ea372c1ed10a90a8e37287330e5a0a8a907c78b0f021e0c1808337016603640d190cb01e6073a0acc159029e369a906c301066d476e17f82c6a2931dfc3c1920a8f8f1f443e380af097612fc8dc8e02a27b1e043c181a30f16432c07981cf00f2476c6d38da982a6370a1e7c3cf21921cb43c1836b06da07b488a4cdb8aca187a1e7c3cf19b6378489e9149241a36a41e7827f2389452666d8de1241a36a41e7914902c644f28a4ccdb2292378266dd20d1b5243241e7827f0e5a483c02a803d01be01bc0b38cdb06d547e63c5872d0f0e1dfc39a91f8a41f483c6b352178fba22b44258436a42b21242194cdb9bd61e2c39687870efe1e0c39a911b0606376c1e881f11b7e37b42ae861f19b5483e9078deea42721fc3e3521181b20b8c19b520f85260f3a906c3cf06fa48328c2c0d905c64612906c0fb0e520d3c3bf8bbca417089c18382c6a4130c0413b52078f0a230c46a88d2a40b02bc599cb3300bd480e00c803b039e0692900d2011b8605746b25201829e052c6b44e059ba638140a38d7699b7150c2ff8cdaa3ff0fb421851fd8e121bca3d8c7b110cd47ee18090d6a3cf1e2c05f80b303ce479c19b51f98bfe150c2ed855d0c3e336a8f3c2e3039d21ce46a8872a19343241e75129a286203a864c77f06ea309a462c8c711892bf63e880ae879f))) (q (ReplayFast.packedGroup 6 0xdbc70a8e1f0f3e169c70d9085092638642b180290a9a0b1c708839518811e7e3c08783249e0ef4624426381de01cc3e28182814f1e0c0538351079a098c1af87f722d202946f180ef00e607d40f98147019e0744060804d0f021dfc3fc805f0f6623343cf87d7002a04dc1f3853f092617c472a85fd0f6d1fe6059802d005e00cc6cc90df1ca11ede0528de300e6033c0e8804d00be1ecc3db88cd11821e7c3fc801503fe0fac8a98e50a2d302fc3bf87830432086c8f55153816606ac0d68db51b32010486fc4b101291fde0a380cf03a206a486f81ff0ff223043db87f6a1bf07d4052878306a20f341af8de301de07cc0a381d1009a1e042fe85f10a7e04dc3eb88cd0f661fde3c581f5014a072c3c18351079a051c067804d00ca09fc14190df247d1f163c087e70fca230446787db0fee04dc18bc1ff0a7e17f42f842638f06029c1a883cd06ae3852053c147019e02940e8804d014e098c6ee807324421f5c3ee88cd115a1efc3d987cf0f8a02bc06780b3009a0c5c02e802d005e36448c280931c260b7c8e44317814a377403980cf016602fc13f83171c26461419b8d91059200bc8a947c5818202fc3c087330e5a1dfc8d38d731c46387c37b81f106de3854927919708da386c842867484c7051c06780a503a21b641318de12472377c17986d5051637ba131c1d10db2051c067804d00e648843ee88ad0f9e200c13187c48db3051c067828305da1b52131c04d028e074491087dd115a200c3eb88cd0f66033c06080bf0efe1b648b486d500ba0bec00287fb04c6467632586f6a2d30a2c9255153835a02023fdd2391c711b66026814703a248843ee88ad1022200c3e78073019e030405980bf0efe086c17980af0daa099c13f864b066e1bdc16482ad055648f436c839503e239823e2c1d1018202fc3bf923b04360bcc0578267225a192c152c6f71c9d029e0fa80a50f16072c05387c500e61e2c0fa80a5039601340a381d10f8a48843eb88cd0f661f7445688030ff60a0c13f87db11821f9c07781a9017e0a940c281830b4e437c91d8e47054207c491750df817e48423fdc147019e074406080bf009a1dfc36a805d05da0bcc17d80052476098c918864b0dee38e23e2c147019e02940e880bf0f8a1b5417682f31bc248c46ef47c5814a02fc13f828324223782152c78b03ea02940e590fb017e1f1413f828305491f160a380cf03a21b5417c90ff1ca912a6026805e854b484471f40a78f1607d405281cb0352051c06781d1018201343c0877f1bba01cc07792210fae1f743ed88cd115a23043d987cf0fce060c0c280a71c36123c25491a51c2d029e03981d10e5a169c70f81f106de38548cb83bf08da02ba052c0c1017e1e04396877f0f0607b40f781e7014a45a405382a506de47a470a8e1f1be6496492e8e1123ca0b1c16480250052069424981a91c3601dc1ee924f1c261fec91888ad1b221f1404042a5818202fc3c0877f2292498c8a982a50976130c25f90df0dee1bcc3359157a4aa39a28a9c07500e201dc6c98da9a1f638ba152d149014e45a40f381ed03a201341528e291bea033c0a39157015e1f346d488c10006454a8abd149018202fc3bf82fd05de38e46d6d1fd1c4936a68b481e7229237d40a380cf03da38a493180a703a202cc05f804d0f021e0c3e487cd119a23043df87b30fb6017409a827f01d20f740d28e2503520cdc6d682c901010a968b4814d1b52029c8b481ed03a20134152800323c604d417a9156854b36a493180a722d207b40e880c1017e02e402687810efe1e0c15281a5004a009c0748493026a1f5c3ee88cd115a1ecc3e7884b00ba02bc13f82f505ee09e472a8e610c9619ac8b08e529b53079c02d80cf233a03249078df6854b079c02d82a51b5207b415292410352498c0538177079e074402680af0f9e36b44569223106a0b3415383c51c75490617a82eb1c750a9693181ed03a2030405f804d0efe0a949078dad015e0bd417b91e1a3fa39826d6c0a722d2079c0f681d1009a1e0439687cd0f9e230445687db026a03ac6d687fb06d630126d6cd8f23c236b2907c177079e079c06080bf0efe033c6c790fb2482380a152c1a902ee0f3c0f381d1009a032491182c9054a02bc3e488cd0f66017413f920ea4c7079c0f781ed1cba49861ed8e08814f45a40f781ed014e0d5c72e525f818202fc3bf84b9097a39ac74283c38cd61bda053c0a503ce07b40e880c1017e01343c0877f0f06029c8f48e151be635cc92c925d1c22479416382c9004a00a40d284930352386c03b83c3119e1f040408d9124620f7470943c38f960f0c057525d814a49646b9916903ce37cc0a381ed1c2a47a40e8804d00ea0bd49025259805e00c46c891e11b5d495e02691a58066017a6b9c7810efe4692053d16903ce030405f87810efe1e0c8a48d73014e12ec26184bf21be46ec37b86f30cd639a47008493233e051c3848027005e38f40d282cd0352488a921c2fd1c71490634c91e7a3fa383a6b9c1ed22d2452492891e7109622b43ee884911821f3442288cd0f661efc1a88177079e079c0f781d1018202fc05c805b0efe088413b827d04fe0a5c92b925900ee1a6492186f30cd61be41ab8dfd248238ec06782a51ae5496e3c387890e1e19ac71e8e0107ba394a92bc0c1017e1e04399872d0efe421433792570de5) (q (ReplayFast.packedGroup 6 0xf3c8ea8df09bff1a6423b4263814a029c8a48ddf03a201341314a49814e45246fa80a51bbe0744026878b1b26072c0d68a491c66098e6e3814724420ef41314a498f02169c524454f83a207ac6e38e330a9a169c2f1451785ea490a205d27924aa029405391492266074406080bf017201343c0877f08c2123c24984a121f612542058e391c560bf423480ae88170f9c00e8027005249e405280a7229244cc0e880bf0172013417a80af081611a46f283950bb610bc39687830e6a158c9298dcc88d31f3446088490f9223343d983e7005201340198061086609fc234440b814a029c8a4913324f2074402682f5015e1f3446088490f9223343d980bf0172102c0f58e650a9e00cc325806104fe09e2205c0a5014e4524899927903a2013417a80af0f92233442187b30f7e1e2c0e58e0d1bfe363c019840b0106017c28b91c3027e04aa706c2f524f202940539149226601347068dcd1b0e36fc019917a9c1b02940539149226649e40e8804d05ea02bc3e688c10fb61f2446687b3028e38348d28de4a4f3495421780a7229202940e8804d098212fc3d68df11c72050474290fb1cc207ac6d283951c1e37640d69265828e098a92ad265054948d63bf91fca467124c7175217829a04da6ebd0df1cba07a470442a5814e02940e880c1017e01343bf8dd71bc20a9471d81e903e21e946fb8dc91c8e1bdc1e1814701de192c71e84bf0a9a485c09b42a5814e375c06080bf0f021dfc152912d1c9e1bcc1e18e3d0972495471f42a5814e45246eb8e25014a37841ca80c1017e1e043bf8783054a38f48428e3f0786393c8f3c69918bd0f0e3bf83c2a2af0bd41ca80110026062423782b0854b029405391492266375c71282f503a2013405787cd1182212406087810efe392c152843307ce0fb491a42a5818202fc3bf864b0ca20a92736c3db1bed383607783570269375e05280a7229244cc0e880c1017e01343c0877f23ce1bdc379864b0cd61be491982ef1c1a07ac8ab80af0f9a23044248e6d24ee3a046eb91610a9a39d421c83e7092549de14891729cdb0294053914922660bbc0e8804d015e1f2c46787e50182379c7358e2d1b9e39b41ca80ef0522062487385a7059a467c734515781821e043bf92771cd612ec8ab527781821e043bf84bf097249547394e0da4660bbc060877f017e479c37980a70dee19ac32583e3014a452489981d10f023834700829122e612e492a8e02a2e701348b95233a3ce029c06080bf0efe1bdc335864b07c602948a4913303a2013486f92771bea380470482eb097e370c057854d246549de1f190df23ce029c06080bf0efe1bdc335864b014a452489981d1009a07a46e5926b1ca639742a684bf0f5610da1b1c4bd06c5479e02680a5014e0f8c3d2914924d60f648f3454f818201343c0877f1ce642142498e6b07ce10ca1b1c7810efe1fdc261927686bb0d8c1ae88ba8a9303bc2d386950312178c1c9854f0a9222ea93bc4c103d6457293ad0851ce5479e8a491330f021dfc86f8de31cc238a472e8dcb01de479c895c1d124c602bc3e688c110921e043bf8e55225642141a88e530a9a468a939c14724411eb63d68e6f097239da938c7c9015d49be87d8e54a4db0134032526ba4820bbc71451638f021dfc25d84bf22c549a606887091bed499e1ee8e3ea4cb03043bf80bf23f9498e3c0877f097612fc72a925da10a394a927d24f05f60bf470a524f9c460be4730524da1f636928aed15d1ce5492e1ee8df4a493169c71f5245815e1f2446687b300c148f62288e30a4771e0471785a71a11483e0398e171b2200cc0d68082a2d30d848a9c35b11751ed634c8c44814f029c05f877f0f061ed43f48dc6a24343c413047b5814e454c6ea87b51b8a44840528dbf00e6074406080bf009a1dfc17991691bb21bdc379864b241e0984402887f0fa202bc909c0d10e123722907c28b1bad45a60538dc505e6454c6ea87b5014a36fc3c0877f22d237448f3c5a723c31a646865169a242030402687810efe42142498dcf07ce1974219884d10fe20141438260a2a7029c0f88dcb03d61f1a890c0bf0efe1e0c10c821b058e371a883c14d0da91fde3c0877f097a130492647b7a49202ba053c0a7014a02fc3fb90df0f6e378c8908ddaa1bf07ac0f88dfc8f6f1edc14380bf014e1fdc86f87b70e5a441c1b7835922d203bc0e8804d0f021dfc8a9825f100a21fc3ef813d0a9a394c8428e550b4e30128a9c0c1017e1dfc17682fb23c238ea883c7b7014e030405f877f0f0644841e68351220e0bb417d91e71bed441e02680ef03a2016c883880510fe1f7c910813d1c0a15342288e00a1bf39748908e088fef1edc05380a5017e1cb43bf878307760d7c1b787f721be454c5e783950fd238ca8f5c14d244147a604092131009454e039835f05f2074405980bf009a016c0f591531c0a48843ee88ad10062044883827f050637dc922833704360e5416482aaa2a707ac07781d1009a1e0430685f10a7e04f43ee88ad1006441c1458e0ca1bf37b40f58dda8fef0d7c92783bb014a176c0f987f7014a437c2a185dd1bd6186460850df8bb61cb439a90de8fef0eec05285db03e6493c39687350fee05f451482031822177486fcbf70aba1fe622885628fef1e0c5e747b7814e029406080bf0f021cb43bf87830e6a37746f9912103d6) (ReplayFast.packedGroup 6 0x252913c7810f06438e1ca8c488fa7383c73090e3072a0b240c4800f05550d766fa8e3303f617820d7c7d3015d060607882a5014a029c8a4913303a2030405f804d0f021dfc0c081e903d644ac18b8dcd24be0e5405787cb0f9e233c45687e5106a49540d7908506c6443c1ae80ef03050d761ca877723ce39cc6ad85a520c60f1434b83b306b9479e1ca91358efe1e0c8f3510f9baa169c6e843639d0a169c86e41afa29237341ca8dcf06ae0f120c0c0f1014e074406080bf0f021dfc88781f1035e0c5c0c091350f8a42141e191f3072a49949138362a4cb376425e8dd0a44f013493247c583e203c405280a7229244cc0e8804d1c02373c91380ef028e1f1289ad1491c5a0f0c86f4317862e0bd417b8e530786398218bd1491c5238b41e18516830306bc88781f101e2029405391492266074406080bf009a1e043bf80af0f96233c3f2880d244e42141e182630302060c00780ef056244d46ec4181a21e06bc13187cd11821f6c3e488cd0fea07c40e8878103020e5418b8dfc84c71f3446087db03e2029c8a48e2904c637d2913cdcf1c5a394c0779226835f06bc93d928906c70d8c707528981e206a415280c1016606b494484bd233e4a02944c1ad21c60b8c6d250dfa37612f471c41afa21e07c4053914924f606bc6afc517251d06be88781f124f605f40d480f1054a0294053914922660744059804d0f021dfc05787c90f961f3446688cf11821ecc3f2880d10a21f6c9289285210a06bc70790df1c06455c34c8473055e125403f82c90132363a0d7c17b02fa06a40f880f1054a07440268777035e06b49418147081648842808d5f25121a5c34c8e551ab60d72944c147014a029c8a49133009a0ac4002805e9abf0d443bb8d5f1cc243748cb869b06b94a160d49278a4a3029405391492266074402680af0f9a23043ed8df51b8e051c9289220a4f706a407882a5014e030405f83c324f338040d691851b35443e07882a5014a029c8a4913303a201343c18dcd24be07cc92a814105ee02bc3e688c10fb6443c6ea928b1c11443e93c80a7229203c46e680a503e649540a082f7054a497c89981d10f021dfc2d3927b210a380c8878dd0a4f703c405280a7229244cc0e88e011b9e443e0a3910ea4f30294053914922660a94078925f03a201346e681f324aa050417b80af0f96233c40687810efe06a40be927b24f239aa93dc1a9054a03c43c0877f0b4e49ec8428e03035a4a068c28d9ca4f7169c0608e011cd249d60d6919ea4bf030405f87810efe48d447d8e6b24be49d293cce09210a06ac0d68e731b76367c34c90e105920aba86ec7810efe4372895c7810efe394c72e90850b4e39526e6d1bb0b4e38ca078c0a5014e452489981d1009a495493c80f11be2377c93d82f7015d05e634c8e5481e31e0489581790f063124895817901e2074402692811b9a07c486f92651b953736895927924aa029405391492266074402681f30282373405782f7251a485e0778dc69b9b4a04895921701de3732940d12b24f249540bd928103e24a34942512b81e2495421780a722921e04396877f0e6a07d40f481eb1bae38a4730912b1b96158c2a68e550d32169c668417982f203c493c9255014a029c8a4913303a201349499295015e4a4421787810e5a1cd42b181f32512050294ac0a5014e452489981d1009a1f243e588cd119e1ecc3f28185000603bc6e1815b00bd4a4e0bc80f124f2495405280a7229244cc0e8804d0302485c057928d252307c4947ce2905ee3982946c0a7229202940e880c1009a1e043bf81f302820bdc6fa8dc71c6615342d3840b1c5e1f7424988ad07ce212c218521781e207443c087c90f9a233446087f50fb6485c0f890df062f372c0a383170815485e3e688c10fb603c405281d1009a1e0c0f992171b9a4a2e0a390f5a1ea48826e6d279014e030405f80b90f021dfc6ea85a71ba2124c23483f51b9944ae05280a7229244cc93c81d1009a03c492a8e611c520bdc05780c1017e02e43c0877f092611a41fa8e5082f303c492a842f014a029c8a49133009a1e04396877f0e6a05f40bc928b03ea07a40f58dd71b96158c7148e610a9a0bdc668869922554a2e94081f124aa4a040a0842f014e45243c0872d0e6a158c942928985ee4a1e6e38e330a9a3352942c2a5014e06a40789279014a452489981d1009a02bc3e688c10fb6485c0d69283081615348c28d9ea50746146c3521783a201346eb8dc30a9a485a940c1a901e20a946fe81ad230a366293fc29723f70dac8fd527ba4f2495405380a5018202fc05c87810efe4694249846907ea3792921c495091d29260a1805e8a9f050c09b440b809a051c09b40f1814a029c8a4913324f2074402692550a2e02bc3e788ad10fa1f3446087db0f96233c42887e50f021ddc3c1840b234a490c71c8d591c5e0fb42a78df5149249ec1318e330b4e11dc62481850bc61a541c9839101e249f62a588baa4f70a940d49184a487495420591a5014a029c8a4913324f207440268517015e1f2c467880d072a49ec15582c9248549ee92a80a5014e4524899927903a2013428b80af0f9223343d9842f017e02e410c800524f609fc030527b8e661cb43378278a487029c15280b3017e0a5c19b51c38e6a176c396842f0ac61e043c18c491882169c2a68dd0a34b029c8a480a51c1b)))) (q (q (ReplayFast.packedGroup 6 0x1e0c376864b04c220044608c63101e0c7c15549b18b4e02943bf878321ea132c37989b11bef1e043bf8df6a1f3446c71f50f58b4e02943c0877f09961bcc6d68df78926008c1524dad814a132c3bf86f30e1230f4062805700b2473a61ece3f01ca0c5e1ee8e02854b1e043bf8317091d05fe3bf87830fd1020e041817f06220a9472e417f814a1e0c15283d11cb9020e0be817f00e601340418c3d05d20c14188830b0f8a38a49318e3b019200bc1669179010130f626580a50f021dfc3798c3d091e124c2778da98046031261ec0830b4e02943c189b187a23952041c5a70f021dfc3c183950106008401180bb017a0b1c91942a58efe1e0c1ca82a51c651ed610d828721f202ba18bc4ef0189020e3bf8783072a020c6e682a586161fa20c0c7830efe0c2c16380290f0213442494083872a169c0be817f00e6029402687810efe10bc25f818101ca132c0788e2f0a92123c064802f018a125404182e922f1060625f842f0b4e01cc02687810efe132c0788e2f1bea152424780cf005e12548bd82e905de36b2078c4cb0e661cb43bf914906164732053c30b058d02963bf80bf0182029407880d10192029c6f08d8921f647f48d240a781e2032406880a7018202fc3c0877f0f0606040f481eb062e467c1528363136230f472e8e731d0a0e543da4c3d854a1e043c18c49136202fc06080a701e2034418b8363054a03248cf818103d607a43c0872d0efe1cd41ca8dcb1cc2395434c8c3d0aba466472d4c3d830207a418b89b1072a114472949b1814e0c5c152818103d645243c08e2d1b8e38cc4d88cd50a8648f24d8c0a7062e45240c081eb1c5a1cb439a85e188a215721b1c77f0de60f0c3848e3c854b03c406480c1062e467c0c081eb03d2029c8a4872d0f061cd48958dcd0bc20e541528e7306c61574738854318810d8e18b80c101e203248cf82a508a239a2152c317030207ac05f80c1014e03c406880c9054a0d8c8a48dcd03d244ac396869923bd0a963bf82a50de50c5e0c081eb03d203c406480a722921e043c18317136230f4871817899a33a142a68dd882f31cd4396842f0ac61e043bf8e5d1b9639846cc854d21f605e46684c3d8e6a1cb421785630f024a1a4d8c735030207ac396842f0ac607a407880c901a2029c8a485490bc21f141ca8da9187a169c4d88e469b5336a46ebd0fb1b3d36a63c19252987b470c73949b1814e03c4064818103d602fc2d38d9f052e48423e2ce5d1b32169c93745e1a21e43ec6c345499c66364c2d38da8862f1cd40c081eb0e5a10bc2b181e901e203440539149018202fc3c0877f0f061bcc90983170e1248bc723854d18790c5e07880d101821dfc05f86f3030207ac06482a58e12365472390fb2491098e3848e24830303c406480cf014e452402d87810efe37d46c790fb1c0606047078699054a380413183bb1bae370c2d3814d136211440b942a581e2033c0648d8f21f6380c05391491bea060470786990f021cb43bf8735085e098c1dd81f11bae370c2b185a7227d098e07880cf014e03446fb80b90e5a49fa0c0c0f1019e030405f877f24d21bca078c0a7014a030405f87810efe03c40c08de7210a0f0c8d2418181e20a9405280a7229244cc0e880c1017e01340c0826303d207ac18b925f015e1f2c3e788cf115a1f94406885110fa1f141e18549030a43d490b45498efe1e043e290850a92178492880ef03120e543e9d1e11ca917866ec85e11cc115263c087770efe356471491bb1b8e38cc71c80ef031234341d685488f8b373c7168e530bc303bc1aec3950311098e0c080f1014a029c8a4913303a2030405f804d0f021dfc3c1835d03e20c5c2f087d30f8a421413190f50fca233c3e59275015d43d60c2818701de0e546e54263817e030405380f103e20c5c05291492266074402690df04c602ba3e9c5e106ba07c40c080f101821e043bf878321ea1f4c92a908524eb438c8f952559c0249d43d647d3a1ea178405f80c1014e03c41ae81f1062e060415280a5229244cc0e880b3009a1e043bf80af0f921f2c46688cf0f661f9440688510fa64a14842925101de06241ca8dfd1caa051c9458dfea4a3372c6e8910ba2ae37fa87ac5e1017e030405380f106ba07c418b914921be49422f0c0bf0182029c1ae83c324f61f121aec18101e2029405391492266074406080bf009a1e0c92a835d062e050417b8df51b8e442c0a385e1030a1f9c46087db21e91786053914906ba495405f80c101e20c5c0a082f71bea0a940d485e086bb495405382a501e2497c0c080a5229244cc0e8804d0f021dfc05787cb119e1f94428835d028249e40c2801101de373c6e390851bfe374293cc77f0f0249e484282a52512029405391492266074402680af0f96233c42887c9119a1ecc0c092811b86380c0a6928d1bfd4a063bf8781210a06a405280a7229244cc0e8804d015e1f2c46788510f9223343d98181054a06b49418147251a37fc940528d809a4a2e003805ea4f306a4078927905494a260d480a7229237d42f0c1ad230a364a1aec7cf115a21f43e588cf10a220343f2913303a21e043bf835d030e061400885e1072a394c73090851bfe39522f0c7cf115a21f47168df51c6617842ff923c86bb074405987810efe06a41ae87d3244e394c6fe9085035606b472a8db51b321a640208475092a) (q (ReplayFast.packedGroup 6 0x1dfc62f87870da61c3c631483580ae1dfc3c080a5098a123c405c4e901891e9e1ec8e4e8d2f0b342628655a4861fa22a4c0b7067d11a6043864f010611a42a4865501921f1418185a48cab020c327808708d2152420687810efe030c24983f507ce0ba484288fb03be01cc02680af0f921f3446688c10f66212434b83030caa45e432e8e131c2e00cc14680608d2f020c206804d2256454470a45498f021dfc06182e90e5a42143998679054223ec0ef8073009a1e0c1dd83950626152405780c9233e493462c865d231d1526174872d0e6619e40ef877f0f061f3c45688350a920f1462c8c5f0da6318c1968a9904ba46222a4c7cf115a20d447f8e2288d3193c052846907e21692234c087010611a420682f70efe1e04327908511f6077c03980a5009a02bc3e487cd119a23043df85490caa43ec2fa84c5091e124c24a802307ce031440580e50cba483c6f946559ca638648318e3c8a93193c05283f18f021dfc1f8446981061cb43bf87810c9e42143998679010e077c03980a50f060e542348c5918be1b4c63184c51bed11a623480c9249911a671182f511f6013405787cf115a20d447f43f1898a039c6d48492810f02943c1808707e2452488a8e2887e3020c043840d11f6077c03983f108d20ba418482ff2256385471d865d01a20a0c8b9446987e2193c3c0877f0f0639d2206c1411cc10fc6043877f0f02193c842808311f6077c039804d1c72384471482fb081a43e43d383f0881b020c71c8e1105f6021c71483030ca90fc640082fb014a1e0c1ea8351050e46d2043c64f010623ec0ef8073009a1e043c4877f08d2030c174848f09261254014801d07ce0fd40439149060238ac712803301a2152405780790f920b9c46687b310860184206827f0c7a0942043c64f0f021dfc23480c3092600a4174878307e20bfc16280870b4b43ec73140878592020c396877f0f02193c84287330cf2124c1fa848f0b4a23ec0ef8073009a1e0c39a80af0f9223343d9869721f6021c62f8c590da6318c2758c4d0bba158c620408780e6013405787c9119a1efc3bf8781091e12543bb817d07260e4404391b91b22354c6ca865d0506087a34bc04d1c46393c733828323dd0fc60418e3907e203242a444698c9e020c47d81df00e601343c0877f21f21a5c02b91491b9a145c05785f5098a38ac2348492a1f302943bf8783018e03242a482c7004244ba34bc0830efe1e0432787830d2e0fc473ac2c7005230f626284928fd300bc04243f1810623ec03981df0776493c02680af0f9a2304424872d0efe1e0432790850e6619e42d287770f0637346ac8e110cba31641c98391009a26c421b83f124f91a5e3bf87830fd238e2327c5a7010623ec0ef80730c9e1a5c7178e751caa0c341818c3d223939d62d3864f1cea0c048bd4e758b4e1a5c71783951ccb386c1aa83bb0e5a1e0c1b48bce8d2f193c17480830b4e23ec0ef8073009a0c248a482ff1caa386c71f80d1015e1f3c45688350d2e23fe1aa83c48d2f020c47d807303be193c174804d0b4e0bfc71f80d12292386c1418e77061239546ad85a50eee0e4c1c8821f06c3194c73a421f815e1f3446088012242099410f83611175193e04185a71cee169447d81df00e60294026878302fe38bc17b864f11fe39541ea8351187a02bc3e587cd0f9e233c46088ad101a1f6c40088351cca1a5a61ec0cf01a243e470148ff9c5e1e0c1ca88ff018a039c61e464f8106169c73b817f1c5e0bdc47d81df00e60134399872d0efe1e0c263864f015e033c0688e031c7e446c72a839518be44e42638e690f060a8c73a865118b1193e04185a71cee05fc71782f703be029402687830f9a23043ed880122d239541ea83510c9e386c732ce650f4945a63e8887f115e39dc17b88fb072a45a28bdc3d91c7d45a62638e691cee45a437c86dd0ca239d28b4c77f0f06317c399872d2273318c369866f18b1447670d8e3f20c70a0c88e4e65a236443c9398e028d2f0bdc05287831c361a5c72a83d506a2193a34bce1b04360bdc6ad81df00e61ddc1ca82ab05620f141d8869722d1193e026828721d1020e03980a5009a1e043bf80830c9e418c2688181092638cc1fa8e65006643ec6cf80c9054a0ba4182830f1c8e387c166821b05060aac03091ab101d0a9626887810efe124c01182a50de5418e327808300e60134739913905d20c1418783110616391c70f8e5d1c66034410d828303ba45ec735919908da418a8ccc04d015e1f24466844b0f6647bc732517b8972448432b8e80a273132c3278e73010601cc3bf86f30e12391c0bf8e811c6644e4175829101a21dfc37b864b009a43d473583c31c3e086c8b39121100211b4460880f056143d606884b924ed26c602684328c9f01cc0ef89b105d20c1418783110c9e44ac71d8e15227e397a327c9b106160c3c18282e9018616942d381df010601cc3c0877f0c9e421424790fb09260f9c32a8e6309ce01343bf86ed0c9645e470c8e3d050643d28bcc04d097e1e9c4054e6381a203246ca480b809a485232ac5a703be01cc02685491c4a46ec70880c9005e12fc14192448c9f0c2c187830505d201343bb8d5b1c5e38fc70d80d104360a0c73a913f1cd2112c731803300c21ecc46687fd1016459c12f82ab0caa193c1ad82cb117544fe06884bf0cae49da87ac21b0efe) (ReplayFast.packedGroup 6 0x23043ed821f043a479c73484d31ba217ec077853f0aa604dc0a78e70843b087c0bf82f500e6077402680af0f9a23043ed83bb01060fbc6aa821d0efe0c3c37986f706c6474c92d4d558f0202941f785fb0a7e01347378dd90aa603bc09b814f1cf90d8e180831506c508763c08083014a0fbc2fb85fb0a7e05fc17a807303ba013405787cd11821f6c3bf821d043605ec6ec8d551ab6357627886ec9ab70134325912105060a2c7254d55860a35520bdc1dd00e605ea6aac3ef014a48d4737805910850fbe26984d71cdd087e0bf82f500e6077402680af0f9a230442487cb119e0e5404185db014a1e043bb821f23ce356c6a985fb0a7e10c440687e500e6004400983ef03060aac1dc905a9aa713240414c558086026a10fcc55043e39dc1878dac98ab31540bf82f500e6077402680af0f9a2304400821f1c3638fc141835521d1315662a8301043e36b473b4c55885e020c399872d0efe087c73b84d713630c148e6421f82fe0bd403981dd009a02bc3e688c110921f2c467880d0fca020c8ab821e82ff020c0bf88ff8f021dfc3e8c4cf014a1a5e2fb846789ca123a0bfc1dd010602943c0826308ce05fc26087ad097a437c02c914924ca41948d3835f1c061b6471f82ff108505fe23382fd03ba020c03980a5009a1e0405787cd118221243ed817f229238bc2d48e2d09a6371c2fd80ef0a7e154c09b814f1c6116a61f6821f89920294026878111fd05fe23382fd00e6077402680af0f9a23043ed8083014a1e043e89239136208740bf8e6909a61a5c6e8417f8106077417e8073009a02bc3e688c10fb608742d4817e843b029402687811c32134c6e285fb01de14fc2a98137029e38720bfc2fd009a02bc3e688c110021f6c3e488cd103e0eec05287810e5a1ddc3bf878302fe030c2fd853f18aa154c1b78d530506088c16282c9064e0f5c8cb86d32242099410e835f1aaa087a6a9c04d247e39146e4814f0275315671e878107ba419470049b185fa01cc0ee804d015e1f344608801085e26c470d91931c7e0a0c132835f1ba126c6039804d015e1f344608849014a1e041f6817f018623fe2fd853f0861210e269883581ce03123e8c2fd00e6077402680af0f9a230442480a50f0238bc70887d11c5a134c34b8dc68fa30294026878107da197421c853f099217ea233c08304c60eec3968e391cee4524233846d0f6b0dbc8cb44679c72452471183bb249e077403980a5009a1e0405787c90f9a233446087b310921fec727828308ce39bc2698dd90d2f17ec077835f0a7e468a233c3ed014a01343c0877f0f0610c4030853f005e17ec6d280c322d9098e0ee8073009a1dfc26b846722920c3c1e186f31c5a1f4434b884911821f3405782ef04c5119e3c080a509ae17ec0ee84670f8a1ed43e885530f4a38447188e251b8e053c14187e986be1b523e8c64f01e238b2327c42f0972193a3e2c2ef05f2384a3dac0a50f02135c2fd853f03ba01cc3d28e1102f6371a3d2c30b02fd1a5e3c080a509ae17ec29f804d23fe10bc327c0f11c5d119e26b82c38efe0c148fe417b81de021e1af91a281071e043bf8083010e05ec8428e6b05861a5c32d8e5d08ce074c704911b22c9119e74282f7098201cc052804d0f0602bc3e688c10fb6119c70f830d0f4a0f5488d83511c1249cc6ea446785ee1304039804d0436119c32e864f2241196e34b807303ba196a34bc0c91bad196e74282f70efe1e048428e6b0982013405787c9119a1efc32d8e4721f6131432a8d9e8cb71dfc3c090851d0a39ac26082f7009a02bc3e688c110021f4474282f71cd6013470f821b0cba099c1af8dd48587020c0438e850efe1e040bd90851cd613040398e332292387c17d865d0d2e0b0c72e81dd0cb51a5e0438e3302f6034487c82ff1c8d196e8a48e1f0efe1e048428e6b247245cc327c2831c8d05ee04180871d0a0294399872d0efe1e0c739817b018e033c06880c91c12391c6cf911b1cba11a47198699072a23f43278301018a131c735866f1d0219663288c548c9f3a1470f864f0ca63a02327c7330e5a1dfc3c1867118a9169632e8c5488d30bfc918417b8106021c7428e73097a01cc0bb80a5009a1e0c0bd8e5d058638cc17b84691c3e0c343d283d522360d44704815b2276457c88744698106021c74282c31c660bdc8b2846780e6029402687830606446c1ea8e0906a2074c3da42c3814a1e0c892417b8106021c742817b2292479c719417b8106021c74284bd00e6077402682fd015e1f2c467880d1c3e05ec7198699072a086c158417b810e387c0418e85097a01cc0ee804d05fa02bc2d4817b1c8e0a0c16186fb1d010b0e17e80af0f9a23044008d5d0eee1dfc3c190e707ae0b2416282192242097c32d865922a505ee3e588cf0f461f2446687bf010e01cc026877f0f060bfc91882c3058e367c1648219005e1fa4040846702f60052043c083014a193c04384690b4a1a5c06487c5061a0fc43d24697810e020c32784690b4a103417b88fb03be01cc02687810efe02bc3e488cd0f7e20d43d28e3b0d2e1f1232ac2cd0ca920d632784690fa302943d3c30107e116960ef8073072a20d418085a50f021dfc41a80c309260f9c18082f50542421447d804d0f121e0c05787a70f9a1f44460887f109222bc87d82e7162a210c36e89b1063e38f2421c7830f12))) (q (q (ReplayFast.packedGroup 6 0x1f3446087db10921fec6a98e85227e3a2232dc0f10e5a1ccc2178679030e01cc026924f015e1f2c46788510ff61dfc3c180c30992131432d8dd7058d196e71c865b0cba48ea078c1870ff60d74039804d01e21fd492080af0f9223343d990f91ab3394c70a8283089647bc72847f58fea1e9471447f5830e1fec1778d58830f07740e98e1d223103c6078835d24821fec0418073009a02bc3e588cf0fca20343fa8e15072a06240c3800f03520aac16482cd230e36423fac7cd11822004026828321d2459c1a886570f3e397a078c42f0ff6132c0788e091c5207743fa4dd78432375a3fdc35d0ff6459471587fb86ba020c039804d1c76077489c8e4f05fa02bc3e588cf0fca203442887fb222e44ec8a4910b1c4944ee72780830f0e1e2443ec70f0f021dfc68687330e5a344436986711a111fee1ae8e3b03ba44e4041887d22921fea89cc35d0f4f020c3c087830f4a1e9a3fdc7fb1c49445e3c0877f222d418e03080051baf01cc02680af0f9a230440080830506097c1a8879e9ab31e943fa487d885e1cb439986790f02384c0ff8e4e8ff701cc026835d248202bc3e588cf0fca0a84041922f031203bc6e447f580e6013405787cd118220043e588cf0fca1f2446687b301063844714828300c2000c0028189077a097a3d3d22f18911a56723854d1b91178e9138e3a86bb02943fa805706020d7425b883486bb0d746eb911b23a644621aec7f5060202943c183d106ba1fd4180914900ae020c05288350a970e449138547898e394a1c9c4cb098e39ba1c8c4c71c590d763fa830106ba1e0c831435d8fea0c048a4808300e6029402683930586357c05787cb119e21442a3835d00e601343fa914907260b0c6af839087271fd48a48073009a0e4c2658d5f015e152c2648e5c8a971f2c467885109961fd48a484c90cb50e4e3fa83012292020c03980a5009a132c6af80af0f96233c42883930a8f38a420683f1224a39521c9c073009a0e4605780830f021e0c87187cf115a21f43fa83012292020c05287810eee1dfc3c187fb1ab2178c1f88c491a1a152c2a38e2f07260e4434a88ba8b5317ec73285f686bb1f3446088490f96233c42887e50fea45240418073014a01343c0865b0bf614fc3d384310b5200441ae465b810601cc7428e330cb639cc892c3ed1bfd44763c08783189116a63e688c1109245242d48e2ea23307740ef8e5ca1f3020c91350df8f060c0c831c0a507a11fd605291190fe939868a580ae90870bcc87447f581061e043bf90590fea12dc16191f3108649723fad05900e6029402687811cc2397470e84c903a60b0c2fd924f0a7e02bc3e688c11b961f6c3fa4e61a0b2039c04180a50f021dfc0ef9063058610344218e5300b2421472a80c505fe3982421c40d10863852831d0591c2a01cc02684c5098e132c72a8e53249e10341f6865d22e1119e3c084b7014a17dc3bf84670f5941660418d558e5a0dbc3cf4d538f0202942fd853f009a354c6aa4e8181ce39aa73ece2320b23422421c7810e661cb421788429ceb211c738c8cf10a139ae17f80c49ccf013405787c9119a1ecc030800522410cce19980c49cc347847144e459c2a07fc2064dcd8cae3a226a9c42f086210dc1f383ed11fa464c73b48438cf207fe32e8d0882ff36642348e2881070294041817f03fe031c06780d11c3a210c18184c906c507fe052878303fe445473081ff229237346a9817f0f021dfc7298e3b210a0f0c93591f31c8939860ff80a51aa637de0738ad483ff43fc0ff47f581de102a0ffc1ff0da237340bf87810efe394c730908523e507fe0bf840d1c56020c0bf8d530f0202942fd85f7058637342fe853f00e6016c3bf8e151ca638ec6fb8e1d210a1e9483291c92402074c72a8dcb1c52391423680ef0436102c3eb87dd119a22b43fa881103fe05f41584e658b06157a730d24f1c8b37340418781014a354c2fd853f02fe01cc0268e530aa6372c72d80ef03b6053c718c0af229a04da715c0a50f06477202fc0af0f921f3446688c10f66212402f8007086138763c08df29c2f10bc8e74e098e661cb43bf82e9239937de3068e5a9be741946fe4dcd885e020c0528d531b99375e0bb919a9b9b1e042fb85fb0e5a1cd48df4da986060fc247ec7810efe124a1b1d0db018905fe04180a50f021cb43bf8783077605fc06380cf01a2032442187d1072a23f42648ad5233e41947018e011be601641b1836f1b86383c6cac35f13631a645e448fd810605fc06780c91362034442187d1072a031c0528d5315aa43ec47e4ad580ae0c0406249b18f0241946c748fd885e1e04399872d0efe1e0c10e867920ca380c7078df30d321692421c78115a91f463c090651bea11a46c747b59c7211a46d2421d8e661cb43bf89b082ff08740bf42af861e0a9210ec7810efe1f44041417f82fe0e5404180a50f02087410f82af1cd2016473290651c060f7471f830110850f0e18783c288c70d7c5e742af810605fc10e821f0f02029425b85f7072a0bd40ee80730efe1e0c25e846308da30c447e87b51b2a35543ee84eb09da22b462d80c510220c04157831f1c9d36561878d948f6b0eec39687b49b2b1dfc27586f286c71ccc396877f060a1bdc4218674843f1e0421784b90f5a41946d68e03060a499a10ec17f05ea07740418073014a01343c080af0f9a) (ReplayFast.packedGroup 6 0x3641b780e901e60bfc2f185fb0a7e23fc61786991c3637446dc821b06be050c09c87dd115a200c1b08266985f38bc6e381e10f4d23fe0268dd91c72388c0f0835f0ff61f74456880321d20a2c74445e385fe1e043c180a5034e03cc0748083079e01340bf85e30f4e46ec70d8dd11b72086c1af8143179e04d415387dd160622b4195880318561b4c13347a78f021e0c05281a701e603a404183cf009a01dc25e86991c2236c46e3814306be04d43ee88ad0f9e02bc06780c91bea43bc6c945e382fe1e043c180a5034e03cc074804d1c723a143fd807511f61f7445687cf0f4e02ba233c3910f02029423385fb0bee10bc39687351cc9119e39682c30e6610bc33c924f0722020c052804d0f021dfc0bf846708c2124c01383e7219637c48c584c10866247442488c10f9a02bc06490fb1b11119e39682c30e6610bc33c924f0722020c1e780a50e6a1eb423380d906de158c17f85e300ea21f434c91931ce623fc6e8487d8f021e0c05281a701d205fc6ec8cd11c460d7c8d187a7819e03243d344678e5a1ccc2178679010602946f88ddd0726039c32e82ff1236031206cc78b0f021e0c06c4393810638321c8c083079e0294061887d2292119c1c8839288cf030c05e82c322920fc43c08783014a069c01284670e661cb4217866e961301d48d143f181060f3c0528df107e2475243ec0830992030c1e780a50f021dfc3c1887d07262c240d38025058e0e461c8869907e2131c7344b09898e379a43ec0c3014a0fc443e48ff8a9a33ba43ec08302fe0b0c92780c3079e02943c0872d0efe1e0c41a81a706de009407480f3058e0a9406780c90bc61e9c34c8e0321de36722f1c72d0e6610bc33c86970bc520d6041880d879e37c491c91d4854b12dc04183cf009a0a9403a80af0f9a23043ed87fb0d32386c6e887b51b711fee0268dd91b7a1ed471142a5896e030c026805b054a38446e3807706be02bc8a691b08fcb37446dc80750062050c90247d383c237646e887d18d32371a3dac35f235d152e2a58dd08f4f383c8778da48d2f38e432e8e108bc738446e3854b86be30822a3c54d0a9d119e396836b04f9119617c8e1086c7195c6f740d9a226069c00f80f3018a036407181ce86bb447c3d942c389960b0a10fc083014a1e043bf87831bc6087c71442a5810602943c0877f0f0637a4717821fa29e069a0bfc1e103ca3752078d2391c5d020e05280f1018e05fc04191650622132c1b1408382fe03c406480cf01420274063808300e6029402687830606446c6d483d51c06363c1a8846921b603146fa84c7099638040a0912510a623043ed91eb1b8505fe07880d1010605fc2f1817f014a020c10f87810e661cb43bf82a500ae0c041f8835d081a20d472a84c70a8e1a6472f866f0ca234121aed0f902fd0a960bf808301e2032410f87810efe41646cc840d21f61f4a0bfc08301e2034410f878102fe393c71291491c260a948ac8d08854b03c4068817f043e38948a48d5282ff029404180f10192087c06787330e5a1ed43e8817f20b2015c8a483011c660fc441a84c70a9638d433786512475087e26582c301e203443d341ffa246211a078c35d01e2459471580f0830b38fc25d8e4681e3020c3c08783030a438c07881ff11f61e043bf91f31cba421423341ff830a03c425b80a503fe015c1e1830f054a087c72984b91ca9087e3bf84b70de6029415280830f021e0c1ca8dad188a119406284ef185d07fe89c80f1015612dc052804d00b61e0410f905924c6385472e8e53050617ec70e90650aa614fc6e58e0501de102c3eb88cd0f66017401981fe843f44e40c280f1096e02943c0877f097212fc10f8e5d0d2e395210fc0f1097e12e41ae8083072a1f9447f821e8fcb0a843c087890f0639cc87d82e71b3e0b34584418581e20d743c0877f030a23ec1318655098212f43f2906508ce1fdc84283dd1ca91f963c0877f22b919563c0840d0c9f3a14832847587ba383a131d12d1c9d061607887a51c5206148dd84610976098c7194185897e193c47f8e3281e30d7407891651c5603c63fd835d010601cc02687810efe061c078914924d602bc3e588cf0fca2034428887d1ab21954913840d1ca6421472a86991bfe11d40088013092a061415681a905920b3462a8d988cab356443e818700e601343fd835d01e2452493580af0f96233c42887c9119a1efc04187810efe366c20691251caa43ec26286551b31366e87c8d598ff603c48a483d91c5121f60c38073009a1fec1ae80f1229249ac05787cb119e20343f2877f061e21f46ac84cb0dee0f0c3258e5324ee397a6acc30f00ae020c03980a50efe0e540c4800f05560b3426582a50dee03146d6864b01b6368c1e190f51b3521f618791490efe132c37b83c30c9638b493b8e3483ff112c72840f183fe061c039804d01e2493c05787c9119a1ecc3fd887d1ab1354e399872d0ce121f6078835d01061e1c3c48d5310fa388a6a9c18701e2493c3fd828300e6013405787c9119a1ecc83141ff830e01cc02680f1249e02bc3e688c110021fec0ff8d53072a385420682830cba459a6a9c08322391fd606d809283ff1cb40788733085e19e4041878103fe391232dc2c50592439a0ffc08301e21cb4399842f0cf21e0473e80f1030e493c32d872d0e6610bc33c80830f0207fc039804d015e)) (q (ReplayFast.packedGroup 6 0x23f401383f5219637946f08de71bba377c01980d1050601843d988cd0ffa0d8c8b3403181060f3c032818522921f4c032818522920e4c3c08783014a069c07980d90f46020c1e781590a2e028c026826321ba37446dc8e2f0062050c03a82cb015e23ec739906507ba1fda165c04d1665098e032818522920e4c3c08783014a069c07980d90f46020c1e781590a2e013403b8263015e12ec25e864e84c7020c1e79149043e01343e488cd0f66098c34c83911b61098e3e488cd0f6601341c88dbc830b1e040c281e103ae05fc8328dc2830b036403280a3249e06143c08783014a069c07987a304c630bc88b426380ca493c06c81850e5a0dbc165835b04c612ec25e865486b7479416480770f021e0c05281a701e603a488981a90f46013405787c90f9a233446087bf0fb61fec1ad854724b2020416f8d908a8f01dc02680af0f9a230440087c9119a207c3df82c901060f3c14183270da61e7c890826508d600141af808505be361a1adc04d1b9236cc3da8e1285971e043c180a5034e03cc07487a711fd06160418df1072637846f48ddd00ee12f40c282a583c236fa0c2c28301a2020c1e7804d0efe1e0c05787cd118220046df835f1cc2097c36982190cb5028e03280d901060f3c051914907261e8c3e983930f021e0c05281a701e6145c21787ad009a061415287e51c5d0a963c08783014a069c0748517085e020c1e7804d0e5a1cd403b821f015e1f3446087db099217ec2fb853f0abe184489e8136830b0e4c3c08783014a069c07980e9085e1eb404183cf009a061403b80af0f9a23043ed821f054a1a64668854f1b790a960268db10a8e38ca10fc7d11bb106160268e2f1ba236e473980750286153471841599c7e389434c8e4e814710bc051817f099220d2051c0d900ca493c05187810f0602940d380f301d2009439687a3085e1cd40ac85a900ca493c06c80a30f461e043c180a5034e009407480f302b210bc3d6804d054a02bc3e688c10fb6211403280d9249e028c15287810f0602940d380e90f4610bc3d6821f03090a9639a872d085e158c399867900ee39dc6e88e7323261534484421f850610bc39687330cf2013443e865d226e0ef473041859c7e48fc6e4869500ee468a0acc77f0f06030c16382a4814710bc3d680830f0237c46f48ddd0bc6197403b80831bc20a0c068804d06aa3982032c083014a1e043c184cb00ca028c02b830f0786379c88981a7018a03cc2d140a380ca132c06c80a50f021e0c10f9113034e06a400f80f30d360c2c0c280a303c2075c0bf88351b92369c6e38dc30bf6154c01890ef1ba6361c0ac82cd2445061606c84cb00ca087c05291130f461e043c181a7003e03cc34d830b01d21f1402681850bf614fc1658e111b8a36bc70d8075028604dc3ee88ad0f9e178405742cb89961e0405281850bee1dfc6ae84cb0f0202940c285fb0a7e0364032821f22261e8c3c181a7003e03cc34d830b01d21f14026864b05960a0c1ad916700ea086c4028d5b10fe1f7c2f08dd106be04f22f0c72d06de020c1e7846d0f3d0b2e06c923f1b9236cc725814305161b520c2c0d90996019410f80a522261e8c3c08783034e007c079869b06161f1402681851c26384492c8dc51b5e387c03a81431ae602bc71087c9052244420c2c0d90996019410f80a522261e8c3c08783034e007c079869b061603a401387c5030a0a0c1ad87770bc20b2c6e88a491b711dde6e78a491b6d178639687350bc21122165c21b00ea01343258d5b22ce12ec4028dd51b7621fc1af814322b5061606c8e3f1c7a48fc6e4818500ee468c165853f08911a6e05280c50b471e2c622435b9b6229246e342cb9c4a061410d8d5a843f1f1404180a50f0237846f48de71bba0344141821f0bf6154c6df8deb03c20d7c0a786d4843f020c3d28ddf04360f3c34d80771bc20a0c0688d57009a1e043bb877f0f0605fc6f69163224202bc6ad87cd0dda230437c880121ce43a416582a70eaa0d6c62485a31175019626580a50f161e043c180652226069c00f80f3043e0c3c0628c4581ca036c0e7421f899610bc032883501b21e8c3c08783014a069c07987c51c2e0c2c10f8e3f185f386c6e88db9050629261af81430da920d605287810e5a1cd40f081d702fe370c2fd85f70c22157a3d1c0a5019e03448a08e62843f0fb425c80770f8a1e043c180a5034e03cc074804d015e1f243e587cd119a233c46087b30f461f6c400821f106a21166e28daf2342153a41ac7810f0602940d380f301d2013410d8015006236cc6d3828306be43a210fc7810f0602940d380f31c4a36c46e3821f1c21019626580d901061e043bf8de11bd20bbc03b8065061e1bdc3258def21ea178e0eb817f20ca376a032c3ed097203640418de101a202943c08ddd0506178c2fd85f700ca160c6f540658f0202942fd853f010601342188845119a1ecc832806502ba376a2f1c0831bba01dc177817f1bda44fc6f7446784fe0d4413b43f1a48249ac71243918062292210fc1432329036604183cf014a1e043bf8783058603646f1840d034e009c10f869906c330f472a421f81b2087c17f8e2881b30b0c052839106c2452418080d907e10d861c88083014a1e043bf878308ce0d8484284931bce009c0d3436188ce0b0c927839101060f3c052804d0f021cb43c18835034e) (ReplayFast.packedGroup 6 0xa8417f879f067e139c078421d802a1cb41b782c304390aae079802a843b00b406f817721920aac273821c843f00f410f421d843a0c5a155c7810f060cfc15580bf23e1087e3c587810f06480a10ec79f043e11ac10e8bda85571e2c19f8341017e0b8c0e79112843b0d7c70886991c4503c6078846b0f8e0d5c5ed414388d62f6a016c177219200c46ba82c31afa1a6491c8d6c802b00b43ea802d002a45241618e0c805b0054018802d1ae20a640168015043a45247148e550e5a0dac155840d0d32050a155c057061e435a10ec031043a35c2016c015005a0a641b1402d86c20e54157802d0e5a0dac3cf91d322f61e0c2d382ab1c8e46f45414363855e00c41ec8d6e86c300548a482af07b23892157c01505860abc10e8395006235d489a8d7c855f00548a48031043a35b2155c357221d087614d817980ae1cb48fd4143881a38ec0188d710e661cb43c387890efe114c3878e5f0cde394c37d8d3e805b00b40bc91ec805b05e410e801502f200b40a18395226a11d47274263844209420a1d149028500b600a8179005a1dfc187808309961bcc15587810e5a1cd413142ab861e132c070805703e603120bcc01500ae00c4399872d06020b0c0bc82ab1ae105e616180150602015c01887330e5a05e46ba82ab8536114c33790d082f30b0c0bc80150f021cb439a82ab08a60abc131c45d09e2098a1adc4450abd0abe06f829b06020cfa155d149006235f48f38d6c82f300548a491330f021dfc88c82af1caa38a46fe8e5d0976169c161840d1abe1a6448782ab1ca6449442888cf0f9602bc0658178855f0abc18bc3db1c050abe00a914924c2169c91383db1be9020e26a83c2802b020c00a87d481071e040418e55055e419472e872d06d2169c70a80311ae21ca43c0878708ba396c3b88e5f0ed247dc60142cb98020de468742af810600548f642a586161bda131c55f0be1087618b8e3e810700548bd8015043a0f643c09065010508761ec80151cd9061e22c84b483031f3c05740838106391a016c031005a35ba0a1d24b1c4900b61ee8d68802b0054161880c802b00b41558014805b0054018917f24721cb41b782c3002a114c0c04015802a030410e802d1caa10340a18699247238a20a1cdcb0e5a0dbc70a80c1043a1034729865d0e6619e43bf8c1c805b1cb400a80c1043a1ccc33c802d1c3639dc8c98262805b0054060821d0e5a0dbc01681eb054a48e439687330cf21dfc3c18143030e38647088e21072a1a6432c42a58e5a1ccc33c878b0f021e0c7118dd91cde0d7c7448657178e2ff491b817d08d2072c510402d8e5a0dbc00a80c1043a00b2131c36f0a95061e1af8263072a371a0a1c77f0f06050c1ca89b0830300c46b683950301005691c8014830b039c0bfc4c7018900b60bf802d0f3d05fe39687330cf21e040bf8e231c32387c71085a70ca22ff20bfc7350e5a158c3c0817f17fa2fac8c68cd11cdd05fe2d38e85231a308203dc0e700cb13240624015802a061c1528de2802b0194899872d06de0b0c706817f030a005472a8e15081a372c34c835900f50aae01884531ae101ee077821b00a210bc3c0877f17fe44ac26985fb0a7e04f43ee88ad1006099c3298e5e802b1cb41b78783072a005470d84631ba10056396836f00ca10bc1ca818101be00541aa82ae805b169c887835f1c3d00561ca87810efe1e0c4788bc5179211b42d3821f0d3211bc0778e231d0a0fbc10d85fb0a7e05ec09e87dd0fb622b446087a910221f9c00a82ab030600b403d82c90352024c6d2418582fe0b0c396836f0e661dfc33c81851caa3854729840d1b96197434c8c1c830b1cb416187330cf205fc706836f0f060e540c28e1b1ba239dc8c9835f178d06160bf82c31c1a1cb41b78395030a1cb4399867904c60abe1ab8dc484c71dfc3c1835f1b9e376410f85a4830b1cb439986790efe1e0c5e48bc70d32388c6e68e6e830300c43bf87831ad635946ca8d7c82ff0b0c396836f006235b47148e111b8e0d7c22981438e661cb471686790d2e308206cc4d50189029606f80c48107169c6aa406580ca0bd41798e1480cb1194714403180ca00c48b28783014a47740184065a1be00c604180a50f021dfc3c180311bc6069c0138361010600c46e58de30f021e0c05281a701e636d40a180e9003e009406c87a323c60f3c03b80651c2a452471483f10d32103418781590146078c0ea8df31cb9028e02680a3015d056625b84b90786394a051c04d0f921f3446688c10f661f6c02e8467026901960188dcb00ca078c0ea8e1d1cb9019606c80311c76020c6e58de30f021e0c05281a701e636d40a187a3232a1ecc46687d70f920bb403b80e9009a02bc09b84b7097614fc2fd8e5c8063036405287810efe00c4842806522920fc415781590efe1e048428083014a1e0c0bf80a31bcd05fe3bf8781014a1e0c0518083014a01343c08de11b7e44cc6f880d1098202bc3e688c11092131447e83e7086214fc2a685fb1bd901963bf878100624214032815982fe133c41a406581b21f143bf8781006242142308083014a1e0c03291171bce386406881a7050603cc3bb406581b200c43bf8781014a1e0c03280a3834e009c61e40658f8a01942308083009a37c46f08ddd2316130406882831cce1e84005826080cb1dfc3c090850106029402684d10302))))) (q (q (q (ReplayFast.packedGroup 6 0x4d245fc50b0b8a17942d448bd81e6079c0de819e9173067c0d180f70b512006179821b072a0d7c40043918c720e42330c6610cce1ce2458c303067922be1ff83fd0e7122b68818260862f0d7c18b910904bd0ac689482b09003200415848a989a6061a453c6bf0b81228631585a48e1b1c343858794913f1854109489d8ba61e5244bc39503ba060a448c30303e201ea433c1f110cd223e37a86f30c621702444c57d0a064312443c3e9086121fe37080c490fb004c219487989ae2142437c2ed0ca61bec36d4867862241ca42ec3590cb64424132485b8d76170242cc3590cb5215e2a6813c90a30c4437a4849821e08bc01548458a7e192c0c3480fa0ee0952400c801101d210e263818690831f0c35c483f8622036241cc41d0b4920861758821055920de35f8794906b0d6434a91090cb520c606d91d890571b04173482987f20fdc39c481f80ba441432d481d86220f4a40dc79720d1204606e8163007a0aa2406c6b70f5a1802402c7a50d6d20068d986948ffb051c32d47fb84ca1fde8b584328147015c05142c383ca0b0a12dc4c304b51fce02891208fe315948fc47a180a61e8230ec11b0c391fb603a921e8fcb01dc892417b85f205ea3f1c053236d041625d916081db03b408247dd8f0642320c2c0590309102e0ea840a8db3075436c47db85e6460a3ebc74320d50186026806080bb013402e4063809a018a350c7790d411a8e3bc86a28d3f1de434f469d8ef21a722d5c77b0b55190e39e8642830701cc0c1425f80a2097a042c07101090ab603a82ac831301cc0c4443580a610d2219c053086511ce03b84728863014c218443980a610e221bc053086d099e028826684c30144130426580a2099209ec04f027904de02781368273013c09c413b809e04ea09ac04f026911c603b8470869b1d041a645238e7e148a293c73f0a4d149639f85248a431cfc29042b180ea0ac223bc07708ed0e663be83988b5f1dec2d745ad8ef616b21cdc77d0735147e39f851e8fab0ecc81f47d3876240b2322c73d0c8918fe39e863e8c831cf4320434f8e860d3a3e8c8c711791f3e463886e8f9b231c44746b591aa1ad23e5c8d510b11f2646a87ec8f8f233493847c5919a22a23e1c841107d1f0642088308f7f210441447b7908220723dac8410fe51eb644488868f53222443c47a79112219a3d2c88910b91e8e44487f08f3f22e445347859172216a3bbc8b911211dd646f88a08ee3237c44b476f907222c23b6c839113d1ca643f88ae8e4b21fc44e46d5915a20aa35cc8dd0f091ade46d87848d6b234c3c246b391a21e12358c8d90f091a6e46b87848d2f22fc392469580a2210a32dc0ef009e443232cc0d500760aa232ac0572411193e3bd921c8c931d6486145e38baa42b22f0c7430ee9177e3a1906c84ef015c13b45c38efe1aca13ec05704f909ee02b827a84f3015c13c45378e8e14da2dec7810b7917063bf86b68b7f1e042df45bb8f0217022d4c7810b7516963a286488a7b1d1c29e45398e8e14e229ac7470a6914ee3a3853a8b471dfc35a454f8efe1ae22a5c77f0d61151e3a1876e87471e0c1d1439f8f060e7a28bc7810b85020e2308082806300c48d444758eb242d2237c057206d11a60188d7888cf00c46bb4465806235d2231c0311add11260188d6c881b00c46b443f1806235921f7c0311ac10f3e0188d66878700c46b84393806235ea1c8c63700550d8e3ce879486c322e440d434f8b121d6c3b6431783ba01441af922085870b0c09e82ef8fbe05e41e242c38bbe1edc1e242af8c2208420c3c05908910566141815882f321fc41b415981a2441a078c1db015f0d6436a4083a1fe0052040c40f080901be41c8856806b00fc843402d919a1f8a00ac02d002a45ec72a4015802a05dc396836b219200b401887810f0601dc0bc81e721de444c0d381a9037a009400f806f1b9635c471d8d991b6a013c06e80cd006a02bc8a48e290d320b342068081061e020c0ac87c3018a09f472988c109ae192c42491611cb902be00a817903ce43bc0378d99222606f46da80351b96013c0168e3b0f021e0c0d38025035201dc396836b0f0e1e243bf8e1506b20a040578e29058e0c2c206870f1cbe1bec61540af85da033487482cd23d101be00a802d02f2079c87781770e5a0dac864818700de02bc1ab80f0830f0f646e44179805a47b401683d91cd902be3c58789030d01be03b81e7222606f40d490ef00621e046b78d65235a35846b182ef009e078401a806f01021f0446787cb015e12ec8328d7880df00c416482cd23ca35b2016c01502ee00b40bc827f218e0a6c037417982f200b210fc45d02dd01be016914900dd0876013842c828707bc03d402d802a1e04396878306de00b40f381a7004a476c0a187810f06079c0d3802523b605dc864829d00dd050e00a802d0e5a0dbc3c0878303ce069c00c8025222606f40bb90c90e521ccc3c4834f00de1164324825281e3050c3cf406f806235d46b68699058635f2016c015006200b46b88e55053a00c46b8821f01be01546fe8e151b961cb41b7878b0e521e043c3877f0f061cd403780f108d20bfc1638025219606940f781cf1cba059c72d87710c3e15741ac90330bfe303a078c1770e5a0dbc8648e290d320b0c206402d802a1cb41b7802d053a0054396836f005a037c0bb90c9043a) (q (ReplayFast.packedGroup 6 0x2e405e85890bf23acc2b2805900ae015447988d10c0e4074384829f120e23ac12e886b1f11241e09f80b901620852303c0b9017a17e402a86069207443c05c80bd0b1217e42c8856500aa3f2447988d10c0f23d44898903120e3cfc27e81f50c0d3ace02b80551d6605347a04fc9817a02ec02c80570c961bd47e1d01d1f923f0c3288fcaa03b444480e8653203d444632b865d2055443e2ce88e691a302f405d805900ae1d642a386750cee1e5c46848f380ae1d741b6486b83fa23ca303c60710d6425a7c4c05700aa3e24754828b1f55443616c8336a217172c3ca510780ae0db2881c05900ae2206314867490d721ac44050ff8d5a1abc33750fb85da1fca057c14d015d1e863d08260a1f30e8416350f585f60982877c01d004600a481e8538a1d31ba4318866ea1c702dc05a86f6a1bf0fd424550dd8b4e06220f2c1e505fa0f12731c1db01de04f240ac1e101d6051446747db8a1a0c96201873886430bcc133431b83c204f2156c0530cba01dc34c821b055a1fcc13087db100e0c843b786da855b0c6c156881523021dbc8eb83250db50c6e18e831b1cc61b6a86dc38506fe29fa6f7c5831bde411a86bc38912f9434626886a908061232865c6b10f3e1a72417c82f0f5216b251ed0cb21a224ac0808a3ca1a303f40818996a197258c50680ff170143264bc867d12ed431e461888d0c7d40fe03f83b9207d42d63a6876aa15b140c850c7630e71210e421845ea11b164486250878c4a18fa83bc1e91bcd146e38f851b0c85127e1dc849ea0e71e4c0e581c90082025a836c6290b4941ae3d28892893f01fc3588785093d418e3b18558900b201424c50598da6189c34e50458826108c015503f83764284292421d8032087281bc58f1b1d40ce022809aa05b1f3445a48ad915a01827ddc7550c4e22ea7d9c6230e7a22ea7b3cf5b06b23eea74acf1f02b63a5279fc1331e6e056c74e4d919bd2180a2cbc597213516162c28d908d2f1a5c77bc7a70a3d3af603681709d6b11ac81a4e858b2614da73ec06d0b16111422f4e778232073273ac06d02e539ce07d81cc9cdb1d7c1ad4e698b9a15ec6b94e65897a1b74731c72915f9398635c87b50371397e31286409cbb15d472ac4ff0a41394e27e856b0a4121a63df88689ca300bc02e4e4f8d621ebc37e4e4b8d8e0b9a45bc8b70d61391e35887770c7d39163cf869e91ff12e447f4d0f9a1e1a7a714c77d075638a271fcf7d1f3606b477f4e3d8a1616ea3d8c7b10a4138ee6aa869a9c73364c28f4e358e761dac461888d0d6a1c643204e3383623bda718c307044e09e2717d105026938b60718297241938ae1808221052e09e2714c2a70d6620b41cc422b84561ce2712c73904560e92711c8731106180a710c07505d62bf270fc5f9016613e270ec4b907da10e473a84769c3718442fc4e1981ce13e270bc4bd07da197421c4e1581de377a709c2f903ca45d20a7c14f027538460f480c49c1f07ac0624e0d85fe0b64704c223057d38160138ddb207a04aa700ce011d7a0a1c7d94e0381ba00fc1544e01851e0a041468eb49bff14342ab83ff0e7137f62858d5a966717442bd8503166537d6312864291b323642184df39dba053c7644df18a9e1afc2454def80b2156a6f6cf651ece194c79e4deb8cd609f2239c69908e537a63d686b69bcf0c240624de5a10a15846f1c6bf0b85378607580ef1d95377e0278e309bbb012c0154ddb8c6637663b087389baf02dc05a86f29bab130432884329ba70e7484a434186020a6c19d4339868202d419c4dd18bae02440e74dcf8b32187a6e6c4d70c2d372e1d78b6a94570ecc5154dc986ae3cfa6e3c6230c81371627e85670a411dc63b8888a9b8717343ca4dbf8b9a14d26dec75d1b771e5c2a34db98a1616f2098c0f3033d04b60988019025936de20d853c9b6b101c28f4db38a6a36c639b85a49b5f14148624dad86120f4a6d4c5e70919369e28285349b4b1aec3ca4da381b613e26cfc5350e62426a6cec7cd1149366e3cb87949b331ac43d787029b2b036c04b4d938f4e1ada6c8c75b2135363e2e385050a6d362620d853a9b0f2184446863f0e3e147a6bec5050a751a8635987750d4135ee3b185629af3107c29e4d778f361e526bac06d02e91a8e358879f0d4535ce28185369ae3163429a4d6f8ec60daa6b6c2b9074935ae315854a9ad3172424085a89acf172c6ad4d658c5a16926b1c7631ac3162c2ae4d5f910618026aec7630b0215726adc1950b79356620f90909aaf21d46aac8630a41354e3da86b89a7f18bc316802a9a1f1dd43594d058ae6148407d81cf03ea1822199c5050b510cae195833299b707d466d420b8416080c0624cd1889614d2622d2070ed530be15c839e983b0c2c5ffc22305812ff646288a4978f07ec0db44f789ee03125e2c6250d452cce0928536949313fc2d74a2186120e748fa49b180a221348b790f722ea002c130490f80320932484c5c90b75227e072889e91ff0fb42dbc43306ba01822aac4d303ce155446985b7041617ca47dc1eb01ca0192478c04f0a9a0414840813c91bf00cc068829100c10216318854a806f033424b8037010923762e881ce91b700cc21988d986ba12a246bc03b0129235636684b491a716dc82248d18c621bca467c357026923362f08212918f1ce483b802b0c5a0952460c1e106be) (ReplayFast.packedGroup 6 0x1e5262ecc5d14b605f4685527583f607dc4dc5273822200aa938c38913ad2ff682c8bfd246949be39d86a324d718842d251b78ea22fda159c2b7056649bc2c680bd24d640f48db526f89ce174c3a387830f2a1e7415b82b3017a49ac81e908ca4d7007461e518f805604a48c751ff86fe27228fac0c107a50aae29a853707ea0aaa8dbc5d3094214d28d7c3af236d3626079812888f71cec39e8bb0856714142e985bd24d611ec23e8d890326063c8ff85d3083614ec2748123018a0acc8fa4d898ba614142de926b235e49bc0798d88a4d711f42828195033a49ac00b926f8ba6106c862853b0b2604a2935c19d056e14142e9802b084e49a6023853a9abf21cc6af526786fa2b7a932d0b51771498e3cf8bc4a4c30de460b525f86fe277292ec379182902f601180bca4b71d0c3cc8794a4b321c41d786b2a4ab143401551c98e82472469e4b5586f22d525acc37916b1494e0728201018949460f483a0a49f06340e540bd817a124a926c4c50b4a100c2494d058bae230c46588610f5a3412925c0e5039547a639f91e8a3430ebc8d052498a4a49163d38892a487100c1fa85a4a36b0bfc8da52418ec20da291fc3af23c948f61d98a0ea4770ebc91352398702332a91bc50f005548d634090b4a4671d7c3375231883a41b2917c4070b4948a63bc81030d361a8c41287210699427681a909d1b892d6e1bc8b5aa44f0ecc5095223a3da2ef26aac6a30d361c7c6aa52219aa606ea90fc7a70a494876311867b1c8d486631386a2a42f039c19f521587920daa909c2d9053d48463ac866ea39b1cfc8f291cca41f0df41b88a94a41b00ac904c50f0e71481e27f8a49213a147a53bca77070e2ea2902c50f1af547c63a091ed075e47c2901c37117e927861c389e09b371d0c6cd5201a37a46ea8ffc02101760b1a8fec3431f7521061d7884107c947ee05f8214a3f31b4c65f51f78ed61d3c5cb51f5858e02ec01551f386e2309a8f8d1a723cd47be1bc8a1ea3db0e046a751eb86da0f4a8f4d1cd1779479e1c08d3ca3cb0ecc50a51e38e761cfc5c451e183ce03128efc3af23be0e0468c51df8e82469a351c7790d4547762b290b2a3b71cbc2d251d983f637a28eac3811969474e1c08cc2a39f354c8d451cda34e2eca8e4c3af234d470e461876aa37b0ebc1d98a08a3772e045c291b98e7a469a8dbc3b3142146d6185870ea363114433951af8036006416380bf033d2d861bc8b60a35b2d8c1bc8bbe932715b44c951a983f606d28d3c7790c4a1a8a730c73f076e040c73051a58ae6159c5ca51a187660e9c503519f86f22d9a8cdc1e7042543763bc86a090931de45de42ad85d60ab2083c23f109103c614380f0807300e408340af850e02ba709c0511c25387e2648e1e91e3078c478431785f20c5a0acc2ed02b142f61d690bca1b7077c86e50ad8712436a70dc7472159233e0f58e1a8fdb078446747e585ea1fb23f1c4b90fc9054e17b87e2820b014c08240ed82a603b26b8c5cd1ae1461e2e59186a27f171c89f51678532459a89cc1ef22710d0606f8340a33319ec6e34deb861e37aa6fec5cb1bf9227e0f5889e8faf1e643eb51978f021e0c0d280270efe068c060849303da00526b5c6bd1ad516163cc858491a707bc4695057860e415a8cad17f231a025a8c9c48f091a14148c7c3f50a75356e247848d005210046ad82c4a31b006c00e918b8582030c24651898cba16da8c3c1950b7d460e262848ca30306541d2517f816a02dc1608029091945f618580c4836f1ae43da81b6a2f700a413e513f832a44fa8bcc6b10f0a126a8b6c31f209e0b4a8b4c1011ca5367e2be853491b316446cf48098b16156a28ec88d1011041e28e810680bf017c000800d11b109ee110827a9be337c42e148f586b223d233bc1470ced459e01f92288f430a5c90c443587d210d22dbc5b70f41458e26b916183e217da190c21b0641457e023812e94570e9c5154a47948e0eb4620515d881237d2719c3b707722bd20d5c1ab1c663dda749c1571d360514749515b8b9a14da8acc7530e9e35228abcdc70c82189464151538ec218a43375151874a0b643ee514f997a1024643514d8c8a40b681686fe91af035446b514b93e627e420489f4a283088c128513f8a0a16f289ec739105244ee31a802a86e726044b5837313b9424e1139092a273133c2dc85f6a26f1afc31b847f0a953f2e071820f042a0cdc19f85d10f363f2a377c22104f91bb637680c30ddd44d62b5856f0ae232b2899c3af068622ea87ac65d21e944b62eb81cea257174c29d512989fe147a6f4cde90c113bce30685a10be506ce0ea80d31bbd06ae0d981ab1de544960f191218a9a04da88ec76306dd44662ea8d72a22f169439b853aa2270d7c36c5039854e40e2888c0590e6e1cbc2b1510f8c2605ca80fc21b0fe54076179917c9f971b1c3ca4fc9817a015c02a802311fa020c2324f898e6e1cbc2af4f3f8e92417a785ce710ffd3ace311863e8cef0be43f446738cee1cbc3394e978902152a70ac1db1c2916de00980050b6d3a4636185a49d1f13f428f48db87d2236a489c059120f140c2af425d84ba42cc12e89070eb241a43cb8fc91235241e05e80b900b217e42fb875b0a16157a481c1511d2d23460a48e8e90d73a5c0a28e9082af056c0ab814d1e15181e133910902790976481910f0b22))) (q (ReplayFast.packedGroup 6 0x1cfc2048827093a0d343c2871d0d610c962008324947f11844248af1077228345614a09941a282423a808d070228fc39f8779076e1adc3d2810308c229ec5aa849b80fe126a5aac73f0cf31de435c87bf192619e459ec75d0a8d29ee39f83b70d721ed4081879b0f2e0e940bb8e6100fe46a463c4a3f876e118458d8b430e7e28fa529c5690ae6335a391c73f24fa0d3439187690a4128fe20488a494132824506d2432305282604684610e7e2ecc5bd8409114a0ee457b48a58ef22012350c6d10cdd16d603f91788b67424c6ad8195018603042de83a10e6247aa23ac08d16aa29ec3c184750d4222942d98a3f0b96366c8e945b387021d0484982a1251611842d98b25076216d2452c08d1412172c2628d5a8d4311d40468b5514f62294662874121260a8494584610d412296230808d05422d5453d847511491a863bc83b7237248643508cb10da219ca452cae5077246ea3c8cd9d22b919e65ed8343069917f657883b9158511d60468b5514f6465484982a1251611842d984750cf21cfc2fe83af1a9e16d68d386a321ba294c31086270da2172c0ca85b51a6117f62fe8bba8cf311d40468b5514f6465484982a107024a2c23085fd1422172c0ca8b768bfb1cfc2fe83b115da2b8c4f68409178a172c0ca81cd114a16f407d886309f614922fed0dd0d46469c3688621141a2eb42e581950b6b19e439885bc88eb02342da85b31c662d548c681a9025e29ec150928b08c246f423a8d4e8b671e5c262848d005246d4160447587661cfc150928b08c2469c23a85b30b8a477c35190dd2432188436892111a2916ce08183b305421e0c2308d9b0e7e469c68c8c7f0f36336c68b447588c20a841d9873f234e1de408181fb0bfa1e442d98c7f19c6486468b86b90aca1ed423a81bb00fe2cf2671c3b3234e1e0c1b88bd50d461d74310873898ff1de45a08c7f0d7201fc3da81ba8bfb07ec2fe846105420ecc39f91a7020606a48ca917f21261e0c671919b1b363b345a0807f18fd338e23083b30e7e469c94585bd1b721cc439b84012522338c24684d10cf146f60d4873f1092489c56191a721ba1a8c5d686d10c4248428c5c07f209e0b522dac08d16aa29ec2da4b778b7a10048c145b588c20a842da4ac38e7e2b0a5aac025004e462a561caf1175e2ddc204807f0d6e1e9424e4a7ba31a490c246822320f906de5788b7700fe06da2dac3b3070247a2152c043012902363c182a5011a366c2da83a49417282c9438b8894170e045aa408d811a48e24f0c371181d0cae33e90b4811b488c4f084e7011a0cac3bc873f141636d43a28a15075e1ac43bb838114a6457451c4a0b94162932195c77909ce0a941d98a7b1b6a0e943a2817703362b0c730807905ce4a041954ac388c24752195c4c5065529ee4f091bd047a29de53b8381158527862fe91bd13c2353c1c08a7a93c3139c04685fd237a4a5c11e89e12506284a4f0c23d0702278294bc2a507661de439f86b925271ed43e181fb07660e941cf817707762f1c1f28079062a0b9a8dec4e7011a46f49498d2507022e92949c73f0ef24a4c68c8a4d18f20ecc9375293a526282e1c08a0aa5270ecc1c087790e7e2e849378b70a37b46f491151f187022ef28dec73f054a139c046877923e246f45098a5314720ebc93751bd8ef21cfc1d981fb25261ae408187c30f6a46a40dd817700f20e8c17383bb23794a4e3bc873f17622de4937c6b108121ddc6fa51f189ce02348f88381142948a606d8094a3e315cc39f8ce583f60ecc67251d58ef21cfc5bd8bb3081220128dec31507c933963bc8de897471e9c2934b85880618ea5b0c38116c10a9667282b709ce02341528ba3237a474c5c251bd856e475415282a1237a11848f887410702486465e51f1a3c648645c142a58f2e475416c82a497472e8c6a78ce517460e045dd8a7b870e08f453d4ba399ca0adc273808d1746475423082a123e21cfc91451d5a3aa009c8c152298702295c1d79218a3e31cfc1db9228a3ab18a42d2824907ea41f42464ba388c2139c94582a1056a0adc67287451b6a2e8c04691e49b6b1e6c2e2927697471cfc90c90dd1b6a2e8c3688673047a09da6dac73f24324374368915317471de439f86b70f4e1a8c38f8bb7174615cc6da926ea39b41142d24d558a2606742de42a58e1e13141524827904e1efc3d386b90e3614925d6cbaf24322eb268bc7791aa933968e682a109ce4a2c046846119ca46f468b91b91989345e3a08cb3243232c435190dd0c421b4490891d499cb47341d791cd09ce023423091f12526159440d4ce399c6486467285671a2d338e68a856719c54a4e1509293237229748dc8103191a4a56204852710ca1e1424c52939a6e0a8452a92918ef21d040818d549b27364c29351f1a39a11848f8520189fa38ea8f8c2a123e1473615084e7011a11848e69200a51f1024747528d8f06376a8e6d1cd17794a2e1fd84cd09194a261c38a80a44f2ec491391b9177502362e581950b7a0e94395851308020adc93b848d0f3602dc060907d011a07340e5811504294a1e1b88be695870df45614c0386e2300a53fca7f06ea2d9291cd2391715333e27f84fd199d4a161e4839ea5070df44f4527f8f0649fa940c01700420b9c1988252a4ff129c38682e6a4fb1de493dc62524f341e432050cb8ef2189486552778f06) (q (ReplayFast.packedGroup 6 0x477c63d86b108d61e7c82c8d210eb241b48f6c78d0a8d47ae3618d9a97f30dc45fc51e98eba164485951e58baa1cdc317862d24e614ea2cac75d0b2a42ca8efc6c923ab175425a87dd03821b2488b457f8a0615fc29a51b9870227828d7c41f1429126e24d9193899e44e42fb918f83e20e8284bc6c9246139ce3a286c920d539863a287830d92175c1b1449ba27e126c2da4d9d8d9210942d24baf9a2240d467b449b8d92126a5c8c30f0de5288e3ae8826855716541554a118ef63432506c7410d361ac44128361069a0b5403c8e728f9f16742ef47238eb642ca275c77b1b3911d618f8700856721d43e7909683730fd424841b7846240f207ec1bd034102f607e8e6101fa16d407e81b9011a118436280bd036e11d45cd8ba508f613ac57882b30d8a02342e981b90e462bc2275c77b07621acc438903511122e4223ac1b9011a03f405e91ec8557046429e41b788ea03f604685c701fa14142de8d55227e13ac15540fd811a1d1c2e3918f0f2e464c28284e70b7a05dc89f81b9235e283407e8a11174a2ebc42481fb0e7a06da07ed1af0f2e171c28285bd02ee349c07e8371167a288a07ec74101fa1ed48d440fd81f603f46c7859513ad1ed63f787b5104a1ae438e834ca31f06e48c78bbca3271b1c93b4a0d8d8628328c7c1b923d902f605e87970e8e1b142e9906b098a124c0148027003a10041fa918f0b2a14d20dcc08d03721e5c2c89068a1170ed45004827904e0e7a6dac7610c6a1ce2391c74724fd06e60dc872292cb0e244b24a75870e29d2504ca0901e60e92644c3b115d5311657b8bab12d62f1e1d88cb096e70e9484583a095db030c8fa449b884a4932215c73b188906e604685050b8e16f40bb8d55227e126c0dc8aed05562f0c5b98a630e820edc69687791aa610aa5b9c7410ef20ebc64986b70f4634b45a88a6300fe2f1a576c1b9178602340dc849b227e0ebc53185c7084a141429d84eb0e8203ec2de81770ef2473c69641b989ce06e250ac6c320d906e60dc8381142906e61c081b8893b1d3464441b9811a14142e3913f1aaa16f4155873b093605dc3bc846107661adc3d187a5093a06e45e38b7b00fe2bda24ecbab08570ecc8d480fb0a76464c21583f5046a41f224dc4e716e6023489f8db50a0a171c6aa85bd15da12741d787410ef20aac24d8a4d0d361f346fa84070a6a15942c98de903fa24ba24dc08d0a0a171c89f8d550b7a0aac5b986251b6a2bb424e846123722ce463c807f0936101c29a853b0b26474c09451b98a0a171c2de817723c92dce5768d3c893b05dc3bc847b15ea46345b984eb14262ec423d877917521a6c35b81fb0f9a1e8c24e81b496e7284c0bb82ab16f22ea403f86b70f462f1a5b8c75f0e712bb61c08aed142b023489f8a1495db36d4046913f0a0a171c2de8d5509ce463439d81770ef21184155869b0d6e1f343d187a503722f1c8d48aed093b03ec29d84071be90aae262848d0052008c00e918f0b1e0aaa0dccaeb16e201fc24e81b9080e03ec29d4aed96e601fc5764db58d8e02343a38db5227e46e48ea91dea3cb1de43a083af0d6e1e8c8d480fb01fa14dc2c989dca3bf1de41d787410d7211848e482a11a5a4a4c53151d5870246e6046913f0e8e1b1c6da91b8a3a7171c282804b24d146e623d86c70ef211848f28a1517662eac8dc86b905424a4a8dec7430f061d7439c44758d8611d28ddc37117bd46d68438ef79dee224a8cdc4ff232b13f4669518d87660ec44f6517f8812481a8bccbdb23fa322286ec40916ed41ae3c1905e92bf0e244af5063871225aa730c4eb0b6938e60bb82a10749367627f8b769ab710246c34d17869622ea68ac3b10d6d338e5818b2d0266255a5e2c573180d28261d2928503411e163ad8738811b0234391c4e70b6b13142474475a48630f2046c475198a023436386c51a2a11d45218a090e460edc3bc8741011a11d42308bc50b6a1b1463486c50f1a2cf43c24bc58d8e2c9a504c3810e4711d45c546798ef228222fec2a1178911d604686c50d8e118468a867914ba1b1436186c71a6e17f45a58c8d076e040c23a45fd909217f233cc77919c6345c1da86791412023436186c70d8a345452a867919c61c8c68b4a3b8e4a2132391c07f076a1de439f846122f119e604686c70d8a345433c86c5147519e66718d17011a1b14361878d1902040c1da87790e7e19e435b869b0f4e20943914ba39746224a68bc08d0d8e1b1468a8ce30d8e345c6ad8a0308120edc3bc873f08c220126adc6c50d8e2c6a68bc6c30d8e2d0a671cce3011a1b1c57b4d158f2616cc8c04ce3811a1b1436183b10ef22dec5048bb299b70dfc4cf4cb183fa37a263fc1950fb92f463b0836c97771cfc9008bec975b142c8314b778e7e38e25aac73f16aa1ada5b6c07905ad2d563d39168811b139c0464ac386160e7a53dc335065a031251fc75f088a1562413d09306d11e161b88bd089371274835864288eb01fc3c2408d88ea46044138a43104e33145068827011a118451f8741093528fe3bc8ae516da2e041dc807f0e7a45e2452c3811715126e3bc83b70d6e1e94635849b164d209e23a9181104e2974506808d08ea46044138a15114a0ed43bc8a3b14122952452c73f08c227cc8a583af1149282639f926e904f28340468a09147e040c1db84611696323403f8d370f0b) (ReplayFast.packedGroup 6 0x1f748ee8e90a3d7133c24751dd832248b28bcd0bb138544ce286873891c70e2485d88e2a09b1a6c7ddc8631acb19342904cfba17626da53ec31f116d247e11b80bb20c116b643885ac8ee707f46c840bb91e600ac53e80ba8c9b03ec8554475869231fc1d78cfb2566193423a891f212e440c3a08a110d6e1ea43b9846b100a40d4203906d0f1a0d3c1b88bf68ee70dc45ed4475a09a19345088cfb0e824acc0db8d650d6a1acc45987750ee64b0c23a84ff1f760dc46104fbb8e821acc3ba8fbb068644ca7ddc6b30eea3eec899cc2b25822f6a3b9ca11036e1adc3d486b511661f740bb877308eb34446848b370da611d23b9c75d0ee644ca6b2c6c9085245e43ee818d083a35942d2928324fe02ee1cf80bb07a545e621486c9256610742d288f324fd41369598797213e1e0c95991eb0bae19340db8dbd209944ce3278c6f253e327a826c7dd02ee4134881c371180941363a08a110d6e1ea482684ff253e45e2826c37117d1193667d92b30c9a47cc48fd2b30eb2440c31481b7237a1f740c891ec8c9b4b140db8a110e82247c35a88b3198a2d2c6a68d431a1a309c18f875509fe1c0c380864d2265247e0db875d123e33146468d0d23ba413248fc6c9085210742d2891f24fd4b163cb8a110e821adc3ee87a902ee0d3c686864f19e54b0e6358ca5197e3324960c46b20b141ce6d680b303d241ca6d6c3a51b5a0e8295fc31f0dfd4ad63698d2099f71f740ca8cfb02ee1d040db83af256a1adc3d48d27257b4aec65751eda3da41b495e84130a294af6314906d208a11141108674a57731ec94f8cfea5731d6c3b952b78f2e0d3a95ac3af032a33ec3a092b30f061b242eb8d9b256a349c35a86b90d6e22cc3db87a91a5606540bb8b3b19fe0c7c52487010d321f4a95ac1b7195d20e63648838a56731fc5cd52b18ef2353a926c4cf09192e6e9588b9b173d478e31492ac973706dc92692b123c62e2c5cd92a794ca1adc3d492a68203040472e52b1a49a0e0468983af25621d0492192a18d6e1ea495492a0a56306dc66552af84464752826c4ff0ef61d0435b87a70f52148407d81010fba05dc952864f209a275c2ed8cf31bd2162c0fa880908a605b2956c44524654aae2358498a54f4a9c954c1770fb94a9e5248b7b08d62ef2952c4ff0b594a8e0e481cd01ae025a950ca49192611ac6a7529f89fe413267dc77b0ef233ea94ec71716ed4a6e3a286291bb128463bc8a10a4ff18bc316927e95eb0ebc1d88af494e70de41c38a72a5331d443a68be28853175c364801d011e10a48ef4ae9832206340ca862f0c5a41f4574927ea52f18bc5b9529386fa2502948c4c90bf14a1e26785f8a50b13f45bb5283844629f653e927ea50301540b84d5f8ada357a926ce73246b139c3ce51118ea21d3461041b7883e06da6afc64f0bba357a571c3b115c525962ea85650a7a04644b28ba9172a15bc4b44e618c4e1b4c34f4b9b8ef61de45cd4db192d20ddc5b241b78baa06dc282913f032a14d42dd918f099e15f42fc4c458cea19bc13786f295e7049485548d98f1a16920dbc1b70baa164446c85350f1a36c2578cb9f0bba2e5a0dbc5d5122206da574c5f7222129961d88af692bb10fc339449b876229920dbc1b70232126c092895c94fb02ec1604961871225824aecbc312ba259636b8baa92bb21245e1873b188923b61d88af28daf15e42b6895c836f175429e91fd0a7614242838e6115e2126c4768177036e08dc125906120fa02c427c41b79786212439884fb0aca1cec57488c323ee06dc88186d70d1a25941188243207925961c489328daf0e2436b41b7a50206dc91a896491db49341d081e9039106de53e824314fa23b40db52818d1a1a145da4e619cc22bc624d85d50d86169439b862f0c5a14ec0888123024a23bc0154ae990e61ad41d88af115c64134574527f805649de0c88b72a4e7081c0e780d502d949be8428562a4d30e041b8837f12fd49360e481cd01ae0852921c77b0ef2342a91cc5dd20b9480636485a4a3cb0dc41be8a92a3bf30f425a51d585fe0b026cfc6b310e2413224dc5d50936141489f81950b76133c8c785f91b3e1094658c3f50919126e8ef841f0702175424d91d51a2615fc66a82ab136e15bc68687790e822cdc1da8cb08557175415551d58e8217548ea85650a6a14f428181190246479490083b5165a15bc4ab52018aca14d428184fb0ef61acc43892012472242c826903d02ee423a900c5dd0ade41744c851e599e615bc4eb51d58baa47541da8b4b16a22c6c2bf846b24622cb28ead1d50ef61d042ea87830d6e1eb4900877b0e821ac43cf85d5244e48e423591e50f1a490c2bf8cf720b2427c677524399f242946f481fd13b947962ea87450f2a47946f45239992615fc63752278ef61acc43885d50bba40d43278d9108d605dc0fa81c903fa04644c852019a9e15fc67985dd0c0147563bd87410baa1e0c8f583af1926353c359846b10e240d467c89118a06367a24dc49b0baa1b2425a8911075e48043bd86c923aa39cc3a086b71bd21eb491385dd23cb17543ce857f222e04640fe89aa9223023c364891123c948c62ee8d5f206947968f285a4a44f175436484b50c0248062b2853d03821f728fec5d50232164c29e51d58d8647528efc41f1a4e2cec1da877919fe126c3a085d50f060e0469691eb1a56)))) (q (q (ReplayFast.packedGroup 6 0x2cec0db8c7f0bae1e0c90387dd02ee1de439e891f0f5234ac7228caf149233fa5a5cb29129e15ac2fe4a65981a0dc45d34877a3762dfa402c08f22591f46282916c8f871f348cc4757a56a34aa2f1c50105570d0c3ab87d0836f4ae40db425d83fa1cfc6c841b798fe02ec3e181b704ba340c1558c811a6e33a45d985010bba1d0482e42ab817631fc3e181b71a0642bc6408d3719d24a9c4e5425d817606dc1d88b42836f178c3e18805036e31fc95c82ab10821cf450886b310e209745de8d4d0f2e0dc459e8c2684bb11ac33c9035175e327c5cb879706e209745fb4841875e2992155cba50e7a284435887770d6621c43a18b7b10ee31bc646864f06e237d40bb8bdb080e1d741558b4e8bc706dc40287c318fe1cf45088d111a1a2cdc5cf8c750f2e0ec4358877706e245746028ca504bb1d7486141b7900a1f0c63f8a11108206dc3ad90af1922097495b89da84bb178c12e92971695097639e83b10d36218c95b825c992336ec64841b7a15e06da439c56f1c4640d20dbc73d10ee21cc4eb8957036e26aa75ac501247121ce39e81fd245e17742b78d910c060ec44418b4b10e63ad2917ccf3165a0ec433c8af3193d21de6378b1b1322177443b4841a15e201463f884090ef0ec491a48419a2226dc3cb8b3d06ee3012402c7c318fe2844917887725721cf44028b1b16962cb494f8af6900b1cf418f83b10d721acc3db887125062014679864f1c72414a402c31f0e7a0ec4359887108d640d44028679172e101c64f82ab06e226ac0fe8840a50731bc3278e390fa521de63f922f173e0dc49418876a53f14042ee83af20b948be39e92b9245d4a5e94b8b26a45f42bc3e18c7f14224a7c9178b1b16962cb44ab92a788d64a862b79230a45f1be450883b1255248ba94fccd5166e26dc1d881fd0ade37a294bc5750bf94a164e5837f1765097685785e313b60974664525986461a2437f4e4587621cf435c87b70fa61a642144cdb99b62e2a3e1d2b90f85288e03c8e4490ef1cf45088b37136e07f443b487b86fe2e7a43bc3b10d6a1ae441d87b710e91f0e3ee81770f06175c9038c7f142202ec5118d3b168633a468183b10c9e21dc43d87a906c21f0c35b8741176642bc43a81fd139523b61d788ec9447288c857873d0fba05dc63f8a11250a2cb459b8af724b2193a942d0af07621cf450886b310e24a145cf864f172d4a161b892830c9e49fc5fb5283980a49fe3ae927d8b3a42ca91ac1fd0ade3642511c7dd02ee31fc508923524f9210642083bb06fe288c4c0527d965a2cdc4ab856f0c9e17740fe8e22a46b1cf43c185d7240e0ec4917c6b10d6a1acc1b0883b10e248b443a81fd136e193c4d54875863e0f9443a87d2a45b34443278cf6a40f1b146cd51f38c4a1a7a712c7831c4a2dca8eecd95039529c62e5819516e60e941d0801b00420c2453885b38b9606542d985bea2db172c0ca8d670b76463c943504d8e6242ca7f6c77920f2421a739c7b7112939161d8916c9b331ac43128e449a2b106c8fe4b3187622cc2405c4d91015036602c80d899f713fc6b245fd88d61024894920710ca05dc3cf85fd07492ff65518385132d2f1e2049284836f14040db4ba5875e2b8a159c50105652d3e3c18b73074a00945a742b38bba0acc3274b9b915e061a5a7c0290a2a08aa574c73d24f92aee2049129248a19122fbc55d0abe134c2fb4a719b2a23ec0e54953816e17e205dcc7f0175247e3bc8d149217039c061833c920b143483049018712254a471c0c109f121d61dd82a1073d06de1d89238817702ec27388e3017706dc43a80bb0e7632bc59d8d2714220ec4359887125524aea43ac87509ce21d4471ce7301761d9c3ce487581761d9c5cd81b710ea28446628b4b0ae61cec5e390bb13ad21d60db80bb0ece2e6c48591dd0fba05dc4718901120a13fc2b9929f1f7621d2485c1b701761d9c5cd8a111216329459b85730e762f1c67d490b836e02ec3b38b9b1422242c5938cc90e760c7c1d88d990d1a0904555490b8ae613fc39d891f12162c6c4dec3b12099242e2b984ff08d648c448590bb0ae62ff439d89bd12ae07f43048fbb110926f62148bc70da226ac95689d2923f32445a7847587621acc43892a9253d02ee23a80bb123e2e9469290af048226f41c28ac0923f02ec6a7891f08ea2ef248fc1b7142242bc6628b4b123e275a05dc475017629c45cc8cfd215e09044d68385157529c605d8d1308ea2e7c0db90af1422329459b89b7123f1cfc2ba8bc688530c7c38088b307621ad205dc0bb1a5a11d45d58241215e2b141a7c385138509763268e5c817711d405d841d1ce610a436492350fba16940c8818d0c5a2ba493f891f15e2097205dca11036e02ec5a88ccb07621cfc95040bb88ea06dc05d8b8b215e09044cf8385155502ee50884750e7e4a9c125834f23ba008400f8023017202ea1a7ca11215e09045388783067247cc916834f0bba242a538ca9d070a26421a7ca11245a177439f874508d629c42ba89ab12ae0ec41a788050f1a48ba485c24b252e2ba4485927e94e34a0c5388ab9063e3fb2941d283165a0c8c7f6528394220c747f68bc713553fb63ad85890e723fb42868490a45b1cfc9168b1b13220ec43b9c5750ee548b627f873f08d641742d58873110618042ba83b112ad47ce56e91ed870a276a8eec24b24fe) (q (ReplayFast.packedGroup 6 0x2d663b0867096ab0e045e04b29a3e21a1c3bc8b5910822cb43a7842a93671de466249018bfa31fc5d28b55136642ec48049b396aa284439e83b10d3642ec594838913652d565aa90bb24e12d565aa90bb18f51f6e28687db08092cd61bc8be8896712cc0e54a718812324a259c5d109661e522fec07914e233fc59a8dfd1ce617f45a48d0b09fe37f49218cd28bfb29c467f8b351ce601e46fe85fc9cef1b3c3ca4e7394e22cd46654dfd8bca37f25e3c4f100f1236e25c88da966b161403c4a7199fe39cc53845fd9a2617f46494a71a562332c5388b35192e4ac464985fd19a62d2259acb35178d39ce3eb80789c8b26441bb8bda9c7306348c745ad8b5a1aca712ce7305ad388e1bb8be89b631d642cb4d9f89b617ea67fc4e500f133f605b85fa8b371e642cd909a99f71d742cbc7990b2d335e3bb919899a7330c64583b121b92f1e6698bc718e5325e27f8501193913b627684db01892b9e4dc857119ad02ee2b680ba836f088c85840bb8af2268a03cc1b700f202ec5738b6f87022eca573d0bb15cb0e244e54a2386f2306a4deca5312cb15b464b41b780f206dc05d8d3c92bf04647424945a3d649ba046c7791b3d01e60468078927b1d7c39c88778c6644ea03cc1b700f234b2135c63504d619d2046c38101191f462b48ce08f4b36d4015472b8aee24f22d9c5711385023603c872b0b66023403c8caf175615dc8bc45b38b6601e4395caf317551b5e20a853a8b6716cc3bd80790e7a32bc5d58b3b09fe26f22d9c07918fe33fa046c079036e2ea4579887680f31cac03c8cfb0b6615b42bc85730dae02345de46d795ce2b948528944811b01e42d985790aca023467d873d036e288c2ea86d7214a140c29a891f1112101c3d292ab12b11b5e2b6873d0dae259468a8407123e2dbc3d292aa8b6733ec5de85b31446429403c8cfb20c516ce0468cfb14461684578877b0e7a2e5c4208d91244e07f468a896a811b16cc511808d19f601e41c085030ec61d1c7128195214a257a2d9c5b30e570e0403c45b399f6288c3e88b9e811b01e467d85b300f233ec6d8808c8b672cbc1b1c19519fa37f2046c07919f62cbc0db8783032a172c8b683a1074a36b4395918f03d216fc2d981cb011a12ac1b14db18fa22cba03cc87700f242940db8cfb1807497c5e142d5a4d236c203cc1b7180633ec5e1877b10ee01e40bb81b717860ebc3bd873d0d6621c43278cf880f30ebc2ea873d074a2d4415086b90f6e0dfc16a89dd00f239da601ce2319f638e443b81b724d242943e88c029c7306dc5e14e2390ee1d1c0db8e230a061d8c71281951a25388e43b81b70fa2344a67ec5ef1b5933ee5798a22966b0ec459a4c91845e08fc0154c898ec209c4319843f0ce92ebe1bc8a84944721dc39d81b718fe28445d785731912210491186b511860cac6508ccd070217f457b8bb916f61d842738bc11922288a666c381173d32861c0919e99132ebc64490bb0ae6284439d869b10c633ec1c489b699230eec4134c89a1760ec463dc38912ad31d61bc8c2698e30f4c188830d0ce52ebe4528ba5a1760e244cf4877817606dc69e81b710ee2d42524cbc306e230b243bc1b71a9e06dc5d288770e7a4ac41d886b310e2344c33c8c930fba05dc5248e4509ce354243bc1b716a206dc43b8d4e941b1d8c1b64877832a0e9415083a1036e4ac45d288770176172c0ca8bc3075e28348e48679068611846498c2d1212461c1e4850b252121de0db8baf1a4a2ce45d2873d256231fc67e8877123e1ea43ee8177149239142738d2897f310245d1915c975f2e940db8b51036e1cf463f8bae977714346ed4baf9a9e344c48f87a7215603ec08b8e5d13b92e960db8cca97330de45b6c38116b92d661d8873d0d6a22cc343903a96ab0ec43438ae893c327845d44a238e7a1dec1d886b510760c7c51183e4965f0e045ac4a238bae0c7c39e83b10d620d8434d886309fe07d45118b2e969f01b422f4b4b881245749229128944707d448f87a909fe17fc95285ab085205dc34c8a2303952cbe29080fb16da44b2594c4ff1f752c5e15082d095d71dac82a8e5e90ef349459c887718f126862bb8569134121de1d886788bc70de41bb899c88eb0e244b841b788ea06dc05d8d1a88eb11d40db8d2688eb4ae423a45af8d120c8c8168e5e88eb178c63f81b708ea262c3bc873d19fe338463d85010d6611ac43885ae8bc706dc23a8c7f10ee47a42f14a65804a49da2d7c5af1c72469a4c5c3af1911178e59d86250ef21cf41d88b170d36304467085e3175521de43b81b7167521de57581b718fe11d42eb927f0e7a1e0c90383b10ef221dc532891f0d661ea43ba8b17165205dc4c54b298e862d3c1d2875905421d5c8f94b1797f22e62575c4750ef206dc58b8aeb163e2ca44a783af16a92c5e39e891f0f4e32bc6708bab22d2270a4c5ce45149111d663f873d036e42bc5d284750baa2c5c48f87a925524af223acaf3174a42bc63f87790e7a06dc05d8b17076211d44c5875d2156011c1b682630a8e09c43cb8757219611ac2148c76962f2cbc58b8b4b163d11d60db8c7f215e2e9439e8783123e1ea423a8d9b257a05dc83983a09317333465089ad18e213f42b590dc88eb1de41d886b106c21ad441d8d2b10ea11d41d8837702be05545dd8bde88eb1de44d6899508ea262a5d2caf3036e) (ReplayFast.packedGroup 6 0x253e58f894f0ae6252a974cb25167215d44aa4b1f8af215dc58f408d89ee0232939c11724e5376e3a48ddaa5cf18c433852e58dc2170a971c4890b514b8631287770c814b7e02590a09b47129c6d14d998e7a3662532ca6506fa0dd45b352dd85760ad403c52db83ce039489752d985324b5e1108276a5ab038402a81f100c94b4e1fd90851bca18c40c352d1860e0312967c4b907da10c2966c1db026d215e0f18856a59718ac2e152c781a20182254c7b9095123be47792c700ae0dc41b688f8a5930324017881ea58f4b1c490875d11de0dc447c52c7870223ba327c17d0c9d257e2ea895ea58b164c6c752c3883e3a427a0c35706aa3d02960c72f06d91ec63d8876aa20f1d8488352bd883e41b295dc66b1d5948968558252a3530ecc8d4415986b205623f8c1f50fe1463635d922491ab024446a4e6f875e46326dcc5c51b7128462e58a109b4f171c6d3447b8e8211ea2cdc75d0b3505063c0877f1cde050484280149c0b00a470242c3809e0b0a12dc2fd04b54ade39e8d909ccb01dc7325145809e45123fbc65d0fee43d270ac0731c294ad639e86b4a56716941189044a55b03948e552ab8b1e456a954c3b1063e0f92953c1fb0c0549ae036858b02e10d2e34d88630a422ddc1a5840724d622ea952c0bf01821bca686ccf31a4e1774686529f85320db28dcc73101f1035606a8096883318b420c85a49bfb37f47f183e31f352d6e8dc8b5aa52f1d8c2af511ba2360052949c29706cd4a26397836aa50f09b41e852838b0e3e2293bc6690e7149c60f883d0a4df1d8433a50b9a07a42e401552698dbe1b9c163526783ce069a932c02b03220e82899c50d080925a63b19132929b45644a6493392d20e04499525f837a496e1d081e91b59490e12692398442283291ac2a705a148be1d38ae09b7317946dc51d188c647441f74c5f8efa1de462f4c498ef61df462452278832141c29d52258dbe170a904c75f2411488e08b82149423064c508520f85fe0c142e1520785fe0afa8fdd1fb0ded47ae05f9224a3cb433c1818336a3a343b48e882cd0891477611182c4921f009448750a187ea00aa47ec8fd002924163a290a10e8a3a1448251c9817a101267ec0b319f946ee08b8170a34f145407a90aaa33f28346b79195861a09e28bcd2870b7545a618886f6a0e741cc5a8515d8a9a385289fcc65077a30b289dc62b0d8635ac2e0822320b944a61c38389128503c60a680f0a23b0e1c1bc8a94a18f172c86351158a1e03e2863c5130326431c92685baa18f172c53985bd091a064c83e4c97992e465465150c3831e16f285cc111032203e2831d06320c142c63ba869ea15b2a541de8a98a0e7353c1538c64a0c7043c855505d8b821b8c15f5055821e00aa418c1f1222901160228830a05b2cec59b85dd16593ab6187827894eb0e0453a4a7f94fe0e049334e858ec64822739c5d5207a00ac08885369aef17446bb4e69a2c644742f84c03980638e61c090629c0344443b54dfd87b20f6c7c84db7877a261a540c37f150136a64db85dd1355017e029805e9b3f1d9439c496992d242b49494933a15a0e1c4994d759aea0dd41bb89409aeb25fc1c28a929a17178c5f34cd387120de41c3893498ff0e244c04c7b831e16ea5e3ce0105260a3c1448eac96ab174492d4b2b81ea1ce2594c0b70182085258ec1eb0bf129fe9448bc291ab175c46a4a738b9616a2532d20f1501284628985bc929b1d346774913918e479453f48c7870229ca3ccc571133517f666389d90ad633d22bfc379130113de27b85690aee253227bcb1d0ae2252a257c4ff0b590b565ff839e811b2c94595856b12a900865e3808d07020082046cb29004228442fe808d177a01e42e8862505aa35cc29e8bc1080e1a1c86391f685ab1894532874700f217443c18123095e140c3b185351226101c89e82d50cfa1a1c5da44af90921cf45e0868723ee230c1b9c8410d690b5631f905524c902360108a11233d022e3b3838906e5008603c84f1165228442fe874700f21e0c16a8a65004239a428187630246244c4634021895e353c2fe84af2562284457a8b290e7a01e42e880210f3214f2010ca11095e4ac401085fd01161cf457a8bc30d9e2ca43a380790ba2046409184f70afe05dc04685350f33101c83c8df48aff17448ee44f78f06184c03c408b80f214140ca8b7300522d52010c5fd165201e42e88db700f217442fe82d500422ca4045818d038213dc2bf90c481170e94849808a8aff141c29691de89ef1e346cf84f681170db439890c4804301e40ca913f07422dcc1d2808b1c72179c0108de68967080c0de8dac85ab17f45088b29095e12cc16a811902dd12ce03c820905a912be03c8799165242e403c85d10f06496c36785fd096612bc2bf44b380f217f43cc85d10f06496c59486cf0e8e12cc27b8195031a367a046cd4f09f60dfc4da808d131d25a6856896896ab174489f8da90b752ca62fe858d00f1247e05a80b307a512ce03c85d10f0636b410184b289ef174448f81bd0c3d138e27184f68d3b189434e4a1195e617f248fc4af0a7917f65e385fc92030c0c1e945fd8bfa24045aa8b29142217f44808079114a47c448f8ba587022bda48fc38107621a1c39e891f08561e9c1c483870e2e1d3c290896b15022e5c07d8587041235d2594c9010bfa01e46fe8b2916a9))) (q (q (ReplayFast.packedGroup 6 0x4ece2a2815102754ec60f48e66a75f0f64769483f8cae194c76c883f1dc54eb6140809f04ca4eae1ac8ec8a7530f74766460783c2013c1af800b22ea468c8d9800f04cd002e004800b0c0d4e9e174830106063b3c76a821b06be4e9613391091cc54e8e0ea8ec8a7433b541a8891ea73f1944770538b861a36146c0802527161ce4742875f04f94e2e07480250a7e0c3402b866304f209f413f8351273e04e43f0907f109e1ee49c58ed9240a219c87186a9259e3b6a9c5c1ed09aa031407080c727154e7e7648151029a3b749cec45d1d15057606380e501c211447668e8b1dba3b840ae930a80271a4c16340118022004c09b910904c14e6e425884d20fe43dc09b800f04c1029602a80a4a7330f6c76a435d852610cc1ae926ca72f01d417a91749d030bb41798ed31d023b429cac4cb0c1a17e29c8c3db1d9937764148ddca5ab195c77050f59d9a439e1f18ed2a03f12fc96a8ede9ccf0f6476a4887910e116476b4cb18526018a411c075203d1dbe77086fb0fe61974260845d1dba1da43488899223e43ac3b747f3850a3b823b7c433002643d2193c4a11961076604e8653050a4074403876f10de1a4c34c8edb03b2421210cc4531db1077e37d8653050a0bb410c800b000a086c768830905820b1c164839d064e3b2c41191ab00c23a2c7338edf0986077c3f94e6786124b52437c86f0982130c76c8edf00b2399c10d8ed1061223ec9c24e678df6194c14282ed04c24e4c403876d0d2243ac3d98dd387124c2a3f9c2ed00a21fcc57e90e70432086c39482c91da21b6c6e990950d262dca456c653115a399a0ecc1d101564e540728ecd03a607649c85395899a016437d8653050a0bb46f38ed1203a201c875876f0f661b6c349928b09423b5c46f939388a63a2a9c8cedf0b723b2a456c001001622b20acc1591d914e3e0f584d3088a18542fc538d83c23b229c5d26d1d151fa67648df30fd14e261ee8ed4a70f0a6413147bb909a1eec6ea800700c14e161f18ecca7071bec769830303094e0632e83e9098210e29bfd0ab26fb011c0954a0387620ecc50149c5871227125bcc3af16f1372e1d38dca92b325641bf838916f1479e8f38bb2a6f715dc2bc8ca6a6f3162c73a537798b20ef4610537598360ef46294b0396060ef458a537397ee36dc2ba85771a5936de6db89809207240c753814d1e69240e0b08902a6e30de460852e996a22cec2b98b26929f253c974536fa19225fa9b6c7630ab9430e2e590c2a6d719f42154959931e0e044ac536987d237529b2c4d526c94d9e3a287490442094a9b2d2bb0cd600a40c35363a29e34c29b0c049025d399e17d828b1ccd4d7e3dc8062a6bb0dac0f680f8a6b7463c05e52e783360e828ecc3b323b13d9e36f92e69e833d047b34d57874a07b41cf4c4189fe355c2d54bf797d20ef461d48d198820ef45fb486b8d76483c371870e82af055c468886aa6b3112c2d2434b89fa0d2a9abc4fd0ad21482564c6b70f4606d20d5c1ab15914d5620f8910a46b17342c68d78a1971d9c49950b18e7a432a82fc6cd20bd205e91a82a72162205a9a9c271053d3b0e32b8ec290a71a443b68806892f17142dd447187da12e424b847110a645bc21941ff820a07fc86d5351821a16040b85307804e144448493070b514c6e98d802aa69f42ac0239338a69b102484342db85b645da4e7c67d139d4d2e8828138a69311042af53478b7241ba2f5c5eb0189391e3118e469bdf0de451245eb8bd637ba9a2cca90af226629a1c5730aee26ea9a0c02504f94cfe187829ea67b0cb4136829e9b5336a44e1533b8d8218c42e1533985720af412853378da61bf299acb2b005548d61d592349b0f361c8e153338082026a998c5d3084a14d2997ce850055461e2409186a31f07bc8c7532d8b9216a2995c58d08594ca60ed81d303be3cda993c79303954c962819296a6471d1c3c085c70f2903563c982e6807700ec06a53218086365216ec2dd06714c7e47e83f5002935762818d5ca63b011c094931b833a0e8298cc4d726114c5e39f874112b54636318918ca62b03cc07a85bca627175429d53118dbe02128b5c35522d5249e4978379124d4c3e9788f9ea61b33b44e8856b197945ae17c8264886b09948b58434a5e30f8c1ed8fe6a3131cc41b447fb8cae0be43fd4f158ebe09ac978802a9e2313048c44d4581920182697c5d30a792b3e3438fec95933b7478881ad1e291fde1f4821b09821fda563cac71a8a2b2c56d867b15a12b1e6978acf15921a045634acf8cfa1a1c5674d2f8d0a1a2c3468d2e9a8b351469c86831a61351633f86891a894c2e148926ca6130c443794e9b8292056c0af8e9a845708ac15f48b983da0e7445c51978b420682791c22b2129075e0eb8f22879f465c1e7515b8b1a456a658c4c519610e6e1a3839aa60f07bc0cf48d182aa07d40ab88d09ddf01d40398eee90033b547648ecb1d9e20047685305807e094c12686cb0b494c0e113830704ed4c0606e8214a5ff13341fd8186a5fb26c421992fb801a004c3f952f983fa07ec4944a4fa5f2293c0fb89c2a5f307f40fd89308a930c142a48616a5971af496552f7890224225a9c37907022d4a301c5dd0c054bd601592f3821642aa978c633088e19d291cd239233d4bbe34392ed8e7a38d438a871324f14bae08f85930a712c7e3c085cb1b35) (ReplayFast.packedGroup 6 0x198c93b41ff804e0e3c17c82e901d2002428980f70a1e3b242498ecb1db61bdc325866b1db207fc2fd8ede85f33b3c00f82fb1dc600242658e8085e70bec2a6865d2749096e0c28ed8844f089c09a421f9d9a07543f693a10269052e14192c681df0c148e540a3900e43ac42787b30866001c031405da1ee0c82028d2571dad00b60a58edc801f0a2c7704009801e002474580dd0ffa3b4c0b78034801f4e74004cee100123b3c145800f019e3b340f381e91d923b2c76a835f233a096c18b907f000a4d7a007c00f00123b3c14581d1005a3b6432b92fd05f23b540288227043d00b68ce802c80a307a476681471d9100b60168edb00ee0024767828b01463b7c00780511dba017492b883e80bb01dc0048ecf0f6646ac8988e131daa07b476488591d9501460048ecf0516028c76f926d0f6646ac8988e131daa07b47648ecb0a863784966402d80123b3c145800f03a211442258df31dae49b401987b3005a19dc771805105e63b4435680ee80a337cc0048ecf00a2074487280731d9607b402e467785160bec45640efa10a088c2d081d1017e0b1c1c7819b1d9606240778ec8801f0024767828b0142028c76f84bf1db2003c3d9840ba4da09862288df28147002476781d103e207ac76486771da901763f48ed4801f43ac89880ad00123b3c02e864b04c209940078ec906be3b540f481f11d9a3b7c205854310dd017689880a300ba3b5233bc6771d99028e0f481ed03e23b347648de11dbe102c25d853f25fe3b6a02ec0a1015a002476781d108a21fa2004c05d00123b3406e919d1d150026004915d02b6017602e913101463b549c8843504b5053e06980d11d9a037474540a380ba44c40a78009043e3b2476c80a31dc608846f547fd87c60f6476681e91da9087e0e881ed03e23b246f091211dbd017600487b3043e0174745421f9dc2002410f82971da5087e068930a829f00240a78e8b052e3b4c77080d1043e1ecc985421f829e002474582971da60d4410f425b83ce3b2432d8eca843f44c473381e903da3b343fe8ec8829f002402ec0dd110e3b32004c05d21f6002202ec0dd21ce3b32004cec9043e0744745919d00ba033c0048edd275a053c113d07f0f7249b209dc1491d99017676681e91daa07ac76f81e71d9602fc02e827904ee04ec32583511dc6196c26182fd0fbe28ec39480d104b5017676681e91daa079c765821f018202fc05c8d7f1b06089c76883a3072a24dc92989e507664882004ce8b028e00247718221027500267458147019e07448b590fb00120004001914505e20bdc9cc8ed310a63b42004c147043e43ec06781d1275e01740048e2ea75f4674026821f03a2033c87d881f21ca3b2c17e81ed1da94eb676e8543275d087e9d68ee1043e0a3c76953ad9dc20a4c745413b817e09e495d8ed904ee0d4432581d1275a3b7c25f8ec90a9a04ea9d7cedf275b07c49d650e7843e439a9d6c1eb27323b3209dc13b270b1f8442781dea33b0534764516b8982114476c425b84b63b4a0efc54d086d028e0ef81e91d9a028c0a3915d910e3a2a0efced503be3a2c0a68e8b1daa0bf49cc8ecd03ce07ac7658edf09860a5c51d80d11da5028e44382210145221e14d90e6814707c476f84c303da3b2c0398de103a202fc74580cf110e45740518ed8a1f70d4405f92d68ffb1ff47654e2d88963b5a51dc0ef00e607441ab9144910f0bdc17e82f11da23b544298ed290df114476e48538f420f2470640a380e63854051854300663b7441fc44d1dad076602c80c51bce0c341818ed11d9e3b4c03a821b107e03440ec90fa8ff713540c347c5815a027c17480e715aa061426584c51db23b8c76d865107da087c745876d9d9205341ae421f81ba037c14d803f043e0aa2347c0dd270910d61ab8ec881bb037414c8ee108a63b6421a845d1dba03744438ed50ed21a3c764854506ae2a4c95c8a868d1f0d442298ed91dc210d422e8edd08b23b5c1f480dd110e3b5401f8221244a3b2431e81e127661f7c3f08725109e1a3c6ea864b1d5a3b8a21ac0dd1dc209fc1478ed3007e08847158e2d244a0b9422c906c83bf0a6c9d740dd8eda077c21a827f1d9e3b8406e805508b23b5c26584531db20fa43e28ed120ee0c2c76a88fb1dbe3b2425f835f0ff51f160ef84cb086a09fc02a87c5060a4ec476947c59d9e086c17982a109964ab447d81e903ce3b2476f8ed51d9620042a1835f274a1a4c8ce41df9dc23b3c771865305f610d413f885308ba3b7414e8ed30ed21a4444c90eb0f8a45ac13093ad1daa077c349886e90a73b8421a86fb0fef0a74769476d88ba3b72347c7690d1d10d676784351dc6214c769803510a63b4c770865305f605a476e8ec905121da41ac8265100e1db422c86531dae1a4437c833905b2114c76887f71db1214e770865305f60a1437d845d1dba3b243b4835910a6099221acecf14763b4c21a8ed909aa4ec606e8055276203141888e66886b3b84142845d1dba0bb432b84591dae3b242a28359086928ee18280dd0e120cfa443c03f01ba28ec15481691dba3b2418681e900aa4ed40628ed9096e151447d88871dbe212c0f1907f27660d4496c4a3b861a07a406e805504fe0a6c7698ee1276a031476c84cb00aa3b8c32886fb11f611742628edf1dba3b6c3b48541259e28ec34853b580aa03740f4830d02fd)) (q (ReplayFast.packedGroup 6 0x114c745844b1dae00cc2288df31dc2061c29f8ec901d2007c00481351dbe078c09b800120fe031c06887b9018a3b4c031830105163b3a09ac061000a3b2400f8009026a3b4c09cc89101ce3b5456a835f1d9d04d603084531d163b84764801f0012053c148800103aa07847668ed501ca219c0ec8ee2801f003c7674001804e01840c3853f1d92001c074919d026e00046ef4061800a0d447648025018609f4016c3591d9d0016263802d20fe1ee42298e8b000a3b3c0308ed3026a37cc22683d51dad04d60a7930b1dc10146228844b00a1018600482b0800b114c745802d20fe1ee43ef90f7000e04d40028ed301420b0a002c007001e0012028cdf300a100160028060826b0a0c0a58005800a097a016cec9004e00246c28d81026a3b5401680ab03c607540ed82c31dbe3b347658ed301ba03dc74581e51d9e0a0c09c81870cc2039416e8ee282733b24074853f0aa637cc09c41e5813a0c340f2402d9d9203a401641359d9203a40f0802d826a00b41308e8a805b037422a802d1d990b0e76480e905860c14180830305fe3b8c7678ed51da211447708653064243dc22987df1d1637cc46042efa2120c82161cec9000e03a400f8009018a029406380e31d163b340a381d5026a4514000d07f000212a20f2c01f0012031476480e9004e00946c28d8103c607540ed8edf1d9a3b2c06e85551d1602a413c818704fe14fc2a98df3269649b20bcc00902f23b4c0f28ecf05630c040c241e59d92078403a804f000e0d7c1ae84b709a613540c08edf1dc6491c0f241799d92078403a804f000e03a401382b11d960c6c76d82ef1d9e0d7c0bc82c322ea0f7425d8ecd1dbe227c0c9906482f312dc26984d51c423b7c0bc8ee285df0ac476580f71d92078402780251b0a360405482ef018612dc26984d504fa388476f8ee306a205e60bc81e485df36046c282b11d9603dc054831b1db601d40138025030e1aa429f84bd05de3b8c1a88dea86370ac476580f71d92009c6c28d81099a0f1476780a9030e14fc1ab82ef9d92078400380e905de0c6a1e2c4cd06bb3b240f0800701d2009c1af82c310660f12161d143236604f4422832085633b240f083bb054203a40bb867703121684261835d1d9e0ac476d90850d261fcc40042b181d23b240f086770312001c03a85a109860d74767835f05863b7c10d80270d56061c29f91a31cc611b415846aba71e4ea2261c4d3099a3b7c2d38eda86bb01d40038ec903c2013c15081770986060483f8e210e52009c012835d1dc61aa432586651bca3b8476d86fb0d321b6a354cec903c2001c0748027030e14fc1ab91a286bb0c3c335835c8987009c25b84c30cd644540c344c3896e3b8c26184bd1dbe3b6c84492d28cef1f9c8d5844b08a63b5c74583d591be3b821aec27d030e0d4429f8e6285fb1fac40987e72366086c1af87e50632097a17cc30d1ccd0b760ec8ee0802712dc074802509aa135c2688ed91dbe3b6c2d390db07da004a142c009050a0a2c76980a51d15099e00f8009018e472a113c87d04cd07fe7e58ecc82bb039407390f4815319943368738802711dc1c78012800f3b24174801f001207fc16e8ee3004a0be4113827d0dd2031413b815d1db202a4074800700d63a2c0a6821f8012449409b8edf0a7e15142fc8edd0c22087a056c00910ae04d409e8edf0a7e15142fc8edd0c2204ea003c2e9004a0be4113827d04ee09fc325815d1db202b404f87e120fe213c3dc8433000e018496c8e8a85eb039407380e11d9a3b4c74581472615089e16e8ee302ba3b640ff82f9015a03a40048d851b020d44113864b0cc61ba418b8e850a263b242fd8edf270a215a113c35105f202a404f82e901d2009413c827f05ea3b4c76482270d1e3a2a113c14d044d0bd600483d485bb057476c81ff05f202b404f82e9004a1b4417b82f11da23b4c17a8edb07da1e8476482dd04f20a6c7458ee1029a19441ae42dd810a09c435d82dc85eb0bf476a82e900120f4c0ff82f71da21abc1788ed305fa3b54368815d05f20d943378e2a82bb07fc17c8d851b02057476d867705ea3b8a33bc027004a37ac33586a90ed90bd617480090ced057617c86f105ea3b540ae86ab1dc60bdc1788ed11c1a3b4a355cec9004e19ac3fd850f271603e217ac1ff05f2009c6c28d8105fa0bd47718ed10cd61aac3b6ce850ff505761c786f106a202a40748ec902ba3a2c06e8ecd029204d43ec91230eda13542698ee31dbe0bdc86d8ed1073a3b2a3b6c2e9003e002407080c482bb1bc4764835101520ba4074801f0012053409a907f0f7206142638ed302ba0312378c2f905d200940048deb1dc619de17881851da507fe17c800903fe3b8c1788ed307ab1f1477042eb9dbe436c76d41ff85f20ba4074802503fe135426b84d11db23b7c76d82eb04fa0d44764854d10ae420496742eb83fe135476c84d11db60fb426b8edf05f202b40748d851b02192c219884722460bac1c790db062e03dc76542eb83fe192c2688edb09ae3b7c26a8ed905d203a40128009058e3b4417a8ed507aa0d444788ec883ff0be4056809f05d2007c01280091b0a360406281ff058e3b441758ed3014a038c7458ecd0cee192c331866b1dc23b643d083511bb21db40ad829301ee3b24003881f1d9519de378833504f107fe17482f91b0a36040ff86f7062f) (ReplayFast.packedGroup 6 0x3b7c0078ecb00023b64032853f0a8a3b74308805f20de3b6c2d087e280cb0374745802d06023b4c0a78ec9061a3b540f083071da201d405a800b1dbe001c07480091bbe04fc09c8df280c3135c467405f899e4d1a016c00b1dbe00340078ecb00023b64764804f000e007c00488fb09923b3406281d501c23a2c0a3802d0a7e151476e860d0be616e476d80770f8e1ecc17a8ee0805b000476c800700bd003600f8009018e0192005c00b1d9e00341a8802d029e1e84769402d801e3b2c030800d06a200940058ecf061a09f45108ed100ea192c76481e300023b642a6804f000e03a400f8ddf035e213c0828edb02924b6c766400d80163b3c030830d1d92078c0008ed90a9a003c76580f7000e03a40128d851b02215c3f0884f005a468c03a8077001a3b4476d8439073a192c905827d0d5e0d9439c402d80023b64133802c80c3002c76780011db2007c0048ed5086a0184063814f1da603bc180802d9dc64e7c01640619daa000476c80e91d9210d442b87e1109e450c0058ecf03c615340278007004a468c9cb800d1da210e4183864b04fa35bc486400ba756018476980011db20294771865d015a3b240f1854d000e03a4016800b234502b60008ed91d9203a417f83031da23b541af82ef10ad02960308ed31d92078c0008ed90a9a003c765800701d20024182826700e6377c8d180a5027e0d441af8ecd1daa038c1e58191041d01ce0078ecb004e009403a80771da201cc76d40a580c23b4c18282671d92078c0008ed90a9a001c07480ae80c33b240f180011db2153400380e9029e018474580dd1d9a02b477180a5015f05246ef40a5804a01d403b8ed11db6029435680a6815b053c76481e300023b642a680070cba1fcc00940a5801e3b2c1ce938880c3053c030407389a21ab4163819d09250186764800703c602ba009c9b125f610e2007c013026a3b8c0078ecf1d92076c0038009060a099c03080a5015e3a2a030c1351dc63b240ed807300023b640278007096e134426b81af1db63b7c42783ed0a9a10c2009cec9001e3b3c1ac8ed3026e003c76780011db23b2400f800900263b5403084b7203e03140728e8b0db23b32030ced3029e04d47718ec903b601cc0008ed9000e03a400491a30a7e15342a28edf272a3b72009c137029e04d4771800f1d9e3b240ed807300023b640278007004a00240a591d702f6018405691231ce214fc2a685451da20e3c76f8edd00260b1c34986ad1db60fb423b85a10be618449d4414b9d92007c00484b7018a03840728e8b22263b3209bc14f026a3b8c0078ecf02ee46e476481db00023b6400380e90012030c188830b1daa3b441af839505fa01840c484bf0b423b7c2fd91c70a1e46fa09ac00f1d9e3b240ed80011db2001c32e84c10296054c769814f0ede04d4745835f026e3b520a9c14b0186000476c800f1d9e197476481db01d2002417f83031da23b5410d93a7072a0d7c179853f0a8a054c76f8edd0ffe448c77981888297000476c800f1d9e1974764814b06b200b20a5cec9001e3b3c1ac813580023b642608ec903b6001c039804f035e213c57e90f7001e3b3c32e8226805b000476c8ec901d2007c00480c7018a13242628edf11e23b6a007c0011db23b24074801f004a0024007802d018e053c769830115aa03bc03d827d098a3b8c76f83511db63b8432888f0805b00b47648135060e0c341808ed11daa3b4c1ab8060826b01cc76481db000e013c0bb800f005a060483f80011db203a4012800904fa0d448d1885701f214fc2a28edf0a263b74264860d0be500b60008ed9003e002426084bf1dc63b7c18792ad00f643d2007c1770002003c0bb802d061a04d476481db00023b64074801f0012132c9568ee1018a3b3417a80e10f663a2c8988147043d04e63088214826b0004133800e815b000476c8ec900e6076c07480072346151476e854d1dbe451409f804f23ae448c1ee81831d9a06a4157406180023b64764807303b603a400391a30a8a3b742a68edf228a04fc02791d72246225c0d483dd055e3b32016ced502ee000400f8009001e0c3c01684b7018a03940738ecd27123b4a016c00102ee003c18782671d92076c0398ed9009e001c074818120fe10d442b8edf09ae02b2007d1b90cde001639b80f88003001400084351da90006764804f001e36046c2800100c23b3c09a8ecb03b6001c039813915fa1ca48eb91231dc219ac771802d04de19b4332864b000a0d4407480270032007c012800927060f2c1c7920d0152144c0c486db09861a4c84285fb05d504e6016800100c23b3c137801f0012031c0bf413581ee02a2016c0051d9204d4016413786060c247698ed1029e0a0c4114135800a0d440128655260609dc7698ed1061a053c09a8ed480c33b241ac8004801f4e4c764800f029a0182007c4b7000a0d440128009001e02d4770829105163b4c56a8ece801f09fc13b800e80c30184050926c80c312dc07480ab1d921ecc89881370a7e001400484511dba3b842a18edf00a23b4c148806109e617e2030c7b321d6028425b8005003e002406280611d9e0c349688ed51da204d61de817880c3000432580051d92007c004835f203a3b546f38ed080a33b2400f80090271000676480e9004e01840c3853f08a2114c7458df3000202ac0508137220a0142000c02700c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28e20d8d2e81431cbc3988d58813f1af415e9045114102763458aae810f175429b8457262501ee0c785f880ef0ec495a407383e217e2037c6c105721702032c481114d018e35f86cd00f101863c7878d0fea12d202ec1e7215603cc07e404d8ef61cfc257402d8e5e0da2009c6d30c4e205a008c3111c21003e0698060801b0c14384833c80170fac23940098dda1bd426885c0800305740004007897e447c21b40018016003476c80590002001c76782ed00ba3a2c0a7804d0012131c0088ee1018a0c2c7688075002645d48d5800e802700440068ed900b2131c00480c506224e3476a40119dc6003476c800b0002001c76782ed00ba3a2c22880111dc222ac37d86530db9003e46f8e2c801b0034005c0ab001500360038ecf25aa0004176805d1d160a0c0a785b6801700040038ecf00ba0032003c00705f20002003c057000201747458009225e3b6c0058ed9051a001a005c057001205fa003c0571dc20fb4000814f00ba3a2c00480c509963b8c32886fb0f763754392884f0d221ef46e940019da60004770400385fe4432000c0090002000c76780570026131c76c8651000e3b8a001c0010012194c32b8ee31db20c1406c40018002015c7648ecf001623d4000805d1d16002c764800911e624640a6876911ca3b74001816a8017000402b8bd10002015c02e8e8b1d9e3b24004814d06b223840b581710007166410990bb11dd000602e8e8b0526002c771805d1d16002400080031d9d0006007800b1dc6002456a84b708863b6426284c90f8a3b6c76f87a100ba3a2c1f68dd5109e1ef403b8301001236146c0876104e200b4000917300c6033c09f81fe801f003c7158ece806708a413c400f80163b8c02e8e8b0012000e17d80031cd60314768800f203a43ac3d980331db213042db403380ba102c745400385f601747458009018612dc00185b704b5000e02e80031d15000602e8e8b000236146c080331dae017e1108ddc80bb038402f8ee300aa002402e80071da5017602f8ee300aa00248e5805f1dc6037402e8ecc80bf3b8402f86510431017e2298ed909823b8402f84591dae0fa4219884d21ee019476780e100aa00243b78ed300de3b44144901c80df39ac17f82d909c20cea032c065123a114c76c84c100be116476b83e90866213c02980dd1d9a38c476882f7274606bc0a78e2b1da501962298ed90982017c22c8ed707d210cc8b780530da203747668055000219cc01f8221005618cc33787611d921e8498190d903aa3b4c7688ed5029e4e5a030c2f122e9017e34787f680bb0c449c44051861619ca016c1e31d91004e0048df680230a0c0a791ab1be649b2006c1591d15000e0a78ed30012016c00781851db2028404f8ec9233a000c2a68edf00f6015c1498ecf0cae0d64051826480074674764814f1da6002402d800f030a3b64050809d013e000c76f807b0992015c76782850cae00449cd843280074674764814f1da6002402d800f030a3b640508003001a077c02b86571d9d000e425884f20fe1ef489280031961003e7458ec9029e3b4c1808ecf05160c14771865305fe3b4480e90eb0f66200c83f83031daa05343f6800300c5003600480c7029e3b4c0778ee3030a031476c84c51baa0fb476d400b8012001e07380ee8003009c0008ed9001e3b2c00384b7097e12e476f8edb0b72122c2729138800f003c7658ec9000e03a400f800900163b7c02f8051001a3b8c03984d7018a03940a180e11d9a3b4c7458147036500360058edf00a2003c765801f001a050c769400d80023b640168ecf0cba002c76f8051001a017c7648007003e1fcc00981d511f63b32028c05f005a3b3c0008ed91d92001c030805100ca3b8c32e86071daa0c0c1848ed31da21fcc80e8807109e385c9c08edb0bea3b5a028c0c300be00b4767800b1dbe000476c8ec901d202740a78ed300a20c1417f813d1dc63b443ef865d00b9019602f802d1d9e3b2400380e906220c2c76a8ed103c20d7c584406180be00b4767800b1dbe003c7658ec9000e03a42dc8edb00ee01840328ee306223b540f0808680cb01840078ecb00163b7c2dc8edb0b42017c0168ecf00023b6476480070cba181c70e8ed50d320c2476840618186017c0058edf1d9203a404e814f1da6014418282ff027a3b8c76887d91ce2019202fc02d1d9e002c76f80011db23b24004853f0a8a3b7402f814f001a3b4c061860d00a20c1417f85f31dc63b4432e83211e16019202fc0011db23b242a28edd0a7e00b4767800b1dbe001c02f81d51d9a03740308e8b1dc60a1c788405f9d9200b4767835900023b6476485451dba14fc0058edf000e03a402f806f1dc601cc030813b228901be02f802d1d9e000476c8ec9009e001c32e806f22ea45bc8d9822680df002c76f800f1d96007c00480771db6133c2dc8cfd0189017e0058edf001e3b2c00480c300be01dc76d85b90bf5017e02f8ed3016a00b47678ec9009e001c074801922ea45148d9813f00de3b8c1858ed10d2a09fc14182a91d1501be0008ed9000e19743f9826480bf00b476780011db23b240278007060a0bfc7718ed10cba01d48788320805b00b41808ed3061a3b5402f93a880cb003c76580011db216842dc87e31db5017e01683071da201d400383011da6053c764804f061a3b540f081af00de0c3c77180c30016) (q (ReplayFast.packedGroup 6 0x42ec46b491988b222ac2738299044200fc14d827b1c62465448c90bb2512235c7488e4b04c524669449304921b1dbc29c4903834603e247ac3db07c63d1a026c3ad009923c6450843491cb482c17348e18f021ce4466c5131199237e132850d246d2336288802a9183230460c8387151523061bc8375159522b64568375070e289a456c9e306f227a2455c03f05324702129c03f04a618a498248a18802376a44ec2210532225e8ca8e31073d224693f8a7e910f15a42b98aae90ff07a4109487d8ec208848a9866f04a618cc21a48758ad2332240acab506ea2fca3ecc5df24fe09ea0b4c387124504e656d831f14dd00e643a803881d73ebc1ed90128073404c01c83db1f5d00e68b38349053204e44088f73027e05a478e902901d620543ec91010072116480a4875853243647448e870eda08848ca916710de42aa439c3e31fed21be3b091530c5222bc429452d9f5e3e8c32e8f8a83c303d48af41dd8a5a41c20edc77b1c8d075e5d48345189507563be8c6483a7074c0ed81d503c23dd20e9c1d703a6077479641d783ae3c7a415c2b910551d5e3ab8d2284af415c12b83688f3315a43cc486986ea0e1c57f8b3d16991f1e3e38a3690b718dc31c876e90b31d1c44e485786b23d72429c055007a4cd21d4c3a913e1213e5cb85691715213631b84890a9d2116422884d12fe15a44b9484d8ad615dc5fa484592e22f742b88be6907f1414289812a906735246a8867b1a7920be66585751a59208e39c90ab01ea377240fca89152615cc54247b58e821ed40dd41e387620c640f1481788122e8c0bd48138a82150c7ab48078b26028a2ffc56502dd0b0e39e8fec809b13fc0be877d009a38ec2ff82c29007483c90b47f78b1605cc3fb806d004a143c132919e9003107422440af8a0602bc2c086f10ede0fcc29a47ff89a2122a3fec5ed26d91fee013801d025d1fde0b78173007a04ba3f9c6eb01091fc611a91cc8fdb05f427f839b905e0e6a3f5c0ef061a18423f4c22d047600aa3f3c76321e635ba3f2c0c91ca11f8e2818dbe8fc30e244ad47df9aa20c8c56f47c7877a28a23e2c1fd03ee28b23dec9bf03f624b23ddc86906991eae3d58a7906fe24fa3d5c38506fa258a17ac2f50b751e961bc8bee8edf043408e802a864f171c19345ad867616b2132c75f04c9077e25f81de8d2b11f498342df804a1a52010c63d004102b636680ac85370c0414d41598ebe05620dbc2df036d1db601f9386801b039c00646d78ba61b5a394d0fd23a11c960178d448de3160499246dd898a368a36dc05725a11b663b3894c8667171c199428b837a0a2a224c6bd11410fc635d931080e301c477741418efe1cb439986ed0cea13543c0908526120052018c7330e5a19bc3c4878708a619c4151877f0f02139c24784f1088a17c4234870f22361034217803102824524224869908a2119c3f883f08d570ec443a46978e7e1a5a354c6bb20b91a5600c90c685571d0415542ad89820ab2347ccd31ae919de2a585c109aa45f232ac30b0d5a2ffa308c73106d9181e091811110ed17ee46681728be710242b98d868b9f4a7410f45b98c460bf433d924502f516de0a28f368b5b01e4366906a8ab31cfc71d4555882214d22a9c11902e914760be85ac899f135c37941478e7e051a261c4450ebe140c2ac44bd81fe1ec2193cda7064e0cca25bc1ed034512be1d9869a89531114249c75f188a132c91941af8e8e06ba239c40909fa03fc81f43c5878a11bc1cf446da35a0dc41c08c28889b328452444399a9235443698d4e886f1d7c2af4435a5ea046c85542d7877201fc82782d6886313c42cf440b993e15dc4d543ed8b82152c18586f487d7174c29a43e9816e02d437a86f30efe0c5a1eac0e304290d161a283a906990f2e0ca8b7280670dac1b6830d00650f16186827c86bf07b41e9435d8c4605ea19dc6bf20d50c8608b81748637054c9214307a156046c13141ff80a607fa17fc02d0ce10bf62b3928e85f70e4442d42f987620e9c4f842f78e7e364a17ac19f034a07bc2d4400b897a002a00dc01b004a04aa06bc121021e21da04cc0d701310a6e14d827885e7011c02181cc85e30a9c73042ef8d361c6431f42eb81ea495216ec5cd023e14dc283850919210b1e6ed87a4845310f43b185030e8e1084227839326a22834114802a85870eb46a990bc856303cc0d042af808248a2145c0f303ce0682142c38117550a0e289851120c1099e3cd818284cb162c1ad426196b6278212fc0c3060a0bfc6f8425b8d7e3a5a113c029057e0b141859136843f15cc21542198c7201920ffd36909821eaa0f2c025003209420f1ce250c8107662c58b4e83671b143cd85ce835f1e6c6e141a98d764c448c6856121fd060e3bf8da483034acc1218d3e82ff1b8c43f417b881218fa0bcc7170e2638ea0aec51d1cbd056631984470cdd054e023803f02e1053e015810b2449052e2228880828f03fc71d4137a26a04dc2bb85791929050e9a19344827b133c707413b8bba21ca09cc2991c0504de89a8cdf226a15d464e41358bba33da082c105138226742b389a8820b04144d08994820b15cc4c940fd81fa3cdc0a68ea881fb056c0a48e9c81df1cc41b540dd9b163634910405f80ae017a06cce9b1205033e2819330815f16046b940ad8f02172405240ab8772462a052c7490f29) (ReplayFast.packedGroup 6 0x3dba075c1ff1eb1032e311867b0c7d01d64668071857a0e92034c73d2439014e3c9854b0b820c2c115404f8d9210942e99116809b107c2c8909b0f1a1e3c6d9403f8e5e1cc42c88d58803f009c00f8107215500e65788baa806f152c472400f85320884026827900aa00fc455807508b209ec8ca9289260a042c01587eb1c620a6c2298405001e480425284a705ce098a007c453061a088414c804d232a00dc03a88111156116413d9289260a042c13c80bf113a045c0cf8055007e00ac1f3919f023e0a6c17483511d5a38c422e87d9027e235c03880eb0eda112401c800f009e0f8c7d48769051e04e2027cfe907b63e5a007c1d30872014c027800f0ed23e42029c439052a1bec0a785691bf9013e3b48fea801f013c2608dd50ca2212c8b7805320fe003c065865b1de100e622c8299006e01d4408845d115604fc3ec804d04420a6c8ca8ead04f609e41749289260a042c05f889d022e067c18680eb00d200e2075c247158e03ac034d2f11f2a3e8c7bc8ef91f4e033426085451c29013603a88ab08b20a64110803f00aa094c08581170646098c02686c700d202fc01592d9087e1d8443e92150e1249a4273815c80d300fc14c832304c6013436380750442116412988ab022e01a427084e70db62b540aec8d705cd0136455822105321164129815d04ea00fc191826300ea045c085811f08ba1f6407d936700aa248c1dd876111be21dc01588e104b210fc3bf90e90d8219bc47886d1111e01bc15082c909ca013469e866b19d2340c68d8a5502fa357a026c3410cd60e1c39e8ac5157a27ac0268aaa8cd70e1c54c43418e7a34b46898a6318ca013466542c985920d041cc85a79aa20f763448ade87331a1c3458adc868334f41c38acc85930b2469d8d3d18921cec62983a71c9d0b2662482c920821cf434d86b30f9a20b432087210732318a164c73d18921bf445987af111a218435886451456291c20493571925096643b802b087e19bc265930882bb00fc14c832304c622ac03a822108b2094c08b810b023e11743ec8069102200dc12c805b00aa4c0c3d0827721b202fc061830f073e237c43b802b02624cec21f866f20861cb420282c909ca235c46088ad0b4e0f740ae86870fbd05760db815d0682151480545a7a06235421a0c15d20010c8e03a82210532116412988ab022e042c22e87d9102200dc01f805520da425c50a86bd048e235c1a090930b4e09dc86c80bf073e237c0158131087e20544568a150fb2091c1ee87df06460c7c219c37914cd0f7686c87d90cd60f740db843306ae30b240ac45d053201d422c8a150442169c45582530216015401f802b087e00dc46f824721b20d043ec881510a610cc1ab902f1aa1214e14c85a7044222ac22c8a1508ba41b43c68253048e1f64429831910d1214e8188ada8b4f1164110829900ea22ac408906d0f1201a401f93671246169c95d886e8cd73e5477d81ad1ef5169e83687930f1a1af450a909722a6132c27c93191b9d059e3b1855f1f121cd409b407584420a640b3807504f512fe235917e89770c641918b4c89731cf439f8cb489471d3c8db44778b1a173429e4471a07a14ea219cfe30a8a3f8214accf706462ae209bc969265d041609b810483ff07fc2a685431ff907fe7ff8545201106de0ff837906ea2ada0aec35703fe0f640db8a93184a057414a41b78e9e06dc1c3856915d62a3a0ffca87070e2fd20dbc3871509059e22c8299044242ac12940379156116414c8221061a00dc14d827b232a3ab493f81ff1022059c0db8f3b07c63d4a0dbc1b7158e112421c83dd8ed237f20ffc299006e09ec1108075a32a116403a41b79e723d741ee8f50829f32ec6638685154d034e3698ad880eb4a248559304806f116414c822104a600dc40890aa806f015401f822111560a6422c8253029e248c13b82e9018602fc981839f0f4200dc48c864b061a01a40db904301a6042c08b81310fb221dc01581d30cde0f9c202872d05921394157843300ea07fc79d407580e211c403a80531e9511c67928eed035a22b2069c8ab123205ba03ac0d307ba3d747ab8f5500ea3d120ffcf391e523cc4797807580ea07fa219c4331e560334772443381a6032c773405380a613048b842c989f21e7425184a5014906de45582210532053c491803f04ee030c48c93670cda199421f88fd10a605ba0a7c03704420a6422c8253115600fc02a90d910fa10fc97a40379232088414c845904a60c344558069007e0154187866925b2132c1b590ab102200dc836909708921e343c984f92632187a01bc66906d619ac187822104c6485c16490bb24fe132c3258867029e03141f381ed0de61a4c3bf86c111e2223c0db8471006e10ca238c4711ebe12ec7b14471897e12e47b444339e420f8c78f4037806e3d2c7a48ee71e9e3d342d38470806f00dc2198f651ec23cc4774828f0ed206b44f44037806e0f8c7974037908e00dc1f18f32806f4644738803708ee169c775491984420a6422c82531156059c855430d88b222ac034845309c2139c14c8221007e015448c8253142a098c48e830d21b20d9485590bb055e24b4384887c925b1b1c11082e710fa031490a9268923b088414c891912461e8413b830f1239248e3b0836a923b116448c8a1508a600fc14c82630d8e088412988ab09ce015443e930305ce))) (q (ReplayFast.packedGroup 6 0x23846a28c53070e2af454c8ad9153a0e5c5664d3f84e61d8469f866e9ae709cc21f84349abf13846484d59801e05aa054c43f0a2a02a204ec4f1013933f653c8ca78ece29fa629caab0d1632da04ec09d16e21a2c4b2c965194d2dc654f856d15411b962d485170dca325204eca530ad215cc04e483f8ec211145b88c52866f0e6427083368bdf01cc1b543378bde09d419b8761073213d406281f106d517be19b8d590bde01cc1b345ef8732111433986e70bde324219bc39909c21d841cc84e709ea33f43a483370c62463436f8f6703521b6c1868d7511c2091482b433799fa0e6427a84e71ab21d9c6af859f020a29e43b08d8117a209d413980c51b0a0cdc9b28d7f1afa20fc6b9802a9afb1d2439c90ab238a119a41fc01d1af90cde13982750e92357c1cc8a790ec200c43378739087e4a2c4919127066e42ac1228323107e41c219bc337192a42ac2df90709b0b1d243b087831ace1ce41d092e701ee145400e843f1afb0fdc6be4d83a0e23a4c6d44d8199fa0e6427a84e71ab21d9c6af859f14f21d8431a863306da19946bf90ab06464dfa6bfc019043a35f6154845e9acf0f1c6b34d7583360f241d04d67879203126afcd5f088a33f46b3866304e61d246bd8735026e48146b9d04b26fd357e2228d5f24dd359e22292331abf1cdc6bd48e9803a23a26acc4f10731354e3a78d4599d21a2c55c4d3f8c6610d2584c127161134de2e98d2f9a5e14dc29a84150edd34be2e9850711561dbc213853c85f30ecc17c4d238646073a67eca792195338619190aa996308140b94c958f261e3c38745ef8bda17bc734440b881615a42b8899e992313d406245b38b6633842bc89aa8b6715b42d9480f8a0a203a629c58b04ca20247c4850b0cde458c6b745538412154a627c67d1a8d29ee07981a4873329ec33e86871a8e29e41cc8a7a984b160c0368173040a22e41368a0c97cf160c0368bad841205ca5d1c5e517592dc613284450e6e202493785ed04ea22e25a7c22f047e2d3c0154b5b8c6e152a5acc87d0d352d3e0858ebc9613044c015461f90ee49ba0a3c4fd028d17a62e2861f0bd222e257ec4110edd0bfe3b08303060a0bfa578c27324dd203e3a3878123a6203a55ac8850c112abe3bc8d36954f1de46274a938ec219c493784430de529ee69d868d159a34ec53c86811a651eee27e81030f76148253cc761149309c41b6461d8c3a42aa523c2eb16e128ee3358a2d8a1a24f2515c23f13e31f7485589e581e604aa030c47f00c11f8e244806e897b15dc25e42dd8b1e0b722bdc57b0fc527861dc92b4936312242a544cd8dd21bac06240858dd243a4266808481bb01fc06e488b91161dd48f949a98a0624f2197c329065e03124d0c0b520cd239614f82a511c9129e25381cc88e307940d041e380fe078a00bc01708e1264e00b91e082cf005c0b348e1802e2382466c017119904de00b8136921b005c48648df802e237a42dc01710b502be00b80ae9047005c41147e9802e1fa23b7c0170edd19de00b86768fe3005c3f84607802e181a21ac0170869258e00b8a7a85f7005c17d4229802e08a216ec01705b9027e00b809e8507005c141413d802e04f2175c01705d521de00b8876927b005c49e40d7802e035a163c017058d05fe00b817e92b7005c897494d802e377249bc01725bd004600b80108bd7005c2f5492d802e4c6a490c0171a7d247600b920c9237005c78a4919802e4bd20c0c0170301245e00b9264922b005c9294905802e42e247ec017214123ee00b906291f3005c48248f3802e39ca276c01709d9138e00b84e29017005c40548f1802e44f2477c017208923ae00b907691d3005c702420b802e082a473c01711f5219e00b88668c3b005c30e48d7802e4182062c017018922e600b90468057005c01548ab802e40f244ec01720851aae0fd86aa90fb13f42b48fba90df16fc288918290a71d240c1484b8d0e1024429884a90d31c542154857822e37422f9c4090be6214e38a87171dee18fa425cd5b23851a5e2bb8146897f0a9c3e943978c4a11ac27f8409097e4a3c34b8865072e498a40ac4fd2369168e07990aa80cb1afc24080650b4618c443c47d99ad2461c39b881480eb172c00b81950fb2359c0908074902b17242408065117216fa3f5c017119a4b8c01547d9832a461c1798d6d25451db639c8391802e0e42393c10b0cd7005c64846478b9220da309c017045e324431b88e08a8b04cc6e044c181f60a62253d267039d12963bd905a87cf079c0de820e868310541f54323802e048482a430d84e62d62174c14d1d890b2674f815b1e710a6e0a681491d550a66389871b0f610a5627e855884f30eb428e425989fe051a10bc5c504cd02c62e38d7c80b31b4c95f4057a0263efc32b900280ab1dec34d402383fe3d6a00bc01701620de447c401781620e1c01180570c22016400b85650b32245447791072176085c47486d9076607ec4758241122e246c33e8e0b26d5005e02b836d00464a0402a81730e4e23bc85d811f002e085a02cc05904a7162c94b40b181622482011c0b111ce0e2449040179f92016402a8023002e117c27286130c8e10b205cc79b04a502c647988f901620ddc47340b191de02e405880550b3a46ec2fd42538d8e0292115c35706aa3d0a0e9c8571f7905763c6854a829f170c03c41078a9a) (q (ReplayFast.packedGroup 6 0x360c07b8f811f4a3c6c0768ec483570e043f0413d89e204f20c5c76f255504f609e803103561b0c0c08027235e107c00c823111564b0c397836b0316168c2c982411c71062e488857d0b8e35142ae413d806206ac11e872b0ece20fc15681ab00621b0c1188181004e0e8c00c818b027a245c1e482af878e357a09ec6c30302009c2cf85a3227604142cf86c3030213d422c85f5267a2844938813d252637f20c5c1ab00621b0c1188181004e0e8c670883f00621b0c0d58181004e1d9c27383a305be17c4156872b0b3e168c082801904fe0d44157845905d24cf40c58d5e85d33dac6ca845905d21b9241fc3a3006206ac3618181004e00641188763123a20fa5d9c7450efe18ac742491d8e8a1e0c03c862b123920fe36181811ade1f9c28792711af611449b6472b874600c40d586c3030201b4084933d02d608046af45a38d861694421872f253d0e8e01881ab048238e40d58031047a00c40d583a3089209040368afd08ae03ec0b981f50ed2112420385a28dcb3c147628f6b25923e022d1c2850c12220c43083810a4e2e2a1d1c03103561b0c0c082ad0482168c036933d17fe39bc013873b1abe1b94421817102e6101c07d80f303ea07a41d18c5f0ed21ad4441860905ee32ba372c0310d8606ac0c0802709ce460c036933d1abe090439d856508ae169439b872f2512485441f81ed18be145c35a8883070200e43008baa8b471d8c3fb850f113e3582156c0310d8606ac3b0862904e24d6444041ab806206ac1568bb325850ab66538031055a112420988fb194e00c40d58d53042200c436181ab055a18ac65382370b460d9c3b38d530efe23e42cf82470892138427a84591ace03648f28bc71285168e7188ead0b850ab60188ca70d86092c11b8aa1004e23ec0188ca70d86092c11b8aa1048e0ab42d187dc855b329c018824723ba092c3b384e70356354c6b9859f0d8608dc55080270e562ecc74886c309c2460c9ac8459042213bc06c873118b2429c8f291950dca45a428b8da9055935ce0d592389ab30ecc4f54d53849608dc5d98e9108262462550c8ef12421692395c1430d0a1cac550857912711cae2b9872a8833107c2c984189a8b07c42fb4ca98b164d22372d16903da068c85386e4954332a43428aa09a7f0f241b34afd88b2115c0b841ab80621b0c83684131a8a23ec3b087670062139c3a286290d8641b42118d45046e238420988d7048e34fc22784e1235e40cc57e859f02d3041410886290ec21d14233929b165603dc74981ab02d12bf62228afd22a648148b1931e9a8b432c69fc0310d8641b42098ca719334bcc46b444f889e003c440490d995e15b464f462f854a0b9a20cc4190b4a1cdc317890c98b308441b38e2b1bf92ece39784ee855b3e0480b90231f8a3fbc7ec902726520ab2277c36d21a60daa067c581019d137627784dd01892d6605b80c104252bf631487610e8a3a14572c05f06d927e684c8b2a93330ec41d989f8931b24ac4c6807f12a10e665728c990ae22662018c39909e200c2572c5770ad2269255ac00f08bd2a9e1db81030ab126f62bc856d1349180e84c8e848a53164c6c78afd1b4d00c60188ae50062180c2948b4f16dd180e0188d1b00622b940188603137a32dc55390bb16dd2a9e0188ce914aa07ec1c08bb310fa2ad2301c60300622b92301c6030a5231641cc47ef937215cc4cb460380622b94294839900da4cf45534031806219f430187ee94b3491432149bb871226ea3f7c38913a5180e33e852900620e645ac8c5919de34843018cbf2146314a301c56d0cfa00c429484fd07022ee4855823f047242ec117810b1f7619ac07d8a590fde22148d481fb254e05dc30185db0fba34242448cfd919a145a640c381171d3166036933d0ec648546af4b598a520e64036933d0cfa00c45538c590efa0e9c018867d0a522d6465f8b4f18a70e045dc4b598cfa00c4677873b07022d645dc4b4f8b262bc608f8b4f082243ba553c06d0b1605cc8aa8d6e92a717143ca466387663642294c03109850946014801d04a1130e26185288bd31df45534529959a1a1469944c38cfa1a2c569438385ea03cc2dd436f94aa2d0c03f8c80855f36a41c18038813b02cc4a94031813a33f48518cfd013a1d841cc80310cc6049c089887715320abc193c4450a0615f421b42af89e217c2018ccfd013a29e43b08399064e139c27a8663024e044c09282af055221dc1b785290986117c018936506d914a63a384510a5619bc39c87090e510dbe093811310ee10442258af116110c9e1cc809d0ec2139c27085e90dbe1c1c382832706de14a454cc7470f02141439c45298e8e123c00a87390a521e521b7c36f0bd10c9e1cc85e90dbe13842738cfd013a1d1c3b08327091e00541b787390a0e198c584827306d9198e8558cfc86df1d84331836e8bd333f404e87610bd209cc62984511531314e1cc8761013a33f42f4827314f200c454cc66f0c66248e58490aa80631d842f482751abe09cc018843f0896199458483970a7a09148f58c948bd319c433987370c6a18cc58485e8907f13c427080728c0f104420240878e6e181c04345e9a362112c29c43978e8e22ac6ec43378b3208342f4409d866e33f43a4839914f220fc04e8d530ec2139c27084f512462f446b3827504e635cc8aa8d3f0dbe198c62f8d590236) (ReplayFast.packedGroup 6 0x8e40e4c41700fa08f427a8bff0ed20722437c56917d91f4648685730fa1072603e833109c2072406286e704de231c14f41c980621d9c2df80bf165e172c437818f03d6072407d8b9914162d4c5fc8b60918f114c00786728d3f031437382b50d3e10fc1d2879183221fa22dfc4f50b7d130e12384c28b7f138403e88c7047a231c2df807d047220fa2dfc07d118e08e45ff807d0d8e231c19884e70c5e0a8411c80310b7e1b443b38b9914162d4c5b0879123e5066e0cd8cfc8b7f01f446388e50d8e0cc4273862f056a031411c8c951ac21da424685bf165f00c43b38b9914162d4c5b08b4b165d3586319843f0ff619bc398918f15fa47222dfc19b231e16fa6a9c19b0b75239603e88c709ce01b419886c711c92a7e19886c705ce08b493448c7806201f454f8247118d35361cf83a1056a065c0624809a31e2022586c45108090cd619a806b0ddf1bbc14f4a9787620e9c5864a538efa1de454b496594a62592549c74d152535164ba857717bd348e4778e908287050c33e87ee993332dc2bb89ca98ff32fc2bb89d298b700c41bc838921912ffe0188bfe98b332fc2b98d2093bf0ecc1d889de97ff2e6433e8b5f86f20e045af49fb87660ec44fd407d97fe1d9c03e8031089a304433e8241144530461bc8c2098130de46044bff806244723f7d37b0fdd2f5e22c8728978f022c0368b4582320b4a57cc22f19c121be6af818f10de430a4b6d0bb128f00c4669432180da0c823bac75f088a09ac3ba407d961601f401888f7a176234e1bc8c7e8eeb056467046a386f2108a34fc67304de357a21bc1f10ab5108e1d883a715f10f061d783b1245d01f60188b0b00fa090450a8413084608dc48c8cd280fb01f40188379145101f6278807c877f1d7c222826b16e610dc469855a80fb2a7c5858031077e0be403e43bfa1560d7c3ee80f30dce09bc4ae866a80fb2a7c58586f9006247741e6838906f201f41ec83e307822d3c1df43c1842225b44bd8947054e3e321dfc4e716890b4e2c9817080fb1cec1bc807d18be1ad441d83e503f6304203ecc5f0c964dd458186b30d621dd41b08c2711ee2f3c31282a707820efc34f86a305a601f4732435f85aa0d7c3ee4bb3823e4b125d1d0ab03ca4df254fc03106f22a7a5a2c03117d200c45a2873b0d621ddc3b48bdb1746305420490dd0e3e190a5d1c67918352b861dc83ad15c12e460a9825496e3164c6d34b458ef2309a585c37900620e045b3414b8ebe052a54fca950d16306a549c74f0ea22fc2534c37917ad291e1bc8a8c944b142446b49a986f2435a48ec76708d9221e3a389a89103340c2ee8ce8907f00c4045482383de17e22c6c3790b191fc63b388c08fc30e9c1d88b108f772bfc1dc8a248e8b1df43bc8c5a8e671c6c28f472b873e1f740f68c708dcb0e045ab46cb876e1eea342c5c505e919c61dc83b5140d168e1d383b1161516361c489768ae31d243c190ab045e08fc0858877148d12460188b98889f21dc33844178062231a1f4c77d0ef22c3a0e7c03b039d0e8e05b833c87170c1414f4351882e4802174cb2b02550b7e0218047039d0a0e1d883a714d21a34588413d883e04f2126c8ab0a6904f66b885070a12036a050c41f00da164c421862d0a0e4242018c283027a1a0401880a10482314a09ec031027a02841c0824c850729e4050424d84822f02124c8bf25162e8a0b4c7791a99055e3b187450efe11245d982311299036e12182310055028601880db02ae09240b4841f0b1a35c405085071086003c1b6416982ae00c41268031027a055c31482830f1205a412582e9072d05a6018813d02ae036c14186cb246a48ac0b44283a57a00c2126c6bd2579062e455818a849317349aa803082af04f40ab838705bd055e65380db027a00c40ab87890d7a4a6c1a881690506092421f91a6849309d48a984df0de5055e09e803101b6329c125823715420e8c126838b0d1a092431485a508261d842279097048e055c1f482370e8a18a42d2877f10450fa63b082370e8a18a412588e111f640cc24883e9002a446c39443e9846e18a43b0874510450e2e09e824d15ba0e2c4ed43a397660d42126c0310ec2329c09e823704960e8c3c486bd253624641fe915311020c3c12686f28747329c0188629049608dc3b080db0b4a1664550844f021605c21a8c761088a454c44084df17210ba613981698c521d844408671088605a2124c249153e15c449c42498ad215dc124415782ae115c2334157806218a43b087451656055c4a140db81b604f4174868d0d0a351a186c685168900ce39787330e6e1d1401942e981b604f416fcadd0d022b4a156c77915b10a4605a80c309f109264d3868d127508d618f905282d34c2492040ed99561a34070c88716e1036e01886290ec204f43a283510ece093407086cb046a16941248459212e1fc495e93590826115c70c84f922a6220447080db016603946eb83e9238e2ecc07a80f702da04146c18e931fde1b941488ec481c300c41268629027a1d9c84b80ed0f121e4c35e84f9016a375c07280e101b62a4c8a9830d088a10fc22882ad2196235c1258d23072e05a2156c435245605d2126c4c70996454a076d0970c521d843a285a5257a4d6422784230826115c8a98881099609cc13a86f309f22a84470824d0efe2ecc072809d07d20d2464c8b2b020a)))) (q (q (ReplayFast.packedGroup 6 0x2862248c7510e2e2f844bb8697143d028e57980a288f311e462240a38146322485583e9822619aa051c0a3215608bc5848051887e0d7c395826f00a1028e5a780a3061b0c346b885090a0e19aa186c22f050710842088b091156456a076c77d0ef20fa46d08a3100fe30c2051ca7900fa03b4051832704ef10ac3a78751071225ca076c2110efa1de470587c51305028e53c822f0aca028c076840704ee14e411f88aa84ef044c0938da7161222ac43b879881db03b419380ba81db1cec1bc8acf181615e44bd40a3a18a028c043c507161101f6248808700621d9c3ba849101da01f413b88ed0d1a0ebc24d427780fa03b4248876f0062021c14187e121561f7412588fb021e0654490830d076209da186c35108260c32141c03100fa03b4248876f010e1a04346828321561f7412588fb021e0654490841306a2291c186c30d0f3310fc2da84048eeb091c489476f8faa1a344ef449189222c2a27bc07907811246120808682d30ec427b4087806201f4248903100fa021c24886aa810f01f40b480868b1b0ebc4b3416982d216343b7803102d22bcc03e80ed09221dd43cc92610f4a08e401047a580fa124401880ed074e0de45e5477584721a2c3f0416980fa1244076816916151246248868700621fc411c868701da00c41bc83b115f51a2e2228775183a1caa2c6c0ed00fa00c41bc858d0d160ebc5b1468b86f201f42c680ed0d161e94076807d00622c2c11c87ba8b1b0de407680310d0e1634406c3af16b91636018868706f21a342c68a8a8f4b08e420c458d8d0e03b42c682390641163634380ed04722662267c3a7076628ba25fc26f099e158a20cc0790fc10c8603c85a285bf0b7c51983ab13fd0b7e1d683b9162105a611c87d481db00c40b486810d1a0de419080ed151a09045af40ed806212fc2c6841906421d9c07682df122612fc2c6841901da181e10485991ce912fe58584190b1a05a4340868d06420de4018873b04822a34547824701da1de4358807914ce0d8425f8a828833163419084190c0e2c2a2c6c83f0062334c120832186f205a434686810d0e00c46098a8b0b1a1e942cc880d01da08241908b98901b1e942c6837902d21a34018868715160b7458547a586f205a401886870b1a1a046098c070f4a03b485d8b988f4b1e942c6816900620de43438c150ef21a04609873b101a2fbc5b6811f1766201c5fd8eb517a91e962c6837902d21a1c01885730f4a2f822c6c03102d21a1c2c6480d8a0615f451f85db10191e968518b0a817702ec573476f8b32082419046078b26047c3c98d7888db331461d9039164d0b7e2e88209022e237416f8599212e091c939809682d301f4018876708da05a485d87a502d21dbc85186068f4b01f40188767134e11b2012c919004a19aa3b7c76f06f205a403e89a70d16241416e90bb01d91aae6278d3a8bd3308c03c8aff054e2f2a261c40f15f10c3607b88d700520ff444e4277861a29b20b4c07d006226a20a5c9cf138d03b658580310e7603b4120814b02d21a34156869b0ed22a420b4c03100fa2c2c07682412061052e120814a81db00c4076876702d21a1c460416980fa17a4076c0ed00fa1aac0b485990d0e2abc03e86ab0e761a6c43184c30d0e01b401882770f491aae3af844509be4a0c622416980fa03b42cc81690d551c9e39390aa8d571cec34d886300da01f40188129098609de9ab80fb02e104a61bc8bf281db2c2c0188129048203b40a5d1e304ee052a076c07d161604a412080ed140e1a34123873b1522206441e869b0ef2294c56089e70d5629aa548c24100622ebc12080310ece06dc27e8fba84ef0c3c11b8276940f2c2c09489a7848201f42f4c031206104a601887670c0e1a1c46086070d0e00c48f78b0b0c0e1a1c01881290ae217a43b489a68253181c03e81290d0e00c492e868700621de44d3c73b06f24764603460780fa00c43038dee89870de4261460780fa00c44d383790c0d269e39d8379181a339461144918d0e12423ccc799193615dc4d349ed95c227b41d58a0694a335142b9857912e121be528886f17bd29462b9856d17b925b6606857317c9251e18f82d6923b2f8c2b48bf0920b00c460b867d183d20762b9856917191dbe018807d12391a7e63e8a51093e2cfa345c031182e1a2c548462f97c215a45f746078062130c2b98c0c8aab1d3c3a88bf28a6f0ebc91e44c380622f943438be0882f117414f41c989961bca094ccab0d0e2592043c0310ece11b43438b9880fb01f404381290472130a094c41700fa021c11e8bfe810f01f40e48087025208cc12289471156246420892ea83db07b440e42a5879a08440f941f18842011c29e4129882e021e2738086817b22ac04581290056104400b408b8b2602f429b408780fa08e40e48031178e021c03e84f5039208ec152822d1156022a05ec5930aaa1dba045c4f506621b1c54f862f192a482c33991b119a1021e03e823900fa138427a81c9011608ec043869f045a2414455843f08224d6c202408b80fa138427a833103921b1c018862f045a0ad46af823b12da23ac0f880bd011622ac2c9816f021a1dbc43b843f0c0d25b611d88ab1a9a1fa443b843f082210142da8529263a02c20e4c4e70391239633e93768b7f39549ab8cd4839307242df88e512d924361d0839f031a4b7406248e580fa) (q (ReplayFast.packedGroup 6 0xbac654407d98ea328403e8241223901f61bc8c1b00fa2ba406788d3036e32841bc83eb019e0de446986e502da13da0dbc1b709ca033a1f5c3eb095106de65081b7120a1de41bc88d300fa108c317842b07621b9457d442386f232840db8905019e1de4469807d0e76108c21586b5058622cc1c385ff150a014448e933709e22f922ffc56908122f4a211c42309531b9427b44238412045c2ff8aea87d720f467f8422819f0de406783eb09521c442b98241070e2a22388c8ed019e0fac1bc892b00fa0e1c3bc842b0e9a090484b8a8c8953234c47680cf07d60de449587c50ef201f440f838712a210aa1f5c0cf00fa12a41bc87790e220fac39d86b5118649ec4a4471191a6033c03e86e50ece2ba411c88c08dcb1d9c1d990bb047222b2254c0cf11ba23b21f5c8fb09ed033e476877900fa1d9c06783eb04c2215c5058869085612a43a6840716be18a490043eb819e0de43bc88d300fa1d9c5cc82611226282c1f582c3043e101c3a6874f16be39f437243eb8ece033c505885712262e641bc88d300fa2034461876b216a1c5c3a78b5f236a1b942038e7c819f23b41bc877911a601f43b383eb019e1c4413086e5124b1d3c2b6842a8e2310942e987110602046446a9227016230f21f5c8ed06f21d9c13083eb0ada24921f5cb9911da0de43bc88d300fa259c161842b080e1d3c1f586e492cf23b41bc807d101a230c3b5874f124b2224372480d911a397c40648ed91da0de4482892510ae207e3b383870482207a492c905124a32843bc807d08561c5c1c389510c9a15624a8c379150a014494c492591da0de4492892b9256091c27b492b848e23ea492c8ed10d321a4180490591a6428c65041b78e9e1d9c0db8051152521a63b388688e2313dc123871091db0de43bc88d300fa1cec4768905124a1a6c462892b15d225261bc807d0ece230447b8051216a304a495c8d3214623b2492d0a30766287450c8a1f0be6286a482c8d3217623b247dc079084523de5e28be091db0de4476871100fa2ba45cc48ed80fa23b43b3826116a62e642f98a0a91db1d9c5e389128f8b047c3e248dd91a6227608f880685df230c462888d05dd1326264855a90df13f468243eb8b02140c1f54869847a244a0b6c5870412045c46e803b02d9215e3b382610ae6282a41fcb270ad22cb241ec20910ad20761d983b10d2a15a44fb4815996e15a467447f1903a2df42b68b7e8f8b10942e78a2522550ade15b87bb874a355c15847b187660ec449240b98f02171405c47a58e3e1ec23cccb17073d1dbe091811112411c461d983af14091b5e4fc812a8d470e9c1d88b048d3f1174377469587660ec44fa468b8e9235da338c3b3074e285a27bc3b3076227ba180c4f71cdd0bfe18082fe8aa7163c2a945f38ae617ca323c7810c8d0eae1d5867083bb0fdc0ee462d8b921a521a8c62d06a112e639d84b88b9f141c36b451d8efa14722aac7791a1d12a62b985ce85df1cf417741798e2205e2163c749058d0e663bc8d9886b70e649864169a1da3c8a094d275125607f45254051847204a402890bb140504a6028876702d208e42aa84a90aca04a417c835b0762253a1adc125223104a62b2835b0ece04a21adc75f0a060d6a254c5550472014403e84a900f21304579869e895308e40288a790951155611c816900a215543518b330d161d4634b85770e8b0ec41d389488d1729e434546a3847205a4028875105f1155611c816900a201f42aa82f909822ccc34fc6970482168c72f8aeb11261c5c3d38d648d2f0ec41d38b068aab08e40b487490f06155411f87dd032228ea346c3b11641155611c875102d3014411c868d02d208e403c855482d3014411c81690d1b29e435144c187620e9c587416980a208e426081690aca42ac117823f11562c242088dbe898308e42608cff047215560288a7907620ecc492837b13dd130611c805114f213042aa83b1048200844a8837b15f51556028807d077e155412089988aab18f41d883b313ee452c40a89f489832bcc028823909530ec41d9837913dd12461d883b313e50efe1d883b313f9076620781d885bb00940368599087e103c22f426b880a1cc433a4049809210b2051ca4f1f3d014611c824114f2234c02880a309e21a5c03e82dd0d1a234c22281d915fa1d7c222826b0b16046c1758e6c85bb2d3c4694283850635c2094c0790aca0efc08240a394f21e6402880a30f32124425482dd0aaa01f43a2842b199215a409444a98aaa01f48518cab08561de466084c1215512463cc80a300fa1cec2b887450ede1ac43bb8445092212a40ec862109ca101c31f8af90d3d1dbe3d280a30f3215c43b7837912d91e965a7879994f2028c4d4476f8e8a01f4434807d0e761d1493c926089271e04285893c814729e40514491887e18cc24940a391ee028c2488a2b00a3014439347518b060efa248c07d092201b43a885990e76317c35a88b309e6137c3818315053e09bc65880c489231d442728c5f0ea2028c03e8767092215943ba875f088a137c3b7477586f221123a8c0a300fa317c469868d0b1611143af875109b21dbe7c48c448d1b128c346842a8ea301b42c5844508be0a440e48159047e10b234bc77d0ef20de45e4468d86f221ba24dc37914a1124639d869b0f9a1ad4461876b0e2a1c5c3a8849108ea05ec71d896f01fe) (ReplayFast.packedGroup 6 0xc9c11c83cd01f60a748bb881b0482104421e8da70a6a157c64a84e10e5e44cc24786ad082a36dc4ab875726de23961bc89dc8eaf3f547f382cd1e05105662482f9042210542bf462fa6ea239489f457f879a29849ba93770ac3188c5484531a1561d2458488ab068210443ab8c550106117a1e7c45d079d13261c886df1b3d0f3e13b84e7079e42ac2978531047e08bc4558b090f0616442be827704721d2462a80830e1a0a7c1e2863504de10141af848923261324295c57f13b913367d583e31fe504ee0948ce91a0604ec68d44c9842203f41c48966856733a46818c1b0566346a1e7d0ab08ba14bc089859104ee139c108823f048208e43a48c55079e1c3414f90570992060c35d8707103d13261e6821100fa0fbc89f8a9284ef08fc11782770a5601ac855811309922c2445583410822369c47181a0899308fc11788ab0472090413b852b001e42ac035823f045e431426481f3a18a0f341088b090822369c29a85f10f261e3c83481f300fa0fbc89f89670c5e3e74804856f25f107ce53d81f3022613341c88560899309dc29590ab022619ac035843d099213e2295c277047e08e411790ab022614ac58488ab068210446d38acf83422b0605988e28a5708441e68b09115610446d3852b0be203646db8ac08a57104429a87931b4e0d04193843d0abe0a4439782bf080a28642da427788ba09da266c74916121dfc31b84cd1b3d09de855852f0a6214ac08985910f3a15f41208239045e1d2413b87830f2a2c24567883706be02fc06185f9034211f41994acf98aa1b3c0418637080a131424484f90166068213bc57d215614bc29585910f3a15941088241047208bc3a483cd161209dc41b807d227e2a4c4ee427785f20f343ce821118aa0f3c3ca86cf1c3e2a3c13b8a93158336a45278f9c84ef08446db913f04ee286c07e49c183f62702317c5f119be259c3178f5a924f06b44934abba162353a55ac377183125fe85589e51b5909de6248277227d1a66580831f185119de8028fd10d3240322b0ca7b0ac207cc33b495380fa44fa41bc77f106d1fce3c0895282c305847ac814d1d7d05860a881611d3110362e087f3057d0fbe03e898512fe0d1c03e8db712aa26144e489d50e7a38a21e7c3cd07860f3c20683ef035a1f1a54fca6111023d6c0a48f9c95272a4c0ad81491d312a4e796814d1d492a4639e927890b327241bc8976882b084462d89f480c31dfc20a806110b11aa635d86a90a952a3e01385c71507122417a4a6d817e02cc19e41a1834236b2513c38906ee289a051c3cd042236dc0514a6b8be236a48044a67826a3d046068c0125422fca530cf5d02923e7a529ce5f233235024dac9b5133a272455d898e948f466c2ac4a3f8c8a371c2048c8494771dec3be8c4694671dec3be8c42946333e46968ccb0ace282a517d1d521260a7a515cd4b15d234e2512c62d0055287e574907b22ae371c2048cb883b710240ed4a1d98ee15cc63346ab8742017602e81728d031aac34086871a6502ae6898c930156298a50dc1350d0e33a490d8d029103220409a44cd899a19ca50cc637137e0a440044a17826a0b7a502c2bf00111a1624486848fdb281400a42df85be318c5308d1119921fb4615447399f2324c69e8ccb08e6298a505cd4f1926332c5fc8d3c940f344c6498d3d1576332a43cc84d10f21faa502c77f0dda459414e8392937f11fc45347578afa104421e845e8a9f18dc2a74133981a26fc3ab8cdd02663dc24ffc9e713fe46644e449ff93ce46646808d191cba32d24fec45b053d0c5e18b84cd00d60a7a4fcd1790b7925b6398843f0cda1014035896c923710fc4148ab50ce912fe175891b0ebe241425f81588cdb0a7c336845e93ef01ac26688c693eb03745a845758bba03f2055c77b01550ee64e88cbd0aea347a12cc82f13b903fe6a880ff25ee344c53189dd19961dec12c40ff94c635244ee8d3d199603fc6494259877209623d2d1990c821e9465f40dd94c607e464983b901b927ce2048cc693df351c6e38d3a93cf341c72a8cbc8887110c3188df0938f19ec3438d489103271c4e7867b1101273e68485dd19dd271e690867b1a35269e09a80fd13b5260e70088c30536223432289ca810710fc97f83ff0eca020c39c497b92ce40aa4b6c47f09f1259e6968d130bba33e24a8c48509f125267e382811fe124ae457855e923b08cc6704465a15601e40e388528107005423287290f42020a211c74908460ba2489c1a7264d24163bf863111f74824516802a91db437c1f640338c5200ca46ecfa702923db2434c3f51245122e972848a902f0a6c434881691a7174c25a48c188fe0092456c7310809205e40b8eaf0ca23ada434c29b02b6053479886571e4d2176176885c90af450440f40098012170a41ec30b057d207e1c885c2902f194c761480d901a0a041438eb8901b3ac41468fb085930b241ac83551eb10b266e48fb885370a6c16447c5804e007409547178e922382388c4390dda40a2372c2d9255d1b6e3698cee826b04d469546358c6618d44914665986e0a9c59041f993ba34b40fc8a628c5f27040998c0e8bff0a9c5924135826a3442287c0e509f112a6222875f0abe42ac287937c884719941b640ff81fe0fae33d8623102d09262c18248836f1d3462c416d82f210aa067d26b0ec628341d282690db6))) (q (q (ReplayFast.packedGroup 6 0x24c3eb80a3215608e411f89e512fe1f741d2918f09e229b418987b113ba1f5c120823f045e1d240e88905078a03a414f4313847208fc855812b054a0a84120838909ca1f5c25c80ab81562d42152c5c51aa90a663ea89990922212c34a41df9c6a0a62051c0930fae08e404984f1014614aa0e8c775029726a497788588147090405181f302960f340e88161053a003c0ef820f86ee21120efc3cd05923f8c1c4869883a307cc05182f90aca0e240ea819799f2332c0a38a6282970be43e39375227e102c9778ae0814707cc12083cd0126160c25480a302c201ac2c184a9079a160c0b080e90bda083c585413b8d0220ca074c583144d028e25c82f90f8e4dd489f93770c5e1d346e3877706f61ac423a871b0979024e0f9822f0472090411f80a32572024c3d880e9215625fc07d89e5231e1f741d083a50542255c0a6814b10361e5c35d85650276066c356870f062a0b4440c87b710c61ae40c4c71b0a42267a09dc2111b52293c703813a8297090411c80c10166052c3ec84f8829b1cf439f899682974ae43d88da902670844527899f139626ac4e18e070ace4ada074d0ab0482024c11c80e9026504ee52789310cc6270a099c3cd1b6e065c1e787b101ff26044c386b90f82255c81c89d681d308fc0f989e50126028c95c8241047208bc3a48531079a36dc0cb8db7079a0f3c3d886b51076293c4ab92a913b5024e11f823903e603a44f880e901fe028c0f990ab047208bc16283cd257208fc108813309ea024c09d8a93053a293c7c78f2d1dea3e341668ce282770be440d856525721f1c62f8ae68267090411f812b01ea279495c87c5047208bc16283cd04221bb4099813b152601ac14e800f0626052c45483cd0276084453086ed031205320cbc21115f906261088a4f0bc63e643288fa0829b0f34108813b15261174256414b854a256c28b413b8296151467b856b199104ce3768c5f05f20f3410885f1153e15fc1f7854519ee22042b7813281d303fc05192b90ece08fc1208239045e08440f9874904fe065c1c790ab12fe0f1409587c513ca03040e8918f01d20e841d2818702761be440d8797030614b42d0819b0d5a117414d80fd102e1a4444d88992246447c0c48e9503be0534750452d89ce176209dd2b921561f140608187025608444288577216641a4397878d0f1e0fb46aa84610b6204ec1088a4f0bc614b433d83771855178e677856f1a4116c646e88811f4a05247b5457788ba2c120cbd0ab01fe028c95c823f047208bc0f9874913ca065c298cdbb0f2e1cbc0c186a910d6357c15285b10a61065e11f812b01ea279495c83cd048208e41178211032e42cc06c90690e5e003c3c6878f140a02fc06189f90bf20fb42308a67153e151617c937526ee1514311867b152112b61e682111bf9065e1e692b9042215940cb814b85f21f1c9ba93770a8a188c548867b15c103fe05192b9047e08e40f987590bbe427c3c380ff215627943ee823902950fbe62f82f915f5052e62f82f9079a1594108845d15f62a4a07fc7490c622c3a051c52b01fe07cc11f90ab13ca028c11c87dd12fe463c120822f04221d241f783c5095a052c41785770bc629420a5c21111ba316c0a544ad847e04ac07a8239048215942cf87bd08aa158c3a584ad07122ad2256ca03095a316c71a47bd84220a6c1208c5b095b0ddc61643ef920a1b7c2cf88c701b103fe29580ff079a09040f9821105062a4c14e8a6107de37f40a1882e87df0f341088283032f117454940ff8146090411c822f01fe0fbc8c682bf20ae383405f89f7053d03fe1e6821103e603fc25480d9020a0a746fe40ff83e6167c22e823f045e08444a940a3847e090411c81f3014642ac4bf812b017e065c8c790e101ea0d7c2568b050f7a260407f8aff0422249c4e9885918b62c4207fc56501fe26023dec7bd08ba289e229855a90bb20bc2bb8579195d12b6051823f03e642ac095897f032e08e405f835f14da030405987830f3a08bc108874904fe192c48286310b3e041417487bd095a003c5278f771f0e3cd442e8f90924f3e9c78389271f0512b627c866d095a20da3dec1050b3e084406c800f0712052e0a581f7144d052e7c38f3506b230b2051c241160221640518b070f79028e051814b13a22c4633d89d882971a1c0a547bd83e6090458088591b6e0f341088b11095204147cd900b0f7a1a1c4ee4b1183e608e41208b0107de18c41e68db7078608fc3a4859f0ebe2c3e17490aa960309045808b07079a08441418b0b94c20e244194b07853a0f3410881f308ba12a40828dfc96030f34120821101b22c0414d862f15252c1605f8a6d0ddd2c0611f822f042207cc2cf8953879a1d24549890512a52bfe1bc825881ff0de407f4299853232da07fc0ff16a12bf639e81291bf11516108877d149e23442a28bce95f71f1c573c8d1028e2fda570ccf715c21df46314ae1828e0ddc5f2453194f617c415244158d0e26a21e7c211149e37ea193c0e706790a0e1c4913e82db0a640b641f3845e08fc0f9827791560a0a0f9c23f047208bc3a48277079e206c298829d2156044c0f98783161222ac20885351b4e32540d080bf231e114c1af855b099107ce13b83cf045e08e411f881b0a6242ac007806b04820c9c45581f2864f08e413b83cf045e08fc40d85312156044c33585031112) (ReplayFast.packedGroup 6 0x3ec12087830e921ce427d81b109ce0c5c4b38ccb0a42219443083611106180469487d316710c5e2518a0303be286c1858fbb110a18049b8430b99924bbc65b41d98106024c0ec87268137020c00380930e4e009c11c823f118211f41af80bf0341020e0498727047208fc3a4809b061601b43eb808301260c2c2cc806d000e090411c87830e9213c418b86cf221d0c5e049823f000e0c2c3eb831708ea1d942cc806d0e4e009c3a4861305ba068223ac093000e0c2c2cc806d0e4e08e43c187490c66246c22f83f509e6137c22b826f0cd222e41af82fd05b9115e33983ef801a0a7a18bc59900da1c9c0138029062e068445f88fd08bd0f3e3bd8ca483bf077c215432d87620ecc500430b812608e40d88093047208fc04d87270e9201b41858083887a0ff4041430b8616024c03680070e4e00a411c87830e920cb422f84e107ea20a41e783c50eca0a7c18b8962879f0dbc1f8867321261caa196c30b012601b40038727005208e43c187490b160f3c1e28765053e0c94196835f0e121c2c5ad43cf8126001c855858b0aca0c2c12090a3097203ec3938027005208e411f863306de19cc337829704de357c22b8731192a0d7c8c784050fd6463423082a1079e0fbc1bc80aa8887266494a849087df13dc61683ef081b1dec60243ef8d36156443e84ff17d50f3e6578c9f246232921c7c8731f5d0dbe36f86e706bd0d5e3ad87da8617001c049872700520c2c1e28239052201b4193829e868f12242024317887a2022185c00701261c9c3198571004e00a411c8783047e1d2418585110522387c1af87eb09121e4c0cd854b001a0c5a195c7190c8634f2185c00701261c9c0138ace846b2c9c664823519490bf6288884d0a960aec3c98d5301890b7635581e902e5001e11c8006805f0fec21d83ec800f00bc278800681d301f489f80e8819301f4839402f8482024c003802f03e6428c06487d718be01f417c84b908722d4409d8a7d1aa10326049802f000e08fc16e402f8482001c3eb802f144634f2029cd4f199604ec9a68c92805f00bc049823f0136001c85182f9079a1f5c064838f00a50b2e01288cd004e1a12029c13b0e7a1a6c3e6907b1522371c38a8721229e10ac0298b34819344fc9bb862f0c462a443be8379179d014e28c840900a63ecc534914e80a712748a7875517b100be17e873d012608fc17c802f0bbe01f4958869b0f9a01b4012843f08be101c6fa8d4e805f024c17e85df047e1d2411790ab021600bc2498053004900be04982fd047e428c03690ab021603ec11785df0e7a18c43bf809b05f21d24624869b0f9a218c185802f0192101c83d86430e3e14943b48cca81931d7c39885df0efe117c33680830cc2481c221402f8e7a312434d8863079a00bc89f832b25de3954165402f80da192c13f8eff1d7e03240178025087e117c7fe88fd11fe4012195cb35227d0c2e39c891b085a39f428a42fd81261664003c0930362001a17ac73f1c4e199465942798c66421423c41b180da1f3c2ce881b160a05cc07285fa800f06c417c83cd012608bc120823f097201b4003827900fa4ac4162913f01d21a6c3e683cf1a9e06946fa858b080e117c21e802484f3001c04981f3847e08bc460837b0c6e2462003c1b1048208fc1178093000e07cc48c84b900fa44fc07492b105f21a6c43187cd00da074421e845f080e37d45a48a5b093e322a0f9c241036212e4003807d227e03a495882f90d36218c049858b03a334b467c8c9305fa332a0d2c9670be241cc7e940e998a2306469a834703a1001e62a81b10126090411f822f079a001c89f80e9123201b40138637081a0be489f806d079a0b7c0d2843f08be0a442fa82bf11be153c4b385f1001a3c047e990091fca0b3497441a583aa12e469e869b0f9a35444e3907b2332453a074c7490b1624640138053034a259c2f880e91efe3c040b281f2800f024c11f822f123212a4049806d047e08bc0138637081a06c41178241047e12a41e68c5504f20b7c00382f506f223da17ac36f1dfd0b7e31b8027091223341ab82f50f2628642a5830b1409001e3a481b1045e090411f809300da12a41e68c5504f20e3c17c800705be10fc22f840720f6237c23a42df89721a6c3e687691b8e30242b98cbe800f0e3c25c869b118a09fc77f8ebf07de4bbc19587250a7e10f416f87b3000e3ff2254c3cd18aa09e40d8809300da08fc120822f05f21d242b2858b12320fbe251838f0efe18dc21580530bb211d40c186bb0e1a0fba23ac5f1142e286c343836f1e01014e31b80270efe122446683570eca014a1f7c29f0e0e415c2e142798362024c0368241097208fc11782f90f8e09e448c8b03004e18dc1f7840d8d5223f41fd845e87df4dd41f7877d17ee318c61a8c4d0d0e17ca1f7d37509721a6c3e683ef26ee18bc6e343ef8d361f3421f845f080e127c83d86430d0e1c7c50e8b7718cd09e69ba8b030f8e0be42b2858b25de128c71a862f004a10fc1ab8c4913c221b413c918d0dbe415c3394357804e18c424488cd05ea1e4c206427999ee0b2c09a850104f215441ab8bca879f18b448c438f8efa365c51b8c3500fe2c521bdc6bf114e20f42a54313a0e63f5a0f9cf9d035a298a029c05305e907466288e29168106c6851809281d3259c2f88f7f1e323c040d88a6281472a3c335409383e6)) (q (ReplayFast.packedGroup 6 0x20c0038633081e10fc22a8185a4220e8a053c239014e100c2298b050522061437744158ad642ec6db4403887e029a1fcc7e109821b4c54b40a78472100c053828388b211b2053c0a7004e00a420188ef07f2001c579807d0106484491990bb2156041414144038806029c0418455082a11e420b90b288f3100c11c808308aa117423644758ca619447db446d85220c9c37744558c6622b433744178e621cbc202441580fa10e489f8029079a08e41c54403814e020c20184152422105c03585b5090613e220bc4c51c320a443774415800e029c03e8083079a44fc12083a3087204ec80943a387ea2bcc2018673246619bc85d859f001e0a5c336438b858a0c4a053c0830c6e029c2a586c10a9e00a414882be8283069c25392230395029e31b8083000e029c90882390281029e11c80a6834b0e9c63040a7800e020c05381408343312462d91111c0210ac46185a30d2e356c3514141890a122431b802700521b7414884f9140a02cc0728912814f0fd457984850c6e1d2491990bb034219cc14b859f12d9020e0038af9000e020c04984d500520ffc6f58141082a029c40d8dbb0eb21bdc22a838a814f00a4053823900fa0ff41e6913f087a0e8c0d2441584721aa20a0c083005237ac0038141082a0ffc04984d5087e185c1f6829f0f1a11548344415887e1bb20a0c083079a001c04980150e9210f421f8765115d024e1fd8af881070f340038083012600540a086c50e0e3cfa182c6b105ee2ddc3bb851a8283001c041809302820c14376875908290b7635c87c105b910563768af9099618cc6224305898609e646a81b195f218dc0a1c227137d05061e68093000e020c2eb87490f3a20dc03e86ed1bae4a9489f8141000e130c0414141800e42ec0038af3042a2be4014801d0c6644cc202859f020a3d644668a6b02923e6a049c08309ce001c57c847f08fa009c26886f30dda375c952830f012605043ac827882831e740a08f3e8127069c2eb84ab264e488c2534083879a001c04180930482050c40d8dbb0aca1cc4397875b0eb242ec11c90ab045e03ec09286a9058a438c57c8405080e116c0d883a3060a2a4c59491fa860b261c18289568747172c53985bb09ae208a182c75b20ea36a47e982a713ad06c69ba8bf726ee234427e862314b2148a0a1c09304820f340418015000e2bcc0a1804b085a087401483f707f208e418286ed0362116c834878d07450c163a4875911e1050e855822f047e043c0a183050e62151c3c68239041b083433a86ed07470fb40618a04841b415c18785c10391050e43b8142816f02d405b86f482870e443764093800e42ec11c820d08b2083400381430126020c579822f001e0e8c0828f8922662be21d1c24115e62be41e6826b06ae01f489f8ffd1ff2402c7dc865726c50d5e31b86a884d718cc1354305880a2be2106c00702860f34041801515e61d2422f804b001a0a7c18782410dde10b433488288127050c106845901250966182833c841b0f340418015000e1d2422f81b108ae19a44148af8838f126c12c40938996024a0a1c00715f208e42b28083000e2bcc2cf850d0286116c20282410c6e0d5a0a1c00715e6167c2868083038e050c0148565048208341fc86a906af01f4855828381f6282a106c4050c6e1384006933f0ded071e041800702861bb431b8af30b3e44cc22d81b183620c3c1c541b18dea0e8c377414b89ae373437a830f13f9050e00e8027079a020c00a80070e922bcc516859e81371d140a589dc8107001c85d8239000e2be41fa8af309a243443a490ab048203ec0d0809b0106050c40d85df05221bd20a1c1050eca083400686df12d9020e014808308c21b441e685650b3e1d640a181b1038e09f4141832186420bd634b84c117f21a8a141cc5f0d6620b4141829505bb11b45f4428399e642c4674427d8e7a0bd20e3cdb726ea2fdc4688c5f1ca621943cf869d09820a520d8c6e304fa003420b414389a211841e686f50dda02d405f830f091208542fc8143153e36a47a08980828731241e68db726ea2fdc9bb8a670c4619ec1f586a31521026e3a490d109a2001c57c81a10e5a42ac07d824115e6026c3af81b105061c1c0a187052215050e383800d15f200746ca824115e600a404184d1079a123c42981c71bfa253c9b9875702860962141c4d10dea1bb405f8489238e156a0d8c75f0aca08340d886e3001a1a7a106c07d141506c626886f50c2e02d405f821502760f3498782831b6d068600e8029064a23843bf848e813710041fa83570eb61dfc3c08944812713e4035845e81071ab41624081a6ea105489f40078106139400387830e92024c3938081115e0ff404d8083004e08e4106913706be02fc0d081b10b92155c2d4420d8102001c04987270f061d2426a820d231e37fc2fc420d81261c9c04083fd0136020c9968093000e020c39380810e92009c3c188af0cce13540d080bf09ce1bd2040c08309ca02020ecccc923f233120cdc067041a05ca040c09b0106001c0498727005208e411f81d90362463c0cd808100da0b720d8c0270342172428885a90bf2030c26b913706bd0206003809303b2026c0418727047202fc1af863703621cc40404317939e3482168c2d1205906c600380930e4e08e405f835f0c6e020c35f809b0b820a84851823f0052463c0cd90ab0aca) (ReplayFast.packedGroup 6 0x26e14b86731bae096203ac43f000e42ac092806b2176002c6d88075001e0a7433986e90dd6082c22e80a680eb08e43a4807508ae415c3bf86331236117c334809a80eb002c30c807481370fd42a74075801636c400390bb0aca090411c80750135031e1d38984814f0204422837711c902061e68dfc80eb0f3414d8081152501ae0038749215608bc11f810f15f2111c25f400b800e1d24005878315e642ac57c8239217608bc07d80790c6e01d40e1806b0d76152c23083fb064a464c06383c5014e1d943cb881b0e1e11942b2829d019236a407f89ab133e42744db40ff932a31044d640c9902e0c5c07e40a7801608bc0038af315f242ec855823900f218dc03a913700d61aec2a5823f021e207c24280c7078a1d243c181c323260fec07d8241014e156c2b284f5121a025c4758a210396325414e80ff13a603244ee867d139503fe40b8c111a91032607f8e011186223443080c90a42395438f898902f626ba064c9971b8e32fa063c3fb030901ae003800b15f208e403c8075226e08fc120822f217642ac57980c7019205641e2806b123e2bb404b89510a9e23ac0a0406b838617c489b8637074204d40de80d90b620414035906912a205720e1c1950b96144424485ba82b3001c005823900f22be403a913702b2031c003800b21762bcc0648af900ea42ac1d081bd087e177c0828673052e37f20accaed123e13e20a6c1491ee5050631b854f0a96288499340c98016001c57c823900f218dc03a90bb15e6031c2cf80c9047201e457c913708ba08e423641358be236a47a0897312e225f44bc896f12ee16e44ba40c9887e4842063c00b000e2be41b180c701922bb48b0843d0ab50326063874900161e0c0038af9047201e431b80a715e60d8c85590bb07420e7c0de92dd038e10f42ad9083067a37f2063c74900161e0c0038af9047201e431b850d0e721d2c5798075226e0d8c0ac80a7048242ac07d85650276281c70088c3111a27bc3d28a22814f14343c2407b8d1a39545984075800e002c57c823900f218dc85590bb01f608bc579878300ea4ae403d836f0d761e5c40d8dbb078a2c7c6cd84650aca1cc483a81c3074a0a8432a8b0d080e116c4fe8315014e03f44ab899f136e0ec427540a79b5240b41d882d11032218c2938e2280f7001c005807b016e020c265890c80f701d495c86d1000e002c57c823900f218dc85590bb01f608fc120822f15e61e0c3a4864b0dd21bac84f8759087e177c3c6878f0e2e20a439c83250cea159427d888f001e0a8405384b5038a17c44d3807b0a4221941b087d3205a03f44ab407b8be20f3c03d8c9f195e15d465240a78be213e46ca80c7123e03940e58177014e2a4c6d48fff1ff6401c46d8ec0814f029c290885f10e221943d7836110c61cfc06487010fa60f5c02a8b36819348b469540a78be20f3c03d80fd056604d439e8429164d01ee0a6899b0852252a03ac0a709ce002c11c800700f2029c855836f0dc60cd40bf818d074a19548c780750dc224340f48af90c6e42ec08780fb047e090457987830e92025c03d80c907e60fdc21b84c881931b8c31b87090dde114c899840509f6041406489671a162d4473c8f051fde0b3c2ac40c9966a14843d388cb18b6380203dc5650b3e10f4899840708b60324685852710ca1ddc195807b05ed03fe14d89b48193316c4c140a7800e002c855823900f21d243ce80a7010608e448f87490f3a16b403c86e909f1029e3c183a1073e070c35287948107214418891f48017001c57c823900160904003808301fe2bcc0a080a709ce206c95c85650b3a42ac07d8321079a00a4162827d18be0324722822708120c12113c29519d1032662f82dc814f001c1e68083001603fc01482c50282029c62f807d15e609f469e80c9080e3524311807b0d621ddc321418f874e2c4a064c0070106002c07f807d15e6050401482c509ce0f3413e8d3d18be3194665807b0d6620b40c7840901923f3a0c7cbd9163240e464540a780fa2bcc0ac843f074619cc85d800f020a167c0534141800e020c00580ff18be01f4579913f17ee0904273881b2572159446890ab09fa03ec190855881ff13d400e8027005244dc35d86370a96207c2448239012e0afc90380bf192a0502053c1610cee275203dc3b116a1002e053840f0106029c89b8c5f000e08e41a883cd15e6089c03d827d08060c4c1fc86b310e201f421c92b90bae002c049845120d21e3425a90bb2156071422980d901fd002e24a818f0be20d4c7ff900f1ff63f4c9b48651108e39c46848cef1a42002c81a4353826a0c5c3698d0c86270d441e690130626063c44085f12021063e23e85111212063c5394313a26e01f41e692b9062501ee0038af30106029c89b82390806317c03e913f17ee4ae4468841500f60fe4326829480f7001c5798bf70106029c89b807d227e100c11c83512572234427e841526ee1d4c9ba873d0c46089c2eb8479085e024c1fe843b090619ec20c8353121201ec2d444838c46197c3b8864088f32bcc5fb913700fa44fc1a892b911a213f49bb875326ea1cf431182270bae11e433d841906a611f428889090b52063e0c7929086a7317c44085f11fba17a41a988ba88f34ae44689029204216746db8f73029215347d7902b1652233a189d1370872089c1894417998617fc61c4403814e))))) (q (q (q (ReplayFast.packedGroup 6 0x23340bc8763115e4a5a0bcc005000e42ec0108031103a20545748cf30ad2331202ac007047e001437680210aca1d240bc87631ade283402a90cf116209a40b3802b22ca22ba0bcc0070062008400290bb102a1f4417c84e518be1cec83c8a1e80ab042c02a40058042159400387490efe0014855822f047e05e40c2840b026e0bac31b8af91f1228249b68d6f08821a9c3059160830b05e4003803100420014855822f047e23340e189e503464bdc0c241c383862be20d1c9e51b72102a0bcc749000e00c4010877f000a42ac117823f21761c9c31b813702f2282415081a30d7e23040edd137036f132c1f641a3903a1cec40a82350ad233bc63781db19a905e6010800721761d2411f877f045e1c9c31b8137103a001411f822f00421d2400380310efe1c9c31b81370fa242ac08585c50e76068c34d86b90f9a1edc41f817913dd068e38c8815107e190444a87b702f221d467b4179863e1f4c3cc82a110f100163bf8021000e1d240bc840b045e08fc09b863715f2083c3a48007006200840bc840b0efe08bc11f81370e6e159417c81b70ffa068c1c881df0009083e3a48007006200840bc840b0efe08bc11f81370e6e159403281850bca4db20c2c7ef071206120f9cc7f0e761a6c3e68389193226441ae899e83bf03d49b68d6f0fce49c20dbcc49036e0e244cf821f138505e63bf80070e9208fc11790ab021605e40e3c391026d05e60bc8007217600840f9803105f2312440a873b0d361f346e381c7147e32ea0e3c73b0d6a22cc81d883e82f308bc11f90bb086a0b2c16f4169845e2334541866a80ab0db400781708043001c53c800700422bcc01881790f0642ac117823f0226071c0cb83911c361b643b588c3111a05a43b588c50e7638d402a41c782f242ac010822f01f6428c0038af30062077c5b98177038d07fe16a826d06cd071e0e387150e261d344fd8a911a65071e0e3876a83bf00842e390ab045e2c2411f88ab022603ec851800715e600c40ff84890e9616ec3b58177038f230c44681690ed6230c3e48e3514aa071c4e54179800e05e401881df041d080e1c88e1a82f308bc003802115e60be401887490f0205e462f82030e9610aa0bcc0210a0a08fc117800715e600c45478b09176605e42408d6906f61cbc1b6836b04da49c20bcc5c7002e363c2828a8f265615f40bc42038b8e141454c820304172e141c14203953202c484c894c83bf428c010417984220be410181291c1601ee105842a80ef1ce41b68269115500860038a79000e077c11790ab024203ec0878749044e3384018807700420f2c12688c310c201ea03bc78300620e440e181370db21dac461886100ee01ee03d817880ef22343208dc70e321c7c430852100ed089e00390ab01f600c4113424da16a34ca113c2030b4605e2107c2030b4628cc215874d1389080e10187150e261d3454b8a9084071dac71a88c3111a080a105c74d0e9e0e244d242038fc2168c8cc8a9683ff1d2430940658e921204117837b0e6e1cbc03241f789ae0fb20efc007215603ec0188a0302f3077c0bc830a82d326643ea919913f501969448d6902d20192030c12716121afc03041c783ee06d20d2ca5b01fe473c69241a18ef6344a0cbcb730562063e05f82c11aad05ee204924902f505460a8833a80ab340c5a183b100a906164c8899f0be6270a03bc0771645057e3f7807a82bb0ec453e415999f22774665856b13ba298c1d9819682a313943ce414d873e355c1e94145863e17f20a0c411161104d638d8521079d04964ee8a6316a207dc23940ff8766296a074c9c1125d03261d8818e8187030c0aa81491e19030e78981451e59020e093824c810331441538b4080eb27544c789c9133a031c33c406b8aca282a005c8af20fa2e6a003c00b09e2001c03a90ab010601ac85d824100161f5c03e89dd08721bb42598080810701d43c18749000e2be400587d700d6030c3b28325215612cc11f823909ca020c1d0839f031a0aec45c4083923e020c04b8140818701d41208007001601ac85590bb0966160c3eb852b0276029e46e815102be3ce2040c13b0101026e79683591f0902060a68fae80eb001c57c8075001600a4035823900fa1f5c89f83cd08721bb41c5407580161f5c00390ab00d6020457c810f21761d940928241097203ec11f82390efe1d2441483250c2609e4624807516a20ec435b86b10f4e1ddc69e809b06b646642fe409b819246644f34081800e2be400390ab021e08fc11782390efe002c2e880810b0610f427287492642156c2f686151226182a040c5e50fd501d63ba81a080d7001c0358af9047201d41af826f12ba030c9848ac280eb001c0358af9001642ac11f8239010244dc21f84b30ce609bc2e88074810301ac11f800704722be43c1800b0e9202041fe866081031ba4375820b0ba2139403ac0750742063445c4075923e31c404b924e80d7001c57c843f001636c4003807500fa44fc11c90ab024a01ac85d83cd014e020433989dd001e0582040c09b254a020413788b8810344fc1e689dd0102083c7ac82c90c2a07fc5fa4081841e0202053c239000e01d404d800b1b6242ec8558241024a01f489f83cd0e92029c007845b0ce609ac368846116a212e41d88abb01d103260d28cc7052a33d2053c5d107860a7c13789dd1526080c30d880b1ced) (q (ReplayFast.packedGroup 6 0x9043ae821b167a49f43c386d700324dfa10dc00723d205e685580fb00ee312411c82f9000a024c120816b09e228c2049c005047242ac99980fb023e049c11a40538d621ddc0298d3c80ef001c03b8dbd0fae1d741b6836b04da433c47183d080ef42ac07d8077000e08e41208c4905f200143a4822f047e05ac049806d02164cf4704821a81270014003823905f231241208077215603ec0b5823f045e09343e28093001e09ba0b5c4b90d621ddc69e816b26c646640bc426f8d760db41b3872f212a122c3544077800a001c11c87492156047c0938113072201dc3ae933301f608d6117822784ee08444fa40778efe01da10ec29f14da21541b3420384d209b450241af99ce32d46e28d1882f327cc647416b8d6e1ac43d387770c861c7c3118525197902060408d3482bf09f4015414199da32f42b38d1e8177190c6fa86231a81028e1d983a71469014658c8b47164a0fac5a0400584720012020c2eb0ab900ee8ef80410fe90016120800500760144003876104e23d9a041c25313c9017694885a88077001c002805d007608bc0c782af03fd01ee1e384e280bb0014273800700ba2bcc03d800500760be485184f1010642ac9998c5f0062028c05d40ed882219aa051c73b0d621ddc05140bb842204a477c83891319028e0188ae91b8e27342bc8d1c8107428c5798031042215f45278fa680f70014278800700ba01ec2b28af10076317c57982f90062020a03dc0070076028c02e8af305f200c462a80ed00f5028e851805d8076001c02e90bb215603ec0518751000e00ec02e90bb215603ec00284f10146317c01881408147317c01880a305ea168a02ec007017600ec62f8031000a315417c805d09e2028c0a0c1790fdd017611787491ade28341368297001e4554394816b0c06017205dc03b000e00c405d90bb08161b6462f82270b4603e63b588c310c222345758dc719d6320c9478cb88177001c018803b18be0be405d84f1000902ee36c873b08561ac44b2877715d2371c67589251a39028e21587150e9a2a444e2405d8ec61d2411f8d6f24e204dc175802b07fe158a01dc2030075015630880f9096e0d9a01dc23f045e001435d877f000e0154506803b15e622ac02e90ab161206bc08982b1141208bc58486370e920504051829f08ba14d464a865508a61012051c6bb053a02ec297845f001a028a05dc77f0e19028e97f854a80bb001c01d8af305f208bc11f88ab00aa283402e80312156044c0518141189202ec11a403b800e0154506803b215603ec36c805d000a00c43b380cd09e2167c082876b1cf63fc4461888d10c208740e185f1204a10ac18b8dc702bd0876108813587c63e9a066c22f0d760334024821d126e18dc384854a819b0a7435d843108be210c97f83ff001a152a01dc005045e08fc126805500ba001c0188767215609ac11786930df209fc27880930862041401d8135019909ae14e843108be09bc421405580ba08fc11780050d761dfc0038031052e003c1358af31156015485581af1246044c10886371c360a6c15885f11b521332158c6bb0b8e00843f584891aa61b842fc4055845e08fc135800700ba1dfc01880050e92015409b86371245015682b800f052e08fc11784f121562bcc108811300aa17c4153c4cd053636a2135c297000e09b402e823f045e00143bf80310ece1d2413590ab054e04dc1c880f307420f246af42a789e2167c08284f51fe20f641f1900b1f4e2ca46b3426b8e9208fc003877f045e09ac09b86370e6e09b402e8af904f342ac3b1937f03bf077c6b792710ff109ae002822f047e0934007805d0ece42ac049c4f10b3e210c22f835701261f1202ec05d0407139c002405d800e019c851805c80cf080c013872680bb001c11f80052156042c02e826b0e4e34fc13c86e102fe258c033829e84f30e4469f86bb103e152c15d8485192109ae02e826b000e0174855810b047e08bc00286bb103e04d684a836680bb42ac08580fb0db2001c002826d04f20174383813483071a546ad8490826b1d2409a818284fb23341a34135a17613c46af8d750bb1017611f83910e4e003c85d822f000a1aec3bf80310e9200842a58461064a0d941d0805d0aca1dac4618861026a10ac221869484f342ac08590bb047e08bc002874920ae086e35d881f09e21c1c10d426fa5fe0d5a10dc18300aa1762066cfc71e0e3f6c7f880cd04360b34410426b80da0fba126c21d085a24dc1ab42359892089e36c842a843f09b40f9420f8722050c0154203847e1dfc3a48a0d04d2071a0f9d12724e216f202ac02b09120bea010c391136200aa002c00714f2001c0028055004242ac11781130ec600c43a48b0903e621a43f6894c83e7140c3b185650e9214d43c5892a8347044c093877f04050156117800521560504002823f045e22ac010856500aa36fc2d94185873a21e205dc5651b7e020e05d8a910c4626f44dd40598226049c3a4802b1052020a02ac005004215945784005800e29e401080070e92001402a840b0ec601643c190ab0fba209c11f86d7031a0f1c45c807880b3001c0108055000a061402c84e50fdd016600380310042001402a8c7f1b8e0e2444689d712ae276c4598058830b1d440188c5f03e505e65748a910c460e244e64055800a00842b280070e9242ec11f80550f0642ac393822f032e) (ReplayFast.packedGroup 6 0x14403dc4e5001501d60058013045e42ac11c8053032e172411f88cd0fba03cc335847d0b52063c3e282772521014e0098005048208e411f822f2156002c35f806100a61c9c460863703b5014e25c832d01f604ac4f280f5074a4bdc15081a116a2014c0a2905080cb0ae43dd405189721adc34d87a70f9a06bc03a91cf1a52466468f40258da61552009c00b09ce009402882410472001425c80c903aa04ec34d8a2b0f9a294c0094025804a08e40d8800a80ab175c466847d14e631ec948401398a234c45a08d35063e004a028caf3004b01dc003823905f200140ea80250dda10e4032876304ae01440bc824100a901460288065800a009411c82f900ca090403d4065801608bc032862d124501960058241000a009411c84e508721bb417c85f112ce3a0c032407b897201960ea80558d361f3469e813b14a628aa012c0070472002c35f802500ce1d8c85581a3043609b41018737047e1d8c0ef812a804b002c11c800500aa019403d810b02360e440a1802480f707540ac4065801608e40898127045e083a02ac0070472002c0328007047e015439b872f07224d744814055800e002c35f82390406050c02a866a80ef139c0054075948229146e28a4c80d73274651864f195901663e1869a80a32224005c74900b2002c3c18af904720144003875d064a36f467d80790c6e2cf43c683ed0996152a028c059001608fc117823915f21e0c3a4800700a204dc31b8079031e04940ff4051800e001400582390482016485580fb045e42ec579806b00f20f2c0c781ff00f60142035c05900162bcc1208005047242ac07d90bb0f06070c02886bb0d16167c08285f112ce03347f783df0342052a028c1a10972014404685fd06b60ec43588777233234f2028c053076201445a640538972291c3588cbd196a335c663400b80b2001c11c90ab0242002c3ae836d04da2cf43c78d9506d6449c8aa81ca8017002c003823900b208bc855812101f6090457990bb18be001406480750972014c03b806b05d64db42ed8d2d0ee6332a03bc0c9049213c4040405380b22bcc120800b000a42ac07d8a31000a002c11c805904822bcc27880c900a5002e02c87490efe002c00390ab0242043c11781c680170164002874900ee020c0038239048242ec85580fb0242043c117839115f2002c6de835703aa032408284890297291c665400b81f61dfc0a5875d167a0c94005878d041a152a0a5c1d5019205aa041c07700b200143a485d104ce001c11c8241217642ac07d8121021e08bc57c839119f6032404088cd0fd6122424b81bd010609f4229860d0155020e22c8083015703644ee40838296087482b884c810331240b5407795e601663a480770f0642ac11c822f048208fc04088cd000e01643b1813701561f7431d88af010601dc3c1800700b21d8c3a4822f048202ac301894d0102171c48840ab80ee001c11f8749045e1e0c02c81370ec6020485580fb0472315400280670c2606746dc83a504221abc71e878f167a27d202cc05902d201dc11c80ab0fba08fc85589e5000e03ec120800524fe28c20b4c0ab00ee016400382390fba08fc85589e5010235d4117806d145e0e7c092c3c71171016603b8081047202ac0038d7503fe0c3415780770102171c11c8007048208bc85587830d9e4c8c3ce875d0b220162055c0770102001c6ba823f045e42ac0b486bb0156042c01084f502fd02ae00381691b7a09040558005047204920b4c00700ee08fc1178081119a1d240b481d10eba46f43098637033a24b41e48b3d0f1e27e20e8c169015609040028cf91a7a06166498ccb1a9235442dc8d2c82d302ac03b823f045e02044668241047242ac00285c50fae0494393810b0c6e12243f585bb0bce06141f6839f0f1a1a9415d833705f902ae04085c700ee08fc11790ab02261fac8c7830d2521024e72c83d91c85020604992b90101024e04080070eba49f403b8081215608bc11f8239032e024c00387d70be21d746de8241043608440078297054e220407e87b10265024e08988ab072246f40034081800a01dc1208093097208e485587bb054202aa03bc00700ee03b4040850b046a05a42e387e704f105a6003807701da02042858763043609b40f98d6e81db001c3ae8b3d216e49f43c7859126fe42ac1b6836b01ea087a040c07704720be400281d5215603ec04085c70b8a090425c86b70f4e07440d74081a15601dc3a480ed010208bc120823f04150206002823901da42ac07d81d500ee0be4398838308c209040b4808109e205aa0b4d0ab00ee1cc40768169003a00a40028239266603ec5d98226810312e40ea82f90d6e02043d381d082d30e0c246924d018204c42de40eda15603ec00281d500ee001c11c82f90e920904076824d045e08fc0b58267119a05a41c19315090e17ba126c239048201dc85580ed000a03ec0ea82f90e921cc41c18489090e0124117823f02d205ac1338435262a167c108810504d601cc6fe405389720754029420b919a082c47040ed8a0a2a3c1f440819a6a34c4040921880ef01dc0768235800e28349bc8d6f04da4552076c00700ee1d8c85580ed043609b411f812b01ea09e210dc36d000d05e639f84171c6d03b600380770ec61d24281857d2156044c07689110f1624ac33540eda156044c0764077800e1d2403b90ab02f2))) (q (q (ReplayFast.packedGroup 6 0xc405790ab0466083c0c781eb80ba02bc11990ab008e09da0dbc761123500d61c981b700690176057805d02fd05163bf825280bb017436686c103d502763c0814480bb02bc855810b023e42ec119804701f60014018861d041e027417985c9119a289423e8d7500b9083e08580470e92052c50682eb127a08160078392813b02740f5c031015e001485d90ab023e086c17e8ae8813b02bc30e87672156042c08f90bb0466011c07d80050e9200c43bf839112d203840f5878f0f3a0c2c36c876b1186218401080e105dd008646687eb0912008404e8867185e0e0a0f5c0af2156042c02383910c3a1d243bf8969023e03ec0028031014a07ac32382f283d702bc00290ab023e042c02383910c3a1d243bf896901c242ec01885d9091201bc14292ec815f38e46538a79015d03be57491f0815f329c05780ef26f2081403681db0b0e066c2f540ef994e02bc30380ee83b709b4194829e81df329c05784e5047608b405781db0117173404540af8ece02bc53f40c5a4d603149bc40af841e02bc07787e709b224549bc40ef841e02bc85280ee815f329c10780af0b161fdc9358a0d0fce09a43b1823b11ce0102057c22d015e171c0e1cd5d0de2134c2c081c322c207ac1b3800f02e5083e653826709ce00c416382d50356230c44686451b8e083a133c2d1058e0b540e880310ed623243d7826701220b7c38183df25dd0b4616382d503a200c43b588c3111a0b72163c2d1047608b445585290b2648fc163430b8efe22841f840f9831e1b6407c42fd870e35620c7c387031d0bce17982f58e9e0e1c55c42f381c21dac461886105dd0bc672a9357070e2ab2177c5bf04af0e1c5554207888a1d842be8906837b1e0412b41ab870247da077c0050ece03bc5f38c0281df001401887670356033e9359379022a03160de8201040e1f9c3b180cf018a32a41e880ee85bf0e045d38b9310de2e1a14ec38105390b766e3853725d9076e0028031247e09bc1c081da841f0e0410741ab835625642f9820a85ab0e043f842d1a3fa257c20885090fd1022e455808a859f164c403804d059704343f442c7858200c4574907b23e2101c018853901f6019439e8c4915221a6c3908623104a0d345dc42c5880e41ec160c77b1999064e00c819302124a8a0fbc1f70a950afe23f802a8483172c50887ea841b083412083b525d900be21f802e857744dc6f182bd00550ace15389168437086c64642b1a00219747de42af8ba6164c69742a7857a0e7a14ecb870ad22e4a142c3b3074e28da13fc3b3148509f685581270f7505461c4815084f309a4506426f87022dea135c2850ada2e5a133c381006209020edcb8b109e076a114c2290af5095e3a385051b6a14a2129c6311bb10926124911c846b01fc11a424d87020de45ab42498ece0014226417b8f9a371a03bc62300ee040c0bd41db8812076a120cbab171617cc5bd423f85de2e2c2048b7a847339ec215417b8e3605ea026c507068100fe01f804c815311140544235876e1ed2117c3b3239d08a611486f0828f15ac0a34227875a147210fd0871d66350a10ec31d05ad086e69385f31989083e5ba84091705083659d8b1b0be62c9a105c38112c107fe2f38487066507ce3bc8cf283bf0e0442741db8e7606bc461876b0e264a720d7c861035d0766215877923e107463a7874d190103861c380e083971cdc3b79312838f2ef457b82f116d507164f683ab076e0ea20e1c5030b021d8c2fb41b7a416451c1b441a391921ebc46187cb034506c624081b704b506be39986b48347126437e84610da235aa0cbc79b0fe5063e0028aab0ad22ae20bfc005225105e62e285bc82d724e49ab893a82d31dfc3b64159821e1d241198323129a228446a4151870e24fa044c0892495052e0029238827312ec09c4145919a0b1a09ac1351fe1050e3448a5e806b196401a82e6826f04dc3418c8f00fe2d3209bcc8700fe2d1a099c9e9153601fc5374127800a4d3a092c10b023600aa07ec3b3152103b64458e5e819b00141d28d5708e102366258c390ace30fa041c2f32545020639d88b680f7001413d405180a231e203bc4091c8d015602a893a80eb17741de839a80cf08cc49140618d7a2a8202fccf11a4a159c6614053846e014a02ac5691271014e4908d2280a3159c636401f91564aaa009c1e510ad001e3418a56800b001453c80068017049c4434005800a002c3ad90b3000a1624005c005000e004c3ae800b043609b41b583c91015004e002824100161d2400985d7000e08e45798dbd0eba42ac07d8121021e08bc67d836d03620a5c57c8b3d21661bb43c687870aca015402f8325096a071400f8c5f07f2076414a855909fe335200fc5f1071e22047fa83e31f59004e0028241000e08e46de875d05f201ec00980ed24fa42dc2f8821108ba086c14b82a7110203f40994013800e47a4002c00b0e92004c3c18007047208bc11f8051026e001400f839119fd00160098007047e08bc3a4878300a204dc85582eb0ec6090400580050c7622bc12988890f8900160098007047e08bc02890ab05d603ec120823900160014030806713ca1f9c1d092f7079213740d084b9065a277435b86b10f4e1ddc2768d5110ba27fa028c077002608e4005874900a2054467f4051800a004c1208239215603ec196805325621f740bb80752146) (ReplayFast.packedGroup 6 0x1d4c07340f980ee4ae403b87d701f201dc6de800d000a023485b8565023202bc2b280c5016e19ec1bf81fd172e16e45bd81350be200e473f92b6823302bc4ed86230e7a25ac4e189ab0ea616e407389910ef604d44db40f980ee003400290b70b22336a077c37f171503161bf8bc0816f0dfc5d540af93a60dfc5dc408d8eba2922045c04d11e6109c091853c80ef00340028c0280830cbc14f400d80ba001400680410b36017a006c005001a01040368a7909e2166c02e863d027616642728ccb1a9229c405d80fb178605d4081820914c50106006800500ba01046de807715ea48ec045823b14f203140468623015e10242738b78815f29640574077801a001403b827924d64de42c5810903c2227c9b64077808236f402e8d2d00ba00340208dbd00ee02dc6de840909ce017464940b78e7a33e42b380bc80830174020800524fe017e1d78bc2808349fc02f80b704f20424935858b26f21d8c11d889f008102de00282790b1618f45c8405f80ba017c53c80b701de068409a92b081df1cf434d87cd23323522073c4fd1a2e0a5206acbc301961c743658a62819713f45538a62815f022c1d780af1d1e2e5205ec3050e321c6c77b86428177188c39e863f1c8e224c38d921e816f01746a8405f801a49fc02f805d005901de02e8cca80bf017493f8a79000a017c03b808d0cf6032c44688b307be1c0a046c3af176d022e1d78b8880ef0ebc5df405fa4fe00340458a79000a02dc02f827926f20424034cb590a1d017e02e8ccb0e7a02ec33d80cb00d20b0c449877d0e361e9c28f80af00a2017c04680770572298c8c081a0817701746a440b780ba49fc6a840af975246945c4408b801a058c02e800524fe022c13c926b021205b204ac5671995022e0c28cf8805b324c2048cca803f02dc12c400d801a13c4006801f005a0474116808a805b163c2e692ab0a7a141c21080ef0315007e006801f023a01b40458269053e003402e801f023a022c13480290232166c0028af50e7a02540d080e70d6222c419e8777231200b412f8d71080e02ea04aca6d001a025418188b8812b0174006801f0232166c07d800515ea02549588182812b003400f811d01160a9c02e800d0232007c2cd80fb000a2bd40ea8182803f163c2e6853d255601b42798421003e09a407c9188801b02bc002805d0e7a00340b580fb023a04342c982cf00da42dc91d81c303520cc427a822d03b6025405e852901aa357c0b981f5051607a487c882b0342259c34d8605104a075a0d4c0af001a0b3c2c990b700ba05ac08e810d0386001491d8a7901f6073c21c81df0352282415083991a9d06a639e92b10d6621c421c81bd035242c20e1c2790de210f401541a9838606a20efc22d0a51073e2c9806d0d82216c1658411005e117a0e1c46b1a2506f651d8c5d0349066e2f8897a801b066c2c9806d100e106c444804d001a210a0dac7f511a506a66368c79186628e43278c728337165402e80af000a05ac0b6c0fb02d9060e39e869b104a1ac43bb800516e2101c32187210c460d345db416d94c634b45e18b51192607ec11a400d821a0474036876104e24d4c006844e82d701b416940af92be03bc455842123f9017602e817f015d033e1c4838702d502be71c805d815e017431e80cf022b2834070c005060d033e65380af184a033c31e805d015e0384737803124d603ec1c08b8b022a15cc5d5411582da2292067c0cf015d04263b1926b0b16042408a802b05d610f42af40e1a1461d8c0188229101e070a057c0e1015e063c02e80e1000a42ec1c389df00624bb2057c0e1113a02ba09ac6bf090213641f6873725ee35a40f7929081c3017407080af0062139439e82d50356230c44686410e320dca070c05d01c239bc05780310ece04d453a874f0b2608e42b684e514ed04d605785931a6e4314077c2690c21038668a80af80ba00c405780e101de42ec09a8183031e066a0c1c18f0305066e3a4863d15d64bb417c83bf042e09f20c1c63d05324bb208cc06d26a613cc17f833c81df00c4057805d03be06ac4618381171608fc6ad8ae281c3017401880ef000a42ec09a80e10ed64bb40c188c281df017416a8031041902be85180af09e202bc31e805d023217342c781f10116088c127806d1cde00c40f580ef01f606f45b881a9080e0e941cf864502ee224c0cd81730f46359c0fa81ff15d206d452e41bd9cde1cf4160826f0d362a4441287210c460d345778a0f128e2ed20d4c031015e017408c8e6f01de03ec5b884070c8a22543df907b0efa1c741a68b6a823317341048119039e154a077d037058a11da057d0a30e8e0174018863d015e164c127806d072603bc0b8804704aa00a41108843053e14cc38640ef80ba00c43b081bd03520c040774011903e17042688010815f02bc02e863d03d7093c0b1c06d26a60bfc19340af8b26017431e824f00da02bc0b840f991620a7a057c03100ba03ec08c8e6f25da314c3118dc71522225438e87bf069a09aa02ec0af02fe017427280f8826b001417a40f9826a00c405790ab0466083c30e810b03d6017402387490b3203e43b08877087e246c102926e826b02bc855810b008e0e443bf861d00ba1d242cc81b709e21b0405790ab0216011c1c8861d005e01742cc8233000a00c4129893708be086c0b188030269094e26f83ec8437)) (q (ReplayFast.packedGroup 6 0x1e0c3dd88af05421a8407640658042058c0668233048a42ac0428749001a01745e8800f00ca167c0828adf08ce019c149828f1d720b8c74680a70646035c0db40a78422279475380d91d4606b44974067810a01740b180cd215608cc01080650b3e04141228067021e04c2033c211014e03a47d3406595e602b2010c085001a01740b58163019a42ac07d808500ba008485d861d023e019c02f8d4f15d20ecc531405f8c6e0192010c163019a08cc85580fb010a003402e805f0e6200842cf810515be045408c81d502560e14063411580ba00340428163215603ec56f81050b3e09144f281151ada0e948a88e311291045602e808500cf07540518140804300340b180cd046642ac122802d0d8e021402e8af30226019c010811502d20e141d9892e82d30ecc4f4402183424ac42e38020822b05a456f40fd870a263a066c0cd001a18f402e808502c605ac3b0836d04c6011c8554035806a29ba066c1630c7a029408a863d001a0944042805d02c6029485d832d005a1cf457480cd01fa42ac21a80fb0446423c8c68177034903f6042805d01fa353a066c08502c6029485d805d001a428c31e8251065a05f4855843501f6088c5a88adf019a050438c92b114c6078c10c8c9282fb0cb40ea818882d32a44311838513a1050e2b08ad082572a4438f8623030504668b68118814b0214006805d15be0e144ee4035870a2552016c163010a003402e863d0f3a02940a1812b2156011c0b6817d07ba1d24855810f008e1d8c48e850d02d208cc579802d17764a343c48034805b1bb421c8e8920be20a4016901482fb18f41318a0c82db2b6c1c289d88287045430e850d04ca052a095c0a5010a058c3a4800d00ba18f40b68ac7028611140be90ab008e08cc1758207120a04ac9028e6d0bb615941d992b10e7a1adc3d689dd217e34b20bec00d010a18f40b68ac7014a11140b190ab03ca011c131861e82db02943b1808500ba05b44ee400b8226002a056cbd1001e1d843a4863515322c242f8896708d223a2052c0a5010a003402e85a6814b058c042800d00ba029485d8af32156043c2cf8105008e02b448e823302fa04c604e8118815b04e419c8ff0814b02140b1879d00ba062c8558245046602b43b081310216047c04e81590f0648543dd82e1056a029440585d882b3325c4b3873d02b2298a098c0ad02c6062c12290ab010a1d2402e821117a2066c3c188e900ce27942cf81051ada3e9c1f191510261066e0078761048a42ac3a480a3072623a403382e902da2ba431889d4815b058c0c58245215602143ce800d00ba06a4085861d023e1f7c6a881bd0a920b64172881f0872066c8a680ad005906f607d8e490282028c0c2839100cb1f8c03241858dda06120d4c00d010a058c119824521561e7402e805f0e5a06a40de81bf05b20b941d287bb014a171c4f241a9801a058c119805f0e5e017404280a315d206a436081bd037e152416c85c2837f08440fc8f94837b0034042805d0fbd06a64ea838515ad062e0d4818a834b4ac40d241a98ec2003431e836d04c6011c0d3d0ab02c5062e006833900ba021409c832d1c92062654886231a9104c63a488e904e62c242cf81051fe103067f38fcd072a3dec09880bf01824a2400486f5030b10e47fb406b948201ac61c41418e7a2a4434d871f0c46218c65e81410a41060e1dc8559197905f657981050b3e13bc39781190e221b0424481f7048105d699981748287050c4f4416b95be19fc6a44163810a003453f415998ca089c68941219c66422a07ec761231a415c7b340858eba165c04240c58ace2aaa042d27f010a0d3c090875d018a47a4006823300be36ec042815901fa1a248f640fd8eba151c3c3824521561d0c037808905d218848598565257203ec0b5864111261e9c6e2818901fa24a20acc75d0a8e1e1c09080c5048a42ac8f48743001a08cc02f806f01120ba43108dbb010a058c4d9868904fe2a42042c75d001a048406290ab046603ec8f490b32572159402f806f010a02263ae85470f0e36ec855874302f902160068aab055a2ae46ac829480df1d742a3878f0f0e1e346dd8233048a42ac3a18631010a1ce41748b2b11c224740ac840109f201bc05981a7011105ae3ae85470f0e36ec855874302d605b40bec0d7123a1ce41b6840107ee10fc13a81c908a905b6108836d001e0a6a0b5c75d0a8e1e1c3c68dbb048a42ac3a18631010a0db4174800f02b2143c14d4163870a266a090c00d015f02bc1be838512d5031693f875d001a18f48f480c5174603e6855812104c60db2062c00d0c7a093a057ca81128501de52786088037006c02fc36b232a0db2006c05d000a03e40068dbd00bd003603b80f9001a001405780c50b1902be07c816302da05ac53c8005177a05f4006923f12d602bc33d86d307be1bfc459888d1146087c7309059080e0a8423088d5074a2dec0ca846b10f505f60028dca82db058c07c80050d8205b46178d6d05720f1c0468009247e18dc3c8416d800a372c07c416b875e03e20b1c0f9000a21020aac17d173904ee09d81550b6d04ee78781491e2d04d60df82e6823317c44b3902481f301dc95c80771b7a03e40068005023229e41bf873d10921ac45de80c5015e19ec970411980ee03e485b85910aca0034002873d13ae1de43128a7901cf26ac4e9896b133e) (ReplayFast.packedGroup 6 0x92c02e801b048e001419680070d86014c089810b006600d4748802d0e92065c2cf8459010100b60d0802c800f00040098247011a315400d8005067204e403586bd0dda10e495881851c9a3bf40418133026e001a035c0010026091c00d808d00ba01ac042402f805e057a035c2370496315404e800502720ce419680fb080e104c477812501ea03cc01a816d00d60d6c0168e4900cb1a0c56f402d805a019c07e83850e7e0192035c0050e92028c04c87f302f2183c7218e41005a0bdc035409983420264523806681472b7c2cf80671c860bda04ec00501f6047c13b80350422037204cc1a1148e2aa204ac9df055a10aa046c013000210743648085800a00cc2d24081842202aa032c92f06320b5a00dc01300020174002875d007e49fc00d405da1560002009c00100260014028c00d159a0e1c032401380260002010c005001a004c00cc15115960e144e44013800a0062000c001112202bc000c001047a004c006927f23cd004e000823d00b9000604280010042004c0008c25010900060008ca7002613c404280130b3201b45d68001010a004c04a8a79011a08c40e8813d0b3200c439d8e6f04720a7402888a50ad202048f881f30db6393a040c06d0b3218ac35e8181013a05cc30a82a480a304f42cc81d11cde08e414e8051046201b416088a50ad202643768a2f23e21b6c0408fdf1e120b345d240998c561af422484df11d902560068b6f00010236272801280030004009808d0b3629fa046ccfb1265020e5a68a5f05ae323a03fc29513450006000801319f63094601400194f200040098cfb178500060098cfb010a020c3038cf909ca01b42cc8051199613f45a88a631926040c03f80010ff6210c203903f03ea05ca042c01319f6300a041c083027a004a041c00d00261f5c69e406b998e31a410e8a408043162c18d40138026008453f4051a2ee02640ba4021811a01440358021010a082a010c05100d60234105808314f200c416a898b00420764010876b11861cec2248407035e32ba046c01300d60234118809500d601440188013014629e436c8b971082300c2b680830356229446184fd10c2147c203844903b102360358051006202341c08ba510822f0453c8157063e314c4248bbd0da60202046c06b00a200c439d8a790146314c5cb8bc10ada02340d540a387020142046c8c31146023442481c70d6a01e4737408d918621842248407083a107c74781a318d501ae028800d16dd01460098d2d00d60144009808d0462025627a8d6f18064de4084887e811b01ac009800d176247fc13c858b172101ae0098bc300a21d04009806b0d86060457a8c03010629e404692b119f2332c8ac8567069502366018449080e10740518cf880a301440098065011a02169bc827924d6042412182eb113e358a02fc41f010901460098bc314f2004c67c806b0e820234041801315ea0294958805f00f2025402840a580d6023404180130892101c209841d01b6028e57a8ccb0ace13ac06a8d130b96064a04eca050406483c14f408d8026300a042c1cb1b39017e21c805e8107164c05090cd048618a4118839680bf353c839805f1a9101ae0098065801a34f202fc6270aa901460658cca8073458c90240218e9e1d3466c4013a4fe1d743a1800d00261eac2a3878d0f0e00e4010906c8073004c00cc75d09dd004e95c801300ba47a43ae90b30aca2cf43c7878d011a43543a181810032017c028807918be00e40fa90490e72188403281fd12d501963a0837f01cd00e60328b8b12d600e412e40658e821adc6c887a70bb628446d480ef020221ea02fc7430c56200439c8b2b01ee020a00cc0190e860f0418081910c56200459592a28073176c508803880bb003494240138026014605b89c28027004c0574021921e2b92009d2b900a21d740098b3d06d60f2485b878f0f1a47a40c08a4f0042144c0ce89f8804317c409685651cde084402e8021027501762f893171b52381c6c84051a572004c73790b70aca2cf43c682310f1e1d743a191e9030200640288c5f189218ac4704051949e014439f80ef262d014600c8d910bb6008428988e10b7a06649449287258100866d4837f0071004e006801317420dfc4dc40139cde0034094821123d204b451e8dab001a42dc2b28de90e7e1d045c0400d80420294006859917a209d40078cb11171003601084f1010a01740b1800d00420294009805f256242ac08f90bb0c7a2b1c21c84e500a2019407f83b30b5e297a02fd0ab023e187485d84e500be075405184f100a318f4563806a8027058c05290bb004202143a4800d00ba18f412881a70236047c0928225002618f42788050802718f48a081e504a21dfc04e86bb042e06cc17d87ff00250276196863d158e04e419c8e4900d61afc0d884db1bc61eec4288a910182188c62b406ba0f62a44311914e805b250401689e880a32b1c0284067870a2672032c1690285014609c8339030900b655b8147155100860b18749019a42ac122823300420bac052861d1ade28340a58447251a20c46bd402182c603341198245215603ec01680850e92003402e80210ec2019485d861d0216047c1858633013a2b7c9588d4f0be2259c0338293051e01443c187bb115e1b94937800f1d75014664b873d01461acc34d887110c601ac290867909ce0142033c63302b2)))) (q (q (ReplayFast.packedGroup 6 0x4049c3b3215e28a2032c6890d06304a01fc08d007e00642ce90692166092c3c6872f215642ec2d2810b08260192046c37d00022d9a02fc043083601348ef403b80be00ec5cf405f8002001455e8375180900ee00091028017002c089803b0a0e235a005c41f049608dc021800a8077107c9758014806b1094364844900be0d4401a803a8117345400a408986ee00c2043c15516d102160c883910d7e0e7c0f685c281070dc400c408192d600144a1407f8b3a2a541bb894280ef1754045406f80022992035c00108990186000826080b7034c56e4053868a00045e640438b22164c00a40358a0a16f405891d31b1100ce0008c2c80330064018c00106fe0e145b38025800a2a5200cc001130100560308c02801f00a400e8254801b009400a800f008642b472d8fb900623afc019803502c23f8c00680188067009402190ad002a00c475f800f1f36056c00c8117059224d2018c025008642b400a800f10223e6c1648033126a045c00cc015001e009402190ad1f72014c75f881100623e6c1648f5913c624d40fd810b1512016c0cf8a7b003202e48f5405b9efa38fc41a82db1fa1014e00a800f004a010c8568fb900a63f8c01a8dfc80a7009402190ad01f60054007831500a607d445e82c91eb23df433889e30cb60f9483f883b0f721f243f281ba80a7016c029817319a5014e0218025215a00541a4800f230a3bfc3f287b90daa0b241c6403581a20bb445e8f5901e23df2018c0150061003608b803510360ce400682e516a9010e00a800f008620440298fb90512402a029c00f07b63e1c1448fa68087003c0218289050e3b1a021ceb105263f1a012c015073e42ac1d0804701e6009437282d92672014c19c4025802a003c0128fe31f620d5454a8015001e42ac4068031902237f2012c015074205dc85580fb001e009414083d9012637f41f183df1cae497c1648ac913c5009600a800f07b23ee200ac00f123e0f34001801512920a3c1448fb0804330ac61086d3184d005653283cd2156005408590bb214603ec023911d13d635645558adf0e7e010c56e8031029a0a843e78ad3004a008456c40318e7e0f3405f8309062236b40bb8031055a0a541178ab90b0a2b12018c73f25960e446f18acd00622a72021d11d10362b7a010c09f024d005648f83cd14ca000c8558047001e0aa401080d9101a250a001c0030029003e00785df04f5003e007930325ae09ec1878043267601f456f4043801e4c0c86c839f215a1e847f1827b25ae02d47e8806b059a3bfc0218097212e098a035c43314dd003e3d0806b001e3ae41478ec680d70a3414987a11fe1019e2d085f480cb235c09740258c4e0092004c6ed061e11bc0044061800a00d200dc01b01d50176000824d24062e5202ac22b03a501462d085f08097048c4554045824238cc509403d8a8215347b640399f82150c79e403580021a3a019c1f5027e00cc154803d018500ce0a480df11e900c620480bc805f0004124402d800201f2011c22304aa00148a04019817e0062010c3e724b5006e4098022803302cc19f4015829a0c0c1cf400d87aa02fc00640138e7a1cfc551400d81c60cfa005c8ab0a71001e26586f4800300043a480070036002c39a87832156011c0068013046e1e043c4877f212e11148f1906d0372059c47780150b0600e2006cd6f141a09d41399271024a111c6bd400b8036001c000800b0c5223e2005c00700021d2400d8bbb0016283430e80e08017001c000874900362eec3b18005001a006402e800b008e0084119891d11f6108c2c48f8880430004002801b00ba011c1318bd08037001c0a580008027001c0008005001a4ae400c40078002001400380130036091c50a80210f060a8c98f91e5008a2f5a010c0070ec2006c31480010e92004c50a804b046e238494d81dd2155004e02e8001000a006c1238339000e1d845e8800f00261e1c1c984630a8e0082009c7610c521d24139824b11c209d494d8b2b010e07740548012804300c409c401b80020014028801b0f9e001a00dc0070002001400680191b62000400d80070ec2001407c800d00322bcc03780888037003400080050032001c3b0874900ba03ec0108bfd0e7e33ec9bf8acd0a8e42cc07a80f306d61e3c2b28145155e006c1e489f9199e14844308863110601dc2578a4a80372abc267801a8043001c0008bd104e6003400280190e922c2447487870c91006e1c2807e8027454c22481c8800f004c0008005000e42ec579801b070e0e2402a401ba176001485584ef00621d2c07d8af30ed6230c43080ce8027000400390bb2156043c023802100a600040028007217642ac08784ef0eba00841238237008e2bcc0b6801306b60184032843902720ce43768e4d256200d40ae816c802700040028007217642ac08784ef0eba0084123823702720ce407d8af3002623bc22486ed0872006c00284ef0eba225c56f82891f69006e95880c915be33e414a8066802704e419c80130d7a0612009c8ef23b5001e000801300ba092c003801b00a6042c0bf401b8002001c36c80310026091c00d802f0d7a063c002802c805f004c000823700ba091c1258007003605fc08588ef1242049436c803101f6063c00282570ed6230c43082f1005e00b200dc001000e006c02e402d870e025200dc11f02fd001e04680010026) (q (ReplayFast.packedGroup 5 0x4c0c01f8033059200840148acd0cf6001402e8d210ade159c4a190a3154901167a080210079010e002805b15a500fe3eb8010807b001455c80050bba2b1201dcfab1f261bec7d640398bbe004201acd57232e0e92019c033151a307c3448c12806700cc341867f182d00ce56e867b151500be0ca803a801b0014006402d8112020a001c005000500ae1b880808053001456e4017805200ac00b8dec8057194401e4029807e37b42a1901a802f00e42a1865320310046035802f002100562d4803a8023001402b400b80161644826908c80170054272808b0016010c01d8889100e047c07d80110d921b3435f802d038a11ec3bd86b70d721ea43df8017069a0d0c02940179756284c5b4864f17290046017800b100e047c04585d30836164c29a84fb09ca010c0008889002e174c20d85930a6a0044403811f0116002c3a0804309ca04740da8461038a13ec01d888900c212942ee8032802f468401d8bab14262da45b28b95010e01d2008c807023e164c026810d0fd229fa005c04300161394014841b00c613a42e980010a76173c39b85090056005c008809100f20acc03881ed0575004689691df05660af4008402b8ba6106c27491fd011e20140e6818d042900a620d800b09ca010c0888123005201dc025802b006a024403c847f07222c3201ac00b0ba6106c2728063008600a4091811111a60afc02f40298246106c03185d3000200a401a91df057a0214038403581220704038807880171394000800b0d7e01f400a80431112000400586bf0d9a1b2401d877b0836174c2c98807023e14d423d804509f61a6c69e8bc319f2353c61686250555002e021888900761dec20d85d3005e259c00580150b26201c08e82af0a6a0adc27d81b508c216ac3d4811f008a11ec35b400b808622242f88073001629fc84b85d31112028401a804e8087010c6d740958b9200ea049c0212159020e041896a810300841bb808080e7091c039405780422b7a01fc541020d006e00d805d007e015a046c1e9120101ce11e8a7e80cb26845ac899324a2084a02ec065000a01745c7406580422aca02ec00106e22fc201fc475056100ce1a4805c80632bb40394003879a247c001402186ea00841c380328043006401080010b3a206c6154021807e00040188bdb1302167402c80211835016620e92010e5e42ca010c021000200c44c087cf18421a0c92c817b11690086000808d0df200c44c087cf1842428c5f48093007e2f6c3688021226e200460d805904b618e421a40598e7e00042068058807f0064000808d007e428c3e78065012a025c07d90a8812f00045f48c211836102405d4095811a) (ReplayFast.packedGroup 4 0x368598010800b0004016400380de0006000801125720044010803f000a006448f8aed079a00c48558003008e00cc40d800d15ba13e400580590052004c017802b0f9e42bc085885110fe42cc3978045057600f401a8043004a00ec150862507c21552022c09500420014398872f002a0aec2308043004a3564858403380220084002807e805f2ac45518567157d00960108ad88033004400280210112250c00c87cf00f500660088005004202244a18019004a00cc01781f5000a00840448943007e0112017c02f215500ce2ce8f58805f00bc01280191e5a001401080891286428c0b2800d018a2ae2017c005004200fc5624025804a00140108089128600fc0fa8033005e01162b2816f022e0114562402f805e0042022c00503f627aa019c021152900960028021152a0044012802f800a008404489430b3a0b22012c025000a008404489432146006401f80290136001401f80210112250c851802916b22c747a08543157100a65438a890ace2a12012c0050042022485d894280330004002809300220eec00283a1073e42ac0799303004a16742c4859126fa00bc00c803f00a20112012c0112156011c1dd839f04460e84079802511de248446c9068804b0eec1cf8005260600a402a8021004900a600883bb0e46177c1cf80051036))) (q (q (ReplayFast.packedGroup 3 0x1cbc1f686ed00820a5c01b400f80420094009878d0012003c01c83a1073e079c237921300da4c02007c3cd123e2bb4475808d24b604d40324009801a1cbc009878d004a0084004800f079a247c57688eb029e21fa007c009000a006c007839f02a6008a004c005001a1cbc009878d004a00e4014801f00124302007c0250022008400d8039005200040158a6d1216038c56a8b1d002e003c0c3402b8002006c002815304aa0884860401b804a0034009802900720084397878d0b4a08f441c8282802f0f3400d937711a2005c7e140118e460042014c81b0021009685b80108043178400840198b3a0042009d0690021) (ReplayFast.packedGroup 2 0x400392ff0896131c421850f004e007446a812f02e1001e008802100a2009401480390036003c036845f003e0a440038171002e45ec024401f804a00a401c80210022004c3c6800d0012003c036845f00ce0144397800109b212c41f686ed003e02fc1008171002e4d049b0401f805200e4009878d001a)) (q (ReplayFast.packedGroup 1 0x440108039005201b40728009000e002c26c8b1d002a4bfc250845e80170a445608e1f12b60052004cb45001601a2003c02900720084008800900da) (ReplayFast.packedGroup 0 0x6000400c802c8007000c0028e75000a003439880130f1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43532 : (runProg 6 (evenMask 217) (s43532,get4 s43532 0) p43532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6339 := (m.poolC false [15, 46] [60] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h63 h64 h69 h75 h82 h89 h94 h96 h100 h104 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s43532 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R Z7780 u116 116),(R u1 Z4 1)⟩,⟨Z785,Z4935,Z785,Z785⟩,⟨(R u65 Z1703 65),Z5485,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6324,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩⟩,⟨⟨Z268,Z3758,Z268,Z268⟩,⟨(R u28 Z975 28),(R (R Z5087 u63 63) u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1905,(R (R Z5742 u63 63) u127 127),Z1905,Z1905⟩,⟨Z2671,(R Z6704 u116 116),Z2671,Z2671⟩⟩,⟨⟨Z456,(R (R Z4550 u63 63) u127 127),Z456,Z456⟩,⟨(R u71 Z1161 71),Z5220,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z5826,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z7006,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z618,(R (R Z4812 u63 63) u127 127),Z618,Z618⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5376,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2272,Z6030,Z2272,Z2272⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7392,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3546,(R Z7832 u116 116),(R u65 Z26 65)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4961,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u100 Z1753 100),(R (R Z5502 u63 63) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2507,(R Z6444 u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z306 7),Z3801,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1023,Z5150,Z1023,Z1023⟩,⟨(R u104 Z1951 104),Z5761,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2743 u54 54),Z6772,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z483,(R (R Z4730 u63 63) u127 127),Z483,Z483⟩,⟨Z1198,Z5271,Z1198,Z1198⟩,⟨(R Z2159 u46 46),(R (R Z5846 u63 63) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2946 57),(R Z7177 u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z647 u69 69),Z4869,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1496 u89 89) u94 94),Z5397,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2295,(R Z6095 u116 116),Z2295,Z2295⟩,⟨Z3318,Z7460,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z905 82),Z5019,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R u100 Z1796 100),(R (R Z5558 u63 63) u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2582 u18 18) u54 54),Z6517,(R (R Z2582 u18 18) u54 54),(R (R Z2582 u18 18) u54 54)⟩⟩,⟨⟨(R u71 Z331 71),Z3854,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1072 u69 69),Z5174,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1996 7),Z5783,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2807 126),Z6853,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z547,Z4766,Z547,Z547⟩,⟨(R Z1234 u96 96),Z5301,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2194,Z5864,Z2194,Z2194⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7224 u75 75),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z683,Z4887,Z683,Z683⟩,⟨(R u32 Z1556 32),(R (R Z5416 u63 63) u127 127),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2346,(R Z6175 u75 75),Z2346,Z2346⟩,⟨Z3373,Z7614,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3708,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z940,(R (R Z5055 u63 63) u127 127),Z940,Z940⟩,⟨Z1871,Z5584,Z1871,Z1871⟩,⟨Z2651,Z6600,Z2651,Z2651⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z3990,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u82 Z1109 82),Z5194,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z5801 u63 63) u127 127),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2854,(R Z6899 u116 116),Z2854,Z2854⟩⟩,⟨⟨(R u28 Z566 28),Z4792,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1359,Z5323,Z1359,Z1359⟩,⟨(R Z2240 u75 75),Z5956,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u121 Z3059 121),(R Z7274 u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4905,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5467,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R Z2425 u63 63),Z6252,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3430,Z7698,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3509,Z7791,(R u1 Z12 1)⟩,⟨Z797,Z4942,Z797,Z797⟩,⟨Z1729,Z5489,Z1729,Z1729⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6340,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩⟩,⟨⟨Z287,Z3763,Z287,Z287⟩,⟨(R u28 Z979 28),Z5095,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1914,(R (R Z5746 u63 63) u127 127),Z1914,Z1914⟩,⟨Z2679,(R Z6712 u116 116),Z2679,Z2679⟩⟩,⟨⟨Z467,Z4603,Z467,Z467⟩,⟨(R u71 Z1169 71),Z5227,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R (R Z5831 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u104 Z2914 104),(R Z7036 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z625,Z4851,Z625,Z625⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5380,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u100 Z2276 100),Z6040,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 Z3197 126),Z7420,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3570,(R Z7851 u116 116),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R (R Z4965 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,Z5506,Z1757,Z1757⟩,⟨(R u121 Z2535 121),Z6460,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3818,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1038,Z5155,Z1038,Z1038⟩,⟨Z1957,Z5769,Z1957,Z1957⟩,⟨Z2757,Z6790,Z2757,Z2757⟩⟩,⟨⟨Z487,Z4742,Z487,Z487⟩,⟨Z1209,Z5278,Z1209,Z1209⟩,⟨Z2163,Z5850,Z2163,Z2163⟩,⟨(R u121 Z2950 121),(R Z7190 u75 75),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z652,Z4874,Z652,Z652⟩,⟨(R u62 Z1507 62),Z5401,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2313,Z6108,Z2313,Z2313⟩,⟨Z3323,Z7485,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z909 82),(R (R Z5035 u63 63) u127 127),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1817,(R (R Z5565 u63 63) u127 127),Z1817,Z1817⟩,⟨(R Z2607 u116 116),(R Z6527 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3862,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,Z5180,Z1076,Z1076⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5787 u63 63) u127 127),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z2815 126),(R Z6884 u75 75),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u28 Z552 28),Z4770,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1288,Z5308,Z1288,Z1288⟩,⟨Z2202,(R (R Z5868 u63 63) u127 127),Z2202,Z2202⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7240 u75 75),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z701 u94 94),Z4892,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1591,Z5427,Z1591,Z1591⟩,⟨(R u126 Z2382 126),(R Z6192 u75 75),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3382,(R Z7630 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3715,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z945,Z5059,Z945,Z945⟩,⟨Z1877,Z5715,Z1877,Z1877⟩,⟨Z2657,Z6632,Z2657,Z2657⟩⟩,⟨⟨Z387,(R (R Z4118 u63 63) u127 127),Z387,Z387⟩,⟨Z1129,Z5200,Z1129,Z1129⟩,⟨(R u104 (R u100 Z2069 100) 104),(R (R Z5806 u63 63) u127 127),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z2863,(R Z6910 u75 75),Z2863,Z2863⟩⟩,⟨⟨Z590,Z4797,Z590,Z590⟩,⟨(R (R Z1389 u89 89) u92 92),Z5338,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2245,Z5972,Z2245,Z2245⟩,⟨(R u28 Z3091 28),(R Z7280 u75 75),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u71 Z739 71),Z4919,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),(R (R Z5472 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2431,Z6272,Z2431,Z2431⟩,⟨Z3446,Z7704,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3522,Z7795,(R u1 Z16 1)⟩,⟨(R Z807 u96 96),Z4948,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u100 Z1740 100),(R (R Z5493 u63 63) u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2487,Z6404,Z2487,Z2487⟩⟩,⟨⟨Z293,Z3780,Z293,Z293⟩,⟨Z989,Z5099,Z989,Z989⟩,⟨(R Z1922 u69 69),(R (R Z5751 u63 63) u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2691 u36 36),Z6733,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨Z473,(R (R Z4646 u63 63) u127 127),Z473,Z473⟩,⟨(R u71 Z1175 71),Z5232,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),(R (R Z5836 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2933 57),Z7064,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z631,(R (R Z4858 u63 63) u127 127),Z631,Z631⟩,⟨Z1450,Z5386,Z1450,Z1450⟩,⟨(R u100 Z2282 100),Z6052,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 Z3205 126),Z7440,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z894 82),Z4975,(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R Z1787 u36 36),Z5538,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2544 121),Z6480,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3825,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1049,Z5159,Z1049,Z1049⟩,⟨(R u104 Z1963 104),Z5774,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2766,Z6814,Z2766,Z2766⟩⟩,⟨⟨Z492,(R (R Z4750 u63 63) u127 127),Z492,Z492⟩,⟨Z1221,Z5286,Z1221,Z1221⟩,⟨Z2177,Z5855,Z2177,Z2177⟩,⟨(R u121 Z2956 121),(R Z7195 u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z657,Z4879,Z657,Z657⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5406,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2323,Z6124,Z2323,Z2323⟩,⟨Z3337,Z7584,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z913 82),Z5044,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5575,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2619,Z6572,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z340 7),Z3873,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1098 u18 18) u54 54),Z5185,(R (R Z1098 u18 18) u54 54),(R (R Z1098 u18 18) u54 54)⟩,⟨(R u71 Z2019 71),Z5792,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2825,Z6889,Z2825,Z2825⟩⟩,⟨⟨(R u28 Z556 28),Z4778,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1341,(R (R Z5312 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2212,(R (R Z5872 u63 63) u127 127),Z2212,Z2212⟩,⟨(R u57 Z3022 57),(R (R Z7246 u75 75) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z705,Z4896,Z705,Z705⟩,⟨(R (R Z1603 u96 96) u127 127),Z5454,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u126 Z2390 126),(R Z6212 u75 75),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,Z7656,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3733,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z952,(R (R Z5072 u63 63) u127 127),Z952,Z952⟩,⟨Z1893,Z5725,Z1893,Z1893⟩,⟨(R Z2661 u116 116),Z6660,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u1 Z405 1),Z4313,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1139 7),Z5204,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5812,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2874,Z6921,Z2874,Z2874⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z4803,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5366,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2252,Z5996,Z2252,Z2252⟩,⟨(R Z3120 u92 92),(R Z7291 u75 75),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u71 Z751 71),Z4923,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1675 1),Z5476,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2448 u127 127),Z6292,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3456,(R Z7728 u116 116),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3530,(R Z7828 u116 116),(R u65 Z21 65)⟩,⟨Z811,Z4955,Z811,Z811⟩,⟨Z1746,Z5497,Z1746,Z1746⟩,⟨(R u104 Z2498 104),Z6424,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R Z297 u69 69),Z3793,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u82 Z999 82),(R (R Z5114 u63 63) u127 127),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5756,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2735,(R Z6755 u75 75),Z2735,Z2735⟩⟩,⟨⟨Z479,Z4702,Z479,Z479⟩,⟨(R u32 Z1193 32),Z5266,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2138,Z5841,Z2138,Z2138⟩,⟨(R u57 Z2942 57),Z7142,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z638,Z4863,Z638,Z638⟩,⟨Z1469,Z5390,Z1469,Z1469⟩,⟨(R u100 Z2286 100),Z6068,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u126 Z3302 126),Z7454,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z901 82),Z5010,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1791,Z5549,Z1791,Z1791⟩,⟨(R u121 Z2551 121),Z6492,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3830,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1058,(R (R Z5164 u63 63) u127 127),Z1058,Z1058⟩,⟨(R u7 Z1990 7),Z5779,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2771,Z6835,Z2771,Z2771⟩⟩,⟨⟨Z517,Z4758,Z517,Z517⟩,⟨(R Z1230 u96 96),Z5296,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2186,Z5860,Z2186,Z2186⟩,⟨(R u121 (R Z2964 u89 89) 121),(R (R Z7200 u75 75) u116 116),(R u121 (R Z2964 u89 89) 121),(R u121 (R Z2964 u89 89) 121)⟩⟩,⟨⟨(R Z677 u46 46),Z4883,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u62 Z1520 62),(R (R Z5411 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2336,Z6148,Z2336,Z2336⟩,⟨Z3355,Z7601,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3672,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R (R Z5050 u63 63) u127 127),Z917,Z917⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5580 u63 63) u127 127),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2626,Z6587,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z363 71),Z3877,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u82 Z1103 82),(R (R Z5189 u63 63) u127 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z5797,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨Z2837,Z6894,Z2837,Z2837⟩⟩,⟨⟨Z561,Z4788,Z561,Z561⟩,⟨(R u28 Z1349 28),Z5319,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2236,Z5906,Z2236,Z2236⟩,⟨(R u121 Z3046 121),(R Z7261 u75 75),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4901,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5462,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2396,(R Z6232 u75 75),Z2396,Z2396⟩,⟨Z3424,Z7682,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z247,Z3739,Z247,Z247⟩,⟨Z966,Z5082,Z966,Z966⟩,⟨Z1898,Z5736,Z1898,Z1898⟩,⟨Z2665,Z6691,Z2665,Z2665⟩⟩,⟨⟨(R (R Z436 u75 75) u89 89),(R (R Z4366 u63 63) u127 127),(R (R Z436 u75 75) u89 89),(R (R Z436 u75 75) u89 89)⟩,⟨(R u7 Z1146 7),Z5208,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2080 104),(R (R Z5816 u63 63) u127 127),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2878,(R Z6944 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z605,Z4808,Z605,Z605⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5371,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2261,Z6020,Z2261,Z2261⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7305 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z771,Z4931,Z771,Z771⟩,⟨(R u65 Z1695 65),Z5481,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2452 u127 127),Z6313,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3471,Z7772,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,Z7781,(R u1 Z5 1)⟩,⟨Z788,(R (R Z4936 u63 63) u127 127),Z788,Z788⟩,⟨(R u65 Z1704 65),Z5486,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6328,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z269,Z3759,Z269,Z269⟩,⟨Z976,Z5088,Z976,Z976⟩,⟨Z1908,Z5743,Z1908,Z1908⟩,⟨Z2673,Z6705,Z2673,Z2673⟩⟩,⟨⟨Z459,Z4570,Z459,Z459⟩,⟨(R u71 Z1163 71),(R (R Z5221 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2112 121),(R (R Z5827 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z7007 u116 116),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z620,Z4822,Z620,Z620⟩,⟨(R u28 Z1410 28),Z5377,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2273 100),Z6031,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7393 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3547,Z7837,(R u65 Z27 65)⟩,⟨(R u82 (R u65 Z843 65) 82),Z4962,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u100 Z1754 100),Z5503,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2509 57),Z6448,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z308 7),Z3803,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1025,Z5151,Z1025,Z1025⟩,⟨(R u104 Z1952 104),Z5766,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z2744 u54 54),Z6775,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z484,Z4733,Z484,Z484⟩,⟨(R u32 Z1200 32),Z5272,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2160,Z5847,Z2160,Z2160⟩,⟨(R u57 Z2947 57),(R Z7179 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z649 u69 69),Z4870,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1497 u94 94),Z5398,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2306,(R Z6096 u116 116),Z2306,Z2306⟩,⟨Z3319,(R Z7472 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3632,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z906 82),(R (R Z5020 u63 63) u127 127),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u100 Z1797 100),Z5560,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2585 u18 18) u54 54),Z6519,(R (R Z2585 u18 18) u54 54),(R (R Z2585 u18 18) u54 54)⟩⟩,⟨⟨(R u71 Z332 71),Z3859,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1073 u69 69),Z5176,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1997 7),Z5784,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2809 126),Z6868,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z548,(R (R Z4767 u63 63) u127 127),Z548,Z548⟩,⟨(R u57 Z1239 57),(R (R Z5302 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,(R (R Z5865 u63 63) u127 127),Z2196,Z2196⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7225 u75 75) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z685,(R (R Z4888 u63 63) u127 127),Z685,Z685⟩,⟨(R u32 Z1558 32),(R (R Z5417 u63 63) u127 127),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2347,(R Z6176 u75 75),Z2347,Z2347⟩,⟨Z3375,Z7615,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3710,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z941,(R (R Z5056 u63 63) u127 127),Z941,Z941⟩,⟨Z1873,(R (R Z5585 u63 63) u127 127),Z1873,Z1873⟩,⟨Z2652,Z6608,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z368 71),Z4018,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u82 Z1114 82),Z5197,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u104 Z2064 104),Z5802,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2855,Z6900,Z2855,Z2855⟩⟩,⟨⟨Z583,Z4793,Z583,Z583⟩,⟨Z1360,Z5324,Z1360,Z1360⟩,⟨(R Z2241 u75 75),Z5960,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u121 Z3060 121),(R Z7275 u75 75),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4906,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5468,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R Z2427 u63 63),Z6260,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3441,Z7701,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3517,(R Z7792 u116 116),(R u1 Z13 1)⟩,⟨Z799,Z4945,Z799,Z799⟩,⟨(R Z1734 u36 36),Z5490,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u104 Z2482 104),(R Z6343 u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩⟩,⟨⟨Z288,Z3775,Z288,Z288⟩,⟨Z980,Z5096,Z980,Z980⟩,⟨(R Z1919 u69 69),Z5748,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2681,Z6713,Z2681,Z2681⟩⟩,⟨⟨Z469,(R (R Z4618 u63 63) u127 127),Z469,Z469⟩,⟨(R u71 Z1171 71),Z5229,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2121 121),Z5833,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u104 Z2920 104),(R Z7038 u75 75),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z626,Z4852,Z626,Z626⟩,⟨(R u28 Z1414 28),(R (R Z5381 u63 63) u127 127),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u100 Z2277 100),Z6041,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u126 Z3198 126),(R Z7421 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3585,(R Z7852 u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z856 65),Z4969,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1758,(R (R Z5507 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u121 Z2538 121),Z6464,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3821,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1044,(R (R Z5156 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1960,Z5771,Z1960,Z1960⟩,⟨Z2758,(R Z6791 u116 116),Z2758,Z2758⟩⟩,⟨⟨Z488,Z4745,Z488,Z488⟩,⟨Z1212,Z5283,Z1212,Z1212⟩,⟨Z2166,(R (R Z5851 u63 63) u127 127),Z2166,Z2166⟩,⟨(R u121 Z2952 121),(R Z7191 u75 75),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z653,(R (R Z4875 u63 63) u127 127),Z653,Z653⟩,⟨(R u62 Z1509 62),(R (R Z5402 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2316 u46 46),Z6111,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3326,(R Z7486 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3647,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z910 82),Z5036,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5570,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2613,(R Z6528 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z336 7),Z3863,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1078,Z5181,Z1078,Z1078⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5788 u63 63) u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z2816 126),Z6885,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z553,Z4774,Z553,Z553⟩,⟨(R u28 Z1291 28),(R (R Z5309 u63 63) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2206,Z5869,Z2206,Z2206⟩,⟨Z3018,(R Z7241 u75 75),Z3018,Z3018⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4893 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1600 u96 96),Z5428,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u126 Z2384 126),(R Z6200 u75 75),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,Z7631,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3716,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z947,Z5069,Z947,Z947⟩,⟨Z1879,(R (R Z5716 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2658,Z6644,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4186 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1132 7),Z5201,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2070 104),Z5807,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2864,(R Z6914 u75 75),Z2864,Z2864⟩⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R (R Z4798 u63 63) u127 127),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R (R (R Z1390 u75 75) u89 89) u92 92),(R (R Z5339 u63 63) u127 127),(R (R (R Z1390 u75 75) u89 89) u92 92),(R (R (R Z1390 u75 75) u89 89) u92 92)⟩,⟨Z2246,Z5980,Z2246,Z2246⟩,⟨(R Z3092 u64 64),(R Z7287 u75 75),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4920 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),Z5473,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2432,Z6280,Z2432,Z2432⟩,⟨Z3447,Z7714,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3524,(R Z7796 u116 116),(R u1 Z17 1)⟩,⟨(R Z808 u96 96),Z4950,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1741 100),Z5494,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u104 Z2488 104),Z6408,(R u104 Z2488 104),(R u104 Z2488 104)⟩⟩,⟨⟨(R Z294 u69 69),Z3782,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u28 Z990 28),Z5100,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1923 u69 69),(R (R Z5752 u63 63) u127 127),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2719,Z6744,Z2719,Z2719⟩⟩,⟨⟨Z476,Z4654,Z476,Z476⟩,⟨Z1177,Z5233,Z1177,Z1177⟩,⟨(R u121 Z2128 121),(R (R Z5837 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2938 57),Z7073,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z632,Z4859,Z632,Z632⟩,⟨Z1459,Z5387,Z1459,Z1459⟩,⟨(R u100 Z2283 100),Z6056,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u126 Z3207 126),Z7441,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3609,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z895 82),Z4976,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R Z1788 u36 36),Z5540,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2547 121),Z6484,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3827,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1050,Z5160,Z1050,Z1050⟩,⟨(R u104 Z1966 104),Z5775,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2767,Z6815,Z2767,Z2767⟩⟩,⟨⟨Z503,Z4752,Z503,Z503⟩,⟨Z1224,Z5288,Z1224,Z1224⟩,⟨Z2180,(R (R Z5856 u63 63) u127 127),Z2180,Z2180⟩,⟨(R u121 Z2958 121),(R Z7196 u75 75),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z663,Z4880,Z663,Z663⟩,⟨(R u62 (R u32 Z1516 32) 62),(R (R Z5407 u63 63) u127 127),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2326,Z6128,Z2326,Z2326⟩,⟨Z3351,(R Z7586 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3665,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 Z914 82),Z5045,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5576 u63 63) u127 127),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2620,Z6576,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z342 7),Z3874,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1100 u54 54),(R (R Z5186 u63 63) u127 127),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u71 Z2021 71),Z5794,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2826,Z6890,Z2826,Z2826⟩⟩,⟨⟨Z557,Z4781,Z557,Z557⟩,⟨(R u28 Z1342 28),Z5316,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2220,Z5878,Z2220,Z2220⟩,⟨(R u57 Z3032 57),(R Z7247 u75 75),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4897 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5455,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u126 Z2391 126),(R Z6220 u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3390,Z7657,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3735,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z958,Z5073,Z958,Z958⟩,⟨Z1894,Z5730,Z1894,Z1894⟩,⟨(R Z2662 u116 116),Z6664,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4342,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),Z5205,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z5813 u63 63) u127 127),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R Z2875 u127 127),Z6928,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R (R Z597 u75 75) u92 92),Z4804,(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R u28 Z1398 28),Z5367,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2254,Z6004,Z2254,Z2254⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z7292 u75 75) u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R Z754 u75 75),Z4926,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u65 Z1689 65),Z5478,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2449,Z6300,Z2449,Z2449⟩,⟨Z3458,(R Z7730 u116 116),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,Z7829,(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z4956,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1749 100),(R (R Z5498 u63 63) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2499,Z6428,Z2499,Z2499⟩⟩,⟨⟨(R Z298 u69 69),Z3794,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1002,Z5146,Z1002,Z1002⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5758,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2738,(R Z6760 u75 75),Z2738,Z2738⟩⟩,⟨⟨Z480,(R (R Z4706 u63 63) u127 127),Z480,Z480⟩,⟨Z1194,(R (R Z5267 u63 63) u127 127),Z1194,Z1194⟩,⟨Z2145,(R (R Z5842 u63 63) u127 127),Z2145,Z2145⟩,⟨(R u57 Z2943 57),Z7167,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z641,Z4865,Z641,Z641⟩,⟨Z1470,Z5393,Z1470,Z1470⟩,⟨Z2287,Z6076,Z2287,Z2287⟩,⟨(R u126 Z3304 126),Z7457,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z902 82),(R (R Z5011 u63 63) u127 127),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u100 Z1792 100),(R (R Z5550 u63 63) u127 127),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2556,Z6500,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z328 71),Z3833,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1064,Z5165,Z1064,Z1064⟩,⟨(R u7 Z1992 7),Z5780,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2800 126),Z6836,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z518,Z4759,Z518,Z518⟩,⟨Z1231,(R (R Z5297 u63 63) u127 127),Z1231,Z1231⟩,⟨Z2187,(R (R Z5861 u63 63) u127 127),Z2187,Z2187⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7201 u75 75),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z678 u46 46),Z4884,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1553,Z5413,Z1553,Z1553⟩,⟨Z2342,Z6160,Z2342,Z2342⟩,⟨Z3357,Z7602,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3675,Z141,Z141⟩,⟨Z919,Z5052,Z919,Z919⟩,⟨(R u100 Z1859 100),Z5581,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2631,Z6588,Z2631,Z2631⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3878,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1105,Z5190,Z1105,Z1105⟩,⟨(R u104 Z2058 104),Z5798,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2848,Z6895,Z2848,Z2848⟩⟩,⟨⟨(R u28 Z563 28),Z4789,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1352,Z5320,Z1352,Z1352⟩,⟨(R Z2237 u75 75),Z5930,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u121 Z3047 121),(R Z7262 u75 75),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4902 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R (R Z5463 u63 63) u127 127),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2401,Z6236,Z2401,Z2401⟩,⟨Z3425,(R Z7683 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z259,Z3741,Z259,Z259⟩,⟨Z967,Z5084,Z967,Z967⟩,⟨Z1899,(R (R Z5737 u63 63) u127 127),Z1899,Z1899⟩,⟨Z2667,(R Z6695 u116 116),Z2667,Z2667⟩⟩,⟨⟨Z440,(R (R Z4367 u63 63) u127 127),Z440,Z440⟩,⟨(R u7 Z1148 7),Z5216,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z5819,Z2083,Z2083⟩,⟨Z2885,(R Z6990 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z606,Z4809,Z606,Z606⟩,⟨(R u28 Z1404 28),(R (R Z5372 u63 63) u127 127),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2269,(R Z6024 u116 116),Z2269,Z2269⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7351 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u32 Z774 32),Z4932,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u65 Z1698 65),Z5482,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2453 u127 127),Z6315,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3472,Z7773,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,Z7783,(R u1 Z6 1)⟩,⟨Z791,Z4937,Z791,Z791⟩,⟨Z1706,(R (R Z5487 u63 63) u127 127),Z1706,Z1706⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6336,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩⟩,⟨⟨Z270,Z3760,Z270,Z270⟩,⟨Z977,Z5092,Z977,Z977⟩,⟨Z1909,Z5744,Z1909,Z1909⟩,⟨Z2675,Z6708,Z2675,Z2675⟩⟩,⟨⟨Z461,(R (R Z4586 u63 63) u127 127),Z461,Z461⟩,⟨(R u71 Z1165 71),Z5224,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),Z5828,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u104 Z2907 104),Z7031,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z621,Z4824,Z621,Z621⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5378,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2274,Z6032,Z2274,Z2274⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z7414,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R Z7849 u116 116),(R u65 Z31 65)⟩,⟨(R u82 (R u65 Z847 65) 82),Z4963,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1755,Z5504,Z1755,Z1755⟩,⟨(R u57 Z2512 57),Z6452,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z309 7),Z3805,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1027,Z5152,Z1027,Z1027⟩,⟨(R u104 Z1953 104),(R (R Z5767 u63 63) u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2749,Z6784,Z2749,Z2749⟩⟩,⟨⟨Z485,Z4734,Z485,Z485⟩,⟨Z1201,Z5275,Z1201,Z1201⟩,⟨(R Z2161 u46 46),Z5848,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2948 57),(R Z7187 u75 75),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z650 u69 69),Z4871,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1498 u89 89) u94 94),Z5399,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨Z2308,Z6100,Z2308,Z2308⟩,⟨Z3320,Z7483,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z907 82),Z5027,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u100 Z1799 100),Z5562,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2586 u18 18) u54 54),Z6520,(R (R Z2586 u18 18) u54 54),(R (R Z2586 u18 18) u54 54)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3860,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1074 u69 69),(R (R Z5177 u63 63) u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5785 u63 63) u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z2812 126),Z6878,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u28 Z549 28),Z4768,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u57 Z1242 57),Z5304,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z5866,Z2198,Z2198⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7229 u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z689,Z4889,Z689,Z689⟩,⟨(R Z1579 u63 63),Z5423,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2377 126),(R Z6184 u75 75),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3376,Z7627,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3712,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z942,Z5057,Z942,Z942⟩,⟨Z1874,(R (R Z5586 u63 63) u127 127),Z1874,Z1874⟩,⟨Z2655,Z6620,Z2655,Z2655⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4030,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u82 Z1115 82),Z5198,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5803,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨Z2857,(R Z6902 u75 75),Z2857,Z2857⟩⟩,⟨⟨Z585,Z4794,Z585,Z585⟩,⟨Z1385,Z5325,Z1385,Z1385⟩,⟨Z2242,(R Z5964 u75 75),Z2242,Z2242⟩,⟨(R Z3069 u127 127),(R (R Z7276 u75 75) u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z725 7),Z4907,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5470,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2428,Z6264,Z2428,Z2428⟩,⟨Z3443,Z7702,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3519,Z7793,(R u1 Z14 1)⟩,⟨Z802,Z4946,Z802,Z802⟩,⟨(R Z1735 u36 36),Z5491,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u104 Z2485 104),(R Z6344 u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩⟩,⟨⟨Z290,Z3776,Z290,Z290⟩,⟨(R u28 Z987 28),Z5097,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1920 u69 69),(R (R Z5749 u63 63) u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2684,Z6727,Z2684,Z2684⟩⟩,⟨⟨Z470,(R (R Z4619 u63 63) u127 127),Z470,Z470⟩,⟨(R u71 Z1172 71),Z5230,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),(R (R Z5834 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u104 Z2924 104),(R Z7044 u75 75),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z628,Z4853,Z628,Z628⟩,⟨(R u28 Z1418 28),Z5383,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u100 Z2279 100),Z6043,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3201 126),Z7425,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨Z35,Z3589,Z35,Z35⟩,⟨(R u82 Z891 82),Z4972,(R u82 Z891 82),(R u82 Z891 82)⟩,⟨Z1763,(R (R Z5508 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u121 Z2541 121),Z6468,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3823,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1046,Z5157,Z1046,Z1046⟩,⟨(R u104 Z1961 104),Z5772,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2761,Z6807,Z2761,Z2761⟩⟩,⟨⟨Z489,Z4748,Z489,Z489⟩,⟨Z1215,(R (R Z5284 u63 63) u127 127),Z1215,Z1215⟩,⟨Z2171,(R (R Z5852 u63 63) u127 127),Z2171,Z2171⟩,⟨(R u121 Z2954 121),(R Z7193 u75 75),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z654,Z4876,Z654,Z654⟩,⟨(R u62 Z1510 62),Z5403,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2318 u46 46),Z6112,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3328,Z7487,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3649,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z911 82),Z5040,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u100 Z1846 100),(R (R Z5571 u63 63) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2614,Z6529,Z2614,Z2614⟩⟩,⟨⟨(R u7 Z337 7),Z3866,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,(R (R Z5182 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z5789,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2818 126),Z6886,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u28 Z554 28),Z4775,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1313 u18 18),Z5310,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2207,(R (R Z5870 u63 63) u127 127),Z2207,Z2207⟩,⟨(R u57 Z3020 57),(R Z7242 u75 75),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4894,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5429,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u126 Z2386 126),(R Z6204 u75 75),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,(R Z7641 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3718,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z948,Z5070,Z948,Z948⟩,⟨Z1885,Z5723,Z1885,Z1885⟩,⟨Z2659,(R Z6648 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z392 1),Z4302,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1135 7),Z5202,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2071 104),Z5809,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R Z2872 u127 127),(R Z6916 u75 75),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z594 u75 75),Z4799,(R Z594 u75 75),(R Z594 u75 75)⟩,⟨(R (R (R Z1391 u75 75) u89 89) u92 92),Z5363,(R (R (R Z1391 u75 75) u89 89) u92 92),(R (R (R Z1391 u75 75) u89 89) u92 92)⟩,⟨Z2248,Z5984,Z2248,Z2248⟩,⟨(R Z3118 u116 116),(R (R Z7288 u75 75) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u71 Z745 71),Z4921,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),Z5474,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2434,Z6284,Z2434,Z2434⟩,⟨Z3452,Z7719,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,(R Z7817 u116 116),(R u1 Z18 1)⟩,⟨(R Z809 u96 96),(R (R Z4951 u63 63) u127 127),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1743,Z5495,Z1743,Z1743⟩,⟨(R u104 Z2489 104),Z6416,(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨(R Z295 u69 69),Z3783,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z993 u18 18),(R (R Z5101 u63 63) u127 127),(R Z993 u18 18),(R Z993 u18 18)⟩,⟨Z1924,Z5754,Z1924,Z1924⟩,⟨Z2731,(R Z6748 u75 75),Z2731,Z2731⟩⟩,⟨⟨Z477,(R (R Z4670 u63 63) u127 127),Z477,Z477⟩,⟨Z1182,(R (R Z5234 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2131,Z5838,Z2131,Z2131⟩,⟨(R u57 Z2939 57),Z7078,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z635,Z4861,Z635,Z635⟩,⟨Z1461,Z5388,Z1461,Z1461⟩,⟨Z2284,Z6060,Z2284,Z2284⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7442 u116 116),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3610,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z897 82),Z4977,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R Z1789 u36 36),(R (R Z5541 u63 63) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2548 121),(R Z6488 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3828,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1051,Z5162,Z1051,Z1051⟩,⟨Z1975,Z5777,Z1975,Z1975⟩,⟨Z2769,(R Z6816 u116 116),Z2769,Z2769⟩⟩,⟨⟨Z514,Z4753,Z514,Z514⟩,⟨Z1227,Z5290,Z1227,Z1227⟩,⟨Z2183,Z5858,Z2183,Z2183⟩,⟨(R u121 Z2959 121),(R Z7198 u75 75),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z675 u46 46),Z4881,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1518 62),Z5409,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2330,Z6136,Z2330,Z2330⟩,⟨Z3352,Z7587,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3666,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 Z915 82),(R (R Z5046 u63 63) u127 127),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R u100 Z1853 100),Z5577,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2622,Z6580,Z2622,Z2622⟩⟩,⟨⟨(R u71 Z361 71),Z3875,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1101 u18 18) u54 54),Z5187,(R (R Z1101 u18 18) u54 54),(R (R Z1101 u18 18) u54 54)⟩,⟨(R u71 Z2022 71),(R (R Z5795 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2828,Z6892,Z2828,Z2828⟩⟩,⟨⟨(R u28 Z558 28),Z4782,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1346 28),Z5317,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2226,(R Z5886 u75 75),Z2226,Z2226⟩,⟨(R u57 Z3033 57),(R Z7257 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4899,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1605 u127 127),Z5458,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2393 126),(R Z6224 u75 75),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3413,(R Z7658 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3737,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z961,Z5079,Z961,Z961⟩,⟨Z1895,(R (R Z5731 u63 63) u127 127),Z1895,Z1895⟩,⟨(R Z2663 u116 116),(R Z6668 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4350,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1143 7),Z5206,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5814,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R Z2876 u127 127),Z6937,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z598 u92 92),Z4806,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5368,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2255,Z6008,Z2255,Z2255⟩,⟨(R (R Z3123 u92 92) u116 116),Z7298,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z758,Z4927,Z758,Z758⟩,⟨(R u65 Z1692 65),Z5479,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2450 u127 127),Z6304,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3469,Z7731,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3534,(R Z7830 u116 116),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),Z4959,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1750 100),Z5499,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u104 Z2500 104),Z6436,(R u104 Z2500 104),(R u104 Z2500 104)⟩⟩,⟨⟨(R u7 Z304 7),Z3799,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u82 Z1008 82),(R (R Z5147 u63 63) u127 127),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5759,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2740 u54 54),(R Z6761 u75 75),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z481,(R (R Z4707 u63 63) u127 127),Z481,Z481⟩,⟨Z1195,Z5268,Z1195,Z1195⟩,⟨Z2151,Z5843,Z2151,Z2151⟩,⟨(R u57 Z2944 57),(R Z7172 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z644,Z4866,Z644,Z644⟩,⟨Z1487,Z5395,Z1487,Z1487⟩,⟨(R u100 Z2288 100),Z6080,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R (R Z3315 u96 96) u127 127),Z7458,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z903 82),Z5015,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u100 Z1793 100),Z5551,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2560,Z6508,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z329 71),Z3837,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1067,(R (R Z5171 u63 63) u127 127),Z1067,Z1067⟩,⟨(R u7 Z1993 7),Z5781,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2803 126),(R Z6837 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z519,Z4761,Z519,Z519⟩,⟨(R Z1232 u96 96),Z5298,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2188,(R (R Z5862 u63 63) u127 127),Z2188,Z2188⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7220 u75 75),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z679,Z4885,Z679,Z679⟩,⟨(R u32 Z1554 32),(R (R Z5414 u63 63) u127 127),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2344,Z6168,Z2344,Z2344⟩,⟨Z3359,(R Z7603 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z162,Z3677,Z162,Z162⟩,⟨Z926,(R (R Z5053 u63 63) u127 127),Z926,Z926⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5582,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2632,Z6592,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z365 71),Z3879,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1106,(R (R Z5191 u63 63) u127 127),Z1106,Z1106⟩,⟨(R u104 Z2059 104),Z5799,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R Z2850 u63 63),Z6897,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z564,Z4790,Z564,Z564⟩,⟨Z1353,Z5321,Z1353,Z1353⟩,⟨(R Z2238 u75 75),Z5942,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u121 Z3048 121),(R (R Z7263 u75 75) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4903 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 Z1614 32),Z5464,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2402,Z6244,Z2402,Z2402⟩,⟨Z3427,Z7686,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z261,Z3754,Z261,Z261⟩,⟨Z969,Z5085,Z969,Z969⟩,⟨Z1902,Z5740,Z1902,Z1902⟩,⟨Z2668,Z6700,Z2668,Z2668⟩⟩,⟨⟨Z452,Z4406,Z452,Z452⟩,⟨(R u7 Z1149 7),Z5218,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),Z5821,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6991,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z609,Z4810,Z609,Z609⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5373,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u100 Z2270 100),Z6028,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7366,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u32 Z777 32),Z4933,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1700 65),Z5483,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z6316,Z2454,Z2454⟩,⟨Z3498,Z7778,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3506,Z7784,(R u1 Z7 1)⟩,⟨Z795,Z4938,Z795,Z795⟩,⟨Z1712,Z5488,Z1712,Z1712⟩,⟨(R (R Z2479 u40 40) u64 64),Z6339,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩⟩,⟨⟨Z271,Z3762,Z271,Z271⟩,⟨(R u28 Z978 28),Z5093,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1911,Z5745,Z1911,Z1911⟩,⟨Z2677,(R Z6710 u116 116),Z2677,Z2677⟩⟩,⟨⟨Z464,Z4602,Z464,Z464⟩,⟨(R u71 Z1167 71),Z5225,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z5830,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u104 Z2912 104),(R Z7032 u116 116),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z623,(R (R Z4825 u63 63) u127 127),Z623,Z623⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5379,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2275,(R Z6036 u75 75),Z2275,Z2275⟩,⟨(R u126 Z3195 126),Z7419,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3569,Z7850,(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z4964,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,(R (R Z5505 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u57 Z2518 57),Z6457,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z310 7),Z3806,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1032,Z5154,Z1032,Z1032⟩,⟨(R u104 Z1954 104),Z5768,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2752,Z6789,Z2752,Z2752⟩⟩,⟨⟨Z486,Z4736,Z486,Z486⟩,⟨Z1205,(R (R Z5276 u63 63) u127 127),Z1205,Z1205⟩,⟨(R Z2162 u46 46),(R (R Z5849 u63 63) u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2949 121),(R Z7189 u75 75),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z651 u69 69),Z4873,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5400,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2310,(R Z6104 u75 75),Z2310,Z2310⟩,⟨Z3322,(R Z7484 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3644,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z908 82),(R (R Z5028 u63 63) u127 127),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1805,Z5564,Z1805,Z1805⟩,⟨(R u82 Z2605 82),Z6524,(R u82 Z2605 82),(R u82 Z2605 82)⟩⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,⟨(R Z1075 u69 69),Z5178,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5786,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z2813 126),(R Z6879 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z551,Z4769,Z551,Z551⟩,⟨(R u57 Z1248 57),Z5305,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2200,(R (R Z5867 u63 63) u127 127),Z2200,Z2200⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7239 u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z691,Z4891,Z691,Z691⟩,⟨Z1590,Z5426,Z1590,Z1590⟩,⟨(R u126 Z2380 126),(R Z6188 u75 75),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3378,(R Z7628 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z184,Z3713,Z184,Z184⟩,⟨Z943,Z5058,Z943,Z943⟩,⟨Z1876,Z5714,Z1876,Z1876⟩,⟨Z2656,Z6628,Z2656,Z2656⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4046 u63 63) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1126 u94 94),Z5199,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5805,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z2858,(R Z6906 u75 75),Z2858,Z2858⟩⟩,⟨⟨Z587,Z4796,Z587,Z587⟩,⟨(R (R (R Z1388 u75 75) u89 89) u92 92),(R (R Z5326 u63 63) u127 127),(R (R (R Z1388 u75 75) u89 89) u92 92),(R (R (R Z1388 u75 75) u89 89) u92 92)⟩,⟨Z2243,Z5968,Z2243,Z2243⟩,⟨Z3071,(R Z7277 u75 75),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z733 71),Z4917,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,Z5471,Z1659,Z1659⟩,⟨Z2429,Z6268,Z2429,Z2429⟩,⟨Z3445,(R Z7703 u116 116),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3521,(R Z7794 u116 116),(R u1 Z15 1)⟩,⟨(R Z805 u96 96),Z4947,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u100 Z1739 100),Z5492,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2486,Z6348,Z2486,Z2486⟩⟩,⟨⟨Z291,Z3778,Z291,Z291⟩,⟨(R u28 Z988 28),Z5098,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z1921 u69 69),Z5750,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R Z2690 u36 36),(R Z6731 u75 75),(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨Z472,Z4633,Z472,Z472⟩,⟨(R u71 Z1174 71),Z5231,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),Z5835,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2926 u116 116),(R Z7050 u75 75),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z629,Z4857,Z629,Z629⟩,⟨Z1447,Z5385,Z1447,Z1447⟩,⟨Z2281,Z6044,Z2281,Z2281⟩,⟨(R u126 Z3202 126),Z7435,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z892 82),Z4973,(R u82 Z892 82),(R u82 Z892 82)⟩,⟨Z1765,Z5534,Z1765,Z1765⟩,⟨(R u121 Z2542 121),Z6472,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3824,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1047,Z5158,Z1047,Z1047⟩,⟨(R u104 Z1962 104),(R (R Z5773 u63 63) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2764,Z6811,Z2764,Z2764⟩⟩,⟨⟨Z491,Z4749,Z491,Z491⟩,⟨Z1220,Z5285,Z1220,Z1220⟩,⟨Z2175,Z5854,Z2175,Z2175⟩,⟨(R u121 Z2955 121),(R Z7194 u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z655,Z4877,Z655,Z655⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5404,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R Z2320 u46 46),Z6120,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3335,(R Z7488 u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3651,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z912 82),(R (R Z5041 u63 63) u127 127),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R u100 Z1848 100),Z5573,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2617,Z6532,Z2617,Z2617⟩⟩,⟨⟨(R u7 Z339 7),Z3868,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1090,Z5184,Z1090,Z1090⟩,⟨(R u71 Z2018 71),Z5790,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2821,Z6888,Z2821,Z2821⟩⟩,⟨⟨Z555,Z4777,Z555,Z555⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R Z5311 u63 63) u127 127),(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨Z2208,(R (R Z5871 u63 63) u127 127),Z2208,Z2208⟩,⟨(R u57 Z3021 57),(R Z7245 u75 75),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z704 u94 94),Z4895,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5430 u63 63) u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u126 Z2388 126),(R Z6208 u75 75),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,Z7652,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z188,Z3719,Z188,Z188⟩,⟨Z950,Z5071,Z950,Z950⟩,⟨Z1888,(R (R Z5724 u63 63) u127 127),Z1888,Z1888⟩,⟨(R Z2660 u116 116),Z6652,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4310 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1137 7),Z5203,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2072 104),(R (R Z5810 u63 63) u127 127),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z2873 u127 127),Z6920,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R (R Z595 u75 75) u92 92),Z4802,(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R (R Z1393 u75 75) u89 89),Z5364,(R (R Z1393 u75 75) u89 89),(R (R Z1393 u75 75) u89 89)⟩,⟨Z2249,Z5988,Z2249,Z2249⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7289 u75 75),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u71 Z746 71),Z4922,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1674 1),Z5475,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2440,(R Z6288 u116 116),Z2440,Z2440⟩,⟨Z3454,Z7727,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3527,Z7827,(R u65 Z19 65)⟩,⟨(R Z810 u96 96),Z4952,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1744,Z5496,Z1744,Z1744⟩,⟨(R u104 Z2495 104),Z6420,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R Z296 u69 69),Z3784,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u82 Z997 82),Z5111,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1931,Z5755,Z1931,Z1931⟩,⟨Z2732,(R Z6749 u75 75),Z2732,Z2732⟩⟩,⟨⟨Z478,(R (R Z4690 u63 63) u127 127),Z478,Z478⟩,⟨(R u32 Z1187 32),Z5261,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2136,Z5839,Z2136,Z2136⟩,⟨(R u57 Z2940 57),Z7079,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z637,Z4862,Z637,Z637⟩,⟨Z1464,(R (R Z5389 u63 63) u127 127),Z1464,Z1464⟩,⟨(R u100 Z2285 100),Z6067,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3301 126),Z7443,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3611,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z899 82),(R (R Z4978 u63 63) u127 127),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R Z1790 u36 36),Z5545,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2550 121),Z6489,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3829,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1054,Z5163,Z1054,Z1054⟩,⟨Z1977,(R (R Z5778 u63 63) u127 127),Z1977,Z1977⟩,⟨Z2770,Z6817,Z2770,Z2770⟩⟩,⟨⟨Z515,Z4754,Z515,Z515⟩,⟨(R Z1229 u96 96),(R (R Z5291 u63 63) u127 127),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2185,(R (R Z5859 u63 63) u127 127),Z2185,Z2185⟩,⟨(R u121 Z2961 121),(R Z7199 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4882 u63 63) u127 127),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u62 Z1519 62),Z5410,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2334,Z6144,Z2334,Z2334⟩,⟨Z3353,Z7598,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3670,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z916 82),Z5049,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5579,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2623,Z6585,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z362 71),Z3876,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1102 u18 18) u54 54),Z5188,(R (R Z1102 u18 18) u54 54),(R (R Z1102 u18 18) u54 54)⟩,⟨(R u71 Z2023 71),Z5796,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2829,Z6893,Z2829,Z2829⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4783 u63 63) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1347 28),Z5318,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2232,Z5890,Z2232,Z2232⟩,⟨(R u57 Z3034 57),(R Z7258 u75 75),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4900 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 Z1608 32),Z5459,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u126 Z2394 126),(R (R Z6228 u75 75) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3422,Z7659,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3738,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z964,Z5081,Z964,Z964⟩,⟨Z1897,Z5735,Z1897,Z1897⟩,⟨(R Z2664 u116 116),Z6672,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4365 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1145 7),(R (R Z5207 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2076 104),(R (R Z5815 u63 63) u127 127),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2877 u127 127),Z6942,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z599,Z4807,Z599,Z599⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5369,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2258,Z6016,Z2258,Z2258⟩,⟨Z3124,Z7303,Z3124,Z3124⟩⟩,⟨⟨(R u32 Z770 32),Z4928,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u65 Z1694 65),(R (R Z5480 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2451 u127 127),Z6308,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3470,(R Z7732 u116 116),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,Z7831,(R u65 Z25 65)⟩,⟨(R u1 Z827 1),Z4960,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1752 100),Z5500,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2503,Z6440,Z2503,Z2503⟩⟩,⟨⟨(R u7 Z305 7),Z3800,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5148,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5760 u63 63) u127 127),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R Z2741 u54 54),(R (R Z6762 u75 75) u116 116),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z482,(R (R Z4718 u63 63) u127 127),Z482,Z482⟩,⟨(R u32 Z1197 32),Z5270,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2157 u46 46),Z5845,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2945 57),(R Z7173 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z4867 u63 63) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1495 u89 89) u94 94),(R (R Z5396 u63 63) u127 127),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2291,Z6092,Z2291,Z2291⟩,⟨Z3317,(R Z7459 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3619,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z904 82),Z5017,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R u100 Z1794 100),Z5557,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2581 u54 54),Z6512,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u71 Z330 71),Z3840,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1070 u69 69),Z5172,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1995 7),(R (R Z5782 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2806 126),Z6852,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z546,Z4762,Z546,Z546⟩,⟨(R Z1233 u96 96),Z5300,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2189,Z5863,Z2189,Z2189⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7223 u75 75),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z680,Z4886,Z680,Z680⟩,⟨(R u32 Z1555 32),Z5415,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2345,(R Z6172 u75 75),Z2345,Z2345⟩,⟨Z3372,Z7604,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3707,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z938,Z5054,Z938,Z938⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z5583 u63 63) u127 127),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2634,(R Z6596 u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z366 71),Z3881,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u82 Z1108 82),(R (R Z5192 u63 63) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5800,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2852,Z6898,Z2852,Z2852⟩⟩,⟨⟨(R u28 Z565 28),Z4791,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1358,Z5322,Z1358,Z1358⟩,⟨(R Z2239 u75 75),Z5950,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u121 Z3058 121),(R Z7272 u75 75),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4904,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5466,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2412,Z6248,Z2412,Z2412⟩,⟨Z3428,(R Z7687 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z267,Z3756,Z267,Z267⟩,⟨Z970,Z5086,Z970,Z970⟩,⟨Z1903,Z5741,Z1903,Z1903⟩,⟨Z2670,(R Z6703 u116 116),Z2670,Z2670⟩⟩,⟨⟨Z453,(R (R Z4418 u63 63) u127 127),Z453,Z453⟩,⟨(R u71 Z1158 71),Z5219,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R (R Z5822 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7005,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z615,Z4811,Z615,Z615⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5375,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2271,Z6029,Z2271,Z2271⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7367,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z780,Z4934,Z780,Z780⟩,⟨(R u65 Z1701 65),Z5484,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2461,Z6320,Z2461,Z2461⟩,⟨Z3500,Z7779,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43532 ok43532)
