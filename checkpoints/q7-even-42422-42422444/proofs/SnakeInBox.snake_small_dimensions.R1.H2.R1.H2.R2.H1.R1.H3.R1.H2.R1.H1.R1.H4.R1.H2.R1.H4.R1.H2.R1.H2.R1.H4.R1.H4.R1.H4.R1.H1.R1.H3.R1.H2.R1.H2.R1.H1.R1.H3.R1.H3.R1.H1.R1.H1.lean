import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s28176 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026919680415924276) (lf 155653) (lf 155653)) (node (lf 130303739125901) (lf 918828890439909420) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707800064226900869260) (lf 116555749425224) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056403) (lf 108861986488346) (lf 2056403) (lf 2056403))) (node (node (lf 1187975) (lf 954875276826345483) (lf 1187975) (lf 1187975)) (node (lf 1387139475112869924) (lf 9150503893848021368884) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311441748167) (lf 8634085149367948017748) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260685) (lf 118760812511306) (lf 3260685) (lf 3260685))) (node (node (lf 711654513434574986) (lf 126452293746699) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1414164371814629402) (lf 100063074910262) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658228184424664121374) (lf 1053967664647323748) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408201) (lf 7305658333195195957270) (lf 3408201) (lf 3408201))) (node (node (lf 125905692565667) (lf 8634031075386093895708) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 954865384040333370) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 1130512369261789222) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3449251) (lf 7969876242132420296752) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 1008906381149601846) (lf 1335435) (lf 1335435)) (node (lf 4228243499) (lf 94566456442924) (lf 4228243499) (lf 4228243499)) (node (lf 62127843434569) (lf 123153758814280) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986798647) (lf 96768163708966) (lf 7986798647) (lf 7986798647))) (node (node (lf 1712273) (lf 1026937272333533268) (lf 1712273) (lf 1712273)) (node (lf 65424633159703) (lf 1008905279020679220) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 1026938369496268886) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3277083) (lf 8191093036038052151308) (lf 3277083) (lf 3277083))) (node (node (lf 4228112411) (lf 136347898544139) (lf 4228112411) (lf 4228112411)) (node (lf 96114251522628260181950494) (lf 954863184077553718) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101321425) (lf 16845668388) (lf 15101321425) (lf 15101321425)) (node (lf 3473749) (lf 8191264178321450680342) (lf 3473749) (lf 3473749))) (node (node (lf 127005338427555) (lf 1035913684658733084) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768226848774) (lf 1035930177333149754) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411765419) (lf 1130534361105285182) (lf 131407411765419) (lf 131407411765419)) (node (lf 837755296490422283) (lf 8781650079365475319864) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 1105927) (lf 963872584167505978) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 7896026217641687826484) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 8265105227498765598796) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 107763951239216) (lf 2056379) (lf 2056379))) (node (node (lf 1237015) (lf 117657073336406) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 98964503134260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 1053959968065929302) (lf 8120901717) (lf 8120901717)) (node (lf 3375405) (lf 999881586956746772) (lf 3375405) (lf 3375405))) (node (node (lf 15100797085) (lf 8412526031313100505116) (lf 15100797085) (lf 15100797085)) (node (lf 12953575601) (lf 1008906380545622070) (lf 12953575601) (lf 12953575601)) (node (lf 15772442787) (lf 137998104690700) (lf 15772442787) (lf 15772442787)) (node (lf 3408225) (lf 7969786163542802956324) (lf 3408225) (lf 3408225))) (node (node (lf 1400875) (lf 7084369473998944649260) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 8412634137495366893632) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574823) (lf 10334978068) (lf 69826572574823) (lf 69826572574823)) (lf 864785695783780396))) (node (node (node (lf 42334217805837) (lf 112159246352456) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995944592) (lf 8412580087702768582708) (lf 105564995944592) (lf 105564995944592)) (node (lf 121510330785989) (lf 1035940071998275660) (lf 121510330785989) (lf 121510330785989)) (node (lf 925793) (lf 108864402407486) (lf 925793) (lf 925793))) (node (node (lf 5973155861) (lf 1117015860944044043) (lf 5973155861) (lf 5973155861)) (node (lf 8120639541) (lf 7822284278442500816950) (lf 8120639541) (lf 8120639541)) (node (lf 1558297154224209946) (lf 128651317035098) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522871) (lf 972886377069330452) (lf 3522871) (lf 3522871))) (node (node (lf 11476967587) (lf 837755301054070812) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 8265006138411358617658) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 1130534358420930582) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457387) (lf 8191210143922015158310) (lf 3457387) (lf 3457387))) (node (node (lf 8633913991695816810634) (lf 837764097147093036) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495237412451287052) (lf 1035933475868033088) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974931) (lf 91269531746326) (lf 974931) (lf 974931)) (lf 837768496066019380)))) (node (node (node (node (lf 548883) (lf 98965375549492) (lf 548883) (lf 548883)) (node (lf 130303739076749) (lf 8634031084182186917932) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 1008923970718318664) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 93469494558756) (lf 1728691) (lf 1728691))) (node (node (lf 1433739) (lf 1026932871938015243) (lf 1433739) (lf 1433739)) (node (lf 1387139475112755220) (lf 8412670159695316156468) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122610110881943) (lf 1026937270790029396) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244303) (lf 122060286967896) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 1117021358502264843) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 8265060179407863906358) (lf 105015911211163) (lf 105015911211163)) (node (lf 15034212566) (lf 1053968764158951526) (lf 15034212566) (lf 15034212566)) (node (lf 3375437) (lf 8781397859094644441110) (lf 3375437) (lf 3375437))) (node (node (lf 125905692565637) (lf 963856088204754972) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 963872583295090746) (lf 125907840311429) (lf 125907840311429)) (node (lf 16644882660) (lf 1130504672948715562) (lf 16644882660) (lf 16644882660)) (node (lf 3416479) (lf 7231979461982978293816) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597603) (lf 1053942377423388726) (lf 1597603) (lf 1597603)) (node (lf 7449600047) (lf 1008900882987483180) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192781) (lf 126451354222664) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130743) (lf 111061815083046) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 116557561593940) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091763) (lf 8634085131775761973300) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106603593) (lf 8486511197877514797142) (lf 48934106603593) (lf 48934106603593)) (node (lf 3490077) (lf 6789194529629104635916) (lf 3490077) (lf 3490077))) (node (node (lf 6375858207) (lf 7822194192156302082076) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372719) (lf 8412679167994082541622) (lf 106115691372719) (lf 106115691372719)) (node (lf 1013431976714764496) (lf 16443179064) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408215) (lf 7305658335394219212826) (lf 3408215) (lf 3408215))) (node (node (lf 1035923583015338118) (lf 85770363600924) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 126457193447558) (lf 1116994970223247418) (lf 126457193447558) (lf 126457193447558)) (node (lf 9224435015574619766954) (lf 82472767504396) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 954848888546885643) (lf 8191327254005001420868) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 1237127) (lf 1035930178205564986) (lf 1237127) (lf 1237127)) (node (lf 7583703085) (lf 819754095744565300) (lf 7583703085) (lf 7583703085)) (node (lf 14430150867) (lf 963882477960216652) (lf 14430150867) (lf 14430150867)) (node (lf 137455329968348) (lf 118759067680816) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 5838921751) (lf 136348770959450) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 7822257256844736544822) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 117656200806486) (lf 123709622509781) (lf 123709622509781)) (node (lf 3506477) (lf 792723697592205332) (lf 3506477) (lf 3506477))) (node (node (lf 15101075613) (lf 9150395794262824747036) (lf 15101075613) (lf 15101075613)) (node (lf 4765294659) (lf 1035927978309894198) (lf 4765294659) (lf 4765294659)) (node (lf 195719848542244) (lf 137999044263956) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391845) (lf 7674737337554715590692) (lf 3391845) (lf 3391845))) (node (node (lf 90068884532267570048622602) (lf 8412535047308448284716) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112163810721930) (lf 954868681635692608) (lf 112163810721930) (lf 112163810721930)) (node (lf 16040935654) (lf 11811553300) (lf 16040935654) (lf 16040935654)) (lf 1008900880973791243))) (node (node (node (lf 112711552868493) (lf 117656804573256) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959873587) (lf 864790092957876276) (lf 3959873587) (lf 3959873587)) (node (lf 1098997070630109380) (lf 1117004866230616140) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3195139) (lf 108864805060676) (lf 3195139) (lf 3195139))) (node (node (lf 153937533927444) (lf 123153758814219) (lf 153937533927444) (lf 153937533927444)) (node (lf 991289) (lf 8412580088802280210486) (lf 991289) (lf 991289)) (node (lf 15101304989) (lf 8634103170363527299168) (lf 15101304989) (lf 15101304989)) (node (lf 3506491) (lf 6125012669280108625942) (lf 3506491) (lf 3506491))) (node (node (lf 12013854883) (lf 954848888547246108) (lf 12013854883) (lf 12013854883)) (node (lf 42336097181763) (lf 864793390553235514) (lf 42336097181763) (lf 42336097181763)) (node (lf 13208400242012121219142) (lf 1130504671874973722) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3285391) (lf 7453277332776530870314) (lf 3285391) (lf 3285391))) (node (node (lf 26941055131685) (lf 8486367059599694495788) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 105561572900928) (lf 130305886871749) (lf 130305886871749)) (node (lf 679987) (lf 104463671476246) (lf 679987) (lf 679987)) (lf 918833289358835764)))) (node (node (node (node (lf 1204357) (lf 837769590141796363) (lf 1204357) (lf 1204357)) (node (lf 1062944631225090188) (lf 8265105209906579554348) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214727) (lf 123151745499208) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 107763145932836) (lf 2007253) (lf 2007253))) (node (node (lf 783713206245867654) (lf 112158642372619) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 134152566751396) (lf 9150539922645040398388) (lf 134152566751396) (lf 134152566751396)) (node (lf 122609976631495) (lf 1035944470984310868) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227927) (lf 909804095509004300) (lf 3227927) (lf 3227927))) (node (node (lf 1279038238836817932) (lf 128652189614186) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1126002723126591642) (lf 918834387058524214) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14967029918) (lf 1117021358905032810) (lf 14967029918) (lf 14967029918)) (node (lf 3539277) (lf 7969786155846221561878) (lf 3539277) (lf 3539277))) (node (node (lf 1026915284114751620) (lf 963856089681149980) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026932878448541828) (lf 102263037837370) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61030076604459) (lf 1130507971886301232) (lf 61030076604459) (lf 61030076604459)) (node (lf 112159246352395) (lf 8191237175415384080440) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 2483134469) (lf 100064887177270) (lf 2483134469) (lf 2483134469)) (node (lf 16040468655) (lf 1053936878321745964) (lf 16040468655) (lf 16040468655)) (node (lf 101553901283135817486237712) (lf 128651317035080) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2039929) (lf 96768432144426) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 117653784674315) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 1026919678603984948) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882121) (lf 1008923972731666518) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309863) (lf 7674674273965792755724) (lf 3309863) (lf 3309863))) (node (node (lf 1826975) (lf 8633850931400998748188) (lf 1826975) (lf 1826975)) (node (lf 864796144299327662) (lf 963870384271835190) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15504023779) (lf 16443293766) (lf 15504023779) (lf 15504023779)) (node (lf 3391835) (lf 8191210137324945391642) (lf 3391835) (lf 3391835))) (node (node (lf 3288653861) (lf 7084360466799689891884) (lf 3288653861) (lf 3288653861)) (node (lf 48933166964805) (lf 954868679756546112) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726061) (lf 96766418878476) (lf 15906726061) (lf 15906726061)) (node (lf 963856091493089308) (lf 7969930299621600002122) (lf 963856091493089308) (lf 963856091493089308)))) (node (node (node (lf 221195) (lf 1116994971498381370) (lf 221195) (lf 221195)) (node (lf 91882494649641645491191824) (lf 8633913994989921583156) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430134419) (lf 8412724216084984234060) (lf 14430134419) (lf 14430134419)) (node (lf 69826438225983) (lf 107764488110136) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 819742003734659206) (lf 1026943867054456843) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 66524279136309) (lf 8412553067204515938358) (lf 66524279136309) (lf 66524279136309)) (node (lf 1117015867454570708) (lf 1053965465221333082) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3391797) (lf 972867685371379732) (lf 3391797) (lf 3391797))) (node (node (lf 123158188507292) (lf 7822239228152575868956) (lf 123158188507292) (lf 123158188507292)) (node (lf 6644359235) (lf 1116992771199991862) (lf 6644359235) (lf 6644359235)) (node (lf 15906676963) (lf 1130488178931875862) (lf 15906676963) (lf 15906676963)) (node (lf 3539301) (lf 8191327236412815376420) (lf 3539301) (lf 3539301))) (node (node (lf 102815948431523) (lf 7084387488397454164012) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 1053947873035239488) (lf 1679437) (lf 1679437)) (node (lf 16040902830) (lf 13288128532) (lf 16040902830) (lf 16040902830)) (lf 1053936880133685292))) (node (node (node (lf 6346382602072256233604) (lf 125353386082376) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170899) (lf 1026919677798449204) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 8634040113371674230868) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293443) (lf 122058944790596) (lf 3293443) (lf 3293443))) (node (node (lf 85231410240267290920763402) (lf 1117018059967332363) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184565) (lf 9150449851752004452406) (lf 136902151184565) (lf 136902151184565)) (node (lf 1008927826794610844) (lf 1035951067114553440) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3350935) (lf 6272631657866327261206) (lf 3350935) (lf 3350935))) (node (node (lf 8338730055520019054755) (lf 85770363273244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336097181701) (lf 102262098165818) (lf 42336097181701) (lf 42336097181701)) (node (lf 15504007367) (lf 1130522264061280282) (lf 15504007367) (lf 15504007367)) (node (lf 3482023) (lf 8191183124523274141738) (lf 3482023) (lf 3482023))) (node (node (lf 1351106279510458404) (lf 963864884029227052) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130306155323589) (lf 112156226453576) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007267) (lf 114359276273686) (lf 2007267) (lf 2007267)) (lf 963869285364187188)))) (node (node (node (node (lf 1204359) (lf 918834388870463542) (lf 1204359) (lf 1204359)) (node (lf 3288719399) (lf 963864885774172204) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 1035951066443415624) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 118758262374436) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187981) (lf 116557561413716) (lf 1187981) (lf 1187981)) (node (lf 34638441930775) (lf 8412679166894570913844) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061571270) (lf 1117009263874408532) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3490073) (lf 6493929530858903093260) (lf 3490073) (lf 3490073))) (node (node (lf 14832345229) (lf 9060728944) (lf 14832345229) (lf 14832345229)) (node (lf 69823350956087) (lf 954863182601158710) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025212113) (lf 2056212) (lf 123710025212113) (lf 123710025212113)) (node (lf 3342673) (lf 8191210135125922136086) (lf 3342673) (lf 3342673))) (node (node (lf 3691307043) (lf 9150593952646429409308) (lf 3691307043) (lf 3691307043)) (node (lf 56629748359235) (lf 1008908579568877626) (lf 56629748359235) (lf 56629748359235)) (node (lf 1630361895557480490) (lf 1130512370872401982) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 810733698323546123) (lf 8781541992974418231352) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 11074117765) (lf 102259413696523) (lf 11074117765) (lf 11074117765)) (node (lf 12819226791) (lf 1116987274044571692) (lf 12819226791) (lf 12819226791)) (node (lf 123159329734800) (lf 7896161338824648720460) (lf 123159329734800) (lf 123159329734800)) (node (lf 136905775325369) (lf 114360618450986) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3557007381) (lf 1053959969877868630) (lf 3557007381) (lf 3557007381)) (node (lf 105015642841239) (lf 1035926878798266420) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769429) (lf 1026938371241181270) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195179) (lf 765694402843820052) (lf 3195179) (lf 3195179))) (node (node (lf 12819095703) (lf 7084360458003596869660) (lf 12819095703) (lf 12819095703)) (node (lf 860289795624386718) (lf 100064014581814) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772475619) (lf 16443441240) (lf 15772475619) (lf 15772475619)) (node (lf 3277151) (lf 7969759141945038684196) (lf 3277151) (lf 3277151))) (node (node (lf 1333096279248781348) (lf 8264952087519248678956) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 1477229061188665412) (lf 105560633049152) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1067481769849749676) (lf 111060070252556) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 85769423388683))) (node (node (node (lf 1269899) (lf 105560632983563) (lf 1269899) (lf 1269899)) (node (lf 105564995961004) (lf 7822284277342989189172) (lf 105564995961004) (lf 105564995961004)) (node (lf 1531272257522515988) (lf 9150593979034708475980) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1040449) (lf 118759604551736) (lf 1040449) (lf 1040449))) (node (node (lf 7896026205551422750854) (lf 123154362925152) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543157) (lf 9150422830154240180278) (lf 4362543157) (lf 4362543157)) (node (lf 136354476007636) (lf 1053968763756265562) (lf 136354476007636) (lf 136354476007636)) (node (lf 3522869) (lf 1071953475719790612) (lf 3522869) (lf 3522869))) (node (node (lf 2617548835) (lf 7084387479601361141788) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 7527136375461634375738) (lf 15235326147) (lf 15235326147)) (node (lf 15906676933) (lf 1130507970141470742) (lf 15906676933) (lf 15906676933)) (node (lf 3457383) (lf 7969822193439333613606) (lf 3457383) (lf 3457383))) (node (node (lf 129205167055019) (lf 837764094731173932) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388872717) (lf 1008911878103760960) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 14898937876) (lf 62129856716849) (lf 62129856716849)) (lf 1116987274916986924))) (node (node (node (lf 7527046286980775231620) (lf 136347495497739) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550824099) (lf 7822338320538517733428) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 1008922871206723668) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3547567) (lf 118760544075846) (lf 3547567) (lf 3547567))) (node (node (lf 102815008792731) (lf 126451354222603) (lf 102815008792731) (lf 102815008792731)) (node (lf 136352328261812) (lf 100061598515254) (lf 136352328261812) (lf 136352328261812)) (node (lf 69825498701911) (lf 1053965466563592288) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162439) (lf 8191093041535610290198) (lf 3162439) (lf 3162439))) (node (node (lf 6778363941) (lf 7896161312436369653788) (lf 6778363941) (lf 6778363941)) (node (lf 55531042021381) (lf 7896161328929044070458) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040911015) (lf 1130496976098770982) (lf 16040911015) (lf 16040911015)) (node (lf 3539315) (lf 7453313364872084783152) (lf 3539315) (lf 3539315))) (node (node (lf 97318390292645) (lf 94565516771372) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 112158642372680) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023651) (lf 93468823470106) (lf 2023651) (lf 2023651)) (lf 98965375369268))))) (node (node (node (node (node (lf 286725) (lf 1053941278180196404) (lf 286725) (lf 286725)) (node (lf 97318390243469) (lf 7896161321232462676012) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 1117009263874179144) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056371) (lf 114359544709146) (lf 2056371) (lf 2056371))) (node (node (lf 1302673) (lf 963882479503720524) (lf 1302673) (lf 1302673)) (node (lf 1387139475112869908) (lf 918833288486420532) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 119311441748119) (lf 1008922872280514644) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293453) (lf 118761215164496) (lf 3293453) (lf 3293453))) (node (node (lf 837756402579759242) (lf 126453166358630) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1414162721943142426) (lf 100064014434358) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105785658228184424395685918) (lf 1117018059967430756) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3424585) (lf 7674593214670058078230) (lf 3424585) (lf 3424585))) (node (node (lf 125906229436579) (lf 954848890426392604) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182403) (lf 963872580879171642) (lf 125908377182403) (lf 125908377182403)) (node (lf 16711999717) (lf 1130514568285077542) (lf 16711999717) (lf 16711999717)) (node (lf 3539321) (lf 7969885249331675054128) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597579) (lf 1008906378532012043) (lf 1597579) (lf 1597579)) (node (lf 7449468971) (lf 8412724198492798189612) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 125351842578504) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986667575) (lf 101166210285606) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027202705) (lf 1026937269984591883) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855654) (lf 98963563429940) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 117655261102166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293467) (lf 6789167508031340363788) (lf 3293467) (lf 3293467))) (node (node (lf 6375596059) (lf 136348771008632) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405495) (lf 954863185017077814) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305049) (lf 16845684774) (lf 15101305049) (lf 15101305049)) (node (lf 3490133) (lf 6272631660065350516762) (lf 3490133) (lf 3490133))) (node (node (lf 127005875298467) (lf 1053928082228723740) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768159698950) (lf 1053944574903140410) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444023324234498250) (lf 1130525565817438282) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 837755301926486044) (lf 7969876249829001691198) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 188423) (lf 102260621656075) (lf 188423) (lf 188423)) (node (lf 7583703087) (lf 819754094268170292) (lf 7583703087) (lf 7583703087)) (node (lf 5839167571) (lf 8412679180088710447180) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 108863462883376) (lf 2056429) (lf 2056429))) (node (node (lf 3691175955) (lf 123151745499147) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 1116991672091082804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 9150639020528540401750) (lf 6510288969) (lf 6510288969)) (node (lf 3391789) (lf 747682203089190932) (lf 3391789) (lf 3391789))) (node (node (lf 15101075615) (lf 8486313007608072929308) (lf 15101075615) (lf 15101075615)) (node (lf 12953526449) (lf 1026920778115612726) (lf 12953526449) (lf 12953526449)) (node (lf 8634112179769926238370) (lf 1130485979237498892) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3440993) (lf 8191183121224739258404) (lf 3440993) (lf 3440993))) (node (node (lf 58827831877675) (lf 819749695013699628) (lf 58827831877675) (lf 58827831877675)) (node (lf 99739700883462732043010058) (lf 8633995066380284166208) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 11006148628) (lf 69826438324327) (lf 69826438324327)) (lf 918828887084204043))) (node (node (node (lf 80999653353768227677749252) (lf 112159514787912) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 8486367063997741006900) (lf 1466419) (lf 1466419)) (node (lf 121510599237829) (lf 1053954471447314508) (lf 121510599237829) (lf 121510599237829)) (node (lf 925761) (lf 114361960628286) (lf 925761) (lf 925761))) (node (node (lf 153935386165268) (lf 1117015862219309152) (lf 153935386165268) (lf 153935386165268)) (node (lf 532537) (lf 7896071254737473241142) (lf 532537) (lf 532537)) (node (lf 1558295504352788506) (lf 136347495825498) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3359035) (lf 999907975236206612) (lf 3359035) (lf 3359035))) (node (node (lf 12013838499) (lf 7822284264148849655836) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 8412580091001303466042) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1130494776270176282) (lf 1892455) (lf 1892455)) (node (lf 3506539) (lf 8781505954281794551846) (lf 3506539) (lf 3506539))) (node (node (lf 8633913990596238000266) (lf 7822284272944942678060) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082885) (lf 1053947873438023744) (lf 114912724082885) (lf 114912724082885)) (node (lf 974899) (lf 93468555034646) (lf 974899) (lf 974899)) (lf 864790093830291508)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116991672963498036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 792728653582860428) (lf 954857686519414828) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465223) (lf 117655261069384) (lf 5436465223) (lf 5436465223)) (node (lf 9224480056518695862450) (lf 96768029491236) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302663) (lf 1053954470104891403) (lf 1302663) (lf 1302663)) (node (lf 101716973740197) (lf 8486457135990288580660) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 1026937271729553492) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260687) (lf 130856380121176) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 1117021359777448042) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126004372998078634) (lf 8412634131997808754742) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123160269340830) (lf 126452293828710) (lf 123160269340830) (lf 123160269340830)) (node (lf 3440973) (lf 6494019608349008805910) (lf 3440973) (lf 3440973))) (node (node (lf 125906229436549) (lf 8265105201110486532124) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182341) (lf 1008908577555562554) (lf 125908377182341) (lf 125908377182341)) (node (lf 2031846) (lf 1130507971483648042) (lf 2031846) (lf 2031846)) (node (lf 3383707) (lf 8191210153817619808312) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 1053942377691824182) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702699) (lf 1026915280557473836) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192777) (lf 126452293746760) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577781975) (lf 114360350015526) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812127763) (lf 116557293273172) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 1008905280094470196) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882133) (lf 8634085150467459645526) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522845) (lf 7969786150348663422988) (lf 3522845) (lf 3522845))) (node (node (lf 1302683) (lf 7895981168451274506268) (lf 1302683) (lf 1302683)) (node (lf 106115691372703) (lf 8486466144289054965814) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913040483) (lf 16845832248) (lf 6913040483) (lf 6913040483)) (node (lf 3424599) (lf 7010528444612839030810) (lf 3424599) (lf 3424599))) (node (node (lf 1035927981061849222) (lf 1116978477951549468) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 126458200121478) (lf 102263038017594) (lf 126458200121478) (lf 126458200121478)) (node (lf 9224444022773874507946) (lf 90169349013516) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 954848892238331932) (lf 8781623064364780814404) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1368199) (lf 1053944576446644282) (lf 1368199) (lf 1368199)) (node (lf 4362477585) (lf 819754096684089396) (lf 4362477585) (lf 4362477585)) (node (lf 14295916739) (lf 963882478899740748) (lf 14295916739) (lf 14295916739)) (node (lf 8523735135) (lf 122057602613296) (lf 8523735135) (lf 8523735135))) (node (node (lf 84023517546408279781031942) (lf 8456454151) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1515577) (lf 7896044233139708969014) (lf 1515577) (lf 1515577)) (node (lf 136903762043093) (lf 1117010363788755030) (lf 136903762043093) (lf 136903762043093)) (node (lf 3522861) (lf 828752495148040212) (lf 3522861) (lf 3522861))) (node (node (lf 15101075601) (lf 810733703289798684) (lf 15101075601) (lf 15101075601)) (node (lf 5033730115) (lf 1053942375879884854) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 137999715434516) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424613) (lf 7969885242734605287460) (lf 3424613) (lf 3424613))) (node (node (lf 96218878664867) (lf 8633895976193365557292) (lf 96218878664867) (lf 96218878664867)) (node (lf 128656552321162) (lf 954868682575216704) (lf 128656552321162) (lf 128656552321162)) (node (lf 131407344877742) (lf 12348489748) (lf 131407344877742) (lf 131407344877742)) (lf 1008900883859898412))) (node (node (node (lf 95118293049477) (lf 6040387595) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 918833285130944564) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 8265105231896812109908) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3219847) (lf 111063828348996) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 1053967664244621323) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 8486367065097252634678) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832804045) (lf 1026943867859796064) (lf 14832804045) (lf 14832804045)) (node (lf 3522875) (lf 6493947550754970746902) (lf 3522875) (lf 3522875))) (node (node (lf 15235080355) (lf 85767947354140) (lf 15235080355) (lf 15235080355)) (node (lf 46734143692867) (lf 9150449853951027707962) (lf 46734143692867) (lf 46734143692867)) (node (lf 13208400242012121219110) (lf 1130512368456482842) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3309935) (lf 7674638261661448142890) (lf 3309935) (lf 3309935))) (node (node (lf 26941055131661) (lf 864785693971841068) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 1116998269160849472) (lf 112713566560397) (lf 112713566560397)) (node (lf 1666396739890462770) (lf 107762206408726) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 954862086109429812)))) (node (node (node (node (lf 1335429) (lf 837769595577647158) (lf 1335429) (lf 1335429)) (node (lf 1062946280693858444) (lf 8412679162496524402732) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989323) (lf 7516930120) (lf 6375989323) (lf 6375989323)) (node (lf 2007221) (lf 108862657576996) (lf 2007221) (lf 2007221))) (node (node (lf 3288473613) (lf 963886877550231636) (lf 3288473613) (lf 3288473613)) (node (lf 134152768102564) (lf 954862085505450036) (lf 134152768102564) (lf 134152768102564)) (node (lf 118211661586583) (lf 1053958868554301524) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293463) (lf 6051207673089068548108) (lf 3293463) (lf 3293463))) (node (node (lf 156132597465100) (lf 136348502524016) (lf 156132597465100) (lf 156132597465100)) (node (lf 1564735) (lf 9150503894947532996662) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 136347898544240) (lf 1843297) (lf 1843297)) (node (lf 3178833) (lf 8191147084731138834454) (lf 3178833) (lf 3178833))) (node (node (lf 1026919682161262724) (lf 963856090620674076) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026937276495052932) (lf 8412724206189379584058) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1630363545429098570) (lf 1130507972423172152) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 117656804573195) (lf 8781532985775163473976) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 4630618117) (lf 1116992772475125814) (lf 4630618117) (lf 4630618117)) (node (lf 11745452199) (lf 1053936879261270060) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298487312) (lf 136347495825480) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1693419988264353848) (lf 101166478721066) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 12013756563) (lf 1008923973335646294) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 9150611980239078457396) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 8486529212276024311894) (lf 5973401673) (lf 5973401673)) (node (lf 3408169) (lf 693636807732150292) (lf 3408169) (lf 3408169))) (node (node (lf 10671579287) (lf 774704905331245084) (lf 10671579287) (lf 10671579287)) (node (lf 864796144299327646) (lf 1008906378532306998) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15772459235) (lf 16845946950) (lf 15772459235) (lf 15772459235)) (node (lf 3440987) (lf 6272640672762163413028) (lf 3440987) (lf 3440987))) (node (node (lf 3825524773) (lf 810742495758942252) (lf 3825524773) (lf 3825524773)) (node (lf 48933703852103) (lf 963875879145504832) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676941) (lf 101164465455116) (lf 15906676941) (lf 15906676941)) (node (lf 85767946993675) (lf 8191291228506517274698) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 352267) (lf 102263910547514) (lf 352267) (lf 352267)) (node (lf 106114751783085) (lf 837768494254080052) (lf 106114751783085) (lf 106114751783085)) (node (lf 963886882651390098) (lf 8486511192379956658252) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1040505) (lf 108863999754296) (lf 1040505) (lf 1040505))) (node (node (lf 963857191810515078) (lf 1026943869671735392) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 466999) (lf 8486340043499488362550) (lf 466999) (lf 466999)) (node (lf 123159866687700) (lf 123152819290202) (lf 123159866687700) (lf 123159866687700)) (node (lf 3424565) (lf 972868784883023892) (lf 3424565) (lf 3424565))) (node (node (lf 123158188507280) (lf 7896026204447548293148) (lf 123158188507280) (lf 123158188507280)) (node (lf 13356277955) (lf 100064014762038) (lf 13356277955) (lf 13356277955)) (node (lf 15369789637) (lf 1130496975025029142) (lf 15369789637) (lf 15369789637)) (node (lf 3359079) (lf 6789167522324991524902) (lf 3359079) (lf 3359079))) (node (node (lf 129204227498147) (lf 837764093523214380) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921925) (lf 105560633196608) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407344877742) (lf 13556596756) (lf 131407344877742) (lf 131407344877742)) (lf 94565516541963))) (node (node (node (lf 7526974222789667537028) (lf 126452897726536) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550856883) (lf 1035926877187407924) (lf 12550856883) (lf 12550856883)) (node (lf 52232775720983) (lf 963886876006727764) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 130855037943876) (lf 3318163) (lf 3318163))) (node (node (lf 85232590831888008332066826) (lf 1117018061242564708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565532897460) (lf 864791192469504054) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826911) (lf 1035951068054077536) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 6493992586751244533782) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 7822338307344378200092) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 102263037689914) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007335) (lf 1130525562596212762) (lf 15504007335) (lf 15504007335)) (node (lf 3359091) (lf 8781478934883053535274) (lf 3359091) (lf 3359091))) (node (node (lf 1351106279510458380) (lf 94564040376364) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724033677) (lf 1008918473160097864) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007251) (lf 118757322850326) (lf 2007251) (lf 2007251)) (lf 963869282075574283)))) (node (node (node (node (lf 1335431) (lf 954863182198259723) (lf 1335431) (lf 1335431)) (node (lf 4228259887) (lf 1008900880974168108) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 1053965465221333064) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 122056797306916) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456909) (lf 1008922873824018516) (lf 11879456909) (lf 11879456909)) (node (lf 31339772698647) (lf 8486466143189543338036) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 116556689178708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3522841) (lf 6051225687487578062860) (lf 3522841) (lf 3522841))) (node (node (lf 120956816408716) (lf 8456634379) (lf 120956816408716) (lf 120956816408716)) (node (lf 69823216705591) (lf 8412670160794827784246) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321437) (lf 16442900502) (lf 15101321437) (lf 15101321437)) (node (lf 3375445) (lf 8781505945485701529622) (lf 3375445) (lf 3375445))) (node (node (lf 6912663591) (lf 1008892086894460956) (lf 6912663591) (lf 6912663591)) (node (lf 56630687899719) (lf 1026922978078392378) (lf 56630687899719) (lf 56630687899719)) (node (lf 13355938164155175485482) (lf 1130514569895690302) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 810733704162213916) (lf 7674755362948341383224) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 13221601413) (lf 954865381221548043) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 819754093060210740) (lf 16040452263) (lf 16040452263)) (node (lf 14027423888) (lf 8265096220299510841420) (lf 14027423888) (lf 14027423888)) (node (lf 16711884985) (lf 118758665027626) (lf 16711884985) (lf 16711884985))) (node (node (lf 5704491029) (lf 117656804786262) (lf 5704491029) (lf 5704491029)) (node (lf 105015642742935) (lf 1053941276368257076) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288981) (lf 8634112172065223917654) (lf 6510288981) (lf 6510288981)) (node (lf 3244331) (lf 855766396733407252) (lf 3244331) (lf 3244331))) (node (node (lf 14966579351) (lf 810733699665920028) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 8634085132875273601078) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 16846094424) (lf 15504007363) (lf 15504007363)) (node (lf 3318163) (lf 6789194542823244169252) (lf 3318163) (lf 3318163))) (node (node (lf 162731479318564) (lf 810742498443296812) (lf 162731479318564) (lf 162731479318564)) (node (lf 1477229061658452038) (lf 105561572573248) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1957999) (lf 114358605185036) (lf 1957999) (lf 1957999)) (lf 1116978478823964700))) (node (node (node (lf 1400971) (lf 1116998270033264704) (lf 1400971) (lf 1400971)) (node (lf 97318457409680) (lf 7896071253637961613364) (lf 97318457409680) (lf 97318457409680)) (node (lf 1531270608053633044) (lf 1008918475173527628) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 991345) (lf 122058139484216) (lf 991345) (lf 991345))) (node (node (lf 3825393685) (lf 123152819290123) (lf 3825393685) (lf 3825393685)) (node (lf 4362543157) (lf 837769594705231926) (lf 4362543157) (lf 4362543157)) (node (lf 52232909840411) (lf 126451354222682) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359031) (lf 936849882931986452) (lf 3359031) (lf 3359031))) (node (node (lf 2886000675) (lf 7822257242551085383708) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 7822284280641524072506) (lf 13624729795) (lf 13624729795)) (node (lf 15906676901) (lf 1130514567211335702) (lf 15906676901) (lf 15906676901)) (node (lf 3359083) (lf 8781478932684030279718) (lf 3359083) (lf 3359083))) (node (node (lf 129205167022243) (lf 8412553061706957799468) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495239061920104516) (lf 1026926275673751616) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7583965233) (lf 15972810772) (lf 7583965233) (lf 7583965233)) (lf 94566456066059))) (node (node (node (lf 253963) (lf 136348770959432) (lf 253963) (lf 253963)) (node (lf 12550824083) (lf 8265060178308352278580) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 116556688998484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178765) (lf 122059079008326) (lf 3178765) (lf 3178765))) (node (node (lf 102814874558611) (lf 126453166243942) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 1008906378532159542) (lf 1531963) (lf 1531963)) (node (lf 52232909938767) (lf 1117015860944175200) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211591) (lf 6789149499130388987926) (lf 3211591) (lf 3211591))) (node (node (lf 6778429477) (lf 954848888949997596) (lf 6778429477) (lf 6778429477)) (node (lf 97926090784102505085681668) (lf 8265096210403906191418) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781959) (lf 1130500274633703462) (lf 16577781959) (lf 16577781959)) (node (lf 3252619) (lf 7969822198936891752496) (lf 3252619) (lf 3252619))) (node (node (lf 97318390292621) (lf 94566456295468) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 963886874261880904) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023635) (lf 96767358402586) (lf 2023635) (lf 2023635)) (lf 1008905281637974068))))) (node (node (node (node (node (lf 548869) (lf 98965107114036) (lf 548869) (lf 548869)) (node (lf 130304007577765) (lf 954857685043019820) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 116556688949320) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859795) (lf 118757591285786) (lf 1859795) (lf 1859795))) (node (node (lf 1433745) (lf 112156226453515) (lf 1433745) (lf 1433745)) (node (lf 11363446580124630417428) (lf 954862083089530932) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122610110881991) (lf 9150593983432754987092) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162383) (lf 122059750096976) (lf 3162383) (lf 3162383))) (node (node (lf 837755303000948874) (lf 128650377510923) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 105015911276715) (lf 7822338321638029361206) (lf 105015911276715) (lf 105015911276715)) (node (lf 105785658223678075989245982) (lf 125352782200932) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3490121) (lf 7969741119849947774998) (lf 3490121) (lf 3490121))) (node (node (lf 99517413499013) (lf 9150539909450900865052) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 8634040099078023069754) (lf 125908377247941) (lf 125908377247941)) (node (lf 16644882660) (lf 1130534359494672422) (lf 16644882660) (lf 16644882660)) (node (lf 3187075) (lf 8191246178216592326704) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 1008906381418037302) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 8634085127377715462188) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 125352782102600) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130791) (lf 107763280150566) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 116557293158484) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 98964502954036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 117656200626262) (lf 1777753) (lf 1777753)) (node (lf 3326235) (lf 7453250294686092181516) (lf 3326235) (lf 3326235))) (node (node (lf 4228112407) (lf 6641602571436743295004) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405487) (lf 963870381855916086) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305041) (lf 16845717546) (lf 15101305041) (lf 15101305041)) (node (lf 3539285) (lf 6493992588950267789338) (lf 3539285) (lf 3539285))) (node (node (lf 127005875364007) (lf 1053928083168247836) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044291) (lf 9150639005135377612858) (lf 127008023044291) (lf 127008023044291)) (node (lf 9224444023324234498218) (lf 1130534361910591562) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 85771235688476) (lf 8781623061066245931070) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 319495) (lf 102263910252602) (lf 319495) (lf 319495)) (node (lf 4362477613) (lf 8412535051706494795828) (lf 4362477613) (lf 4362477613)) (node (lf 6107603027) (lf 8486466156383682871372) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 111062486171696) (lf 2056413) (lf 2056413))) (node (node (lf 5838659603) (lf 125351037190155) (lf 5838659603) (lf 5838659603)) (node (lf 9076626847213796245654) (lf 837769591081353270) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967257) (lf 1053959969005453398) (lf 8120967257) (lf 8120967257)) (node (lf 3440941) (lf 747687700647411732) (lf 3440941) (lf 3440941))) (node (node (lf 12953297041) (lf 8633886960198017777692) (lf 12953297041) (lf 12953297041)) (node (lf 106115624272048) (lf 1026920779055136822) (lf 106115624272048) (lf 106115624272048)) (node (lf 1876069) (lf 1130504670935449612) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 7305793448880598712356) (lf 3514795) (lf 3514795))) (node (node (lf 90067113590792198824411146) (lf 7822239236948668891180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291179273090748661770) (lf 918839885556187200) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110621361578709332299202606) (lf 11140382740) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 954857688331354156))) (node (node (node (lf 81000833945388945089052676) (lf 116557292929096) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 864790092018352180) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 1117004865827897420) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 794689) (lf 118760007204926) (lf 794689) (lf 794689))) (node (node (lf 1261056277933637652) (lf 123153758814215) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8120705081) (lf 864791190053584950) (lf 8120705081) (lf 8120705081)) (node (lf 15101305045) (lf 8456634458) (lf 15101305045) (lf 15101305045)) (node (lf 3440955) (lf 972891874627551252) (lf 3440955) (lf 3440955))) (node (node (lf 15235063971) (lf 864776898818342940) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 8486367067296275890234) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808365607) (lf 1130496975293464602) (lf 61029808365607) (lf 61029808365607)) (node (lf 3539307) (lf 7674728331454972461094) (lf 3539307) (lf 3539307))) (node (node (lf 8633913991695749628042) (lf 7896071249239915102252) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510062301387) (lf 1053947874377547840) (lf 121510062301387) (lf 121510062301387)) (node (lf 811091) (lf 96767089967126) (lf 811091) (lf 811091)) (lf 98960878764043)))) (node (node (node (node (lf 1106053) (lf 98965107228724) (lf 1106053) (lf 1106053)) (node (lf 1062946280693907620) (lf 954857687458938924) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6376005711) (lf 1117010363385823304) (lf 6376005711) (lf 6376005711)) (node (lf 2040053) (lf 101166076067876) (lf 2040053) (lf 2040053))) (node (node (lf 1433735) (lf 112159246647372) (lf 1433735) (lf 1433735)) (node (lf 1098979476296319140) (lf 8634031088580233429044) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311441649815) (lf 8634112170965712289876) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293455) (lf 130856782774366) (lf 3293455) (lf 3293455))) (node (node (lf 156132597514260) (lf 128651921178730) (lf 156132597514260) (lf 156132597514260)) (node (lf 1126004372998078618) (lf 8486421108292781178934) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15034212510) (lf 1117021358502314090) (lf 15034212510) (lf 15034212510)) (node (lf 3457357) (lf 6789194535126662774806) (lf 3457357) (lf 3457357))) (node (node (lf 810742502000967812) (lf 8412679153700431380508) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1026937276964839618) (lf 1053944574500356154) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2031844) (lf 1130534359763107882) (lf 2031844) (lf 2031844)) (node (lf 100064618266635) (lf 7453367412465659838520) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1089541) (lf 100064618741814) (lf 1089541) (lf 1089541)) (node (lf 11879702695) (lf 1026915281496997932) (lf 11879702695) (lf 11879702695)) (node (lf 62127843385361) (lf 128650377510984) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577781943) (lf 118758396592166) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 116556688949259) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 9150593965840568942644) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401685) (lf 1008923971792142422) (lf 5973401685) (lf 5973401685)) (node (lf 3211559) (lf 7231952416195958210572) (lf 3211559) (lf 3211559))) (node (node (lf 1302679) (lf 8412490002516081475612) (lf 1302679) (lf 1302679)) (node (lf 105015911309487) (lf 8634040096878999814198) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181475939) (lf 16845881406) (lf 7181475939) (lf 7181475939)) (node (lf 3490135) (lf 7305703371390492999706) (lf 3490135) (lf 3490135))) (node (node (lf 1035927981531652230) (lf 6715425585324827770924) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1035945575395639430) (lf 1116994970625966138) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726117) (lf 91268860657676) (lf 15906726117) (lf 15906726117)) (node (lf 963856091224653852) (lf 8191327255104513048646) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 1630343) (lf 1053944576715079738) (lf 1630343) (lf 1630343)) (node (lf 7583834161) (lf 7822257255745224917044) (lf 7583834161) (lf 7583834161)) (node (lf 14295916691) (lf 1008918473160212556) (lf 14295916691) (lf 14295916691)) (node (lf 8523735103) (lf 130853695766576) (lf 8523735103) (lf 8523735103))) (node (node (lf 118209782145171) (lf 9329164378) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 837769592289312822) (lf 3825655861) (lf 3825655861)) (node (lf 136904298930391) (lf 1026943867054456922) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309873) (lf 855774093314916372) (lf 3309873) (lf 3309873))) (node (node (lf 105563720745104) (lf 6863008536317934354460) (lf 105563720745104) (lf 105563720745104)) (node (lf 5033746499) (lf 9150639002936354357302) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 138000118136852) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457381) (lf 8191246171619522560036) (lf 3457381) (lf 3457381))) (node (node (lf 102816082665643) (lf 819749697698054188) (lf 102816082665643) (lf 102816082665643)) (node (lf 1053954476615417994) (lf 963875880890449984) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407344877742) (lf 12751192084) (lf 131407344877742) (lf 131407344877742)) (lf 1026915279751708683))) (node (node (node (lf 112710479093893) (lf 123154362794056) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550840499) (lf 954862082686779444) (lf 12550840499) (lf 12550840499)) (node (lf 1098999269854716100) (lf 8412679184486756958292) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3227907) (lf 114362363281476) (lf 3227907) (lf 3227907))) (node (node (lf 50031738724379) (lf 125351842578443) (lf 50031738724379) (lf 50031738724379)) (node (lf 136901614297269) (lf 8633941017687197483062) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832803997) (lf 9150612004428334268512) (lf 14832803997) (lf 14832803997)) (node (lf 3277119) (lf 7010456384819777716246) (lf 3277119) (lf 3277119))) (node (node (lf 12013887651) (lf 1008892084880998428) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 918836583665827898) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400238163494748198) (lf 1130514567479771162) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408241) (lf 7969786166841337839658) (lf 3408241) (lf 3408241))) (node (node (lf 24741897609229) (lf 864785694911365164) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 954875276826345544) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023669) (lf 108861718052886) (lf 2023669) (lf 2023669)) (lf 954862082686615563)))) (node (node (node (node (lf 1597573) (lf 100064618414134) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 8486466138791496826924) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 8456454216) (lf 7449731147) (lf 7449731147)) (node (lf 8523817079) (lf 111061680865316) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957261) (lf 963886874261880843) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 963869282344288308) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 9150639019429028773972) (lf 135804653068487) (lf 135804653068487)) (node (lf 3408153) (lf 6124994649384040972300) (lf 3408153) (lf 3408153))) (node (node (lf 10537361549) (lf 136347495825419) (lf 10537361549) (lf 10537361549)) (node (lf 35738356244535) (lf 918834387998048310) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457315920) (lf 16845471756) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211601) (lf 7010591492808599076886) (lf 3211601) (lf 3211601))) (node (node (lf 1026919682631049348) (lf 1008892084881145884) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1026937276964839556) (lf 8634085135074296856634) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1630363545429098538) (lf 1130522266074546232) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 123154362793995) (lf 7969885253729721565240) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 2483200005) (lf 100064618856502) (lf 2483200005) (lf 2483200005)) (node (lf 12819226795) (lf 1116987273641852972) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 8456634440) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130777) (lf 107763548586026) (lf 16712130777) (lf 16712130777))) (node (node (lf 14161240211) (lf 1008923970718318603) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 1026919679543509044) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901719) (lf 8634103164865969160278) (lf 8120901719) (lf 8120901719)) (node (lf 3457321) (lf 738672804676943892) (lf 3457321) (lf 3457321))) (node (node (lf 12819095707) (lf 6715425576528734748700) (lf 12819095707) (lf 12819095707)) (node (lf 864796144299262110) (lf 1053942375477100598) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789635) (lf 16845979722) (lf 15369789635) (lf 15369789635)) (node (lf 3473755) (lf 6789167521225479897124) (lf 3473755) (lf 3473755))) (node (node (lf 3825606695) (lf 7822230229749414133804) (lf 3825606695) (lf 3825606695)) (node (lf 48933703852101) (lf 1008911876090298432) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676909) (lf 107761535320076) (lf 15906676909) (lf 15906676909)) (lf 85771235835932))) (node (node (node (lf 614411) (lf 1026926277485690944) (lf 614411) (lf 614411)) (node (lf 106114751766673) (lf 837768495193604148) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972254741) (lf 8634085144969901506636) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040497) (lf 111063023042616) (lf 1040497) (lf 1040497))) (node (node (lf 963870385950048390) (lf 1035951068658057312) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120639543) (lf 8633913996089433210934) (lf 8120639543) (lf 8120639543)) (node (lf 136354006221012) (lf 123153758814298) (lf 136354006221012) (lf 136354006221012)) (node (lf 3473717) (lf 792726996127137812) (lf 3473717) (lf 3473717))) (node (node (lf 123158188490896) (lf 819740901605031964) (lf 123158188490896) (lf 123158188490896)) (node (lf 13624713411) (lf 1116992771602710582) (lf 13624713411) (lf 13624713411)) (node (lf 15369789605) (lf 1130500273559961622) (lf 15369789605) (lf 15369789605)) (node (lf 3408231) (lf 8781415882289246978086) (lf 3408231) (lf 3408231))) (node (node (lf 129205167038635) (lf 7822257251347178405932) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 105561572720704) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211025) (lf 13959299092) (lf 7584211025) (lf 7584211025)) (lf 94567329038380))) (node (node (node (lf 7527046280383705464964) (lf 9060614216) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388643) (lf 98963563282484) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 9150548947436481200212) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 111063962566726) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897410068490) (lf 125352782102539) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136351858475188) (lf 918834384642572342) (lf 136351858475188) (lf 136351858475188)) (node (lf 53332690034775) (lf 1053965465624068192) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178821) (lf 7231862349700968775702) (lf 3178821) (lf 3178821))) (node (node (lf 3557072931) (lf 8265060165114212745244) (lf 3557072931) (lf 3557072931)) (node (lf 46734143692805) (lf 918836586081779770) (lf 46734143692805) (lf 46734143692805)) (node (lf 16577847527) (lf 1130534358689366042) (lf 16577847527) (lf 16577847527)) (node (lf 3391859) (lf 7010591507102250238000) (lf 3391859) (lf 3391859))) (node (node (lf 1351104630041640972) (lf 1008900880974020652) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121510062301325) (lf 1053954470104891464) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007219) (lf 122055857782806) (lf 2007219) (lf 2007219)) (lf 963869285632622644)))) (node (node (node (node (lf 1597575) (lf 100061598367755) (lf 1597575) (lf 1597575)) (node (lf 7449485359) (lf 1026915279752085548) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 123152819290184) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 130852890460196) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940557) (lf 1008922871206674443) (lf 14026940557) (lf 14026940557)) (node (lf 30239992635415) (lf 963869283820683316) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571222) (lf 1117009264277127252) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162395) (lf 6789140486433576091660) (lf 3162395) (lf 3162395))) (node (node (lf 1302559) (lf 9329164400) (lf 1302559) (lf 1302559)) (node (lf 96111964126363120197550110) (lf 8486457137089800208438) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025179345) (lf 16845553686) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391829) (lf 7674728322658879438870) (lf 3391829) (lf 3391829))) (node (node (lf 88859811120685952352403462) (lf 1026906485403975708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98530627489893313900199942) (lf 8634112156672061128762) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407546245291) (lf 1130517868430622782) (lf 131407546245291) (lf 131407546245291)) (node (lf 819740897712504843) (lf 8191264197013148352568) (lf 819740897712504843) (lf 819740897712504843)))) (node (node (node (lf 13221798021) (lf 954865384912748602) (lf 13221798021) (lf 13221798021)) (node (lf 16040583343) (lf 7527091336166825705524) (lf 16040583343) (lf 16040583343)) (node (lf 123159329734800) (lf 954875278705459276) (lf 123159329734800) (lf 123159329734800)) (node (lf 1121531563521802424) (lf 101166881374256) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5704687637) (lf 117656804900950) (lf 5704687637) (lf 5704687637)) (node (lf 135802505322647) (lf 1053941277307781172) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865737) (lf 1035945569556414550) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260715) (lf 909809593067159572) (lf 3260715) (lf 3260715))) (node (node (lf 14966841503) (lf 7896017197248293535772) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389105) (lf 1008906379606097974) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 16846143582) (lf 15504007331) (lf 15504007331)) (node (lf 3342687) (lf 7231916400593078714404) (lf 3342687) (lf 3342687))) (node (node (lf 162731479400486) (lf 810742499382820908) (lf 162731479400486) (lf 162731479400486)) (node (lf 1477229061658452036) (lf 7896125303430559924288) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 62129856929895) (lf 118756651761676) (lf 62129856929895) (lf 62129856929895)) (lf 810742500255236140))) (node (node (node (lf 1663115) (lf 105562176995392) (lf 1663115) (lf 1663115)) (node (lf 864788446912544912) (lf 864790090541957172) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531272257522401300) (lf 1026932872743518284) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 991329) (lf 130854232637496) (lf 991329) (lf 991329))) (node (node (lf 5972877333) (lf 123154631360608) (lf 5972877333) (lf 5972877333)) (node (lf 466997) (lf 864791188845625398) (lf 466997) (lf 466997)) (node (lf 1558297154224275530) (lf 126452293746778) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3408183) (lf 972878680487821332) (lf 3408183) (lf 3408183))) (node (node (lf 3422904355) (lf 8633913981795782049820) (lf 3422904355) (lf 3422904355)) (node (lf 14161600707) (lf 7896071256936496496698) (lf 14161600707) (lf 14161600707)) (node (lf 15369543845) (lf 1130522263792844822) (lf 15369543845) (lf 15369543845)) (node (lf 3391851) (lf 7305766428382346068006) (lf 3391851) (lf 3391851))) (node (node (lf 6862972516324592599178) (lf 8633913990591875072044) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12248998395249496195084) (lf 1026926276613275712) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1657386792661942320) (lf 84672461881366) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 94567329153068))) (node (node (node (lf 81605370723245044590002182) (lf 9060728904) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 6863008549520194945170) (lf 8412634130898297126964) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511405016791359471638) (lf 8412724220483030745172) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195149) (lf 130855172161606) (lf 3195149) (lf 3195149))) (node (node (lf 102815008776339) (lf 1117019160485757030) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576115755) (lf 1026920777310076982) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825364451415) (lf 123153758945376) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227975) (lf 7010510428015306260502) (lf 3227975) (lf 3227975))) (node (node (lf 55528894341157) (lf 8412670146501176623132) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 8634031091878768312378) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 1130504672680280102) (lf 16577781927) (lf 16577781927)) (node (lf 3375481) (lf 8781478938181588418608) (lf 3375481) (lf 3375481))) (node (node (lf 95119232770189) (lf 8265060173910305767468) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 1008922871206674504) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023603) (lf 101165404979226) (lf 2023603) (lf 2023603)) (lf 1008905281906409524))))) (node (node (node (node (node (lf 286739) (lf 98963563118603) (lf 286739) (lf 286739)) (node (lf 130304007577741) (lf 8412670155297269645356) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 117653784674376) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859763) (lf 91270471270436) (lf 1859763) (lf 1859763))) (node (node (lf 1302667) (lf 1026932874287022156) (lf 1302667) (lf 1302667)) (node (lf 1387137825643986964) (lf 8265096207105371308084) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804653084887) (lf 1008922873220038740) (lf 135804653084887) (lf 135804653084887)) (node (lf 3211535) (lf 130855843250256) (lf 3211535) (lf 3211535))) (node (node (lf 837756402512576650) (lf 128652189499498) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276699) (lf 7896125297933001785398) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025162911) (lf 1117018060370149476) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293515) (lf 8191102048734865047574) (lf 3293515) (lf 3293515))) (node (node (lf 125906229502117) (lf 954848891365916700) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 963872582355566650) (lf 117111747289221) (lf 117111747289221)) (node (lf 1884388) (lf 1130500274902138922) (lf 1884388) (lf 1884388)) (node (lf 3219847) (lf 8191327243009885143088) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 1026920779927552054) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 1008900882047959084) (lf 7449468967) (lf 7449468967)) (node (lf 44535388905489) (lf 1053968763756265544) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712130775) (lf 108862791794726) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 116555749425163) (lf 1543675923) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 8412724202890844700724) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348821) (lf 8412724221582542372950) (lf 53332287348821) (lf 53332287348821)) (node (lf 3440925) (lf 7969759128750899150860) (lf 3440925) (lf 3440925))) (node (node (lf 6375596055) (lf 6715389547731715719196) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405471) (lf 8265105215404137693238) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101272273) (lf 16845766704) (lf 15101272273) (lf 15101272273)) (node (lf 3359063) (lf 7010501423015074758682) (lf 3359063) (lf 3359063))) (node (node (lf 819750800901554310) (lf 1116978477548830748) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117661100425350) (lf 1053944575842664506) (lf 117661100425350) (lf 117661100425350)) (node (lf 9224444023324234301610) (lf 9395404812) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 954848891969896476) (lf 7969930296323065118788) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 581639) (lf 1008908580441292858) (lf 581639) (lf 581639)) (node (lf 3288702993) (lf 8633895980591412068404) (lf 3288702993) (lf 3288702993)) (node (lf 6107619411) (lf 8634040108973627719756) (lf 6107619411) (lf 6107619411)) (node (lf 1941725) (lf 114361021104176) (lf 1941725) (lf 1941725))) (node (node (lf 5838725143) (lf 128649974726667) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361651826838) (lf 7527109351664846848054) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 1117010363386036310) (lf 8120901705) (lf 8120901705)) (node (lf 3457325) (lf 765702099425329172) (lf 3457325) (lf 3457325))) (node (node (lf 15100780689) (lf 810733702350274588) (lf 15100780689) (lf 15100780689)) (node (lf 1597507) (lf 1035927977370370102) (lf 1597507) (lf 1597507)) (node (lf 195719848542276) (lf 137998775795732) (lf 195719848542276) (lf 195719848542276)) (node (lf 3375461) (lf 8191237164420267802660) (lf 3375461) (lf 3375461))) (node (node (lf 90068884478223274941366282) (lf 7896026213243641315372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206375243971) (lf 7896161332227578953792) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994799) (lf 11408850964) (lf 131407411994799) (lf 131407411994799)) (lf 94567328858156))) (node (node (node (lf 81000834017446539126980612) (lf 116553870278667) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 9150449850652492824628) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269854716114) (lf 112158642667596) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3187075) (lf 130854635290686) (lf 3187075) (lf 3187075))) (node (node (lf 1261056277933637652) (lf 123154363039840) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8120705081) (lf 8265006136212335362102) (lf 8120705081) (lf 8120705081)) (node (lf 15101305037) (lf 136347898544218) (lf 15101305037) (lf 15101305037)) (node (lf 3473723) (lf 999917870841004052) (lf 3473723) (lf 3473723))) (node (node (lf 11476983971) (lf 918820090991411228) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 8633941019886220738618) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 1130500273828397082) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162479) (lf 6789194546121779052586) (lf 3162479) (lf 3162479))) (node (node (lf 1417261) (lf 8412580083304722071596) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1116998268758130752) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 101165136543766) (lf 811059) (lf 811059)) (lf 918833285130780683)))) (node (node (node (node (lf 1138821) (lf 98964502642699) (lf 1138821) (lf 1138821)) (node (lf 1062946280693907596) (lf 963864884297777196) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449747535) (lf 117656200593480) (lf 7449747535) (lf 7449747535)) (node (lf 2007269) (lf 104464611000356) (lf 2007269) (lf 2007269))) (node (node (lf 1433759) (lf 112157702848523) (lf 1433759) (lf 1433759)) (node (lf 134152768102578) (lf 954862084565925940) (lf 134152768102578) (lf 134152768102578)) (node (lf 135804250415255) (lf 1035944470044786772) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326223) (lf 765688905285664780) (lf 3326223) (lf 3326223))) (node (node (lf 156132597514252) (lf 128651317035019) (lf 156132597514252) (lf 156132597514252)) (node (lf 1126004372998013082) (lf 8633995060882726027318) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123160269340830) (lf 128651317084266) (lf 123160269340830) (lf 123160269340830)) (node (lf 3490125) (lf 7305703369191469744150) (lf 3490125) (lf 3490125))) (node (node (lf 1026919682631049378) (lf 8486466129995403804700) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 954875284410613892) (lf 102262098313274) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1925227) (lf 1130504673351368752) (lf 1925227) (lf 1925227)) (node (lf 9060286475) (lf 7674728341350577111096) (lf 9060286475) (lf 9060286475)))) (node (node (node (lf 1409392645) (lf 100063074762763) (lf 1409392645) (lf 1409392645)) (node (lf 12819243183) (lf 1035922479812231212) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 1117021358502264904) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577650871) (lf 130853024677926) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 117656804606038) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 1008905281033994292) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288983) (lf 9150593984532266614870) (lf 6510288983) (lf 6510288983)) (node (lf 3227943) (lf 7453313345080875483148) (lf 3227943) (lf 3227943))) (node (node (lf 1564831) (lf 8486276978811053899804) (lf 1564831) (lf 1564831)) (node (lf 105015911309471) (lf 963870383332311094) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181492323) (lf 16845930564) (lf 7181492323) (lf 7181492323)) (node (lf 3359067) (lf 8191147086930162090010) (lf 3359067) (lf 3359067))) (node (node (lf 8486322024707295297670) (lf 6862999537914772619308) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 918839882200711232) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726093) (lf 93467883945996) (lf 15906726093) (lf 15906726093)) (node (lf 963856087935844363) (lf 8781650087062056714310) (lf 963856087935844363) (lf 963856087935844363)))) (node (node (node (lf 106507) (lf 102263910432826) (lf 106507) (lf 106507)) (node (lf 7583703057) (lf 7896044232040197341236) (lf 7583703057) (lf 7583703057)) (node (lf 14430134467) (lf 112158642487372) (lf 14430134467) (lf 14430134467)) (node (lf 8523604031) (lf 104465953177656) (lf 8523604031) (lf 8523604031))) (node (node (lf 118209782210711) (lf 1026943869403299936) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655861) (lf 8264979114614571089974) (lf 3825655861) (lf 3825655861)) (node (lf 136904298930389) (lf 1035951066443415642) (lf 136904298930389) (lf 136904298930389)) (node (lf 3375413) (lf 891802890870751252) (lf 3375413) (lf 3375413))) (node (node (lf 123155906789520) (lf 7084369465202851627036) (lf 123155906789520) (lf 123155906789520)) (node (lf 5570617411) (lf 1053942376819408950) (lf 5570617411) (lf 5570617411)) (node (lf 195719848296484) (lf 138000520839188) (lf 195719848296484) (lf 195719848296484)) (node (lf 3506533) (lf 8191291207615796346916) (lf 3506533) (lf 3506533))) (node (node (lf 129204361732267) (lf 819749698637578284) (lf 129204361732267) (lf 129204361732267)) (node (lf 128656485138570) (lf 963875881829974080) (lf 128656485138570) (lf 128656485138570)) (node (lf 16040935598) (lf 13153894420) (lf 16040935598) (lf 16040935598)) (lf 1053936877918584843))) (node (node (node (lf 112711552966797) (lf 123154631229512) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170915) (lf 1008905279020531764) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 8486466160781729382484) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 118760409858116) (lf 3252619) (lf 3252619))) (node (node (lf 50031738740763) (lf 125353654616164) (lf 50031738740763) (lf 50031738740763)) (node (lf 136902151184567) (lf 864791191529979958) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832738461) (lf 1026943868799320160) (lf 14832738461) (lf 14832738461)) (node (lf 3309887) (lf 8191048005539336503318) (lf 3309887) (lf 3309887))) (node (node (lf 15235113123) (lf 85769423749148) (lf 15235113123) (lf 15235113123)) (node (lf 55530505183301) (lf 1008908577555415098) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911075) (lf 1130517866014703642) (lf 16040911075) (lf 16040911075)) (node (lf 3441009) (lf 7969822195638356869162) (lf 3441009) (lf 3441009))) (node (node (lf 26941055082509) (lf 954857684640268332) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 963882476215304264) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056437) (lf 111060741341206) (lf 2056437) (lf 2056437)) (lf 954862086377865268)))) (node (node (node (node (lf 1138823) (lf 100060390408203) (lf 1138823) (lf 1138823)) (node (lf 3288719403) (lf 8634040091381441675308) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 1026943867054456904) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 114360215797796) (lf 8121147479) (lf 8121147479))) (node (node (lf 5436219409) (lf 116554273030155) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930791) (lf 8265105214304626065460) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976533143) (lf 1053958869493825620) (lf 122609976533143) (lf 122609976533143)) (node (lf 3424537) (lf 6272568601973985820684) (lf 3424537) (lf 3424537))) (node (node (lf 14832345243) (lf 136348770959472) (lf 14832345243) (lf 14832345243)) (node (lf 69823350956091) (lf 7896161326730020814902) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025212121) (lf 2007060) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244369) (lf 8781478923887937257494) (lf 3244369) (lf 3244369))) (node (node (lf 1368103) (lf 85770363420700) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1008908578629353530) (lf 1630279) (lf 1630279)) (node (lf 1630363545428901930) (lf 1130525564609478712) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 810733703893778460) (lf 8191246182614638837816) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 4630683653) (lf 100064887291958) (lf 4630683653) (lf 4630683653)) (node (lf 16040452267) (lf 94566456623148) (lf 16040452267) (lf 16040452267)) (node (lf 15034097868) (lf 136347898544200) (lf 15034097868) (lf 15034097868)) (node (lf 16712130745) (lf 108863060230186) (lf 16712130745) (lf 16712130745))) (node (node (lf 945853788618670227) (lf 1026938371845161046) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105015642841255) (lf 1035926877858742324) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332425) (lf 1026938370301657174) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522857) (lf 747680004065902612) (lf 3522857) (lf 3522857))) (node (node (lf 14966579355) (lf 6862999529118679597084) (lf 14966579355) (lf 14966579355)) (node (lf 864796144030826654) (lf 100063075057718) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789603) (lf 16846028880) (lf 15369789603) (lf 15369789603)) (node (lf 3539291) (lf 7010528450110397169700) (lf 3539291) (lf 3539291))) (node (node (lf 3825606693) (lf 7896017206044386557996) (lf 3825606693) (lf 3825606693)) (node (lf 12101460473106039095364) (lf 1026926274868215872) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906480301) (lf 108861046964236) (lf 15906480301) (lf 15906480301)) (lf 1008892087766876188))) (node (node (node (lf 1155211) (lf 105562176880704) (lf 1155211) (lf 1155211)) (node (lf 864788446912544912) (lf 864790089333997620) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531272257522516036) (lf 1008918474234003532) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1040481) (lf 114361557975096) (lf 1040481) (lf 1040481))) (node (node (lf 963870386419851398) (lf 1053965465221333003) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8120639543) (lf 837769593765707830) (lf 8120639543) (lf 8120639543)) (node (lf 136354476007638) (lf 125352782102618) (lf 136354476007638) (lf 136354476007638)) (node (lf 3506485) (lf 909823886718533652) (lf 3506485) (lf 3506485))) (node (node (lf 1335331) (lf 819740902544556060) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 864793387868880954) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 1130504671606538262) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424615) (lf 7453313359374526644262) (lf 3424615) (lf 3424615))) (node (node (lf 102816082649251) (lf 7896044227642150830124) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336231399437) (lf 1008911877164236864) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210993) (lf 14496235540) (lf 7584210993) (lf 7584210993)) (lf 1116987273641295883))) (node (node (node (lf 7527046286980976582794) (lf 7516782603) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282388627) (lf 98964502806580) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 963886876946251860) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 114362497499206) (lf 3514795) (lf 3514795))) (node (node (lf 87421711769747) (lf 126452897808486) (lf 87421711769747) (lf 87421711769747)) (node (lf 136352328261814) (lf 954863182198407222) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701915) (lf 9150639026026098540640) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195205) (lf 7674584207470803320854) (lf 3195205) (lf 3195205))) (node (node (lf 3557138469) (lf 9150503880653881835548) (lf 3557138469) (lf 3557138469)) (node (lf 55531042086981) (lf 918836587021303866) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911047) (lf 1130504672546062372) (lf 16040911047) (lf 16040911047)) (node (lf 3506547) (lf 7305739412282139934768) (lf 3506547) (lf 3506547))) (node (node (lf 1351106279510409228) (lf 1053936877918814252) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130306155323533) (lf 112157702848584) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056439) (lf 130851950936086) (lf 2056439) (lf 2056439)) (lf 98962086723595)))) (node (node (node (node (lf 1204363) (lf 100064886997046) (lf 1204363) (lf 1204363)) (node (lf 3154468903) (lf 1053936877918961708) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412361) (lf 1117015860944044104) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798679) (lf 93469628776486) (lf 7986798679) (lf 7986798679))) (node (node (lf 1450129) (lf 1008922874092453972) (lf 1450129) (lf 1450129)) (node (lf 34638307581975) (lf 963869284760207412) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 1008923970718351446) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195163) (lf 7969732107153134878732) (lf 3195163) (lf 3195163))) (node (node (lf 2080595991) (lf 136348502573176) (lf 2080595991) (lf 2080595991)) (node (lf 96114251527134608588390430) (lf 8634031089679745056822) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101321433) (lf 16845586458) (lf 15101321433) (lf 15101321433)) (node (lf 3424597) (lf 7969876227838769135638) (lf 3424597) (lf 3424597))) (node (node (lf 100617059360931) (lf 8634112140179386712092) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217785703672605851654) (lf 1035930176393625658) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307900137643) (lf 1130525565012131902) (lf 130307900137643) (lf 130307900137643)) (node (lf 819740903416971292) (lf 8781623057767711047736) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 107763146522757) (lf 963872580610506763) (lf 107763146522757) (lf 107763146522757)) (node (lf 8781505959783715651750) (lf 7822239241346715402292) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15034097808) (lf 954875279644983372) (lf 15034097808) (lf 15034097808)) (node (lf 2056427) (lf 104465416306736) (lf 2056427) (lf 2056427))) (node (node (lf 46732801187861) (lf 117656200593419) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 1116991671688364084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 1035945570495938646) (lf 5973385289) (lf 5973385289)) (node (lf 3309867) (lf 972859988789870612) (lf 3309867) (lf 3309867))) (node (node (lf 12953313437) (lf 810733700873879580) (lf 12953313437) (lf 12953313437)) (node (lf 12953575609) (lf 9150593966940080570422) (lf 12953575609) (lf 12953575609)) (node (lf 15772442819) (lf 16846274670) (lf 15772442819) (lf 15772442819)) (node (lf 3375457) (lf 7305703376888051138596) (lf 3375457) (lf 3375457))) (node (node (lf 162731479400484) (lf 6863008545114027376684) (lf 162731479400484) (lf 162731479400484)) (node (lf 1663051) (lf 8265060184905422045248) (lf 1663051) (lf 1663051)) (node (lf 69826572574827) (lf 10066509844) (lf 69826572574827) (lf 69826572574827)) (lf 837764098019508268))) (node (node (node (lf 1155085) (lf 105561572507659) (lf 1155085) (lf 1155085)) (node (lf 105564995960976) (lf 8265006135112823734324) (lf 105564995960976) (lf 105564995960976)) (node (lf 119311307530437) (lf 1026932873683042380) (lf 119311307530437) (lf 119311307530437)) (node (lf 991297) (lf 107764890763326) (lf 991297) (lf 991297))) (node (node (lf 5973155863) (lf 1117015861950873696) (lf 5973155863) (lf 5973155863)) (node (lf 8120639541) (lf 7527136373262611120182) (lf 8120639541) (lf 8120639541)) (node (lf 1558297154224275482) (lf 128650377511002) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3424567) (lf 999900278654697492) (lf 3424567) (lf 3424567))) (node (node (lf 11208532131) (lf 837755300114546716) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 864793389076840506) (lf 15235342531) (lf 15235342531)) (node (lf 130307497435301) (lf 1130525562327777302) (lf 130307497435301) (lf 130307497435301)) (node (lf 3441003) (lf 7969849215037097885734) (lf 3441003) (lf 3441003))) (node (node (lf 8633859947400709554314) (lf 837764096207568940) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495239061920104460) (lf 1035933474928508992) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974947) (lf 90170020102166) (lf 974947) (lf 974947)) (lf 819754097556504628))) (node (node (node (lf 1187979) (lf 954875280248963148) (lf 1187979) (lf 1187979)) (node (lf 1482805) (lf 918833287546896436) (lf 1482805) (lf 1482805)) (node (lf 122610110882003) (lf 8486511196778003169364) (lf 122610110882003) (lf 122610110882003)) (node (lf 3244301) (lf 114362765934666) (lf 3244301) (lf 3244301))) (node (node (lf 6862900449933387776138) (lf 1117019160754192486) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 1035927976699035702) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909938719) (lf 1117015861346893920) (lf 52232909938719) (lf 52232909938719)) (node (lf 3342663) (lf 7231871356900223533078) (lf 3342663) (lf 3342663))) (node (node (lf 99517413499043) (lf 8486457122796149047324) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289283) (lf 954865383100809274) (lf 117111747289283) (lf 117111747289283)) (node (lf 15503777959) (lf 1130507971215212582) (lf 15503777959) (lf 15503777959)) (node (lf 3408249) (lf 7305766433879904206896) (lf 3408249) (lf 3408249))) (node (node (lf 130303739125925) (lf 918828889500385324) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 1035944469373550664) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056419) (lf 107762474844186) (lf 2056419) (lf 2056419)) (lf 1026919677798285323))))))
set_option maxRecDepth 524288 in
private def p28176 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x359c31f86411fc219446b98fcf1ade42462ec8ba29467132423349dda10a2d9a4e5c63f0c822774519831b1395421631f9085062a0c6c5f250858c7e2d3c18b8aeca0f3198c687504b86322b52824c65b1a1d3f9e13382809fab016431f864103c60784012808f2069291e1478a469b2f04ac8374673826619ca50fc23d0b9d01ee120866f057601ec0da8d2280f701ec69546bb9ac606d46b440a59faa347a03dc24100f6029484246af89fa357a337c23d0cd718fc2e7424b809204e4825411d8c7e172a03dc07b014b08f482d407b849601ec08e8219008a414431f86410cd6287c4ee908901de349468f815b206a071c0128011004e029435d81911fe234643bd855d1a6a19b4697834b006e002a335c24b1a7e4144824905b011234942c8811d0c7e347469a811f079e347c0139034849709048428d3f20920874320863f025e416c19f8085011208d4198814d052a0424357866f20d201bc83783cb1a6a19ac6aa8d251a3e3f9c2c8824b17a119ae83c866a8d5f105420c90868cdf190419f8331052a416c11a8089008a087431f8d97077e0f3c83f802720b241e403e86890cde1abc6929087211f056c2b3819c9b2f365c69a508d8ef61aba6cbc1090c820cfc198829520b608d40979049043a0154846906f1b2e1644847866b9a3a347c055866aa11f18fc6aa8d1f1fce091c50f466b808a01f4348868708de19ac68f85110d3e3f54079508d80aa011410e908b00fa1a1c33586b91a4a015410e815b0b22071c0f58d14a117024c68a508983623482843c63f1a6a3fec69950858576348a348c04300fa1a440655083812e01f2840c78b0dc541fe0498d551a8234526cbd0511a491f466b48d970fa2417a83ec6410c0617dc097905b058a0ce283dc7870cf941de3298ba4a09f00e403846ad8d5a41163c386b89b1303bc5cf4d818d0a1e1433d4d538b7e26826a7c6410c7e2e842df8b9c8dff1bfc33ac07d0cea1a3a6a6c68900f9352e03e839f0d1235163bd86fc9a8701140238d809a83015c31f904e8fa3052428646cd892e1442339c05920890aee339906920a208e432086cd0fa236240978339057635346a947d19a9e34fc33986cd20d208e4320812f066a0ce415d87d11a8a350c06d8d408fa334740f5833b00a6012c0218d4b023e1f44050825184a2103c69b47d183d618fc048805d0fa2164469a4d4b8c0617bc6a58d69206a0044012828f031a41dc6bb4d4b9a3e180c2f7903500220094147818d20ee352a6a7c6cd0472190409783390576353a366c23920b519ce09786728d231a443bd86888ce708e404c805700960242128c21d1aaa34dc03e85d90d1a094433986cca0f301440298d649aab025c69b4d4f9aaa363c06d8d4e9a97036c6a546a18ed21a8283bcd27036e34aa6a6c0db1a9941d60978090a0e705ec6535071855e0cc2837c11520bd41b683290698c86190431f820f0426016c11a9068a0d7084c834c16103c91be63c286f88ccf102c023812300fa1a1434486670cde1c4c37e842f09ea0e72833c7870d0d4196097864120c708bc830c3410669417e320905d80b2040a82dc641025e0cfc19a5059826a40d282bc12f066941563209046a0a7180c2f7828ea0a3190431f819580b60652827c3e70795413602e83ce8ebb1e243ae504b85620342822c6412089065611a81e0831f063c0098194a09319041589047867e0cc2822c0ad020d410e32080832083021419c503f809608e481ec15f034d40ee025823902be06a281cc0150052063281bc3331472195451a50358c821b8602c81068667194c32d8a3686630ccc04783308cf319e43705021a0421b8a819c611099618f2818c16902d6182a817c0ed021940b63bf86d18f121b42815c613205511e630f839b08f140ae135828ea05318a430682ef0c79409e1268a2aa04b00e40c850238c1a112426584668db71e2c36d50218f161b3a80fc44508b1407606482a48e3f1a9c34cc7810e3d19de33b8698a03712cc6f950198e361cbe3c5872e8e4f1c6c3c58726a02f02e414150158c820c34187827903bd404e14190118d4e1b4e3c086d2a01f188c25780c908f5403611a81dca01708cc0ef500989d616cc1c283fca00f12a4802c44308ad400e0088027071d058e0b1816106214006186831100b6058411a81de9fff13940a8814f025e0d127fec35b07913fee02e835b079d0c463208310875301341d48ff98ae215ec3054ff784da0a327fac16302ca182a7f9c04d07510e9e02683a69fe3017431f83ce9fdf18ec26c4a319fde16dc2d7854d0a5a28c27f7c5b714553fb627384029dc717e4302849c9d833b9c76084751dc53fae098850a9fd304b40a74fe79f9e3f527f2c4e7080d05563208bac82a3055404181509fc716dc3244fe18c7e19045d34fdf8b1a161c312863c9fbb027c7edc34304bd128611885d0879301741e4449b894217ec24d4fd98a4a192228cc5190c913f5e21f80830a193f5669a84db1a793f4e098814f0a3619227e6c05d06aa3f327e8c04d06a60ea27e7c1310a4214327e6c3e307913f2e22784510c1217cc1468fc98316060c0154fc78b6e3f1630085f31f8713bc3244fc1846e07827dfc16703b91d263c487489f7b139c3244fbb8782138a7dcc0b502013ede225844d005506be0b38233035d3ed627a844709b93166212842b18b1) (q (ReplayFast.packedGroup 6 0x1443368641015618fc02d822b03ca006c0f081e7174a2a3409086931a6a34fc20a8d23008a00c256ac65b19c91a4e05180908cff17dc2ff85811a4634fc69980a519be34f2336c0ab0c7e351a077c00b0cda19fa018cd231a6e348468a822500620f5404a80cb970a019a055c5ff0bee18fc32080ab207a347c090811f1b3e366c6bf8d8b1a7e356436685910b0236645af856701de2e72055cb8d207a347c6928d2d0c0617dc1648d710c7e190417f8d931b06356c6d2804502b602ac14f8adb15aa19442e18da3033a1444358846f0e761a4c0654d938c0617dc16482ff1b2525664a6831912b1364e31f86411a4634748278d3e9b0f194459c4acd8c0617dc16486411a46347469680a515992e36692903d1a3e17fc2fb863f0c82348c6968d351a7e0bfc2c88b8d014a1b342c08d931a6535e626d864120b234b26b8cd710442087c6bf4d719af2362a6b0cd611ae2361a84bc51f093d35e61128d7896bf35fc69f85ff0bee18fc2c08d990ace33624ecc1eb13b12b965af8ae49b03012c6c04d9d824236746cf4acd85fe0a7c56647758eea1d5283bc5d919b5337e328856719b9336e31f8ce519be170c66d50718c820bfc3288b90971719846724b838c822e445c584f91705367e09081231b3d419e1a18152a0b30bfc3278b90879701741e55055813e053a282c6510a0936767e78d9c9b432e7c6d08ba6973f19045cf504f853e164456a4fe1809608b4048466b845a19aa6a7c12100a23f825cfcd4f173d412e23785109af7086c1128d7aa07b18fc5ca4fe181560a7c3484ba38c7e19042ec8bab0b862e8a6d0c5c11745364e2b38b9c974b08ac5d2499f8c7e16fc2e08d4f01da267a6c8c0a1012110c638984309b1f07a403d4d8d813202421e7c64100b618fc11b81e500520f3a6c2c2370b9d36062bf83aa8d1f1a3c03e4d7785fe18fc3208d768cdb1dec3364d5f9abe362c1118da0864319441904d7d811e096a6afc2211abd35de2c8864d174d35ce32c8ce08d0b1a1403e4d719ac2086c6c54d6f9ade089c1148d7e9adf36141128da08eeb1e243ba85ea9abb149c21f4b5f8c82357418a831917212b963208ae517aa0c6c5af4d67811e19aa6b0c221042e36426afc2291b1935763208b39062e2b326abc7690dd93546041808f04bd3526005807d20ce19a235fc73b0d7d2a360b08a8c9a8f08ac2e746ef824201443774d0982c2083a680c33d04bd2e9602b863f0c8207ec0f04b958462173a377c31d01e21bbc39d86a2970b360403e4b7d807207f40b0818c969b1a1c03e4b358c8241c2486c05b12192a3631f864100b607e40f14a518ca63412523c2ff038928ce22384f509bd277627a8cee8fa3012c3e849cb80a607124c0c22b03c9243631f8641121904762bc823b0239257604f825e8d071afc39d8682928b19545f2471980ae026c101904e8ceb19d438c490d82ce08cc0f2484b90962a3405d8944909702e405e898090531afc00586718e7619c236fc22d034d1aee0dc86b58daa12263b886b48207040c24486bb0dbe412c4ee8d1f0ce604ac81a906f004a0b4c41483431a5520a668e8643053e34546938d23034e08cc692820f03d6272a081c6bb0c7e2d3c4158b35209627743208d1f0256040c0a48b3b09ee143469e46df8c7e243418d88288d5f04b406844898dbe1abc6a886bb2096277432285ef0c7e19043008d49148e35cc09d884b172a142424484671ae212ec5be484b8c8218fc425895d16fa28cc06b495d8c7e19040a4895c948f1abc6a4863f0c822e347f086bb2096277427e84f7170a2e54519814916fa257605d895c946719142f7860114651abe36f863f0c8221347f086bb0ce61abc081808f026e357c32885cf1ac11abe36f86730c7e19047f086450bde1804523846720ee18fc3208b8d1fc2132c2678b850a121aba523c6410c7e2df433986df1a8e1aec82589dd0bde180c05e8a51051e0bc45d284c1029213646ae47d1845a40f236fc6410c7e21347f086bb2096277436f812b0206052432b8b948dbf1aec31f864115aa0a7c14c884b209627746b48d63068635bc11d8d008d7734b431f86df0c822b5416983310fa204d419c8239045e415435d8d7d1b1e06c46bb47d1867e35a236fc63f21361b7c5768d2d067e18fc36f85ef0c06291c696863f21361b7c5768d09169a0b746ab8d69018204d484b87d09a1318fc3298b4e8dbf190484c86df1a121aec1698d928d771904832812f067208e482c86bb1acd416609790650bde180c82c906f051e00940089069031935f61698d7c9a130cfc69646df8bde180c14886de9a0315e40d647318c0617bc14846df85a61b7a371c7890e611b7e84e861d04d218fc329909f06021b8c372878b0f021b3c36f8281054605ec0cd8d010caa3432680c63f0caa34242c18d00a13f427431f8abb8caa2aea84ec63f213a41268248d10a13b09a4169863f21362f942f786030c820c04371878b0d9e42746c98d69026a0ce41478239045e2af46be8d8f03620a0284ec6450bde18fc30082f1157a0a0c05e8c970c76119a84dc641067642661988d2ca12f18fc59a8b4f0bee180427984f709fa2cec59684cd0939425606e8d188d1b1a3403e4d579aae19cc6b4471d8f121c72849c267050542161338300a0970cec31f8641210a412c7f049dd8c7e19044ee4d6f9aea) (ReplayFast.packedGroup 6 0x35e6193809082cb08142d4860702ca14cc14781929aef0d241ce4d7386ae0e4a15ec2bd0572182a6b8c5330b51359e2aa860a9ab70f640324d5989d6119a6a7c1eb1301351e31d82f699bf0e4c2d98fec99b700a40c94cd98516064a5e8c55d174b18ec2c64b9d8ac6162a5c6c55f0c912e16014839096bf183432444318d0a10c2572c23d0ba12b6e33486ce873f0d241cf47138e2610ba523c55d0725283e396877293b3018c00181c6933f0d4c1c9498180c61a0c0e348cb8b62083a3c5c0a1029d1e2608c86488f0f1e1c324435786b20d5c3054787807208241fd80748f0b1b6c3674781841219223bdc0a108711de62ad8648858f0b1c06946bd8c76162a163c62f05810afe15f85fd058d0c7635e8d570639199e02886668197013c065477786b60ea23b8c053148d1dae1128d4e8ecf011c847476189da3ffa3abc641200103c602880f080cf013c03341c780a6071a079c05101e503d602880f4873f011c1cf4063809e018a1e2c05507890e76023839c8747011c1d143a1808e0e820cec04503390f0e02a83c280cb013c03241c980a607223a5c7810ead1cae3c0872a8e071e0438146978f021a5a3a2c7810e951b0e3c486c28d0b1e1434246f38f0a1d9a375c6f30dd51b6637986d88d971bcc36546b78de61ada355c6f30d551a6e379869a8e5b1d1439647238e8a1c8a387c7450e1d1c163a287048d531d14354475b8ee21d823acc7710eb11c363b8870c8e9b1dc43a646698f1619a23a9c78b0eb51cf63c587528de31bc439e473b8e761daa005c78700151bde3c386f68bd71de42f547738eee17aa334c7730bd5002e334800a8dbf012c36f476989da408a39cc62720651bf602d900a8ddb016c806407980ae01e203ac05700e90a463098290834f012c0d343cd80ba0f322d2c63f0b4906ae02581aa8353012c0d441ad809606b20f2c05b03c9077602d81dc83bf016c0ef41e180b60782366c05b1f7d078e02d81e2861b190418644678c22119a2d4c63f0b51034602480d081af012406b40d980920362039c05700e501c602b807080ef015c03b40d580920352069c04901a51586307856088db184423644698c2211a2232c61108c911ae308846a8b4f18fc2d345ab8c7e16aa2d1c63f0b450a3e309828e8527184c149428d8c260a3231ec60d0c790c3e320830e8617190418546c780b23ee2080c059020103fe02c80fe820b016408243ab809a0eaa35cc3bf0a011ac63098ff68d5f0d6c1d341af809606ba352c5af0c911a7e36a869d8ee21b1a349c3f71fb11a2e0c885b30c911a2602486ae8d0f16dc106467f8a423faa33ec5230c9119ce098851f029d0eb602683ac8ce304c4288466b8c76135a2f7c0a1087514160da8e448a03419401841c5838a347a18fc4f9141d071631f81c50a0218fc076831e8a0318fc3208da0863f26944cf89a2838b338466d85c119b1041e33d87850d39040e6b98bd080fb002c33886b08063040c0188d351a5a0154095905f021241bc3398d271a3a422c68a8d190436010c092802f020e018c33e87870d0e071403e8d3708263f3c69e410783ce07ac7ea8d248207040c116804b006219cc02c86030bee1904095809f020e009436f8fdb0585040e01880590c8204ac0838025020618fc3208980820700c433986030bee0b2407581031a6a34942c8903d1a7d00c668f8d2d063e00c4486811d1a4e34d469f85051f9e140218fc31f0bde34d46bb8d3e8bdf00c44868d24863f19ac018425182be0642018c0311a3d02ae02d8fc0806334b469a8d2300a204840188d7b0d720c7c7e785ef1a7e02ac6938251008a10547e786030bee19046aa8d3700fa1764344877b0dfa19fc04c868b0592347414f8ad7062e2d4a345cfcf1a6e011420a81310d9a34cc0a9834d0ace0e7c28f83b31a7519fe69b86450c86190468a840307aa2dd418b8c668bdf3f3c0908051067634fc2f78d2704a3016c31f86411a46011412881e703c6058484445ef9a7e3f3c69385018c7e19046928d3705fe1644848431f9a6a0c7c35c80311a7e349c34f8d3d082a35ec09086030bee136c3288ae5059204b402885ef013205340a981090a26346428080a90e7a03cc37886a48bdf232c566908b010a01f40a9868b0a261da439c85008a0b349405290711a790c7e69a8031068a1ae434f8d231a7e349c19d8045063e19fc0528d3d0ca21414349812d009a016c32285ef0c0618fc320860101a2035c012848d03c6346423381fd18f60a4405e8aa48a0b0bac5be9088863f10546938d7b02420144566808d011e029469e908b0ca201f434587690dda1ce418f8505052a11bc06b86928d3f1a7c09689d88d3f1ae430185f70d3e0b24349469f8d3e026402b86b9006208fc02480908d3f00c4693869f1a492b3602d86430c7e190483581e08d7300c435c8d270c8208dc31f805b03ca05848448d22951b023c2e749d9959a349235ccd35015702ac6928fcf1af234f234fc2ff0062190c1078641014a276468a466d8d1601f2055c031015507162049082815735ec09080511a4634dc6928d27008a025c20482ff02b601f434387870d3e1ae40e281e703d607a468a8d2100ae00e404c8d1900e202a408480f0806334b401881310c0617dc05582c90cda1a4e6918d1d1a7e029469e829f1b0d19b66b38030815704b4018cd1f1a5a))) (q (q (ReplayFast.packedGroup 6 0xa7c76640e384ca038c41e8df9108d038e13287b50dae1ec433b889f017a038a3dad093050202f40bb87c48f631ec405e8661115113761e084dc8f631b5c33b80e28f4b12ec80f479f904a198441842a58042007c178827d1222207c152879f0f4a02e43ef47a585e21e923cdc4cb0f351e9602c80b90fc21fe407687a5019203743fa84cb1c091e9602c8ddc8f3f008c3cf87b50f361ec4064901b0f491e6e30684492152189c24f864507510a9640f801f05e2008413e860d05962444011805b00b234643f7879f0f461e6c13482830d9e1b6c3da82a50f62112431383a9093d0a9613482a48f6b1ed404384cb099e1ec428587b7019213d46fa47ef919a0bc416588130fbe099c14186d70d521fba40fc2f105961eac74d88130fbe099c14186d70d521e7c3f7c10d01da207a3d5c7ab017602e43f747ab8f3602f43d542a58c46032447182a49d37022401081a7119a1e8c13482cb05e23a6c3cd48cd85e2022401081a7059623343f082651d370a0c36b8677067e038e0718dcd053e3712722c08700fe053a466c0890042069c4888089010e016c02c8339119a238c75d48cd80b2373414f88cd01da3b0a471ceb905fe3aca464c62320391eee22184ad08b10c06428830111c61eec07688c88e4f188c06484ad017611ec393845891c705244714df9888a12ec05e8da588b2248e14188f38db21c923ecc05700b6016474d8f2303d63c92372c05700b60d0c105430180ba003c02d802100b20c040f386e50fb206446b8890b03860cfc79547d98dca0c0402c87d9067e3c9a3ecc05d00b601640bc88f31ae2242c0e18df88dcb1b944194301906609a43ec83010dcb0c6c491430180ae016c18086e50e8a0d0c107820b0b6a16c40b988f32202242a488c0871c8915be2b7860a91c73694471482b90560c6c48848cd919a0c6c40f51018a5a152287fc08900fe096a87ec6130c9143ee3918458a1f310fc20150f78c4e18f287ac23302ce06a2879c22d21d943c601d807482df05b40b7860aa1df014c10b868ca1db057c0d450eb8a3e143a12bc34304ad43a604f9074a1cb139c1f48648a1c70d0c12c50e1813e04c40484f7f845607e476cc16103b93b5e1a1833f1efd37be32d865318692f9e6f18def0caa19645f34def9a26198c5f54de38cb6194c32f8be886bf113c24a835f0c1536a602490e29a9f13a44ecc4c921512606296854c910f00f46b94861930221841b9888693030ddc1b68870800b0bdc09781530c4e1334198863d21c2439431383310c8204bc0a9814d09d2183432482fb099a11bc188811501f61a2419b8239045e08f44c0849f093618142278ee3209a001487341c99dae3b642c88ed4800b04bc0a98521066e08f411c8215029a042400281c91ba63a0406e8dee839307244ec8dc70b22376a4ecc0dd21d507266f185911bed001600290eb01ba36a46f1802f039100166a78dd11b4e371c6ed8dd51b8a0014205809303d6159c1d189d90df53b8e2d585af079126063138153099a1a240a684e90c1a260429484910c1615c41af8ff28d0703746f141c9812607ac03186830391353e6d38dc71b8a024c0ad8d4e9303054c0a684e90c1a192426681090a423b8c21d90dd07e2439c8748da71b8e376c6e98dc51b9e024c0f58033130143a687580dd1b52378c6f08df721d237ba875cdbd1c5a3a2c71d8e8121d3024c01781eb130316444c050e79bca372406e8e48a1cb04bc85e50e3809a126a870c26d05e50f0e26d83c2a1bf07ac0318683139543767fd8ffd21b716bc2d250d9807a00aa86bc53b21ab18b430550d3810a173a868c2550b6e01a410750cf8ac216cc2da807881b304cc05680d8a19b18a4176863c840f081c130c09b00e90966130808504b1432e106820f023204543c08d1f1a4a0bfc69650c9864609cc18550c79eb20a6478250c58a561522861c443094e1162860c4e50c9142fe2728464a17b08d419b50bb86b63fca1cac7450ebd0e361c68015072942e601d83eb06aa0e3a85bc6d905012406303856091f3240432a88f8a16b09b418850b38e3a1d242a385e508ad42c60c38290a15f09b414850ad870a11aa855c44908d142a62248466a14f0e142b050a5a042424a851c5bf0b2d428629985a2a13f13dc270509d80a2015483584450e661a6422c509b846a0cd238ac6f70e29426629b8535005542460a381410121423e0ea85a4a1170754185508984ce0c0a841c16103bd41c602a804f20e141ee02a805320dd41c621483dea0df14b42cc506b888a138a6c6c0571b193f96008818c9e630d4c1d347758eea15aa777c03b00e53bb61e5904d06aa3f9208fceed023e41aa776ceef1dda049c7984eef824a04840948eeea0d7048c0908f18a0cb41ec37d5059a0b238fc1148e4ca0bf14e42d15059843a086c733504f815a1a22822c5b7080940ce0c7819104de0a3a4c0c21f02b62602033c09500660f640334d718b5a35c24ecd07b208a2762806cfd902a1402e2a1860aa00313ac30886489fff015c08d4ff789da19227edc35f06ba182a7eac357071d3f06117809f0682095a7dfc26b05193ee6051825e9c8b007c0684da58cc2245a6d1c52102a5368609d80d09b3716bc2d44d99866a35fc19b4d938462096a6c5c08f029935ee1a0809f1af5361e04f843a9b0704bc0a64d7f84e60c426bdc22f04bd) (ReplayFast.packedGroup 6 0x375c1d98dd48d2f144c34b4d49820e39da410c6d5091206ea34bc821098614543a1869701d1337e30285f9093d2a263098fc2948f16342c585310ac127663688288920f13ac85448cf803a0034523488d8c1e19242d9888c919b156432448bd889213ac85648b38b6e01bc20348218856030c410489b867e054a438c17b1fcd21b60be854e904319744894791809e01543c88db307d639520ccc199104121a60cd8efa86f316f47ad40c3919a022c026804b009218ec31a80c3058a18241bc88658a1a128a429c0491ca2036c6f547fb809a1e3e6e883af1b9d0de6061868106f2233431d808b0a1e1e3c44d87fb017a205616e8ede8f1f195c1d0c66112310de6466863b0116132c28780491cb637d406d8dd88187233406184cb06f220541d0886886f3233406184cb0c7622f41bc842b117620b41d0c0c9119a18ec02489d886f3208454488b28187233431d88bd00920074006890710a60e4c061882110da226c1bc88ce81872334269846f117a18ec061437986e6394414d8dea8187214c2c38563018620540ccc42b1059030e00e800d07260134024804105a606646f38e511ca6030c2058349075e0e843c7886510e21bec1bc800a9513012406489d985a6379a483c8cd0c76012c0248e231bc2036c6e24903803a00342ac839291ff16d432448f7817a1172466c8cd12063a22340c62905da1a02466c9070c6e2332429c58310a623fc215882d033623da4becadb0501214e2c18852921706c47244907922e242c483491d9bca03746e44917922e22cc2618868922f12bc259886c921701340248449093d241e48384bf097621b2483c89b0986219245ec8bd1207022c28648fb811623060408152917b230447d88bc91ff20840cd88d491f701340248e891bea11d473d48bd80922304026849b1179238e314863c919b022c02490f70a1e3a2472d80df1be92306083863b1baa012472b80db1be122f645e8657116522e6368828287df0fbc32448a98c9213b4277838e913f02f484986d70e461eea44cc273059121ce2db819090a720540cd887290a3240414646a3830e0a4a340c04b009209ac162439d8ace390a083c081087d001e04a81230216136c6ad8107000d03ce1a483b1073903c600a801d004600a47db846880c70d541e440078152042c0794003a062069a000c2ff03d6000c0788001000e2142001c6a30d421afc34087710006018a07ac4db01e90c8609482290641214610b90de909f0cfc185484d813204540384849889e0d8e1b1860a908f087c0ce47eb81a60b223d3c7a7017202f44be47a7928202ec54447978fd61e5c05e87a68fd702ec05c87ea908b3b3c76884751d69210602480d3003e024241ec04b0352008404848378c821922419c4490c5e182a418c37308ba1c84392874d0db215342f3828490570dcc412c52d0a8d204e2f085e31b49200e1b785468b9718fc69f823d0b951f7e0bd82850daa1b5c3a687230a92179422c477584e20a4235dc52d0e8e1d4c2c945cd8b7a14bc2c943018b6e01bc10742d5807601e2152c7ef06021aec1528655106d0a963f783010d760a9432a8902854b0c0413480e30fde0b5435d860d011200840d382a500ba015c00f805b0c42066c2c38d710b6a174c2e6821104fa155430584410fbe16f429787748fbf200c3d1c2cd1c4517363f780890b9a038c18082d50d7600840d38911010e008c02d8627075a0ce431a87df10561e8c2de8f548fbf3bf47b18f5d1ebe16f423a88b88f47016418d82ff218e230477484751e511aee41888fb0336161c02b805b0b6a174c1078211101209040b982cd0d763f9a16ac0890042069c3f780e300ba016c2c28d710ba617343d1883111f6245c48382d503363d4c7ab85911eb51e8e0448021034e196c47f88331216202c0cd85bd059a3d6a393c52d0a9242dc3a845d380ae016c2da818704210c06427865b10a20c0433088468603204c071891100ba01640a487d50f46210418084cf107a110c05d80c90e4e3acc75e84db10890c0607187d510821f7c40989110112021c31e8625060221242e9833910a621342e180c91e363c5c14b8f08903f017402b8023001e337c1ff43018112017402d85f90c4a0c023fec0bb0f751fe61b982d31ca11fd60bc854e8fdf038c044808700fe0ce412d83448fd33e2c78c829b1ec11f861a68d488fbf02243ecc021034d1f5626690f68f7b017402d8d7100ae008c00785af0f791f2e39184568f8f13bc20143018ba216aa071c0e30f6e0c023e2d0fb0dad1ef61c984048f6f196c329891c8f6b15243d8c74d0da91e7e13290168e77099414146e589ca2762346c5c50e761a3221ec4c10c650a96044808700ba0ce401840e39222022402e8057001e016c010860d05e2069c1528343067e0524018879f01c61f84372818d0f7a1ec40bc88011ae2200c0e1843d0c9213bc3f487f907823a940f78f68887b1ff403f805b0b661fa421e8809085209247b547b180b61ec2372c33f0686016c37290ca81c70174178833f006205241a1860d0596038c27686490f6a1b943e586610fa91b9600780210dca16d40c947b5801e00840f3818d0f6e1984427805b0f691ede02d88470f6b05dc3d8c7d90f620bfc70747b19e6e3bc414f8f3281c7015c007805b0042016408d8647041e063407188990f8e02f40bb8eb51d8a)) (q (ReplayFast.packedGroup 6 0x118c466401b8686345c680804b001a006c277864907f616dc6d68db10d1606c46d543ef818600bc0ce83ee883f15642c64351818600bc1a8846307df340468b86490ab22e921a8c05f1a020074006838f06a23fbc00e8ff121c90d46481801d001a0e3c20e8fed1fdd002e0058b4c869b272c35f90ee85433a1c1d78e728333012c33a8e2482b3245c045804d0092041e286849a8187089c06e8d391a7600bc07a8227011602040618e6f075e3a0c0838153029a1494290846d1b523a2423b889306da0dcc44183a3116d041e08385251fb211b415040c39a72012c7168d3b005e022c040801d001a030c7418159029e054c19f8e65053e22a402580490c8e240c233819904bb17ec30482c882b3030c69c8d3b011606742948649120642a428840c39a7234ec46a8fd911aa02041f7402f844e00bc06180dd1cb1030e0248de6805f01246f380f502b200bc23784771cb6147c06184d682b3089c07a8853075e37d472b402f9a5234ac01788fb033a1924481855901df133c2c6402f8096388c6fa8e5706a238340ac802f003a00341a680ef071e0e44231855904b90d361138d2b1a520d440ce81490c92240c14986e50f5a02e43f840ef844e0f443c880a701ea022c0408041029e0424277825d07f60fa46d98e55012a01941a680ee87df0fbc21c4351801a00742ae8391119e118c00d887304bb34a401bcd2b0c9100be1138d291a5602040178037006a36cc7288e0d04ba1e1a190c19d0c91097600e800d07f2097217dcfa11f3a16447b842a182921e5c17882a084bb118c1c740f5809a089c72980f504b9002e029815b00150976026825d1cf201246f680a70642352447d804d009237b419f8e61024a012c71383431c86086414f82fb012e0d44348876b009e380408a8db686a3107c21088d8864301340248ded014e097473c82fb011a0524293851f1cee39ec190879306a201340248ded024e10340258e27011a022c10c80970d220a5414f83371cc10c86026825d1cf2149c0248ded0a3e39ec0938e77081a029c17d814909d2012c713808d010213241908e0100a210cc7ee8e43012e1dac3488e61052a0012219c04d0096389c046821906a33f747214321809a39dc084804b1c4e34c4699808d008204546db8649009e00bc04a89031cd2356c7ee867b1c86086434242fb8096013471380491bda022c04080190ce605340a78e7b06860cfc29381271c86398473b8219012e0a7c206876b0d2238043c6879306a203fa12ec04d0092095e06e8dec844b13b485440f5844e01340248ded01ea037473c419d803a00342728d8e81eb01343478e770866089c0248ded014e394c6988d330192031c291851f1cf618ec3248861081a012c0268e27011a020412b80f5043208947218ed704b903d6378804b009a389c0468041003619b46a686a11aae42340ce8e3703ba077c17d859f0b3a39d473e80f5064238041848e608de30234026801b00a6015471b8e750b3e077a12bc08d0102013404b82571c8506760ad821f173a0672003c037000d1a3e219804d009237b429085271cf611cc73c4433809a10cc729466b8c0a11aa219c46f009a245c3358e78867b136426b84eb089211aa113c433010210fc113833c8ceb0ebc715451d9b760ebc6da45039c820ebc7234433844e237c293833c885b01246f5834f875e37c219ec7fb1ba90a86040851c844f0cf4150834f044e01246df84771106020421d88bb084a375219ec00d003a0a8446f8dcb0c760e3c22f822709e6013402484a30c5e0bd411384f3009a012446f801d001a0a841c7845f094617f41c8855d05210a8646f82a1067a149c6ea433d8542041c6ea42a1844e0d3c20b8dcb11be01246df847711360e1415085131fdd0a86281855d1b860a840248dbf024e34641e88041067a10b404a8da707f22232216c67508650cf6216833c8a07013c02a8da707d6374a19ec04b1b8a056415080491b7e049c0208d4d0d1e423437885031d6a06740d8829f1b920cf46e64eb5811a158c2e085d11bb5226e6e58ba511bd0cf619e889a9d67013402486050bf2128a752c7250db20a226fac527020d237e46f801d001a37d427384e5071e375c0268dd10762373a6fac22709e636a448b8dd691bf237c6fa4d17811a00747f8905b0061237e0268d191ba2345c6eb83b111be373a6fac04d1bea374274dc17d0512383e3d8854e91ab020446a4d8f89ce0e3a680c01d001a1844307839291bf020432488d587e210ea450c03303d6032a44dc08d0102097a44ccd8f1a4921fe2d6858c90c316d42c647959fe214023bece7f07ae36ea34bc86110fe0dbc450451d8876145e2d9858c890f183c1d1c5b31f850d463178898844f089c1a7c04d1ba1089e6ec82271c1e030a113c34f1bb21a5c1138e0f098e237a113c46f1a2e34646eb847f090e089c37285170a3a37543fd89030c91089e6e588df020e3754205835107462e743ca822711a90e8e0458081012e419c6e44351809236fc0458081024a226c6e642279b960a840258dc5009236fc68b8d190082089c0048ddb04c615ba1a7cdd91c1e030c48b84d71bad0a860258dc5011a020411282191b9a34046e440099a9a35141d1800906a20d3c34882a10ef9089e2b382271a9a35141d1800906a20d3c34882a1053a1df631986690ef9383e28f85211beb) (ReplayFast.packedGroup 6 0x20be2de8c90903f2a4c32a8a8e8ad30e6c2b4459b8a5e170c2cd478d903e198c332878c903f207c32b865517ad207e5f4866117b1201e0b085608fe30dcc80347db874e16023ebc7d70cb241e2113c22718591f5e4a28be28fa70e6c77047cf8db20a0a168c2d10e750e261c487cd831215823e4c9a7017e32623e1d0490caa194c68647bd8f7a195432d891e8f7b246432989128f731ee432a866314d11ee6560865914c91eb609580908f2f194c32d8ac08f2712e432a865b15851e46677865519d51e3667e865917ad1e1e67c865519e91dc6752845c8ecf059c11981e489732b043298abe894f12dc25c84a718191d9620d80ca8ec7194c55740018436000238bc5b31461006e20b801a8e2b139c40f47118c2220ca387c22f21d11c2609890ea8dff08843b846fd84461d9a219c16908651bee27788b28def08c47ee46cd89ce1ef22eac12d01a50f3e028863f00aa35b47fd8d6b00a635944868d63079e35d42ff85f70ba91b263208105004e18fc82e904d026a00c200ec63f011a012400e904d009641f4018468b84da0c2a09bc5ad2141049e09b812681e715cc079459f826e1b1a1f0c2330d9907ce1f081f30b5a23b42c4868b009e015402985b10fa605f40fa859f0d911bc61aa846a8d8b0144029908887c307cc482858903e60f822edc237012117562b3858111f10f8634585d507a216e402a80530bb624541f087090ea61664297868f8b0623e21f0c5db122a014402a804f07c20f7c34786c511b6246c32c88592052052441787b9021f0994167810f0172404a362c42310ed1a3e34788a706da21da347c4cf10ee108c46d45db8ca6246a2eac055009e16d4476907b0ec6167e38783e106de21da0f9c5890b3e07cc32a890e8b3f16b42d885890b3e1c4436586550d1d167e2c486a103e61a2c83885d50292162434586a10b5a013c02a83e103e641c42ea85db0b620f440a580770b3e1e9c1bb80b90f51176e02a804f0d160f841b381f320e2175432385db08d91a8632a866310bd1a3e02780530fb623d40be81f48b3f015402780531d1e167c74845db83e61a2c02a804f099e176c2d6868f0b621b14212836f07be1c2c3a286a08d8b196c43c46a18a9e05f4350468f8cb623c22edc65b12111756345864700aa013c02988d70b6216b43e488d102fa07d436086c90e5e1c3c1f0836706ee2274235805100aa110427188c283e71a2c0f9805500a6175483d90a30fb616d447a45d58d1607cc3af87450caa1f6c2da88f50b2f14b434741f380aa013c02985d50b2e1d943b186cb0e1e176c0f945d5809e014c2ea85d703e5175602a804f0d921c3c2ea83de8d170154029868b0b5a16d42d9888b111e1f0c36290a311211b1602780530eca1b2c378468b8d16013c02988890b6e16bc3e688ed11d61b14378c24903e51b1602a80530d821d4c85188f48d43196c3eb469784e60b02348c0bd0f751a2e34586910b6216bc3e146918d161a42336c6470cd91a4634b85b70d22222a34bc7cf0d2341ec296875f0e8a1a3e0bd85488d17014402a804f00a605f40fa86c50d821d1439787530a9241ec2f284e3110a16bc4634675899e18f2336c4650bf618f22c4c589100d176e2ed83de8bdb198440345898caa203a29fc22d0359147601280110325145e008802708730e4c483839088670aac0d5442f82be06aa216cee30b49108630482c4800b0cfc002441f84da0c321bdc13d0a190c860ad88468543139423340e181c236fa14ec227185616f461842278b8216fc613421982c206420cec53d005506662bb8ff282b3059c37e4127816a1b82091c5af0a7e0f1c2d140f581ea24940bd892c81eb05dc0bc894081e717e42f885ff0c0a40c411681a8818700ec038408b876a0f64019809508160d2404580f30df6351437b871706f612ec217408b876a0f640198095095a12bc1bd8715085d020625684af005f12d4642401b80a2011c23881230dfe03ca004c0f50012006c0248d1d1a3637cc1d983b11be237ac46a832102b1006e0248009005e03d4025801b1bc237d447d842d068637945e880418362377a00dc527001200bc07a842d0c76107c07a8009085a01240ce8d011a3a192200cc4eb08d5002600d80c3005e108429380f5005e030c00d842100320134024851f001217cc2f684a2801303d400d80c3005e108428f80091ce200361d78e848013089c07a802f0186006c04584210a460064372863b1a2e192400485fd0c5618bc00687970522156c2c4400d8292351a004c0f50036066401780c308420064372863b011a3f742818219001a14740278093001221fc040400981ea006c0cc8127044e029c20b802f0186108400c846f0d220a7428f8eb30c761294026804b00820a842c08567001223f2040c08d0b9d0036040800d00ea16d4104869703623842045c4210a4618ec68b8432803318ec68b84d50c221394293851f00320ebc7388477086622bc1d78081003a003444183c91cd60f5426d851d1bfe045403940198a3e022c00e80191d0a39b423b88af0866220c1e48e7f09b60f5c701851d022a0402219c5170c91108631d84d70116020431d84d9089211ac276814e803700bc0618bd11bea006c046804b1c56385c7ee83ef8362391a1a8c44508ad006e061802f06a20fbc680808b010200740068d1711f6053c00d838f0722)))) (q (q (q (ReplayFast.packedGroup 6 0x1a7e34f82889fdf05f43934fed85a628ea7d9c49112593e2e36886949ee314bc31085bd0ad7066c2b54eb38192188c22384f5146611ee759847a9ea700a42294ef784ca0b3c6fc4edf87820f6a761c4b70f952c6e58d80c918d93aee22384f51d7628ca6d4cfdb0759201e1bb83510f9f229c2a7408d9f16237c04688f11ee21f3c0758f8b1d8623343c38fb11dbe111405e87330d3236a23e7c08d1d863e2c3c68f5311e23ec422288cd017a0b743e78647100e098c14186d70e4636a622c845b097e36a432a8c1c8f9f3e2c3c68d491ea623340468ec311e23ec422282dd017a3bdc742860904c617f413d87cf05061b5c09f872301a211642528f1b8a1a12723e7c5fd04c63da426984590c7a1c9416587ce9dbf3ec478d8edf0caa315a77bc0131ded3ec666a865519a53d4e13682f11ea53ebe13280bd06da248a7cec0bd05053e2e04688f11d86198432b8f0998ce33944678f0918693dc67a4878c9ed7130c2578bfa9ed312fc2568c089ec7130c6014f61897e29ba7afc36107993d7605880d49eb710ac7414f579d663ed27aac44f0c153d4e3ab828c9e9309b4178828e9e8b1cbc26f4d6d84ca35b279bc655141935b60bb8d6c9e6710a42118c009e5700ec08d4f29888e13d48074f2782b23c96157830a8b9b0f042e64f23862242f41864d01817a3402790c5bd19e53c6e62d8edf19a9201e188830d046a201a78cc36d200d1e963998699017a1e9277dcefb0ac13c2622283c1096e0db4211845707b63bf638687209df7191c77bc11b013201d276fc4451f75201e40381df071f004c014838e9d8b183c29890d49b53316c1b68c20983f0e042b04b8d897612fc60f48c1810e3b12253c05700ba01fc87c401780b2005c77a40819b520c2a017c02f094e13140408c74805f00bc5c688c0805f00bc6354b8d895612f460448c1983e12a465746f181a60afa046c4ed011a0e0c1c58b8d0de209b414788dd05220bc40c187571dbe03e44604b8d811a13b430786411dee09b45c6829091f714bc2de8594811b13b404686f104da0a3c23588dd05220bc4225844d11f63f22378c6f11199213e4278aa509ea2a7a427c4f909ee2a52046c4ed08d62374304844b089a2f9c77b8291051e3f240c1808d03be213a77bc6f10f253bd6186830f00b636a2774c05900b60c3a771c07f010e054a76fcda900563b5e07d8e849d9b12d42638c089b5309e413d802a91bb01647ff48dba09a101246bc2f30c791bc637888dd11ae1bc446e86550cae236a46ec7690a111bc63788ec30f0e1e3446e88d71a9210dc6d4866119ca319c61a87690782108c66484f51f6536a63b48c5b19aa2d0465883c1059e30842598cfd18b6308421b84251f3618ec7d848dd8c1e190427686491d86195432b865319a633ec62b83c10ab2352459e88dd11b213b47668cad09fa032479080d701aa023c041802504f636a26adc1c11ab53b3e0bb82809d9b112426584649d8b023c09e90148de313b476183cd06c21bc2761c60f0b6635aa3f5c62904e60c2c186815901f203ec3f54d1ba1920c8c68d4ebd9d7a3b0c1d78e129d873bdc23b8f489d7b3d1423b8ef49d771ccc395900e9d73063c77c4eb586aa0f32759c72b0e653a960758bd085a302e4168490f89ee243a748c62d0a7a182a747c159061539d630285fb1ce93a16188830d046a077a73ac1a30b01391e27e8ca69c6f181c1854e018c56182a3dac7b5051137d6139832d061536ee01e846a9b6f183432082730c52182a403c80703bd36a604881df064e0c2a3e5c37310561f2c3a74d8f8cba33ba6bac0bd08b1201e29b88069adb0b341404d6b8c823f0a6b2c03d0725358e1bb90b297c72f8c39084569ab703ac1874d57813201c26a6c4bf1061248e491845c928b25143a74d4984e64324191862905de05641604d478c520bbc1604d458daa1d348624d3984ca18843344d3184ca0a02694c2730c5a0b123e2c7c50e75346e0ac86969a2f0a2414382cb0bd218f42528459114e1522686c52d0f693406491869099db1c9434d80e8993b183441b4c8d8192309e392869b01c92f8e3a6882486c70d841b14771859a1dc23b1c65d0ec52f5e683865719d92f46139832306192e7601c8072969b0a8c3c2873a94631ec414349458e4611724a0c35b079924b63128580923f18ac2c049179f6e119a489c0272099243e27c8ca0921313ac1c3846a8ebf1d7c3a28824920b2414330865b19092416641865d193123f647e86550ca6326247ecc9b0cb63272478c8f111eb195432b8c8291e3326c3308c8691db139c3c648eb91aa237e46b865511b7194c67d48d791aa33f432d8cfe91ab195c330865d1a251e1e467878691a3195467c48cf8cae198468748cd91762aac32a8aae9177195c3308ac0916f08ac0f248b3802a064a457c4e716bd22a63158498914f1c8c3a7489d8c0a17e424c489b826602b408048938efe1b4438e8283112317a422c488f814210fa424c8492099222e27e888a91132224649488d865e0b0a445c39b1f5d22262e08c8c910716fc2e18c2890ff16fc2e18cf090f3032480d48778b7e170c64748738b7e170c55b4861805609ec42fc4510c150e5629683951055214e222906b2032115a218c09708611cfe28a872f0e7d211e84490211fcd0e561ca8598906720cc5e58655179120ce32c86631935) (ReplayFast.packedGroup 6 0x8ac0f0511d845608c42d2511b84560772099c13301a501ee828807b03d6349288cc16103c5445e136828ea22b2f4419f841f05e9444e6eb80db1be544460e188469fcb00947f2510f86aa00aa886c3cd0a6a0d542b0510b846a079244cc63f032a2262884c591038d441e7f88030a20b0d841e45103858a0b0409c80d2a1f7020c28846ef84421bba87cc23903511bbe17f86ee81ef03dc09680b69ed73dac51c50ef975a0c545aa42c7858e0afa875cf45051d2bc63168d4f0c152b6656c8af0a1d30c5c56245958ea61652872c3531e892f1e5e38e0c9d9b131476641b982ee06e2865c2c520df02c43055025810a020c19a4f6b9a22070c5d64f638c5e217a7a2c26f04e200aa76bc3831819353e13a8d4e891f123c6bcc4830c152f1e5e38e3c9a9f09dc0154d17847606a25b5c4c1098a2ff22f0c5e108ad2bc65b5831b15e12e365c68f63190930363ba829104de00aa601cc5b078233525e3c1b11c45245e2768916976701bc3e34bb18c120b02565c31706322b2a5adc4bb1ed51d7e16e875e95c32d6c18d8ae095b30c6418b8ad893f718a44fd4a2589d22d7a504c5b10c7e19224fdc277058127de18d87e893e32d4c18a8baa8de71bcc3c649eb815e127a4bec63b1f1d212621188488a0f141c06784a29183194c5d5484986da1fae25b8fa68de7183c33d4325864a35e233dc5b10c7e192e2748648865f192c25f832e8c9731dc2598c048b8b192c25f85c48c972f1c2598bb08b8b12b45d9432f895a303a002c08d02920012032c9fb0caa27e2002c0650fd61294002832f17cd01963eb81d70fd600142e2852d00ca18bc4198be70f7205f488087510db202f468b45c5894a43345f344ab980612fc2568c0c882b32642568cc6842b085425e84ab13e1085650184b113dd00160028be683af075c32c865513d5075e51b866313d9001604680050fd6075c81284a5011a13a43208b5f042a182423283f10a5223042884215894a0234274864112fa2d7a0ebc00500ca40940464065a1be1faa002c7eb1a9e437c5f3808d028209b414890cb1e46001434581d7038208540b9811501d63b5c068861307a21fac25284e90c82189c42481910b0e00b401e856307fe148424e844100ca105450484bf13ed105688087470ea6404c7a284bf141a16fc505406582121f5c88087470ea21cbc3a986cb20de404c20a81f103ea175c04980650cf61bcc2e286590c96137c51250df906612fc25690d5981631d632a8c0e980731d42598c02a1970cdc863d0830d1542f670782808fd702340a487eaa167127c6d08498a15b185430b8cc89553185430c8b5291af18c42c647eb97ce42f485987eb0bfa09cc46b47eba17a2aa4863832f811a13a43208b5f0b72432c3f5832f0a2242b404650cb8dca0232863c08d15521b940468aa909d219045af90bd0b7225f64be90ad01f21442862c08501060cda85ecaa9011a133c5f3497d92fa0232856c4e9215942de1a983aca16702340a48aa91a9e09b46a68be69a9f09b4148875701f202346a7861109d2190432485b92166144485650b384da0a3c04684cf05ed42b623683f10a51428e22284431945428611783369fdf09947f7508d8efe18ca83cc65f0cb627aa55ec0bd10252aee55d8abc906302f44185071986a19645dc45698b7a15a2824cc370caa30ca6a4cd4919cd409617987d49e8b27e42df89fa9e6f3cdc5054005828e00141474ef782922f9a75cc2651b49230607c88c09a9319546714cd182920232554c08d02922aa259dd05b14ed11ee27e844708f52aa63eb8aa91066111459d8cd10cb21f2c5dc4cd18f9630d259dc6630caa1f2c5dd4aa9811a0524533ca25146319643318ce4944b2f544c0c65517a525f60a08f2291bf0dbc3fa4435886a024246ac4ed08cd0b5e16f82d71489233e0b09024914f05f451889808ddf02a4377453b8c56182c0cec53b03391e46748802a8f0f00a40c8475f85c6299a046c08d11be023446a4351914e0d421a6c75f2025085e10b834c88f7188c23d40d98f0e1e42046c0d9011a1e4406c808d0f0f195c3308d0481b31e1c27690230f1a3d244678d49011a0364284897d144a32ac5548b3b19a233e40be80c909fa3ae24bec78d1a923d24467852d119a3ec47a2817d1dee111c4be8b4118f3195459e497d84ca0b3c63c897c9def3bdc6584f45945219545134c798c3a188c6584a1b91e6116a3c3ca1b0f0d2b6e7a286ce94371e347a488cf1a9214b450d88f1119a111405e8c790caa289c59e817d0c3a099456d828698f32f8c6104a1b98f2286a23dc0c908f53bde32a8cac919f3bdc824878d1e9235244674a0f82fa4062467c6610cae23344678cc916a63394296862309ea111c1328a0e9def1e346a48f490cc2195c4668c9b16a63bdc6725067828a024282ec37706e62fda82dc265059e34026d2c0bd097e3692747c3771d1d11ee23d84de9d1f0dcc5f94d4d85da0a3a63ccaa11666304463c817d059e02f46a6469784e63a3c34b4be386e612fc5f14ed7804a3b5a790c4fd188121fe43f8f2119f94126306808d09da20dc81085b89f3b09941678f9c8fbf099405e87dea04313bc811501d8e0a1d3a3efc4bb0fbd036606c80d5004a09ec7424a0f941e403a80cc17b137930fe1b98c3ea02f13dc27c8ca2863f13dc18f50138a5a16527ffc17d03ea)) (q (ReplayFast.packedGroup 6 0x46de8db897b01722a128dbc0bb017a24fa1f3c3e7079546d64d380b9157d46ce6f88dd501b6395a8d8c4f5199146be669901719c9449689280e11bce03746e551ad8bf6182416148ff8c1e23fa6bccb451cf103ce30686292052351c161834501e635e409951ab8b6e10ea0afc04b02bd46a62da85609a030994680413d827a143a8d3c5b103aa16a28d2c185052145a62d785b70119444e3208ff6976716dc5d945958b7a14bc2ca40e1a226037c0704685881a04a43425075847a41d2891c3eb1d6944262d7905e82bf057c5b550d98aee0eaa66cc03d0aba33645b54fe388763a647f1509787c610ea842c22b04bd40c681881a8873f102c1d7839ea0df14cc2b04d5d8142357274cc43b09ce10fa749c5b1042535de0518d769ceb009c7f94dc784ea39d47484d77846202425f5c22322112f761d78d76974305bc0f24b9b885a45a21e2c40906960f12384c4850e1110c62ec8430971b02bc8374b6b86ae436209dc13b01a52d8e85290848aeb425c251456f8aea15ba5b0c5b5148d2d1673783af1d052bae5c68ae9898e2daa573c99d19162e6c38f8cd695a72bac5d0831516912b465a28bdd062a2e6a4f0c9e115d20c6c5b149e186320c5c568448b95d60c6418b8ad28903122c240860a93a327844e089d1063627b24f0d123139e0c544f04ad995b22faa4dacae706362d82341c6831b8d24a649481ed03d23a62494ce9303d63bca492c9b5125202f449249b5817202ec4da4a7d817a29f23f4d0f521e6084214cc2cb05321fa28d1c311026a0c2a4bfc5250ef5250e4bf80bd1285468605e80bb1295467e18b8319159d43a605980fe97970c648744b8196462e0418a8bca97132e245988315179d2ed65da8bbb0cca30825dac6590cae2ed2201c5a10805467600980290725466e2248e00a33313b446e42e78b660b9a8cbc445017611623f1c4e521f90b9e275838508090b8617082e70fc54656007802103253f0e0f681eb1d911b062db8fc28b2b07c40e185950d81464e02b805b041e015c007805b004216d40c9820a8fc3021c03f815309d22372208c4110fc135fe02d80591afd42d635a8fe69b5f36bc85a8dab03d236c285ac1eb03da382a70fce1f0b2238ba704c05b00b242d26d7cdaf1c1207bc718519190420a128c7c029004e09f2335c4eb070a19ac853518d80b601746b847cd8b6a0e2c3e6518b8422462604d8072a30f14dc0c090a6a30b197432d8b3ca307183c306858c954f194c56049b9954e05e44dc4cdb807a336c1c9518182f605dc511517f8bce0a028bec3e7190b027421d4c7783aa432237cc65518ed1bd637c86f487e70fcc7774985933202fc6424949930a02f44a4517b8c5a0b22181c26703860c0a8bcc5b10a7216928bbc4eb227915ae310856aa2eb04ac82a41b98d6a06e28b9c73d0d9d3fde3088ff6a2e305ec166872784ca1c9a8b7c58122d60adc305516d847240fc0d38169051945ae11c8002a2d30d848264b8580262e128b3c4eb070a1192437c86f005509a60cd8269054543c6307878907f616d487840438086011c6f6516589d204028b1c647041d276e4ed817b135d458688383550061137622384dc9b2313b42354bb180b608dc6c84b658bf62ec2575cbe116ca0c6c575515f8472069a8aec23703c9456e275846c948b028429449c9a2b629140bb89c8a2b705ec0bc89ac8fb31f64048515980460e428abc6530cb626a2816c16f03b912c6258861705be18cc8168ecea2ab05bc37651538d92347a8a8c0830875453e0c78dc2a29700448a5514d8276035a8a5c027072125c62d88a2492d725c44b684f712d508ce0b38233034d45260d6808f01ad04ce0568132a28f0c740c750c38b5a430a8a2c23b0359450e09c80d6917302f445c5141817e1cea89fc6090bfa12727c8c6131f2144f631f85af16bd35361358d4c939713ac203431d85d640aa17ec2eb1f7d057617e815d063a272a89dc03d1d4d405618685f5061e016c6b585af0b6e405289cc1d9039a023289bc5b704b144d635f8706a0c304bc8305133a06206aa15ac433075a36a401482b503553cbe02d823301213cb62d08d849dd73cb477584771e5d430e29985a4a11f1c743804f07a12623cc86148d98a72423a1d0c8d90742195c46c429985320a5c78351318c0e17e416248e784ce19a246cc8d90caa239a847c5b1211d0e262db8388a14f16cc853440184f20c2a0b2c1f902c90ffe200864707fd44be12a8253012144b63a4854e89bf03b426f512b82e607041055129817e424a893c271051d40be817901121251c7e22280bb08b21c7c8175125a2263962890c2130422094c0f2510f8b4a0f842c050efa23a096a202c05700ba10127b1c0cd1b333fcc24f486f9a9e3d8a00bc05900b6021c0448d99002d0b6e42d82db101500060498000898b1314263886e9daf0e2c76b50eb879a00c286bc12b0dc12fae8778bea9deb00ac07d8ef49f47113c1b24f558c5e3d523afc2e90ebd3e4e0c590ea9f2309ac86b41f1838607c203dcd2700f634527c4c6410c953db61c1844b08d5217e315885e9e73016402d83109e6b44847d14ea39ece3cd40f78ea29d573e247c886511f253a9e02e910e9d3f3a7c7b68eab03da3d0274fce9f03d207bc7534e9f9d3e07ac79c512386320c5c4df48999a4e00c444c8d20a2433ea43288faaa23f) (ReplayFast.packedGroup 6 0x363a4dcd1811371266e4ca898b09fa266a54bc5911ef11eb602c87ac909f213c54b8aa08d97139422941f18d9607c237ac2bb00610e7e0f48e9c86fb194c619434987b200cc1d78349073e1bd41be51d5810e382419a50e9946e09145f443c58b220f1230bc62f093e337c300860910dd185630b8614a1c3139423650659f6e11aa7c2c31b16d13d561a48d4a90df3d544374d0788ea11cc7c24d039a0e19546814d4b808e10646a54b758cb62dd2786c65318cf196c6334bdd8c0a4382557c643121a083a4b0cf7708ea3c324acc1310a5115062668528843f0fe477741c782b6087c0e341d38b6215040e985a481b7393c06d8dcc91970754465487f90fe33d2033cbdd20ca019a2edc05b0bb504d609a830721d1253e041843e8a9725644a789608a5714ac0bd854a952f2abc27e8a969c8f391c67751d389ee13d4607501982f240628e8c65512a9473e4d58655134d332e66384318caa332a207c40f08613f0e7e18da6a39b46cc147827120561a228e4c0a3087d1ad635a81bea00f075486143b78952401c84783b69ec314542c04a8785ba472225dc4bb1ec22a1a25dc4c3097629b28e5c66120b9472605c90931f173e2c8acc4c301d11dae5e58b728197003c8ac4095812a032a204c4090ed5471e02b820a930f46844c380b9152502de06680b6a2533fcc66f4a45825a2912662c0ed2252404466251c38b8e417a8cdc65514c945fe0bd873ea1973ff4882849e92cb46b411c842092b325644a7d0cb12ca0c6c4a740cb87aa032a526c0b901762932872c449217d2a465188bd4819710240654a45948a05324a4c949017602e454850e1816e0672865c317062a255a4b1c60712c542f6156849ea0df12fc25d8bf2a0d3024c065506185c60b74530505d85c60b74532495f96fe257c05f8a5295a30aa4198497f8db225fa479c8f3050d27864f08ad0a06317f42fa86030c122e82082c0b30209185630c861516613136215842518993c2e4728f0a801713b400547e185e21f8280ec6112335368e0988da2800b15140024001824200021e2c3d307893aee2728ebaa01f18fc1dd4bdd88162f72467c1fd119d01ee834807a92e318fc4b84f2f845e4182025c04b1e5d005e011801687e702741f94bfb84ee432a507c6250fb5226613f8a0e85c3190444c4017801e005a16dc2e105b5141e317850689572fec2554e9184ea3a42734c35306ba11aa603cc07182a13e46084d7981323bba346c22d21c1194601d835507d60e42210c5fb084104a609486510d192d166bc8b4507660ec47364d799af239a41da8e769f23139426785289ed308e40d64f0b811a16dc6b542698c4209a2778c69d03ed167e2cf849e9d7f068c0b84ebb899e119a74bc4cf01a602c41504e018b6e3fda6c5c0c9095a3afa688c5b7106d33fe30890c099f3291421d8528998b02fc0864c6b99ca03b44d44c5b82ee05e455841e58a7214f40f24c378b52168c11b85d097f7131c25a84c117f52d6e5ad8f6917fa12cc635492989d61192385c70b12523a5a601c5311c012ed604f81529717463c7ed4a8b8336032415340e581920392519c1ad04720c2a4bfc267050d258e16182c5047240c24a1c5590b0d23ee304844b089a3f2414844df89fa137a472c5af1ad520562d6906e90070e5c24f479182fa1d24368917f0a911dce82e8c0106de30f23a1c63111d51d0605c80bd12c51cfe13390bc8e5b15e48a2404d809a4392394ce6d07aa39aa385c05f12523bc40f78f0a8b27017c0f58ea28a8f0b8c1698adc8a2b3f6c1d344ff810a362a27dc943017602e454544dd813201da23ed04d07fd109e2df901288270c5418d8bba8787104c1e1441180aa10421edc1c311f50eee2d88b5e86e309ac7c8879084c742640c391a8801713ac8e387430016098c1b883c119ce132c652437189d6471c005826309ca0dc467f8c3708460f2c4bf8e7e86e3002c27284cb19621984664426398d2132c625400ba38e470c27584e5094a11bc284800b189e31a462d84f504c62c5475d80c901da03945bb8a8306d318ec88b42639a9a2a0c05c815105de2052005c4e508de14243a191c3001630541e088eb088e308427a8fb50e662ed4395900f160635341778a7701722052005c7432386139425283db0016098a072c0b9059e03947c5873a84c72e2c66a40c585ba2a92005c3c1088e137427a84ff09f633cc297839b0c3e002c27180eb01da2e648e58b41019211f4394872d0eba16640e0831104c61dca005c61f073614bc47488e50e661cd4381872b0e961d6c23e85930b32031411183b9077615b41b48371084e002a26ec44709ba1ccc371872b0e8211e467984230a290f6e3a184eb09ca11bc25284d70b06151c6018cef06de1c2c8e483da8e1714b438587451005151e211873f19ae14b41b783bd203a151a39fc3c109ea1cfc7da4743a38e470c27584e5094a33e46318ce11a22132c6188cc5084613d422385150e821d0c371872b1466403c07580ed169e2e9c8e5cbd102a11ed60bd87b4a393109467e51c78c62139447551c5830e24028e1c4e5133619844d449018c8e3b5c480829095c72b2c5714123805207740f18237024547060128011032146fe2d881d5042125f64be8fa6911b09cc44651bd889231ea8ddc5b7042546e60ac917a9307260c05d80bd128d260e4c180b9151d))) (q (q (ReplayFast.packedGroup 6 0x70c7195249874a136485949e584922792923c4d9245d38de8f088a51c6d29ee537842514f549168ee919907063e4a45bc211116e084a921d03f04661a2a912c6fb1d4e2eca816c293205a47728e2d031041946960bd81791361268e05d89a2a2ab10ac4fe51298bfa48ba887c0bb017a24ea878c4ff1b1924a622089288eeb035406b80af01ed098e3ba82632352181c8d249098c1224227bcc531225130ce277910e97af30cc5eb4ed79dae09868cc82609b474664912479f859e1e7a1f7c4ed07dd21860508da2860b0c147bc40f385de03ca208c64110c1103e023841085bf0b7c3da43718c260dc210ec21d081d164e120859297370d845cd5051813243c2110d05122a90576110815c91f7463447d461f8ba64712131c5d304c5020677480808ad3187c2b44f939f260a4a920d12701a93b5e8cc8ed6a47317ec7b04c3986e60dbc58280c918713eae315860724723d127c0cfa71f0217647d5523f8c0e17f42e78580a47b0dcc582523b80da00fa8eac08923a948e61d28580a4631b1c7915227804e0e94918490992123d12638c0c918e1293e18d8a4e8d03060c91642618d0236440c592268407080c130523789822c824f5c9eb0c1548d6664844719c9391e25a84c118e52b4e1328ad6921f243c723448b89162b4a919c4c119153e36358826d1f1904d609a828e96ef2f1418a8b76a463113c859522f8c1209c4859441b9e8a0a3a094c41b025148b61378290a41b4834106522b817e248a914c099041d489e0c18fb6a44b13b47b683ef08ce11347e450c78b6e4002193c08f064e431a911c36d18b9488632c8bdaa43f197c5b45219a1ea486290ec0b10585485e1c19216a43718c447e4f7383863dca416c5b5105948660d4822d0419485e298838b15e14856318875ea42748140185211a1ea345c2d2520f810a01ca7b1c62f1ec548365ce820ea25314d4894520b81a60b0a904c029002a0642900c4490945391e7238ccca28f451c17e51b984d60bac16142c5a4020b12287c0830a1d226e139832317a2432444d91b8a40f1844305864508cd4816280807a95e318447db8af0a40704cc20f520184d60ac414751ff8c0a119a8f3c27323ce0c328f9c20d23e6083a607c4c7181d185e066861695b72b6c8494a518cb629428fec133059147ee5fd9102a3f3353c305453b889e14ea6bbcd7717d947de0358390a3db111450d9092a08304bc820814ea1cb132487241f182f207c2824cc0709ee13f46044bcb8cae30723bed1ed00de1df25abc4e723c92b766f790488ed7171c04844138ed62b743b5841316ad1dae3b5831517962c0a8fad08d20bd47ce01c8192a0cb05bc0f14f9b91360b227c7c03d1f6d3e36832875681cb12bc0724eb381da3aca758d093088e2b6e0768ada9d5f3edc2334ead88d61ef4226844b1b7306140bf802a96d7452c5b54a71825a035a3bec4ed08ce11348f843d782ee05e453843d387ae1df41ea83d31d591df67c683d91d5d1ca6394877d07a60f646dc43d79d623e6c1eb8f8ea3e3435c08d51ed89da119c236844d0896435c8f651ef84be082a8f6cf2b072147ae145902ca3d3463c28a4f618c0a18247b05065820247048574077813601da78fc0c91e3d002600490648bb700242ed47ad80121eb230bc0090c2d2f760048bdc90df0024437468d80121a3247dc00911f5471600491c484c70024131419d8012067229dc0090a752406004890086e300241b84b6b80122daa66cc00919b144ee004913aa0eb002483a50678012419a578c00915e14266004909890c300244304bb180122ec2040c00901011f6600487d8a25f00248974ef580123bd2753c0091d4d3e4e0048f92864b002419249178012245a7a2c0091e893b5e0048ed6886b002421a4c0d801230326a7c0091a9d1c3e004870e9b1b00246c65091801242427e4c0091f913f2e0048fca81230024048402b801200aa7dbc0091f6d1d563ae8754a3cf04cc16151e58b6e43f2887cd1111ca0012846c6af0b01421615891429f3f19846044d639ac642326bac5b716bd23ce22280bd11e635d27acc539221d3d4e277913c83e307c48804e378b6e01bc10841f183e21d426dac0af049535de7998bfc971b00947a9490383aa38dc8d348cb871611aa16ac07905aa00e440a48ab88ee019a2d3c0090b62232c0ea91a70b4e181c8d18d76914b027c842487581463f82434cb8d01a5215e29c85b10b560f8449647298e5236d241ac42b236515a62978568905b061c10948058b66139c87e47fb9f2a3d642b38f9e8f7b47941484681852218246c843ef8522182423343a19b9637f46d98e511caa001c72d40499c560fbc70b401da3ce0a42004c3a110ea00241658857003a012443487bd105a40a434084cf100a229405e85270a4646cc5af89030ff520b6416883490d30b4c00441f780c207da406c0c910d120164028655101922964528655115521f631e85fb1d750026004887590ea195443e51e78c120a82020c0411bc14796304846aa3c716d47fb51e180de46ea8efc5b514493c4623b8f10a3bb364448cc609051d215e42b865910ae198c48c482d8caa20b28edc1b51c154766312863c90bb1394294485790ba195442b51d78cba3072816c03d206516a62d185a9046e40b27bcc23520613a7679d863b1e81363e276846c8f0b1e141534c338ca6) (ReplayFast.packedGroup 6 0x7225cac31d207d08b60f880df172a1c6416586250c7a134c2c1809f0a4e148c82990fd040a096c14785b9045a181c8f5908d07fd201e6028c2517f2201c60a4dad9346325632a866118411aee35d9100938b38941d78e268a0b141472685911c61072663a8c8d138a32540da8505039237ec0038e4a9aa70e348f283f922c5251681f90330fde005483a8a0e81bf07c416586130b0e15740c3855b0316251438c8341013e364c12d808f029e0eac67690cd0c7a49042fb8fd901bd33b629385230c923bb401849458596445c3098345128a450c657863d0bee17248208fd90756037e5a2829d1d16037c6fb4caf89a6052c291807100f6192264cce3b1d1616447404c959b5a06d46d8429d853a496a646ce1f1c5131d671a8e730b2239aa62ccdab036636b261cc03d05252f8e8208344938b3a1c73f85911c711fc61758e0901c51ef6272855b08d6180487e42fb83e20bec4e2858d0fe22b9c5f186af0f7a303619f803097c71ef45d0cd371a5e0ebc69947bd89ca43f42ad87bc967f19546344ae787060e2c2ae896a938b1fc42728d2b21fa16342ad82929213394c8c38e5686ff0dfc48447f18fe2130c2598cae92d70bac60690af01c51fc64b582eb09ae1fc42c682e7086e3164741496b89ae39624a6c5b3200120ae21b8b448fe3331c5a880c914e2406a17dc2f10fe22534415894d1346220c17d8f9e9107434c546814e85f7253417888831a56189488b8613138a0d147f5809f029e023c096869b23722c747b0892d17421abc17d9049180e25ac6108b031d662dca441c2f10b92220c14e8f9f05e22b9c1a28feb013e0eac7d0814f1f3204b423b8f1695cf25145734883983a30d4605888319292b9e17892411e2e3fac7d083ab08ee3e624d1d099183920366148b01101a302a4a6c2f1099e36544d1482b85e23964178861315ce25343128d2b167e27141a2809f2392053c546812d0d3646e458e8f61125a3cc400c882a967f0bc44a686251a56445c30989c5068a3fac04f91c9029e021c0478a8d025a1a6c12d91b9163a3d844968ba10d5e3cc417d80191d5a473400584fd18992c763e88292963719845a0494d85e22c6c1a2809f029e023c4a6825a96370bc488b8b0d928a4102573c2f11fd6266472d49c585e2445c18e90409333405c8d7432785e2451c82086b1064e3e324a6c2630b0d251617882fd04d618a419490ed058920ae8e68425085631023aac42508562c2234dc607051d07c60f884a5211e12aa218c5bf10ee170c2548cbc83e326640f88add133207c426a869b0eaa0bac4a2843110f220aa4a2c14301ad20ae32a8b548eab1a6c4cc81f109aa163434086a3222e078c7b786551ed51a6e4cc81f109aa269c6638c9901761ff4392869b10560bac3aa482b9932269c05d8edc8eab2d4406480e683e307c44a28c75063a25140f8875505e20c74920925c8eab195458141f185e2445c0f846f98a4643f20f8c94503e21be42c187550caa32e441589928eab110c5f1865515cd1be64a281f105e20c7492085c90b0e1a0435181ab222e078c69588050df22c3458e46f98df203244e2894d124e354c7b946f9a4c6354c78b41f185e20c7492086f90b0634ac3aa8b57051e09b40f84755871a379c58d8c391ca107c6920875516f231b4501824903e11d566f380c90caa2c8a37cc587167e1a8c88b86f901921d5259fc5c9191a20bc78b4b1d92a626945834b0d961a388c0cd898e961b2694711819b188927163fe87210eb215a44d28b0c905702ec4154755963a2b244e285690eaa0f6a4a2c31d128a25bc5808c0b167e30024a2c31d24be33b44c880bb128a20ac65b494585e21a0435191171432078c9258b8690570dcc4a2882a99db0c74178924119da49744aa4ced863a33b492fcc7305e24904590925d8192379a646c5c910ee3c5a4ccc99924b92cfe3fe80bb19192666178925f16b6241493082f105d619844cc8b3f24c71ff405d8c26a4c31984657525f96b6269c6638c9919db02ec67687fca4bb23ac2698b1ea4b7220c61a4b3f81922cfa6a9c5bd1aa546c601e899ea35f32b467e84fd235d405e80b91b1235d461e1d78e50a133195c61a50098cae34121bccc531612066c1bc4cf7943e45ba661c05700ba0ffa64ac4f91fd63e823f8c4a5163d1f3e1b987cf0fe1306e60d8661185930be3eb9009213230bc25f84b30986325466186e519ed4266252908f85e22c7a804c7d70e3e1f0a618c2630b191c7e618871e98e3156c2c3471f8e3e33d432b8d0e98631c7c468c66111a11c7e178871f163f18f42fe828e844f089c61849a385e218f431285fb09ca42fc4a190fc8e3f0bc43ea84cf063a1c7c5a58c931982268c22180c9184e116238fc2f10faa133c18e92410e3e2c7c6388de6934b1094804471f85e20a3c1368655134a2e9c38f8ce0a0130db405d83bd211e11721dbc36d07360eda46dd0991a9e1c42173c66b05ce0e1427585b31eda236c01c8009230e01c404e904d2011496605f8288a4af15843028468a4ab179422d525380b6015c1084c1f830e16dc14892530c0e307a929c1870ba60a4460686070711494629785c30ad538ce7b687bd0716303230fce551cba164471942638c3e174c0c3826321623db41c58f44921324241474bbb977219545dd4d3182f634c2927c531203949361228a18a497)) (q (ReplayFast.packedGroup 6 0x37c17d80ef01be0c7414c837f0b0e14cc47d863f0b5a2d7c27283ab22ee10dc34092410c26129431a860b222e04140f58feb07da4734484880d0abe10a44b68c0916de30444fa824901da3baa2afcaf517e62db44b38bef1d662fc21f6c437058a46cc1f6855f08520b4c580455f85a62bea1f6c2d315e90dfe340853923b2160c88b84cf2412283c820834506cb027c6c9429981be0c7492080ef0c7e184c2d88187218216342c391770a72189488b868123ea15dc28484370532242414ec1351cb50a6621b829d1346473482081350a120fb414c842915f50a76284829d060a0a6c00689990eaa46ca077c0ef05250d3e3098b1d22d60d1214ec34f1bd503be06f80ef053a0d9401e84e5063a0a3c28186031e8a0dfc87e83830b71140e70487ee86e340ec879834486cb037c14e84e512310a7614e8292869f0d3c6f64359807a0e4214ec359053a162a1accb1f01be03bc309835903160d94231855f070620dc18e87ef08350d961ac829d01be03bc26b83ab111e0d92152ce0905490d960c581830ab6155488b8365161a0d121b2c71921fe106c7db836513960f2a1acc29d0b0d0c9e4a28b02853b0a74193855d10590c9e14e82fb01bd0a7607784d70b060a741938344858b0c140da85031c850a760f880ef852603bc0c38586844f0a7411340ef81be03bc162818502fe017420d83551f6e42fc2678c30858b03bc16280df02fe061402e841b06aa0d641a2812f0c8e242a162c25302fe1abc18e828f0dbe48fa077c18701be0b14077882c858b061c41682c50cda21342db80df0c8606140c3914b02fe032c7db83710d020e441a9869b09ae220c496484d81be184c4269053218119b6162818701be22ac3238345025e242c4e2866d0b19271607780de92332464235490b829e01fc75648ab858a05fc06f8613115613948608345106e18048368099221642fc906852707f922ae162884d82fe0d62416d1d90b190d661a28c07025e3634107911722150bee48c8468858b08140c380df0b1a189431e82c508c60d6414742c58e32037c1028255030e1634312863d099e10fc1ff88d704a605fc284831d034e49042808b5f222e220c00583410e5246cc1f682fb105a3a3414c82c50b7e2c42416c999189a10ac79042fb85f630ba3c5ce6f1b7a0f6474145a59c4e0ec471243ed95ea2fe45b689f717f22fc427e8bee839338ac1da8e2481bf0fb425584d50392037c2c6858b0b5a20543c58293215e0d0c14885fd0b4a3d642bc871e8b4b307c6bc882c87db0724178829287cb24b48b786df06890d262e885a48393072406f863f0c260f942a28187031615742ad83ed05e2162c26a84ab0ac61e2c88a812b109a187c7378e831cf20d246de478b8d5e15dc09b456fa10a480a1f6d11703910f960e48f490b190036738800d1cf50d8691e8b0a83d7027c87741c981be18fc3c581c90b1a162c0c181870aba156c26a88ab051612ac87e81eb03ba02148e18e990d5e37da0f5c55d231a18fc3098d7121860d84357856f1f9202c4338910507da0f940f548ab839235321b0c63f1ae2430c1b0856e83931e2c06f861305e20d1409781c9205218f42fc862506723f7c57282350ab616920e4c78b05e20d1430981c9030e062c2ad8cae83931e2c178834501be161c26985230296403c0e4478b81be0d0c04f8f7f0f1616342c38625138a22ac31e478b830e1e2a455c341013e18fc30984d30c6a148c8dc8649201e1f442d68d930b0e14e449686af0b551e2e6c990c28e3f38b44858e1883d73a0c7248e6f1be636f471d8e7903d63a2230fcfd90f15141623e84f086b3180c5af42c38aba1e1a14bc297036a187a14bc5051ece2a5c7be41eb83d622aa116c29b052e37a206fc0df0f86423c26a82f105260b0c26a82f109a6184c116818b0ab60d641a2871919d90d663098341195d08b626a82f1058618d418e868109a60a3c2c3860704de064400a822d068a052c6c98a0e845b181c301860909aa184c50f822c8587061426a82f10d4618d42c382c30d022c3c38f839323620d6450f8580961f135417884d30c260d14291820520a6192238fc4d505e2129406f871f0d4618d42c382c309a6184c2918527051e180c5ab878107960b4c162c729161d0b0e4e2826b058a2e541614d7d82f238423c3c7870725354e20383ca8d031f4481f83448af746a42da8db10c91037e2bd90af01be18c42558d5311ae135469d8d7d100a15ec2c585310d02387c0f18631095613541a184dd1d3e0cca70fd1a90b6a35e48904dfba00a28626d8d12100760fe410f91891faa02148e2457b9aa6037c46b86310b1614c434084d5095634ec309828b0aba156c0c38d7d067e3f640a18db1083e1b1c305857b1bef2d1456e4db18c6212ac26a81e31bde2d143578577193135f63a180de980f02146034d5381be18c46a6c4d5138a4492603c08f029d27168159240858b09ac31682c104d618b416241f1813e35f40a740df81be07c416584d5063a490489240df81be07c41658292928b19545804305938a38aa116d16b141d04d68248c0723a6308206fc1f10596037c31285830c7a134c11683450296050c0e48135047a445c6a683388393451c147860704da251209ac1f10596037c312822d068a2e5431e84d30a3e148c29385830c260a3c09a8603060a2d5c3c08d530796) (ReplayFast.packedGroup 6 0x8c06f876911d5094e000828f09b20d3c3e881730002037c303826d04de064490491c923d600e41b285d307fe094c56e90f7094a12142468199068210a440386570af5094e1a791c923d609bc0c8803907fe1f443038365072e05cc00080df0b1a43dc252848d07b20ee438087490a9e094c33084a68ba713643e8860704da0d949048f7f033243722bdcc2115f60b4c75545058b7e1aea214c5050aea0ddc60b8c23085246ca2bacb6d15ea2fe418d82d301b63c52282cd77236513c67478bfc894f402467544818a9e1d3c38283b887b30dec1ec8661244632221eccc7d06da31421bdc773106a08c21b2c0230b1a161c49681451b250d3e011800120590a96675837319050a6e7b28f1d053625f2129c3ff0e523142118c36f06e630ea011c31d0046000406f87d509b2120426c80230002037c3ea850304620d140a5828f0d0241d412987d50b1908c62818001051e136401180df0fa21f5404f825b04621634129c18b1f56162a085c7d50b15008e00090530045013632286430c7e00c48b08d5280470c7400080df009a1ce412986a3004630e4161829280470004026825301be1a8c01182a51f96042c2d986270c2621442aa83650c15094e2c3802380020a3c085804d00020dec011818509b105965b78acf17261fe45bd402381be189c304834f06f616dc2c1873902ca008c1c9833882cb09b47a28fab02ca287c2e782530689059614983c702ca2f8a1bdc28f06cb09b40f88be28673015c19c84a6809b0c74026433980ba01fc74c83fe852f0a5c646404d8b16042c026833906f6000406f83a505260a3c13884f08673016c02b8e090fde458c19c404d86f60d94085800123920f64149828f0e3209c402683ff06b613c67e4858c87b3003c02b805d1c121fbc1ff85d3133d0dee2c5836500020a3c06f862b248d0ce670483390fdd0d9608580df117a163219cc5b7094d042e18e800101be0dec39c833909b215ec06f90f70e7210dc309858302160e942bb838d04da41041a287191efe07c48bc82050a0a2d7a1b0c43706c2379c7278e23053e0d921b0c57505a631641b08e25036638421b2ce511b66395c1b0c3d906c10ce61bd800109b20d941a28c07025e445c19c436581be1ce41b2820509e10d9606f873906ca15ee2c3855b09e313c45af43658d02189c147860706ca160226cc00105250dee2c5837b0002037c3158293051e1824138826f09b115d670b81b31c550dee2c5800106f62c74147829301be1634131818b21fe0d947d5437b8b160004147829306f609c413786090bfa1362162c2c51211136600080df09b242cc2c683a50d46062c281802a86f7000414984810a06162c000828f04e20a4c06f858d1f920d14344837a8903061c2c6404d98720132003c0071bad07260e48e2c87430e848e64225a24e0342000c001029215d4240800105e2037c11284d9117a2e92112c22515d634ea2bac4810c7e0f2c606448189020004243875489030d0c00086130eaa12042ba85590c9515d624087550aba037c17880010eaa3b5c26c82eb09020a448018689227e04fc2864481800205243aa87f105e2037c309848105161cc2240c7550002098417884d90fe20bac06f8613102a42bc148858b0c1217f4138826f16c248bc832857f074a0664015803f067e08fc09f8d8c80030d0c000433d9ff6244c859410b8ae21202004c03d0f0d0006000857b05e20bac06f87550aba1e3c300863f0bee0cfc0188ffb0012009c88340098d1242cc2ba833c800315ec004814b173a0cfc3aa81870f1e190431f86c91a3e349c68c8d2d1a2a446408580011a491e3e2bd87550306062c06f828b0fe20bc4309878f0b150dfe1bf8e5e8f1f14c437c47318316060c2aa8730801315ec14587f105e2037c30987550316060c2aa800909b22bac69d8730801315ec3aa818b0aba15540c1828b0fe20bc406f80090c8a40742c547318b161be642f853b0055105e0318c36881b105c2068e768d371e3c6ea457b8d361d542bd8731100915ee3aa869b0fe20bc417580df0c2620b4264922d0b1618ac2988291215e182430182710df215ec0f1833f0296050c3448575110715dc2bf880c909b370c0d88dc48df316b437c482d8eaa1a6c3f882f105d6037c2c5862b245a0a44857860304e248bc2bb857f074a0cfc0a581430d12024489f823f0a360f2447f813703c5203611f80908fc7009c1c9469b85e21fc434d84d90eaa1ef64808e328eab0bc42c6437b8bfa0e941bd92008d370a4413782f105d61a6c57582fb0e3d1a6e14886090fe20bc423389010b19157e23286470ac1037e06f814901be157c178869b09a6477422f863509da0bc4147860321fa477461c9199009a181c92282930c2640b42c3900f040a33dc1a2469ba11e157a336c3bb071a032c5c283ef1f1e119a2edc76b1eb1157e06f84d7829223aa1f6c1351d110eee27684ef07190bee60381a681df05c42ed858081bf03bc06f82f105f6060c2c642fb81de037c014801312d5037e07780df05f60bc4573858c85f703bc17880df0fe2163417d8a470c8e38ca1bfce61075e398a17dc0ef0fe20bc406f858d03161ef47db84d708d1041609982be81df0a4c18e80ef0c7e037c082855d0b1a161c8ec837f08c60eea082c0df01de18fc082858d0b5a1f8c26b82fa853308cc39690c2820b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x132425884a510c600dc31887b7098a3b3434b84490b1614c4170855e8d2f18bc32082730d2e493c3fc47b789621324372883489931fc4258446188c2162a258c63111d605243db8863006e1f6429884b104aa46a4777889108c316d4108805b0a6246a4316860f0f9a0e0c43e9121221a14040b784610c9112c631888eb112200dc3ec85310f6e218c44d911f032a174c44d90ff096243942648d3b242d22462e982e910a11a5e320827306461a5c44885f90e2122461398323219205640824889825a0afa3dbc8050f6d0b86298860f1d6a0b8490b80ab03291ede3ec85310f6e16d41098d79235121f632081d115e11ede31888eb0c1e00dc43187d9113621f42e988890c8602ac3db90e5096318c4329865b0f260ccc56e8cc91756099c25847b7806e14c40ca86430f6e485a444c4e50c1e192488682e090fb174c31882e90f2e23f421ec0bd0879065613a8ebe82db1be40158609074a128a055c62d032a05640f180ab20ca05b46e3917b09263d823fcc27306462f443fc8f9a90ef0c8c885419f833e0d22431c74310ee1fc443188778b5a18fc30790c090c70ba42d6863f0c1e192c2e988518c62196c3c988fd130610f2417c2f51a55204e32d8850806f1d0c40380368f072a8c3308aa0806f0ba401b4619817e10f640988930c6500de01b85d30cb610f45908a4912aa02fc55492370c661dfc368871d10c510f601b921b0ba6196c553865b105e18648a086d90f0610f2417c65313510b4605f8a1b228108d66bc925680ef3bc436a40378e86139401b85b511fe180431f85ff221a232c8d48031069e410c11a8eef0a022b3201bc2e90cb6174c318803700ee2aa417a82d10db21e0c417863285a30b4443b81771ada0a2405c895490ef251c53f80611b6500de01b85d30cb618c417a8e59105f1b9441740378ba6196c3ec8aa909ca378c3078631094a132431982f50efe1b441688037068a15648a1814b0a4e19cc43b8bc71ada05dc2bf8b01165e3af47a148779492497454e48658b6a084a431c73b050622445904851898e475a41ac65b105f131c25a8c0a905b0e54209839b09150b464dd893305a22732413c62f0c16127c158803090333e6c18648078292378a402c63109ad1fe687a8f248fe3194c3f7c4c7098230123ecc6310b151f4632d8c9a8f1f194c47e84c10cb6326c6b18f0c8f0f00045f347558cb62eaa3a2cc0703c11cc625a8cc88e0b15c466f47018aaa1c4235dc05b00ae01fc04491ee8d5b1ab40e346a59c4e06c472146a38a7247d2340ce8503be1b1a32ecff52015174e0008de28b3314b439987350e8a1d6c880912b0b31080e01c82028b2b0efc6b8457b8c0e2f722bac4450886262229dc65b0cba2e5a282c65b1641140e60381ac89b309242ca4123852213bc138812300da47c2240c4e509022172253ccf921f610ec1ec44859f863b1a082c1050619120687d83d88863196c90f44298c32358a116c5af04590c5618a919f1369077e04781df2345106e18b831915ad04e68278f2302720c3220ad083066f0c2c8d1833687cb391c20a43d992b205321dcce5f077239921e3c4cf10f90ee61d88e6087430e8418d831916b10e86563831715bd036e06d8de886f70dec43b8888862b2e645ec831516810e5e04285d0872b2e24571831b15962d721bdcc9b105e325a1b2c431111212a465d85c119810d8674383b31cf90d3e8c5820c860b1954910429b97020a4e570831706322b2206fc0df1921094e3318659186908c66258b0706322ef20b2c63f0d49048e1368f4502460592116c63f2001059630381651e8908964ee8cd6844307741a44165878e366a06fc65718fd008e7ed849e80030c7401181490002414c00081650d460594011822100b6015c06f916311b9037e00080df0b1a008c0b286130d8210dc3b4838d04422444118807f010e02243ec805721ee12941a0822502e60f64116839706f6209c46988ef08560a6a116c07f010e02243ec805d00ae0e344848305045a1ca440c423180ba015c3948862844b0e341b042218046037c2c681650c26000431382210052009c00a844f0b0e06741d283e5027e051483a912f068908861498185083505960b2850300023e4c29a8015004e037c7e58613044209b429d860b0c4e162a110c1650a06008c0008f930a6a005401480df1f96184c11886270b06121c3059133086e0d3c1a2813f028a08943768075052615741b28ae52176430c12982970cae0882129c29704a50d3e01181650462121c21b80df0002184c2c185031f96189c8998f930a6a0054149855b0aba080c5af813f028a08941a081eb022e364c28683cb069e0e543948574872b0e848d9872905a60de62158b10869f094c394834f06f2315a1a7c72905a62c22129c72918a908c62818023000205947c980df1f9649142c580270c564922110c72918c50596000828f069e09bc13686070bfa182412985030046000406f86130b1a161c87b8345094a04fc0a28225044245b421f90751f560f9461c8397052605cc01c84291b5a05941dc866109020dcc6498b7f14162c84169924a82cb05942538a2319d233bc12485bf1c9905960b2823107fe0efc1ca848506e61202242cc810a0a321a1cacc8319ea289c0e1839488530054216437b86f61202118c23109010ee641a84a686cb17f43048864869f) (ReplayFast.packedGroup 6 0x419a03dc1f100f5071644984d8827b34642e58987130616fc0e2400b90fe002a03dc07b11b2222a03dd029059622ac194832b1b1a01ec2c3888f01e6253426587cb027a20543a283cb063e386c0db8e4a915707c41a2488b9156370a26cc8cd11e213647848cfc89b323443308a29173233cc0bb84d890ff172432b8655183a3ec4678887f111632b246cc9871127195c32a890a8f9740a42a986290c1a0e2c22f838323f1152606c80c5818a1524398c31d17cd1c8616e880a8c9b19348094113a022044a2f3d0550689152606282dd0f250416139873121920c8c31690f50209151616e8abe89bf0b74556435185c6236216cc17b02f226ca062c2cb2056251416586290c7a133c25287d505b2031482e80f302920d444c184590e361cbc16e8aa3153a2b0452984df128d03164b1894505961f5416c8351029203121a8c44508860b7454a40c5818a0b2c314863d094a19541a882dd14ed0d4632a82cb0faa0d443e5817b12962aec4d2900f09ce224a16cc945059618a431e84cf12da25f2062c2cb205603140a4896a818b15140c782cb0c5218f426780c511ee417412c88db02f2092476482d9017624ca16cc2d90e81031616586290c7a133c25287d501e60314264898312fa428c22c87210e9a153c2a483730bce304c4798a7492fb0b7454740c592da195406291a12032407c1a8872516e625fc53b496d8caa0b74549496ba0ba258e32a891092ab0b741718a5c928b0b2c815889092670b8c52c40f38c8203ca48cc0010f1923ee17188fa92270b8c52d491185ba0b8c534490b85ba2aaa47dc2dd14c513260bc84c891ef0b8c16e89b091df472c46fc2e305ba297a46dc2e305ba24e246cc2dd14ad0d461b987cf0a9e0d4465248d38ae644c2459c13f1165232e7e088bc8353355c6c680130352232a0f7cda71f8607bc76a48cb8656033c15f48ab836e3722444c8890de106ce0d988aa917b0d147f086f0916722cc1a086f0916705147f048aba3b6381a0d9c1b703663882448c2dd1199088631f80f31156088404788909157301c0d4489b975a19545d4489994ee195453a489394fe1954541489186521bc243ec8cd10ef02f447840f384e60c8c0798bd0863f1ca46d78a01063e27f21b1c363079921ce107821302c221da378c9fb0de1218e267902890bb18a430688578c0a18248fd4813897e23da3fcc917070e11b23facd59072211a23f8c27321151fae21587ea8fdf1a5c61f416f82de0d3a3eec87315751f6e4c38655130502de22880b68fa3016c02b820e8beb180c2fa86c08f830b2c815476384d6007c04391d524151cc619191e68583442c3b382c08d9b08f43ed46bf866a46b22c7c60910dd141602d91c68853378c116c63111d6052411642f5805222ca0edc1db1de909ee82780d104f60c32116c2e9045a378a0e3c6bf038d076e0ed8080845b000411682f5085245c48c244298ec60bd6214850509d61844116858f0ca61b342db90c11a221cc436486311296295455280ed05ea35a2366c797045a194c32d8b531fde28da282c22d0f2e1b348b885050c32196c91b46cd8f2e08b48b8865b12a908b631887c3045a1efa192c63f0b6e139c36686490bea0c923dfc63111fa1304428422d845a10a2192c1d52116434419244298a8a10a23dbc1d511b2171c19b478f89f22622214cde300023c3417486530c621e5c475868d0852063c17e87308eab099c56947318cb618c45a991710f8510a634681730c6210a2346c63117ce0b7e17482de8bc70b3469845df84d644a20cac53d032916a63028b9a814b3f3c018850100f6365c05241c58d920712114c63f0b5104a61148128887b215c82f42e1821246da16fc7430292177c32982e10d1a18c432d87c3135214b405c82de885323f413f83770a9e1d4436c87c085c31d0c21e86530bbe0b8417e84290eaa3c34318817b0e7e0ddc47e44298cb60b8463b82fd087a18c4214443d806e18c45eb8653006e0b842d8863f0bbe33fc21e45e18792469a2efc0010f2d10a6554878e85fb184431f85b121810b8631888eb08520bf434686530bc21edc44c83330f221dfc32d85df0ea21b6414085e30c661b9417045df8a9e15241b385df21ca1cc431947b788520bf43cb45e19e1a1edc44c86310bc21efc3a886d90502178c3c745e1941a0ddc2f0854e8f83261c14447bf8fea0ddc90d47b7952626f454183770fea17863a7872309820ddc2f08d62887b322c919843c8d1b00dc528442988521d0a264c17b137510a600084290ca6132419986e50c2a0b84319877f0f222a0c3a4879111be29da264c653006e18c417a81490d1910a601b8653099210a43db877f0e921fd43e8837718cd1ede3f787b68853273c5008a0d098210a23dbc6330cb62aa234bc37706de3012346cab5145a267405c81771d95132632d8d04897b12f447e44b58cb6260a258c7dd0f7e0c5c3e0446184e647f418642e1896a303a01bc0371bc50a863528e1284ab068c16442358c0a17fc4b140378962129401b814915d213b41704037846a0a8412a86310b6a291c7778863006e1184264455f88920e0c7b184c4854312c41508812898b0e2c1c188da8543132411a84b1094a00dc87f8d8710ba1a341a0834316ca0a8211ac4c9046a13b425884a502920b868548ecc846b132425884a505c216d411a821285c3)) (q (ReplayFast.packedGroup 6 0x37a2135cc250d2e2fe209ec13d0b0d05fe145861302fe09ac31c86c116d509ae30986c10cd9098e6a88bb4831708cc29f820a830700443f1413d80020bdc31d8183000204f4379818a827b060c09e818b030e16d485890af04de414445b418b830604f400082591b46000417b89430aba28941488b5b08661c7a0c1c00105ee18ec09e8001031614cc2d68183030e1ef41318e93114a0842131d0b9186d062e09e90b70002060c85881870b6a098c916826d116e0fcc0c582c0830704f42ae813d0002060c12c826b0e3e000427f81ac84d7000486f418b8662062c732854b09160a6c1ca80bb0fa5062e2e4836106ca0cba0c1c3850aba000448084a702a104f600082f70c76060c00082f70c2604f429985ad102a18dc145860b090e0b9209ec18300020bdc0c5813d090e10dc2ad8a24827b0a2c2e4800105ee184c16f8227027a00041358331057909ae046826189d206363388528831700040c18261215e0cc416083ab0772122c14d8395073612fc73c418380020bdc31d818d0316060c16d828b00020bdc309826b05be0eac31b85550ab6182c32482c72462020c74c42c786620b1a135c18d0516000417b861304d614cc2d686370c16192417284e702a10b968828c3685bf2d1431b8da884d7172409e818d0316060c16d822700020a2c0c182f70c2618dc2aa860b0d020cc413542db9f6e11a20c6c001102a42bc0c6833107560b04163c3b90a96122c14d8395073602ec25f8ee0858317241988227057b104c73342979d3e2742135c41321be3e9212dc331077236bc4e841d18b663ef20c6c90108d904f685881870c0e46a2085c6a51e7d0426126924c820b066c0648eb68163449409680d30022009c05887f50725038673483ac818b03142118425144d03168aa89fe815317ec42b4059a2ae473a010c983130e170427d400b8016008402e803100ae4812010c00b00b201fc04380c5004202a4070826b059618b43b185310c1e3b147048221091e04140a98fbf092615742ad8fd9168a0b9443d410585d2216a070c0a90b060312054c26b00160224043807f003e0b2c41e91d5058d0166010800b018a0b6c2c1802100160b6c043807f059601643ea815280b3008400582db00fe021c044883d018a183c16588410de221740548db70669008600580c50042160c000805880430c74005802100b30ba43904021820a002c03f8087011220f402c8bd1018a4634307805700420b2c81487d501c216d489091930aaa157419c810b02120d045b282bd05ba1984404410b9c8a002a070c07f0112021c41e800f00420382082c00b00fe003c0438089107a00841658841057e03846bd919281c3096c0c681b2818b002c06282e310aa0c74062800b05ba200205bc245204d002e3e0800a815317e411a407b83a20652005c0e1059622443ea875f0292042c06282cb112203843ea807b0ebe002c30785b50a6218b4372810501520ca45238189016e113c1d28fa30a0e0f2c897863f069104162da860f09ce19241c58d1881c3042c448813d0ebe0524085813d0016224408284ab09aa031403d8d3b0c1e14c4316875f028621a407040a98ebe157416f80a8820b1d7c062807b0c1e16d416581050c5a139417e90c1065618041738297069e157423542978c0624341608025220504f606285830746195414b410b91220b2c085858b0016161c448813d12e2477c2e4814911f6417448885c11a7d04f64b582cb11220714314863d0b0e002c2da860f06e20ca409e43718b6a183c16581c50c5218f42ae8375071e04f61b88889027a19f21bac1c509ce35d41ba813d04261fa444442bd87f20b2c21b83eb1a6e0dfc15e91b286ff0cec1658295057e0d1424681f906fe38e470186ef0d350fe616e8a6e87d70b7453d890a87470b7455840b79a9e00ac43786c9016d0e2e25a894886eb0fac1fc8d75027a00c21b8c37124310dae27b878e86930d141628f2d22dd0cae2da81890716291a194c5b50a6e06042b0431f8c0a1f347db42c5a452483214bc2dd156901ee174807a8443259435f41f1a43a182a005c2e9001507ae16e89128017002c4b540b784ee02da005c00b015302a432a85448017002c0a4800b205207ac2c1886305961f5430781430296148c0f888cb0ef21f6c44541f1827a22f20f5c00b018a0b2c0f587d500f507ae0f580c500f6002c0a4800b018a218c0c787a701e60b2c0a1814b117a3cbc44541eb818a41820e2c6290ce906a659f8c6480fb195455a400b85d2002c26f866100f902a616e8ac280fb002c2a2407b85ba2aca005c8ef0016160c2a4400b80f6063c2ae855b0aaa3f9481c80f30c1a0b2c14a8371001606a486b81c5065235ec76c83490ba201f41e6829705ba2aea03ec3a31fe6172c6978d251a86348c68f83cf1a6634641bd82270dfa0dd41b5815b015201f20e2c0f30c1a0b2c1a28d4703d607120d4c07b031e40a4165800b09a60dc42ae903901e622ac60381f11db22b9444781a91fe6430c23e83cd0589002e1b8818f0ab615547f29039205218a430684cb11120eb42ea91030a120ca483e82750c923fdc110800a858b0b1414b8c1a80f701ec079832b0a92105c09f860d028a0c7c7e08fe11a8e071630183a303890c7e18f807a882f16b47a988150a66105a195c2cb00f640a426588b3063f0b2c09f83450652) (ReplayFast.packedGroup 6 0x1394267863d21c202c42f7867f086a0e1c522812f1f6e031c00e82f2818f18242fd82548163133c224848080fb0ecc12b8dd0801b02c422484ed00fa11b4267863b111e47747f5800d06a20a72006c909001a25540f584f511bd01f62c181530c12117c03e8259114a1c3c185877c80fb117c058858302a6112c224860900fa3edc1c880f7018e0f8c1f8888f028210d48e181a10655031e27685830896113422486090c0a031c07740f7889218040b08301206603dc0c740ef9c6e03bc2bc816721b602348f840ef941e05c411b81e10b5e100a063c0b10892182430286010bf605040a3863d1c0203dc179818f034603ba058c44b08920e9a03ec4490b06117c01e83ef01620e1c016836709da112c30285fb08820d243be85e104163ad408d81c1061203ac099863d05e609742bc80c71576040c03e834d0b7e2a941b28a82820729fc55183651561031e0818175018e0c1468240c783ca41640634175860a32e2063c4b32036392470c8dd71d0239e405380c7049e05d4207410384160704081834f17ee31240bd8360869f0dd45e18bf5069e311a1bac34d0b7e198c5e2410386ea040c41287470ea628c45e9842717a90dd63eb8365878216647dd40b1859602c21a4c2db06920d9415e8e0a86cb0d941b8cbdb0492279a1b2d1a503ae09245e68361896638621a7c24d096639221a4c6590cc6332468284b3099243a474e4153810e01fc0a9808700fe139446e814c867306240c0802a85ef04247c142e597f22bd418d8b6c858f02645ce422380a6088c7aa42bda34a29840bb89e6836706cc5e34297807a00ec45b41e1811a0782145ce551cb6136c6fe413d827a243c65c427d89220ea2137d1e9074d074630781d084533dc48b9873a844b12542488ff48433032c8a58b8519b1067e87a819f24210676183827c82ff2e347fa415f98be2c2c18c8bc0827b243c112410b9f0e04266838f1308e23c3a07cc0f9021206c435284751bc1042670984751bbd03ee07d824d0492278a07dca0b048a2f2207cc10b08ea3792002c00105ee18ec00080050c820cc430185ff0c020bdc09e8625240e34b469d8413097e0a6a002c00105ee04f42c1800105ee067409e800501ef13b43f086250c2618ec32483ef11aa47fc6c7828b0896113401e817f0722057c10c83fb023647c4785868b028e1b343d6400580020bdc09e86250c2608a4145888700020bdc31d813d04520a2c0ce87e101ee15bc3128613000a3c2c21b83410a122d6c1f640058c4a00043098a25040a00141a0851501f2431409791ab01f503e6309851500020814345841f03fe03e407dc51101f639246f98e891cf211dc0c240fb8b8a12cc084891c800b289427492430c4a000430980fb218a04bc28a8091047a1444496852919f214e48d5800504c3308c0f2c655184903ee00086130d16107c0ff80fb2412114c30585390b720b040028afd176e0c6461240f78c4a079406a80d71eba03da0f2c0010662184c1b0851503c90816102825884530674148827101aa1824857800105ee04f431286130c7608a41dd866d0c9217d40b2913707f6419414b841315a20b02114c00105ee18ec09e829104e203541378607215e08a4357857f0aee09845ad8339057a223c56881c91be6399414f831513c20e5414d84431d860dcc3f58b4a857b417c2d585b122361c7a130c001033a42bc148813d05ee18ec51282290aee15fc30487e10c4a184c56882610bea048c89b9065047e4242130c5ef04c1096e4ac85108453000417b863b052209c406a90af06c22b440f2c3b913c20a6c15e83731cdd067600082f70c760076000801d02a103f606a8f5d0022009c3fa401d80020bdc09e8583003a184c07e8ebb21c2112c272803d0c920e441f88480830b04244f28bcc81fb000417b813d0b060074145862503ca15bc07e92091aca0004309818509ce059427f8414830b0004309825b05b503f69218f390b0618940008613030a2d5c3db8229218a287c28a8581033a15ec07e814c845300041638613030a35cc3db868b03fe19241b182291fb20b043948bf915ea0c645d741e580020bdc09e8583003a0a2c0b986250c260cc40f291c1241203546b283610a2a0ee41ca89e10f9e0a6a0f2c00105ee04f42c1801d05161894309818516ae35cc17280d706923d7404780830c8e182c4ae81e524190b9600083310c260d3c12dc5ef068108a62928340803b00040a882910c12000417b813d0c4a184c00e84ff0005007600082f705220074857827101aa181c304813d0b0618943098ad105ca09641a7822920ca096c32385b906ca0fdc14b436587b243ec294425b8002096413880d5215e184c32484e709ba0a5a114c2290c8e16bc25342298c9208a435184e70d5e16841c6825b190a2d12172c01d04e203542c190af0c4a00043098b57071a0d3c1b28fd90c8e0b921b2cb450aee129c32386a309fe25748e2429786620af414b82c086c30cc41a7c41305810d268a68a44868314545a2433784660cdc11c868a8673104c1988e64865700a429e81711b0a283a173c259014646aa172c86119f10b7e00082db84a62eea09ec001027a19041988031077e34b4416908684bf022403f825e827b04f400082f70fc204f4043800100fe0532163c8cf173a021419b42bd86620af425983948583399415ecdcd01ba))) (q (q (ReplayFast.packedGroup 6 0x101c6b783bf1ff610748438d431a5e454c6938d151a7e10640198d9d20d1047603486030bfe17dc30085b502ea0e04690811d0f2a084a08ec6410c7e1d9c69181fb0362349a034c5ff071218fc0dc85b500d20844867868722461402034c6450bfe17dc31f81b90b6a1574202812f00d2083c8228407207a3fec0518d3f1a66024443a91531a4a08bc69185811a5a159c17f8b9e80d315740dc83d103ce1c640348d411f9e00c469791531a4a34d469e866f05760d2c1e18d3f1a461c1c2c881c680d301a40dc87190b6a19142ae840503ce0ff40ec811d0c7e3fec6a183bf22a634946938d37210e35546918d3f0816056c83a8d2d05fe048410b41d98c7e19142ae85b507fa3fec1df81b90e3216ec0ec82bb1a5e454c6928d271a5a2e8469b90871aaa0bfc09081e083b318fc322855d0b6a0ff47fd83bf03721c641e885bb0bee17fc2c08d430d920f3c32091531a4e34dc8438d2303b2176483b85671b11047608e8d3e83c32e8c11141d99742087469b412f83b2009c097910683b316d4322855d080a06e419c81d90e320d1c36483cf0c7e0f440978131025a00c46b0835b07ce07840a885131a4e34b469e8043174234dc2068d550d0a1c4a0f0c12d0c0217dc09884a3025e00c41df8d610286421c8a98d251a4e34b469e8ba11a6e355417f866717050766047855d0c8a16d410784071f72050c8e441b989de183c0b2806f09de16d430781b903b200a40138015244a3f6432091f083b306e403785b50c1e07647ec906d220d076603785b50f8e06e42da8eec837306e4277806f0c1e3c2c3608ff1004e47c20dccbb3014210fc5d941b78172044c3cf4077849235b40bb8076836b15343919254834f07042ca84e282eb183c2b086430c1505c624c849b08a21a220b3c167127602ec5364167a21e02e44b441538aba0e3207cc0f90e3d051e2598478820707bc24240f7a19207641398f3917a203dc095809081ef03cc0a588ea81df03cc2c5404781ee005431f8641004e00a40238d2b01de06ac8af86df1a5a00c41a28d271ff63a9c6f18ad9036e2e842c18d2122fa2abc12840ef802a03dc31f8027005203bc28086b91ff63a9c8438d2f17420ec4051843f0a4e34ea077c0471a56348c0da8d26808f03dc00a863f004e00a402385c9143e15dc0188d331d4e34bc5d083b11aba34ea023c04701ee190407785ff0bee18fc00a802700520efc7fd8ea7210e160469783b10d7a34ea023c0f7002a18fc0138029121a1b7c8af81a71a4a349c6b08d2d0062023c11d907f077e3fec7539035079634fc8438ba11a5e347c1e88047083245f409088a11a2903de1a380270052017c07b890d03561cb436f915f034e15fc6928d5f0ac634fc69386f5011e34cc02985d920fe40d469b8d4b1a3e3f3c6cf40f78c7e190401380291a4603dc50f915d151a34b469290351a3e0bfc3448ac5053e347207bc0eb1a5617fc2fb863f0c8234fc113858106b603be823803081d703ac000800b05ba3fb2075c00b0a8d017e61a837d186a2f2c077896f04a62ee40008a7501d62c04132805f02061e7c36786db1192435407b84e5204503de1298bb9000229d40588c2301d62c0408180ef12de45c46168c130c1a300422282d10ee6139c2d78cc5106e2dc2077c14920e103ae07780f316e1017e0588c23186a183407b8b0106362dc4320805f01d6051c0468c330b7228920a3c0eb185a02c46118c3501ee2c0418c8bb9000229d402f89f902fa099430e896f028e426460e81531802133c05c852d02fa0a1c45386cf06ce24a43344153817e343414340eb986a03ac0a3913d09ce2f2a0a3c96f00be27e461a80f716020c645dc800114ea0c6c5b883130162308c5fb8061059e02e40878d5b1ffd03ae61a80f716020c645dc86570292307202fc147186a03dc580831b16e20c645dc8313061e03ac185860702a625bc058800114ea195c60e810f00be059c80791bf234e139c17a83c882cf30d407b8b0106322ee40008a750162308c8b88c2c82a730d407b8b0106322ee418980b11846000453a85e30d9e1cbc18d8b710c1a30cc5fb8147061e03ac60986570c9e138460e83c10cf630b20a3c0b1184630d407b8b0106322ee40008a750bc61b543ad831b16e207040ea864d185903de077815316e102c605880f714e902c661a810301622f2a081c00b059e2c02058c10316e2051c60080b10faa43546808b0102a703cc838414781620f1a081c0b1186a099c4d180ef0faa2c0486a82cf0636232436e88b9078e3002058c0b105de41c2058c10321aa054c4fc86270b0630a407b8a75160209941658c3505e6195c60e84cd028e066c30e86d50d9e1d6436d925101620a9c1518c2d16e20304189890305fa0c94865415381ee29d41658b01020643540a386d50912160c0bb8c291602066c0dd41478f3e3e744b787691801040e2c18c29186a2c0430e80f714ea0b2c064810313f209940cd87851ad9040e58080c90b0630a461a861d01ee29d413282cb0206066c15341038b0630a461a8b010c3a03dc53a826505961b7433c86d111721e7c600896f09da403c616852f0bd6111c60940f7800241c2077cc3500162b7412986571772307400082ef10c61f5453a8c01113e435205bc249033606e46b640b1863609a200ec0b706e100360a984490c0217ec006815109fe) (ReplayFast.packedGroup 6 0x2c417888cc8243160c1e8836f0ed210dc1c68fa6823b09941b240b7a1aa02c41789029016e3d4c0a4811d0b6e16cc0c781210986386410e81ef153108760bd83e6824323345938cab22e2329a08ec60d1e1602c427782f105963f145af8d3b0a122d6c69e916708ca213c09e8367098605ec39f8348816f052403280b70b0602c421b90d505e20b2c8148257018b031465688cd194e31041b784251d0637c406e8b2704ca0d42062c4c31d0610ac2118c48816f10dc86a8cbd188a32a4212824680cb158c2c380b700ca43542b190290c1a06e42da821d1fee192c5ad8121086e06ac7418e2d033608ec59340b7829202dc30080b10ac6161c243806521aa40a40f582cb086e047450880c5048f130c741411d82ee04740cd88211ad904765978661164d02de0329029016207ac16588d5023a01d412a80bd016e2c5a08ec8d521aa158c30689c71406066c25f80bd1a763b4c31b913280eb05dc14486d5091206ec0df819b04922cba032c1eb0ac6161c08e8065048e01d40fec4871ea607f203ac1490162183481485630c4e0a9c2c3876905e20cfc1a1813f028a0ce4068827b0022400c7f28075102a41946d74339827e189c78d424783d6047403290290ac602c431385870ed218043028451090e0ce419e83ed067e0d0c0a48cd10bde435c12381ab085e004c1c78efa848f0b048738249048e017c1df8e051c5a3a0c74084091be50fb62289029027e034219cc5630b0e16b43008487089e18141e48c36823b02c41a185630162161c0dc876902420bc48c983ed0b6a113c2288339023a00aa1f6c5630c4e161c15388ff205218341f6849d027e16d406880af0c16155408c821287db0524098850c854f180431f81fc80cb01942b187691e6e02c42c382cb097e02f469d8487029210dc062834e8183099431086db0e7a34e4153856d0882030440140e39dd2038a19ecf5f06790d16814860d0d823d4c7e3833d0061095605e88d518e508760589029067e0de20fec0b1205217dc19e8c0c83d702c417883ec81bf02c4178821c81632c7c0f580b12052037c32a8a4a81bf07f48ec902901bd07ae58f80b103fa47648148a4901bf0d140fd40b181be02c416e8edc81630ff405881fd01be18f42fd91d921ee40a412a90bf03d60fbc59784ad164107ae217853f03d5095612a8b2f095e2cf21f7c19b0f4502c620583fd03fa037c8ec90f720520fbc5a18b2f016242dc201440b86ce07f406f852b02f61d4436c840785ba0a221fec65507f9100e1cd84b31dc10ff60fe902923b2095487b902916620c9c25981fd21ee40a45988327073609fc8ec825107563e521fcc5a51c590fbe81491d904aa07f60fe91d907de0ff20fec63d0bf63aec8ec83f9191e0fe40fe91d921ee40a465e905b168d0b3665f8b49192230ac22184a9059a1f121fcc1fd23b243dc8148655197e2d2482d8c9083fb2c7c0fe41f7849207da0fed1d90805037e0fe863d0bfa0a3c8ec83f909f6037c31e85fd051e0fb2202c9a1017e324206fc3f903fa18f42fe828f23b213ec0a480bd01bd100e55c8655156d0fe631e85fb03fa476475d83f907fb33cc3308d0a87f318f42fd81fd23b23aec1f7c6550cae33c210ec21d153d07f68ec9029068a07ec0fe425583360b341a28e2283fb0fbc81483fd03fa095405f91d084ab0fe41f7902904a90ff61fc83ef029223d405e81fc87f318f42fd90291d760fbc32b8c7883fb40a431e85fd051e07f41f7c63d0bfa0a3c8148a4b0bf62d4c1f78957017e2c8c75d8b1a87df18f42fe828f2052292c2fd88d5017a2c8a1f6c1491199024e82c8dbd1d123a2c72480930ec90fae023910687cf05dc50943e389ea265a020c71f07b2247406e804087b321346e442e385a60b8c57743cf83362c221e5c5df05210866483821921550f1e1328b4c878716dc8078b5f0bfe34842c382f50782441c50f903f141d0f0600582ef1a550efe25f88f087771e9c1b7837312e602e453c43b9a2a225621d2c6011d750e8e27488fe86fb17cc1be432b82560caa00fc011003d02de16680b6833b02cc0ce418b885e062a1c0c4ed0ff108d62fc823486ff03dc68d42d7815e0b5a0bac17524290d6e1ad8ff10eed05b6315816c824742bc0914023889e008a1bec601247108d62f88234858700f4161410d817204321bcc63f008e43aa1bac2ef0e710d1629f8f6906890dc625f8c8886cb09240bb86b51d9d0d460bd854f0f620a120fdc19b03f50d3e76d863b1dc90d3631d8e3c869723c41b9881286932e6432a8b96868f0dbc0bd8e0f0bc50cae08a90f0864b1d0449c43139eae3ca2184d0a7006d0c162738d1085af0ab406a42cf86ce3b7a15dc27310310a8e03488fe853b00e485742878c1e300a134c65904a740645168177156907960f282d304a5079600581e484af3d743ba42558caa2c82129c00b05d22d52128c00b05ba292a11dc42306f108de00582e315e5088e05d80b9147d087632a8a9c83cb19540f2421789fe2572108cb53169216f45a741fd8caa29220fdc2d31c4507e601d899e83df05e44db41eb9116372a0f2c2d316a1007e00f80250c2d0786184910a83b30fec1c641c78aba161a0bac00b045a0b5a097c873068904861c78328823b01ac10940698c8a18fc32081b907a216d40f380690ece04740c081f90aba07f4885915d208a)) (q (ReplayFast.packedGroup 6 0x1c7c06082f1205213ec0b38065097e088c4a84065a052066c69180990d123fa4008806500e60804457411f812a0102060c07d012a40a407180411aae0044344407d81620d0c03e88650b0d01f604a804120521a24306902901620bc4313809500fa0304827805b004a004401380af1d0a10442998586818304843448025004e114402181e3124a059c31f871f1fe6182c150853307621e9c28b8d7c80fb189c05882f120520304827811f02421a24313807d008711440138011008642aa090c609015e463c7f990b2823f0c446da830e8183189c05882f10182249474f80dd0e15030622490ab1fa2127a04ac0b105e240a40d78433035610bc0d6853f002600940148085011e0194068818b0f3601f66d78924806700d4313802b01620bc416590290066065c8a281af086606ac7b4842f035a14fc0098025005205ac1858085011e03447f9849f09361e6c22084f3085a01940c581030582046403e8095212624c449789270d9e14bc0604119935a26bc18d89bc812b01f41338adb13e63694502407d937e274c75c89d480cb01c43438072806700d4313802b01620bc4814860d0066346403e806518e20464859849f015e025208cc45101d340a43448d190c1a126c04c8fd280cb0194058407d81620d0c03e40e3868602c2053c45113d501f681480b105e2189c68c860d07b201f46388627205218347e98170812b0254859407d87b23464041807d01a2114405780959ace147203ec3d91b4e346424f8609089201d40508dcf1ba2375c0458dd480eb15744434033806640a473a86888067346401a802b1fa242ac6e2804501620bc416590290c1a0cec19f834305820f64873821b1bae36fc14f8125006600e46ab82c716fa079c3c0868309ce05741df84bb15f62bdc6fc8af8806742ec6e98dcf1b4e00cc03a90391fe501d668c81e7012a37540508fe280cb0d0c1ec4043a40e154c3fa403580ca00ac05882f1205201d4070819b21aa02c4814860d067e038c0d78433035610bc0d6853f07560c2c012802902ae021404780ff01aa441c1608043180e18dc89986cb16be01f473c8df31c9238ec70c8e050732029c02981e9006a20a437f407da1aa0374341891d00fa37746ef81e91be20bfc8d589d681c738b406e8a711bc1038652080b912a501d686a8065005640a403a8dd709862c9c0cd85031b8901d603280b105e240a403a8a4103360cfc6e28dcd035e10cc54f830b149d01d686a8065005602c4165902900ea254c0cd8265232205ec0bb898d125616d405bcdd71a3212fc67f897880eb435403280b1059640a403a8dd7097e2c5c310819b067e0f1c6e281af08660cbc185831b16f101d603280b1059640a405b80e100ea271a070c4e501620b2c814900f165a038c14486d50e9a440407040e389ca40a40bd80e196520e9447f40b7a05202c427280650596066c132879f067e464436a817302f612243ac81bd048202dc07086010c8617fc1bc803108ca084c853865081c3403c47f8cb51ee232da05bc265033646440bb84e5043a0e9450c8b5f045216b450b4065a1aa00ac05882f1059640a44c78a9b16561e7c05c86d70cee01948ac8ca909ca435405882f1153600ac4c79029165602dc622834719660b2c03280b90c1a0384233846d1bae34647ae84c300fa15646548fd91ba902de05882cb05e200ac8148b2b00ca2a6c4c7879f0daa1d3405c84eb01620bc454d915b1a320d9c1c28d75196621b450a40659536263c3cf86d70cee02e486a8c6f097e03a2016c17b06ee0a1436a86d70e9a06d2015c0b1016e07ac032833f205202c43139227005a3d4c090858305e20d140718343027e05140a48cd10056009400884510702078c1c9888311523f3c5a28c948057189c2c1818f244e13bc068802b2476435c795402b8056063c04881a10081041e32a8252805b160c3b4838d01620bc4814860d067e0d0c0a48379086e00b434481170a3a15c42b98b4507b2098405e817b1aee385a016c705029204fc3138f1b029204fc0168577020d00b60589029067e038c0a48145027e0d0c016880d0afe041a01fce1d1c2e1764705402d889e0f240a48437205202c419f8379068600fc2c18769071a08cc0168b5f0b7207fc10081da805b02c419f813f029240a407182330a1a11440a2809122721b8408f83430b061da41788119005a024e0c78040805b40a4119844f0792182421b83790b060e3430681e703961be401682c10e520b940e483bf008a024a01fc627016240a4306863f0a72052419f813f028a038c3b58117007e16c42d191051e3500fe3069029016218fc29c8117067e038c0a2813f0686160c3b48149071a0bc40c7803e83b71c7c1df872920de2fb208bc689015e217a01fc76b0c4e00fc78d8609061a01042bf82330b5210f201fc117022a00fc78d844f08a2076c8f841218292160c05882f102421834810805f077e34ec12386c1031e28ac0bb8e188243017c2c180b105961da412a84370b061da402f84c303fa322461e8f33024107f602f84c3071a21240fe8c5c84ab33ac47883bf03fb05ec418406580ca02dc0f580b1059640a40fe876904aa017c5a38c8f18c212fc7d7425580ca02dc3b481fd03d6052433080b10596314c60c843711e2109405e83bf069d07f62c381fd0c02121a123cd3b0d82063c2648e1883df) (ReplayFast.packedGroup 6 0x16bc1f8846d01f208cc06880c5108a040c0bd825309fa2872068cec101a2042a08ecfcf01eb006c001846f09ce0632074c0b1000611bc00d80a7205229c46c0807c81c7052400d40d9a052000c2378a710036000c23780a38b06028a053c00308de02c41789029031e3f942c180d501470eac0e880359a76347423a8d32803700d400d80a3000611bc05882f120522d6c05380e301b203a476884fb02ce0e6c1d58f4a81d305dc4928dd681b3160c06c80df81ea2724072918081b33b447a080d1924a09244c140a781620bc40c785b3000611bc05882f12072063c2c183ad16b634ec30682c301b100d62db80a7006a191400d80a301a2160c2ae80de81c33d7416b860a81bf000c23780b105e218341d580d996b603045a2894f0c3d0346051801b006a000c23780b105e240a428e80d516b6375c6f980c900c903060b38dd6806b16dc05386450036028c001846f0c1a00d42878fd2806b000c23790290182160c5ad8035046614fc1064035806a02c2060c00308de02c417880c108de1e9c0bd8b5b1c310306060817b027a2d6c77340c18006030476840c58f4e0194425817b0e4d029e00d80a3000611bc05882f1205235d42848069014e3464690817b0f4d029e237851d01aa34f469d84731a39006e05180b105e218342778f0b0036029c037834323e214748f040a781620bc4051801b0596000c3068f0b10ee063c23780a716b63b42060c4ad11e1029e0bb817b2302276c7838a068037000c2378b5b0035028e2758467016211b41c282f10c0235d40c7800308de40a47ae80a70146272470c40a790f2063c2378261026a0b640648feb1df1028e25984af15f5027613286231515025682d88f080cf08243c4402b8192272200dcd3b090d000e01580950006006a019c05f049226ca00dc1ef0dca02c417887db01620bc400d81ef0dca375c25f881e803702c4178889880070254019802b0036000c04e86250892127c2bf80670b0602c43068d19043201f204ec0670b0609846eb8371097e1954645400380ce160c05882f12052183404e8d190146000c2738d75031e34641a181170ae60f62001d02901620bc431280671a32160c30683430d12301c228851d00060f62051c58304c20e3468c86250b06183405181170ae205c2051cd19092e3684053869b0a3a10ec2b980a307b102762c190a909ca0362033c6250b0640a4058922705e218343d389072156408c224839122961914859803d0181006e01980950056006c3128583205202c491382f1018a0344165806500ce359428e817b067e1a2404e912d1cbe37ac359829f0375027605882f10c4a160c81480c501a20b2c032826506ca24940b383bb06e602c48148625244e03142c180d10b6e0cfc88388af11e1019e05882f102f60b2c814806504ca0d9449281670c1a38641a1809d1c220ed403380a11c2d02761c68393007646ea033cd21076a3f8c70b401b805600cc04a80c501620b2c312817b13b21acc0df82490486093c17890290b0603449138dc31bae34640c7851d1aca373c04e8d750b6e139c06f804301d237446e08da700ce006c6ea8fd71bb1037e05880c502f60b2c4ec86b3037e15dc2eb8dda813b02c481486250b060314068922702f6370c6b28dcf1bae02741da85ef1ba903460bd82cb0892489c48390ab0dca1fd41b3914b086e00f42a790b31c2e1d442bb86b71c3a17640df40c582f640a40588625244e160c306805f018a1124068890721561b943fa803b229610dc01e8dab2166386470b8ffd1c2a02e426183d512e903460bd90a90c8a08646e140c581620bc44c180c50ee60e346e740c581620bc44c180d11a320312068c0b10596017c178898302f6276434a90290c1a0dcc590915922e20a9464984e71412453a062c0b100be0bc44c180b105963a6c0bd860d05121b5436b874d0e461c5c7de834a818315fc2b8811700f902de0bd809d0a9e0d443a785e904ca1c8c22d8af6813b1954135409581be03040198583005602c417882cb205202540c7817b1b8602e40708991023a24aa04ac0df018205ec019858301620bc404a83c3205200ac06f80c10c1a025450490d501620bc4165809d0a5a45c407087b4813b2cb41a38c46812b00cc86a8583005602c417882cb2052027404a8983018a31ca04ec0fd0139025605880330c8e037c86a858300560bc4165902901a202544bc80bd016d034605c8dd70caa0cba060c0df006643542c1802b01620b2c814898d165232dc05c879f04ca1b5436b83650e1a19dc5099159194e03042728c6d018b12fc6eb40c18b0632dc86a860d1412375c68c8cb5097e35d46368c4321c210941678ca0813b435427284eb086e031204ac93d1316254c4bc87df131901f61a1804080e70f640d781ab035a062c3438013241d010e827859f093500e60d78433146500d61a1871e806700ac05882f12052183401a8627006602540218039038e42ac27d87ab02ce01940cd8d2303920fe485d8ff3171640e42d3884b13063f8c2de83971c5d00e602180b105e200e4039855d05ea10e2039c0b105e2010c6388095205242ac27d816700ca066c69181c9013a2e741fa8b5e80cb088c4a880bd1269010e05882f100fa010c04d87db2046087c855404380fa189c814811f00ca408c855821f01060344057804280cb047c04a80b100fa)))) (q (q (q (ReplayFast.packedGroup 6 0x26e00d805508de0c4c269809b1022444c3ce409b81e61e841e08ff680a7006c252805100aa014c835909d0e6a1d6c04d80bb0f32028c3f38f53157641ec40787ff0b361a3a051c01b094a0154028885306da1f9204dc05500a21e94835408b80361294306804f0fee01cc04d88b10996225c43581f3017a027442180f3103a022c0db88851ad61eca045c055009e022a04ed0a50d89026e03987f700a2014c04d889710d6027442186c5108e1b9c37481730e1a1d6c354810d0f66028c8bb866b118e41ec46240a389da0154027888508460f740f983671fee1804235409d8fee01cc04d88970c8203cc40e80e50f6607cc7fb409b8d22227c39288430db203cc7ce881c812b2384461809b116a111c02880550002138c46687370dd61b1404a83488137006c25280010996026c466409591d2006c25280f30002208c4668095116a132c04dc8f1017a427204ac01b094a014423d408b88460db422e8efd07b9021e32b8920810302ec088407d84da0cda039c2d305ba002c524865504a101a681180478dca23aa01accf103362cf200fcd090425004e00f80470b6a494c01a80cd098a004a01ac035003e1c447bc806908c623fa034c0470b6a004e0098a46808f00d4380801f8c8a01a4009803500e6007c7b683cc803f002c695803121620cfc17c4013806a01cc22486110996011c00983850706007c2ff87390b063ad47f98826803f004c2da8047099600d42248711050e155c929855e8027408c02384cb006a01cc31784490c22191c32284eb09da1ce4388835700263a4400f82970fe9004e2a1865d002605ba00fc62f1ff215cc382801f04960aea023c4cb215500f614084b8806b00d4372807304e609d401e844908ce191c14b90aa806b1b9401a81510ed22f9a01ac3750b1a01f430190c704ee09cc30380730b6a478c2628561058e011c1a18c070069011e30385b500fa09dc30184c50ac2431c8f182c704ea0dd40398611025e027c7e9804702da162a03ec603010e1b9403e85b523c641543e8407d8dca3b8c1ba858c80e716c431f8ff70dca0544372837511d5011e06782b9055a179a01ec4cb11d500e61768786806b40c410740338c56489a00dc0470c4a00cc2b9857f205202c43968233003600e421b8583006a0e34001846f16b6183469d8b4500be09840708e83067e0d0c6bb82c11f0200f41bb801300520204172403d871a1b7c01e8f808067011c00d8039000611bc058803516b6160c31282f10c1a00cc0c78d3b00e608241018b7d02fe47ca039c0b1000611bc81482f1008e160c019851d01aa006c01c8437006a0e345ad8df30f16375c0648b05017a28f2023c0350072000c05882f1059640a4466807311e21a4405e871b0db6011c57d809d183101ce05882f1000600e401a88cd012a40a4001801b007200d421b846f16b601cc57f8f5b168d01ce00d8035000640a4330805f16422c4411d83b6807b09ac32b84f0806b00f46c7803d2052000c237825700e6160c2ac90b7006a3fda039d02900fa1cb400d80a7046601cc01e80cb170a06ac8af857306f23fdc03185ab0b72082c035891680fb02c4039803d2052000c237825700f901ce01e84ed00e6022c2ae8464811701cc01e86010ab63fda039c03d1b1e02c417882f500360d6201ec08b01620bc400d8073007a157417a839080e702c431b80a3011615542ad800308de006c01c80f10136160c0398c07079230dc2e88227026a3a32051d02901620bc4001846f003600e404580f100e61834236846901fa191430482c70ef6028c1e485150e5204d47608a6b0172259a051c77b0681026e2c183ad1055022e04d80b105e201cc01c801b000611bc814846d08d2191c32286051eba1584060807d0466028c1a182c501be13744478845017202dc7a78f4d1ea23a840458f46818300e40f7409b81620d0c04d40b788de266c27c83e2814f14fc36f85831709026e01c801b2052026c0538583170a0bea053d0290072140a051c60d0afe0ad204dc003205211bc5388f3101f101ce001846f0a1200e601c84e5003633e4039904b000501ce01c84e500360ee201cc149000611bc8148a710036000c05882f1205200e42c1838d00e6059c03283bb09663c7a039d02901620bc4001801b0072160c165807300be098405b8a3b1b1629b2039c047000500e6001846f075602c41788003205200e427d804714e62ffc82d8afe808f12cc6eb40398072052c00d843a807302c4178801b000640a401c8047168a059c1a182c700e61372023c38f1dde06ac04d815301f100e600d902900720e3c0d580b10036054c03e403981620bc40019029008e2d1403e833f068608cc01c818b058236bc0518118808f02c41788003205210bc5a28047020a2bdc25680c0814727bc82d89c2808f019427d819b01923c147808eff1d2a022c7814033816240a4001846f14e201f200dd029000611bc0628a71014602c4178801b2052000c23780c514e20d0c02380a701b200cc1b08a3a8067032443c80331de503664e4887907ae26ca068c92502f21e9a062c0b105e2006c466404781620bc400d88cd0b6e000c2379029115e29c4023401b800611bc814801b09ce29c40628d75008f00d402383a6818b03a407180d90036029c81480b1000611bc2738a7105e20b2c30680f5006a047432483430d26) (ReplayFast.packedGroup 6 0x6f68c1885e8377460c43441b9a30623920dbd1831a2106d68c18514834f460c8b541a1a3061b020cbd1830f1106468c18f888313460c5fd4181a306192a0bfd1831d2105d68c18d6a82df460c1af416da30614620b3d1830c9105768c1860a82af29344ad80bd126d054e00d878c829705d40f24147a3063c2a0a2d183106d04f68c186050b1d04d68c1862f217a182a097d1830c9604a201ec12f05d2174c46b8743230613940b9855b0aba20dc87288350c2a00f2097cde3100a235c01b866b025b0ba42e987be825318c425e885082431fbc02f40c580e60bcc6f3409b8136299c0a480c51f61039e261805e8183460c619400580720012058c42500bd02761b9805e8137026c058809d0242352205bd1830609027606082ef016e0274073800b1b9502de09480c106ea1424177800b025a02dc72d412d818203cc02f809d02523ec43308a87171d027604e87830253030400d84cf05de002c04e91b71b95039e05c80bd12f5030606080e6824b16d467f82e9105d039e073812119c5039e04e801b094a049426784cd01ce24fc5218a85152a0b843fe80c900e6309a073c0c1003604942668ca301ce030482d8b3681cf006c09284cf094a02744bd8b1905c2039a092c05f0036129404e81250996026c06288cd132a2ccc47882e11f3a099403986d50dae48ac3ac872306e6116466685e519a6160c66785c10ad504960948125013504a602f809d152a2c9464f89890f3e02e40398f8a824b195c00d84a5013a23344ca8b330172039e039879f01921b5c33b80e68163195432c8bd2813b000404e80b113010486329809a823b0ed402f411989d23272075c0bd0ee1017e02f8c9515ba0b6c00d82df00be195407584cd099e435408c80f316e629dc44f8c0482332b7416d801b099a435426782df00be195408c408d8c8228940464119980a2cec19341118dda0f8412e405d80b601746cd410f871a242204acea3012a0e7c754403d8c661dfc368865b0c6200f43cb410d97ca2bb418d8b66816f02dc4cd836b13250416356832081f3036485a81ba80f71014166402f805e18b403d81e70206378a03dc02f0c82183c298862d04e6182c07c81051afe01ec18f40f981f20416316802f20f2040e082837e81f300bc32080f903a21d0a03dc18100f503e66f7862d0a62040c017860f04e619047ea85b50c1618c46f18bd109aa02d428a8b4501f245448b2883681f31344415402f906a043c2d98531021a002c07e877f0da204447f381730ac20d9c01781b901f21c740bb865b1bf6282a088c02f0a760524218410f821a03f43bf86d10016043c01b81731fce2dd2087c10d001603f43bf86d1006e05cc7f380f90e3a196c5bf8b871e32017a017c0f9021a09fc07e877f0da2002c017803702e6043a017c0f9021a18c40888119005e05dc08f82148233043407c81110232047432d81771416047e27382a2823b18c408c80f9120904662d98531022205cc2b08367021a03f43bf871d001618642ba8456822303e4086827f001603f43bf86d1021f3f9c144865b12bd03e608685310612002c07e877f0da205cc7f380f8820b09cc07b83230209043601c8796820b3c9c230410383120e2401b404da04a013207ecde30c6223ac32d800b020a043481586530cb6040c32d87970016194c07e410d8cb6002c32982eb0f2e043407ec633157a03f2086c631098e2b72082d0ad106a18ca081c4c101fb1b9464d40f98cb62302027c04f025103d68748249049a27b2078c6f90a62064201cc039205503a6840872f01da069c84440e582ee444206cc2d301b1038e7c28be881c30ba40f240d980e6000406c800b0caa0b8a06fc2c316ae054a06cc073000208da067c17703ed031632b809a8183195404d40b18cb20272057c63b1cf1028e267801a8137026c60a409d80022a4204dc09b15aa339a04dc09d0b062a4466b8ce50136000400d8aa500e605ec41880a318f502762c38cdd0136339404e85b30b5a15442da8c4f19c2288421285bd049217743b6876f0eba1c0c3a583db077a3dc42b48b9106da2ce465291bd1b6d0276548801b0c7600040398cdd19ca02bc0588e53073632943ea809c816314cc85d8c36815f339466e8ce10b9216f472e40a7869a3922051c4cf013b198466a409b894a131c2598ce700062a4204acea30b2607b479d408b825a2ec2043c2ad010302bc344403d8eaa00f203cc29d00f101561558f26809f013c329865b1235013e02a804f0d42246a02ac659009e216402786a080a707346fa4051a23248b40f1404f80a6015400d8001099e014402780810fda01cc0a487a90172027441d80f3021e206a040c0010b12006c25284cd0002020403980bd013a021c39286d91f3a05243d080f30f39021e00d84a5017a427426687bb1161020604086a70da61a6404380bf08b217a40398282810f1ff43f9408180a2013c04040559242195448a4053812a021c000808b00a617b40f9805500a2026c7da909f117e006c26588ac8137006c306805100aa013c39987350e6e1cac38686ab0dd60434362809b11f2029c05184cb0f5220ec4338f0b1102108c1ef40a780aa111c27a8313028e205c07988388137029c00d88670136132c86a40a78036183402a804f0136028c26587a910763c2c440842307ba0dbc2c188a28147225441f91130f5d)) (q (ReplayFast.packedGroup 6 0x6c031863b00e603342bf800321b20df4235401980060004039801b0c76018c066857f21b20df400c406380fe000400d863b00e6028c23180b3029e19cc095809b05160d54826913d00c502ce0018f310006006c231858301460004039863b016a02cc08d813306ce03c46ba8147031e46cc70689b90546316c10140f18006006c231858301460004039863b08be02cc08d8133170a064c8d9813300e6160c4668de71ca6383407884771fd6396a078d07304d60a8c62440b38ca2045404d8509051501fe00d80a30c7602cc041808500fe04fc2f340b3816a000400d863b00e6028c0018625016603cc28780f1019a1abc0da809b04f2067414540f18166006c31d80a30c4a160c05a800108c6117c07b80f1060e057429e8193013e06ca07bc209056e069a077c0731cad02ce05a8001014601cc00d863b0b0603bc22f808301ee147407f80f10166415410481b281ff021403f813e81ef01cc0778083010a01fc078813f01fd03c600184630136020c039850b05160d5482683c90b5e059a077c0830006033435783a706ba009c6c8850f01fe0a2c04d40cd80be395a05ac2150c8a180431d8466806318ec69d85ff0c4a34cc1538d371f9a00c459a866f0b01017e728805f1ca502b65e880f305a6058c077862d17a20c8c1398641015a02d410482c880f30984016c52d0509004e320801311fe1632009c2d3019a004c0b288eb044a187400188fd0136111403c82650466095413f8641005a1f0c12e873b05a21b3c334852d04c2074410c81a8805b000c00988eb019a059403c81290352099447e8255005a098416a82cc8027004c066c2730c5e2f9c07b8bd121920c8c0ac88eb0592050c066810080272f9c03c86410026195411480d90caa073c02c88eb0e761b5434e80f10f861cec36a874d00ee165c15d81d104c103c64758129019e06a2009c079000602e43308012808f09b4023406984da1d5c03481df020101e6113879304da093c3208be711d6050c03c90af0eae01a40788011020101e63c98be711d602e402c812900f1089e3c9864117ce23ac02c85850172074403cc2bb00f1058e095810082c30b641134069804a09e40b1816123460402023d1a302020c42001c069008e139426580030f190b6e18187c285b3195c11242d7892211fc0fb424f9c12093a09fc13f20cd0b4e77b88ea859b0b346d342cf84ba0b12166c2bb00b101e603c8da6858f23f436b8723232d0b1611981c31d62092a15dd03700c206a2128c2a50432117205cc0b9000205243ed41c18042128472e40b98292000405182510caa070405c8144857319640f942b5a18a10fa02fc3af00bd0a9e1d9805e854b12fc02f42a38856017a14ec3b100bd0a5e259805e850f0e6c02f41eb896e017a0b7c16f03d500b606c802c850b03643da413d8c0204f20dfc0d9037d000e237800285030b741b2427d81b239720f1c27703c509ee06c8e5884df0364727426b8846017a087c10f00bd004e009898484c3004c681425d802615120d4c0130351095e009889a84ab004c3e44251802646d20aac01302a9093e009880a8497004c663424780262c4a121c013150108ee0098c64846f004c4bb42338026269a116c013146908a60098a38844f004c67d42258026344a10fc01318d107d60098bac839f004c5aa41c380262ea20e0c013158505960098b50828b004c4d5412f8026332a096c64104e60572094c4e702c9049611981ab1ed21002009c0130fb103f607e8a2f049a27a207ec24504922f7a072c24515dd01364e6824d138100f62738144805f16c429c81cf223a171c11f4013843e294401e802f0ba61d0c02f80130b5a18fc17486e5025d00f631888eb00be00f400985ad0ba618fc174812e8027004c3a140378c820132009c807006e004c27388d70b66194c17486310cb60ccc3e181451756174c3c98c6b01c900de009811f11ad004e46b86310252174c00981251bc60524096401391ae174c04d803702e6194c31880fd0efe1d74009802f18ce070425c8abb0b9a2ae20e0c09b01fa1dfc37186d105d23f9c32f865b17d2343c91a8bab1d4a3eea009c8d7006e04a40b988d7002603f43bf86d10ba6194c1748631100e196c3c988fd24b226a2094c8070ca6235c01b81730c6204a407e877f0cb63c3419987c317ce1b0c4d4806103ea07040e190c9175504a6174805f0ba600f4094421f843e002c214421f8852087c346822501fa1dfc3a481730a9e0dbc02f41939b76064a112cf0d043f0894320821e844b089421480fd0efe1b44438822502f610a407e877f044e1d248808653174d089e31f821f843e08343a142258f2e10a431887308447465435d421f843e0cca054c6010151087e6f1822d001603f43bf87910c62196c18e84b8843b0a541d08b768437017c38485ef121108661b6805e842b0364695420f8952017a05fc0bf16c508362db820b89ce059a104c5730afa05720bec17d0511080e51589bb22fe277a0fecdff09b639aa0fbcb4500bd07ce5e68655179d03c68c180f083e3460c8064117a306045a03ad18300e9019e8c1806683df460c1ad41eda3060ea20f5d18304f907a68c1822483cb460c13741e3a30607c2054d1830151076e8c183628157460c05541cda30619ea011d1830045072e8c18ff882cb460c0b241c9a306123a0e3d1830df1) (ReplayFast.packedGroup 6 0x407e421d80020872062c00101890436000810c84a7000441640a7814e004a057c0af0025038e00080e284a300046c1418580020612127c00104bd07c600081f08497000446f40f5800203d2123c0010655090e00090a0801b004c000800c803b000400e423b8002098a11bc00105cd03ee00080fa82bf00040af4231800208c2119c0011aa108860008220838b0714009422d91c6004a114c0010961089e0008e36844b000418a421f80020e5210dc0010741085e00090568423000445242058a82004a0fdc001148907d67c8801283e73a5c00941ed9d76004a0efc00109fd075e00089e0839f000424541c3800227420dfc001057906f6000829a836f1f8400941a9800244da00bc001002d069e00090c4833b000448841998002075a0c9c0010fad05f64fd801282f300041494175941e004a0b6c92d002505ae000909a82cb00044ae41638faa004a0b0d0f7002505660008fb882ab133400941538c6a004a0a8c6290025053e3128012829b00040f9414b80022efa0a4c00117810516000833482870004198413f80022f6a09cc001029904be0008a6482570004534412980022bba08fc00104b1046600082f2822b18ec00941138c7a004a081c00115e504060008be081ff133c00940f780022da2079c55d19b503c6152807881df004c0008583003903b6000821681d3004c074808c81d700048cd40e98c763a0a073c04300e503960b5819e81c30fec0cb40df854a23c2046c04301dd00b6009800101be161c0018005099e1394179808d0bf6459c01640df80021e3400080130c4a000c00282f301190356000818f04a603d412c8e0a800b001402140cf91e2027447888cd10fa0a9449140bf854a399205cc29701ce32c2059c0010f1902b600087b88147000415c408d8cea004a03fc00102a101f615382a080f30004419401b82f6027407540018026006c31d8001003303646e540018002006405c887c8033004c00d863b0026006c000807300f2006469584631286059a03cc0130032006c31d8001000601cc03c83ab019901e6009801b0c7600040398d2b0032028c2c3894d086d01de0008023066101d60cd82108087000402140698b06004a023caf3049a2d4a021c78d0026010c0008039008e1f540118395042a036414b8e59099e0a6c03489e1013a037c72840698026010c01c80010046036402381870b0609644e8842f091638f40fd806384920392021c0010072010c88b8330808700e400987d500860a3a023c0130d62000401c821500c618942c1863d099e011c14d89e101b202747068e5102f20e345ab89d080c7004c01c80010d621f54023882d01b20eac72940478026000401c86b106621f54146804384e2035406d402380260da41368001007204e485780130c8209b488b80050c6e008c0018e0900ea011c323804303ee0664031860508a236e4034808d02ea0f242d140698026445c002864104da18dc0018075008e010c0fb8063004638242288fc90b0e36e40cc864700ee441482f806880ef0004476804680c7008c0e58d988087004c323864104da445c00286370046000401c806300ee139c15a894f083e010c36381ec80ef190421b915102da3c8c363849c80c7004c08c8175086d011e00991170c8209b400286370046000470481670ab608142c38705037a05746dc806300ee011c2f780c1003a439a023c0130c8209b40de8167000200e403e8069008e04a42ce8fb319f101de0008039056a10dc4a7841f22d20402031c0130c8209b488b80050c6e059c2ad85870e0a0574001807505ae150448c4061850e3eb202cc4e502a6004a01ec01309ca133c863802d8bde096c67c401397ce026c47580b90002004c001802d0f26052401e805909fa19541674059807a23ac0a480010f2602e40a281f501b240ba01ec01311d600f417e87c300021e4c27280b90c8223fc03c403da06e135c009858b11d600f4001862d0206002c01684470172018c0bb805904ae0a2456d86d509fa12240308224807b038401e806380021e4a01ec03d002600b447580b9000605dc20386d509120184112816509fa0b14320812903a21f0c8b8826080c305dc12481be807b00f40008243046e08ec12382bb00ed00f626b80010f26016403088eb017205dc0898406805b004c001812e80271e1c3c988eb007a004c32a815517ce02e4031821f03a204a4130802d0f85018e070801300c640dc169805917ce02e40bb869f019d018e01e80130caa0554169820d035223f402c825701b201fc0e7809b088a0864168403d84ce0b4c13f80130716038447e828311d6195436b8723007a08a403182510351018e68c820c807b004c1338280802705840318be7002605245f38787097223f411980e10b6600f40e1811f045a02e484986cf0136420422280ed01d20b6a009c0630f0e12e42738be7017223f41308013029208cc05681c3036e08b40a583e501360b1c0be40ad849612e412e889e80272f9c0a4809b04662f9c47e84e70026070c3c384b9088a03b4056814b044a193c05f40ad846612e405c825d15b5018e5f3800117ce23ac05c88fd047612e40a4823304ba026c222821900c60b440e1816500ff02b45f34063843247b200cc0a3111e000400d8063003218ec039821b00060334357807f014602cc276809b0ec245d414540b38002))) (q (q (ReplayFast.packedGroup 6 0x26a00dc0eb02550066000803904e60aac13a860300fe077c0ee80190416000401c82ab055a16cc049401989ba36bc49283d8802f000408a81f680170fa40b34001803602cc00f85870016000446980168017058c2ea4001803e0064059801d011e009401482170042007c00b80b3038a00040058043005602cc00f802100b609bc11380268053005c0e2800b0086063c706814101a1009600b81511119007601080b3002e007c2c38019038a002c02180251a52015c014805b016e38f4706801d0182034202dc017038a0004005838d00c500a600b81c50016093c08f8875016e043a012c0210166005c00f8587001634ac0a8822102ba00940d282b700ae059401440578002005c0e2800b008600ae66d80628053005c005826f0052016c02b8505012a08a2014c0b32122009e00c801701660714021898702ae0c5c0154025802e05b415f823d028900860598017003e161c0058d2b02c60544021857f0ae215dc014812d02ea0bd40d9823320c606ec15f401f8166058c03483ab016601a400b800b1a5600640e28043004a15742ac801f074600840e081b301ca09f200fc017016600942ac855d0036007c0348019038a002c021811f036603940cf827d06f602f43ee80f51c79009600b800b00c6000200fc069002e058c11a85350a6604ec00f809a8037005c05981630002002c0138d2b00ca01a41d68025003635740464025804a005c0a8818921f2078a032c017001634ac13b81c50086161c28e818300ca00a40d9817d039608bc0ac80cc80cb005c0e280010306161c005857f00c73574066405f813a086453e404d862e06fa014c017000202a42418420803f005c0058133209a0a2a00bc0170002010c00f8003091a00a4039804d019a060c344404d8002007c0aa888e8053007c0008155111e005c000801f091a010c0398d2b019a154c04081c8803f29c400b401b808601cc2c3855300bd005e0148069002e08ec026808d002e010c00d88cd04960194031801f1bce38f40a580b1167a33ac0648265195a000c06740638086092c0c789b91c19007e2db806f17661bec8f0801f0a3a44ea026c017111d00d60c78cdb0df5006e332801b006900b6124804c8037010c00d807900060534039925c803700b40148001094a018c034801b027d018e00b82a3111e023201ac661025100a600b802901ce10dc04680351c463da4092826f01060892014c065002e051c03284ef002e039c10a814300c606bc29f81ad085e06ac180808504de00a421f8ff30386033404a83fb02cd018e07382150342388c0a18001094a047c13781cf0386066c03180a6806b00d403d82a3079e314a03dcc6103362c4201ac26b016200d2032c01700fd00b602188ba802f0064000804301fe005c016801701b6069c128402d930e019418c802b816a02ec03c40178056005c0c88001008601cc07f8559071a02dc06081a9003a38f200bc02b002e0644000804300e6058c01680cd0d5e147c04d807b074e0eac00a80690afe0bd40d981a9040e0f4c0af8231000203fc7288e5b09fa048203dc04302c60e9c1d5806905ea15fc137870f036500ae000852702860004021807301fe058c03d80f3013e01a4137838d043e089c062802b1c19027e0a18163216e394c1298e4e80f70004046804300e6017c695816302a60792016c527000302cc03d8521005a047c0f5809f0146000414380fc8147039c71e400180020584051409f805a047c07381eb02c20eac04f81851eed027e07381eb02c20eac7cb800109fa026a03dc1eb011a036403d402d845a010c03981eb02c201ec04680010166161c08985fb005a08cc6c38243016e459c7278179043e083c13d402d83d601ec0468161075600b40598d2b0b0e0e8c1f9855d1286084a03dc16103d100b60eb8e5880030584021819d013e365400080b3045a044c0a7853f023e12842c383ab07461fec55c802d00f5027e000809f022617dc05c808d1b0e08dc10540b982c207ac021819d03d1027e0b080b8800307ac00081010cc6342a000c00103fa08e4116809f008606747ba8f7b035605a401490f502c20c2c1d6914912c2087a04fc1fd047208b40d58029220e03d40c58043033a161c0598329074609ec04f83f3011907f60fe800180860674711819b1c7a08b400041fd845a06b20a5cc57049a052a0f5c14f022503962e4914501ca345a0f4c1eb03d242dc72941eb9cb2047472841e9854e39620ebce53053a394204fc11d054e39447e88e52810709ac04140378596390401b80a68107087410d8b1480fb08940de81eb0e3d00de14e8e42800f00a403e83a71fe60264050803702c2001c32380b3040a12440f4817f245a0462003c02900fa0e9c04c809f01423fcc2bf80690006467401b8083004a007c0b380b30416026c28d91650792001c0c781d0800f075c003811d03fa39c2003ce6f1d023a2470280071b79074638f81d1023a384472081b11c4907466ea807908aa39b203ec0b3014207dc03e919d071e026401b81d080fb02840418003016614440fa4049809201f438f4209855608220ebce6d0072008c0eb42558c120b5c0da41d78286398c0a4c1bd013a075a023c079013a08640a440018002011a031c00100c502d60008324802702d40094031800200c40094037800200da026c0010099088e000822281fb) (ReplayFast.packedGroup 6 0x4ba00dc27f052a0052000c0370001006609a8000802f03640534011815e0002007c0d923d9003606c8fe68017000c03f867103e900262c38007800201a40038009170a032c08a800b00b2119c01d8eae8013000408a800b00b2000c004846503ee112c1d3400b8002001c0048069022a158c1c6805703ee15fc2b8800b001a38940078e41023e3f74127870f045608cc0f3802f1282397c71a8c75020a0a5414f8deb022e035a007c00d001201a4003838d00ae39b473980970bb206c47088dcf001e004472f400f800201a4003838d0012003402b8e73008a003c08a800b03ee053c2b1804f1ce209540e5808701ba37aa008c00100d2001c1c6800d1b9e00240078115001607dc009801101bd004e01c80768023000408a82f50232260c1d382a909d205bc67c400f8002003408a8069000e0e34737400d800204540048069000e0e340fb857f00ae003c00680111c9238b4745811f1fba093c387822b03ce00bc71d894102b63a041e2913517d50046006800901d10036004811d1baa115403c400b9a7634dc08e8d2e800f00040048069022a003400386010c0634ec69b8025023a07bc69781f92425001e000800d001204540058013002200e4002807f01da077c01984e70e2a25645ab80911b1a001c0ee8167000204542d7904d07fe0b0c015401582320002008c0010016003408a80ed00360044106800b00fd004e0008023001a045403f80ed003602dc008c9250029002e000800b0022008c08c40118002003403480130306002c34481a10586047c08a8119002201dc0db812300a215fc2bb823f212201f41604011800204641e5800480170004006801303420b0c08f8009022a002c00882b30091002e009800d00d203840c184ef00120d4c1d3800b0f8e005c86b814704e605bc102400b89de002c009c0010342047c006800900d204540fb857f002600e401a81d08027000408a800903ee330c0d0811f0232008c03b8a890b5e004c00c809900a2220c0a080b2803313bc08d40138002045400481f7048e3fec1ff400d80020454009800d0026431a004c0010012045444790e1000217bc0048013022a01640184009801217ba007c047049a1dcc62e8219191100264478009001e008400e400f80722d5c03b83ea801300048718069004e00240078039004601dc0a48e3e801f063c7058269037d0026000802721c601a4004818f001e00640df866318b628aa00ccd2701423a640188f3c801f000403480270012063c8718d270032003c79e4019820e1322007c00100d200644cf800f0aee028484b910921c6223c08a8119003a050406080ab11060ac400840098002438c69380191f9e15c403481150072001408b913f05220024720402780023f3c00c857700d20454077807901ea0274013818f001200e403b82a51e69009e00090e30afe000408a82a50e3d00660008fcf00d204540a78025004e05c424d889d00720acc1568019003a247c0d086f70116173c0c781950112071c036802a80630fc40b3402b80f20a9474f819880530bdc08581091e21009e0008005003a00848718fcf0052009c04d402980020014447801d0282046403481150306034c00840278002045401b80f501de01e40c280f1013a13f47d440258002045469d80311a5e0a74699402180d20684113809b014a0bd47f8401d8002223c27381191f9e04540fd8010803302844478019000204540508e99111e3f3c0fd8011023100662d7853900ba18fc0a78141037206842ed401783b2046a008c02500720084013800d0022007200acdd71b920a9407d4011802a03640088027007201a4010818f023e0544304801901aa00a416082c9018e15e42bf801706ce00ac0888daf040600fc02689da805700040dc805480530004010803900d2063c08f802880330004010803900d2063c08f801900530abc0204019804e223c0a080a1002200e40348021031e047c0a882c10592069402590910f5a40546d78228802b000401282090042047c01c8069012500460348039004a0084013800d031e047c0158011032e0fdc01440118002026401c8069031e047c0a880710032094409c8011002a0b2409882090afe126c229402b81320384061400d80b2456c2338387001a03846ab4027804201a4013802b1b1e23542258391007700ec006402b80d20e340108039031e047c2f78029802e15fc020402780d201fc26e8029001a07b2010c025004e008403f802b000600f2015c069004e00a603c838d00720a946eb805f1cdd009e01281a10b6e082c03f40259a76425468e4021800202cc01084e9039a079c034856302a20e340128057005219041398191041205fc16481db01e2009c0f082010235009e14a8026805302cc0108069071a015c01281cd03ce00ac02180290ae2014a02bc57700a717bc00b4043800201a401c81a5034608240b2864323e500a60b68941005100ae0a08151042205ac3b382c90c0606040ff80408053158c14a80f1004f38ec64c81051c590096059803900d2088c01280532121009605984e9004a046c0938cf8804b02cc300818100d2050427480390446019c0358201032a04f42f785110a51008603481ed21c2112c00990c723ee003200fc115000100760cc801b83ce1f6c00d811f048a372200dc7db003605dc06c82890dae1c8c03c82a5203e)) (q (ReplayFast.packedGroup 4 0xa9400f85c9021a16f47454003801e004c00f80bf0005001e001800f0026008c01c80070039000600081bc801f003c00080f0801f007c0568dd7017a000a005c2a5002e12847454005800a007c40a8fd10bbe42c2003c00f083627c2001c0790003007c02c8467003e01640058601000e0004236894303e1000630080b3000e00041d185868003180400881510016000c30481b5016605040f9809b0cfe001c00f811f000200a407a80fd09fa0a5c0304001803e001c00885870016047c3008151000618240da80b30cfe01640c28001070a33e2005c00b09da000c05980ff0319004600180050029003e0718128801b003400d85c10cb204a2006c021001a003c2b185bb023e161c861813721ea42ec1528297002201e4001818480230e74710400f8042007c2b185bb0b0e430c09b90f5217638b42b38010801b00e405685bb004200942e0801f0c36158c32c80f7001a05cc0bd813f026e205485d8367003205340018079013602f40074019850e0a5c73c400d8b76009407b863f003e158c00680f90d9e15942b388e70882009c09f81370a6642ec00c8e79052e0532013cd45001900960e985b100721fc4803832d03aa05948f940218b86064a00dc5c10cb2006c002800300f20a5403b802301c60076152801f1cc9006e32c801b0b82) (ReplayFast.packedGroup 2 0x3c01c8023000e007c0018001054a00240348011039e093400b800b023e14fc0068187000a01d47164011801e001c01c802300060004152801f00d2073c00882991c5a066c081800d0016090401681870e3d004600780390006008c0e780070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28176 : (runProg 6 (evenMask 217) (s28176,get4 s28176 0) p28176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h4 h12 h20 h64 h68 h74 h76 h80 h84 h94 h100 h103 h109 h116 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28176 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4292,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1112,(R Z5267 u127 127),Z1112,Z1112⟩,⟨Z1973,(R (R Z5669 u100 100) u120 120),Z1973,Z1973⟩,⟨(R u121 Z2959 121),(R (R Z6772 u4 4) u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4515,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5371,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2217,Z5770,Z2217,Z2217⟩,⟨Z3376,(R (R Z6870 u4 4) u68 68),Z3376,Z3376⟩⟩,⟨⟨(R Z647 u109 109),(R Z4707 u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5451 u100 100) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2425,(R Z5857 u120 120),Z2425,Z2425⟩,⟨Z3653,Z7220,Z3653,Z3653⟩⟩,⟨⟨Z897,Z5017,Z897,Z897⟩,⟨Z1744,(R Z5550 u127 127),Z1744,Z1744⟩,⟨Z2665,Z6424,Z2665,Z2665⟩,⟨Z3861,Z7708,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4342,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1143 7),(R (R Z5291 u109 109) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2036,(R (R Z5692 u100 100) u127 127),Z2036,Z2036⟩,⟨(R u57 Z3033 57),(R (R Z6807 u4 4) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4566,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1361,(R Z5390 u109 109),Z1361,Z1361⟩,⟨Z2240,(R Z5790 u109 109),Z2240,Z2240⟩,⟨Z3446,Z6956,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z719 7),(R Z4731 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1579,(R Z5470 u120 120),Z1579,Z1579⟩,⟨(R u80 Z2489 80),(R (R Z5976 u4 4) u68 68),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3712,Z7280,Z3712,Z3712⟩⟩,⟨⟨Z956,(R Z5050 u127 127),Z956,Z956⟩,⟨Z1790,(R Z5580 u127 127),Z1790,Z1790⟩,⟨Z2761,Z6600,Z2761,Z2761⟩,⟨Z4067,Z7767,Z4067,Z4067⟩⟩⟩,⟨⟨⟨Z88,Z4388,Z88,Z88⟩,⟨Z1182,Z5318,Z1182,Z1182⟩,⟨Z2083,Z5718,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6831 u4 4) u68 68),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z493,(R Z4620 u127 127),Z493,Z493⟩,⟨Z1389,(R (R Z5416 u120 120) u127 127),Z1389,Z1389⟩,⟨(R u12 Z2258 12),(R Z5811 u120 120),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3527,(R Z7050 u74 74),Z3527,Z3527⟩⟩,⟨⟨(R u80 Z788 80),Z4946,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u80 Z1640 80),(R Z5493 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2551 121),(R Z6032 u74 74),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3759,Z7518,Z3759,Z3759⟩⟩,⟨⟨Z1023,Z5209,Z1023,Z1023⟩,⟨Z1879,Z5602,Z1879,Z1879⟩,⟨Z2830,(R (R (R Z6732 u4 4) u68 68) u74 74),Z2830,Z2830⟩,Z4204⟩⟩,⟨⟨⟨Z267,(R Z4470 u100 100),Z267,Z267⟩,⟨(R (R Z1234 u84 84) u120 120),Z5346,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2167,(R Z5744 u120 120),Z2167,Z2167⟩,⟨(R u64 (R u62 Z3278 62) 64),(R (R Z6849 u4 4) u68 68),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u12 Z562 12),Z4667,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u12 Z1410 12),Z5433,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5834 u109 109) u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3579,(R Z7154 u74 74),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z843 65),(R Z4978 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z5514,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z6232,Z2611,Z2611⟩,⟨Z3806,Z7602,Z3806,Z3806⟩⟩,⟨⟨Z1073,(R Z5234 u127 127),Z1073,Z1073⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5646 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R (R Z6751 u4 4) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4304 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1121,Z5273,Z1121,Z1121⟩,⟨(R u7 Z1981 7),(R Z5673 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),(R (R Z6794 u4 4) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4531,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5376,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2222,(R Z5776 u120 120),Z2222,Z2222⟩,⟨Z3385,(R (R Z6878 u4 4) u68 68),Z3385,Z3385⟩⟩,⟨⟨Z652,Z4715,Z652,Z652⟩,⟨Z1487,Z5457,Z1487,Z1487⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),(R Z5863 u120 120),(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3671,Z7226,Z3671,Z3671⟩⟩,⟨⟨Z909,(R Z5021 u109 109),Z909,Z909⟩,⟨Z1757,(R Z5558 u127 127),Z1757,Z1757⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6456,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3875,Z7733,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4354,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),(R Z5297 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2044,(R (R Z5699 u100 100) u120 120),Z2044,Z2044⟩,⟨(R u121 Z3048 121),(R (R Z6812 u4 4) u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4580 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1368,Z5399,Z1368,Z1368⟩,⟨Z2244,Z5797,Z2244,Z2244⟩,⟨Z3456,Z6982,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z725 7),Z4927,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1584,Z5475,Z1584,Z1584⟩,⟨(R Z2501 u128 128),(R (R Z5990 u4 4) u68 68),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3718,Z7325,Z3718,Z3718⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5055 u120 120) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5584 u120 120),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2770,(R (R Z6714 u4 4) u68 68),Z2770,Z2770⟩,⟨Z4083,Z7812,Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4404,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z1195 20),(R Z5324 u120 120),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2112 121),(R Z5722 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z6835 u4 4) u68 68),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4644 u109 109),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1393,Z5421,Z1393,Z1393⟩,⟨Z2269,(R (R Z5815 u120 120) u127 127),Z2269,Z2269⟩,⟨Z3533,(R Z7084 u74 74),Z3533,Z3533⟩⟩,⟨⟨(R u80 Z800 80),Z4950,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u1 Z1663 1),(R Z5502 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6108 u74 74),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3776,Z7547,Z3776,Z3776⟩⟩,⟨⟨Z1047,Z5216,Z1047,Z1047⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z5614 u120 120),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z6737 u4 4) u68 68) u74 74),(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩,Z4227⟩⟩,⟨⟨⟨Z289,(R Z4478 u100 100),Z289,Z289⟩,⟨(R u57 Z1248 57),(R Z5351 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2186 u74 74),(R Z5752 u127 127),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3319,(R (R Z6856 u4 4) u68 68),Z3319,Z3319⟩⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u16 16),(R Z4671 u127 127),(R (R u12 (R Z572 u4 4) 12) u16 16),(R (R u12 (R Z572 u4 4) 12) u16 16)⟩,⟨(R u20 (R u12 Z1414 12) 20),Z5437,(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R u126 Z2390 126),Z5839,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3595,Z7175,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z851 65),(R Z4992 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1713,(R Z5518 u120 120),Z1713,Z1713⟩,⟨(R Z2634 u52 52),Z6256,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3823,Z7637,Z3823,Z3823⟩⟩,⟨⟨Z1077,Z5242,Z1077,Z1077⟩,⟨Z1956,(R (R Z5651 u120 120) u127 127),Z1956,Z1956⟩,⟨(R u57 Z2947 57),(R (R Z6755 u4 4) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4315,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1127 u94 94),Z5278,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1990 7),(R (R Z5680 u100 100) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6798 u4 4) u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4551 u127 127),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5380,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2226,(R Z5782 u127 127),Z2226,Z2226⟩,⟨Z3425,(R Z6895 u74 74),Z3425,Z3425⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4720 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1498 u94 94),(R Z5461 u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),(R Z5871 u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3679,Z7244,Z3679,Z3679⟩⟩,⟨⟨(R Z913 u84 84),(R Z5026 u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1761 u100 100),(R (R Z5565 u109 109) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2735,Z6500,Z2735,Z2735⟩,⟨Z3931,Z7745,Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4360 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1165 71),(R Z5307 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2053,(R (R Z5704 u100 100) u127 127),Z2053,Z2053⟩,⟨Z3071,(R (R Z6818 u4 4) u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),(R Z4591 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,(R Z5405 u120 120),Z1373,Z1373⟩,⟨Z2250,(R Z5801 u127 127),Z2250,Z2250⟩,⟨Z3505,Z6996,Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4933,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1601 u127 127),(R Z5480 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2535 121),(R (R Z6002 u4 4) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3735,Z7367,Z3735,Z3735⟩⟩,⟨⟨(R u20 Z971 20),Z5195,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1820,(R Z5588 u100 100),Z1820,Z1820⟩,⟨(R u126 Z2807 126),(R (R Z6720 u4 4) u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z4088,Z7833,Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4416,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1206,Z5336,Z1206,Z1206⟩,⟨(R u121 Z2125 121),Z5732,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3231,(R (R Z6840 u4 4) u68 68),Z3231,Z3231⟩⟩,⟨⟨(R Z540 u76 76),Z4651,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1398,Z5425,Z1398,Z1398⟩,⟨(R Z2289 u100 100),(R Z5819 u109 109),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3564,(R Z7091 u74 74),Z3564,Z3564⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z4956,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u1 Z1675 1),(R Z5506 u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2587 116),Z6172,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3783,Z7561,Z3783,Z3783⟩⟩,⟨⟨Z1054,Z5222,Z1054,Z1054⟩,⟨Z1924,(R Z5628 u109 109),Z1924,Z1924⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z6741 u4 4) u68 68) u74 74),(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩,Z4240⟩⟩,⟨⟨⟨Z294,(R Z4490 u100 100),Z294,Z294⟩,⟨(R u121 Z1271 121),(R Z5357 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,Z5757,Z2194,Z2194⟩,⟨Z3325,(R (R Z6860 u4 4) u68 68),Z3325,Z3325⟩⟩,⟨⟨Z620,Z4687,Z620,Z620⟩,⟨Z1433,Z5441,Z1433,Z1433⟩,⟨(R Z2396 u109 109),(R Z5844 u120 120),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3613,Z7203,Z3613,Z3613⟩⟩,⟨⟨Z859,(R (R Z5001 u100 100) u127 127),Z859,Z859⟩,⟨Z1725,(R (R Z5529 u100 100) u120 120),Z1725,Z1725⟩,⟨(R u116 Z2642 116),Z6280,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3830,Z7649,Z3830,Z3830⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5249 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1962,(R (R Z5655 u100 100) u109 109),Z1962,Z1962⟩,⟨(R u121 Z2951 121),(R (R Z6759 u4 4) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1135 7),(R Z5282 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R Z5688 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),(R (R Z6802 u4 4) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4560 u109 109),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1347,Z5384,Z1347,Z1347⟩,⟨Z2236,(R Z5786 u120 120),Z2236,Z2236⟩,⟨Z3437,Z6906,Z3437,Z3437⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4726 u120 120) u127 127),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1560,(R Z5465 u109 109),Z1560,Z1560⟩,⟨Z2482,(R (R (R Z5960 u4 4) u68 68) u74 74),Z2482,Z2482⟩,⟨Z3696,Z7262,Z3696,Z3696⟩⟩,⟨⟨(R u20 Z919 20),Z5040,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1768,(R Z5571 u127 127),Z1768,Z1768⟩,⟨(R (R Z2744 u54 54) u61 61),Z6576,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4059,Z7753,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4375 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1172 71),(R Z5312 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2078 u100 100) u103 103),Z5708,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3107,(R (R Z6824 u4 4) u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u12 Z452 12),Z4608,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1379,(R Z5411 u127 127),Z1379,Z1379⟩,⟨Z2254,(R Z5806 u127 127),Z2254,Z2254⟩,⟨Z3519,(R Z7041 u74 74),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z748 71),Z4939,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1605 u127 127),(R (R Z5487 u109 109) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2544 121),(R (R Z6014 u4 4) u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3754,Z7508,Z3754,Z3754⟩⟩,⟨⟨(R (R u20 Z992 20) u52 52),Z5201,(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨(R (R Z1842 u4 4) u52 52),(R (R Z5595 u100 100) u120 120),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R Z2821 u120 120),(R (R Z6725 u4 4) u68 68),(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R Z4111 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4459 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5342,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5736,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R Z6844 u4 4) u68 68),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z545,(R Z4662 u120 120),Z545,Z545⟩,⟨(R u20 Z1405 20),Z5429,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5828 u109 109),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3570,(R Z7127 u74 74),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z814 1),Z4966,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z5510,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2598 116),Z6200,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3789,Z7593,Z3789,Z3789⟩⟩,⟨⟨Z1064,(R Z5227 u109 109),Z1064,Z1064⟩,⟨Z1937,(R Z5637 u127 127),Z1937,Z1937⟩,⟨Z2888,(R (R (R Z6745 u4 4) u68 68) u74 74),Z2888,Z2888⟩,Z4248⟩⟩,⟨⟨⟨Z298,(R Z4507 u100 100),Z298,Z298⟩,⟨(R u121 Z1279 121),Z5363,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,(R Z5761 u109 109),Z2210,Z2210⟩,⟨Z3339,(R (R Z6865 u4 4) u68 68),Z3339,Z3339⟩⟩,⟨⟨Z628,(R Z4699 u120 120),Z628,Z628⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5446 u100 100) u109 109),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2407,(R Z5849 u127 127),Z2407,Z2407⟩,⟨Z3642,Z7212,Z3642,Z3642⟩⟩,⟨⟨(R u20 Z877 20),Z5012,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1732,Z5542,Z1732,Z1732⟩,⟨(R u116 Z2646 116),Z6404,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3841,Z7691,Z3841,Z3841⟩⟩,⟨⟨Z1103,(R (R Z5255 u100 100) u120 120),Z1103,Z1103⟩,⟨Z1968,(R (R Z5662 u100 100) u127 127),Z1968,Z1968⟩,⟨(R u121 Z2955 121),(R (R Z6767 u4 4) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4284 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4300,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1114,Z5268,Z1114,Z1114⟩,⟨Z1974,(R Z5670 u100 100),Z1974,Z1974⟩,⟨(R u121 Z2960 121),(R (R Z6774 u4 4) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4518,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5372 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2219,(R Z5771 u120 120),Z2219,Z2219⟩,⟨Z3378,(R (R Z6874 u4 4) u68 68),Z3378,Z3378⟩⟩,⟨⟨(R Z649 u109 109),(R Z4708 u127 127),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5453 u100 100) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2426,(R Z5860 u120 120),Z2426,Z2426⟩,⟨Z3654,Z7222,Z3654,Z3654⟩⟩,⟨⟨Z899,(R Z5018 u120 120),Z899,Z899⟩,⟨Z1746,(R Z5551 u109 109),Z1746,Z1746⟩,⟨(R u116 Z2694 116),Z6428,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3864,Z7714,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4343,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1145 7),Z5292,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,(R (R Z5695 u100 100) u120 120),Z2041,Z2041⟩,⟨(R u57 Z3034 57),(R (R Z6808 u4 4) u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4567,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1363,(R (R Z5394 u109 109) u120 120),Z1363,Z1363⟩,⟨Z2241,(R (R Z5793 u109 109) u120 120),Z2241,Z2241⟩,⟨Z3447,Z6972,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z720 7),(R Z4732 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1580,(R Z5472 u127 127),Z1580,Z1580⟩,⟨(R u80 Z2493 80),(R (R Z5980 u4 4) u68 68),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3713,Z7308,Z3713,Z3713⟩⟩,⟨⟨Z958,(R Z5051 u120 120),Z958,Z958⟩,⟨Z1791,(R Z5581 u120 120),Z1791,Z1791⟩,⟨Z2766,Z6664,Z2766,Z2766⟩,⟨Z4068,Z7772,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4391 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z1189 20),(R Z5319 u109 109),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u57 Z2086 57),Z5719,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3197 126),(R (R Z6832 u4 4) u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4623 u109 109),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1390,(R Z5417 u127 127),Z1390,Z1390⟩,⟨(R u12 Z2260 12),Z5812,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3528,(R Z7055 u74 74),Z3528,Z3528⟩⟩,⟨⟨(R u80 Z794 80),Z4947,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u80 Z1649 80),(R Z5496 u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2556,Z6036,Z2556,Z2556⟩,⟨Z3760,Z7528,Z3760,Z3760⟩⟩,⟨⟨Z1032,(R Z5210 u100 100),Z1032,Z1032⟩,⟨Z1893,Z5604,Z1893,Z1893⟩,⟨Z2836,(R (R (R Z6734 u4 4) u68 68) u74 74),Z2836,Z2836⟩,Z4211⟩⟩,⟨⟨⟨Z268,(R Z4472 u100 100),Z268,Z268⟩,⟨Z1235,Z5347,Z1235,Z1235⟩,⟨Z2173,(R Z5749 u127 127),Z2173,Z2173⟩,⟨(R u64 (R u62 Z3279 62) 64),(R (R Z6851 u4 4) u68 68),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R (R u12 (R Z567 u4 4) 12) u16 16),Z4668,(R (R u12 (R Z567 u4 4) 12) u16 16),(R (R u12 (R Z567 u4 4) 12) u16 16)⟩,⟨(R u20 (R u12 Z1411 12) 20),Z5434,(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5835 u109 109) u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3589,(R Z7155 u74 74),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z845 65),Z4981,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z5515,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6244,Z2613,Z2613⟩,⟨Z3808,Z7604,Z3808,Z3808⟩⟩,⟨⟨Z1074,Z5237,Z1074,Z1074⟩,⟨Z1951,(R Z5647 u120 120),Z1951,Z1951⟩,⟨(R u57 Z2941 57),(R (R Z6752 u4 4) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4308,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1123 u94 94),(R Z5274 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1984 7),(R (R Z5677 u100 100) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2964 121),(R (R Z6795 u4 4) u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4539,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1316,Z5377,Z1316,Z1316⟩,⟨Z2223,(R Z5778 u127 127),Z2223,Z2223⟩,⟨Z3386,(R (R Z6880 u4 4) u68 68),Z3386,Z3386⟩⟩,⟨⟨Z657,Z4716,Z657,Z657⟩,⟨(R Z1495 u94 94),Z5458,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2449 u103 103) u109 109),(R (R Z5867 u120 120) u127 127),(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3674,Z7227,Z3674,Z3674⟩⟩,⟨⟨Z910,Z5022,Z910,Z910⟩,⟨Z1758,(R Z5559 u109 109),Z1758,Z1758⟩,⟨(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),Z6460,(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120)⟩,⟨Z3881,Z7738,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4356,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1158 71),(R Z5300 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2047,(R (R Z5701 u100 100) u127 127),Z2047,Z2047⟩,⟨(R u121 Z3058 121),(R (R Z6813 u4 4) u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4586 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,(R Z5400 u120 120),Z1369,Z1369⟩,⟨Z2245,Z5798,Z2245,Z2245⟩,⟨Z3458,Z6988,Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4928,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1585,Z5476,Z1585,Z1585⟩,⟨(R u57 Z2509 57),(R (R Z5992 u4 4) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3719,Z7334,Z3719,Z3719⟩⟩,⟨⟨(R Z967 u84 84),(R Z5056 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1816 u100 100) u103 103),(R (R Z5585 u120 120) u127 127),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2771,(R (R Z6717 u4 4) u68 68),Z2771,Z2771⟩,⟨Z4084,Z7814,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4406,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z1199 20),(R Z5326 u127 127),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 Z2117 121),(R Z5724 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3219 64),(R (R Z6836 u4 4) u68 68),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z519,(R (R Z4645 u109 109) u127 127),Z519,Z519⟩,⟨Z1394,Z5422,Z1394,Z1394⟩,⟨Z2271,(R Z5816 u127 127),Z2271,Z2271⟩,⟨Z3534,(R Z7085 u74 74),Z3534,Z3534⟩⟩,⟨⟨(R u80 Z804 80),(R Z4951 u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u1 Z1666 1),(R Z5503 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6116 u74 74),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3778,Z7548,Z3778,Z3778⟩⟩,⟨⟨Z1050,Z5218,Z1050,Z1050⟩,⟨(R (R Z1921 u103 103) u109 109),(R Z5616 u127 127),(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨(R (R Z2873 u120 120) u127 127),(R (R (R Z6738 u4 4) u68 68) u74 74),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,Z4228⟩⟩,⟨⟨⟨Z290,(R (R Z4483 u100 100) u109 109),Z290,Z290⟩,⟨(R u121 Z1265 121),(R Z5352 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2187 u74 74),Z5754,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3320,(R (R Z6857 u4 4) u68 68),Z3320,Z3320⟩⟩,⟨⟨Z599,Z4679,Z599,Z599⟩,⟨Z1421,Z5438,Z1421,Z1421⟩,⟨(R u126 Z2391 126),(R Z5840 u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3596,Z7177,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4994 u100 100) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1714,Z5519,Z1714,Z1714⟩,⟨(R Z2635 u52 52),Z6268,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3824,Z7638,Z3824,Z3824⟩⟩,⟨⟨Z1079,(R Z5244 u120 120),Z1079,Z1079⟩,⟨Z1957,(R Z5652 u127 127),Z1957,Z1957⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6756 u4 4) u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4316,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1128 u94 94),Z5279,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1992 7),(R (R (R Z5684 u100 100) u109 109) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6799 u4 4) u68 68),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4554,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5381 u127 127),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2230,(R Z5783 u120 120),Z2230,Z2230⟩,⟨Z3428,Z6903,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4722 u120 120),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1553,Z5462,Z1553,Z1553⟩,⟨Z2454,(R (R Z5872 u120 120) u127 127),Z2454,Z2454⟩,⟨Z3689,Z7245,Z3689,Z3689⟩⟩,⟨⟨(R Z914 u84 84),(R Z5028 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1762 u100 100),Z5566,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6536,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3939,Z7747,Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4364,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1167 71),(R Z5309 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2054,(R (R Z5705 u100 100) u120 120),Z2054,Z2054⟩,⟨(R (R Z3095 u52 52) u58 58),(R (R Z6819 u4 4) u68 68),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z430 65),Z4594,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,Z5406,Z1375,Z1375⟩,⟨(R u12 Z2251 12),Z5802,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3509,(R Z7037 u74 74),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z742 71),(R Z4934 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1602 u127 127),(R Z5481 u109 109),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2538 121),(R (R Z6004 u4 4) u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3737,Z7489,Z3737,Z3737⟩⟩,⟨⟨(R u20 Z972 20),(R Z5196 u100 100),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1823,(R Z5589 u100 100),Z1823,Z1823⟩,⟨(R u126 Z2815 126),(R (R Z6721 u4 4) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4091 u109 109),Z7834,(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4420 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1210,(R Z5337 u120 120),Z1210,Z1210⟩,⟨(R Z2131 u109 109),Z5733,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R (R Z6841 u4 4) u68 68),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R Z541 u76 76),Z4652,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u20 (R u12 Z1402 12) 20),Z5426,(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5820 u109 109) u120 120),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3566,(R Z7103 u74 74),Z3566,Z3566⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z4957,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u65 Z1689 65),(R (R Z5507 u120 120) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2589 116),Z6188,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3784,Z7568,Z3784,Z3784⟩⟩,⟨⟨Z1056,(R Z5223 u100 100),Z1056,Z1056⟩,⟨Z1925,(R (R Z5629 u109 109) u120 120),Z1925,Z1925⟩,⟨(R (R Z2877 u103 103) u127 127),(R (R (R Z6742 u4 4) u68 68) u74 74),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,(R Z4243 u120 120)⟩⟩,⟨⟨⟨Z295,(R Z4494 u100 100),Z295,Z295⟩,⟨(R u121 Z1274 121),(R Z5358 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2196,(R Z5758 u120 120),Z2196,Z2196⟩,⟨Z3326,(R (R Z6862 u4 4) u68 68),Z3326,Z3326⟩⟩,⟨⟨Z621,Z4688,Z621,Z621⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5442 u127 127),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2401,(R Z5846 u127 127),Z2401,Z2401⟩,⟨Z3620,Z7204,Z3620,Z3620⟩⟩,⟨⟨Z864,Z5002,Z864,Z864⟩,⟨Z1726,(R (R Z5531 u100 100) u127 127),Z1726,Z1726⟩,⟨(R u116 Z2643 116),Z6284,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3833,Z7651,Z3833,Z3833⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R Z5250 u100 100) u109 109),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1963,(R Z5656 u100 100),Z1963,Z1963⟩,⟨(R u121 Z2952 121),(R (R Z6760 u4 4) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4331,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1137 7),(R Z5285 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z5689 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),(R (R Z6803 u4 4) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4562,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1349,Z5385,Z1349,Z1349⟩,⟨Z2237,(R (R Z5787 u120 120) u127 127),Z2237,Z2237⟩,⟨Z3439,Z6918,Z3439,Z3439⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z4727 u120 120) u127 127),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1566,Z5467,Z1566,Z1566⟩,⟨(R u80 Z2484 80),(R (R Z5962 u4 4) u68 68),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3707,Z7264,Z3707,Z3707⟩⟩,⟨⟨(R u20 Z926 20),(R Z5041 u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1773,(R Z5576 u127 127),Z1773,Z1773⟩,⟨(R Z2745 u61 61),Z6580,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z4060,Z7754,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4383,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1174 71),(R Z5315 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z5710,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R u116 Z3117 116),(R (R Z6825 u4 4) u68 68),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4610 u120 120),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1384,(R Z5412 u120 120),Z1384,Z1384⟩,⟨(R u12 Z2255 12),Z5807,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3521,(R Z7044 u74 74),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z749 71),(R Z4940 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,Z5490,Z1606,Z1606⟩,⟨(R u121 Z2547 121),(R (R Z6016 u4 4) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3756,Z7512,Z3756,Z3756⟩⟩,⟨⟨(R (R u20 (R Z994 u4 4) 20) u52 52),(R Z5205 u120 120),(R (R u20 (R Z994 u4 4) 20) u52 52),(R (R u20 (R Z994 u4 4) 20) u52 52)⟩,⟨(R (R Z1843 u4 4) u52 52),(R (R Z5597 u100 100) u127 127),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨Z2825,(R (R Z6726 u4 4) u68 68),Z2825,Z2825⟩,Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4464,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5343,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5737 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R (R Z6845 u4 4) u68 68),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u12 Z549 12),(R Z4663 u120 120),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u12 Z1406 12),(R Z5430 u127 127),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2310,(R (R Z5829 u109 109) u120 120),Z2310,Z2310⟩,⟨Z3572,(R Z7132 u74 74),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z823 1),Z4969,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z5511,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2599 116),Z6212,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3801,Z7596,Z3801,Z3801⟩⟩,⟨⟨Z1067,Z5229,Z1067,Z1067⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5640 u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u64 Z2898 64),(R (R (R Z6747 u4 4) u68 68) u74 74),(R u64 Z2898 64),(R u64 Z2898 64)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4508 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1280 121),Z5366,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,(R (R Z5767 u109 109) u127 127),Z2212,Z2212⟩,⟨Z3372,(R (R Z6866 u4 4) u68 68),Z3372,Z3372⟩⟩,⟨⟨Z631,(R Z4700 u120 120),Z631,Z631⟩,⟨Z1447,(R Z5447 u100 100),Z1447,Z1447⟩,⟨Z2412,(R Z5850 u120 120),Z2412,Z2412⟩,⟨Z3644,Z7217,Z3644,Z3644⟩⟩,⟨⟨(R u20 Z879 20),(R Z5013 u109 109),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1734,Z5544,Z1734,Z1734⟩,⟨(R u116 Z2647 116),Z6408,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3854,Z7693,Z3854,Z3854⟩⟩,⟨⟨Z1105,(R (R Z5257 u100 100) u127 127),Z1105,Z1105⟩,⟨Z1969,(R Z5663 u100 100),Z1969,Z1969⟩,⟨(R u121 Z2956 121),(R (R Z6768 u4 4) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4286⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4302 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1115,(R Z5269 u109 109),Z1115,Z1115⟩,⟨Z1975,(R (R Z5671 u100 100) u127 127),Z1975,Z1975⟩,⟨(R u121 Z2961 121),(R (R Z6775 u4 4) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4523 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1312 u58 58),(R Z5374 u109 109),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2220,Z5772,Z2220,Z2220⟩,⟨Z3382,(R (R Z6875 u4 4) u68 68),Z3382,Z3382⟩⟩,⟨⟨(R Z650 u109 109),(R Z4711 u120 120),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1484,Z5454,Z1484,Z1484⟩,⟨Z2427,(R (R Z5861 u120 120) u127 127),Z2427,Z2427⟩,⟨Z3658,Z7223,Z3658,Z3658⟩⟩,⟨⟨Z907,Z5019,Z907,Z907⟩,⟨Z1755,Z5555,Z1755,Z1755⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6448,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,⟨Z3866,Z7715,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4344,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),Z5294,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,(R (R Z5697 u100 100) u127 127),Z2042,Z2042⟩,⟨(R u121 Z3046 121),(R (R Z6810 u4 4) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,(R Z4578 u120 120),Z387,Z387⟩,⟨Z1364,(R (R Z5396 u109 109) u127 127),Z1364,Z1364⟩,⟨Z2242,(R (R Z5795 u109 109) u127 127),Z2242,Z2242⟩,⟨Z3449,Z6976,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z722 7),Z4921,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1581,(R Z5473 u109 109),Z1581,Z1581⟩,⟨(R u80 Z2495 80),(R (R Z5984 u4 4) u68 68),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3715,Z7309,Z3715,Z3715⟩⟩,⟨⟨Z961,(R Z5053 u127 127),Z961,Z961⟩,⟨Z1805,Z5582,Z1805,Z1805⟩,⟨Z2767,Z6672,Z2767,Z2767⟩,⟨(R Z4076 u100 100),Z7793,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4392 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z1193 20),Z5321,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2089 57),Z5720,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),(R (R Z6833 u4 4) u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4627 u109 109),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1391,(R Z5419 u100 100),Z1391,Z1391⟩,⟨(R u12 Z2261 12),(R Z5813 u127 127),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3530,(R Z7082 u74 74),Z3530,Z3530⟩⟩,⟨⟨(R u80 Z798 80),Z4948,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5498 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2560,Z6064,Z2560,Z2560⟩,⟨Z3763,Z7539,Z3763,Z3763⟩⟩,⟨⟨Z1044,Z5212,Z1044,Z1044⟩,⟨Z1894,(R Z5607 u127 127),Z1894,Z1894⟩,⟨Z2850,(R (R (R Z6735 u4 4) u68 68) u74 74),Z2850,Z2850⟩,Z4216⟩⟩,⟨⟨⟨Z269,(R Z4474 u100 100),Z269,Z269⟩,⟨(R u57 Z1239 57),(R Z5349 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2183,(R Z5750 u120 120),Z2183,Z2183⟩,⟨(R u64 (R u62 Z3280 62) 64),(R (R Z6852 u4 4) u68 68),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R (R u12 Z569 12) u16 16),(R Z4669 u127 127),(R (R u12 Z569 12) u16 16),(R (R u12 Z569 12) u16 16)⟩,⟨(R u20 Z1412 20),(R Z5435 u109 109),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u126 Z2386 126),(R (R (R Z5836 u109 109) u120 120) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3593,(R Z7163 u74 74),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z847 65),(R Z4990 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,Z5516,Z1706,Z1706⟩,⟨Z2626,Z6248,Z2626,Z2626⟩,⟨Z3809,Z7607,Z3809,Z3809⟩⟩,⟨⟨Z1075,Z5238,Z1075,Z1075⟩,⟨Z1952,(R Z5649 u127 127),Z1952,Z1952⟩,⟨(R u57 Z2945 57),(R (R Z6753 u4 4) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4267 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4310 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1124 u94 94),(R Z5276 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1986 7),(R Z5678 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6796 u4 4) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4542 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1336 u94 94),Z5378,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2224,Z5779,Z2224,Z2224⟩,⟨Z3388,(R (R Z6882 u4 4) u68 68),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4718 u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1496 u94 94),Z5459,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),(R Z5869 u120 120),(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3675,Z7238,Z3675,Z3675⟩⟩,⟨⟨(R Z911 u84 84),Z5023,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1759 u100 100),(R Z5562 u109 109),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),Z6492,(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120)⟩,⟨Z3915,Z7742,Z3915,Z3915⟩⟩⟩,⟨⟨⟨Z35,(R Z4358 u120 120),Z35,Z35⟩,⟨(R u71 Z1161 71),(R Z5302 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2049,(R (R Z5702 u100 100) u120 120),Z2049,Z2049⟩,⟨(R u121 Z3059 121),(R (R Z6814 u4 4) u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4587 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,Z5401,Z1370,Z1370⟩,⟨(R u12 Z2246 12),(R Z5799 u120 120),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3500,Z6993,Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4931,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1590,Z5477,Z1590,Z1590⟩,⟨(R u57 Z2512 57),(R (R Z5996 u4 4) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3722,Z7346,Z3722,Z3722⟩⟩,⟨⟨(R Z968 u84 84),Z5193,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1817 u103 103),(R Z5586 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u126 Z2803 126),(R (R Z6718 u4 4) u68 68),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z4086,Z7827,Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4408,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z1200 20),Z5330,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2119 121),(R Z5725 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3220 64),(R (R Z6838 u4 4) u68 68),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z535,(R (R Z4648 u109 109) u127 127),Z535,Z535⟩,⟨(R u20 Z1396 20),(R Z5423 u109 109),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2274,(R Z5817 u109 109),Z2274,Z2274⟩,⟨Z3550,(R Z7086 u74 74),Z3550,Z3550⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z4952,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u1 Z1672 1),Z5504,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6124 u74 74),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3780,Z7549,Z3780,Z3780⟩⟩,⟨⟨Z1051,(R Z5219 u120 120),Z1051,Z1051⟩,⟨(R Z1922 u109 109),(R Z5622 u120 120),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R (R Z2874 u103 103) u120 120),(R (R (R Z6739 u4 4) u68 68) u74 74),(R (R Z2874 u103 103) u120 120),(R (R Z2874 u103 103) u120 120)⟩,Z4231⟩⟩,⟨⟨⟨Z291,(R Z4486 u100 100),Z291,Z291⟩,⟨(R u121 Z1268 121),(R Z5353 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2188 u74 74),Z5755,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3321,(R (R Z6858 u4 4) u68 68),Z3321,Z3321⟩⟩,⟨⟨Z609,(R Z4683 u120 120),Z609,Z609⟩,⟨Z1424,Z5439,Z1424,Z1424⟩,⟨(R u126 Z2393 126),Z5841,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3610,Z7179,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z854 65),(R Z4995 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,(R Z5521 u100 100),Z1723,Z1723⟩,⟨(R Z2637 u52 52),Z6272,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3827,Z7639,Z3827,Z3827⟩⟩,⟨⟨Z1082,(R Z5246 u127 127),Z1082,Z1082⟩,⟨Z1959,(R Z5653 u100 100),Z1959,Z1959⟩,⟨(R u121 Z2949 121),(R (R Z6757 u4 4) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4322 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,Z5280,Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R (R (R Z5686 u100 100) u109 109) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3019 57),(R (R Z6800 u4 4) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4555,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,(R Z5382 u109 109),Z1341,Z1341⟩,⟨Z2232,Z5784,Z2232,Z2232⟩,⟨Z3433,Z6904,Z3433,Z3433⟩⟩,⟨⟨(R u80 Z680 80),(R Z4723 u120 120),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1554,(R Z5463 u127 127),Z1554,Z1554⟩,⟨(R (R Z2476 u16 16) u46 46),(R (R Z5956 u4 4) u68 68),(R (R Z2476 u16 16) u46 46),(R (R Z2476 u16 16) u46 46)⟩,⟨Z3690,Z7248,Z3690,Z3690⟩⟩,⟨⟨(R Z916 u84 84),(R Z5029 u109 109),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1764 u100 100),Z5568,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6556,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3947,Z7750,Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4366 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1169 71),(R Z5310 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,(R (R (R Z5706 u100 100) u120 120) u127 127),Z2071,Z2071⟩,⟨(R u116 Z3105 116),(R (R Z6821 u4 4) u68 68),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4595,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1376,(R Z5407 u127 127),Z1376,Z1376⟩,⟨(R u12 Z2252 12),Z5803,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3512,(R Z7039 u74 74),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z745 71),Z4937,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1603 u127 127),(R Z5484 u109 109),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2541 121),(R (R Z6008 u4 4) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3738,Z7502,Z3738,Z3738⟩⟩,⟨⟨(R u20 Z975 20),Z5198,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1829,(R Z5591 u100 100),Z1829,Z1829⟩,⟨(R u126 Z2816 126),(R (R Z6723 u4 4) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4448,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,(R Z5339 u127 127),Z1222,Z1222⟩,⟨Z2151,Z5734,Z2151,Z2151⟩,⟨(R u64 (R u62 Z3266 62) 64),(R (R Z6842 u4 4) u68 68),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R Z543 u76 76),Z4654,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u20 Z1403 20),Z5427,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z5822 u109 109) u127 127),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3568,(R Z7107 u74 74),Z3568,Z3568⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z4963 u120 120),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u65 Z1692 65),(R Z5508 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2590 116),Z6192,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3786,Z7577,Z3786,Z3786⟩⟩,⟨⟨Z1058,Z5225,Z1058,Z1058⟩,⟨Z1928,(R (R Z5631 u109 109) u127 127),Z1928,Z1928⟩,⟨(R u64 Z2886 64),(R (R (R Z6743 u4 4) u68 68) u74 74),(R u64 Z2886 64),(R u64 Z2886 64)⟩,(R Z4244 u120 120)⟩⟩,⟨⟨⟨Z296,(R (R Z4502 u100 100) u120 120),Z296,Z296⟩,⟨(R u121 Z1276 121),(R (R Z5360 u100 100) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,Z5759,Z2198,Z2198⟩,⟨Z3328,(R (R Z6863 u4 4) u68 68),Z3328,Z3328⟩⟩,⟨⟨Z625,(R Z4691 u127 127),Z625,Z625⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5443 u100 100),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2402,(R Z5847 u120 120),Z2402,Z2402⟩,⟨Z3632,Z7207,Z3632,Z3632⟩⟩,⟨⟨(R u20 Z866 20),Z5005,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1727,(R Z5539 u120 120),Z1727,Z1727⟩,⟨(R u116 Z2644 116),Z6292,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3835,Z7688,Z3835,Z3835⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5251 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1965,(R Z5659 u100 100),Z1965,Z1965⟩,⟨(R u121 Z2953 121),(R (R Z6761 u4 4) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4339 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1139 7),(R Z5286 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,(R (R Z5690 u100 100) u120 120),Z2030,Z2030⟩,⟨(R u57 Z3031 57),(R (R Z6805 u4 4) u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4563,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1355,(R Z5387 u120 120),Z1355,Z1355⟩,⟨Z2238,(R Z5788 u127 127),Z2238,Z2238⟩,⟨Z3441,Z6949,Z3441,Z3441⟩⟩,⟨⟨Z705,(R (R Z4728 u120 120) u127 127),Z705,Z705⟩,⟨Z1574,Z5468,Z1574,Z1574⟩,⟨Z2485,(R (R Z5964 u4 4) u68 68),Z2485,Z2485⟩,⟨Z3708,Z7267,Z3708,Z3708⟩⟩,⟨⟨Z943,(R Z5046 u127 127),Z943,Z943⟩,⟨Z1787,Z5577,Z1787,Z1787⟩,⟨Z2749,Z6584,Z2749,Z2749⟩,⟨Z4063,Z7756,Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4384,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1175 71),Z5316,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5714 u120 120),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R Z3120 u128 128),(R (R Z6829 u4 4) u68 68),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4618 u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1386,(R Z5414 u127 127),Z1386,Z1386⟩,⟨Z2256,(R Z5808 u120 120),Z2256,Z2256⟩,⟨Z3522,(R Z7047 u74 74),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z751 71),Z4943,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1637,(R Z5491 u120 120),Z1637,Z1637⟩,⟨(R u121 Z2548 121),(R (R Z6020 u4 4) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3757,Z7514,Z3757,Z3757⟩⟩,⟨⟨(R (R u20 (R Z995 u4 4) 20) u52 52),(R Z5207 u127 127),(R (R u20 (R Z995 u4 4) 20) u52 52),(R (R u20 (R Z995 u4 4) 20) u52 52)⟩,⟨(R (R Z1844 u4 4) u52 52),Z5599,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨Z2826,(R (R Z6727 u4 4) u68 68),Z2826,Z2826⟩,Z4192⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4466 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1232 u120 120),(R Z5344 u109 109),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5740 u120 120),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (R Z6847 u4 4) u68 68),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4664 u120 120),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u20 (R u12 Z1408 12) 20),(R Z5431 u100 100),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5831 u109 109) u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3574,(R Z7133 u74 74),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z828 1),Z4975,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1700 65),Z5512,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2602 116),Z6220,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3803,Z7598,Z3803,Z3803⟩⟩,⟨⟨Z1070,Z5231,Z1070,Z1070⟩,⟨(R Z1946 u46 46),(R Z5642 u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2901 u52 52) u54 54),(R (R Z6748 u4 4) u68 68),(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z4510 u100 100) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1282,Z5367,Z1282,Z1282⟩,⟨Z2213,Z5768,Z2213,Z2213⟩,⟨Z3373,(R (R Z6868 u4 4) u68 68),Z3373,Z3373⟩⟩,⟨⟨Z637,Z4702,Z637,Z637⟩,⟨Z1458,(R Z5448 u100 100),Z1458,Z1458⟩,⟨Z2413,(R (R Z5851 u120 120) u127 127),Z2413,Z2413⟩,⟨Z3645,Z7218,Z3645,Z3645⟩⟩,⟨⟨Z882,Z5015,Z882,Z882⟩,⟨Z1735,Z5547,Z1735,Z1735⟩,⟨(R u116 Z2648 116),Z6412,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3858,Z7696,Z3858,Z3858⟩⟩,⟨⟨Z1108,Z5261,Z1108,Z1108⟩,⟨Z1971,(R Z5665 u100 100),Z1971,Z1971⟩,⟨(R u121 Z2957 121),(R (R Z6769 u4 4) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4288⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4303 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1118,Z5271,Z1118,Z1118⟩,⟨Z1976,(R (R Z5672 u100 100) u109 109),Z1976,Z1976⟩,⟨(R u121 Z2962 121),(R (R Z6793 u4 4) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4530,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5375,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2221,(R Z5773 u127 127),Z2221,Z2221⟩,⟨Z3384,(R (R Z6877 u4 4) u68 68),Z3384,Z3384⟩⟩,⟨⟨(R Z651 u109 109),(R Z4712 u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1485,Z5455,Z1485,Z1485⟩,⟨Z2434,(R Z5862 u127 127),Z2434,Z2434⟩,⟨Z3668,Z7224,Z3668,Z3668⟩⟩,⟨⟨Z908,(R Z5020 u127 127),Z908,Z908⟩,⟨Z1756,(R Z5556 u120 120),Z1756,Z1756⟩,⟨(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),Z6452,(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120)⟩,⟨Z3868,Z7727,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4348,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),(R Z5295 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2043,(R Z5698 u100 100),Z2043,Z2043⟩,⟨(R u121 Z3047 121),(R (R Z6811 u4 4) u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4579 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1365,Z5397,Z1365,Z1365⟩,⟨Z2243,Z5796,Z2243,Z2243⟩,⟨Z3454,Z6978,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z723 7),Z4922,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1582,Z5474,Z1582,Z1582⟩,⟨(R u80 Z2498 80),(R (R Z5988 u4 4) u68 68),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3716,Z7311,Z3716,Z3716⟩⟩,⟨⟨(R Z964 u84 84),(R Z5054 u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5583 u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2769,(R (R (R Z6713 u4 4) u68 68) u74 74),Z2769,Z2769⟩,⟨Z4082,Z7808,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4396,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z1194 20),Z5323,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u57 Z2095 57),Z5721,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3207 126),(R (R Z6834 u4 4) u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4635 u109 109),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1392,Z5420,Z1392,Z1392⟩,⟨(R u12 Z2262 12),(R Z5814 u120 120),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3531,(R Z7083 u74 74),Z3531,Z3531⟩⟩,⟨⟨(R u80 Z799 80),(R Z4949 u120 120),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1659,(R Z5500 u120 120),Z1659,Z1659⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6104 u74 74),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3775,Z7543,Z3775,Z3775⟩⟩,⟨⟨Z1046,Z5213,Z1046,Z1046⟩,⟨Z1903,Z5608,Z1903,Z1903⟩,⟨Z2864,(R (R (R Z6736 u4 4) u68 68) u74 74),Z2864,Z2864⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨Z270,(R Z4475 u100 100),Z270,Z270⟩,⟨(R u57 Z1242 57),Z5350,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2185 u74 74),(R (R Z5751 u120 120) u127 127),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3318,(R (R Z6855 u4 4) u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u12 (R Z570 u4 4) 12),(R Z4670 u127 127),(R u12 (R Z570 u4 4) 12),(R u12 (R Z570 u4 4) 12)⟩,⟨(R u12 Z1413 12),Z5436,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u126 Z2388 126),(R (R Z5837 u109 109) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3594,(R Z7167 u74 74),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z849 65),(R Z4991 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z5517,Z1712,Z1712⟩,⟨Z2632,Z6252,Z2632,Z2632⟩,⟨Z3818,Z7633,Z3818,Z3818⟩⟩,⟨⟨Z1076,Z5241,Z1076,Z1076⟩,⟨Z1954,(R Z5650 u120 120),Z1954,Z1954⟩,⟨(R u57 Z2946 57),(R (R Z6754 u4 4) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4311 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1126 u94 94),(R Z5277 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1987 7),(R (R Z5679 u100 100) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6797 u4 4) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4543 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5379 u120 120),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2225,(R Z5780 u120 120),Z2225,Z2225⟩,⟨Z3390,(R Z6889 u74 74),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4719 u127 127),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1497 u94 94),Z5460,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2452 u103 103) u127 127),(R (R Z5870 u120 120) u127 127),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3677,Z7241,Z3677,Z3677⟩⟩,⟨⟨(R Z912 u84 84),Z5024,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1760 u100 100),(R (R Z5563 u109 109) u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2719,Z6496,Z2719,Z2719⟩,⟨(R Z3927 u100 100),Z7743,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4359 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1163 71),(R Z5304 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,(R Z5703 u100 100),Z2052,Z2052⟩,⟨(R u121 Z3060 121),(R (R Z6817 u4 4) u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4590 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,(R Z5402 u127 127),Z1372,Z1372⟩,⟨(R u12 Z2249 12),Z5800,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3501,Z6995,Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4932,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1591,(R Z5478 u120 120),Z1591,Z1591⟩,⟨(R u57 Z2518 57),(R (R Z6000 u4 4) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3733,Z7350,Z3733,Z3733⟩⟩,⟨⟨Z969,Z5194,Z969,Z969⟩,⟨Z1819,(R Z5587 u100 100),Z1819,Z1819⟩,⟨(R u126 Z2806 126),(R (R Z6719 u4 4) u68 68),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z4087,Z7831,Z4087,Z4087⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4412 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z1201 20),Z5331,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u121 Z2123 121),(R (R Z5731 u109 109) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3221 64),(R (R Z6839 u4 4) u68 68),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z538,Z4650,Z538,Z538⟩,⟨(R u12 Z1397 12),Z5424,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2280,(R Z5818 u109 109),Z2280,Z2280⟩,⟨Z3563,(R Z7088 u74 74),Z3563,Z3563⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z4953,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u1 Z1674 1),(R Z5505 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6128 u74 74),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3782,Z7558,Z3782,Z3782⟩⟩,⟨⟨Z1053,(R Z5221 u127 127),Z1053,Z1053⟩,⟨(R (R Z1923 u103 103) u109 109),(R Z5624 u127 127),(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨(R (R (R Z2875 u103 103) u120 120) u127 127),(R (R (R Z6740 u4 4) u68 68) u74 74),(R (R (R Z2875 u103 103) u120 120) u127 127),(R (R (R Z2875 u103 103) u120 120) u127 127)⟩,Z4239⟩⟩,⟨⟨⟨Z293,(R Z4488 u100 100),Z293,Z293⟩,⟨(R u121 Z1270 121),(R Z5356 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z5756,Z2189,Z2189⟩,⟨Z3322,(R (R Z6859 u4 4) u68 68),Z3322,Z3322⟩⟩,⟨⟨Z615,(R Z4684 u120 120),Z615,Z615⟩,⟨Z1427,(R Z5440 u120 120),Z1427,Z1427⟩,⟨(R u126 Z2394 126),(R Z5842 u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3611,Z7185,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4999 u100 100) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1724,(R Z5525 u100 100),Z1724,Z1724⟩,⟨(R u116 Z2640 116),Z6276,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3828,Z7648,Z3828,Z3828⟩⟩,⟨⟨Z1088,(R Z5248 u100 100),Z1088,Z1088⟩,⟨Z1961,(R Z5654 u100 100),Z1961,Z1961⟩,⟨(R u121 Z2950 121),(R (R Z6758 u4 4) u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4323 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1132 7),Z5281,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z5687 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),(R (R Z6801 u4 4) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4559 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1346,Z5383,Z1346,Z1346⟩,⟨Z2233,(R Z5785 u127 127),Z2233,Z2233⟩,⟨Z3434,Z6905,Z3434,Z3434⟩⟩,⟨⟨(R u80 Z682 80),(R Z4724 u120 120),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1557,Z5464,Z1557,Z1557⟩,⟨Z2481,(R (R (R Z5958 u4 4) u68 68) u74 74),Z2481,Z2481⟩,⟨Z3691,Z7256,Z3691,Z3691⟩⟩,⟨⟨Z917,(R (R Z5035 u109 109) u127 127),Z917,Z917⟩,⟨Z1765,(R Z5569 u120 120),Z1765,Z1765⟩,⟨(R (R Z2743 u54 54) u61 61),Z6560,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z4058,Z7751,Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4368 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1171 71),(R (R Z5311 u120 120) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R Z5707 u100 100) u127 127),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u116 Z3106 116),(R (R Z6822 u4 4) u68 68),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z436 u74 74),Z4598,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1378,(R Z5409 u120 120),Z1378,Z1378⟩,⟨Z2253,(R Z5804 u120 120),Z2253,Z2253⟩,⟨Z3515,(R Z7040 u74 74),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z746 71),Z4938,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1604 u127 127),(R (R Z5485 u109 109) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2542 121),(R (R Z6012 u4 4) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3741,Z7503,Z3741,Z3741⟩⟩,⟨⟨(R u20 Z981 20),Z5199,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R Z1839 u52 52),(R Z5592 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2818 126),(R (R Z6724 u4 4) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4096⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4458 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5340 u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5735 u120 120),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z6843 u4 4) u68 68),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z544 u76 76),Z4659,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u12 Z1404 12),(R Z5428 u120 120),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z5827 u109 109) u127 127),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3569,(R Z7122 u74 74),Z3569,Z3569⟩⟩,⟨⟨Z811,(R Z4965 u127 127),Z811,Z811⟩,⟨(R u65 Z1694 65),(R Z5509 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,Z6196,Z2596,Z2596⟩,⟨Z3787,Z7591,Z3787,Z3787⟩⟩,⟨⟨Z1060,Z5226,Z1060,Z1060⟩,⟨Z1931,(R Z5635 u120 120),Z1931,Z1931⟩,⟨(R u64 Z2887 64),(R (R (R Z6744 u4 4) u68 68) u74 74),(R u64 Z2887 64),(R u64 Z2887 64)⟩,Z4247⟩⟩,⟨⟨⟨Z297,(R (R Z4503 u100 100) u120 120),Z297,Z297⟩,⟨(R u121 Z1277 121),(R (R Z5362 u100 100) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,(R Z5760 u127 127),Z2207,Z2207⟩,⟨Z3337,(R (R Z6864 u4 4) u68 68),Z3337,Z3337⟩⟩,⟨⟨Z626,(R Z4698 u120 120),Z626,Z626⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5444 u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2404,Z5848,Z2404,Z2404⟩,⟨Z3633,Z7210,Z3633,Z3633⟩⟩,⟨⟨(R u20 Z875 20),Z5010,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1729,(R Z5541 u127 127),Z1729,Z1729⟩,⟨(R u116 Z2645 116),Z6364,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3840,Z7690,Z3840,Z3840⟩⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5254 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1966,(R (R Z5660 u100 100) u120 120),Z1966,Z1966⟩,⟨(R u121 Z2954 121),(R (R Z6763 u4 4) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4283 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4340 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1141 7),(R Z5288 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2035,(R Z5691 u100 100),Z2035,Z2035⟩,⟨(R u57 Z3032 57),(R (R Z6806 u4 4) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4564,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1358,(R Z5389 u127 127),Z1358,Z1358⟩,⟨Z2239,(R Z5789 u109 109),Z2239,Z2239⟩,⟨Z3443,Z6955,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z716 7),(R Z4730 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1578,Z5469,Z1578,Z1578⟩,⟨(R u80 Z2487 80),(R (R Z5968 u4 4) u68 68),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3710,Z7268,Z3710,Z3710⟩⟩,⟨⟨Z954,Z5047,Z954,Z954⟩,⟨Z1788,(R Z5578 u120 120),Z1788,Z1788⟩,⟨Z2755,Z6592,Z2755,Z2755⟩,⟨Z4064,Z7765,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4387,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1177,Z5317,Z1177,Z1177⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z5716 u127 127),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6830 u4 4) u68 68),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z459,(R Z4619 u127 127),Z459,Z459⟩,⟨Z1388,(R Z5415 u120 120),Z1388,Z1388⟩,⟨(R u12 Z2257 12),(R Z5810 u127 127),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3524,(R Z7049 u74 74),Z3524,Z3524⟩⟩,⟨⟨(R u80 Z787 80),(R Z4944 u109 109),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u80 Z1638 80),Z5492,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2550 121),(R (R Z6028 u4 4) u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3758,Z7515,Z3758,Z3758⟩⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u52 52),Z5208,(R (R u20 (R Z996 u4 4) 20) u52 52),(R (R u20 (R Z996 u4 4) 20) u52 52)⟩,⟨Z1871,Z5601,Z1871,Z1871⟩,⟨Z2827,(R (R (R Z6731 u4 4) u68 68) u74 74),Z2827,Z2827⟩,Z4200⟩⟩,⟨⟨⟨Z247,(R Z4467 u127 127),Z247,Z247⟩,⟨(R (R Z1233 u84 84) u120 120),Z5345,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2164,(R Z5742 u127 127),Z2164,Z2164⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (R Z6848 u4 4) u68 68),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u12 Z556 12),Z4666,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u20 Z1409 20),Z5432,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5832 u109 109) u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3575,(R Z7134 u74 74),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z840 65),(R Z4976 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),(R Z5513 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2605,Z6224,Z2605,Z2605⟩,⟨Z3805,Z7601,Z3805,Z3805⟩⟩,⟨⟨Z1072,(R Z5232 u120 120),Z1072,Z1072⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5644 u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),(R (R Z6750 u4 4) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4256⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4514,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1288,(R Z5370 u120 120),Z1288,Z1288⟩,⟨Z2216,Z5769,Z2216,Z2216⟩,⟨Z3375,(R (R Z6869 u4 4) u68 68),Z3375,Z3375⟩⟩,⟨⟨Z646,Z4704,Z646,Z646⟩,⟨Z1461,(R Z5449 u100 100),Z1461,Z1461⟩,⟨Z2414,(R Z5852 u127 127),Z2414,Z2414⟩,⟨Z3651,Z7219,Z3651,Z3651⟩⟩,⟨⟨Z895,Z5016,Z895,Z895⟩,⟨Z1743,(R Z5548 u120 120),Z1743,Z1743⟩,⟨(R u116 Z2649 116),Z6416,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3859,Z7698,Z3859,Z3859⟩⟩,⟨⟨Z1109,(R Z5265 u120 120),Z1109,Z1109⟩,⟨Z1972,(R Z5667 u100 100),Z1972,Z1972⟩,⟨(R u121 Z2958 121),(R (R Z6771 u4 4) u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4291⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28176 ok28176)
