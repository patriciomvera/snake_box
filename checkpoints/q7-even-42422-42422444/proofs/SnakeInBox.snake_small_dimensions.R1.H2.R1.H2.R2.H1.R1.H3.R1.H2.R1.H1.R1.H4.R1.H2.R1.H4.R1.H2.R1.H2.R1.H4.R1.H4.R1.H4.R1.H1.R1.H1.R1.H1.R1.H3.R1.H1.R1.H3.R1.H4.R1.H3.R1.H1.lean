import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s35888 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 9372062967922403770396) (lf 11208532131) (lf 11208532131)) (node (lf 8634058124478159274122) (lf 17046683724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177901) (lf 855785095276511268) (lf 16175177901) (lf 16175177901))) (node (node (lf 80999653353768227677749252) (lf 1116987274916986924) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 1116987273641361452) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510599237781) (lf 9371981940512506298464) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114783927) (lf 936859785516154954) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161240211) (lf 1035913683047514136) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 1053942375476805684) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305045) (lf 6051225691885624573972) (lf 15101305045) (lf 15101305045)) (lf 3293463)) (node (node (lf 86322065875085) (lf 954848888546983964) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819292335) (lf 9150449851752004452406) (lf 12819292335) (lf 12819292335)) (node (lf 15235326117) (lf 8191102048734865047574) (lf 15235326117) (lf 15235326117)) (lf 3211601))) (node (node (node (lf 1138823) (lf 94567060045848) (lf 1138823) (lf 1138823)) (node (lf 94569074278532) (lf 126450682724392) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731147) (lf 131956428636256) (lf 7449731147) (lf 7449731147)) (node (lf 110621361578709332567638062) (lf 7969786164642314584102) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 647199) (lf 12214919222) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 8855301941074556616748) (lf 4228243499) (lf 4228243499)) (node (lf 14967005383) (lf 7010429357724455305228) (lf 14967005383) (lf 14967005383)) (node (lf 1941725) (lf 8191327254005001420868) (lf 1941725) (lf 1941725))) (node (node (lf 1237015) (lf 100059182432280) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 14630469684) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114603743) (lf 6125057704176870785044) (lf 17114603743) (lf 17114603743)) (lf 3211559)) (node (node (lf 6375612447) (lf 864776894657495068) (lf 6375612447) (lf 6375612447)) (node (lf 106115624272032) (lf 9371900852629469298742) (lf 106115624272032) (lf 106115624272032)) (node (lf 61029808136231) (lf 6125057707475405668378) (lf 61029808136231) (lf 61029808136231)) (lf 3473755))) (node (node (node (lf 1409392645) (lf 139647037456408) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 15033172008) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12396716473473078771728) (lf 1117009263874179148) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132506990739664) (lf 7969930279830390702118) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1695919) (lf 15033524320) (lf 1695919) (lf 1695919)) (node (lf 62126769446957) (lf 1080958476085723180) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426865689) (lf 6051252709085342334988) (lf 66526426865689) (lf 66526426865689)) (lf 3318163)) (node (node (lf 48930482233367) (lf 1035933474257109016) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819259563) (lf 1008922871206674484) (lf 12819259563) (lf 12819259563)) (node (lf 12986944728738332016672) (lf 7969786154746709934100) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3473717)) (node (node (lf 14966841503) (lf 7822284264148849655836) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 126456722931776) (lf 15235375299) (lf 15235375299)) (node (lf 1108013067185733798) (lf 747685506456010784) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3424615))) (node (node (node (lf 2751668241) (lf 105557411561483) (lf 2751668241) (lf 2751668241)) (node (lf 129204361732267) (lf 1117019159478976552) (lf 129204361732267) (lf 129204361732267)) (node (lf 14295916691) (lf 8855473099850629562452) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 7453376415266868084784) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 1117015862219309152) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328720) (lf 9371954890327439704108) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610379350219) (lf 936849886958714892) (lf 122610379350219) (lf 122610379350219)) (lf 3260685)) (node (node (lf 14698127515) (lf 1035944469373550616) (lf 14698127515) (lf 14698127515)) (node (lf 69823350956087) (lf 1144037459110920244) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013430876934635680) (lf 7969903248337021779988) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3195205)) (node (node (lf 123705863954589) (lf 954848888547278876) (lf 123705863954589) (lf 123705863954589)) (node (lf 1468229558850871362) (lf 8855419045659984740416) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1630363545429098570) (lf 8560226086891635212320) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3408241)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 94563100622888) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 128657088397396) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929871) (lf 999900283352629284) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 95117487743109) (lf 1138740) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 819749695282135084) (lf 130303739076749) (lf 130303739076749)) (node (lf 990910679573217428) (lf 9372063008604333998182) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2039929) (lf 999913478834339920) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 1144000075715018776) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091763) (lf 12885426228) (lf 105015777091763) (lf 105015777091763)) (node (lf 1826911) (lf 693635713857699860) (lf 1826911) (lf 1826911)) (lf 3195163)) (node (node (lf 121506840682645) (lf 1116978477548240924) (lf 121506840682645) (lf 121506840682645)) (node (lf 17114325151) (lf 123157516910646) (lf 17114325151) (lf 17114325151)) (node (lf 15906414757) (lf 7969786155846221561878) (lf 15906414757) (lf 15906414757)) (lf 3342673))) (node (node (node (lf 1204363) (lf 105562176487448) (lf 1204363) (lf 1204363)) (node (lf 56628540153895) (lf 139646432870440) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448523) (lf 131956831289446) (lf 14027448523) (lf 14027448523)) (node (lf 62129856913489) (lf 882806693175001126) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187975) (lf 1116992772475125814) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 116559775957036) (lf 7449600047) (lf 7449600047)) (node (lf 14966907031) (lf 7674512144379207122956) (lf 14966907031) (lf 14966907031)) (node (lf 1720444884563640414) (lf 8191327255104513048646) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1252017190694215698) (lf 123151745187864) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 9076653869361651925158) (lf 16107044916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202699612367) (lf 8191093040436098662420) (lf 140202699612367) (lf 140202699612367)) (lf 3326247)) (node (node (lf 4228112407) (lf 981870486713958428) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 8634085132875273601078) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118569510) (lf 972878684917268506) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3244383))) (node (node (node (lf 10000375941) (lf 85771235524636) (lf 10000375941) (lf 10000375941)) (node (lf 3288670247) (lf 16643981352) (lf 3288670247) (lf 3288670247)) (node (lf 123159329751184) (lf 1144034160575987788) (lf 123159329751184) (lf 123159329751184)) (node (lf 1085497268139327664) (lf 8560262118987189125158) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2214731789) (lf 16107233392) (lf 2214731789) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 8265096202707324796972) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1549304248956297240) (lf 7453205258689818394636) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3514795)) (node (node (lf 5972893717) (lf 1144019866924613656) (lf 5972893717) (lf 5972893717)) (node (lf 12752142506) (lf 1117009263874179124) (lf 12752142506) (lf 12752142506)) (node (lf 123710025212065) (lf 972878684514615316) (lf 123710025212065) (lf 123710025212065)) (lf 3408183)) (node (node (lf 53328528793629) (lf 8633941003393546321948) (lf 53328528793629) (lf 53328528793629)) (node (lf 11953868503918561476612) (lf 139650862661696) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129454243881) (lf 882806692772347936) (lf 62129454243881) (lf 62129454243881)) (lf 3359083))) (node (node (node (lf 145138219417604) (lf 123154362794024) (lf 145138219417604) (lf 145138219417604)) (node (lf 15771984035) (lf 1144046255204073512) (lf 15771984035) (lf 15771984035)) (node (lf 14698569923) (lf 9150639019429028773972) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 909831590682116158) (lf 8523817079) (lf 8523817079))) (node (node (lf 1204243) (lf 1117024658312331376) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 9371981911925203976236) (lf 1466419) (lf 1466419)) (node (lf 122610245066955) (lf 7969885229540465754124) (lf 122610245066955) (lf 122610245066955)) (lf 3211535)) (node (node (lf 1286173) (lf 1144030862041055256) (lf 1286173) (lf 1286173)) (node (lf 11732417495893667069982) (lf 1080992560946430004) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1925347) (lf 8560289130689348747284) (lf 1925347) (lf 1925347)) (lf 3211591)) (node (node (lf 123708011454621) (lf 8486457122796149047324) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663051) (lf 9150593972437638709312) (lf 1663051) (lf 1663051)) (node (lf 13355938164155175485482) (lf 6494001601647080685604) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3506545)))) (node (node (node (node (lf 548883) (lf 3506559) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 1080958476085461032) (lf 15235113123) (lf 15235113123)) (node (lf 1495239061920055308) (lf 123159932829786) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826572574767) (lf 8560226089090658467876) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 702640716170477700) (lf 119855827861556) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1062944631225090188) (lf 9371765739143089799212) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564352199) (lf 5534689831825006821388) (lf 14564352199) (lf 14564352199)) (node (lf 206716307046488) (lf 118759604731992) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 83418980732527781374738436) (lf 136347495235608) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015777091735) (lf 1008911876090232884) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364451359) (lf 828750302298767380) (lf 69825364451359) (lf 69825364451359)) (lf 3326235)) (node (node (lf 990879889489084564) (lf 94568469331996) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1581121) (lf 136351656640566) (lf 1581121) (lf 1581121)) (node (lf 129757540286628) (lf 7969849206241004863510) (lf 129757540286628) (lf 129757540286628)) (lf 3473749))) (node (node (node (lf 1597587) (lf 116557561364504) (lf 1597587) (lf 1597587)) (node (lf 10847144907794660253730) (lf 12885426216) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14966972619) (lf 136355146301546) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792662138960) (lf 972878685722574886) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1302667) (lf 1105996) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 128654404042796) (lf 11745452199) (lf 11745452199)) (node (lf 999917878626533526) (lf 666609718046916620) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 17114775742) (lf 8560262138778398425162) (lf 17114775742) (lf 17114775742))) (node (node (lf 100615985488019) (lf 136347495333912) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 119852807847988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 7010510426915794632724) (lf 1843297) (lf 1843297)) (lf 3309867)) (node (node (lf 10805829783) (lf 1080949679992504348) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 9371981917422762115126) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 828752502127362080) (lf 135805324288167) (lf 135805324288167)) (lf 3375457))) (node (node (node (lf 13221666949) (lf 954848892238331932) (lf 13221666949) (lf 13221666949)) (node (lf 7046766629) (lf 123151745384488) (lf 7046766629) (lf 7046766629)) (node (lf 131956429430928) (lf 8265123246295321624660) (lf 131956429430928) (lf 131956429430928)) (node (lf 811091) (lf 972878685991010346) (lf 811091) (lf 811091))) (node (node (lf 401425) (lf 17046790270) (lf 401425) (lf 401425)) (node (lf 132503030849709) (lf 9371900847131911159852) (lf 132503030849709) (lf 132503030849709)) (node (lf 136354476007636) (lf 8560027917512914272268) (lf 136354476007636) (lf 136354476007636)) (lf 3211529)) (node (node (lf 10404098780955983101962) (lf 15033171992) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 104465551409306) (lf 1053962166686400564) (lf 104465551409306) (lf 104465551409306)) (node (lf 123709890961617) (lf 7969849205141493235732) (lf 123709890961617) (lf 123709890961617)) (lf 3162431)) (node (node (lf 53328528777233) (lf 116558702215196) (lf 53328528777233) (lf 53328528777233)) (node (lf 14295802051) (lf 8486457142587358347328) (lf 14295802051) (lf 14295802051)) (node (lf 16175145191) (lf 972878685319921696) (lf 16175145191) (lf 16175145191)) (lf 3506539))) (node (node (node (lf 352267) (lf 136348770959400) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 11543150636) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 9372062998708729348180) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 104465953570878) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659219) (lf 774704900767711256) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 9150666019036560490540) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253867210) (lf 5903633724897170210836) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326223)) (node (node (lf 1946378261) (lf 1080987063388209176) (lf 1946378261) (lf 1946378261)) (node (lf 12953575607) (lf 1144046255204073524) (lf 12953575607) (lf 12953575607)) (node (lf 15504007363) (lf 7674566193072293806102) (lf 15504007363) (lf 15504007363)) (lf 3342663)) (node (node (lf 1008911880453079196) (lf 9371900838335818137628) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 99740291179273090748661770) (lf 9372062987713613070400) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129758144512170) (lf 7969741127546529169444) (lf 129758144512170) (lf 129758144512170)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 85771235328024) (lf 1138821) (lf 1138821)) (node (lf 29140078370853) (lf 426024) (lf 29140078370853) (lf 29140078370853)) (node (lf 6376005711) (lf 136354072559706) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291535) (lf 1044925280886259748) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 253969) (lf 131950724382772) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 8043645201829859950636) (lf 3288719399) (lf 3288719399)) (node (lf 14967054487) (lf 6124985642184786214924) (lf 14967054487) (lf 14967054487)) (node (lf 136904835801273) (lf 8191327250706466537534) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 116558702747794) (lf 11543085080) (lf 116558702747794) (lf 116558702747794)) (node (lf 135802102669463) (lf 1116998268757737524) (lf 135802102669463) (lf 135802102669463)) (node (lf 12913288357932668928030) (lf 7969714097152671875092) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3277089)) (node (node (lf 1302559) (lf 8633850931400998748188) (lf 1302559) (lf 1302559)) (node (lf 106115691389089) (lf 1116992771199696950) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029942616103) (lf 6051252716781923729434) (lf 61029942616103) (lf 61029942616103)) (lf 3277145))) (node (node (node (lf 106501) (lf 128651921014808) (lf 106501) (lf 106501)) (node (lf 127005875364007) (lf 1144019866924613672) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192783) (lf 139654620758136) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057856721) (lf 7305766428382346068006) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1433735) (lf 14630838362) (lf 1433735) (lf 1433735)) (node (lf 26941189365801) (lf 954857684640301100) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108007568218308758) (lf 6051225687487578062860) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3187075) (lf 8560289168072744091736) (lf 3187075) (lf 3187075))) (node (node (lf 18143619768341) (lf 1008906378532012056) (lf 18143619768341) (lf 18143619768341)) (node (lf 136352328261814) (lf 131948912148532) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287299617) (lf 7674593213570546450452) (lf 53332287299617) (lf 53332287299617)) (lf 3244337)) (node (node (lf 12819095707) (lf 100066027552796) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 12885524544) (lf 13624729795) (lf 13624729795)) (node (lf 1108013067185963206) (lf 828753601639006240) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3514795))) (node (node (node (lf 1368199) (lf 3489988619) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 1117012562409111592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933395) (lf 8855446078252865290324) (lf 5704933395) (lf 5704933395)) (node (lf 2023651) (lf 972878686393663536) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 1117009265149542484) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 9371927868729675431980) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558297154224275530) (lf 7969786150348663422988) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326217)) (node (node (lf 10671595675) (lf 16643981336) (lf 10671595675) (lf 10671595675)) (node (lf 434221) (lf 1035951066443415604) (lf 434221) (lf 434221)) (node (lf 1013431976714764496) (lf 7453376399873705295892) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3350935)) (node (node (lf 87046200935750735069642768) (lf 128653330300956) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 179225630400578) (lf 9371900858127027437632) (lf 179225630400578) (lf 179225630400578)) (node (lf 136355549880550) (lf 7453376406470775062560) (lf 136355549880550) (lf 136355549880550)) (lf 3285391))) (node (node (node (lf 1400971) (lf 864785695783780396) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 1008900880973856812) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522401300) (lf 8855473103149164445786) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2040055) (lf 107764488454212) (lf 2040055) (lf 2040055))) (node (node (lf 10403111059) (lf 10469212184) (lf 10403111059) (lf 10403111059)) (node (lf 1387137825643986964) (lf 12214255668) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999919527894007962) (lf 7010438369321756573716) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162391)) (node (node (lf 1946329101) (lf 85765396955164) (lf 1946329101) (lf 1946329101)) (node (lf 106115691372719) (lf 8043645207327418089526) (lf 106115691372719) (lf 106115691372719)) (node (lf 15906709731) (lf 6493992586751244533782) (lf 15906709731) (lf 15906709731)) (lf 3342667)) (node (node (lf 1335331) (lf 8634112140179386712092) (lf 1335331) (lf 1335331)) (node (lf 981897982089117834) (lf 15435874380) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177963) (lf 828759099465662500) (lf 16175177963) (lf 16175177963)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 94561490010152) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 119860995244116) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941677) (lf 882806693040783396) (lf 1941677) (lf 1941677))) (node (node (lf 81000833945388945089052676) (lf 100064618266676) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 1144008871808237612) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307415701) (lf 9150639026026098540640) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023655) (lf 972888582535184458) (lf 2023655) (lf 2023655))) (node (node (lf 7748434236364146507923) (lf 1053928081825431576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 1080963973643681844) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101304989) (lf 6125012668180596998164) (lf 15101304989) (lf 15101304989)) (lf 3326231)) (node (node (lf 121506572230805) (lf 1008892084880736284) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819292319) (lf 12214435894) (lf 12819292319) (lf 12819292319)) (node (lf 15906709701) (lf 8560036930209727168534) (lf 15906709701) (lf 15906709701)) (lf 3244369))) (node (node (node (lf 1204359) (lf 9060122648) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 128649974415400) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 136354475212896) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332299202606) (lf 8560081975002093977638) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 647215) (lf 1035927978913873974) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 9150449846254446313516) (lf 7449468971) (lf 7449468971)) (node (lf 14967005335) (lf 7231790286609372577804) (lf 14967005335) (lf 14967005335)) (node (lf 1933532) (lf 7969903275824812474438) (lf 1933532) (lf 1933532))) (node (node (lf 30238247673875) (lf 105557411659800) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802505322647) (lf 15033172020) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967070927) (lf 6493992585651732906004) (lf 14967070927) (lf 14967070927)) (lf 3227943)) (node (node (lf 2080595991) (lf 10469408796) (lf 2080595991) (lf 2080595991)) (node (lf 106115624206496) (lf 8634058111277509328950) (lf 106115624206496) (lf 106115624206496)) (node (lf 108203214782563847118798918) (lf 6493992588950267789338) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490139))) (node (node (node (lf 2483134469) (lf 85764591550475) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 15435874344) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 132506252353743) (lf 1035947767908483148) (lf 132506252353743) (lf 132506252353743)) (node (lf 132506990739632) (lf 8560226090190170095654) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 7600842271574581133446) (lf 15436144742) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446953) (lf 1116987273641558060) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526963769369) (lf 6125039685380314759180) (lf 66526963769369) (lf 66526963769369)) (lf 3350935)) (node (node (lf 5972893719) (lf 1053947873035026456) (lf 5972893719) (lf 5972893719)) (node (lf 12819259547) (lf 1035944469373550644) (lf 12819259547) (lf 12819259547)) (node (lf 1585320401054597152) (lf 855785094202769428) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3506485)) (node (node (lf 8191210140627843104918) (lf 8043645193033766928412) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8338874188302428700867) (lf 128655746220096) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108012517094375590) (lf 828759099197227040) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3457383))) (node (node (node (lf 1188972293469110276) (lf 1105960) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 11611234467) (lf 1144040757645852712) (lf 11611234467) (lf 11611234467)) (node (lf 1794259) (lf 9150621005030519259220) (lf 1794259) (lf 1794259)) (node (lf 1728691) (lf 7969885249331675054128) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 1117019160485757030) (lf 14027071633) (lf 14027071633)) (node (lf 8855301943827497320592) (lf 8634112148975479734316) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 121510733439179) (lf 972878683977744396) (lf 121510733439179) (lf 121510733439179)) (lf 3293453)) (node (node (lf 14698143899) (lf 1053958868151468056) (lf 14698143899) (lf 14698143899)) (node (lf 69823350956063) (lf 1080990361923141684) (lf 69823350956063) (lf 69823350956063)) (node (lf 1859683) (lf 7969930269934786052116) (lf 1859683) (lf 1859683)) (lf 3227973)) (node (node (lf 123708011454623) (lf 1116978477548535836) (lf 123708011454623) (lf 123708011454623)) (node (lf 15503777987) (lf 9150566950839874437184) (lf 15503777987) (lf 15503777987)) (node (lf 1630363545429098538) (lf 8191327234213792120864) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3441009)))) (node (node (node (node (lf 286731) (lf 3408255) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 954857684640038952) (lf 12013854883) (lf 12013854883)) (node (lf 1495239061920104516) (lf 131955623329876) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856929839) (lf 1044936279626416164) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 95118293082253) (lf 9328754740) (lf 95118293082253) (lf 95118293082253)) (node (lf 792728653582860428) (lf 8633895976193365557292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 972894631594852500) (lf 9150666053121420951658) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1693419988264484952) (lf 114361558220880) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 46732801155093) (lf 105557411561496) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957927) (lf 105558217064500) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701915) (lf 6051252713483388846100) (lf 69825498701915) (lf 69825498701915)) (lf 3244315)) (node (node (lf 121506840682637) (lf 774704901304713244) (lf 121506840682637) (lf 121506840682637)) (node (lf 140200551833775) (lf 126456051843126) (lf 140200551833775) (lf 140200551833775)) (node (lf 129757943185604) (lf 891813891356016662) (lf 129757943185604) (lf 129757943185604)) (lf 3375445))) (node (node (node (lf 1335435) (lf 1105944) (lf 1335435) (lf 1335435)) (node (lf 56628540137507) (lf 12214255656) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027448519) (lf 136354877866086) (lf 14027448519) (lf 14027448519)) (node (lf 62129856913457) (lf 891813892429758502) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302673) (lf 1144014369366392843) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 119858310889516) (lf 11879702699) (lf 11879702699)) (node (lf 16577716375) (lf 7969660049559096819724) (lf 16577716375) (lf 16577716375)) (node (lf 1720444884563640382) (lf 8560262136579375169606) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1252030384833749010) (lf 126450682724376) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 9076653869361651925142) (lf 16643981364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114587343) (lf 8560027921910960783380) (lf 17114587343) (lf 17114587343)) (lf 3162411)) (node (node (lf 6375596055) (lf 1008892084880834588) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 8855446061760190873654) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643271) (lf 7969849208440028119066) (lf 128108608643271) (lf 128108608643271)) (lf 3277151))) (node (node (node (lf 11074117765) (lf 10470088732) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128487) (lf 17046683688) (lf 57727649128487) (lf 57727649128487)) (node (lf 131955422773392) (lf 1117021358502264908) (lf 131955422773392) (lf 131955422773392)) (node (lf 974947) (lf 972868786359828518) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 16107266160) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491191824) (lf 8486457131592242069548) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101272277) (lf 6125057699778824273932) (lf 15101272277) (lf 15101272277)) (lf 3547567)) (node (node (lf 5972959257) (lf 622616) (lf 5972959257) (lf 5972959257)) (node (lf 12752142490) (lf 1144030862041055284) (lf 12752142490) (lf 12752142490)) (node (lf 123710025179345) (lf 999900282278887444) (lf 123710025179345) (lf 123710025179345)) (lf 3424567)) (node (node (lf 53328528793625) (lf 9150449837458353291292) (lf 53328528793625) (lf 53328528793625)) (node (lf 1459208065340948484) (lf 954868679756578880) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 66527500754985) (lf 891813892027105312) (lf 66527500754985) (lf 66527500754985)) (lf 3391851))) (node (node (node (lf 145138219417616) (lf 126452897726504) (lf 145138219417616) (lf 145138219417616)) (node (lf 8633859947400709554314) (lf 1144050653250650152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698569875) (lf 9371999948313946046548) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 936853188446388286) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 1144050653854679160) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 8855491092258906521644) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066907) (lf 8191327223218675843084) (lf 122610245066907) (lf 122610245066907)) (lf 3244303)) (node (node (lf 18143888236565) (lf 1117012562409111576) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696719620923834398) (lf 1117021358502264884) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1859779) (lf 6125039690877872898070) (lf 1859779) (lf 1859779)) (lf 3227975)) (node (node (lf 123708011454609) (lf 8634031075386093895708) (lf 123708011454609) (lf 123708011454609)) (node (lf 58829979623499) (lf 9150620994035402981440) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307900137643) (lf 828753601907441700) (lf 130307900137643) (lf 130307900137643)) (lf 3359091)))) (node (node (node (node (lf 548899) (lf 9060122635) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 1144008871808172072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1695823) (lf 126458467762266) (lf 1695823) (lf 1695823)) (node (lf 69826438324327) (lf 8191327236412815376420) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 774698310208405636) (lf 119856096297012) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062946280693858444) (lf 105564659515436) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14564352151) (lf 5682263784414951669772) (lf 14564352151) (lf 14564352151)) (node (lf 136905775456473) (lf 127555697754216) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 117108525670547) (lf 139646432772120) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505339063) (lf 1035933474257109044) (lf 135802505339063) (lf 135802505339063)) (node (lf 12913288357932669026382) (lf 7010483405318030360596) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3178785)) (node (node (lf 990879889489084556) (lf 7822194192156302082076) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738356162593) (lf 139650191573046) (lf 35738356162593) (lf 35738356162593)) (node (lf 129757942939812) (lf 7969930271034297679894) (lf 129757942939812) (lf 129757942939812)) (lf 3490133))) (node (node (node (lf 1597603) (lf 119856096296984) (lf 1597603) (lf 1597603)) (node (lf 10847144912193109426215) (lf 954868679756480552) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 14966972615) (lf 139653681234026) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792662138928) (lf 999900283486847014) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1433739) (lf 1138764) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 131952938975276) (lf 12819226795) (lf 12819226795)) (node (lf 1108007568621060246) (lf 6051207673089068548108) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 140204243140798) (lf 972888577569128522) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12282159251) (lf 139646432870424) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184567) (lf 123151745384500) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690018385) (lf 7231871355800711905300) (lf 53332690018385) (lf 53332690018385)) (lf 3326251)) (node (node (lf 12819112095) (lf 1116978477548339228) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 8855491097756464660534) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 7969732118148251156512) (lf 128108608413863) (lf 128108608413863)) (lf 3408225))) (node (node (node (lf 13221798021) (lf 1116978478555529244) (lf 13221798021) (lf 13221798021)) (node (lf 7046832169) (lf 136347495530536) (lf 7046832169) (lf 7046832169)) (node (lf 1728595) (lf 8855419056655101018196) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 1044936280029069354) (lf 811059) (lf 811059))) (node (node (lf 663569) (lf 119856096297036) (lf 663569) (lf 663569)) (node (lf 132504104607919) (lf 8265123224305089069100) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794139) (lf 828753600296828940) (lf 1794139) (lf 1794139)) (lf 3227913)) (node (node (lf 85232590831888008332066826) (lf 15435874328) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 532533) (lf 1080983764853276724) (lf 532533) (lf 532533)) (node (lf 123709890961569) (lf 8191210134026410508308) (lf 123709890961569) (lf 123709890961569)) (lf 3244351)) (node (node (lf 53330676293661) (lf 119857237147676) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295801989) (lf 8634031095177303195712) (lf 14295801989) (lf 14295801989)) (node (lf 16712016103) (lf 999900283084193824) (lf 16712016103) (lf 16712016103)) (lf 3162479))) (node (node (node (lf 614411) (lf 139646432772107) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 94563100688428) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522516036) (lf 8486511200076538052698) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986798647) (lf 909834889216999492) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 85765396856856) (lf 10403094675) (lf 10403094675)) (node (lf 1466531) (lf 9372026947921477763116) (lf 1466531) (lf 1466531)) (node (lf 999920078253867162) (lf 6124994653782087483412) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178773)) (node (node (lf 1946378253) (lf 1117015860944044056) (lf 1946378253) (lf 1946378253)) (node (lf 12953575599) (lf 1144050653250650164) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 7969714098252183502870) (lf 15504007331) (lf 15504007331)) (lf 3162443)) (node (node (lf 8265006124671624773776) (lf 9150566931048665137180) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 99740291233317385788735498) (lf 14227767372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129758144315562) (lf 8560036937906308562980) (lf 129758144315562) (lf 129758144315562)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 9060024344) (lf 1204357) (lf 1204357)) (node (lf 10773096719422698307588) (lf 5100699688) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7449747535) (lf 139652607492186) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 828755801064947750) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 385041) (lf 136348502523956) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 8265006130714777223212) (lf 4228259887) (lf 4228259887)) (node (lf 16577667271) (lf 6272559594774731063308) (lf 16577667271) (lf 16577667271)) (node (lf 136905708339416) (lf 8560262132181328658494) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 116558232961156) (lf 954857684640038936) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015642841255) (lf 1144019866924613684) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321435) (lf 8191075026037589147668) (lf 15101321435) (lf 15101321435)) (lf 3326241)) (node (node (lf 2214846491) (lf 9150359765465805717532) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 1144014369366573110) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273252903) (lf 6125039693076896153626) (lf 57731273252903) (lf 57731273252903)) (lf 3359067))) (node (node (node (lf 172037) (lf 131950455947288) (lf 172037) (lf 172037)) (node (lf 819750800901554310) (lf 622632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62128917192781) (lf 981901273039798348) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856689) (lf 7969849215037097885734) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1695879) (lf 14630871130) (lf 1695879) (lf 1695879)) (node (lf 62126769446959) (lf 981879282807177260) (lf 62126769446959) (lf 62126769446959)) (node (lf 1777753) (lf 6125012663782550487052) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 1044953868188581976) (lf 3195139) (lf 3195139))) (node (node (lf 1677910037) (lf 1116992771199516696) (lf 1677910037) (lf 1677910037)) (node (lf 16644513974) (lf 136347495530548) (lf 16644513974) (lf 16644513974)) (node (lf 1585320401457315920) (lf 7969741118750436147220) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309873)) (node (node (lf 14966579355) (lf 8633895967397272535068) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 116561118134336) (lf 14161600707) (lf 14161600707)) (node (lf 1108013067185963174) (lf 7674593220167616217120) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3539297))) (node (node (node (lf 1630343) (lf 9328558120) (lf 1630343) (lf 1630343)) (node (lf 10994736874783114616842) (lf 1144034160575987752) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1745107) (lf 9150593983432754987092) (lf 1745107) (lf 1745107)) (node (lf 2023635) (lf 999900284157935664) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 1144030862645379156) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607889) (lf 8634085127377715462188) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558297154224275482) (lf 855785093665898508) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178765)) (node (node (lf 120407194837147) (lf 17046683672) (lf 120407194837147) (lf 120407194837147)) (node (lf 434205) (lf 1053965465221333044) (lf 434205) (lf 434205)) (node (lf 1013431976714764448) (lf 7969885233938512265236) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522881)) (node (node (lf 87046201075363972919820304) (lf 131951865233436) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1468229558850871362) (lf 8265123235300205346880) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1925227) (lf 7674737335355692335136) (lf 1925227) (lf 1925227)) (lf 3309935))) (node (node (node (lf 1663115) (lf 11543830572) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 1035922479140732972) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307530437) (lf 8855491117547673960538) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130743) (lf 972886383511928902) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 954848888546885656) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 954863182198259764) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 7305586274501646270484) (lf 15101305051) (lf 15101305051)) (lf 3211543)) (node (node (lf 88521223397525) (lf 819740897712603164) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200686117047) (lf 8486367065097252634678) (lf 140200686117047) (lf 140200686117047)) (node (lf 15638225093) (lf 828753600967917590) (lf 15638225093) (lf 15638225093)) (lf 3391821)) (node (node (lf 2617548835) (lf 9150620974244193681436) (lf 2617548835) (lf 2617548835)) (node (lf 1053955576127045770) (lf 15704342604) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941739) (lf 7453277329477995986980) (lf 1941739) (lf 1941739)) (lf 3473785))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 864785690750451752) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 123159530176596) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929895) (lf 936849888569327652) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000834017446539126980612) (lf 105562444922932) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 7084369473998944649260) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510330671253) (lf 9150639029324633423974) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 1044946176573243466) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 1080949679992307736) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 1116992771199516724) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832803997) (lf 828747003763834900) (lf 14832803997) (lf 14832803997)) (lf 3490073)) (node (node (lf 121506572230797) (lf 1053928081825529884) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325175) (lf 116560447045686) (lf 17114325175) (lf 17114325175)) (node (lf 15906709669) (lf 747680008897871894) (lf 15906709669) (lf 15906709669)) (lf 3260753))) (node (node (node (lf 1335431) (lf 9328558104) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 131948911951912) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449731143) (lf 139653010145376) (lf 7449731143) (lf 7449731143)) (node (lf 110621361574202983892762670) (lf 792724801264680998) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 9961593105864873607178) (lf 1053942375476805643) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 4228243495) (lf 9371810775139363586092) (lf 4228243495) (lf 4228243495)) (node (lf 14161600663) (lf 7305577262904345001996) (lf 14161600663) (lf 14161600663)) (node (lf 2089087) (lf 8191264204709729747014) (lf 2089087) (lf 2089087))) (node (node (lf 30238650343447) (lf 426008) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 15435874356) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587355) (lf 7010501419716539875348) (lf 17114587355) (lf 17114587355)) (lf 3260711)) (node (node (lf 4228112411) (lf 85767007666204) (lf 4228112411) (lf 4228112411)) (node (lf 106115221553312) (lf 8855419040162426601526) (lf 106115221553312) (lf 106115221553312)) (node (lf 108203214782563847118798886) (lf 828753601236353050) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162463))) (node (node (node (lf 4630618117) (lf 85771235426332) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 15704342568) (lf 26940786663461) (lf 26940786663461)) (node (lf 132506252353681) (lf 1053962166686400588) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506990543024) (lf 936839989340799014) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1187857) (lf 15704580202) (lf 1187857) (lf 1187857)) (node (lf 62125695639569) (lf 1144008871808434220) (lf 62125695639569) (lf 62125695639569)) (node (lf 1549291054346960920) (lf 828750301761896460) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3449251)) (node (node (lf 2214797333) (lf 1080969471201902616) (lf 2214797333) (lf 2214797333)) (node (lf 12819194011) (lf 1053958868151468084) (lf 12819194011) (lf 12819194011)) (node (lf 123710025212121) (lf 891813891221798932) (lf 123710025212121) (lf 123710025212121)) (lf 3522869)) (node (node (lf 1318945) (lf 8265006121918684200988) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 131954281152576) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 7969786161343779700768) (lf 1908841) (lf 1908841)) (lf 3539303))) (node (node (node (lf 145137145610244) (lf 1138728) (lf 145137145610244) (lf 145137145610244)) (node (lf 15772000427) (lf 1117021358502264872) (lf 15772000427) (lf 15772000427)) (node (lf 1728707) (lf 9371981933915436531796) (lf 1728707) (lf 1728707)) (node (lf 135255098540210) (lf 972874283917967408) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14027202705) (lf 1117019160754192486) (lf 14027202705) (lf 14027202705)) (node (lf 1080969475564880016) (lf 8855473077860397006892) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 121510733439131) (lf 7969849200743446724620) (lf 121510733439131) (lf 121510733439131)) (lf 3326221)) (node (node (lf 14698111123) (lf 1080980466318344216) (lf 14698111123) (lf 14698111123)) (node (lf 69823216672815) (lf 1117019159478976564) (lf 69823216672815) (lf 69823216672815)) (node (lf 7181492323) (lf 8191327227616722354196) (lf 7181492323) (lf 7181492323)) (lf 3342661)) (node (node (lf 106113677893777) (lf 8043735265026314502172) (lf 106113677893777) (lf 106113677893777)) (node (lf 15503843527) (lf 8486511185782886891584) (lf 15503843527) (lf 15503843527)) (node (lf 1630363545428901930) (lf 8560262115688654241824) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3457393)))) (node (node (node (node (lf 548875) (lf 3441023) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 1008900880973791272) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920104460) (lf 136353669906516) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826572574823) (lf 7969849213937586257956) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95118293049477) (lf 116557292929076) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907620) (lf 8855256905078282829868) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 990909030104334484) (lf 9372063010803357253738) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 206716307161192) (lf 999917876880851032) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46732801187861) (lf 327704) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957911) (lf 954868679756480564) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825498701903) (lf 6125039689778361270292) (lf 69825498701903) (lf 69825498701903)) (lf 3277083)) (node (node (lf 121506572181645) (lf 6715389547731715719196) (lf 121506572181645) (lf 121506572181645)) (node (lf 140200551833759) (lf 128655075131446) (lf 140200551833759) (lf 140200551833759)) (node (lf 129757943185572) (lf 936849887629803542) (lf 129757943185572) (lf 129757943185572)) (lf 3391829))) (node (node (node (lf 1597579) (lf 1138712) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 981884780365135912) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966989007) (lf 139653412798566) (lf 14966989007) (lf 14966989007)) (node (lf 62129856716849) (lf 909828290939273254) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433745) (lf 12886007872) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 123156845821996) (lf 11879702695) (lf 11879702695)) (node (lf 16577519767) (lf 8191020978444014092300) (lf 16577519767) (lf 16577519767)) (node (lf 1720444884563509310) (lf 972886378545872966) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1252030385236410391) (lf 128649974415384) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 9076626847213796245654) (lf 17046683700) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114587295) (lf 6494001592850987663380) (lf 17114587295) (lf 17114587295)) (lf 3195179)) (node (node (lf 6375858207) (lf 1035913683047710748) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 9150593966940080570422) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 6125057710773940551712) (lf 128108608643239) (lf 128108608643239)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 10470121500) (lf 13221601413) (lf 13221601413)) (node (lf 7046766631) (lf 116553870311464) (lf 7046766631) (lf 7046766631)) (node (lf 1080987069898670224) (lf 1117024657037197388) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974931) (lf 1044926380397887526) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 16644104312) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491159056) (lf 8634031084182186917932) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16711885013) (lf 7453223273088327909388) (lf 16711885013) (lf 16711885013)) (lf 3383707)) (node (node (lf 10330573015638421454868) (lf 14227767320) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12752076954) (lf 1008926169741606964) (lf 12752076954) (lf 12752076954)) (node (lf 123710025179297) (lf 101165002768404) (lf 123710025179297) (lf 123710025179297)) (lf 3473719)) (node (node (lf 35736342732825) (lf 9371810766343270563868) (lf 35736342732825) (lf 35736342732825)) (node (lf 1459212463387459588) (lf 8043735284817523802176) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66528037642281) (lf 909828290536620064) (lf 66528037642281) (lf 66528037642281)) (lf 3441003))) (node (node (node (lf 106507) (lf 126453166161960) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 819749693805723692) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 9150666041026793046100) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 972881985465417790) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 1144050654123114616) (lf 1812111379) (lf 1812111379)) (node (lf 1499315) (lf 9150638997438796218412) (lf 1499315) (lf 1499315)) (node (lf 122610245001371) (lf 8560262104693537964044) (lf 122610245001371) (lf 122610245001371)) (lf 3260687)) (node (node (lf 18143888236557) (lf 1035951066443415576) (lf 18143888236557) (lf 18143888236557)) (node (lf 96114251527134608588390430) (lf 1144042956669141044) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1859747) (lf 828750302432985110) (lf 1859747) (lf 1859747)) (lf 3260743)) (node (node (lf 864779649745649808) (lf 8855392004271011168284) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 58829979639883) (lf 9150639008433912496192) (lf 58829979639883) (lf 58829979639883)) (node (lf 129207851638955) (lf 7231871364596804927524) (lf 129207851638955) (lf 129207851638955)) (lf 3391859)))) (node (node (node (node (lf 9518817198302440800260) (lf 1105931) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1351717) (lf 100059182432296) (lf 1351717) (lf 1351717)) (node (lf 5436465227) (lf 128657491050586) (lf 5436465227) (lf 5436465227)) (node (lf 61030076833839) (lf 8560262117887677497380) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 774704907479523466) (lf 126452897726516) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1433647) (lf 864785691555921964) (lf 1433647) (lf 1433647)) (node (lf 14967054535) (lf 5903624713299868942348) (lf 14967054535) (lf 14967054535)) (node (lf 136905775456441) (lf 8560181067388035842110) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 117108525670533) (lf 94561490010136) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 1053947873035026484) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913153249393756454942) (lf 7305631310497920057364) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211553)) (node (node (lf 990878240020267148) (lf 8043555121041219354652) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1441187619047604256) (lf 1053942375476985910) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1892455) (lf 8560262110191096102934) (lf 1892455) (lf 1892455)) (lf 3539285))) (node (node (node (lf 7158066364012550996100) (lf 123154362794008) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109418018) (lf 981890277923356712) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 999913480378728646) (lf 136355548954736) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1657386792661942320) (lf 1044936279760633894) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1695883) (lf 14228185172) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 136350985551916) (lf 12819226791) (lf 12819226791)) (node (lf 1108004269683425430) (lf 6272568601973985820684) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 17114579134) (lf 8191327260602071187536) (lf 17114579134) (lf 17114579134))) (node (node (lf 12282224791) (lf 864791188308672536) (lf 12282224791) (lf 12282224791)) (node (lf 12886417590) (lf 126450682921012) (lf 12886417590) (lf 12886417590)) (node (lf 53332690018337) (lf 7305658332095684329492) (lf 53332690018337) (lf 53332690018337)) (lf 3178801)) (node (node (lf 14966595743) (lf 1144000075715215388) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 9371999931821271629878) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 8560027928508030550048) (lf 127008828350631) (lf 127008828350631)) (lf 3440993))) (node (node (node (lf 882795696851353733) (lf 1116978478823964700) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1400875) (lf 1053958868151468072) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 9150566961834990714964) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 909828291610361904) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 136348770959436) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 8634058105779951190060) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909905995) (lf 8560036924712169029644) (lf 52232909905995) (lf 52232909905995)) (lf 3260681)) (node (node (lf 10404368996933625331722) (lf 15704342552) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 532525) (lf 1117012562409111604) (lf 532525) (lf 532525)) (node (lf 123709890896033) (lf 7453367392674450538516) (lf 123709890896033) (lf 123709890896033)) (lf 3277119)) (node (node (lf 53330676293657) (lf 123155772080156) (lf 53330676293657) (lf 53330676293657)) (node (lf 116561454579844) (lf 8855392024062220468288) (lf 116561454579844) (lf 116561454579844)) (node (lf 136905372803303) (lf 101165808074784) (lf 136905372803303) (lf 136905372803303)) (lf 3244399))) (node (node (node (lf 1155211) (lf 139647305891880) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 954857684640104492) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522515988) (lf 8634085152666482901082) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 17114800375) (lf 936856486981271620) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013707411) (lf 819740897712504856) (lf 12013707411) (lf 12013707411)) (node (lf 1466515) (lf 9372062976718496792620) (lf 1466515) (lf 1466515)) (node (lf 999920078253801626) (lf 6493929535256949604372) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195157)) (node (node (lf 18143888187405) (lf 1144040757645852696) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575583) (lf 105565330604086) (lf 12953575583) (lf 12953575583)) (node (lf 15772442819) (lf 8560009908611962896406) (lf 15772442819) (lf 15772442819)) (lf 3195211)) (node (node (lf 1008911880453079184) (lf 8634085118581622439964) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 129207314800843) (lf 14630469708) (lf 129207314800843) (lf 129207314800843)) (node (lf 1062978719843958954) (lf 747687705479266340) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 2684551179) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 116553870114856) (lf 11611185315) (lf 11611185315)) (node (lf 5302214727) (lf 126458870415456) (lf 5302214727) (lf 5302214727)) (node (lf 110621361578709332567834670) (lf 828759099599880230) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 647185) (lf 136348770959412) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 8486367059599694495788) (lf 7449485359) (lf 7449485359)) (node (lf 14564253847) (lf 6493920523659648335884) (lf 14564253847) (lf 14564253847)) (node (lf 136905708339384) (lf 7453376426261984362564) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 954848892909928580) (lf 1008900880973791256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841239) (lf 622644) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195727) (lf 8560009907512451268628) (lf 123710025195727) (lf 123710025195727)) (lf 3195173)) (node (node (lf 2214846487) (lf 9371720694350722990108) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 8634031089679745056822) (lf 106115288670369) (lf 106115288670369)) (node (lf 56631493189671) (lf 828750302701420570) (lf 56631493189671) (lf 56631493189671)) (lf 3391835))) (node (node (node (lf 303109) (lf 136348502523928) (lf 303109) (lf 303109)) (node (lf 1035923583015338118) (lf 14227767336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396644407632502292496) (lf 1008922871206674508) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132507057660081) (lf 8560145025396877279270) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1433759) (lf 15033491552) (lf 1433759) (lf 1433759)) (node (lf 35737416605737) (lf 1035922479140929580) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769429) (lf 828747003226963980) (lf 66526963769429) (lf 66526963769429)) (lf 3227907)) (node (node (lf 48929945346069) (lf 12885426200) (lf 48929945346069) (lf 48929945346069)) (node (lf 136352328261814) (lf 139646433067060) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401457315872) (lf 8191102047635353419796) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3375413)) (node (node (lf 12819095703) (lf 9150404801462079504412) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 119859653066816) (lf 15235342531) (lf 15235342531)) (node (lf 1044962122311188646) (lf 7969741125347505913888) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3359079))) (node (node (node (lf 2751602693) (lf 100059182333963) (lf 2751602693) (lf 2751602693)) (node (lf 10994736874783047434250) (lf 1117015860944044072) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698586323) (lf 9371954912317672259668) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 1044936280431722544) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 1117012563415990362) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 8855446056262632734764) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558297154224209946) (lf 882806691430170636) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195149)) (node (node (lf 10537361555) (lf 136347495530520) (lf 10537361555) (lf 10537361555)) (node (lf 368669) (lf 1080987063388209204) (lf 368669) (lf 368669)) (node (lf 1013431976714698912) (lf 8191246162823429537812) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3547567)) (node (node (lf 87046201075363972919787536) (lf 136349911810076) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 179227241013314) (lf 8486484164185122619456) (lf 179227241013314) (lf 179227241013314)) (node (lf 61030076801099) (lf 7969885240535582031904) (lf 61030076801099) (lf 61030076801099)) (lf 3342703))) (node (node (node (lf 1155085) (lf 1008900883591462956) (lf 1155085) (lf 1155085)) (node (lf 130304007577771) (lf 1053936877918650412) (lf 130304007577771) (lf 130304007577771)) (node (lf 117112149942421) (lf 9372026973210245202010) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783975) (lf 1044943977549987910) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161207443) (lf 981870486713761816) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 981884780365135924) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853205) (lf 7969669061156398088212) (lf 14832853205) (lf 14832853205)) (lf 3227927)) (node (node (lf 88521223397517) (lf 864776894657396764) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200686117039) (lf 8633941017687197483062) (lf 140200686117039) (lf 140200686117039)) (node (lf 15638225061) (lf 7674593214670058078230) (lf 15638225061) (lf 15638225061)) (lf 3490125)) (node (node (lf 2885984291) (lf 9150638988642703196188) (lf 2885984291) (lf 2885984291)) (node (lf 1053962173398212746) (lf 16107044940) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 15906726061) (lf 7969786163542802956324) (lf 15906726061) (lf 15906726061)) (lf 3506553))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 11543085096) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 126458065109076) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574827) (lf 972878685588357156) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 86321394720901) (lf 1105972) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304007577741) (lf 100067101294636) (lf 130304007577741) (lf 130304007577741)) (node (lf 990910679573217476) (lf 9150666050922397696102) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023607) (lf 972891881070067792) (lf 2023607) (lf 2023607))) (node (node (lf 29139004497941) (lf 1116978477548142616) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512784544503480342) (lf 1144014369366392884) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1008927827197329564) (lf 7453178241490100633620) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3162395)) (node (node (lf 88521223348365) (lf 1080949679992406044) (lf 88521223348365) (lf 88521223348365)) (node (lf 17114325167) (lf 119858981978166) (lf 17114325167) (lf 17114325167)) (node (lf 15637979301) (lf 6494019608349008805910) (lf 15637979301) (lf 15637979301)) (lf 3293521))) (node (node (node (lf 1597575) (lf 100064618266648) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 136347495333928) (lf 56628003282983) (lf 56628003282983)) (node (lf 7449862223) (lf 128658296356966) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 855785095410728998) (lf 1974385) (lf 1974385))) (node (node (lf 1187979) (lf 1116992772206690358) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 11543347244) (lf 7449468967) (lf 7449468967)) (node (lf 16577716423) (lf 7453151215494289850380) (lf 16577716423) (lf 16577716423)) (node (lf 69826438225983) (lf 909835983762571334) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256632915856673923090) (lf 119852807651352) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 7010591510958326464662) (lf 15704342580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967070879) (lf 7969732111551181389844) (lf 14967070879) (lf 14967070879)) (lf 3309863)) (node (node (lf 6375596059) (lf 954848888547082268) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 9371927874227233570870) (lf 1597507) (lf 1597507)) (node (lf 108203214755541699262988326) (lf 891813891624452122) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3211615))) (node (node (node (lf 4630683653) (lf 85770967089180) (lf 4630683653) (lf 4630683653)) (node (lf 2751782949) (lf 16107044904) (lf 2751782949) (lf 2751782949)) (node (lf 131956429430990) (lf 1080983764853276748) (lf 131956429430990) (lf 131956429430990)) (node (lf 132506722107568) (lf 8191327237512327004198) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 139277) (lf 15704612970) (lf 139277) (lf 139277)) (node (lf 91880723694654925561987088) (lf 8043735273822407524396) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1549304248486494232) (lf 7305631306099873546252) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3482023)) (node (node (lf 48930482233365) (lf 1116998268757737496) (lf 48930482233365) (lf 48930482233365)) (node (lf 12013887643) (lf 1080980466318344244) (lf 12013887643) (lf 12013887643)) (node (lf 123710025212113) (lf 936849887495585812) (lf 123710025212113) (lf 123710025212113)) (lf 3359031)) (node (node (lf 35736342749213) (lf 8486367050803601473564) (lf 35736342749213) (lf 35736342749213)) (node (lf 46734412128261) (lf 136352327729216) (lf 46734412128261) (lf 46734412128261)) (node (lf 66528037642343) (lf 855785095008075808) (lf 66528037642343) (lf 66528037642343)) (lf 3228009))) (node (node (node (lf 145138219352068) (lf 116557292929064) (lf 145138219352068) (lf 145138219352068)) (node (lf 15772016811) (lf 1144042956669141032) (lf 15772016811) (lf 15772016811)) (node (lf 1728659) (lf 8855491114249139077204) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 891817192172601406) (lf 2023543) (lf 2023543))) (node (node (lf 936845490254913676) (lf 1117021359777448042) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1080969475564863632) (lf 9150620983040286703660) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 121510733373595) (lf 7453376395475658784780) (lf 121510733373595) (lf 121510733373595)) (lf 3162383)) (node (node (lf 8043492070650799079562) (lf 1117009263874179096) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216672799) (lf 1144040757645852724) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892579) (lf 8560262109091584475156) (lf 1892579) (lf 1892579)) (lf 3162439)) (node (node (lf 123705863938193) (lf 8265096193911231774748) (lf 123705863938193) (lf 123705863938193)) (node (lf 1035941177349128326) (lf 8634085138372831739968) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630361895557480490) (lf 972865487824945184) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3482023)))) (node (node (node (node (lf 286739) (lf 3473791) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 1053936877918584872) (lf 12013887651) (lf 12013887651)) (node (lf 1495237412451287052) (lf 139652204838996) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856897071) (lf 8560199067492894195748) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 6346382602072256233604) (lf 116557561364532) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693907596) (lf 9150404810258172526636) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14967054547) (lf 9372063014101892137072) (lf 14967054547) (lf 14967054547)) (node (lf 206716307161176) (lf 1044953873154637912) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 83417800140907063963435012) (lf 131948911853592) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015777091751) (lf 981890277923356724) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701855) (lf 6493974571253223391252) (lf 69825498701855) (lf 69825498701855)) (lf 3293467)) (node (node (lf 720662262378037388) (lf 7084324429206577840156) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9371810785588483047582) (lf 131953610063926) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 127558517031076) (lf 972878684648833046) (lf 127558517031076) (lf 127558517031076)) (lf 3424597))) (node (node (node (lf 1335443) (lf 116557292929048) (lf 1335443) (lf 1335443)) (node (lf 10846928735012546469922) (lf 1008906378532012072) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 13893198023) (lf 131957099724906) (lf 13893198023) (lf 13893198023)) (node (lf 62129454063665) (lf 936849888703545382) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695889) (lf 1116998270033264704) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 126455380754476) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568621060294) (lf 8559955859918876213260) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 17114775774) (lf 8191327257303536304202) (lf 17114775774) (lf 17114775774))) (node (node (lf 1252030385236402194) (lf 131948911951896) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 9076653869361651826838) (lf 116553870311476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9371954918371161129118) (lf 828753600833699860) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3244331)) (node (node (lf 10805829787) (lf 1053928081825628188) (lf 10805829787) (lf 10805829787)) (node (lf 5570617411) (lf 9371954895824997842998) (lf 5570617411) (lf 5570617411)) (node (lf 135805324288199) (lf 6493992592248802672672) (lf 135805324288199) (lf 135805324288199)) (lf 3342687))) (node (node (node (lf 11074183301) (lf 954848891969896476) (lf 11074183301) (lf 11074183301)) (node (lf 3288670245) (lf 119852807847976) (lf 3288670245) (lf 3288670245)) (node (lf 1080987069898670224) (lf 1144050653250650188) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974899) (lf 7969786166841337839658) (lf 974899) (lf 974899))) (node (node (lf 270353) (lf 17046757502) (lf 270353) (lf 270353)) (node (lf 106114751783085) (lf 8855392013067104190508) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950553) (lf 7969732107153134878732) (lf 16711950553) (lf 16711950553)) (lf 3178761)) (node (node (lf 1269787) (lf 14630469656) (lf 1269787) (lf 1269787)) (node (lf 11946770586) (lf 1035947767908483124) (lf 11946770586) (lf 11946770586)) (node (lf 123710025113761) (lf 7674701299961603538964) (lf 123710025113761) (lf 123710025113761)) (lf 3522871)) (node (node (lf 53328528777241) (lf 10469605404) (lf 53328528777241) (lf 53328528777241)) (node (lf 1459212463857246212) (lf 8265096213702441074752) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1621361843598311464) (lf 936849888300892192) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3457387))) (node (node (node (lf 221195) (lf 128652189450280) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 864785690750517292) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734814781461) (lf 9372026969911710318676) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800679) (lf 999903583229689918) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812127763) (lf 85764591550488) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 9371999926323713490988) (lf 12282388643) (lf 12282388643)) (node (lf 120410684874907) (lf 972854492708667404) (lf 120410684874907) (lf 120410684874907)) (lf 3293455)) (node (node (lf 15944730714125) (lf 1053965465221333016) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732696719070564040734) (lf 1117024657037197364) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15772475619) (lf 7010483406417541988374) (lf 15772475619) (lf 15772475619)) (lf 3293511)) (node (node (lf 1008894837821505680) (lf 9150539909450900865052) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 99739700883462732043010058) (lf 9371999937318829768768) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129758144512202) (lf 7674593222366639472676) (lf 129758144512202) (lf 129758144512202)) (lf 3424627)))) (node (node (node (node (lf 1106053) (lf 85770966892568) (lf 1106053) (lf 1106053)) (node (lf 29139809902627) (lf 105557411659816) (lf 29139809902627) (lf 29139809902627)) (node (lf 5436465223) (lf 131956025983066) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324303) (lf 972867686848200740) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 774704907278172292) (lf 128652189450292) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288719403) (lf 7822284272944942678060) (lf 3288719403) (lf 3288719403)) (node (lf 16577716441) (lf 6051198665889813790732) (lf 16577716441) (lf 16577716441)) (node (lf 136905775325369) (lf 7969930293024530235454) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85771907383428) (lf 864785690750451736) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669479) (lf 1080969471201902644) (lf 135802102669479) (lf 135802102669479)) (node (lf 105785658228184424664121374) (lf 7453205263087864905748) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244321)) (node (node (lf 990879889489035404) (lf 8486276978811053899804) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115691389105) (lf 1080963973643862070) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616135) (lf 8560289131788860375062) (lf 61029942616135) (lf 61029942616135)) (lf 3178841))) (node (node (node (lf 1089541) (lf 126452897726488) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 1116998268757737512) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712209) (lf 139654083887216) (lf 1712209) (lf 1712209)) (node (lf 1657386792259289136) (lf 101166210727974) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1302663) (lf 14228217940) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 139649520484396) (lf 1450033) (lf 1450033)) (node (lf 1108007568620961942) (lf 6493929530858903093260) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 140204243140798) (lf 8560262142076933308496) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 819742003734659206) (lf 12214255640) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 128649974612020) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332689952801) (lf 7453232284685629177876) (lf 53332689952801) (lf 53332689952801)) (lf 3211569)) (node (node (lf 10671579287) (lf 7084369465202851627036) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 9372026953419035902006) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 6494001599448057430048) (lf 135805189808295) (lf 135805189808295)) (lf 3490145))) (node (node (node (lf 1237127) (lf 9060122664) (lf 1237127) (lf 1237127)) (node (lf 10994466657705893576714) (lf 1144030862041055272) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5704933443) (lf 8486511196778003169364) (lf 5704933443) (lf 5704933443)) (node (lf 1666396739890462770) (lf 936849889374634032) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5436088337) (lf 1117009264881107028) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607917) (lf 8855419034664868462636) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232909840411) (lf 7969759128750899150860) (lf 52232909840411) (lf 52232909840411)) (lf 3293449)) (node (node (lf 10404368998033136959498) (lf 16107044888) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 532509) (lf 1144034160575987764) (lf 532509) (lf 532509)) (node (lf 123709622460577) (lf 7674728321559367811092) (lf 123709622460577) (lf 123709622460577)) (lf 3309887)) (node (node (lf 87045020344130017658339344) (lf 126454307012636) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1630279) (lf 9150539929242110165056) (lf 1630279) (lf 1630279)) (node (lf 16712081641) (lf 7969849211738563002400) (lf 16712081641) (lf 16712081641)) (lf 3260783))) (node (node (node (lf 1269899) (lf 94567328546860) (lf 1269899) (lf 1269899)) (node (lf 3288702989) (lf 981879282806980652) (lf 3288702989) (lf 3288702989)) (node (lf 1531270608053633044) (lf 9150593986731289870426) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130791) (lf 972885284000301124) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 864776894657298456) (lf 14161191059) (lf 14161191059)) (node (lf 3557072917) (lf 864791188308672564) (lf 3557072917) (lf 3557072917)) (node (lf 990912328639266970) (lf 828744804740546580) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227925)) (node (node (lf 2214830101) (lf 1117021358502264856) (lf 2214830101) (lf 2214830101)) (node (lf 17114341567) (lf 7822284278442500816950) (lf 17114341567) (lf 17114341567)) (node (lf 15772442787) (lf 6272631657866327261206) (lf 15772442787) (lf 15772442787)) (lf 3244363)) (node (node (lf 1008911880453062800) (lf 9150593952646429409308) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 129207314768067) (lf 15033172044) (lf 129207314768067) (lf 129207314768067)) (node (lf 129207784521898) (lf 7969759141945038684196) (lf 129207784521898) (lf 129207784521898)) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 9328459800) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 123151745187880) (lf 11611185285) (lf 11611185285)) (node (lf 6375989323) (lf 128657893703776) (lf 6375989323) (lf 6375989323)) (node (lf 110620845065368920025317422) (lf 7674638259462424887334) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385055) (lf 139647037456436) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 8633941012189639344172) (lf 3154468903) (lf 3154468903)) (node (lf 16577667223) (lf 828743704692031500) (lf 16577667223) (lf 16577667223)) (node (lf 136905708208312) (lf 7969885260326791331908) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 116558702747780) (lf 1035922479140667416) (lf 116558702747780) (lf 116558702747780)) (node (lf 100617327796375) (lf 14227767348) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321423) (lf 720657311621971988) (lf 15101321423) (lf 15101321423)) (lf 3162407)) (node (node (lf 4228128799) (lf 819740897712701468) (lf 4228128799) (lf 4228128799)) (node (lf 106115624272048) (lf 8855392018564662329398) (lf 106115624272048) (lf 106115624272048)) (node (lf 65428391780423) (lf 7453205266386399789082) (lf 65428391780423) (lf 65428391780423)) (lf 3440987))) (node (node (node (lf 565253) (lf 136348770959384) (lf 565253) (lf 565253)) (node (lf 1035927981061849222) (lf 14630469672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12396716465226540220432) (lf 1080980466318344268) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132506789224625) (lf 8560199068592405823526) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1695903) (lf 15033171979) (lf 1695903) (lf 1695903)) (node (lf 62125695672361) (lf 1053936877918847020) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287332377) (lf 7453178237092054122508) (lf 53332287332377) (lf 53332287332377)) (lf 3252619)) (node (node (lf 2214797335) (lf 1008911876090232856) (lf 2214797335) (lf 2214797335)) (node (lf 16644571321) (lf 981901273039798324) (lf 16644571321) (lf 16644571321)) (node (lf 1585320401457250336) (lf 8560036929110215540756) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391797)) (node (node (lf 14966579351) (lf 105563585773596) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 123158187999296) (lf 14161633475) (lf 14161633475)) (node (lf 9076843046387410583718) (lf 8560036935707285307424) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408231))) (node (node (node (lf 2751668229) (lf 105562176487464) (lf 2751668229) (lf 2751668229)) (node (lf 11745468587) (lf 1144037459110920232) (lf 11745468587) (lf 11745468587)) (node (lf 14295916739) (lf 8634112170965712289876) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 101166881816624) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 1117012563684425818) (lf 14026940557) (lf 14026940557)) (node (lf 1080969475564880044) (lf 9150593961442522431532) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1558295504352788506) (lf 909828289194442764) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244301)) (node (node (lf 120407060603027) (lf 981901273039798296) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 1117015860944044084) (lf 1564735) (lf 1564735)) (node (lf 1013431976446263456) (lf 7674755343157132083220) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3178821)) (node (node (lf 106113677910173) (lf 139648446742556) (lf 106113677910173) (lf 106113677910173)) (node (lf 179227241070663) (lf 8634058116775067467840) (lf 179227241070663) (lf 179227241070663)) (node (lf 61030076604459) (lf 7969930276531855818784) (lf 61030076604459) (lf 61030076604459)) (lf 3375473))) (node (node (node (lf 42334217805837) (lf 1008900883859898412) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 1080958476085526572) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237829) (lf 9150621011627589025888) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089207) (lf 108864000081990) (lf 2089207) (lf 2089207))) (node (node (lf 12013756563) (lf 1008892084880637976) (lf 12013756563) (lf 12013756563)) (node (lf 11437260579116744491030) (lf 1008906378532012084) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14832853149) (lf 8559964871516177481748) (lf 14832853149) (lf 14832853149)) (lf 3277079)) (node (node (lf 121506840682651) (lf 10469310492) (lf 121506840682651) (lf 121506840682651)) (node (lf 140200686117023) (lf 8855301946572114755638) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906660549) (lf 7969741119849947774998) (lf 15906660549) (lf 15906660549)) (lf 3178833)) (node (node (lf 2886000675) (lf 9371999917527620468764) (lf 2886000675) (lf 2886000675)) (node (lf 1053962173196812426) (lf 16643981388) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974509) (lf 8560081973902582349860) (lf 1974509) (lf 1974509)) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p35888 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa3a810cf7f0eaf1eb43ab47798eb21de2383c8010e0d407e03680cb04ea010c040501d80ee06ec80a501b82ee076280cc05903620c5409b472d8362030a376c72d04b9029637680a4a02f039421580c2a02b03947efc42d01851bf67b880848dd7029437587f10dfa3f7c093501387d628fa534c60514d140463b386cea01f01cc3618feea01b1fb43df4fe1875a3f827bacf7501493d1614f8f44a0171da43bac8030ee9402603c82ab01850ff603d83fc8dcf029437388010d9e019c0028f46a00f0b64061500581c207ba801c39d03d93dde0528f7702511dae05286e70dd620043f886cf0ed640060328fff800e0f627fec4cb07a9100603d84009ff7016415680c29ff301ac7fbcf9903b93fd60d2806f1fe91c9e17e87269feb03bc17e8f969fd73fac2004ff3807202127f8c6d30e5d3fbe20a8f809fd33fa40524fed8efe10fa7f5c02701853fa63758fe78da6019a378c6f101493f96353836e9fc704fc0944fe18bbe0fca7efc2fb04753b6629b8ed89fbb1b4c3c14fdb8dce02927a3cf4704613f6634c83388fdb20143f686569faf18fc1724fd5848e00f40314fd38da61ce27e8c13f019e092414c87269f9f00fc0324fcd87260b327e5c53708813d5e0cc80ab017a1a9c311836d0c4e0e4417247279efe1eb4393822f001e00147ab4f7f8dae1c047bf4f759eea08ca7e4c6a706d91d563ec87549f8f18fc1704f5b814a3d6c0ee4fc584da0b727b0c015014a3d8435d47318f5a1cc27e1c0c1089d1d8e3f887629f8303c47a44fbf87460cfa3b8c7590ee13ef60c38ef09ee33dc40524fbb809609fc7dcc20304411ba637480a49ec702947b181509f6f0e7419f4ed9814a110476c86e69f6b3e640eb4fb3872e0cc27b4c2011ed13ec60788057037a04da7d7c0c7010201947d6c6d30dbd3eae07781269e77016479d4fa988aa11ca12bc07104ad3e9e16b82209f4b1e243ac86e4925b1cc43d686e2811f01d406e8283011d1b0636087889207240c4968b45021226ba481c903020e042c4f5490392c604344814fa3855a08ea364c45509821b2279dc2ad1e753e86334868c8f3b20143ce4f9f9ef21cba228c53d08a21a3a3fbc7f90fed1bbe37780a48f1b20143c64f9d83d20e8a403c809100e3caa37ac6f510061b427a4c057037a3d2230cc6ed0e4a029430c82348e5b02947b0872c8e5720043954f9b83fe168411a47238fe21c8a7ccc7170da71fc43694f97814a3ddc0974f9581c6155c0fa47378e5a1cdc16446dd90061b727a0cf410591023e025808e9f2701c40ff8f8304b21c847c8c8030e593dd67ba87229f1f07a41d24f718dce200436d471f819609d416446c38ee21b0605286c30de11ae638f87270d721b04367876f1ee13e3637580a48d7f029437386eb0d721afc367876b1ee33dc40334f8b87523e2605283db0dd63e1e3f8876a9f0b1c9c3d6876e9f0707fc1184f81875a0f827bfc0630006049a39bc8030e6d3df603d842901853dee7bb80a49ee73dcc0524f798fe21bf27bbc6fd1eeb1fc43754f738dda3ba4093473b8d821cea7b8c00707b53dbe3098a7a8df3200437c4f6d807a033c09f8f6b80c63cfe0528f3f0d9d3da615a8059061e08ea386c7d90e193d4e7a9871e9ecf068c0934f6590021c7a384c8030e111d9e40087669ec71c247b0c8030dd13d7e38981d89ebb03540eb80a51eb73cfc3894f5981e204da37fc6ff0fb21c927abc12700c63d5637c8f5390021b3a7a8c7151e9f200c37a4f4d8d821c9a7a5c80b0f9720143e54f49862204da7a3c727014a1b043774f4583fe08ba7a1c2c71e83029439a8f3f90021b9a79ec059056a3cee100823a8fcb203c31986c78d8e1f9279cc6690d563cde761868a9e6b007c799c03304413b1625984b508663b3a3a7c6691d891b2e365874e9e63133434f4f2f8416083433246c988ea1e4c34786c90ff91b3636688069e5b073c29e4f2b8cd21ab239fc8050e7d1b3636687f30d1d3ca607181f29e4f19ec199869e9e4b19a43474f23840e00d2790c78f08e93c7e33886ac8e8f20243a34f1d8a763c6e3c688050f653c6622a84748fdf1fbc32b478f8ff21e3a78bc6750d611c1636487049e2b1e2c3cdc8090f353c4e3cd88090fe53c460f485608d8b1b143a583029e1f0d2c1a682f304d53c361d18f0b85b60b4c0614f09856209aa783c6a90c623c1640388090fbd1ed629d84518fee1fe43da4447888e02bc2284f038b9a281a780c01b00620f5277fc20504060d3a77ec34b069e01e410182b304d53bee1bb834a9df312a425081029def14040f881ef03660e7a77ac0f5022d12de1dc84b69de701ec21783b908013bc607881168ea320043a84eef815e02fc0f74eed80b61a0c1f34eeb8eda3ba63ec86fe9dcf0f9c2d585af0cc93b9605a80bb0069081e10282070cc93b8e33c869a9dc3196432f84b28f4b06c40f741f790021e920f8c1f7015607c276fc42d089d3b76070839d05c93b6e21e87671db320043bf44b780f610bc1fc44b1896e196c2584ed78aaa1a8a76ac5470d4515260da81ef0a921a8a769c4b309621a0c7684ecb80f60ecc7654ed188563b3e02d83b107cd3b360da854f085a14ba765c42907f13b261f585e49d8f0fac26f4ec58d1a1aac761c7f31d8320244034ebf8202059a230c66d0d1d117e22f846100693af610482b10485) (ReplayFast.packedGroup 6 0x45a60ce8f7b9ef604b23d0c5e306be09541a4464b8f4620443d087c90c0e178432586a885cf0a1c06e809285bf0b9c05682dea2cf0e840c486a2a2cb0dc48b1c2ed069145861d290710ac1457e1148e26a2bb14f48adc7b7102145663c7880ca2af140435151558a02121a8a9c67b22a3175c34e514f88c613ca08cc11f003604628a6c2b3071d452e22e8486a29317e4351514787720f9a8a2c6030d45450e2ff8648a28317f4351513f809a44f61d983d4a2771a6c32c858ca207175c88151398bfe1a8a89bc5d70b1544d6285853ca26713f422e8488a2631174246512f82c20652896c687097144ae343832aa253116c24551278cbe16342c58053076a0f52892c45b0911448e28186a2a24313ec351511f84ca0d3a2f2c6070bc944762b485eea23707a41d051198ad6162a88bc50b09b93c86790879ea22b1fd4347511389fe44460b084f2a21f15b42b58034a21b1174278510b80e601c42f2500785a2401a0f0c1e703c2030a884c5fb0d45441e16b83a2a20b09942f851038ad21632880c265069143fe16b8644a1fb080c13550f980e601b487c50fb8fee1f3287cc43b081943de3cf90f58fee1a3a879c3770d6143c622a84dea1df19fc35b50ed8ede3e1c7a68f8d001608c2875c07308421ee2874c07501b6030a873c01b0441403680685a4a1cb0134048507981c641e2871c6dd0ed1438612983ad21bf0f6c86ed01100cd3f7e0da80e31fbd20064008eeb025d436e14d839306d1436601f80d104a6019a86bc29b07261bbc3ab8368a1ab140c0cb50d3807e0f6c868d01100c9433e15783971fad433627d81672197006c04850c981f240aa863c52308c613c2275c4eb1d7d431633f86b0a0cf020483381d8a18706dc09b50c1872642fe0cf8fb4a17b06a417e8126a177118c27d851b09e142e606680450812021282fc5fb20bd1cde13781fd0e6d42de17080c1089542d60d8839b03e942ce2a986a28aa31544351502f8aee40ba858c0e1030e42be0248090a15b01d40ca50ab8a0a1a8a1ddc3bd07761992854c77107b13d8e03882a11ec51bb603882a10dd93d4e7a982309f570bf47d586ff045d429e80b83d4a14b10ac1f350a388b6121a850c28701253e7e7cf825ca13f115426c508781ba421a84ec1fb1faa3d4c117509b86b2043a7ebc0e51fad426620c87b8a12f015c0de80c2a12b153c0fa50938cfe1484359509180721024847c065211b3eb4041508b8db21e242205089809e3bc2801c1b12005421e141804b012542160df81369ebf1be47af50838ad2162a840c5f90be51cb602b872ca0ff18f4351507d85463e3283dc0c1089141e62a781f2a0ef0e3c83ac2ed069d41ce1ba80c2a0e30abc0e09014a0df0ea41ec506d8eb21ca2835c05307a941a62ca83e6a0cf1b7438a506585f608ca831c323063a1992830c2990b3218ac30f505f8ad217d2759cf9903b13abe75984271d5d41763838152a07300e40639038a0b7102404150598a72076282bc42b0891415631c86a2a0a70ec41ea50518f723d7a7f6c7b91fd9413e2388110a09b05a408e504b82d2045a824c7ab0c41411e0128220a08b0a243514fe381a23f8a821c3a907b541061cc8334a07f19fc3574737852e1cdc12c503d8efe10f281dc0df012540e6040892d04b140de07181eea05b062c3515017876e0ed4332500f80960a240494ff5834e1ee27f9c0631eaa3d9a7f1c62d083610fa7f0c67f0a421aba7edc7b70a753f4608d850503253f3607184489f9704fc7b34faf8092061c816432f8d0e0ca2193c3270cba0cba7c2cf8507b51bae02c86ea9eaf109c7ab46fd80da1bf230cc2a70c313b9e02d8ee69f2710748074f6d833a3db27c0c0d308793bde20c8fca90130a6c7e6480580e63f82401c2a51fe9200620f8f808ff301b47d747f18a0a3bda3f7c05b202d1fae0ce8fe28fcf06747e847dd882e0f6a3edc06d1fe51f6614f8f9282a301bc0a8408580da021212cc07104b1054e037815282af01bc0ab408180da02021f8c07307e10fbe03983ee810701b404147d38876102a12ec07104b90fce03983f284b701c412d415580de05523e7c7f90fdd1f063fc87c08e971fe43a5477b900a1dea00ac7f100291f1e3f887c68def1fc437b47b990023f6a3b9c8010fa51d7640087728eb71d743ad47458eba1d123dbc7b90f6d1e8e3dc87a28f271ee43c9477d8f721df23e4c7e70f9d1f0e3f387c28caf202432b47bd90121f223d7c8090f791d663ac87dc8f5b1d643d747898eb21e223b2c7590ec91eae3d687da8f331f643d547618fb21e6238cc7d90e311aee40186ba8e3b200c3b046bd90061c7232bc7eb0cad005635e80148d771aec00a4fb5819e3ed27b3c0ef1ecd40c60cd90309f4701647d14f318cf23cc2784c0791e110fe603d83f8812f01d404b409380ea024a11dc05904750fee03d83fa87ff01ec1ff424380b2090a11fc059047d08f602c823c84830164120426b80f209aa1f3c05b07cd04de02b8136812b01d404a4ebf80ee3afa0b3c07702cd3af602c8ebca06b052c0ec4fb59f6a018a819c1b11eb3015c7ac503180de03b40b581509ff314e47fc502f8aea00d2816c0db012301d4048502b80ae06c409b4cc9999205b40b58ca6999333240b78d169f57069417e8faaa053008c01883e6a04f155c22750258a5e118c27b50238bfa)) (q (ReplayFast.packedGroup 6 0x4ec6c648378d320ccc6be88628c7b133431e926f1d1118f62a0867900b6015c25c865f00b21a642df883b0c7a008c00b811b106e04ec09f8d1a907718f405b80a90046005c0fa83990666046c02d88370276354c6b48d5d05fa166c451483780ae365c1268862906b21a40ea885e8c7b016402b8023002e360409d811b1a79150641b863d0a8212ec41a88410cde14ec3d88ec10d5218342eb883a906f18f42e98836905319c472b463d8c7a208633c869c8c7b20d42a0884109761a5c31e8821104e387c93388370cde20e43564821908220843388017004a08849338603106e14ec3d88ec10d521834321883a904319c417d805b00b214ec3d88ec10d52170441b8e110c1a20ea31ec541108220d434b881b097637bc410915110520ccc41386710c7a395e35488399fb6204231ec05b00b2170441b860d0c2620ec41c863d2205387e02c80571c3d208641a805b00b2208c8a888290666209c33883590a7620843d88ec10d52170441b860d1076390e30086429c3f0d7c7d3454190c6395c25d86990a820ccc33a80bb015220ac2248d7da4ce016402b88a1118608a47218d7d04a604fc70f839d1cd5215e11488368a83215c2a087bb915a20ac0ea88bc8a8302dc05481f5117a22b42a087bb0eb6016493b8dbf049249d293bc25324eb0e541af8f1690af217c1a98856a4e709e416e523986ee0e8a427c84f247149c627f86a2a4cb016468e824d1a1945461a988229f4f0bb41984e6b80b236ec1268de09c23005c0128fa7066937be02c8e1104a209346f74e1180b2390c1238e109caf02ec054805900ae45442278e6b24ca395a8a8c67522a149be05d80a9089137e612482471bf149b6431926b914208a44614e6b817602a402c8057089e36347178e5706ee39ac17e88a09caf016471780b9016e02a40fa82e51b9e395c124881a9b9f015c6c6813f1b9d49a63018592a4cf016c02c85670b7d49961bd8326a0031b543b69000a1b7067c86d52638d7208c2930c2ed0695497e0fd925d854e08c292dc11b022e14142434fe79fce1e0a92cc01f004e00b4019845f0915495e3b18776a4ab3b941f352538b664732928c0bf015e07d2927c2b1041209f478485f905c149361d983f8a4971a043585249853a032c7c6492d9e5e08ea387c2710e1e0544001800f12591c3e387870d0e621b8412b80050101491e26b81569fcb06b41548fe4925b0a5c4965245834603bc097524383561bba920c4650782199291fc4ed096d48f614f8234a47706a409751fba3f6187a91cc817105e0434411484fa472211c085884ea4730424083888ca46f016411e802b018548d633e86aea46719ac345523188b648be3438664a45b140c2ae522b8d020dec3595229836645ea325c50b0c96194432685e11e961aa2325c50b0c96487a913c6690d15489635081930322012404952238b1a162c029913ca4431a1c257521f8a16136290ec6050aca178290dc04d012d486615b8632a42f386c71685df1c6d239647285c910e13d4e7a98066a42b19f4358521388760fac74052118ce608a4806520f80f601dc27f84f4a41b19dc34e520b805608ea904c4cf23c1481e76086aaa3cf17e48f3520582360652682cd111a0a05b464f520380ea01e4301828ea3d701d403c82d723d547c603a807723e1333603f83eb1999480628084cb224947fe21091fd8c4647ee3d586eea3f3342c0b68c96a3ef173434651f18a0607a40c94d1387d61782447c3eb09b1214625f8f18906301ec03b84fd23e1206640c8851104a043441848518212041c44748199032212408588509a1f343467882fd0492344c1cb8d0ea3eb47d40a182fd1a7547d60a18d50a3e70fac2f347958e8a1e527e8c0750052006403b8fd1031d47c622e84f6a3df20443db853ea3db175c34d51eb8c020a3a8f4c4630a4a13e28f3c07b00f217ca362c6c51019479618186cb0ffd478e28584daa3c319e434f51df8166029c17051dd8562082411e51db9f9e47667aa8126a3af0ab48e651d5809a024a8e9c20f042219928e8c66504220d3a8e7c071052e1bba8e6c20104790fce20e83ad07c2402c1f951cb81ca11328e4c0e1073a0b728e3c421075a16841f051c58b420f7a8e1c0ef1eed4706039841f0f7146fe1298e34a37b0a940d68f8ca37701248da51b9828604b28dbc5330a3146d606e827b012546ce33786aaa36303840d980c2a35f18fc1ce82dea35b03848d5c1b5018546a6155826b05c2469e2fc85eea34b18fc215844a900f201c3f951a388aa136a8c9c057232544462319110a34310142018ca2a32f465c19e519f8c66467636387faa32f19e40d99196a1a343441ec519b9956050c648519987f217da8cbc1f5099e465619a869ea327016c258464f81c6036c6544307a1ba0f7a17fc2ff0c9e0c1a8c8c26f04ad463e01c84050105463626b83ee925b09c449647338eb21cca8c5c04f0235462636d8080925b02044968256a30f068c0778150a30b10842ef82a3019a101404186db0e561d741f8801304b9460e7ee843ea3033eb4040517f81a610547bb504f808e413a8bec5df0c4145ee03c82b301851bd623886f500c945e607580ef19251bd637a8110a2ef1aec3684ff19fe2095a8bac053006945ce2b891718d0a19928b7c29703fa09bc12c516d884a165c1ed516b8c5a0b328a3c42f228d) (q (ReplayFast.packedGroup 6 0x42d607090b48087010c93d464b8c0e192a923c1a7248d471621291c4a0b7033482d51a581ca46928d8c2af2361433628190cc9f8f03947e35091819a4242990c2a104ad3bde06b8ef6901303544044805883a20127cdc2a31f351fe601c87f8a62313fc988530189fa4c02979c20b25e54aee20a92baa57306ec95c531f83764a9a942c0412509444627f9110a18703e48615079836a41e2881c5ff2205428606f90a0a007038480147db818e1f6a88ec5fb22391c862d687209ad313346b444eb837613aa98ec5eb05024c6e986931701254c661d9848ca62f007400f931584d603041fd53138b42498a988c16109e94c3e0b084f30cc60d3a986c0ad015e09ac01983fa9bf7091c1248dfaa61710ec29d53098cba0d22983c7f70d194c161bb90eea60707a4916530182c24b0297fc5d30d3612542dc52fd840208ea97dc2ed06514be69109032a5ef0dec92552f5855a09023b5c76b0002003486852f3861608fa978c201047d4bbe3dc92ed801a0f62975c3f920bd4ba687d868ea5cf19842df52e58ad217ec2c652e3827e214a970c637233a1a4296fc66306594b767aa8064a32f0e648cb52db873a4ad2860c1450076430296cc0df0129498e6c99262a47b07fc91e52d78a4a453a742c04f0239394e7428e930bbe394a96ac35b06ba2a02969c0e501c2157a968cc27185a18146194c278c1a181c61352cf8d0a4b362b385b8a5974b2c2e385cd14854b2e52485c918554b261a782791df9460601c9180a58f14e422052c58dfe04b2961c1fb054a08ba960c45d09e54afe3329017257b15cc01a4f378cd23cdc35452bb8756100c1f74f0984123c228c0c0c72302018a95cc43109da14ba95bc0f91e914ad607081ed03ea0b7417292b38a06438a958c01f0766496a957c1bd071d4ab6132828ca5571834355880d0e961f0418086530b491c8632c865f1e5e0ab411e46bd8d7a1c82954c409008a033420b83a920de1da47c3871d0f060f2425f843c9caf395c346525d8b42497294bc175252d4a8695087fca54f13b40b3529f833a4a7a952c2210b214a8e12b8731239d4a863db8542a53f03547bb529d833a4a6e0758128a53306ac094529784ea020294ac35505914a4e36786f902514a460f4884ea51f155c224528d8bfe180c171528b8d4618ec170528981d61b3c37c87eaa08f005c823528582ea4a12943c07103fe1aea942c0c901054a0e3438330a5031414892527f8cbe123293ec683097149ee13a8084a4f3159c2c552778de21eb428a45a38c1a168a93ac66324df197425c526b81a2092414c92678f723ddc367800300c549961ce8fd6a3eb18fc22551c383fe3d1a7c1c29f1f054276123909c900f201c7d051518a8e44e2871c6010d45434e33a869a9fb702e405482e49ec30dc47ce4eb39d663f52744c6871f4d39ae276924c9caf195c3f94e1f8eda3e1c7748f8d001204a2708c5670b1937be32f8659096937862ec85670b21377e176923090a70a9439345c186b6214a2dec5c10cb216f26edcc95033a32426e7c6690d5137161d683ee9b7b068c8e14d9789fa1a8a6cac47f0d4535b63fe81c50f6e14f2413c0b7015207d46a947bb8bf20fea2a0c82b0d2a3634349869900b2015c2a082ed0659150605b8827015207d434a8d8d0d32150402d805900ae20543dd88a11b9636e46b6841701a604946ea82a70d871b0c8e24d8d904e1a5441584cd0046005c08d80b7015207d43dd88b5110e36344314d938026001486f4d8d821649926bec6750d39209e413882a9ae317fc2c54d0f85ae0e92413c69500b2015c41386991a1e0dc41934d5380ae351a687c695099a209c6b88d0e824704940918f609a1f1a54413869900b2015c01180171af604ec08d8d2e91471b3c3b383d890d3438c0414827904e20de33d83330d39209e34a88a1106e016402b8023002e19e426688b5110e046c085882719e520de02c80570046005c33c84cd0d3a22d443188870236042c4138d3f04a604fc696839d1a1d209e431822911451a5677188631afa3c9c41b805900ae008c00b882b1142478434a882710d235fc1cc813b1aa647d26c0c10b08f135f66be833523c135f641b867b10c61a6c41580b7015207d405c88690492175c3dd82e51b8935c641388629ad73f54367822d0f7120de33c88369a3718ec35148358752434a413c5d324d518f67e982c88a8320ac05b863d015207d433c8541106a209c02c80570286052c6b58d71049a206c6ba483580b621a441a8ddf1bba206c68d8de4906b015c09f88351b26093440d8d9490af09240a48d22904f215c4134d698cf2215a434c05900ae35fc09f8dbc8c7b19e42a080590d3618f4434881b1c81354e42b811a903702ec054881a90d3008c00b8857023620ac433c05900ae050c0a48cf28c7b150433c863d106f20dc42bc05b00ae116c25a4837905622d425f88bc904f21a425f88669037175c227463d8c7a0ccc2a0805b00ae008c00b926f1b2619e425a869b08b6046c6b1813b0ba6206c42b88268c7b47842a0c541106e18f26a3cd47027e051467b4d479a2204ec6b6485f846a1bfc097483b8046005c08d4837892e20ec42f869924de20dc02d80590f7637846ed8dbb1a37166c451d2671185217e05d80a90892373a41dc0b7099a125c0548023002e07d493788371076046c6a3483b80ae) (ReplayFast.packedGroup 6 0x44de16e93d49a3f0d745374a01805e00c498a4211a62e084401989f987820ecc952421187f63b94108820313eb0f542c8497d80960242271d27109c625f435184e7069a0d3c33082ed13ea4d9499592e9071d27d605f83fb076644da4bec97d24e2138c97489c0936f0adc146497da07e25f493884e325d226dc89089f8930b48844c249b7a2420d5c4be927109c64ba44fa4985a4de12bc1c7930892fb49c427192e9265e138c93892e90a624cac9508a231402347c4e689cb134225f433484bd0d1e1fcc7608747130a26dc175926f071e0d2432e82f305ea12e49ec812126ea271a995c0ad01820b441fd828f003e0242974c2d7051a0a3c025809101be43fa950c66309de0d3a4c2c9cb0cd20bb41a7834909de0d7c3558613130a271a68fcd1f06a626ca68fc4bd06a626d4334868f0fe63b0468f899f275a184c4d685670ba24f3a68fc2ed069e0d24277835f0d56184c4c289ac94030d5c4ffc35b161127ee3098b1293f327141a989aa93eb0d6c58849858d0a4d82271d2712242138c9b293d313824cbc9c59235274609541f489f525d2261247bc35311ed26164cf89ab130a26b24fac35b274648d412a83e906ae4e645888af7130b159425e932a89c7448493889f5130a1a8c27189f926822d124fcc9f513f22d241ad89ee93f3098c9a2825507d2270416b93d50c860fec32285c50782112407183a306821994333868d0fea1f2c2f3856516860d6c4f449f58bae190c13c858d078226ee1fd84290c8126164fd8c3113f62c9c890826324e21a8c9a284e706b627fc4fa89f90cd212f499782d72712190c50089bb0b8a07141759227130a0e8c3f9822906be1d1c1804a018c8619142e284372542489a4fdd12104c6095493883e9267a1a8c271835b268a347c16b93d50c860fec32285c50782112407183a306be0d043328667271a1fd4405868d14024f6c4fd538d8f96179c2b289d69a3f0d6c68f938ca68b4f649eb803104f24f541fd4d1f87d209541ad8d1f04f24f5c9744d1f87d20d6c9ea92e907f600c49ec4d099a12347c0b68cb0a5d34ba41a989c6a5d3159433592e926894f662b385d10b1a162c10f83b31dca0fea99ed12104aa0fa499e82d70d464f5427183fb0c8a0f041d9858b0b8a174422480e307460d7c1a086650cce4f643fa880b0d1a2dcc5b293db8c261aaa9ecc7cb0bce159459253d78ace17442c6533da4e24cf29eac4290c894f4e1bb86a30d66139c77dc65d1df54f4621483faa79f1a0c2dc517385da45ca511c3b9085e0fea510ca211452288c30991b2a79b059c83b53cba6121aca937d3cb037206f4937834ea7970d241a6865d036e12e29e4c2ed07060d2272bc4551cad4f1e1a481b902cd4be697c84b0a78b19fc33253c38cee170a9e0c07b08be121c24483b3271f044c01a538ba71e4e2a98cc07b006a045c98c53bf817e0e3a789cf1309bd4ef66f08592a77702fc09b50ef86be43ba4a4c35312914ee60a78192a76f12f461252e9897a4ba29d4c2eb05f1009e01393a897cf0d4c5f34bef86a62fba9dac46500692fb61a98beca767042c36453b186a62f625f8c35317e14ba697485e697c70d4c5f153af86a62f7a3dec7bd0fbd4eb633883610d554eae018801f02354ea605d8400a74f0f0420053a3870a4e8a72bc5650cd6395a9d2c679095d4e8e34086b6a74319f42e1539f88024e761e083b30b154df659f937d16894e6e33484bd21ee4db29ccc9ad06ae2c4a9a5d34b10194e5e25e8c1ea467171c9195383897a30829a6c65f0cb212ba2f4c66f0c2617a49c187c906be4d329c1c4550aca19bc2f487cd0fa21f3c3d182e9270643c29cac32b272706dc07c8166a723195423a538f86b64e361a989caa71726cc1ab8b18a7130dc4930537da6fa2d2a983c669260e1f329c3c7f70d214e161af9383829e0d2a99cc5d30ace4ce293cc5d324f14e061a98bd2a6ff19bc30686a8a6fb2d1c3258b40a6f34de4633537b81ca0b9299cc6770b714cbe9979338a6f3183462f53778c0e184c614537584520c12630c6070c2631829b9c10d021624229b8c3bf006219e425c924105da04da9b7c6070c262d8a9b6c455243d4d5e22a921f0cd24d5a9b5c03526d30bd49b3c4670cc94d9633a86aea6c707b42ae536189a212ba78ac45521e23c54239535f8c261d3a9aec467026644b29adc6131e713fb61ad89b68f6303647f6479b8f361ec29acc1090d914d5e789868ca6ab06bc1d15353897a11e29a8c2d5052531963028c648bd3159430985e8984f309c617534f8c0e3ce29a6c80f0d554cae99584609a9b087c2c84d439a8635343538d4aa6971fdc7d053498c1a46ca9a3c1af01854d161ad835313894d0e2cd8f36a6830d6c4f5533f86a62f1a99ec9a306ae2c2299dc2ab05c9270699d835b06a6270299dc9a706ae2c3299cc9af06ae2c5299bc33b07414cd633a86b2a66706bc0f94d659a32358c29b8d64a6632d8c3098b70a65f0d4c1ad89c8a65b0d6c425532ba1f6179a994c4bd097e24c2993c1af03dd1c3e14d870ea1c3107487050678192419a7b1c1a51ec51bb60d286ec9ff3034c7fc532581a64b1a94bc0d5252d168e33785a2a003034c800524980da49228b5c0d922d540d60679034a36f10648db480183562002991c2a106dd3eae1528faa9f27034c7c952ad8cc20d2a93dc5fd2559)))) (q (q (ReplayFast.packedGroup 6 0x12340bd86a30c0209ac4e38f0f20ee1974357499ba07e4f941ff83c1077e00cc1fe80c113863bcc1f4899b16aa2d7c5b9850b226e4f045b2499ba7ca270c1ff83c1077e00cc1fe842901823bcc1f4899b17b22f8c5f893c106a62b9a5f1cbd917c52b9e5f493af17d5266e9f289c30422266c1ff83bf07661414246803307fa030413583c11de601ec1f48aa322ca4fac1af8bef06b22bd47a58ae6a7d73c3c0bd93369337270c4cd4b19a7d62c6268fc4532441270e81f93e51a3e270a9b0d36114f54fa6541835d13694f068b98bee93874d8c4e193e507fe0ecc1e0801f00660ff421480271de608449f48505278212ec59686690c020fa4967858b0b8a1a2c3fa87cb0bc22c929f4d3e507fa0ffc0189363017e03049e683ff07660f041fe84290c02164413c8644a6c74f942f483fea6073c241a449cd86aa2a0a4e3c34f06960acc13549c3a7ca347c4e149c58a024c0c98c49c3a07e4f941ff83b3077e00cc1fe8429017e0304108807b138614042ae9363091a05ec351860104d64fa24e1d3e507fe0d6c10889c30a0a438c2f449c387fa10a477983e906a627144e689c30bfe4b3c2859137138d4fe61ac8a92953b0d6454e53f5817e059a9b1c0bf0a024d8a851c4bb21454fce330834893370d6c4cd53e584224f7e27e9138a60f4c1c2f053858bfe159c2e8858aa7031a0c3325363815e10a49b153719d823c7a87fc7cd0f8216924fcc4fd08ba014c027848c9343142c3cf880d222e26669c28f2a8bd317fc4fc42118bd226844cc82110bd226841fe8429168a180487f93809e97184c2f08f4b23654c562ff9314934308441fe89a1017e0ffc7799370a7b30bb433d8664934308444d08d1f8bfe4f625f7c68317dd2f6630090fe934340fc2f482111342347c5e68bd9179e142c2ff8ef307d20ff421492cf226e2f429d7c50b226d347e1a98d1ea6af0bb41a852a185ea0d2268fc2112542347c9508211134317fc9f289a0a54340fc2f48b4104222cfc5a5850b07d244dc5a182110bd22cfc5a5850b07fa0ffc06080bf077e45cc5a58b0d15f60e3c1b083371cdd44de2f08f4b268129f69508a7c9a3f17fc35183fd07fe140c05f86af27aa00c41e083b30cba059c9648590934317fc89b498f931e347c4d0498f86a60d6c4c745e9a07e17fc2f44c8396260d5453d4bef8476170a2f4c2110bd23bcc1fe83ff017e4dc22f4c21127be17a25f3c10b08e917a62f4821117ce0fa49d793f527e64d5c5f78c82a6af4fdc4cbd36d0a1612f49ab879d0b8a1ecc4cb853aa7e74fcc9fa53f786b22b6a9facad506b22d429d7cb6d06b22bba5f7d39b17db0d645764be7842217a41fe842921fe0fa45f793f5275e2f9c5f793f527362fb29facb5127e72dac9cd8b5a97df2fbc5b645e98bd208441fe8429262917a610885e927bf4f7c9f2d3e10d46140c1fe83ff018202fc9ea803107820ecc87f93cd04f216429f0c42907f92a8e1a98aa28bd308442f493df93f20ffa4cac35913292c4612a834e94f329e458845e984224f949f893f30bd24f841088ef307d20ff421492cf18324db428587a310224d041a98beaa683184c33786a88bd34fd41088ef307d20ff41ff80c108520efc1e092cf244617149ef9341097630742f4825513094d0691383530fea4d045f253f584223bcc1f484bd27360ff41ff842907824b3c91185c5244e1fd43e583530bc22f729f9d3f104223bcc1f483fd07fe10a41e092cf244617145958b23097a4d5c9138b4f26821fd29f8cb2d06a62f2288ac2eb0fda44529f7c35915a52a8e1ac8aa2a7db0d4c1ac8a98a7d70d545404a7986aa29e2587cb0f06aa29da552d3e706a62a929f4d0771e1d2a961ac8aa4a7cf2a0c1aa8b1aa7cb0b5c9f1d3d507f94f861a98be8a7bf0d4c5ed4929898224a289bc9f9226e10029eec02f04d54f6e0848932a7b30ff41ff842921fe27e29e6c167279a0d324d3ca7506ba269a108c5ff04214f4e1aa8b18a7330ddc9e5538d85da45941b8867b06663c24194537586ba267a585c35516154d861ae89aca6bf19ec1998328a6b71ebc3f9534585d619cc32b53418f96178299ec6611df947b633c91eca657038416e80bd03d94c3e08588f8a5430d5458a4f6f86aa29c24fdc9fb163526be7b78a828f93184c5ac44e38b8a190a108c4e304221f2495093d324e226ba4c7c359131d4a8693893d31343262c1aa89a08f93138c108835b0f91265e21b86408f934f4c68f4211842249bc27187c9132e481698489a693332b341ac8b44932f1f24271835b25411f26108926f09c648143e4899909c6084493792050f92288c4fc83fb08524b3c98a899713370d644cd499788521a8c32084e70b8a0d341af8359133a4d7c4cb49af86b20d4c4c747c9944601ec1f489b5135e27e41fd80c108524b3c4d686130bc21f2440791b306be3c3c27386a2a4df13fc987520589c648141ad926ea62b175c32052cf8ba24f5c2de8647259e3cea902c35b0422138c4fc83fb240a10a432085d725a948161ae89f907f610a454186a309f6139c3208a79069a17142e884bd06be4d6c53d49f98066007c4fc5137818202bc89b45e18aca184c2f04d1f86ae347a500ca01262e4c6c902530986b2264a974c35306b22a5a902c16124094a861ae8a748423138c500821093330d644cc526f86ba29f254fc359153d) (ReplayFast.packedGroup 6 0x501450085092712510c56d8359141612f45708ab3107219b434787f30ffa3b043db940f0a7610ec5624839951220e45484ae1953e2bac55f8add88761ed2505c509159a2b4455c8acf0cd2181c21d8f070b9a282a56dc3c30bba0584a1f940514021424a21835915c22b6c56e8669281e20343fb90f4a80b0ddca02544389fe44e2a20c43107f528060b084ff140213d2a1cc509281d0b0630382c1278150260858850a7ff080c29450f78ace163a87ad1f714192db62ff93d6932f17fc2c945dd8bba2cac2ee83c316da2c8c99490f51642115458e899714e22c9c57c83eb0cda0d5458490f723c5265e5968b2707d6192c59485ff132d478e26c93ff09bd43d6a2885dd96da17720acc15902fe3c322eec5dd288640fc1ac8ab506b22aac25e835306b211545538a870cda43d43cf8ab115260faca048ec68bbb0f0ca20903f06b22ad41ac8aab06b2177455b835927360fac55845dd88aa12f41ac8a89158a2afc175866d2736142c87a868f101a1fd435485dd0fd91ed63da868e96db50f41e19439265251445918b2b1642478c3cf8b6d029e4e249f38a7d14e60fac9b651e38fee1e3c7d483c50d221a3c79b86690cd64e145b34b6da3c643c459e83eb16d951461e18b1ea87350e4a19544f82162562a26c191032a036c0495439a87e510c9c4943d029e40fc1ac8aab156e12f4a1c544b88aa3b1aa24c43b288f181c3185445803a00cc1ea54398cd250e2a21c3c328830d64554543f86b20d4c549543d870a492a8b8c56722e150ee1f5939aa87343dc8f1c45523c550de60385cb1479209e413882aa86b14948885431a8622562974c4bd09822542551caa316312c369748b0ca8670d6455a5431897e308a62ecc5d098625a2a17c2bf278150b633892aaa8570bac33683009da740cc76954298cc215b44e34b0d94ea0d54586532996464ca458f532f81624cba5d8cbb1110d508e03b8021282931de78a8c76a83f3adc6f285371d714c06856834897630d4c45648298cd219b43358bb0878720a498083c32846507a980c50508ba4c040b084f7284f10c4a08542588762c725a8cb6d0a162d42414c8290786508ea0592a496170d545364a73961629caa04c4d927ff053c9ff53198aca18142f152a594e20d54584479b8a761e6c26e482987861414a0f845d26020584243848d0a1212ec08a93af092e50244e38661254a20a42e2931890532ca45958b2d10522c9aa10c505275d507e1e19363283b2c9c5918b29165a2c74a038b20a837285c1aa8a0294ff29fc1aa8b16a833271c0c88195003a0794049487f90fe0d2c0d98190a82f0aac8bfc0dd05c13cde59485cd143120a63038f3687870d4c1e183d307a220a422d867f2812505c8bf807724260ddca0a5417a81622b2a0ac34b069a01e485653ff8a124ffaa09c07700f20d32a06c0dd23a9484e05380b103ea3f428bfd0ad006a05744e34e999bae3a5c29b8e98a15b0bcc17a80349c7701dc8564a9580e645fa43ecdd71d3238ec0d08eb2878720a41e1852526010f0e1e18505105244e443e9213275e14ac1fe844728160d4c54a540b8cfe43ca54ac339152950161a5865d21e54fde06080af05c1484e282845b090e133428288292272116c246811310fa0f0c9fb93ff067219fc2238353280a2a561ac89c515322a549098aa0a80b3bcc1fe93bb09714ffe77d8beca7ef141422d848d022a044c414887d00ee056409b867f0972502402d803507760d0c359538f86ee0e8254dc377266d21fe0c8819501b607d243ec50527fe4e8c22d8499090d14a6155826a878720a428283c308ba4c040b0852909ee0fec01989c70cba43cc54d43c38a0a20a422d867f090e1234a048113022a4fdc295849507fa0d6443e887f271e0f0c01a53f7905219fc9fb53ff85da0e14340930306614fde5f68a9a9ea304447a881d897db0ddc3594829a80a4ffc22e850502c213dc98084312822123408a8487092e50244e38661254a0bb425d93af0a124fdca068bed06b2502c5788a8f0876181c414540d938e19849528669281a0d645538ab31073181c21d8838a81b1a3c3fe83590f6e2afca00853aa54b17fc95253f78a0a4ffc980845d02c213dc2189411275e50349fb541187660fea9fbc509090e12ec56f866927ee1a3c3f983591d822b74a07c6071b9d50369ff930108ba14140b084f7086217a41fd540b86b22b0aa04c2f30ada1992a03c3eb0c952b7e1ac8adea7ff4ffca02c359156d500e21d8c16a80310ec61753ffa07e4d8c57393fb06b22a9c1f5864b15651e862b286130f4246ca9fec4c312a94fee1ac8aaa907320e46e753eb83ca0e8a9f2c60d1e0d4e3e282865f0ada15ac9c7848ca783467c7d053af88b6133424353a58c1a171c31853638a0a44e2997c0bd03823c3a98cc2210b1d4afe285864b226e2b9281fc35915593d2e103822095370d641a98a9a97e30bb41c2834a97df0bb41c2834897d70f042c54a0189fe28049374be3806a0bcc95f4bb587660ffa5b2c50b26fd270e22d89c295cf0d645584a9f8cd219b45da4027a7ca0ff4214936317b2180401382110d46141499749c586a62a7a013c0270422271477983ff077e270a4e2c21108ba009c51189c3899a4e924cdc2ad0c85009e108807b27ca009c4cd850127c215741fe83ff018202fc0198031003e0efc1d989c52632)) (q (ReplayFast.packedGroup 6 0x1a1c9b354738ad217d47dc858c95a73ea4569546985de51a2a38c04d207551be1868664a8db02fc1f34e6f893e374e24986649a9738246a58dd31cde5154860546ba66e39eaa2ac24f28a93ae675d8e9b0d4e3ae2a34c2f10069519e2168448a8cb4ba44a684c31809518e1a98b2ca8630cfc4898e31048e381a73dd431181939b67438e831c6239b473d8e911b520a9c2d081a51f25517e62e945e962b112432249fb93f62c52489ca6b14ae298c52d8a291226042c33586c89cbb39741248e34945f1a1c23382f10cc928b6516850b145d4ede282845f006a044c2444c5d98724edc62e5461a8b20d4c994545fa8be1a4461c545f8fea1e3460d8fa9181d51768c08ce2a8b748843438663065151665e38bbb097a2efaa2bc13b1b2151566fc8e1ca8a7014408d5451826a44b2a1cc74b101950a607a80f70cc950762e9920ca833094c1268e1ca7f30cfc19453ef89fe13c29f6c50b18314f9e07d84b498ff29741148c7ea7cb022c0c9465788d613ca2cec59d0cad4f2e2b491058bfa44129a5d40317e9373e1a98bbc92934d2c6e744dd829e0d0c26e8509279524ce4a48932a7a70614351507386e641ca9c6c5fd22454df62fe90aaa6e3181c783536d85560b82578caf115314d061ac8b28a66f2aa42608918a65f30242608954a6370d6444353038d0616ea97fc4b5210a12ba96bc35910f54afe0b084f6a57b09d48c052a5815a02ac1c752a386b2283a580c3531601489e1c2909294ff29fc55052118c0e467c9134e3b8032046c71d41e78a42079c849520786a62d2a8f7c3772125474628d911083cf140c26792090ab6079c8cb51a38eea1e02508c35914212a6e0f48a9a870f0e1c35851958a0a12228aec35912312f6e34186650ae24af249fcbcf17b64ecc49f514d82c20d2a795c50b1e5528161a983591409266622a87f50fe61e74760899909b544de3478f2b8fe61ff476087b71e5614f41af81c5266d445614d80d91e85284e1ac8a12a1eb2b441ac8b4a8f9f0bac33887cea1a7148c1fd84f6a07f11942b893809fd7142c9b8878a9edf3e9421e4b7388aa2dca7a5c75d0db53cce29586ae9b130a5c9514b738cda44525b7d3eb01852dae12a85e696d3481c3ef4b6185da4c0c97d4b5fa7de2d325aec07b1fd52d1619a8d7c9677053c0c846ada2ba1ab2579c35915e52c5e09d8d8894ff0d4c53f4aa195422c5a59bd36f0c0a2d9a58cd1d1138d2a861ac8aa0961f15943398605160b08a42d243038e8e0c0a57fcae315e9102e1f5840a95eb4fe45844af186a629da576c4bf12312b8e1a98f6e938b271458a487f82c221fa53ed3ed161d28064e28a7c8ceb19d48ca4839896612d4219852e8d9b162c206c05304410f0e20683c314021b340b0942909fe19e423185230cca13dc17a88388bbb02fc224440d8bba10343668ac325492b862b392fe95bf11949e24a738c661f8453987de8c9710c41fe45dd8c96177256ec2bf0c652b1e1e28de0957f11943324abd8c0e4f02544cf4f0ed129ce3e58ec10f41192e206864b0bae5072494cb2f167e2d141f5937c8c9710341e18b23163a2c845968b270a160fac3259137165229cc592440d878650fc206879b82c213fc500879b138e506400e802f02351e6e27f816112511036206943f151240fc1e18abf157a19d4869940506ee2fb425d814f0a1214ac2a0835915562b1c565853b0f361ecc1f5879d23462b32565c43b15652b1e03b815922712af61ac8ab1157e0f0c2068a89207e0d6455e8ad1158e142c1f5864b226e2b3c5398aca957b0d649fd83eb08aa2adc9b6879f0f1e0d6433c869b097611d4085891894e717fc33b938514e64f5a544c6cd287e4e3481f83c30b8a175c2e98a8902c250145008509157e0d6455e8ab308762adc3038f070cde2aba55ed40115de2bac5458abd15c52afe1ac8aa69513175c2e985c5271a0f0c1ac8a89157e2b0e1bb8f16957f171455f8ac315560fac3258ab695872bcc56b83eb257d2afea008aef15aa2bac5458ae30a162af633893e495132ae455f8a8915822aec5048abd08aa0bac2b2860524212a3e21d8c0a9503513453cc04d032929ce02991271e95289e79983d494170c3c1a449298cc60bd427b843110730fec00f811b289920461a7914d0695203e3d787de8d9b17740b0840d0d9a2a04407940527a5203e2ee81610786510c20686cd16de2d7c59d843b16d62a045b98a010c0e14244089389160a2b6c40786c70c6a0afc5134811881a2c64366c5dd02c213fc96b8811078617740b09443081a13fc500850910724e2449484bd141629cc3668b3d160e10ec33687b48d9b19a4366940e94e74e2459b8a9f15b9282e0b0942909fe2dc433486cd16d23cac9a0835f14162d8a494c509165e2d145a58b470c0e19a421d8f070b9a287241cc5090d4620e40e293e714fa29cc53f843b23de503a41cd32f0326489403a80ad015e3c3c83b931b204920461e1840d168224a42ee816110725014408880d0fee10349c4846115fd20e62068a7890230f0c2ee9443081a2d745ad8a0128722d82206c3c30bba510c0b084ff287e4e24a028a010a1220e456f835915da2b0c57a8af1151e10ec56d880b10221dec3db853f038a064c231807d09ee0fa42064adb8c0e19c43544a0b869a0d2c78486630cba170c51184f690730f0c2ee8161287e) (q (ReplayFast.packedGroup 6 0x5a40bf8347068a0cbc8618d471d42336c75994589c03519c3204cdb9c02336c79c91809f6b0d4c5a44f39848e389a78ac56d18a1084632582109d6b00d40ae94149d670d845314ea19c0e51741238e309d3317742974abf8d0e2afa70ace15048e392274bcb411f522d32746c3530f91393e28d914e9c8f17fc8914e178d064d9a6fbc07700f20d3a628c5ff18a1316e03d8c5a99b314bc95c8cd783820d2a667cccf1c9e33641398dfc999f333c137827519ad333e66782711bed384ea348de29c1b0fec2b592228caf057c32b4de388c648ba6d4d02509e91b3606086cc9acb0aac2f8487d90fa44e2585c3531615177605585dc99d70d7c3a7487d90fa140c1e184ff19d63a3488e4d4b8ad21634a398d1f80a6162a67ed437097a30742e58a4090fb056427f8503078621f491082ab05ba02bc7dc801f16bf0fe488e487d8ad217fc2c8911d0be20ecc15583f90d9b02bc16e41598bfe448c2ff90ab02b1138e022905a82b317fc0ac86a28607198410286cc82b321f40ac817f09fe085441385ff0c4e4e246a58b5f04da4f2c16b93e30c860e7c2e285d106be3cf467e8c5d265239ec974932f0e9e138c1818613027a258267ec4d11ce2134467e89139c623964124891299fb3ce46d48e3119c639647418807018e092403781a7054e107c7a04b5f82b205fc43e8eff03be079427f83c30442488400c801716be099c0618ceb8bfe4f5488e4b5fa71213441cd834b0cc6197417a813710712c566718e871cee10245ff49a1815a030458a4829805e439a0acc1590e8b0b5c68783a306e20cea271ca6305d60be43a287ff09c63e820acc829078615a427f887d104e17fc0b48fd124423ee4101801700a6013c2c5818f0b8a053c1a2834707420e8c0ac833b05b618fc8d483e9085e4ae44d08c390d221fd43ce8cfd1835268626889a118464fb46b28eb519d63a846f181452121268679287f50f3a26845af8d1f09bd268679287f71342379e6778aaa99fb43c487a4cef86b22c8243ec5ff10fa1a8a62dc3b3006921f641385ff1cbe13fc43e817f03be0f0c9c485690b223c0409b84d1223a12dc2f483f9086212c262ac3ff0ad60ecc2c8487d8bfe209c72f887d07420e9416d85ff078615a4910859104d20d148d4818f0bd201444fa4c51803a00cc4fa487d89fe17fc4138e5f27ae0e440b483c30ad216442c683c50b8a48848ee833b27120dc40a78183074618fc88e83e90bd24ae41ea803710520cec268945f05da21f462a8c77063219942298c510fea3e8462d4c518f1a1e7423984df18a131de6b98d19027e33f262ac2ed1aca35cc18c866508a631dc62a8f15181931565aa810b18a931de7d087f50fee1e344d08473180521f663b887d19de06b40cf8de299df33bc3538ceb1c26378c7238eb31d6933be70b8de71c964e6c677487d99ca383474b80cd10f931de74c8c771c26378c7238247217d31de28786a71c2e379c72582471f69316e63b8c5a9d670334759539b81923aca98dc0090f7148862b491e58bfe17c2746c5e907f1397e16b82929ae704ec0a28d72904f209c2ff86a303163a3468783a5281a397a746c8270bfe1a8c0c28d4ba7120cea5a7c33b1a1d20a6994835928d50c0e62e88291f42298c3f982eb060528b62ef825894430efc1fc4827a6c617fc8919461145a397c51088270bfe40b2510c08d011617fc891858b0b2619842b5856d04fe0a0c1a7815d1a95209e5168e5f011617fc89188270892519c82a842909a206140c69311067e37447418d491b523a3426b8145129d209e5168e5f279617fc891938514421644330856b0ada13440468075104e233401a815d069e09ec8ee833f1bf22922413c08d224601d419f8e771d0e2d3c6e888271a9200d40a28b5112b6252c4a8894d129e100c9cd4a218b8a28b472f93cb0bfe448c9c284d114412d3e0c686a28f931d3c4038509004e4c445a787c89443288419f8dd11a920514860c93d1dcb0d4c4924a21850609fc0c08a21069e1a44176833725e239c672c8e3104922922510c7f31d821fd439f828304fe08540828181069e0d3417482ed06be0be419b92f11442399e72c82491c61397e2ff9123078615a42c8804b04424f4c77f4e5b856a08f243dd31b10f5395e21983e69bab12ec2584d4b9dca11243234b85a14a191a5a8c4ff16a12d6e233810296a311ac0af90d309fe4fbc27983fb02be3b923e4c7c916b5056e0ad84f2969f2d442858613169d28b62ff90ab1459296e6fc8862945b17fc891913f145a4f5c52d827f223a0f0a52dc5d10bfe4f5c89f912320be296c1e14a63970a2e2425e8b90945b17fc8918a2d078644fc88e4a6189a24882516c04d07aa17fc516856b0b1a296e141864294af2914a1d8a3a945b01341ea93cb011617fc89181690b8a161c72b90550c7e1124a3384ff031a062c0c2828d017e0cfc1da83b114c647746fc82e90cba0bb41a08a5b14ae350c25d84b9024237546a58a2d0d4e396c7338e270b42298272dc66923ca3c926a5cd4b1cb5375672f8e712182375272bc04d07aa0ed41d88f01224619148da86a3030a0d3c32e82ed14d7134497f4a63a02e1a1c4084a5b8cba12ba52bca6b14c6295c52d8e5714cd515ea2b8d50a8fb1a14a348664a8f70d4c50c547980760192a3bc3b124a951560768f629bf351546fc8deaa8eb) (ReplayFast.packedGroup 6 0x4d464148116a693092481c5343848208f418b8f2ea64700bc08b52e98072020296bc0ef02514b0607781529cd710c473552bf88624932958c19d027e0d9294ec051022d3f4e7e982c69eb70a6c7ad524f8b5a19928ffd24f0d4545361278062a26f0394225511580720192876c42928214166038829704de3d0a7ccc1fb04611d963b286e49e5b180c2c54f2b93be275428589d29cfb035c82c4e458ace174c2c64dc784120ac411d4d89a1da0f6c00680131e8d35b622d84b28fcb18349a485c905861f926aec72123ae16426a9c427083614ea2e0c5fb0b8133ae300828c933313cc27b8431076641cca0a491d856e18da31ec0d10c7a019a489c415087d23ae266869a91c7197c27984f70782510246ec67f0d5e149446dc43107f1235e331865d09652336466891d097a246a466c4c309822b2245cc51502a61c243d348b18e9e4f041af91fe915b4f542f748a7883206b488a44f187ee13c244fc4670969226e3038fa10e9e252487a87f50ff606b43e587c30d8e362244ac60719d60e8c15b93c09123014c62d488d80ae505407c8034910716842cc8e7c8d8b19c43628f1e90ff3f7c21584ae909f099c12f83c2908f3cbc11f48418b663b3a41ec03b01da05ac06781531226019241dc1ab253520be211906e9047105c837481780f20ac40614815883a0eb41ec4813880e423a3b1c535034240d2382c0f9263d1bd601d86f48ccf06ac09745c781be10a4048801f07f117062b485f08b3b13f4960450d81a2019a24bc7630795053615283688247053409188ad06a61a240918687092e19fc44f4497910622f405c80b701521a941b0838f03ea208c19c81d51b8d114627f887e86d71d541b543678b424d0a1b2c0cf03ae08ae7cc80648247048c0a6c6791199048e34188c3024619e4343867f110e196c45e88cf029a199c01180170456123424384bb092e1a3c08b91111e5622e2115c5052659053633f8687114222f433c80bb0152112496b88b1119e20541c8805904da053446485c70c1a10ec3a793c1129239141b38365049203442868f42829b005c30180a902b20b5c32480910b0e397a091c6790cce22f402b8023002e048c8c98509029a226c44684bd1046046c63b81c508a1053609188bd029a08ac8c985090cfe1a1c33c8667105e210425e913688a312f4228422b917a053409191930a12199c02b8023002e130c08d868f1ada31da0a6c0bb0cfe02dc09191930a5e1a1c33c865d117a02a402b88d7107620f408584bf18ee35248cb914d03dd048e33f86830d0e19e433384970246238c44d88a705d622f447588d700b601640118017107a046c0a688dd222217020a6c10b0a16502422a8d3d1aba16743c54123892e12ec33f86830d0e199c32e88bd102e220c446889f112a1a3c3fa87fd0f1a1c143db81232222224428589988247008c00b811b104622f44468813016e02a402c81ef109e211c23a93531e5a073c22b850d0a860534686803f01a608b41158122902f199c25d88bd0d1e19e433f8687102e354c45c87f50f1a3cac46d94091081354e24b9110902f0d6c0118017023a02dc05481ef102e0cec6a95297a33a1a328bbd17700cd49fe1769100a45f180416b8642a443159c02d8059278547fe15b839ea2d7180c93f8590a297441413293f29b131834335921d0aca178c9d293c1083e16940ff8d88a1eb1734a174d8981b23622878c041252d400620b9000a1cf0a748b550d7834a4c8a868c13925393a8633c8ea0819713fc95f40438196010a727c4fb1c9d195e27f86568423180c10850bf89fa452a1dfc3bf25613d5e1548f56a0ef01cc8ff505b833e435a42bc24710ad2b8633b8ae09f0b16847c2925ca0731c9436a8063000a08c2812c13f20023ba43f58011000643426dec06f1b793ce689183c29d670b5416780c29d43133c34d4b7d9e02514a580cb0116f93a4691a92150ba241c43214e8d80a20f521bfc37f06fa030a604d3971811363e6a4813b1b1d39de2858f1e9ce3022c9a84e6d809a3946028818e9c0301dc03d84f69bab04cc25a8e570965338e099832c99b751a4a3a4b1580ee01e405880b320ee508a528c56b07a2162a387c0cb0e1d26162c9858d0ad60f5249fc8c1098620b2489c7090da121f60f490d4904f10a422447c98d0a16fa108c56d043a16320acd36310fa17fc0ac93d7043e17449c2912707aa0ec48b986431e7616f20acc1592271065e0cb819301e6462a0acc50309a2056427f833f10fa09b441385ff02d24f2c10889850f920a3c32191dd0b8a244c49f8e7b1ce1244e2688c5d122524fe268833f1f421fd43c694611d06338c7338e77080e517450d8a4f14a2502452647c990fa1f249e584ff0422056428184d1067e09b4413816904f2475ca308e511d0638c46718e91053e07fc2ef90388f93261443e93cb0a06134427f8159067e09b441385ff05220a4c2c9859123ba171431f86611cda1f2473d8b148f931f241af834b0306336a3e4c66909fe140c40387c91d1a24fc2858bbc930b21f49e5850309a2056441385ff1baa087c2c383d5224e190c1d882d905a209e470089849bab3c04a2984ff0422140c19f826d05220a4c8ee825f1cda47742818cdb031e4ad42ee8dd49cdb134462e94309bab477428184d119b6063c95a9251036606c40da8ecf1baa39b266dc50309a2))))) (q (q (q (ReplayFast.packedGroup 6 0xf6c7c38783088214c4a2092b90062324c0d281a3194232441908136a0db0e9ca2050239f0a32bc14e862d082e4afca2084ed0bb6324c2c381a50346325c6508c91204632642d082450c3e41b41185023853a105c1908fe782aa327a7e8c24f192d3e167c28fd104a6439a7e8c2531f0a0a7431680d925293e162cb84170e723c867c383de82ab3e1464a902b006203a407d80f91e42324c64e81a7034a32b46508ef90732465c65280af0c9e4a94658862d0d4a148429281f102d20fe465388150ed21dbc7c387090f561e0c0aa862107d63f8a7c2c19b2186324a02ec4250b4207fc03882a71f0a0f6c12487690ede3e1c64e8f4d1f360bec02e8f211f190176067805d192a4a1c074902a9e43430c649819b034a325465080e1232d1f5e154841b07ce12a424e8595195a32ac35381ad0c4646dc3cc87d69cf716841d4842507c1397614194709bc3180c6f04d0581861abc216864491ff519473d48fb91f623fc25e8906997b32f46824d79893612443324cf18942129c7974cb7828605240a58cf0996732cc139826f196d32ce65982711af129d644c8968932704d44c5c6870965246e48d8a751326042c4c54a75820e042453a491b923623c4086891482b713fc0ad4d57a342355a6afce5d1abe101c6544e5d8812100c653491381a63f9c4894e3b827e04b2628c20d18a1382e20b92c69bff109c3dc4de9809204726d4c4031226177c3c0877507e1367e028811c9227100c4894d998d4e300268cc2a7049a1b9a684c0d308823f740324d079f4a10fa680d1dd23ae0a42664c4271ed932fe151917c93d33ddc70f88ed80220f62475c8eb1c16091c71a48eb849a09446f548e99c5e36e47198d7b1c56106481248e1869e06e41a448d9920227a408589ac915f506472e4899a6e64f6c4da489784a209346d644d988aa3c8426c48938ade4f0a445c52f1a12030a43bcde91bfd216ea2985692851213633c88ea90932f041a98b24907f17e4320482589c24afa40fc45b2701192605980a700ea01e4172828e867310ec2a14021804220fc40f86491fa2192441f8021109a20c44248819067222148f5835d10ed0ce668c88250d120e440e68d1120ea0ce2426c83f0c9200a400c94a3022e224c424888b112e0fac03d807500ee33244268d9f02ea32fa426c07b00ea01dc6648d06907f20fc1ad884c907f3f44324c649119600842e68864903f22642e6885a8c9302c4053864903ea07bc8f58df707861984a5346498b8a17fc40f941307363b5c324481f8162029c72381ec804302c40538029103e340401088e1115e237c41888e9107e07bc27f8e3a907f20fc41888d9097e01d403b8d19031e23b40e788549a3320c40148019023523b603a8077031e3464084885491d301ec03b8491092a13e2457c021115e00846cc88551a0223848118fd123d623a4a09839b06ee36a447688e7280e2352811c02111020d6444e4da980ea01e48114d9980423664a5188e69b33008441f8d0111c2073c05880a702d207bc6cc83eb11a936660b4807b00ea00a400c80771b3e045c6644d09816a02c403d80771b51008640f802d0052006401592550cee171434e802120ea0cd2422d2030441008601680b30042006401580770b8a20dc906823b282a0e641cb8fd1240608846f4885b06b62112680c5c51d4222bc8f894a891cb197433085b8903f239483a881e998347e46804875998236640b78d0a903f21d440f833490eb02c4059881f00f201dc2e28d7d071e1a7432e8350903f008405880b5014e02cc2e28837241601d4014801900f200ac03b941306ee0d3c32e866125ce1a74a53839707323f4408b9203044237a4437887510da216c40f88450c26041c6844de9849a094c1288de891cb02d405980b10042029c03c80770b8a528ca5488af23e20f0c83a834f23d6482c97388e4a95321541ad889c998705bc66148af913a0d4c45748e591ca23a2973c65d25cd41d603c807720e9529e03d80790bed52960b681d8a1eb181c87a54a380f201ec82f4d4d8c060f4c6a6527b84ca49ec14894a181ba0242a4fc3470cc952760b4948ea9371d9c3cb549982c24e225b7ceb316dd40468088814a92f037ca4ac4290895524e0f4855aa92309948b2444d8a6211323afc7670ebd523e0668815080a21a2a46c1a92535522e0698fcea913080c4484c5798ae130c4b049ef897a13044b649b393de042c4d9544fa89e2caaa43c685066152162fe856f0be12c163398b04a8b3175c2ff931528b2190aa41c255136d474e8e9826aa9030c7409b547f8c060a4aa39c6030b192b86570936499b7336c01a4e918ba217fc7488640a8bf19fc29686b299af06ec66b4e2388c628824e1c509138537fe7118249048e37fa711cdf3049e388a0edc53703b551760688297014951669b290711e2d3d46075819d1ea150c627d850302cd495e1d583f124ae0f2aa17c04b2075508e0288ef0a823480428084cb090f0144243540d8c0e178a9f6c66d23ed36762b791e4997b4fb46ce8cbca7df141424653ed82ea32f265dc17502d632ea9f1c2a504654c4e2129312a7af031c03353d386fe1aca9d2c55901c6156a9cdcc991a0605b46864cbd998a05ac65e5397875207fc2128f849b3b05bc6ce5297a52e18da463c5df118d482e90580c2a29b00f48a6536784a601aa9a9c03d00c9) (ReplayFast.packedGroup 6 0x4fc648849d194a033c0cc81bd19420aa40db8c9300de1b0a030d027046632bc05e81b1035e06cc6488c931942018464f8c99100603440698c9d24ca32a2119d0d7192a06c48cd8233193d435e0a58c9f046632aa813c4271eda32b40df919a84673db42e280bd046632640308c91062a08ec120820d093a4f3a7b6c425084e329424a8cac8467166412682a7033208cc64881b1192a033c68c4233854e066409f8c95035e06d40d98c93195a328403782fd04663dd4392872901a21d543ac8f579eae3272030c13f192a06cc65081b5195a1a9c64f812123363db435a806114953db60d98ca1055206d465686a7084e06bc649806f033202f405286f10eaa1d647b686230b2a09048ee82fb21ae326a7b6c0bf015602f43138edd193a18b48138ca899930bec05e823b1b8e080464d8c9700e20a8c66482fb1b8e326c1518071017a08ec1008c970482026c7b68caf084a16cc65254fb813632bc0678ca1033202f4a7d82fb25fa371c1208c97193616cc6528cb1084a5406a6586d326a553ee04d8caf019e328405e8cb1055253ec65285b3047a477464d8cf100e232b42139168a9f7066415484251c3e45a4038931b801a326c1f0859523b9476e04d8caf019e02f492991cd194a16546588425106a40862c38ca28137026c6584fcb8d9e1be471d48739f96324a0e1c75721b5026e0678ca1033202f404d81c3192606ec65686a710e6327431582532042202417d873925fa1b4c8a68c9690e7033c0e18c93037632b4213809b1942066405e80b7016221cc1288c97193e080497e94fb23ae0bec18b830b194a16d4332810122ea328c7e791db26361b3a439ccad084e21cc17d8f3b192e3db4a7fcdc700e2326a439cca1195a1a9c21380cf03323dfc3ab87ab1eae165435a91d710e63db464b5021819e0e4c129902106d953ee0678199084653cc3b5547584f20b820e1c09b033201bc0e18ca50b2e109435f86eb04a2080464b41c3838a04840a781c319e203bc04d80bd0dd6106c2108ca9194e51d4a7d54fd8c560b32a3ac3b9033202f405b802125fa0bec8ed8ca300a63b4462d94690b6a51d2375c0ef00de066405e86ea813702fc05580bd016e026c15182a9053a326c6508c9d041248a40de81b9192a3244649813f22fa53ee64b803d04a23fcca7cc2fb047545f61c18f3aa0c3016c01080c322f60a5415a82af1936326464e81ff0fae08c4394875920c2177c8be8ca6a9ef0a9c1268413086610ac2178623195a32a465380d321ce143c22054f581a63fa2664c1b3038232546648caca8cb53cc65094f128ca326aa79c2a9196153c61518cb0a9df371c64d54ed886232b2a75c2ad23ae0904a648c968e5b038439654e9882a537e1d583f0a50f0f9c1d88ca28faf166465847b1996218b420d80d90b2a0a5406087d7192206a48fd8c990562326c8e787ab0c3e188c2ef86a7194e32b43d884b6a3f706a417e885f1f1a3e5c391800f0469217e004800b10bd466615a92c719311f5e1f187d68f630f8c12a8245196216540388295015a12a428d84ed1922324c0d187b1193a519ca208ca90bb618b406c91fa8f630a5415682af193232840ff82fd046a1bfc922424b8c5a1ec2122ccb1018202b420d8425084e10846548ca5195a329c1f18a230ade36748cc851b089d02e664881ab195a068c64980a10b2a07fc65594e919420abc64e8cb10d06030405c80b3096a0f8ca6f9287194e177c1228c97040e00d407f8ee7049632baa74c29503520bf411a87251dd246e2a6fc2550b813e662ca829500a6325c8cd80d326a61b3c7b294df19360ac464c82471f31537e64b859504aa537c64c82ad193a539e145826f049e281aa72c6ef0eae0bec86d54e3833a067ca70cc9106423282a6fc1fd053e091c11854dd81ca32a420b841929a63292a6dc417083232946788caca9b304fca6bc1371921464614b9190a19306ac0d381a11922324c8648c94a9ab16541ef54d3895232b276cc4191db1534664f8f69192d533e0078230a99b067c14d87b8a99701c41508f8ca993091ca63cc9f062a32628bad01722e9531602c914d00c6325c01b8201007e00d480b8ca2a98706a4a60cc9f062a3242a5fcf87102952f664e824f01b20a7431691dd059209bc64d54bb807a52baa5cc2090402180c14854b7872e327aa5acedd193d52ce0d992b4a9630e7464f54af81a6019aa56c0d90c5e11023ead2c71932080406c87d51f0e1eac21294a90b2a47748e68c9b056a473c65081a9192208fca55c315193d52a621283dea94f4bf464b473385460964399861ea8cb371ca0cc30f193d470e03891c2a7b7126464853738b4210947c3872325cf0f6c009925ca58f0364153929584924c4a122c24504de1f62125c4330496495406c80d5195232542a78fcc849718ac2cc824b05324a5464981a320d94a561a28c9b1f061ca43ac861f0bb6177c653928789da3bca92ac62b0b32092c8f5920d80e201bc8fccc9b068a324a8f5c2991e8e1bbc7a081f903fe1eac1368c9b0c3e0d142ed8341138d34662cc8f531a3145f6217805b0c561664125829922f6326c7c187290eb2187c2ed8a229ea700040058f52a1cf01cc20a86e6a0db12a464847279922466c3935023882e41b43ea8f8707b60e9c00983a92046328a836c199053a18b406c84170c3e188c2ed86a520da)) (q (ReplayFast.packedGroup 6 0x3d5e1eb80e500c232642de8f57048e327c64b91af073a0a1476b81f49eaf0f5c2de863f1932165464f8edd235e0aac136948519361f649cb85df194643b465348ed91da06b40d08ca1192a52dc7ab4f67a032327a7abc2af00c24ad2476c0d3084a0a8c03880a50f721bc477486cf0ee23d5c7b385a11932475c97a8c9705f600f403394eb192223b43334f6780e20a8c21280d3204e1bc27abc0d30de21dc4a6a4e1f855a0b8413682e50862200c6538fef0ed23e4470f8c9b0546177c12d4e1f8862329c7f787710db2034c13c8dc7192e00f41b88067194253241548c9103523e4a0fccc9b03f228b61518a2c900716548de8c99055a0b843018d00844f477464c41319c3e0f6205bc2fd258a4f8a04dcf4d247901860988ca900c210646568803194a10546538527096d01861138c95026232a4069809b1932018403780010012324c0db81b91922328409f92dd217901860988ca901a602dc04d8c9903320184657824d1ece1b9a030ccb1026232a406980b7013632640cc8061054e3e3437386d3048e3f3c116d021192d089e0988ca901a6026c64c8199036206bc0d98c91192645e4650806f054a0bf486b8f72816f16544018ca5026232a40cc80bf016e0f9c8a383a70762329c6518073234200fc24b8f8c816f026c64c82a5045a089c65094fd1eae02da401c09b1932200c64881bd19420a940cc81b7192601bc0988ca90362325406b84171f1a3e1c81c91bd8b4232c281cd26307b6091c12683a9192e40846574803826232a44018c951fab105c06b9024900704c46548417013632640d781b31926328406988028c333de438b8e7d06ae0772098c619194206cc0de81b9192a32448bc81311f573ba43f54131826232bc30c8ca1038232b4a7e81b9036632540678cc9192601bc04d8c9903321b547ea8c97014a026c64c80bd053e0a647d54619826232bc04d8c99033202fc05580bd054a186464881b7037e06c46498cad192a01bc06790d72072327431f91bd23b61c4c22681dca3b7066466487b8a37b0e447eb5039a1ae186464881b1192a033c0db8c9300de06fc656809b1932066405f80ab04920e4c81c81dd0a62113c04d8c99054a06643138809196237fc39a5039a1ae186464881b1192a033c0db8c9300de06fc656809b19320a940cc87130e321ee481c84230b2a476c6524619a1ae026c64c82fd033204b404d8c9905fa0a940988caf033202f43808ee90eae3d348de82470492325c64e8c9f1f8e18fc7eb8edd04f20e4464a8c9b06da033c03881ff0c3232c28dec09b19320bf40988caf033202f442992c31e8a034464b8fab99363274119c2791f8d04c604d8c99049a08cc0678c95036206bc0d98c911926328417e90d702623eac77480050daa01a2119d321013632641268199046632942cd8d891ecf0a9465094fd1eae3d9a119c09b193209349718cad264206649e78ca700e6536c11994fd194246f439195032a0b12746485503854a0bf4117800f1f2d53f60d981bd192a04fc64854dba79e329c039932129b553ee8568664a9b7026c64c824d25c632b403586cf0da61be48de8f6719414f3e2e29147077202fc05585dd0896288c90087bb0ade488a990c09b193209349908cb0a5c7026c64c8199037e07040da8c9125c63282990c09d0146026c64c8199084e3db465681bf03821c9c65052e3a5c632528edc41f22fb451c6534f67833206f40dc91db192121ce14e94fc8dd703448a64131836206bc6488f67192502de0d981bd037232544398c908137435c05b86eb0362325406781bf195a06f4650809b0332018c36981311b8e326ca658cc9884e32c2098d4ab0dd502de37580bd016e02c401e803f192e328c100823d04761a1418f813122e91bae04d8c91196245f40308cc90dd54996a0c8ca0a37316cc11e517d9962324404d819900c21bac067917d195646e47abcee90daa01aa375cc95036632840da8cad035e324c05e9265047a08ec2ca82fb19623d9c21382a90e021bac3ab87ab01a23d5a932cc95036606bc105820906a145f68be8cb0a3b745e4094517d827e033c04d81991eda33249328001000600f47b98c97053a476c8be8c9ca4cb04fc04d8cc9019e0664932806300124762932c061013606640678cc91fe63dac64982a90372328204dc09b21af018465845d5884a32c204dc199017a026c65785d5239a08f48ee8241192e326c17d824f299232c403882a3193a324464f9265061e3f5ca7d8ca9192a536c06981af22f23dca2eac09b195e066405580bd0b2a16cc2d88cb1194a10942ea8c91037a06dc0df81b11942324c6568c9505521a9c03780cf106a1ba43778ca31f221eac311862721ae08ec6e381f919364c8413682bf05c2327286bc0b7016208dca64831f026245d464b45d5813632bc65885b3194a109486b809b195e02ac05e823b0402325c1278c9d193e499417285d5066d499664f824f193a0e741cb94fb1929435e652859503320bec86b50278ee20f7a04dc0bd204e09446568c97193e4bf418a830f05f63244650809b192a06bc6498f670e021d5c7f28cb0a1af0f7c775812ca04f06fc0e081b51922026c64a46c3905e14643cc876c80c30184119ccab2336052c0d88c9480c308cc0308c94846708cc65780bd027e324464f86c319320c54120823b0b62124c79746c3a04e) (q (ReplayFast.packedGroup 6 0x1bb4656849501fa535409587011dd2466c7a686d50c2e0fb464c46ed81a600c41f3859508ce03f464894d501d206ac20c8f9700de217c6498c9901fe16d230bc0d11f9e4d9c6518841195d10060308257055a0dba1f6c2490a1a0014117412b81fa32440748495233604aa1a8c24d1ea63dd212bc0fd192203a40188257055a0abc1558c991942326c1f3859524760af637f923c84af03f464894d501d2008c0148061018603140708c95027e06740938f731dd2000436a806482bf01c407e8c9129aa03a401480610352057c64e825719320ab415e8ffb01c2325409f83511ee60dbe9618cb086a30ab401794f8857b057c64e825719320ab407e8c91035201c4a6a802f082610cc21780a50dde32b46538cb10eaa1eac2ef8fe50d4e0bec31285950485095e07e8c9105fa07fc0d4807129aa03a41f6872f0ea63e3412e836f0c2e32c20afc0fd192206a403894d501d20d446498257194e0af464c82fd07da1d4c7c6836906de436c20a841f07221a9464a8ca9195a41e40af8ecc857b0d44649810101fe03f464881a9005e16d415e80c1082610cc12191cf195a32c417d87571fc90af61a88c9301fe04042da902884af0d44649810101fe00c42178257193216d41f3425781fa32440d494d501d207fc17e83ed0e5e1d4c12b8369057a3d143928ee924750fb67bc812e86a303f464881a901d20d440ab84d320d232640ff83ed194e3bcc2ed84010dd90fb607480fd192206a41a8815729aa01c4269906919320bf40ff8f97248a0fb47cf51eb886610bc65684d7194d41a603894d501fa32440d48401239e1eac65890690b2a16cc25b8caf194e18ac2ef861ea0d303f464881a90b6f5354074802f1f2e0bec11f44019962108425b8ca686a303f464881a904aa01c4a6a80310e161c347bc80a508260d4412283e686a3104c07e8c9101d2008c0148061018632c420d864f0fd632520aac1f5192903f6658815501fa327407c82af055603ec1a840fd81fa03ec0178401193216dc65285b5026608fa2dbc4011932034401780fb01fa16dc64f80f919265354017831529ee08fa2dbc253195e327c18a823f0b62493a200c24901a216dc6568427080203e4649806f29aa3e347c386ef1e9a41a465285a125cd41a620080f9192601bca6a815501821b9e3738fe90b2a3be601f92868b6f3be421285b69df3034420080f9192601bca6a8f8d09524dcc65245b789523292200c155018203e464994d5004600a404c81a7033606946568c95194246c415a8cb1193a326412484a9262632920aac0f91926491c6528155034e534a0aac029004601840aa80c3080232543278cb10e5a3274316841b2a060314a7e8ca10b6e326407c8c9300de3be48f544019962536c2004ef9a48e32940aa803120d1100607c8c93033605549238ca5006241a42db8c9901f2324c03794d50052008c030815501860314052870d248e329477c8ca72a0603f407d80e90062470c64d815709a610042f684ad0cc9491e65895030052008c0308155018616dc64c94d5018a4c4a77cccb1084200a4011806102aa030c06280f9192601bc07d94d501d2541c6528ef9248e32b2a83ccb10b6e32642d095030052008c0308155018603142db8c9929aa1074931550382aa16dc64c80fd01f600c41268caf2a063b9c65255038052008c030815501860314a7e8ca10b6e326407c8c9300de53540748031196216841248425193a46c40728c951952066c64f80a50dde3e4c18883970e1a1eac65392a502ae1a9426986250bb610027abc311193d05567ab8154a48f069c052870d248d433e2188ca69eaf16dc64c80f9192603f40698ca9196210ac2168429194a32b427c8ca70b42135c06880cf193a32547ab8c128fbb093464f90cf195d055620994fd194253543ee8c9f062205523eec413015e53f465085b7193203e4649806f29aa02943778f8d0e1a3d343d58f871962540c2178429194a32a42d087dd002649741248c9d2a0e176c30f8627296e0b92a83c0e90062055c26983feaa0703e4649806f29aa104c2db8c99014a1c346588f8d1f0e03a46539247195a10cc2168ca5195216847f754fd81f20d7c07d834aa9b703ec07c8427084a32b477c8ca48b6f52aca6d45b58b6a16dc33254f7996210942ca806f1fce1afaa75c02f0479536e017823aa9ab532414a802f0476532465882a924c9532664c9485854e32c29f1c6af0cb217ba9edc50906220a549cb8c9d072e4abc9e7d36506794e5e14e8cb08d83027c0d6815506223282105ccf1195a082c1068d791956082401983e71962326c151807101a610bc65385f70bbe1446299841b183e3f8485d92d11866305422085110d814c860d08ed8a5c71664153824d04621ca43c4875929ed4b762ef8c9aa587106c212842119523294653807b0fdd3f2e0d4813f25863f2c962c0d300c94b0e0d480d30002000c0938f7923b732c48d7c41b05523e328bccc9b00e21b3c3dc8c9f21af32840d48c9102aa0c341a44233855608ca286c2490a1942f620b80d3106a04fc9ed503989a61452813c3a9084a16541ed87710db200fc80c8c95204e32647ab82491939409e01f83a9084a16541ed87710db23e1c25d9027193a0344127829d00ca325c8cd8f69062a32846e381552996326a813c03f2032325403082ad25b54066067814b00c9) (ReplayFast.packedGroup 6 0x34411391dd04923262376c5690b2116de01e829d01a24c4c0338c990d9e01643958061053a45bc9898c9b102e3262113d313044d16be09b8493093e51ba116c03f007a08b21f9c587192d0d8e17d863f06424dec15ecca107223f22159c02101a232740698ca900c202dc3f780cf192a031415990951f2a12c2159c0d1193a033c11ad4b1192902de0688c9d055a0aac6588c99193616641268f830e521dc405b91c5194902de0688c9d055a32641268cb10b320aac64d8f830e4a1d541578ca1016e04be04d8061026e12a417d8fe5195902de0678c9501a232740698ca900c2324464f839d016e3e548cd40b781a232741568c99055e32841268cb10b32026405b412b80c203140698ca90042034464e8cb10fde030c652842922da0eb4653410180c2016440b8c9b0dae1cec36787730042030c7fd82b5193a32c465080d104a618ac21090eb10e60d8c65f40fd8342470204dc031025632942d78c930136104c211841d01fa32b204dc09b196103f615e8ca681370404656809b046a16bc649812b194a03f46488023025e327480e8ca90566409464a42b38566026c0808cad004604bc64e80fd192216dc64c823529aa04ac65285a123f6328401491ad0736038421886cd05ca47141238ca70c4e1dbc64b87ab04f24b7430f42b381360404656812b194a16dc64c823529aa4c4a097c12b194a16dc64c85a1020232b404d823501fa3244a6a8023005209246c4819d192a3f7c9638ca8813716dc64c812b194a03f464894d507e6026c65885a123f6328415782b3193a326c12491991f0632a43948771238e39ec6538ecb1945026e06085b719320404656812b194a03f464880e90132034c0688ca9193a1bb4155812f1962326c38085a101350fce65886ff0b5e324c0808cad09da329c26985b7193204ac65280fd192253542d091fb07e632842ef82b319351bfe0608101195a03f464880e90132034c0688ca9193a1bb4155812f1962326c37d87750e0516de2db859501fa324437f82ad193a0344a6a82b1193601c415a8ca103523e347c3812b07be3292381c5af192604ac65284d309da201465345b78dfe0ab464e80d101fa324415a8ca103520ac464d80710b6d1bfe0958ca501fa3244074802f29d616541ef876d1dd208ec17d923b24c9199e21882bd89da0fe211ac0230052018406280d3018610b46544101805e0af464c8101056a53e415e8c9902020ad407e8c91035616bc64994d501d208d47cb807104ad08d6017823482030af464c802f0dfe04040688c9d055a08d611a85950479040665081010256329407480fd19221bfc33387030ee23de415e8c99035616bc64980ff29aa00bc7cb94cb001a326c1f082b10b2a44ac12141018256329407480fd19221bfc33387030ee23de415e8c99035653540808f9729964c6a080c5af192604040688c9d055a4d0c2ca82348dff0af464c82fb01fa04ac28485af19260404017927d047d0af607e8c91057a0bf43ee8ca0857b1bfc64e812b194a32c42d082bd01fa32440d594d501d208d442f8f968fbb1bfc64e812b194a32c42d082bd0a12018417d8c9f072e4f3c1c742bd81fa324407482ab055e326c65082fd057a199a37fc0d101fa32440d5812b194a53541248625a37a36222d7c029004603f40a78031003642b45ad42358256329407e8c9101d2008c0148061018a034c0618ca9085a10a46568801194d057e2158ca8825708d42ca812b01fa3244a6a80230052057c64c82fd194216bc04c81ab033a068c0928cad192a324c21983452362326c64e81ff049208c47b286cf00d516be07e8c910256057c64c8c9f05fa328437f82350b2a0beca6a80310036008c01480610fba16bc64e87ef072e32a41c780d30d4a19f48568ef3049a091c6578c970b5619946588101192601bc37787ab0c4a176c9644ef3806200a4011801b01fa324409582fd1942535411a85950dfe1f7403085af193a42b43f78ca901a6470c64d834516b516be06886ff01fa324409582fd194232c492a8caf046a16bc2d593688fbb0abc1598c9d1936034412491c282bf04ac17d802f1f46371c11d8c9d19360ad4068815f19411bfe07e87dd0dfe466c766cf6d19611f76209823502560bec07e8c91005200bc0308ecd015a1f746578253049a32747fd8c988fbb16cc64c8cb105fa092420d8ca1193a1f746544ecd80c208ec64c824906de327237fc6ff013a01aa37fc0e9014203f49498c908ddb03f46488023005201843764235806208d41f346eda0e203946508ffb05fa32622dac62d1961100601f8913247e329a12bc345193508d609582fb01fa3244a6a80e9005e03040578413086610bc2158243195a329c6548c99035601cc06982fd1942327c7bb9197027e3252095c0fd19225354074812b082610cc217842b195a329c65481ab00e6034c7cb412b84ae327411a8ca90062119c1f380fd192203a40958495195a06ac0978ee9080204fc64a864f251d1006068859501fa3244a6a9349193216d407f8cb11926109c6de412b84ae3274068803107ce16542338eed01fa5354259919b02563ba436a9349193216cc9b38cae84af08d4654803107ce008c014806104ae03943f79009048908d601883e70b2a03f4a6a80d30dda32b424a86ff0256466c64e87011dd210047a686d51932019400282348dff)))) (q (q (ReplayFast.packedGroup 6 0x20d402e919b0a8a42f40aa4131855649ca05dcca5025602dc65780c103f21a8411980bb1fae0b946588ca90c4e04c464c85d11a0104c61368413054e0a141238c9704f2326c47681ff043502ee119812b04ae326405d8ca9026232c2159d4b7194104c620982a7050a091c64b8c9f04f20e5c64d90d711da3e4c09840bba96232540678413018202ec05a8061202a10a4a428cb1195a329c0d080731f1a3e1c8e3428581a64c4a12bc23305ae1a84658825719520a146e38f3b05210a1604d8061088e50c49c442578182387c65688ed1936371ca5a8235997e3252119c0b70256030465782e1196218fc65480d30c4e1b34209809b00c208d464c8233192e327c1ce8397192a32845ad819f1b8e5364a808c9a846b104c1538c9f073a0e5c64a8ca1033e3e4c6538431195a3bdc35387870f56188a119c5d123ad07e605b80c1195e07e494580b7018232bc351863b251a09f41428c9b192e091c64c8c9f1dba0e5c64a8ca10ea652e47d1421b8e6632b42ef90ce83f3104c652812b03f232a406986b91b2632c492e8c990436329c2188cad11da47fc64d421b8826329409581f91952034c6c986b91962497464c80b7195e0fa421a8d1b1c3d07e605b812b0826030405d80b5195e018431f9015085232c41708cad194e08b413681f91932086c64b82331936177c3ec421ba4be1af410d41f9875a3f5c1f087690eda3e44774875503f20bec6788257192238ec11a41f99f46371c0fc425799e20d8c19082a91941086e13681fb043504be7e58ca0825704ac64c80b7195e32c42d08ca5056604bc658812b193216846528595228e329c210807300b60a9c04d806101a6095c1559009251a0b74172843304f2189c6568c970d46091c0fd803d057a32ac1838f8d1ed61c8c11792b505f60d46a6c8c94860f068464a855324a10af6299908b295d095e069812f196204ac64c85a1194a16548a38ca7084201cc1538c9b03fe177c0af8ca307623b3c72b80c10d9a32b4946826d0be628b428887311956490ca82415f8bbe10dc210803f1abe495a097c12b1932165405b8caf02be18fc1698cb119520a9c2d08ca501a601849618391025e451c2198ca7195a01cca5b8ca10d4e06b41b580a482bf04ac64c8595016e32bc0af82e11962030415782ab0b42326c6528ecf194617641f391471e2e417c1d38ca704ae0ace8d28ca884af108406992d11b51057e0958c99059e057c8de8ca482bf02dc65785950bb204ac64c815f195201848a3812f086632c46568ca7082a01cc0698391054e44749b294b719421a9c0d686ef0eae0db41148a6914cd04be02d812f0185057e2ca806119621684652842b0fde04be01683e68257165405b8caf00c20ab491b812f194a200c31d812b1a021b32095d2f523ba459205bc021016e16540958c991de604bc6528597196104be156861702bd04ae3eb80b7816e016464c824d10d602dc02d80590b8a16f205bc0210136018405b824d04a2326464b8c9f1ff60ab479d8201062e0c547b4841306160acc8ba8ca30256329441a8e7b25b63252095cca3194232c4219842f085632b435b8d5f1b3102de65880210b8a018412b82bd193216f4153812b2012030c64d80b7055e3e0c65087251eca1d54367806b025e32448cd81a905fa3db41a842bd84ae32c401085c5013601847fd841307ca32944728f67195210a42169465194e32b415e8f3b192e0c1c09b82b2857b0eb48b6876d0eaa01cc156806105f633c435f80cf0566325419082bd25693d9e010809b01a60c1c64b8f3b04021a148ba8ca31efe00fc3b886d9295d095e010806104ae326477982ad23ae325c7b38307194a1fbc30b8ca89ecf026c06782b31ece325277ccf2f04790c1e01e8413060d095e658802100c20a9c09590090186326c05b8f831eca1b3c12b8ca5084a498a12bcef900cd04ae153802100c20304209812b24c632943f78433085e32a46568ca70c52439c97181a7035a07fc6498257194104ae04d8061056604ac3b78f4d20ca04da7e5c39b19293f268368cac9f3f09bc16449e9853a3e32098d4ed194d003620b819d028204c400689e8826305040984f97a07212da098c19d02613dfe20b90429eef4b1c6584f53a19233c60d581ad29c1185e30b8cad0832034c8eb8c97007a32c41058caf04a218a403386d90f1211042998cab09224d0c64f420b841646e230bc0610866185c1568d89246d185e24a8433193a12a46788c912336185c36786f9047e08f417d82b5025a06a46504ef380c236247fd4753993e1d4c64e82a100e239ec06782fb062a32448b482ad06df01841b74753854209540388e7b29c6033c17d82b70ea6094c1278caf192e53941008ef300ca104c02c809b006e00fc6518c5b1082329c20e8ca49de71b3c3a890da8ea73274a0c8ca10ea601dc9ab47539cf6538c17d80d101360bb486d87530eae1b4c7bf94c5064a324273dc13f2981362697a80e1192a03946548cbf993e2d6e17d8315061e32447e58ca090bf00f4062901900ce325412780e11939205e25d809b23363d2464f480584920a64068809b00c21b4c391806b07da466c17d8136900303443eec5b508811c9e651803f049216d4489917c8e0732440d48726844f109414e80d1044e326c03886ff252a326237fcf6925e2328418a8c91233606a44f44227853a) (q (ReplayFast.packedGroup 6 0x10ac02d805d016e3264124806122f6326c8a3859504163e0c6518f65007e1b3c2864125817632940978ca9024a32c4210917c824b018405d8ca500b632c42108ca71efa104c02e80b719320a640688249024a3b343818ca122f60912092c0bb194a12a46648cac82030bec04d8061024a535a05dc05d016e326414c824901a24c4c65840b780ba034405b829505620ad46588c9b194201c405d8ca9083618b40988ca51f0a04046578c970faa05542ca86230c3e1a9c2ef8cad194e161c8118f8b1945055602e80d1016e0a5465882b1193602ec6548131194a040464b8f85195e0adc20d8071193e1bfc34c85d90bfe1912098c0bb195202dc1588c9b1962030409888410b66328c8a3815f194d04c6658805d017632a431682b7195e191c1298a46820300f4127826f03fa3fc403340bb816e0ac464d8cb100ba03440988caf04a618ac0808c970e6e02ec2ed85df0e72329c36990ed21b2328a080c05d016e32c40988caf0c56094c15a8ca105620a54060805901a2026c10081011122328c86c8a4702aa1b5c39d887310120b241c88c9504da3cd401387bb1e7241e20aaca471b3a451c521859719490406100805d04a602dc1588c9b19620a5406080b300b2026c65385df020243646518053006a0edc2fb8a44826302dc1588c9b196201740988ca50b6642948a383bd194e17dc2ef815525e22afc9798c9e82ab326c15b8c970516093c0aa4131816e0ac409881f9194e170487641f9816e0ac464d8cb10bbe04c4060805d03f2161c2db8c9683f3093c1f94131826202dc1588c9b00ba0adc0fc92f129ce325a0fccca3007e04c405b8cb1084a0ac464d8071056a328414a80c100ba1d4c64a81f9049e325c64f928f044d07e606894c31fd104c605b8cb1084a0ac464d8071056a328414a80c100ba03442ca85ad03f2329c1058ca3007e0ea409890de8417112c6ce90ec83f332c464d807107d2177c1d685f7026229120aac26f141d04c62ca842501a2026c030824f192e327c2c38ca3204e0f6c6558f870b5e3e340d48c90816f016402e80d100c202dc6548f7d194e01cc0aa8ca5026210741d6824f192e327c65891cd1ed24bf418a829d0b2a328464881a91f11055605b8ca900b2018421580c3005a008465785b3214904c605b8ca900b201840988cad085a21940614131883a01cc02e80d119620a747a986bf1fd2165401e91cd192d04ae0aa8c9e816f02dc657805d0c5e094c21b82b70c8e291a05bc05d00c202dc6528417025616542d885ad19620a74316813103f2093c64b8c9f0faa3da497e83150c46187c650830b1922176c3538665035232b47c98ca7086213a45ae41f9845a52ba098c6cf0ece52a2095c05d056e473464b803d049e52bc36b873b297a32c205dc2971f3d02de2d9820a80bb327405b8caf00ba02ec654812b19320ab42d98616825702ec654812b025f106c658412b99623274095812f19360a7c05d8ca901a607e40388f8d0e4648f417d813100ba016c04d80610466329c03d80c3055e095e65082fd29ad08ce0978c9b053e02ec65480d303f201c4377873103fe086e2ef825c83f304c40978c9b03fe0a7c64f8c9d00ba016c09580610142435c157839701860b9416e807b1962189c1368ca70bbe1cca098c12f193607fc14f8c9f017632a40698c9d00ba04ac0608413086610bc6568ca7196204c40aac6c103563242098c5df00e21bc437787590e62187c516862704da0b82097c12f193e091c64b80bb1952034c64e805d00b601848048155026210cc2178627073a0e5c6568ca7196232546508073054e067c76c412f817632a40698c9d00ba016c0958061193e07e4804812f082610cc2178c97195a329c65881fb00e6497c1538f4d04663d1a0fccc9f017632a40698c9d00ba016c09580b7195e018464d8071053e3e0c3918f4d043607e4061841308661bbc65682338d82490c64841f9993601ec43681f9194d086e64d807101a60abc6588ca10836435c8d741f98b5617dc65885df10dd04be05d8ca9193a017402d80b7195e018480481550b0e10bc3138ca3194e00fc48940bb993a02dc65791a500bb02dc65780bb23ea02ec652812b016e32bc0308ca901a6105c02e8ca71fde3e1c3c181f9193601e48048ffb193204bc1198627087e32c48d082a7050a161c1238c96825f015c648812f1f260a94159412f833a06a409741f9994a04ac654805d194e3fbc3b78f4d082e07e412b8c99053e48f410d8f9305f63f9c648425783f2095405d806100b20ab48b2920a83f3095402e8ca7194a32a405d80b7195e01840fc8c990e423fec2fb88c7196107e612a812b1fde1da47c8841703fe0a7c7c98c9f1962435c51682af1f8901766528ca9082e034c05d812b00c201ec7fd8c9900ba07e41198c9b053e0b9464f82af1942435c79094ca846701847ed900883f302ec030807b1ff6326465281f91961086e20b80d304aa0a7c64f83971942435c17e94cb0e4648f20fcc41701a604ac04d8061054e0a141238c97193e0e741cb8c951942067c0aa8c9b22f2532c7c3872307b63e6c00382fb29b201920aac2ab28e9017605d806100f63fec64c8ca9194a32c41538285048e325c02e82d7208e3c2a02ec0b7195e32c4654863b0d460a9c1428247192e04c464d88ed195a327c20b80d3025601844128ca30752) (ReplayFast.packedGroup 6 0x328c4488c97017632a432780e5192a327409f81268177026c0388c9b041201cc653805d0152224464b800900020bec0098c91017632740ab86cf0df248ea0abc24f029b01740628066824f049c7aa914c826304ac004800105f6004c64881a900ba03140988c9d01c2325409f91d900c904c6095806f192601cc65380711936002417d8013192206a402e81310c9e325409f812703861c02098c2b700ba0314057843701ce04c43b38c9f06160c5c0ab86d70db21cec3c4814d195e094c31794ad059a0b24298839104da07c498684510bda2884332414d8412017405691dd237205320abc05d015a07e486c824f195e477464b9253029904c602e80af0d9e436465791dd193e16b4342830b0cca13bc510412b85f6004c64881a900ba031405687b91f1a1b3c7c38131017604ac64e8ca303f243641278caf192e494c8e6814d994a16547bf413180ba0314654864f01ca325482d8c9c8257004c64881a900ba031405480a7013602ec64e8c9f06160c5c0958c97007a093c7f4412b840245d205dc05d01c208d205ccf7b00ba004c64880c50012049c2c38ee919461b547e740b78026088c744401380ba031404d80610026038464a812b0ece02ec05b94d9029639ec64f8cab19320c4424e8ca1194a067c15292ee816f02dc64c8131017604ac02e801301c232540628c9f062232840cf82a50f7201c464d80b90722053205dc05d29ba004a05cc0b7193202e464f8247192e0934657805d0026038464a80e51952031405680610b0e09e465182df1f9e189c36c8cb10f124b0c05d9325195502e605b8c990262017400980e1192a039465480c5017220743698f571942067c8ed41558a6e14620a6c0b7193204c417d812b0ea2017400980e1192a0dc4650819f029904c6009805d02aa32646c486830261055602e801301c232540aa8ca5095232b40d080e51952106424e8cab0a724b4c09580c514822e2445f82250f7105560958767238a32c2098c12b0ece017400980ad1b12165449684a5194a53741ef412b80ba004c0958c991b121a0c0988cab09263cbc7d1812b298d04c602e8013025632646c486830d9e038464a80c50152029c04d814b10be3f3c64b8ca31e76080418f917482571b3c02e801301c2325406280b9049a091c6578c97193e02ec655814b024b3f3c81040bb813601842be85ae8173017400980e1192a039465480c5024a32ac24e8499194a32b420b81a101720a9464f93db1941004e64e80b7193209240098ca5093a12a46558cad01761b3c3bf812b1952106429988008257017406280e3192a04960a5806a8177004c65284a9195a12746558c9d016e326402e80c5100a1c5c3c180bb1952106429987dc817707dc0098ca5095232b424e8cab193a017406280e3192a052c0d0853503ba327c1c8839319420c4495286a519921462009cc9d016e326414c824901761b3c3b38f65237a08c400983dc8177026c0308137193a02dc64c824900ba031405480a701360bec34380bb195a128c24c8cab10be019c64b803f02aa081c8ba8ca281770a64124805d084602e40d08c950c9e52bc1f6800721521ca205cc05d018a189205bc09b00c252ac09b405d81763294092815700ba10cc0958cac80bb02ec652805b00ba02dc64c824901a201840af8ca122f6326c0ff85951f063d9436780b9093a32ac40b806a8173017405b8c99049204c465480610176329402d815f194245ec64d81ff0b2a3e0c7b286cf03f2328c0ab8c91034606ac6498cad00ee128424a80c31f3202e20ffc131195202ec652805d016e3264767872682bf055c05d815f1949055e0988ca9024a02ec652805b00ba02dc64c82990492034404d806103fe326c0ab8ca3007e07e47f486cf00e6002c7b28ca7045e10bc17d917b04ad055e0ff8c9b00f204c465481250176329402d805d016e326414c80d100c20ec40ab8f8d00e6329c217917b018632843d880bb194a01cc653842f1d9d055e0ff8c9b00f204c465480bb194a016c02e806102ae0f9c8bd80c30f6232820abc72300ba034409280b719320a6405d8ca5085e329c03986e90e1209242198cad23821cd40988ca9196218b41668391018207fc64d80610416328410d86a5071e0bec1a2822f1926003c8f581568437017405b8c990532034409280bb194a10bc65380730de21d643d68249026232a4658862d1e8209b42198cad018207fc64d91b70c4232ac2ed84910936474a105c05d016e326414c80d1024a02ec652842f194e01cc37887ad049210cc65691c10e6a04c46548cb10c5a0b341c886a71012146464a853124a107fe09280bb194a017405b8c990532092406881ff2386473c2ca8731228e329c10d8cb083f300fca57413181763294215813103f232bc22590570c72082c65681a11dae3252105c4a90a9e376a098c05d016e326414c80d10262329c03981250176329421582490dcd07e60988ca700e632c405d8ca50856049402e80b719320a6412480d100c218ac2cc9061194207e483b90eb1eea0d8439a887283f332840afc1a9035a3f22098c0bb194a451c2ca80b70176329402e8cb1026232840928c990532092406891fb192212a465681ad02be3464657415f8262328405d8ca5024a017406880b719320a648fd8c91094a0ee42158ee702ab026c0308137061a327a098c0bb194a))) (q (ReplayFast.packedGroup 6 0x1a4c1f090f3156d0fb602884831e02046a1f0c6710b8a174c34c8aaf04524aac1af911b22ce0f762fd83c2876f175c1db43db95c62a4c05bc33305da0dc405b43c186560cb415a8ef8876f17fc2c6436f9b7204fc6bd436d86a624521b5c5fb0dd90d8e5768aa886a314945f643218fc61f04582431787ae12d2187c43b154d0c1e20b843e85fb01141e4876501050bee0ce81d8859b051c73e42bd828e413a159c14510790ac603e8cb31aee09d46c342a791b20a9c084810d12550a9e4b0810716850a7e06d80948533108c29a83d92936131204ec7690da20f6404e8064850b3f04a2f813684df10a41fc425d81da1bd212bc41f2319094ea578417114509160c98049032108ee027804b032908d686e881481ef03dc9da42338a3e157c21584b0846303cc0b3422f81e606bc0b3422d86b62cb2113c35316410896112824f048e36da112cdaf049236b2111c6012449086e887858e841717f41328290841310ec31841ff87820ffa0fdc5d70bf2440c029908283f307e472682471c3107e612682511be9070e9c4916506e203e48ee833082bf15c41f185b882af159c6ef414d8c9a11d2098c37b212504be7849486825b00c400f8116825704ac084810b136104ae4f68107168d049e09389e5020e2cfa093c109021626a2092c9ef18ad040603d84312355039e6c78143029233da05dc5e10aca43fa05cc2d7073d02de33d88371e4e4d7c195839f0e42374a054c6010895028e0728ede8137180c2c840618dee044202ec5fd04ca17d201ec6610cb20ca2009c419035a1ee2007c0d513d1002e20c80cd080a135c0a987110e1a1de437083ef000e020a004c0d72131001600482fb00c2326400294f129dd00260028009000a002ca788c9a8017026c65080611932003c0098c910016325409f805d018a08241a28c931fe600dc01e8c9704f2088204dd4f300090186a428004801f0014a648005001e53cc650400f800a028c007400b800a01740708009a72e3272002c05d000a0024030812f0c9d00260048c9d0492002c64c4061800a02a46538c950baa32940098c910136326403086cf0df23d948a38595299e1faa054c4211961018664a809b1932004c648813f001201740738c9d015200142ea8ca5018a018c030800319463b442ca8fab2691026e054805d015a529c0098c91027e002464e805d018a4534367872b016e026c64d40b78dae1cec36787730012327405480050baa329402e80c51d7a16542d98cb1195e18ac43982c910120e441368ca1254a3c2435285db0c39002e0048c9d000a002c7e8400980120012054c00505f602a464c812f0026324402e8ca90c9e039464a87e7193902a617d80a10026324402e80c50152325c0978ca90c9e039464a8c9d027e453436786f9025902a6005801319623db48cd890c801701740568009193a094c65792530baa3292004c05d015a0dba002c009000a3264005800fa832004c648805d018a02b41208f3d192e093c1288c9d195e039407085b3195232548128ca48017001464c800900263244005813f193e325418790408017002c05d86cf0e56004c64881a3192600240028c99241a003c64e83451936534404dc1fd2321002e0048005193248340098c9100ba03147b58003007a3dcc64b82fb025500160028c9703f6017406280090016026c3678f65045e02a439580b7193a464464d82310026324490683451ad6068c64940a9800a325c0fd800b01361b3c7b2822f001201740628101241a1ee204dc005192e00f4005814c800b002c0098c9100ba02a404d80b9027e325432781250d9e07e465180050e523d343b8812700e201cc64d9489194d049e02e8013192204fc64a864f233603149218cad092a32947ff94ae800b002c02e8013192202e409f8c950c9e0494367800501c232740048c9f0732466c062822f05f604047ec8caf24aa32c2002c005295d04960048013192202e4005805d018a3d9490687b90202068c7a291f8817302dc64e80090026324402e920d0172067464a864f024a3ddc652412580ba004c648819d192a193c0d58cad0346324c00580a9014e026c2508125194616d4200412580a60ec401a84a7040d02ee02e80c500d502e605b8c9d002649ac64840b780160024906800f8026324402e80e1192a06740629266801700240098c9100ba0314124824d048e32746578c9701c2325409f819d241a1ee4367805d018a0492004c013192201740628ca10352002c64e80e1192a04fc0048c9905fa214c126909d195e02e464b4009801632740048ca11e76325c01e805d002632440708c95027e039465481a9018a371c64d94cb0da64b12005c0090016093c12480bb192e080464c400b80ba03140098c91194206a40058f8d0e463de405b8c9905fa049c007923a816f002405b803d192e04ae100805d015a08ea05bc0090026324465081a900ba031400587b90d9e02b497e8157192d018601f80608017002465080131922017405680a9013601c403980010016326c65380b7192e080c4488ca3017601843678f65024e4bf464c412785fa08ba05dc05d015a092411d8c9880c30174062809b00c207e4031864f06a102de00480131922328412780b719320bf442e40b7a9fe00260098c91194206a402e80c50152026c17d80b7193204ac03880730012326c65382090262) (q (ReplayFast.packedGroup 6 0xdaa278c01708d213c401a482b8af6199240dc6650d2b005c817457189f6156a2a0c57511b5048e2fc864280b7005c937911304c611a202cc1af02f607b202bc39b29650096070933a80471f3c4064017804a212c267805b00ae37bc02c80172786230a00bc0171096009490485950245005e41580171762212c0118d6902360094267805714ea219c9488d7282472ec4425833324d9009642585410a1222f40128bb100b2015c91081231036175c34a89311192218c46188e907364cd419388cf1142224c2b846959096150428486992325048e6c6884a804b212c02d8057002e009434a82210c0621ec2a081230a1235a48c984b90d32449a43dc017004a08842d68b168d2b21ec34a82151096016c02b92091ad219e42a085090972114c41588b51142221c0858be70f2b1e549d4487b90964824425887b0a811a5642584bb0d2a008c00b8025044216b408b882b109648845d884bb1e4e49b443348c587520f2243dc50912cd212e59d88bd10f62c3c5d88023002e221c19d811b06b623140f4884a967720ac43d8b0f00ae008c00b853109a20cec08d80e690f721ec30190ab162d2c3e3438b0e963314242d84b17a65a221a58ad30b0a121aba587cbb100b2015c1768371066123a602d805900ae2bb41238db9019e23a2576cdb11c1214dc7024ae384521724a164a93a2920f0a53ccd2d048e348a53ac05910ce34ea534c37b0661299e27d914894b713f48984a21962e35024fac149028633d24f7c14b0449225e44b8db5048e36fa4f6c41707b127a6269815293cb180c76b49b3813201924d8c1a103b1259e02d805900ae1894896495f8906514a462c0571a8e20aa449c05b00b2183430388c311262312498c05914b51b2e1b0915e85ff1b2c17f41e583ca4f92497c05114f124b68ee92fa901f0f6c4078632924f15b4100858c871b0e34a2f491d8cfe0e1c86286410c861abc1c4901486ff0dfc8624913880a1f6a43ac8751981241603b934690eb21d40ba816b197123b65e2886b86a62ca2274c4e908622882392c53710d5177e2ef872491b3181c62748c7882a101421e8fa5010922fe55f8cda879b11c402383cc88d71994234c46b08d200d2456c41b0c5a1102171c0e107360b8a451ce851b3e16420a6c78d029922669e5898e910702fc1fc4873888a1912437c483023121b60378ff490d7105406b80fd2079217e1bb834888c3118476193ac90bb48cc87d93188ef31de4770485b88c612ca429ce93110638d2420c12b120a0434497424b8836092a41ec56f1af120de01d80cf028a018a288c071052e3e32286c5110a1920d606780c7198d1c9e393900b102920762ec92e4902f249459184bf163d202633f83b11e660f9a402c43b0c6d1f763ee8b24900751a401a85772461200633585cb0d191fbe4eb85cb12fd1fae06687568fcf159458247dd8b9628623ecc4c113a11f5e0a18cf88fab226453a89f1020e2d2a3d8c1190dce045a3d5c031003e04723bcce571bdd1dce25b8a2109691dbe03784d7083e49da093c12712be04344934757880a1d5a3acc45b22a91d5e20a86fc8ea71d4c4d98109020e2d223a9c967120e0434498428b85ca0a2a3a8cd1d027635d2152c10b1aa10a8615282a11c351d3619f83c08e930d4c5934739a8263c3a192c19b064911d6337847483870bc40e142b383360aca142c0f10509003606b800c8e6f035c705473580e25172399c1b521291cc62fc88ac8d7300bc35c470f834a1c3a394c249237d1c9e20e8dc48e4b100ca74472384f6505a0afc68302bd1c8606391148e230b5c675470380724f5a380c13d1075193e016864e8dff180472f46f589fa4432117c17b045d1bbe2fd90828ddb19fc79946e788b65042360c0df21c91afe2188cd88d7b17fc4fa46b980362d42355c0d121c11a4e0a58ff88c9f006458a464d8bfe4b3a31dc42b086918e606d90e48c6b013c79143258192529218fc1a325ad090e0188033063e04dc05e83e304850c7e18f8325077518ae13892e8837306e48bd46258cb64b7a311c1ad0d4e47f215ac2b50481188630190aa8c3f1804855461d8bae20da30bc60d08a114f60ea84bf0a79084e11b82128beb140c8b0911a8bab4e4c1a545b9a33e1a322dbc5031e21136e22a8f1909b616d60828b3a8b671aac78286348b63140ca4945af8cee174c34d45ad8c06448a2d5c91d0749100620091548b4b132c2ad4571845238da2acc501227115162e988368a334e9422585588a231444643861319151446303860d190914366448c8f0c0a3232277c32f026d11d62b286130b49056e293815a88a32da431844358aae3f32158c2b1196632d2200c5591da6156a1f9c56727010fbe07081f487db12d407892fe846708cc50343e184820ad41a443db8b922c3a1b1c269042508ce53883db150e04141ad899107da0edc1f0823315663b8c3a4874d0b8a174c3c687c3155e2c3c55885fb0d46448c85584ff155a2aa455583631e310fb65538a870cbe198432c85670ad22c644238aaf1562060c0b082290d4644e455581ff0af22acc1f585c91c7d08ce53883db150e0bac5718a9306b626441db83e11dc6174c55782290ce60c14180835f024219e411983c30bf61bb4855885a8467140c0f48f9d046644dc2b043e194e20f6c54383b715660d6c4c88ae315260f841f6858e87c3) (ReplayFast.packedGroup 6 0x4bc1818f3716fa0d4c6d68cbf10fa33747c7412f860604bc18d4a2f817a02ac170492786f245fc1d2448d9c7e08f21c1c0ad1f850c6e34492cb148e172c614415fa7120cfa097c12f0b8a159ca39821f0c0600846eb812f0b8a159ca39821f0c06057c2c54239892a4b32097c5670d0a008411c88291e6a04bc22d831b00a6327218dc0210b8a162c350848c825f159c2e2812f0bf6488c6a5412f8d12159c09782390ace1a1417683c316c23bf41c191711bc63afa11cc5670b8a1a249728239025f0cfc1768de3025d08e62b385c50d0a28bc9728e7d0b7608e4784831b1bc64f244934e7d8b8a4b943428b609b5b28c42e68bc4924f45946d64303860615644934e7b9476172c5fc49939baa045a493c5c50bfe19042e285ff0c860c0c22189270b8a17fc893802116763b542a889929bb711142219096924f17fc2e28641060617142ff8e7d288a249c00f82211309249e34483031bb639cc2e289271cfa19842ff9445133604d422280210886030c73d86429cfb39cc2ff85c50b1615ac85285511daa4d3273dc2d3055e39d619f832e9bb70c0c2ff85c51ce6190434385ff0886449c6ed854b225a0f9c76891189ce72db479a85c50ace249a72fc1c10a5d2d9e8ee85f095d32ba41ac8b669337266c11e4e3f855a0a326edc5ff224e381425a8d710762249a6eac6871ba9249e2ff8d7120d61632195d441004d0c0e18186891be90ca62ee8f28863325f414743039bb61a240ac85ff0b8a0cac18c8329124e397c18891071c7e0c0a72fce050b8a17fc0108a511ae238ee1e9847b990a48c2194cddb063237bc2e2847b060717fc2c6830324610c6619585c50bfe376c709868902b2449c47f83291c7604644938c77220e0c6418686651c7f15b42b48e0b22c9387e2ee86409c1709ac1558642924f0e747778fcd22850ca66f78927288a103449394450b8a376c2ff858d0cc2196419449278b8a376c2ff858b08f7198432c847a865717142ff8ddb0d1205642688a510d0e0cac70f8e3b124e42246ca8a5b27264e22493c0210b8a382c6b88053190a249c1984e0b8bfe19847054e3b872e190a70fc5ff1b2a164a195c6870bfe17146f7832b026636542ff85c51c3e37bc181858b08f715b4194c37106510cae195830308f5387e01085c50b26163470cc3d3193511ee2c9858d08f6198432c83c09c1319847044dd19a9205146e84e13921a172c4a94329865208f4169839e924f17fc493922f0441382e19891d70c853826181858c9bdf1714917432b865a37bc1954e058ad61de26fac159118537be4938e5a9bb74e145b680530ace17fc01085c502be375e528845b1939057e0af83d49ba70d4c6414123804217142fc81229b8b14bc21686409b6f11a427c4db58036024a0adc46302b504be1768371078604ba6d7c2ed06e204be9c49165272604ba6d6c3c32799117e22f8c9c9b5311cc4e0438187020e0c0614d11820e07346884487890e12226cec6690a161ed23e4c65f094a1f22246c635091936660e080c29b1f080c8b24d8d85da0dc49ca93889b130dc41d045d58baa0cc26c3c29b002535de078832c9aeb2dd46b9c35315f12f6e2328bda90cf219c5f94d6b940e0d744bf4d6993b235461ad8b269a8310ec5fc4d2d8ade207a09cc1391ea1348e1ac8af88803116c28084009a3b132c3ac4401a402132c20045f583d247c42fa85b096332c644034d1b9b2204fc6eb4d1992fe0d6c50c4a93a7260cc21ddc3bb1dcd187e30f85051525341633f85250d6533e61ac8b2a99ef22d44df4cf586b62492678c9b906b62be2675c35b1651337e05780bf03d9337602682e699b714ac061472789ae1c9a66cccd919b610142018cdc99b739cc2048cde99b3338474084071ce933261ad89b8998f0d6c4ea4cc182124c3a65fc35b12fd32e61ac8ab2996b27441ad8b1e99670ddca0993eb06ff1bb41bf4cb1a5aa2772657c35b139d32b6656835b06ba29c2656c9a319570d644c84ca981ba0252482c3c3131d005e00b890488d7005c2354469802e11a248ec017123922fe00b88be994f005ca7d4803802e200a31ac0170c6906e600b81b88beb005c2fa421b802e086a080c017020103de00b80f697b7005c5ed4ca5802e3c321bfc01706fd328e00b8f7c9943005c8ba4891802e224264fc0171a092dbe00b8b6e993b005ca3e4c9b802e443a445c0171115326600b936a992f005c9e94c95802e3a42649c01728b1324600b9300991f005c7594999802e266243fc01710fd323600b8eb498b7005c62d4c8b802e384a644c01720e5321e00b93b6990b005ca344c57802e42b25f6c01728292f8e00b8be29763005c9144b69802e40225aec01723592d6e00b917a96a3005c8d84b3b802e401a58bc01721d1078600b81e0961f005c7ef4a75802e41c24ffc0171e15030e00b80c2806b005c01a445f802e117a498c2651261259e4ee835b16551efe3e587be9263150435748e9a7462e42084c10d02122492467c353164523268098a44918722d445ec9ff137d22d61a9835713452286592835b13ad221e29293648f3f4e1c3cf4541a10215048f241238246221c3204893802e17e4320812323ce4f8c2f790710cb21ac2443c0170d02492c83886ae90f703ec7a44867951e3012431c5092469212e08688a30009017613293f300b9025e04b921b0096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcf643c833d10c20c6c4208b2908c219b434587ff0eb61ff43db88a705862c7c59181d50a7a0e5428490ef1659229e51a8a1e90c32c2419ec353128a21e4420831b120a19b434586890ff61f0c3fa878d04da21841ed8603067a229c2b3868309a2111c743890b1a92042c5e78a8f1795242e9d594291d1a462c04d48a7a4e22f445f2940917b9218634587f31d821fec36388611466229c485943514712516420887906a619b45ea8905128a2216301927090f32104344833d10f22dec4428b7f0586188416f84cb1cb12dfe420862114fd22165bd85ad140921e64208689067a2dec18d8879110a2dfa43cc31b0d120cf45bd884106b2188443c8b7f89961d642ec8e8e96f718844824a3583aa0ce450d48419186391c420499f822a044c64d4841920a484c344833d0c4221044cf835302b21344a3d8c9525e238c41148b24933f2104344833d0c422db478a823f09a2381c718824728f52106344833d242618843368841227213fc0ac84d1192a4bc44cf890b1465267e7188229178121065b6868906360cf4310866d0d161fd43c685ff1e2a08fc4cf913909fe3154420890b09a2381c6a48e3105ee08a4589490b9216285c9d98a34908328cc5e88841045238b24cfc621020a4eac195913909a213fc74188411e322ef242ecb7b16fe48cc302885d0ff609543639219051925961ab8353133d229e3039211269e503c453863090832f2c1f58bcc825721040958964928b25149d98be099b714b466d4cc1821233044d14dd79ace05146f24dd386b23d0a43fc0c110fd204e063881298a3159c702405ba41e016a456c0d9115918ae063862a82ab10640aa4201840231420edc0d703b536de27f912e85c70abc171473381c61cca35cc0310d7136b60c4848102312666700899889bb0d1c26e43bf80620efa05dc6130175366e9c28de084970a74125487f816a21fa409c045102522e60d388b884bb052412e4d5b81aa5332004c1a1001105560d081548d87108c361400b834e002a44dc5fd24f5076e0d081da911b504c44645cb8b96226a6a5c5fb1a953246a098c90950b0d645424d279776130449e4c838cca405c23e8e8c940b2814a0d4a9d9ba62a746414b119622179a67ec68306ee1bb41c38b6e9987430c1a644618c0e118265fd3e70cc929ee1ad9308931b0d7453d46b387d217921c6c35b071a2632081c65f0cc2196408181bf037a1aca65dc1631b6d0c6630083190e212df69cd8cbb1986366a1c4c38928bd223e22a888e94070d745014b738062119497f49e7975e12f45d0480983be0e8c0e081bd0961188e21386228fbb13044f3438d86b24dd218dc38d0fba0c6a3f7c51b08011f761c687dd10124d8c3f74809871a202418d481f8c0632fa404cb7d071a207c72387dd286e0e343448159227213fc6938cfd0b960e344048a45147e15945b94d2786a62f0416b8cb28fdf0e343f74cdd86320a3240fc38d103d32fe149808d13092df61c6831b195a29a672383c2903f1f743f7c35b0fdd20260918a2b0b962e2a1c6c021071a207c30185c50ace29446a688089337036c147481f903e249e1e18cac903f0e3401087598ace1a0c22d84cb0dce1d641e88ca69013315c40f45f581be25f22e6c6890676132c2fa438d871a266c2b3838d1012171479b9473042a048c53485cd145619b4493890c94d3159ca398215171e19b449389569337302c2e68a3c932f013443e4809871a20241ac8f3690133c0c559474d9f522d4a246c68928c10e361c68689004232546fa438d9bde39ca1c5c1e9078508d63478a18825f47742464123825e048c3ee412f824604bc0108c951e6d048e5be812f0d1200842e2831b0bfe048c22d8a5107160f4c64292310ada326c4cd813304690e2e5be831b0bfe17140918a5108b604bc34086890042265c6b882070cc2266c11a81330c6a00d489493ef043e1264915898e846b1a04534874c824704bc9138b7d025e0c6c66e8809286e1bb41c680210716030c06281230bfe1a242e28cfd288a38347808cbf130a00dc02884d11c26042c6b08d5b1a4e094411a4cbf825e1a040108cbe99bb04bc9138b7d063617fc09786ed024617144cb8d710ad638342b6899b07ce197ca1b86810d12008467e8a610a4a13447098dd5021618d473d8d611a760934464438b8716492a65fc2ed19412df6010812f192a0d4c97b8dac924f042c2608624860729ec1ae83c3135908e69c18c59098625920cbcb39164e0fac5a9412f860604bc11c81968d1f0d6450342398042116c26586e7063645542b383d11939065e181831b032e173418182390c062ca42e683031816255c61b8ab30982042c33482190c4908e618181970b9a2ca42e285670606065c2e68c0b12ae30dc260810b0cd208e20cbc303032e0c6a312c68f0fea1e3439f939105f108e634787f50f1a162c1e28478832f08e409783030d123cdc312833f124e1a8465f81e9032e3eec8b249278472159c2e2858b00a6449c8b983d48c4b0c0c79b82390ace04bc2e286250b16180c65f8353105236b48c5911b03d2249c43e46258472159c31287c9876a45ca312c02100a632142e28c9d0c4a08dc45f46258f92189211cc68919ba0cfc2e290f70d0a04bc1818f3716fa32fc2b3947321ee21f40f49471047133762e290f719ba384211cce110d42158411c855c99bb) (ReplayFast.packedGroup 6 0xd6c06a89910c0644844e993b311f10356336817101aa0d6c290898113c205dc90240d582e20d6c4e7817116fe19b4346835b0ffa1edc3fd86c7131e0e440e488430e2212f4104880506724c2c3128427053a03540e58dd2839305c4336835b195a05de5bf868d0fea1dec3018877087627520b8cb7f0cda1a343fd86c7158e263c1c88b2717be05c40e48af502ee26944d589ad0876512425e87b510c626d20bbcac7164e2dfc4c783910cda1a345ef817103922bd45bf868d0a420d743449329164a159c0bb83c5013629c20bbc7fd0f6e1fd43c6877b08f205dc0bc81d1166650942a141d197aa10420e4cb270ffa1edc3fd86c710b225e43888a1b06ba12f410488050672182430581d103923d0a0b8c17108ee268a588c3eb029e2c4223bc35d0d124ef43018a7082e32f7c33689a3078a2b1c58e8b7f0d1a0d743fa8b270f3a1e34538860322422c8422a944b02e211da5efc521163d2b1e1b58bd3195929de5978fa9166126a653b835d1351260e9ba8a6c8e23260c50f45218d12263c65685210e22371c68c82d717b514865638cc9158e32bc5bf866d0d1a1fd43bd8cad0c062b1c68c8521198e0d6c4ed8bdd887621de3448876958f2be42908d19131e32b45bf86890cda1a343fa877b17ba2c743018b7f0d122ca45ea8877a52e0adc149828d00fa371c2088ac710ed2f7638882d71b8e2f6e19d8df893070d6c4c14bd5a84a2c8a2d5c33b0b5529ee10c8ccc8a43148465649f18bf6455a0f5c6030d4618e40f181eb0732026c86692ac934f23c4260891594f6269a478c91506b60d644784915922a0d7447943518cfe0d42484c909136a36044f8498f829a0dac4c78bd3913601341054a4f8d0632621b1c2f306c529365268fa9149d1f4e3e983e922392c1625b911c94ab2cec32345e39466178c5ce8c5f160a29525e8c9570982302a1b1c5b306c5282e8ee8a0a979f303c260895a979b44742fd8bcd0c8a1b34926458f8b1e16442ff85d8979b3b2c88e4bcb8a520e5c1a44b7f8b8a4b9418d4b7d9a62091c6924a97993611aa145c07900ea029c059828a92d725ac1f5895c92e3063c1a286b092df451c2f9496d9d7e4e4c259493992de25b44b88af5127109ae4e3826b1d7d24c61328a9712612de611d944c96ef4bd41d14b1b99b6325a585c7b316292c0622a87ec91f717e4322437d86fa48523eec8fb09861f7257bc3eb0f7f48743df83da95eb4fb49ad83da957732a496c8644954303942244a9988c64f1254bc65923c903de01a80f701e212ca542c89b0092082a4fbcfa9187d251e95f86b4839b07344a381d513ed272e7d48aba928f251c0e689ca84d702f413588e094ff30c45ff83eb18312046861881114df06f41a54a658296050c6b74973869223841c748d991b2312a483c973120d296626888ff1d3528e606093be946b31a4631861318e128ce5198c6126f116662cc85971c7128ce6378c6518d52886636860718e126ee27984f90d4226ea0e6c1cf039a2fa24b9c97303a6251a30bc66f0c2d0fd61fa90c6942f17fc2c848b380f601d466c88b2817719c411480ba939b395c1f38923924612ca472c3e311c927264a7895b0a1625424e2c42d089525960dd84b08d931b2453247518ea2051409f8cfe8b7f35e42df4901845224024a2ce1717b600d24a1d147223924d66af8d571aa9248e05f8f58924330d45ff843b1845245e4ab894b0876254243ac875048e2df22d9cdc70b8113de30385b288f713dc23d490b9c62050c6bd48cfa9ea3fa40638ce08b37233c2cc859b1cfd233e71585971c6d22d645a8247049237f245ace21049e37c2453c8a704922882453cd3b027635fa43cced7206d09ce6f58cd304e6386a272c4e50cc9218613c93fe90bb07bc05e82e0908300ec01c800489ef4b4427b47ff819e07723adc0e5216d114630384508d93294c1f58a5889ef4ddc61b447b984e30ca190c3210411117664d847a867b117419e83b309ed18de27f816111c5189621d820906724c2c31b8d53053a06847ae446180f201d4148436d8aca184c5824355802a003a19ec45d21a616720a6c14d164e0d4c312414d9aea0db419e814d08c20d5499b44618d920cf423046c9829a13041b6833d16190db6364833d06da1182364c33d0cda053418d86890986189434687f31d821d6c1a9898f1fc205644448b2d0eb21b223adc3551559189657a833d91860cf4772814d067a180c89186248d934dbc9d646258986233a19ec14d0c42349a0a6c14d1602053419e874912850cf6312833d029a35444e44625829a1d2219ec14d164e0d4c0a689c5029a2c9c301866d0c422f4c9d9927117bd053619e814d126a0d4c490414d829a0cf41cacb0b150a2bda0a6c395029a0cf44b24395829a0cf47f68af6829b053419e8d72829b0cf457b831b072a180c34887f50f1a1a243108b77021605343128479042a0f1442e853d9b3638421cac33d06364d8c57b8b770d22042c3fa814d0d92510c5bc433d872a0cf445a45218a0245121cac8bd067b0cf4772839486db0d541b64461922e0d644914395927a0cf619e85210a7a0e541a984611fc2273229ec841072a29fa290c33d10f2210418d866d0d161fec3e18395154214f43ad83db14de2c4c87a8b1b0a4248d23adc879067a0e5450b853d8cda0d6454b93b323a22a621cac6032246)) (q (ReplayFast.packedGroup 6 0x448c06a42df8a0a026c4cf916a847308e406a82df05ee18841e142f781aa0b7c0a685cd04710b7e11c82df0cda03541b583c50caa0bdc8fb835926fa0d5655681d1154d0bde06a853d04720b7c1ac8621156508e616f82eb0cda035426d86030c961d340a682f7047247dc3fa912306aa026c2b186590ace0f1c879837c878f19b425e8b0108f10d5606a84db0c0619b411c91f722461fd43bd853d16fe0d54431437d8a7a1d3432580d509b6180c336823923ee448c3fa877b05ee2dfc3448c0918ba21643038949187a142c61d435581aa1d340a684db0c0639c489182f70a7a12f4260835512720df433e88c1111d0d5617b84bd078a192c06a874d09b6180c336823923ee448c3fa87cb0f3a1dec0b48b7f0d12302462e8c1117ee0fac303874f2782103ca25870f0bc908e63a6853d05ee12ec26d860301aa05347388239067316c44e285b685ef136c3a6814d0fa6026c32c90f309b61f4c04d85670ac61c445bf866d0d161fec3e187f50f961d34301853d05ee178c5198255136e16e217bcb7f0cda1a2c3fa82df05d6136c3e9809b0ac61fb42b386030c961d3406a87112246115423c82f7188a2bd462142f788b2115c33682eb16fe1a2c3fe87b70ff61b1c3fa878d0ef61cfc34482f7078e11bc17c821706722014104930b21f206846a9835488f331d457a8c7285ef11e417b833b1c051f4e38880d509b6180c5bf866d0d16448c3fa877b0a7a218c06a874d029a1f4c1e287110c96136c3018e7116fe19b434587f50f1a3ea443b8c4511a619fc57a8c4306fa223e3768b1a90ef0f145bf866d0d161fd43c68fa90fa61c4432580d509b6180c89187fd0f6e21dc33e8b15182121de16f83c516fe192c06a874d029a136c3018c5522461c441c8853d02d21a242ec8211047e21da3e9c7110c9603543a684db0c0619b4891853d0fa521de336868b0ff61f0c3fa878d1b0211e47d4887718860f6c62248778cda1a2c3fe87b70ff61b1c17b8e0f1be601cc114862518e51f4e5bf868b0fea1dec30187d310c72fcc42cc86710ed1f4e1e28b7f0d161fd43e5878d0c0611cc7d486510fa631146249211290650323e9c3c516fe1a2c3fa878d1f521dec301887728063042388c0d50e9a053426d860305be192c891853d16fe19b434587f505d61c441e2809b0ac619642b387ed21e62dfc336868b0ff61f0c42c845518de1f4c61f485998fa31ec1b68c788e232dfc336868b0fea1e3442c940b0e2121664fb8c468e232dfc336868b0fea1e3438887d31f52305a3e9cc5918a62a3c6ce474da796136a388cc7d1f5231ba325c4db0b57221406a44db85be0d6438880d50786053426d84bb0b6e10dc3cd85b10c961424344853d15360b7c3368b7f0d1a1fd43f9879d0e8e16ac3a69297056e3e741af942b163237ec56283eb15dd16ae5758ac1159e223c56b44db8d12035429e8711029a0f0c54d879b03d2140c16f866d16fe1a2c1ac87f50ff61e343ce86c710861d343e980d5029a07a42818b7f0d12136c284922d086e16aa421caeb15822b3c2908ad68fa72b440bb8acc8e9b2b540bb8ad88e23035429e865506d60f142fd82df16fe1d3493887108e9b0d6446647118cda1a2c1ac87f50f1a1c443a681d113962ae23a6cacf1f522b5a388cad3159119562fd91228a7b0354344853d27960534305c2d71966056229ec0d50d1229a4208c5ff06d6072c9388bcc8607391c06a42df81aa0b7c282914508210b7e16f8b27060603543368b7f082216b444284750d161fd43c6860b0c061a2459c8b2f16622bd47d48b35078a14f2305cb7f0d161fd43c6877b0c061a249de8b23078a2f74304c74d168d104616f80d507860c0c16f80d5029a2dfc20880d50b6b1a2454d4411829a07a42088b268a872d1c44a8b4a8a43512c2da8f1888ef2d4c44a8b5688232ca41c6c89516590c0e2ff80d505be053434483030dfe07260ac902d03910c0e16f8a6901a90b7e1c683030d124f2c2d982df17b50e36344856901aa05641b585fb0bde0ecc46e430386d60f142fd866d01aa1a248918303039642ac5a38b2f168207448fb43038bf60354891868908da4ca434480d508da072c2fd912306d60f143368b7f0d161fd43c68fa924e22d4c53b8b4d03a31fd43bd87d2839715a41b585fb02b249c40e585ee82e34674a2440d581aa14840b88f15071a07445b6898f060626020e8c35b03a10c0e16b8302871b14840b8891483a3035429081711e2a263c50e8411122905c60e8852102e203545b68f15047e263c344838d05ae0d6c5ed897a871b07440b8838c83a305c406a8a150a423c544c78411130507261bb910682e32b1c0e489a3131e148406a8b6d1e2a07240e884750bfe05c450c841185ae2db4181c23f0d122f6a0b8ca0316fe26341818b7f0cda1a2c3f987470fea1e34114841108e619540b8830086072c9c336868b0ff61f0c1ae830306da2a0a23ac6892651074629081c90cda03545bf81d106d60f145e989a70d161fd43c68fa914ce26a2208c3c50b22196487941d1931e03540e48b2716da2dfc50c8b25045247bc5968fa126b611d20e5c377128d07264c7852101aa0d6c5b68f15047e1a2465582d717b625fa06ac1c906b6035459441c981aa276a0b8c35f21890356678817106b6148406a89d082ef1a24303833b116103560b8866d06b2) (q (ReplayFast.packedGroup 6 0x140c17682ef0cc9074634481c902b2072c0bb80d523be176410d852922c907260bb80d50392159c11c82d5013643941b192f703a10d8e301829100f2159c04d83319a9a115a0e8c2390c0607242b3809b02ee0f1406a868516da072c5bf8f0105da199422981d106c61a8a0e8c2b703a20e7434887f50f1a11cc605833106b6242490889ea8663150c59342398392159c0e5823901a90c4e07289c4839305dc06a86890626072430182d705aa4ef42ec90e507a651cc148865900f2070c64d41c983960c4c06a81c905da0dc45b08659246107260e5831303920352189c17701aa2dfc34483b50c060b5c16a837d0bb20a4468094730cc219641b8938906624bec2ea9003036e44845b483130a461344223941f1d72385452f43b582ee072c06a868922ca14a4a22856d0b1d05de06a81770ace0f1c1da86030526026c0468621081d0ed60e583b5078f03540bb8567078e180c14682930136480c026840f08af0f44131845e8823132c2b0440f8f920f521e3c0d5039605dc2b3823885df1574247856084270bbc109423985da378c6d7417782ee08e431081cb04720ed606a8f61078508e60bb80d50d1208e4167c60322ae180c14982cf0cb2026ca3986c10c8a176211cc0d506aa03540e5817703931a1c176837120ea45949c48a0b1526059427e82ed1bbe1a1c0e48c9b06624c5c24c86f48393116c8928487025a264a0bbc689047205dc301881f0526180c0e485d882ef05dc0e583c30471086e00e802f288a086a1bec5d9277a01344c2423982ee072c06a868904710c4e292922a84731a1c11c860305260b3e8b282630c06070c83a837105da04bc2ea8331152e013404493bd0f4a441a11cd1651e121344167417782ee3d8406a41778d12035411c81770232180c2ff837120ea0e8c14f85d90b1e196402a81c3043505de11c80d50b2219841b8912102ee0e7a11cc0d51e0208e47c78f9d06120c4ca298997214d08e606a837d0c0608e489082ed02ed0df6a2281cb01aa1a1c1da857f06fa0bb46f143b581aa3c040e883b50d1217642c691210cc203540bbca0b02ed0ed62ff80d50d1204c40ac887321ca1bfc1da857b0c850ed60e5868901aa04c40ac85ff22421a1ca22837d85da09ac33241cb81aa528c1b5856903960f4471d4369a27217621aac371073d072e9e585fb0d4603541aa92e50ba20dac0e5836909fe0dc49c4817f07464fdc926911c86d31a142b483638a0e0bb4272938886ab17ec35181cb0d124b942ec84110a0e035419cd38909ce4472167c8b51ad5072e4f881ca84730a4c31c83a483a31a8c9c48d8903c650c20e5c5fb0d4603540e5868905da4e242b4836b25ca17ec2ec8f0122e250c405f8e230bdd072e2fd8b6d0ad22d9c06a85fb224644840bbc2ed06e24e249c9928281b34e3c879817f1df5035606a80d90c42072c06a83c301aa072c0a680d90d124d8c0bb8b7f153605340f481d08397035406c85fb2155036606a81cb06aa0ce406c814d0c061a8c738868906ee08e4a0982cf111e196433e83038bb251ca06cc17706061a24531817703960c0c1aa80d5029a0ce41da8363072205a45bf86910fea1fec3f987fd0f1a1f2c3638ec10f6e0df41e38abd281e4d3c303829b035a442c318836901b210643aa80a4878f2ebc5d08b07173622ac5d394090c490df65938b9d114a2e5454f8ba317524ecc3124363973e2ecc5cb8bab176e50ec5d2435581aa072c0a686890c160ce60e580d507860c0e06a8503228a03540e5814d0d122a6c0e5830301aa05340f4817716fe07460e8833906b22c9c44a8b0686732a2c44a8a9083974f2c19c81cb01aa1a2420892e50b66176417bc569160a4e820e5c17706d60f1417b868901aa10440e88b7f03962dfc0bb836b078a0bdc19c868901aa10440e88fa10d120d8c1ac835483a32c0c1ac8a8c8397279c5d78b9b03a21a420bbc0d50396180c855837d029a502c0bb4239881e0a4a0bbc23902ee0df41e38a3d1496290452b8a3e881f062c91c43c78b56072a1dac60309fe39c40b088e3013624bc19e83d5076a26621bed3cb039705dc06a81cb07850d8e99483628397072c1e343638fea1e3474b8a7703a218220e5c33916fe19b434480d5039605dc346836b078a15a4a51823906c6103c1be88cd06b2289450d81d1143d103e28283d307a2321c01a848302ba2a021bec7f50f1a29341be8a1106b20744506437d8fea1e3474b81d114490ce606a81978bf649c20bbc0d50606065c25d81770c060df40a68e7106710df61be817781aa1a2417b814d15360bdc181823916fe05342078a11254605dc509440f964e28a40bb8a24878f08e4502419781aa140c8a2819686fb4e3406a419781aa0bdc0a685b501aa0bdc0a681e90472065c1e38a1304720bdc06a814d03d2065c1e38b7f112a4a8a0cbc40f01aa0df417b814d23e22dfc336868b0fea1f2c181819715e60c0c5bf866d0d161fd43e582f701aa05348f8837d081e065c1ac8ac115ae2bac1f585e10eb22b920cbc19716e22c9c2f0875916c5103e3f7837c878f2dfc593889514510df606a82f7029a07a41818b7f0cda1a2c3fa879d0f1a140c11c837d078e103c1ac81e90a06283c44a8ad9158a1484568440f964e150c23b88950a422cf21e3c84306b22d4c59c8b470a422c9a1bec0d505ee1e6c0a642f78bf6) (ReplayFast.packedGroup 6 0x4982452c68d1f422292455ced51d3122963358c2c8d9702e42f488db07f202fc86286ef0bae05642e8914724c24e4c75f912c8173431437785d702b232b437785d706761b2c05c93cb0299226e13c85c08d971bbc86285d702b232c437790c50ba2175c44d8337172230e45248bc70d9630aa44dc5ff05ae441c9ea864513ca3f32449c5d702b217448a385ff272621dc62a836b249a4afc05f81671e02365425848778afa21dc449803127964c7c0134893a20a0ffa43bcf3510524fd41fc46ef8bfe1bbc9ce8877107e0ffa447c21f043a00d2420c84100c921de43b84e7227121de2ff888f0b1a21dc447c5ff273a197c2b49441137521de2ff939d1ae2014c5f64863991604da23cc4fb09da11e42ae46ef8bfe215c21486ef249a15a49ef922290b3199410380ff1121215e9e890ed17d501ae067806a9087036c4be481f8afa199230fd0c3031d16e62e9947283f707ec30f8e47078617e42dc81590afa44e41bb85ef09fe3cd413783f90d9a23ea2dcd44303f6391c1e18159223a16e435a461f9c8e187a401d0a50c81187e0fd82030786187c3778f011122224c0ac41fb8bfe175c79c90ab0dde07ec51347f186ee452a1e9c45b07a20f4c65345718a3615c23f7c4a30956081a253c4a70942081a3f6c40323464aea144d42f05123b523ebc4091db63dfa3e9d4292315100e20a84031f011f2601f80652916033c6dd47bda08a2de23d2c14910ae050c679479b996e31da3bdca651a351dbe4f788b48ebf4bd4322475b920223d23abd45702921f5a3aac3ef017a0384172474d815a41ea391c2b51e2d1a7e33d869e8e232f1c4ee89591a222caa387c12d022e32146bb46e78fe20e92345ce2b084638ca342c1230e9d195e09587d50c1a0a9a327ce5311cd192e2a781ee8c73174c34e421384c6084a11ec60323ba08f46ae80ad19b90d268ee8e5b0691015602a859085df1a1c64282ef00691896301821f07a64ef2311c6030ada08742c8460b825a4962304c99b19b917962858f1d1e3117362e691348bc718cc3de93188bb3142478345cd9e363c62178c68705e10d9e08c8d671d5639243ea8367054d0806100823c8b7317a446d45b580a600d22d5c50b0b1f14ec8ad937e839738640e5457f8b16163402988be8ae7142c9a5405580aa326a2b0ca3706ae26222a1c50909610bc61788ce28a7b49041ff45298266200a290c5750ef113d67da8bd689e30bb41c2910089cb24942618b2289b70394061844305c1123e3af88c4890f0dc497d447981c2005a11cc4ff0cae08e223bc1010d5d11ce861813705ea0d2a237cfc1256e064222fce950b4238f222ec33b017111664d4835b132a26a222bc03102cd10462b78c9c859f0b3c9f4440f86ee485219ec4fd0679084e2b98212878f069c3b743b58552188a1bec0d726410c6616b8318866302c465d4057855e015a11cc23909e10c4e132889b17a62a1400d8a5b220a19849e3911e859f0d641ad899c85170cec1cf423980ee01ec27a402581aa072408983130ace026c5b6828b004a35341e88c850ace48c2012c1130ace0c4c04d860301aa1a145b681c916fe0bb48b890a71906013410582910526097c15b802505ca02ac11c8bf11bc60bb48b8868512e23afa11cc4530d0a0bb485382cf009a0f141988db71cda43540a7823886631a443fa878d1b510c4e0e48afe8227035408981c90d120c0e19f831285df04cc1e0411386620724177811316f60724089848d03921a2408982ef02b20cc44828603277a1a2408981c905de0564198890506fa1964181437d8d12044c0e48b7f0d221fec36387f50f1a035417682ef02b224144428603078a429c0468293056e0df423d863286fb1824160c3531789044e089943d01a9044e06a82ef0582072468e92010dce0f44089864f08b90d8e06688c685830b04301912305dd0b060e480d505da0df41b18b7f05822a9434887f31d821fd43e58a010f422a72160d32f1a4e2f445e782c1266d0df672382ee86c71954177433185de1a240ac881c86271a041c2892d17dd0bbe0e488c2824f049c47e421b8bde13a435b41cb8cbe267c9f741c981aa4bdc0bbc17709761a240e481cb02b20bbc10d862111fd086e0bb84bb0392072c344815904360bbe2db83130b61072e0e48177097603543448cad0c060b5c16a93bd21ca0a4403c81cb11fe0d8c0f541cb995a180c8ab8177039232b416b82b703962dfc167cbd1265e2af45e741eb88b60f446ea81d187a60f4422e41c9839207442828177097603547b0893f214644941e983d1022611720e8c1c901aa1a246568603051a0b3c70880790ace0cc46cd41c982ee2dfc34481d1039205dc06a868911fe180c1498371073e07ac1d141c982ee2dfc34481c903a323fc25d8f9d0b620d7c2848807179d07264d3817781aa4bdc0e481d10c4207240bb821b83960f0a0bbc1c903a214148a281c902ee1a240ac875b03a214140f4841083a31a240e4815901aa072c0bb81d10c064ef42d683c5056e2dfc176837122ca4e24a4c8723029e2ed410d917108a608e634887f50f1a1e74239823910ce4b8211ccc67187e3b1c629421b888e180c9de944504da04bc2ec9473130a00f401b839d09a229646768ebb1bca3ac475b82a901a6067c3ab41d18392072c1e181770d1207240ac875b01aa0744342856703d2)))) (q (q (ReplayFast.packedGroup 6 0x29c4418db90e5a387401c83631c5a0ee4458886d1b4a231c4668066918f38740e38e2f014e37e44638721119b1b64465c7891149231e07c90c30d0e12742528e310c6a23060a48d2e9163071c717877f114b22b471b43638072387403681c71c5e1064062840506c610f4138877f1c3621b40098da5068a389a441ce33034201b40e38e2f0832031441bc7b924ee1dfc269843d080a20da43bcd2f058f0b1c7164837896e38b23f7c1751ebe43422f6c5871bd5129e2548e2a858f05a40b68da501e64a9a0e3ce3701be334c01c80e3018a071c71884a71c660b1c03285bb89320dba163c5bb1c5610942538e3301ca387414e80df19a601b40718db9018a1b3c16387b9033636922ddc1c71c62129c2dac4951c65129e0e38e31094e039470e80df19a6038c6dc8427034249247c386d303af1c841b7849d04d238aa0e3c0e51c3a0a7406f8cd3007201b40718db9018a406436781c71c66109c0d087b8838f031407280df19a6038c6dc84a71c5200e480c81c70daa1c6436886dd0da6052c70e80af015a0b1c6d2816d0336204c315808103ae49247168e1b04da0e4c21284e921fa389c71583410bda17ac1dc8ee70b150b1e36886dd0d9e129c71480e51c3a0a7406f8cd3007201b40718db9018a0b1c6ad87b91c4e06746bd8085080e38b438281690c5616d2042c08504e216d61a28e1a858f10942108e2b247e38b20e3c6d70e761b4436e86d31c3a0a746fc8deb21e2010c80f82751a5e101c0b4816d058e38b46d281c701e6492498f84271c65129e0728e1d053a037c669803900da038c6dc80c5094e38ac21285b51c62406436786d10dae356c3dc86dd0e76389c0d0819b033a38cc6d28d7b0b7637ac80f8275038e37e416345bb81f2029c8428687063a1fbc65045b581c636e42da81a1033a38cc24c8d7a8b6b129c715842501ca387414e80df19a600e403680e31b72031405592490da616d47b5883706de21ac697813312bd16d60728e1d0a6b1ca42c38df8894f039470e829d01be334c01c806d01c636e406280af014e0ec477684a7092a12742488e331af60dbc21381a11ed64a7c6fc80e9040e16d2253c0af07623bb476880e51c3a0a7406f8cd3007201b40718db91c62052c29a84a91af6129c2108e2d1d9643b428d856f088e17442dd44a7833a0ec406280a71ed64a7c6fc80e9094e16d229ac0e31b7238c40a580e51c3a0a7406f8cd300da03140558e330a6a109c0d0905124ee05a40b684d312da3692435cdb906de05147ac8d2e90bf1dfc38980d10a7207741619324903b51143114811811a0a4a3a7c81109711afe69582471a7d1ace642832e8d53175c0ac463984aa1aca2f9c6bf0be5185612f828e8bf30f0c883817f21c514a622d85291315107e284841f1d5d042625784b108ce40aa083c1071346042458f410799822744083894c84af0eac20382571e96020a2dcc42d1b31168623d86a88ae32c4c49581d516b1137600e9322890f01c483e44118c2a0fc2134d06f07be39e42d08e288307060c97b85f9016e15a40ac85ef030644e49c484e7292217a48b2826906e2220c208446999ea23e2208c2ed1d7e45c41a486ca8307060c88443398d0e121a0c1c33906e24e24a4886a1016e104489190ab030605fc1d193f7239611a40128f3516bd11a649088ff09a2358ca278c0c88234e24a48837108d2059c00d82ed1bee3afc0188411105202dc40e4469945e4d52160c31b0e9d072601688e51289053e0a782c1186a0c6c2dc8b28829f23b40a78c3705822ca467589db186a2ff40e48469171e19b41bb868d0fea0d643ce8ab3279622141458c2f10c2305c42f834d07d61372234c14f25ee30da0a7cb2919d6276c0a788c12245053e59485b918422ff44358bc5058230d47d087f50e7e15c467589db185e0f0c10e821f029e305c27f8468829f3e843fa87cb0f3a142c1f58807243e445c1af8651029e2dac1a644699652085467589db1196058423494992226032c0f28b8f08624ea46448105069a3eec0ca45b9a79632e22b8c2c1004a30d21eecc8902c207921d0c4cf0ae10b064ab8b29074202dc16043a191620e841ad89db114a42aa1d0cb8f05d621dc61b88b1184216e4605810b0cf20d4c5e291e10c7230a4523822907420d7c15a88c71a5e142428581192222305a1d0c39f07424bd46978dad02321a8c8a283dc918f19c418094391e3d22c690485b98b720ccc47645b98b7230a45c7895726822acc3018b29279630bc2b2835b13b60f449388c0b182e11549a285ad0f16502461043d188b6133433c9421232a0f444e683ec8b732ca42b388b10b7232e2458cb29116223063018cb8916319dc2e9856724f24ce402983b10d36232c2488ca690ef21dc59448a58c420f7243bcac305810fde37785d707ee00944638b2a87ef431437785d702b217442e2807b0b0e22945958b2d14322c947d087fb0f8632b410f821d10ee08f446082ed18ae22c457c83f706da2c9a452c6ef0bae2294463d0c502b223161ad89dc914b1bbc86285d702b2229465688778dde161c86285d702b217442ff821d047a448443b92610171229686286ef0b8a174445287fb0f86161c2eb815900f60d6c4eb897f13be32b410f821d118208f41768c57116226e41fb836d13b123061a591012572009a458c0b90dde43142eb815910ee) (ReplayFast.packedGroup 6 0x134c27692bb1c59075e29c9035080605a498f8e2c8003010c7148003038e38bc0eb8e2b082e0b1c07d8499210a38c418e92a91c4e000466942c7808638a40e38e2f03ae38ac41187690dba00fc1d48253015e02ac056836f162e334c204830683af1254254890a8087071c7178007008505cea4f8e1a8087000c0e38e2f008605cc7188495093238ac6bd81d720023ba416341d7800604ec69780f512bd05ce0218003097605cc0a5890b029236e418e90331a5d05ce021800303ae05cc6bd41d7838e38bc0eb8db90a7203140ce861906470b1c00141d7800602bc05580ad162e334c39086cf0df2075c6bd82c7863e0d0c6d241d7800605ce18e80fb2109010e00180af015a029c713800119a6010c6dc8b5d1c3a0a6c0b981a5035236946bd82ed218505ce01c8e1d00da031429a8fe88087389c0cf800119a601b400181c71c5e031401c81d71c6214e40a590190d9e1b543dc871905420c941a38da48003071c71780c501ba036c70e8db90726067c0eb8e310d26010c000817283af12541dd8e2a808714e40a58ff72031000e0e38e2f0006001e20d8e368007010c66983231c62036c6dc814b038e38bc29c80dd1c3a000c684862d1c6d000e71b8003000e00041918e310086334c06d8db90296071c717853901ba38740eb829d115a4a7c3c18d7b1f0e12a41ec8e2a82e7052c0cf8d5b10bd010e1918e3103ae071c71780431c5205cc48592a9094d05ce0b980a7015e075c05682c71b722d7470e81c706c638ba021c173014e02bc0eb80ad058e36e45ae8e1d038e38bc02183638e421b643c482779fc638da021c173014e02bc0eb80ad058e36e45ae83231c62071c717890b029234bc07884ab0946405c31a804282e7029c05781d7015a0b1c6dc8b5d1c3a071c7178405081238b471483b3284e4afc3338da506c609dc0b987f886c70c8c71880a712160524697805106c603c434a43638156029c02880f110c50b1e01c83231c62075c0e38e2f0a7240640a586d10daa1b6436e87190f120c946d283631c520b1c202850e858f071c71780c501564a14041843d1a5e10541634363864638c401c90190db21e2436886dd038e38bc29c81d7015610242718403250a21da118c2311b490c8e2088cd3038e38bc1918e2b082e075c05780ad014e186c6dc8b5d1c3a18bc1f8804306c6029c05780ad1b722d7470e81c71c5e18f438183070e4a1b7a183c0a7015e02b45ae8e1d038e38bc06287db057e0c1c3c187259f0e208a31ec6d10dba09dc3ed40439c3a37ac4588fad008518be05380af03ae02b41918e2b0822186c6dc8b5d1c3a334c0e38e2f081238a431786d30e52161c458462f83ae104466981c71c5e101471684091c520ecc3338da5014e02bc05683231c56186c6dc8b5d1c3a105c24c8d7b0346492471b461b838e0eec71746119b4a143e7358e2c8823071c71781d7064638ac06d8db9077712647ea8d7a864712540ebc1c71c5e02bc05580ad1c6610640eb85370a6636e47188b1701c2334c70e82391c560c8c1f8849b09220eea1f8c1c71c5e031471a87290c5e460a191c1d7047238ac05580ad015e071c7178e330a6e36e458b8cd30a6638c42028e2d144620f48a34239815602b405781c71c5e38cc29b8db9162e334c01c80e11c3a0c8c71683f1087610247148e370766493414e83fb047214d431e42399c5e10247148e1d04ea09c403f8deb1c36014c10182390b0e22bc323898687e302ac05680af038e38bc29b8db9162e334c03680e11c3a10641f8826d04ea09c46f58e1b21fa38dc2ed829d0c5a092c7f1850f20921e1a1f8c0ab015a02bc0e38e2f0a6e36e458b8cd301c238743ed86df1f0e1b4c39488b110460d8e2c38e288647071c71785371b72038470e80ab015a02bc58b8cd308320eb41918913297e1b7a191c1c71c5e101406280ad04da09d41388deb1c3643f42ed83f10eee1d74369877f0e060afc21f41d79c6620dc71588a50012334a0aac039038a071c7178f870da61c8480c836f028a38c469780f1104602164af8e288013071c7178419018a38dc0428e1d01c236e40048e2d075a101421e87250f061e040eb87750821002671b80851c3a03846dc81c71c5e00241918ef70f061dfc0eb81f70c360552191c0851c3a03846dc81a1038e38bc20c80c5015e183c30887d71c52075c3d4851709a649320ebcf872951002601c8db9034201b40e38e2f083203140048f8d0d9e3e1c3909019028a38c469781d700a2120c89e408580da071c7178419018a02bc05582b7053a22b43c187810efe1b4c36e87b9002621b445881ab1c4e36941b18d7b007238b407c8085081204dc71483231c46081c44848a5906e38ac4528e32916337e4a5d8dea914b037470e81c71c5e229406d8db9038e38bc20c87830efe3e1c46692ed001120de41b88d31c6620dc4638e1d01c22394716809f038e38bc20c88b10d9e07dc7cb48e5838e38bc20c88e50f061b4c4638e1d01ba038466988b19b7200e4390901911611ca6394870291cb071c71780c5087a1014469ccd3119b037470e88c7853a38da41bc1c71c5e38cc3968cd301ba036c70e88a51b72071c71780c5106e052c458c36f1107127471848378f061dfc369800900020192396c1c71c5e38cc20c80c500da1cb46bd81ab106d1cb60e38e2f1c66106406280af015a)) (q (ReplayFast.packedGroup 6 0x1b943c4843f0c4e0b8414a82ab0f7206a40d28d7b1b4a458c8614071800636e402b8e27000e1024066806d00024cac03887810efe1e243ba8085014a0b8414a82ab0f72004c70d8e370352069471985df1af636943828e2c814b078c00380cd00da27fc71b82a90f72004c0d481a51c6635ec6d2851d272502160018db900ae389c03690050332002437840719f0210fc298862710b901ae70e8cd300d610243c1827680d7387420483c500da3e1c36987031bf201ac697804f010a208c7158071094a127492d40719af6242c03881ab0b69021669780f101e635ec6d281a300e3092c71b406b829204ec7188d7b10461274715404388120bf2001c1c502960dbc718849d000607141b7806b14de01ac0e2814b1c6216ec00181451a5e0dbc0788e6f0086334c03a80491935010e6d2868b1c5638cc0d080cf02da00e4078806f0002257c714906f04ae1da47c380431c5901ae0e2814b1c6216ec34580031c6606840a28d2f06de03c40678001036e13bc0388cd300da01ac0b481cf27260d142698e1b24ee0a8c71b4071830242ba035ce2b01e200e40358e2d12be38a440a840710d101ae03681b701e200044af8e2920de1da47c380438dba3e342718295194638ba001c2ed0006334c0e2814b1c6216ec71981a1028a34bc1b780f1019e3ec424e8e2b0d160214713806d20de3e1c7c68009855238da001c1c5029638c42dd8e3303420514697836f01e2033c02480f5037a06dc6d2849d1dea1a2c715806f1c4e012403a81690006083c01a83a707b23e1c7c6829b23763872001ce2b1c363d8ca6580111f0e0f62000c0a70156000c32e80091b72010c66980a502d200040a2886b1a5e012438740018086334c06e8e1d000238cc0048db9038e38bc062806b02aa386a035c1a10a6e106403882970e6a14441be87190da60774161806a82ab010c66980dd1c3a000471980091b7206840e38e2f0a6e106400186610cba198c062949f06823694713806f07263d6a052c04319a6037470e80011c6600246dc81c71c5e14dc20c80c5014a1c5c38d86d30f1252b471a81550f924d4c2f68e2882ab000c00480ab01eb0bb443540a58086334c0b980dd1c3a000471980091b7206840e38e2f0a6e000c06280ab03b607641c98e27063a21aa021c0011c6600246dc81c71c5e14dc20c80c5008610f43c086dd014a00e404140a581ea34bc0048db9014a02ac0b4816d0461010e0e38e2f0812010c71440f5838e38bc0008e33001236e429b8419018a01040ba83631c52010c7b78082808702940e38e2f015e10140aa4009800238cc05780ab015a2c5c0708cd31c3a03d469780090e16075c0218da5034e05bc076815083af002436f80ab015a02bc58b8cd3014a071c71790b9122638a40aad24d1c59002607a8d2f015602b40578b1719a6000471986d30e4204ec0a48d7b1c6212747158239001103d605580ad015e2c5c669803901c202940008e330006197433181c71c5e029c07a822f1b4a069c0aa81d7040a18d41d382b9115e08842c3826d1c52102485c876507950ae600180ab015a02bc58b8cd300da00e40708e1d038e38bc0008e330832233c14d82971c4e0d0470d41d7815602b40578b1719a601b401c80e11c3a071c71780011c6610646fc88c7119d05560708e1d015602b40578b1719a6071c717804f00a237e46f58e290e0609d47d690b8814b00040018663038e38bc26980a502aa369427986a103ae334c0b6816f1b7234bc0708e1d0572013c0288df91bd60a4c71482750812282215cc00309a602940aa8da503ae334c0b78d2f01ea00042ce904c83af000400184d302aa16746d280a502d2036c6dc816b1a5e03d46f44155838e38bc0008e330832000c05583431c4e0d1c17681ad1c36055466980dd01b638746dc87350a6e0e4c38c886b0ffd055600183431c4e0d1c1508e1b000238cc0d681c71c5e106406281d71c3a03846dc85370e5a532c0aa8e2a83af000c1a38e1b00e20d0c71382a1000238cc0d682b704e2071c71780011c66106400186610cba198c062803929ea1fac37e8df91c5a102442c8e28814b071c71780011c66106406282c719a601b40eb8db901c2387401c82bf0a6608e47188e2b060e12746bd80a52582369402183230102389c6c386da814b00e4036870b0e1a1b4c37080a50e060ae404043238686000a183c001047238ac71981c71c5e14cc71881ab093a35ea15fc2c719a6000471982bf013e1cb419142bf818a071c71780011c6610641638cd303ae36e40708e1d0a2a00e43d487a70f321b4c36e87850e06020415f844083af071c71780011c66106400180c50156071429b81a1060e389c0eb85150f5a1c6c1b781d886c710247b784e2860f000471981a1038e38bc29b81c5058e334c062830703b20dbc3b18e31093a0c8e0048e2a860f000471981a1038e38bc29b84190e2607dc28b86a71c6d0b1e0e38e2f000238cc20c80030156037406d8e1d1b7214dc0d0817303ae389c1c981db0e2607dc28a41d781f652020b9c1c71c5e000471980db1b7214dc06e8e1d018a35ec1b782fb11961c6a07fc2b31b49010e00186610cba198c13881728003000c0e38e2f008638a4000948b0d9e1b5436c87670df21d7438c8789104638ac24a84a91c6235ec191831f1c4e3694a4681a901fe34bc0eb8db9045e) (q (ReplayFast.packedGroup 6 0x45471480a51c5a3214042400d801a019c7178d7b000640047ea8ee9023f36e418f822f1b4900360388e3100ce38bc20b83d700060004418811f1af612c4293852301860a540068db901a61dac6de81a91b4a389c0bd83732665047e03890bf00a220c471880671c5e000407785390a6636e471981b5005240cc2918cd303ea03d406183790d6503be0018950813f208c0228409091d01c60338e2f0006027c0388916813f019c71784831c5211b4001803f29161b4438e83ce80e3120c7148003000210246698faf0092024c68790c080cf000c00080670892519c71986f50dda2722033c001104d0166a4d84c68017404439040098e42019466980d121623872001c001000636e40048e2f00ce38c44858149036234bc8198687001607d479388ff08b621fc7e6400b800636e40048e2f00ce242c71881491a5e40cc343800101e21ec4038816900b2393c2a78e331b4a002c6698039018e4eaca298e2904ae09bc71640718aaa153c22d887f2272146202cc33900b1019e0018db900020024717855700ce17740f74067800636e40048e2f0aae111c0b4800b19a600e4063806d001238bc0018db90c4e019c31f8e371c3a0a7403880810db61b8c39d82cb07223e5439981991bfe38ca038c26d04e209d470d81fb1bd5019e0018db9001238bc31d8e371c6a0084313800b19a6031c03680091c5e000c6dc85bd0b36290c45780571c4e0ed4719873305a62c3a005c067000636e400581871a5e062c0048e2f0002052401d8e310c7638ac22484470852415483f8e2d1c6e38d470e85970d55019e0018db90016061c69780091c5e155c0b6400b801238bc0018db90002002c0f785571c62242c0a480291a5d002e0018db9036201c46bd40098016019c00480031b72000404f81ef0aa638c485788c0813f019c00480031b7206cc0d8811f1af607c409d839f216234ba005c0670012000c6dc829f0002019c0018db901de047c0f6800b0132027c1c8800904da1a8c82282871c3a37e47e988b0823f000c6dc81b11af6019c485813b1a5e031626581188017019c00480031b720a7c00480d30722002c7158417208a1a8c6f58281050e0312077c0031b72000403381ef036235ec0048071827601c2033c00b1c56105c00480031b7200040c3817d031634bc6d280d3027605246bd8e310362019c0fa811f01de38a41d481731c4e0f640378f87235e38da0b9c18b00761a8c85a8253115e16146fc411f834e126471940ef8722034c351804d0002403c6f591d505ce0a04062ce1d1bf2416470d40678012000c6dc81871a5e052471880d302fa36940c5800b1c56105c000854d1c661a8c0d380671c52013480782e7012622c470e82810da6144470d40678012000c6dc817d1b4a061c69781491c62153471981a70a6200ec00580ed00de38ac03380c51c5a135c3f640c5800636e4004818b0d46034c0c38d2f02fa36940768169001638ac20b931d0f7a386c6fc8f6300ae389a033c3a901a6105c0338fe922ee1b646c987890882183c71b400b8012000c6dc800b00e33ebc697402980923ef2005c13b0292220c6bd4009801238a40148d7b001602fc485813b1a5e01c41d88eed07ce159ca14895e80e300247148029121635ec09d8d2f0906000c6dc800b035e36940da8e3319a638ac0388e2d07663a32038c4050e4d002e014890b001238a403880291af6334c0018db9000204ec697805100ae03140f683ef00b205a42a68da51c6603bc0058e2d07662fb2062c0031b7200247148071005235ec09d8d2f00ae120c02880c52236047a062c071000636e40148d7b000204ec69780571c4e06a466980cd03de05a40bd91671b4a03bc0628e330832002c7b18e2d1c3617ac13e83c2818b03340368001092a38ac20b8f631c360aac0808e371c5a0aa47b8918e8053000c6dc81b1018a3d646978029093a05b60a48e308053334c0018db9036203147ac8d2f0082430c6d2816f00e238ac014948f1c5900a60018db90362430c09b8031003600045f681b1026e00a4157839b16a228e433f8476818b334c0048e2900e203140b681691a5e0104066806d000636e40a48e31093a12647158e330d16523c716807b076605cc02b8e270d6606b415080530f7209cc8c441738d0e05cc1a292fa82e7000c6dc81950a0642d497d416d800636e40d88001067207b2062c2f1000636e403880091c52334c02880f5018a01e403d8e1b1c5a412c01c91851c6d055640a8e2a81eb00e402883b3076238b4715949d1de1031602880570d6502961df83b11c5a523c715408580f60144257881b284d01c6038816919a600e470e80851bd637e480f8fad295d0216038816919a6002471480391c3a033402985870e521b4436e862b0102386c1368fb880e300247148071010a35ec09d886f1a5d02160018db9000206c40f780851a5e132c083408581e2257a038ce3112160524a118d2e80d7033468380828013334c0018db900d6002402b94128013000c6dc80070812033403680571c4e01c413690b90dca1b743c48f81087e14c43138755001240140cc81b10dd235ec48582a1027609f46978dad0d4500260018db904da42e436d8e27000e077c0048e27019a01b43dc81a9034a35ec6d280f921860bb42774071800636e402b8e27000e1024066806d000201c40b484e30db6) (ReplayFast.packedGroup 6 0x37e495e406780ce000400481b280cf01341d980031ffa44fc23f9139292e019a009c0091a5e000c0098495093a38cc6bd81ab018a4a6a009c0131c5e10a40b684351b71004e0668e2b082e002469780410766000c80080650e1a1b3c3b383d90022071c6bd84991c66004c6d281a702de05420e7c0091a5e05d429b800c80270ecc71580cd00060024697804100ca105c367876707b200440e38d7b093238cc24990c31c56105c00180091a5e010406680650d9e1d9c1ef806d1c6e166c71a81cf1c4e0aa400941cf8af6418a0e3c00320023ba418f9299037336943338e3283674394940913e81eb0024697816f01da1b3c36887070dba03d40a94199885210d207ac0091a5e05bc00081a7034a38cc713843117622d4407a416d82da38ac0048d2f019e065436786d50ece1c640cc816902ea334c2e386c109da38a4345906e833310a40008449000614c42a581d9034238ca0cac0cf02e70024697803b000601920b6c0091a5e000c01d80cf0456033c0048d2f1b4a066c0b58429000600040ec813b8a62112208fc0091a5e05ac08f8e3082530024697870b2061047e0048d2f03360b3471780cf04ba38a476584d3056504762698eca822b002469780ed0846000c45c84d31d9638a44178a89209d028620283d5009a334a038c4410c5238da01cd48b1fba100a004c0710072002468e8118810700fc80c407180e2121408a407180e238bc01c86c119a6014400187210d9e1b5437c8761010611b408e80f101e635ec18f8da48107028471880090a62000c262407180e2020c08ace8d00721eaa041ce2b082e00e400485310002020c1d98e2d21ca334c0668405087a52fc3c1408388fa11b471580a11c6210dc0048531000613143cb8767102a38b4041851b11b5020e97c855e80e301c4717842b0002020a038c07119a6045401c8009023e1014716807b085e3b3c3ac8d9e823f000c39086d90f12031c0048531000e10f208ac11500e2334a08ac0f11af603cc6d281a301d2000c09480c59dd21b5439040a1801200e40624071800200e485740458e2e1b4ca454039808a38a401c8cd3030e36e40c08da5033600240b48531000600fc067822b03b1011601c8cd3030e36e40c08da5033605a40048001008a02842988003019e076438b87190da601c49a98dea80e351c472e827f0512387470d868b0e69011601c8cd3030e36e40c08da503360024298800302d238bc06b81d90e2e1b4c00093531bd6403c8914039801205a429880451c5200e46dc80711c5e003606380030e42003436a8e330e3226c2038c0711b4a00e46dc80c7008a38a400481690a62000c00081151c62152c2a88e33034202840ec85830bf6162438b8e35063623ac3e3859b0b9d045603b80c702d214c400180010e421b4436a86dd0e3207643b1819f1c66389c21681b914ea03d670d862b1c390286281842b010744e42254071807201f40048503277100e601c80451c5201440b48009000605ec6d280711af603c48198e4f010638bc07a8029080a3ff4716807b07fe4afc294811a8107031c29880030a9e3b2c7198e2d00160f1c26b8e2b052a20cc21581e080e3029400186cf0e4101160638009008a38c40418d7b02d214c400190911c5e155c6dc807105f5020e0228e31001205a42988003093238cc8488e2f0aae36e40d081d900e3045438b404582d201c46bd80451b4a12ec00485310006424440987211c5e38b436a84290e320c946dc854f20661a1c7118e4f096e12ba022c3c502d20024298800302f636e40228e2b0e421b3c36a87670e3207640508268808b05ec6dc804502d2002429880030002047c04186db0dc21d7438c81d9014206840cf8e331c4e10cc91f81b91c5a485ca6f411f8812047a052c707230d01c60228169014a1db4370807109c6020c715811f9c5e101c7168a23096e10ac004800114ce112a052c169001214c40018ee90e320c7c17d8da502f636e2038c3a907b2109471b40298e42031c846400d81ae000c39086d10daa1b7438c918f064a1842004c003000200a47148071001a36e40048e2f29161b3c3b386f9104638ac24e8d7b063e36940bd9326801300346dc80291c52000401f80a5023e38ac00486cf0ece41bc20984488013000c004411f8856113c077c5d710410036077800d023103be0148e29000605a40778e2f023e4244669411f82d207140008181031a369409d806f0336053c06b8003000200fca4583650d9e1b541c8871903b210e43dc829505760b9470e40ef838a0004067811f01de0634223813b84461a8a077c0291c5200fc0b4800301dd047e0148e29007e05a4001818101df334c077908e822b1b4c39040ef8002101c2ee874d194638b2052c071001a1342038ce31001a478447f4067922e38ba014c029001a514a014cf01001b000c4a8800d1c5602941d8847d00ce38bc0388e31005235ec00180010a7214cc6dc8e33086606d472b8eed01de369418f8ee90daa1c84669818703dd03be028807701e62f8a052c0671c5e01c471880291af611b40018e29217e522c36786f9013e14e408f409f8006522c042c6d50ec21312014c0711c62019c717800d1c5612a4719853301dd00360388e3100ce38bc236800300020f5c22d800d01e203bc29c85331b7238cc0da8029206612ac669882d03de027c01c800b02d2))))) (q (q (q (ReplayFast.packedGroup 6 0x38c40098e2d001234bc00180011c5e003429c8cd31c6e00ec01c90191a1238a4367862d009a1cac70e8093236a421c1368e1b1bd607f45164015802a38ca006c0091a5e05d40064015892a38ac0098e2d001234bc24c881500b235ea009c0150026010c2da40138026334c0208db9001234bc0ba800d02da0052021c0411b7206840098cd3001234bc0ba800d0852032400a8003000212746bd813b0fdd004e0218e2f008236e40098e29002a00246978045092a12647158d7b082e41bc02cceeb21a101160208db9008638bc06b80091a5e000c71981a10a6e406c0018013008a38a2021c0411b720054000842902da0ee425b949700d6415a020c015033201047174007817a38bc069800100b2389c0d48043000e2da4a658e1a808738d471780030085016671a8e2f00062d44021ce370c8e22bc314890e8083004c714800300821b3ca454041802638a400a87670df2208c0218e2a80270054033801319a5005600a8e3300f636940208cd31c620fa40008063013e03440678e2f1c3a36e42148085210e38ac02c81690316045483f844c80b3002469780030d820094714847100b220ba00ac431001234bc03d8da501da01046698e310006000403e8e29002a02540498169003e413c12e83f90de60264269905c802b0024697807d1c52011c218807b1b4a03b4037804119a6000c000826d018a007c02583f9288237ac26985db056636e4080829504c2386c0fe82590e5e1b4c00a948b075238bc0428e2a818b01f471484e908620024697807b1b4a03b40208cd31c62000c000809102d2413c3798707018a36e40c5914107fa1ae447184d302a6068c0d28d7b1c4e418c81540c5801234bc718807b1b4a03b4001904f0dee04a203ec04119a600048ea88252282509a03dc04119a600040628e3300f605a4865931e80f701f47178e31018a38cc21884ed249a38a40048d2f000601ec6bd80eb209e1bcc3b38823096e38aa03dc0c51c6610c403d800101f242141768381065d031603e8e2f07d2027e069806280fb027c27380010082334c214807d01224b6400f914107f501f6000804119a601f471983e902fa36e40678062813f00040208cd300fa38cc2148e31001234bc00185c7249a12dc1fc817d1c5238ac1d38db908e20a6203ec4ed0cce4f8400f8575220a024a020ce31001234bc000807d0082027c6dc80c902ea03140068e330852031c6d284ed03763b2c6518e2908e203346bd81390a624ae433f8772819b13b4214870507fa099c86a85410705031e04f8db9001234bc0ba800d1c6203b40cd81290dee0af408f8e290e2a3b2c38489e8813f38c403d80091a5e000c0638721013e36940b7825d01ea003408e8e28813f000c71880e91c561c84368871d07d2027c71980091a5e13b40668ecb1c520ea41e640e987d2027c71983b9038d03360048d2f02f20032062c3e9013f031c0314085800212dc1dc842f292e1124035c7bb2241018e7188e2d001234bc01d800300c638bc299841900ca342436786d50ec202140358e2908e2027a042c1f70ece10642998e2d000610bc7158e370c5252a42cf860d13da1324307868d0a260ebc4368f1280d738c40318e2f0a66106400180091a5e00ec03286cf0df21c046bd86d50ec201ec000924d09a644cc04280c3052a21b46d280f9288a22440354085801234bc0d881b701fe36e2031c001085211242988e31001234bc01d8003010a018c36a8761018a38a423884c4818b10a400483b31d9643b489980c500521eec2b49222818b0004a4a40858852002400080851d9644cc0629494810b14c471880091a5e00ec0018e2908e2021403240c5876600a43dd92230b0223aa030d01100c900a62c38deb00060004313863f1c3a37e471b80d1053a1bac36b873b0e3e0b24669826d23a9004600680091a5e010400187210ff21b3c36887671e9e00440148e370b8a16042e090ed1c5a018471593031da101861d6916c8053387402980091a5e000c43082030b12160484d80e918b617ba008c26d00a606ca006c00300220314029800d1c3a00a4457918104da06ca014c0110b0e0312006c11104da00440628053001234bc03080ed1b4a03a40068e2f019a010400180290e4210143698e2d0766316c33382031c66386c20c81cf1b720b8c71b8e27035a121a062c00d018a044600187f880c3004400680091a5e0104001806107661c843fc86d11e9e0444236906b018906ce1388fb91c350316136807d000203149b6827280d7009426440618006002469780411c5e38b42028028808712540a88e32802338bc00190911c51003671780cd001234bc0208003036638c40068e2908e2138c02186df00220182006c6271c5e00246978041001a38b4202841500d500360d98e310c4e38bc0048d2f0082000c0068e330a661064684400d836638c471781b91b7214e400641b983720ec40e3c07b00061c8425b866709a603d46d241b9836638c43138e2f019a0024697804100fa000c715841700d61014716807b076606e46dc81c70cce4afc6d284d301ea21020e3ce2f1c56105c7188627000638cc2998d088373105c0048d2f008201ac2028e2d019a000c29c87370f0a1c640ec8325034206e20d9ce2f001234bc0208003212238a40148405002638b20a8c0091a5e000c24e883b1af503166f580031c3a) (ReplayFast.packedGroup 6 0x2840528c3107d62ffa052c35b16a902762ff806910ae013c040803d014a027408c87531a2d02960348081009e17fc42b8959007a05140a5809d023215446b040a193fa27cc1f589e2813f25ac4bb409d8a021692027c5ff0c82009402785ff00d200f418d8745067e215c031886122ae1544729932f1d1d018e2ff8642809f01a4040804f00c64e8c0a64063804a17fc034804f0102018c9cc404f804a0564027815900d20c6c01e809d0ea2156404f89a71bad027e2ff912702b24e4c012849f040e103499e858a813b0564478404f809e4d4204ccd1f0b19025e0a680039856000c000409599a2091c66a408585da175203ac159014e01e418c8075003200ac110817711be23544738871113a215453d8880810302140404093855a0802042c08525660b5c46140858bfe448c65640818bfe4544322406585da019201ec093010a0cfc0348085010200f42c391390a0613ec28085550aa6210c2ff86450ba2357404980e119be07b408c805707fa06c466c80e7064e05344ae4093a27215542ff8645007a1404040857d00d2078c5ec82d3073601aca188738810317fc0408640810b17fc76b9314807b17fc01e85d7216644ea041d0a51da20ef42c8403d81063edc041805701c200f472381ed036a1ad42ff9157004a04643a98d43187100f62ff80810c8200f42bd808301c20b5c0f485ff22ae0094872807e807b020c1cd80810bfe448416b81e901c22db403485910b26357432c856b007a455c2a486b707fe2aec06a81190ea624d46a18c4e810717fc32280818bfe3b5a03fcbff156a277403f8c0d0bfe01ac4258b2a80fb08b44ef407b9e6a3ee4975407191ee23ca034d11d0ad217fc0388d65294601a427d8e4f02c60fd487184db08f101a603880690bfe448c7f08569096e01ec22191050a3e17c4326883f0ebe025c36586cd0802224c1cd8341072e01ac2af8e6f1146351c65e88f880f715a42ff83f9249a17a444d859080e315a4398911d14ce0fe49e585e880df0dd41d1406b803600c441486bc80d315a40c182ed0d0e199488280691c464472034c6cd0e61019e2cd885280cb0e049fc40638406382a030c14d271501661e180d92211011e0c982450087037c0214045960608a4512403b84be0dcc1a64029809203cc0c08116802f08a400040159a52091c69e4013a4f2391499c805320a50036a05814c80171814161880e8013290425f8a3c800f36841248da2800733645298229173100060098e33000238a4005800d1b72000c00381511dd21b54a45863b1c5d001e0008e29001234bc0018e312252001a009c0011c52002c0048d2f000612542508e310916001e238894c80030024697800b001a36e40098e2d00e6000c0008e370842005471780d3000e125424e8e331af6054407581ab0df63de454a91af090e1b7414a829d1c4e386c70e839b05ba09b413d891319a5001e00380151c5e000c71880171c6614cc4a84017802a38bc003800b076200346dc80131c5a00240018001036a12844a581ef232a0282003c0151c5e004c7168e3708420024697803b0a62000c00386271a11001e00b800b000e38dc9048fe107ca161c4a180250a19005e00a8e2f0016001c71b83b1002638b40048ecf217648049048fe10142161c0128b0516da23646264015800e002c000842b0052112a003c0071c5e002c76885672605001e71a80091a5e00ec00580131c5a000c20a80d300ca1b643c480071af612a424e80711c6614cc7184007800638d40048d2f0076034c03286cf0df21b4c21b8021001600346dc800125360c7c0d58da51c6610cc003801680170024697803b008a00540b480131c5a38ac1d6800d1b7201cc001800b102a027466987711e9e05f436c8da500d251e407680d10d76043c70e8217205a37ac02590a0808b38bc06980131c5a38ac40a87710db205ca00ace2b002638b40048d2f00060054717803b01a6018200ac015001a36e402285570a9e15547198047002638b40048d2f0006430c89290bb1b4a135c0934047801a36e4022854f000200540d881ed245600242ab869f0aaa34bc9a6912528b61a1c40c87d50ea60d7c1bc8ddb0d0a170c32b4045801a36e400a81b1000207ba01cd2a102cd00566bd8e2b002638b40048d2f000600ec40a876d0ee23ba436c89b32535004605286ce801b00343698194801b00540068cd3007238a40088e2f0a6e035c0d0800300021c5c0ec816921c900e600a80111c5e14dc0098e2d000600e2021c0a92075005600a8da500ee010c0db80131c5a00440048d2f0006000401d80cf00ca1b3c3b380fd052a030c21581548087002469780031af600ec067928900c9005600880131c5a002469784d7056500460098e2d001234bc71980151c62004420e8e2b0076406436786f9095243446bd40119c6e004471382a9033e005471880131c5a01cc0048d2f0076033c020cf3f2031004600a8e311c66004c71680091a5e00040e08041085a2d6c70d80111c52011c23883ab019e020c36886d30e3a0f242038cd300ea38dc243819b033a36946bd80f907024212008c0cf001234bc01d8e3303820004020842d16b6386c00a8e3120321b4436e804319a605d4040862b04da09cc70e8011055e3f1c71a40438d9e1cac0e08001085a2d6c70d801300ea51c42dc826d242e0a5412d4041802a)) (q (ReplayFast.packedGroup 6 0x2466fb8cfc8103196c10d40478b920c82008c5670c06084404c81c9149d002611a808300220d7c0048f171495002651d890d143234642d688850c424f2c5208a3f147a0024464850b02161362008c90d0022286404180b70101004650c8047148234640418a2b0022027499a8a4b0122024c51e4091808e290450c8a2b05d6020c33c8d190a0a133422d84b30242430c362914f0121027600880830cf2346404e8a3d0a0a133422d84891f6212ca04ec011143228ac0238a411a320d4c51883771496024e04b9111147d004650c80470022024c1a98a3106ee346450c88651cbe13fc1ac83dd140d024e51580471482286468c80830a4614ac51f8a4b1cee202c3c69409147a14149d790ab0b062132008c5091456011c5208a190106004425d84cd147a02740498f170a46292c51f8f1f22b2502204ec0471482286468c815b0a5a28fc52580979fd65022049c047148228641a98a310126219404b8ca506fe071452586710d59025e4328a411432042c1a98a310126030c0a7844f143234644328359140e323c1d1803b14760584117843b1a9d024e50c8d1910ca02b405580af16de1a3a008c093008e020c33c8d190ef61d5c0c4869b0d4600442c193ae80231d5c68c877b030e05ec0b480091b2236ac67280110e05024e02380830cf2286468c84a309520fb48ca8a3d00120a92023cd190106140c90484cf28f628c42d885b703d20ccc28f890d01261dec89190c3008d024e68c80831fc2292c904947b14620ccc5158671099e16dc21b85030b62146c28f81e91d42171433c846f22464154023814f068a185c2288a43148a15bc3b985f68123142c51f4083943202045248a191476020c5258091063608d4301835b12fe42ac8918885147a290451f88c908aa12f43cf91e281072924041831b012328649e5868e810729243528a1914763e843fd86c706b20d6c503897f0c064f2c0ac9123148a053ca248a4081030d4c518407f80fe053c5c18b931a460d6c54389b9279622142d68b8d170e501c5c4407f80fe348c1a98a87245e2dd203fc5d702b2332203bc2790c8501d663f8bac80e71594689407186be0a2a036c335283901ae168861480d30dc4042406582161e546c0404f966e18ca020c359124900fe3918016807b16dc2d884370bb1003e2ff912100d201946b48065009e00fc012857d0ba21714035800f00820d6c34887f50fe61f2c760803d05da41d4036821d043e22fa036d3610f420b3a01ec04f0b8a174401f806500d6003c020835d06b61a443fd87c3007a01b4536403d80d2013c01f85d7029a00f45a7406da6c235ac4d787e6801f0194027803f004a003c040803d00d212ec2af8443088a18fc25d83d700e201b41d1814d05da0d2c9c984b080e300ac00c884480db32241c0814c80d700fc040806927464c140a64041808201ac034803f23de0532035c065010248ac67b4065809e17442eb80648083013c2eb8159007e17442e289cf13be274c4eb83eb260d00fe02785d7007e1a940ac89dd00d2013c2eb803f0b8a1744615804100d6354460c83eb149202ec5c8406b809e175c2e8803f0d4a0564035868705da4e241b88d8d14162a4a035c357178d010602785d717fd00fe02785d717fe00fc12a804080cb140c1b44041809e175c2e88c2b00d21564040803d0bfe30646188c0d187215945958e4713ba043402084bb0abe111431f86af19ba196496c807e80832cac22a8f190f164d14474403f8ab2013c2eb85d11856003c040803d00d214c460c8c31181a29fc2b284550bce1f343e8878f0efa1e8c26f909f034e1b0c2058fa9086e12ec2af400f8ab2013c040803d001e00fc31f922d023200f4040804f001e00fc31f855f0bae127424d922d0ab21744049914700d2010400d8f01294201b45ec806b00ca19847d9833a80db0cfc17880968083013c2eb803d0102003c01f863f245a01048438ca9004a2f6419f87108083156402785d7007a0204007803f0c7e157c24e849b0aba1744049922d00d201045ec806506760e5c7d340659a8e23c2020d147067e351c0388cbd00ee50c405580bf00ca3b3c04b403f809e17442ac85d7010200f403485ff0c8a21cc04190a51fc215f400f81590122154423287ab007e2afc332833b25e212b41d28d470002053449d8c2b0452244201fc7ab11ae00fc9c98243197a01046e88e6711dd01064ee87d911f100fe19d83091f7d003e2ac804f0bae020401e806900ea157c2ad93e10c7e140c05280250b0e17d40078835013a37647528ea71d46398474e8ce70342109c14e803f00da0102007c09f00e602a474f8ce91d5237747568e63007e0eac20381a1083e125c00740a989824cbc60183eb17e502964ac8a7f013f37640a58ea280eb013c2eb803d014a01d4343867f067605646e58d8b027e11a203ac5ff0aa2156402785d7014a020425c927500d214f401e922d023201d401287531ab2345467d813f013d01d62eb811900ea041c6a2407588ce119429e833b067e48ac03a888f1b1e09aa052c0a50ab2013c2eb8fe102b20462052c559009e175c01e85ff22464e4c05280250152057c19d40a98ea63512052c57d1cde02946e58d451b4e05140b588f8814b0c3419d40a18cca3214423409d929e25541f5894a809f3a8404e803d010248b40278966813b391c027809d00d2) (q (ReplayFast.packedGroup 6 0x19942be80a480df4784793813720563d2405f9107089601bc8a2401d80f6430c8a380c7026e40ac7a480bd017e0f9c1de8739234e0072063c02f006220a4052c0cf072e2232043c0ab015e40a409b407b8036007ca36813680df157c2834043800a4784021879b073a012e12480d08087001c0028f27124a0d6c3ad40338cf21a6c8f08f271d9e0ec405a80bf086600cc02581370966235c42d8ebf0b0e010c067404b88ce12cc07d882a8067137402880f6800b19e4003800500de0ec402580332539012e8f0867900961a6a037d1e10cf21a6c793804f009734ec054814b1a1a0e742c380ce800b19e40038f27009602a40278d3b000a052c0a18d0d19e606c408480e30c95013e0648118800b19e434d91e11e4e34cc69d8d391a6a052c9548d0d000a0e7408480db019e16142a4404ba28e02a402590a507ce395c05f804f02323d646b6404f9a6634ec69c8d371a7a050c2998cf30fda430c26b8d02809700c40968d3b0296050c686902b19e5001e8f68006808b307425f8c06800f16bc0034043872e0d2a015c7a511690076517806e800f053c0038f2707a200740158c1d008635040528953180e042c25f8c2d0bca304a021cf270cf20f4400e888712a6301c0858bf9097e2c2c3c68851182500ae7f08f270cf21a6c00e81e90b6216dc28f83a100f6112c2d688ab01ca16143b78359123d00762d78b24800f47b401585951e4e19e41e88007009e086400e804327560fb40258e571eb212ca021c5950cf23c9c02192710bf61ae497f91470195010e0218f270b2a19e44238045010e12d42598e5707623cd41b583c2810f478479390c3031e02a404383a31e9220a406780c7028e22d2043ca2f01ba00f2022d1e11e4e0e640ef847303be47841cc8679218a20e200ec02b23da001c022838b0b2a01148f0867908ce198c32f8f2707a201ec04387d3023600745e5876f0151021e02283c30087010c2d8407b856a2dda021c51f0a0616dc351887d0896021c021404b817e28bc1f38808808b165433c846308ce198c32f8f2707a217ec4a180d70096011485380a906d61e6c9dd807a809717ec23184650cbe19e4793810911b617ba022c04b0b2239b402280a88097012c054861f0f35035e2fd86790fa6320c2c84007a796001c8f08397073a3c9c33c859507a2207411f80a90d621654793807f08f608a406c8e4a800f165479383d1103a480c06093cb000d0306301846508ce223c4088034800f165433c869b228a3c9c1e8881d047e02a400384b30182077c0de83a28183180c7ac813701f619942be8293116a033c0c581470449001e2ca86790d3622142d68f2707a2207411f8169018202fc295843310724bfc1f690c301f63c04332857d00fe11ec45a80cf0452001c71240c1910a43cc72f852f036a0e8a027cf270b2a19e434d83d10b8a02a40a78aa9150e08a402787410e7a1d0c3e180c10f260f6c3288ab10caa2ab425f8be6809f02a40858f27150e4ea410a8233009e2a9c22383c3155a2b2c2d984bf1c81030617586730e8e1ebc9a283050b4e114c0908316807b430c7ac81371b6a063a015d1ed005500ce0788779285100ae2ca802b1e4e00f401940a1872e1ac201ec1e7164616541e88447102e053ca128e4104522be2019c59500563c9c0198b27007a053c32a8b230bf6111ca1292711c8208a458385ab15f900f60a7803d0c1a2cb2027cf270a0607a40c88045a1861e6a01ec033164e00f433c869b0caa17144928b23163a08a4339843b008e082432987e30fd21d2c3e087b7060a16a4090814107ae150c29f40338b2a00ac33c869b0b8a478449280c100660d7c1cc8397014200f411487e71b821f140a082fe807b3c9c57c40338182165401586790d361714793803307460adc06b8e4b008a08a4583866f007a013c59187e10fbe1f2c76085e126fe0fa4284850b26222bf206bc03307460adc0608595005619e434d85c5124a3c9c06b85b10b6e142421b80d9008a08a4583866f26e103660a58dc081af03042e28925164612fc596814f0aca18cc3f187df0f823b042d1836d26fe0f5c4e18afa80674784060859500563c9c1ce81df03d200cc05040c18b2a181499840a19c96092473240338bb624942398b23097e16540198a3315f608a40a18d84806719e4282942108b6449441c817b067900ae33c8f270e4608fc15a824125ea0074015802f0066083405e80c107463e7481580a108c614bc1f384b081ab3af497983e081a70b5c1aa40c381861ac4157864481a327d44534007849e0924068800704ba37b2067ca79049e092469040c988b60fb2063cdb30292342a05dc1230d19002e2e4800a815324948ae80a927962552054c0c90152430405b80bb01a6033a05dc0c7029e02a430386050176256a069c0a9018e053c486882d0b92034a067c0d5218202a40678ac312b5035649b80c7029e2434054882d101a1f041ed80d3819a254a067c9370ce224941758603018e053c48680a9105a2b6c35180cd12a615943df8229201a13544a7835b09fe23e2066c5d30021031e06380c980822462063c0a9218203162eb922e81772b844a940a9924a25641ac891906a624f423485db0636180c891894b12a202a44ad81591f4205c40a740a9a28a4bdc19d80d8814b22140cb83c2813f0d4c50e409d8ade1482049c3b702b1) (ReplayFast.packedGroup 6 0x2c3203dc14d000500e601c80a100f500e60078039014344742f488dc813b1744893409b843a084a047c5031185022659194250a7502062fd856705da0e140409170810f048c05d866b1f42022400e80871fc2023c5744087810e023e0ab8088810f023c0918691017619ac7d08086811f4bdc0474095898602a2047c089003a2bfa044c1230d2202242469227011d024610f8024811f048c7d080890d22023c2608932811f048c7d08b4b02463e849d88089811202ec33581230d223e843448c5d024a0dec23a945f06b251ac1ad87dd05da0242044c1231f4204c45e78690810f32042618974807319fc982940506ee0d441e183870a5a059c9ee8038810b351c4ac4083a84a2ca2003d2f1000d01c602a845c80873cc42668005066900fe01f814f183600fc021807080f7003c48240719176324c60c40438d12010c0a788bb16423254609866b1bce0b5c04188010fe61d1c02a8b8705d608a40388300808729f40a78931287a053201fcc1b1642010c03d8dcf06ee1fc401f8c1501061ac4340867d170e2bd4609407b983600fc60c406f84aa1822021ccef15e2306c01f8c1b25ee116419d80428083172456e403f844e2ef497b8b21117600fc6098359019a2aaa01fcbbd000a253c01f8699170e2c840378c03021600242ca85c906b208a43918d3f15560464142914502d2360c6d68041256236fa01fcb870012507401f8c1280df2c841ad89d30c424fea034c5c914e5017e270802680b3502c0ac4055801e4e240c183710bf217fc16b9107035e21e4322404f9cd237341c98e548097075489a404986a62d0a021c05903d24e3a020c05f001100be9e5801d005e13340028674805f00bc00e800c805f188401740339922115c1a6402fa8164e2a014c6010dda2cec149402180f20084327401790e2005c4544003866e000a00ec2ed0d0e180c918801d006611840148133062a3d240e58d97010900a6176923118a200a423f914480530bb422d83f3246200cc014860308c200742b6802f0d0e0b7c52d833f025e01a2014c2ed005248c2019c2ed246200742b5845b07e600bc19f803320ea223a019c687038500a662884812289007617692310ad615b422d83f30c0600bc0148687078204cc8a285010a0a13f40ff803305de07444478625025e010402480d30039010617692310ada116c1f9802f0ad61a1c1e08133228a140401982ef0c4a223c0e88505026a180c0898055011207bc68787108067180c05380b508c211242c088b2805f180c01784cd05da116c91883f30b0211840f5402f899a0bb4343845b275e508489490bf0d423cc434d923109ba15f4305868707e604bc3bc8fc1010900a617685fd0d0e116c9188d2d0aee15d40149201006637dc88f84f104ca23844b78041006a00bc9ae40418036014c4fc93ef02cd00ce019802908b601049f78312808311fc8a040338052116c8ca913300664e4c88f4033813a48c200ec02503e20cfc00e80011b9236c46e68cc5048e101c52940298d0e48c42ba85fd08b637dc88f826501e600a431a8290805f17f422d8df7223e09942f9816102ca296c40d8053062500ae51b898903a6297200ec1cd120d005604a8251049a332a003cdc725ea0a32002c0090b5e001c33c869b000a041400a85872252041a00ac015020a19e434d8f27003a041c89490e5015604dc07d8042803b19e4082801d020d005608291e1002a0e74015802f0f3623c2017c02b23c200541cb86791e4e430c1a6834b0cc6198407d82f325fe451c04391a88057478400a83970cf23c9c30182910056430c131834b0cc6198407d92ff013601eca3b402ba3c219e434d86ff0c060a4412a8397056e04142e2801d054e04ac10586b11206195c2f14015a8fe0054082802f005623c2017d1e11e4e012c79386790066430c03c802f003600c407d89c70ad23262019d1e11e4e00cc86180408087119c415912880830d3c43d834c8067041433c801d1236333c158813d0081007622d8ec5225100568f08f2701a900168f08f2701aa19e434d80071e4e001400e80150066161402792ff008612d2027c08f08ce3c9c8f0804b1e4e19e402784b101521e6c06d85488067005479391e10cf2013c067839700664bfc331806f096213ac1a5406f819e47841cb8f27014100ce00d94a0802b3c9c8f08679009e00cc0528397073a47b403782d501464bfc05e8463017e517c225801510ea4e4c4b240158eb61e6c0df80150abe3caa051c89f01f60286861834a80df47b479391e10cf2013c01980a5073a1a6c9fb8a2f017a119c44f806f095e430c2bd857910ea028435180c909c20e8405180c6819315a49d3852f0a8e031e49a89ce817b4bfc09b84631d7e1e6c43a875a814b3c9c8f0839728260e7433c804f16e61a6c8f6857d00de223c5178137014901be2338cbe80673c9c33c804f0d36033c0198585017a031c25884af0cc601ba063c6791e4e013c0638829210a0292063c6790d3615f42c38f2716e6480c311821f193102f633c8f270a920422052c79b015101be33c869b1e4e478440f8467009740ac7a483a28067013c06780ab006604dc233804381f6207a019c04b0151007633c80071e4e0074096811907ce395c22d8922803b001c01986792252010c25284a91e4e478434d801d010e01ec861914709f201bc017803101f6)))) (q (q (ReplayFast.packedGroup 6 0x2ad200ac015003e0164656401f802a2a8a00dcb2b0a36148c2928527118a058427f803b03ca222a00cc019287a003200cd40b11320064006801b2946009479a8829003e13fc0b08eff047600d200fd40b0032006c3448337001a16cc00082f7072a2a741148a0480374f2c006401980362fbc00c884f05da0e14a058689004a02048e68e7480370064a05890528161a2404883028033489c00c801b0a064504006401ba8162bfa00cd2272816226400640178ace16f4829858a8023005401c8019002202fc00b40118022175c00785ff1b8900660088523002f4c542eb800f0bfe2a8432140118bfe006c30e80050bae005400b8e09001e0064010801f099a0b4c07791c90d2e0b6c37791270d46352c0084021872e208200fc5d70bfe200c24883f2802312e486180110a0e387c01e401d8ace16fa00dd31500320054366800f154100662eb8062802f007c79a8a51130900569e58002802326ec9ce84f88007000c1088055001e180c00b80190022198c32e866105da0bd47968099066a0f4c829869d14d5004600a8cd700aa000c10880170032180c008842d1676190a008c0030422015400b80150032335c52a931502b2005421980030422003c02a8017003200441a48509067e019c615831b029a007434388ff06ce1264196401980f2006401680b320ea008200ac0030422180c013907505da15fc2b58567002a00ac447401580060844301802705da41d42bf8567069215ac32f800f003a1a1c00b805504da164c01482d9005e00dc02680510036200ca2884b914c207d48a983110066002444b8015009e07e4054804903aa27ea027c19f164601241ad90668093042c35f824d04a23482019c00f0012225c5be81f9009215c40858353128100be3018027000641d410882ed0afe159c2b58c9b0057200c9ae40298c06000c2c985670ad60a4c5c2804d26ba326a013c055002e000c301802716da51cc32f86610cb215ac401874e804f005c01380031c85009e10f800304220154168827912e6198c32e86611e5a00841d884b9255e330a010c9730cc2197464c8c9101620e3a00bc01700aa50f40a6860300060cd4376939f1afa008448e4017800650f44428055168a0182001c0030afa4f2c01390e3002e017c6828a99068647a200bc5d72796009ca1e80030ba24bc402a8337029a30ac00b800f21c615f410e821f0c0600bc1c4867f0dda141c59d8c99070e2b7c64f808b051e0d043584027800615f410e821f00ae175c00193cb00aa05342e88587043a1aa411e83370002003c014802b043e180c019806b009e0e3c0e08027066100ce14188430066370a027c5d70ba2003c0388329009d01c62eb814d0ba20cdc000800f005200cc6e1863f009f0fdc03d403384921582015c5d10006161c10e86a9047a4f2c2eb8055043e003c03880ad015602bc16c83fd00560cdc0a6838f000200cc014827f00f63f34027402b80e2029c001857d043a087c01540718ba2000c2c3821d0d5208f49e5857d043e175c02a800f12fa01c405880bf0bba0ff4015807a80e3180c00186a912fa01ac2e88587043a08f49e585d700aa087c00781f300e20cdc0a6838f000200cc05c802904f2013e6e18249009d01c6001857d043a087c02bd07500570bb445f4029805200aa001c5d70006015ca1e81588007175c02a8337000500a6615807504522e040e989bc8007180c00785d10006090497a89a0800700942eb85d100060214438807102b20e240144071804a175c2e88071010b00046158229172101c601285d700aa1582001c003004a175c2e8800f000201d4038936302b2022c89c8f01031606340429085011a1bb4224408d95da091c5244071809a52846fc80088007175c02a80252716000c2e885d7004a30ac311823f00aa285c2b58337002e1964007860302b2022c89c808d030a063401a81030d5e519c29580c28007180c311836b052618fc50b856b0ba208fc01285d700aa0cac0014057804a175c02a938a809f28dc364804e80ab0154917807100ae1aa430186a317b2175c00782d70a0e024c0718b4e81270cec373407780fe2be2038d22f0bae1d140078bd90bba180c442887880af03141bb80708093166422f401b80360bb49e590750c062eeca1e800f180a27040ae86a90422449c0ac93d921c615ac1a4888f014a027a00dc9c10036012402b85ad1809015e176917117e21fd404387e12796180c02b91270b8a174c6348c4118da2884104405785da45c4301809c80930bb41a7926106be2fc400d87f5010e202c9e586031776012435492070126390c03b827b00ae49a472880a2812730ac51a91b2809328cc90391b30091006e17693cb0036270431b8de280370bb4301809b0036087c04988e1069e0a440468166812750f405085630136087c9e58bbb1382024c2d683531251028612a93cb0f9602845dd40a582fe225c0ea81f912c625a43098960813741d404d8c9b0ac60bb49e587cb177627040ae834f04aa02861a980a08147180c2eb8077130902865978b2723e62cfa04dc2ed279641d404d8025043a22fa04dc09b0cf613d204dc09b0f961e74176907517760d4c3328453165e2d0c593881d0aca11ac59f8b111d8d026e176860322e2024404d8b490ba6449a04dc3531775024604d856705da41d404888be80db01b45eb814d2796) (q (ReplayFast.packedGroup 5 0x2c2ca8011029e17241ac8ab7004e1834199869900fe08a406a8e4c804f000c008814f000a12ec0058015156e2aa430680a90216482455680271e322aac9388cac804f1e443638209154d002ea1e940b15fe502c0018011029e1a940048027110a00fc9e58d7500162ee457b8bc28017000c008814f00161d22013d40b11850096584860d0fca0b0c1af927f05da01a4593402186c22b8c004401f977210ec5df40158d4200548a28afe802b180c00a801f0bf62b9a00fc0150bf62c9a00dc011000500662678004802b1a848a285db000600142678926801b02dc001c0030bf600349e58002801b005400c8669001a000c57f80590caa053c00d8359155a007c555850b00420c3c3da4021801a000c00a8655012a2ab200fd2710019006e00692710032003457f8003002a016432a84e51e4a1ff43db8b23029e2c8428580888033000c00c93cb15fd0066001940b165a0d649e58ab6801b000c9e58cac8007005418d800d124e000c60f8b2706a60d6c5e189d928160154619814f17f63e8421d87fb0ffa1b1c3db863100321a9c9fe853a80330c6c40385090a16444460a40038006230ca05807d002a00344938003118601540a7831b1f421fec363944700320d6c007401980aa053c4ea9449139d000e00a8003029a021c3fd86c70032006c00f4003802a00344938003029e0024a05801b003e1f8c3fb808727da01da00fc015001a249c001814f184a300421d88d1063618c4402847b056e159c012821f043a18840608a4f0d06024401883e314d5006e00a800d124e000c0a78025043e087410a800902d20c6c7d08abd0c0e172c3fa87fb056e0b1416089490e7e1e743e586c724060d7c2849447191a016c20c862110ce003c2b98bf7183a304481f8ec928960ba4a2a82f8801f020c591400d802a0c6c007814f001a2c9c00f8aff195a502c00d401f8c06448c00a88c31346502c8908b2d1642455c3348cb526b202a2006c00f029e005418d835b06b2007c0138603004200340a68077224219b434687f50f96448c4ef89cf13a62af430388951d920adc037402786b2005418d943f195a502c0f48895156d008600a80870fea1f2c1ad8359003e003c0a786030b5a230ca05912122ca277c4e789d304aa181c764401f93b216b4558401b83d20e3200acb2b267e2cac4628b2b002a30c49e59432802b007c6118015029e176c1e1860317fe008400d8c1914fe501c90e8c39081e30aa00dc01f0bb60f0c00a814f00364c1493793110c7230e2010c01f0bb60f0c3e887a30042006c8884021803e308c5ff85db002a053c60c8a7f280e30e485591e308aa303200fccf90b5a) (ReplayFast.packedGroup 4 0x45c58007001600044508001180e2c940018005097630b460e8671002a49c4609850b0152042c04b940909b217341af878b06b20fa40e28ec1155e017488385a080170054855800a800f0004a0580071091002e00088a0800f000c02180150025000600580291ad2002401586130016006c00180b719e2009c0028595002a001c11480010d3200440a785c91c99006e461800b803600842ca800b004e00a40158003029e11ec004801f066600941a9802100061654014802b001611ec0a7801f0666005489192710061007e00180152246053c2238e8b001e0d4c05b801e80430054891802d0052006c0a7802b005e008401890ab00662fec5fa8bf7163a2fcc2b2850b08aa008c9bf40338006001425d800b0052165423d814f005600cc60a8c1f0a1650042c74033829e15940198c11008e0022019c565280e01cc5918c050f9a11543e7403197862ef45df940717710086010802a805f0054938402d8052006c0a7802b002a2e345c191231712501c9388b868057002c9f8802b001600a46198565002a000c9388b2d007e02dc85591231726303c6128455268a1e2ca0480a88057002c03e4029a796009e0138a7100162cb400180150022053c3068009008232b43ef927122463b045908b651645009e57f8003000a00242668003000a))) (q (ReplayFast.packedGroup 3 0x49e402985d30a8a004433d800b0616005a005c0530ace007411b82210c9215fa003c00702d20026461800d0009001e00a800724e2268a003c005001a0d4c01789be800b000c0048005001619dc00a85d30ace026499c83e30922001c4448ca6800f000c004800b002a39140039279042a0f1403b80a9000a12ec03280030016174c4268359116e03345544009801222f40058009001e01b42828013802a1a8a007c00908da2c240038bc90016000c2e98567287e000c008814f002a4f2c01891272446032a004c009000e518a004c00906a635cc338836107222bfc00180112796053c0078b27058613da005c0011092) (q (ReplayFast.packedGroup 1 0x5485580088003001c00280010006002c60e8b25180e304c054804528121e343d9943d016e30b40258bc08017000ca0e80030b5e00540018e45000a) (ReplayFast.packedGroup 0 0x400180190002023c00940018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35888 : (runProg 6 (evenMask 217) (s35888,get4 s35888 0) p35888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h36 h64 h76 h84 h90 h93 h100 h102 h107 h114 h119 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35888 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z5056,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1923,(R (R (R Z5662 u36 36) u100 100) u102 102),Z1923,Z1923⟩,⟨(R u126 Z2813 126),(R Z7522 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z268,Z4248,Z268,Z268⟩,⟨Z1112,(R Z5206 u90 90),Z1112,Z1112⟩,⟨Z2175,Z5846,Z2175,Z2175⟩,⟨(R u121 Z3057 121),(R Z7754 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4746 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R Z5323 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2386 126),Z7054,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3428⟩,⟨⟨Z683,(R Z4911 u84 84),Z683,Z683⟩,⟨(R u93 Z1590 93),Z5441,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u114 Z2596 114),Z7224,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3982 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5083 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R (R Z5690 u36 36) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2849,Z7584,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4322 u36 36) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z5244,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2226 107),Z6892,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3207 126),Z7812,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z493,(R (R Z4784 u76 76) u90 90),Z493,Z493⟩,⟨Z1384,(R (R (R Z5355 u36 36) u90 90) u100 100),Z1384,Z1384⟩,⟨(R u107 Z2433 107),Z7082,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3500⟩,⟨⟨(R u7 Z714 7),(R Z4939 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5472,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2632,Z7307,Z2632,Z2632⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4046 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),(R (R (R Z5131 u36 36) u84 84) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2055 u36 36),(R Z5715 u102 102),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2925 u119 119) u128 128),Z7623,(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4488 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1197,(R Z5265 u102 102),Z1197,Z1197⟩,⟨Z2258,Z6932,Z2258,Z2258⟩,Z3326⟩,⟨⟨Z553,(R Z4833 u76 76),Z553,Z553⟩,⟨(R u93 Z1484 93),(R Z5375 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2479 u64 64),Z7124,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3568⟩,⟨⟨(R u71 Z751 71),Z4981,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R (R Z5593 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2664 u119 119),(R Z7422 u119 119),(R Z2664 u119 119),(R Z2664 u119 119)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4139 u84 84),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1053,(R Z5185 u84 84),Z1053,Z1053⟩,⟨(R u121 Z2119 121),Z5780,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),Z7712,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4668,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1231 u84 84),Z5297,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2323,(R Z6996 u28 28),Z2323,Z2323⟩,Z3376⟩,⟨⟨(R u93 Z635 93),(R Z4863 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1560,(R Z5402 u90 90),Z1560,Z1560⟩,⟨(R Z2506 u128 128),Z7159,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3633⟩,⟨⟨Z788,(R Z5002 u102 102),Z788,Z788⟩,⟨(R (R Z1791 u3 3) u43 43),Z5629,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7481,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R (R Z5062 u84 84) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,(R (R Z5668 u36 36) u100 100),Z1937,Z1937⟩,⟨Z2828,(R Z7528 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z285,(R (R (R Z4268 u36 36) u90 90) u100 100),Z285,Z285⟩,⟨Z1121,(R Z5211 u102 102),Z1121,Z1121⟩,⟨(R Z2185 u122 122),Z5868,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3071,(R Z7760 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z453,(R Z4750 u76 76),Z453,Z453⟩,⟨Z1368,(R (R (R Z5340 u36 36) u90 90) u100 100),Z1368,Z1368⟩,⟨Z2401,(R Z7067 u119 119),Z2401,Z2401⟩,Z3443⟩,⟨⟨Z691,(R Z4919 u84 84),Z691,Z691⟩,⟨(R u93 Z1595 93),(R (R Z5447 u36 36) u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u114 Z2605 114),Z7244,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3998 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R (R Z5087 u84 84) u90 90),Z926,Z926⟩,⟨(R u71 Z2007 71),(R (R Z5699 u36 36) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2884,(R Z7589 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z319 71),Z4364,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R (R Z5248 u36 36) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2233 107),Z6896,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7827,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R (R Z4792 u76 76) u90 90),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1389,(R (R (R Z5360 u36 36) u90 90) u100 100),Z1389,Z1389⟩,⟨Z2441,Z7092,Z2441,Z2441⟩,Z3506⟩,⟨⟨(R u7 Z722 7),(R Z4944 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),Z5490,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2638,(R Z7358 u28 28),Z2638,Z2638⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4060 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u4 Z976 4),(R (R (R Z5136 u36 36) u84 84) u100 100),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5731 u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z2930 u128 128),Z7628,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4502 u36 36) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1205,Z5270,Z1205,Z1205⟩,⟨(R (R Z2267 u36 36) u43 43),Z6940,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3337⟩,⟨⟨(R u4 Z561 4),(R Z4837 u76 76),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5380 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2484,(R Z7133 u28 28),Z2484,Z2484⟩,Z3574⟩,⟨⟨Z762,Z4987,Z762,Z762⟩,⟨(R Z1734 u36 36),(R (R Z5597 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2673,(R Z7445 u28 28),Z2673,Z2673⟩,Z3801⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u36 36),(R Z4162 u84 84),(R (R u4 (R Z165 u3 3) 4) u36 36),(R (R u4 (R Z165 u3 3) 4) u36 36)⟩,⟨(R u93 Z1067 93),(R Z5191 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2126 121),Z5784,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3019 57),(R Z7735 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z387,Z4724,Z387,Z387⟩,⟨Z1235,Z5306,Z1235,Z1235⟩,⟨Z2332,Z7018,Z2332,Z2332⟩,Z3384⟩,⟨⟨Z652,(R Z4867 u76 76),Z652,Z652⟩,⟨(R Z1574 u29 29),(R Z5412 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z7170,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3644⟩,⟨⟨Z800,Z5016,Z800,Z800⟩,⟨Z1871,Z5636,Z1871,Z1871⟩,⟨(R Z2745 u61 61),Z7490,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z5070 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5680 u36 36) u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2834,Z7559,Z2834,Z2834⟩⟩,⟨⟨(R Z295 u102 102),(R Z4282 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1127 u94 94),Z5221,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 Z2217 107),Z6884,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7765 u28 28) u119 119),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z462,(R (R Z4766 u76 76) u84 84),Z462,Z462⟩,⟨Z1373,(R Z5345 u90 90),Z1373,Z1373⟩,⟨Z2417,(R Z7072 u28 28),Z2417,Z2417⟩,Z3449⟩,⟨⟨(R Z701 u94 94),(R (R Z4925 u36 36) u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1606,(R (R Z5452 u36 36) u100 100),Z1606,Z1606⟩,⟨(R (R u114 Z2611 114) u122 122),Z7261,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4012 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u3 3),(R (R (R Z5115 u36 36) u84 84) u100 100),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u71 Z2018 71),(R (R Z5703 u36 36) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7593 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4470 u36 36) u100 100) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R (R Z5254 u36 36) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2237 107),(R Z6900 u119 119),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z7838,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z531,(R (R Z4797 u76 76) u90 90),Z531,Z531⟩,⟨Z1393,(R (R Z5365 u90 90) u102 102),Z1393,Z1393⟩,⟨Z2454,Z7098,Z2454,Z2454⟩,Z3524⟩,⟨⟨(R u71 Z736 71),(R Z4949 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),Z5502,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,(R Z7401 u28 28),Z2648,Z2648⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u4 Z986 4),(R (R Z5141 u84 84) u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z2082 u100 100) u102 102),Z5761,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u57 Z2945 57),(R Z7648 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4512 u36 36) u100 100),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1212,Z5276,Z1212,Z1212⟩,⟨(R (R Z2294 u76 76) u100 100),Z6957,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3352⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4842 u36 36) u76 76) u100 100),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5393 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2491,Z7141,Z2491,Z2491⟩,Z3606⟩,⟨⟨Z773,(R (R Z4992 u36 36) u100 100),Z773,Z773⟩,⟨(R u114 Z1746 114),Z5612,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u114 Z2693 114),(R Z7449 u28 28),(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4184 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R (R (R Z5196 u36 36) u90 90) u100 100),Z1079,Z1079⟩,⟨Z2151,Z5788,Z2151,Z2151⟩,⟨(R u57 Z3031 57),(R (R Z7740 u28 28) u119 119),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4734 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),Z5310,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2342 u125 125),Z7038,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3390⟩,⟨⟨(R u30 Z658 30),(R Z4886 u76 76),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u93 Z1580 93),(R Z5416 u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u121 Z2547 121),Z7197,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3651⟩,⟨⟨(R Z807 u76 76),Z5020,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1894,Z5652,Z1894,Z1894⟩,⟨(R (R Z2767 u119 119) u125 125),Z7497,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3976 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z875,(R (R (R (R Z5076 u36 36) u84 84) u90 90) u100 100),Z875,Z875⟩,⟨(R u7 Z1986 7),(R (R Z5685 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2842,(R Z7566 u119 119),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z304 7),(R Z4304 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),Z5239,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2222 107),Z6888,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3117,Z7791,Z3117,Z3117⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4772 u36 36) u76 76) u100 100),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1377,(R Z5350 u90 90),Z1377,Z1377⟩,⟨(R Z2426 u43 43),Z7078,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3472⟩,⟨⟨Z705,Z4933,Z705,Z705⟩,⟨Z1638,(R Z5462 u102 102),Z1638,Z1638⟩,⟨Z2620,Z7293,Z2620,Z2620⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4034 u76 76),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z961,(R Z5126 u84 84),Z961,Z961⟩,⟨Z2038,(R (R Z5707 u36 36) u100 100),Z2038,Z2038⟩,⟨Z2916,Z7598,Z2916,Z2916⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4482 u36 36) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1183,(R Z5258 u102 102),Z1183,Z1183⟩,⟨(R u107 Z2241 107),Z6918,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3318,Z7849,Z3318,Z3318⟩⟩,⟨⟨Z547,(R Z4806 u76 76),Z547,Z547⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5370 u90 90) u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2472,Z7102,Z2472,Z2472⟩,Z3547⟩,⟨⟨(R u71 Z745 71),(R (R Z4954 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5587 u36 36) u100 100) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u119 119),(R Z7413 u28 28),(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4127 u84 84) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R Z5170 u84 84),Z1046,Z1046⟩,⟨(R u57 Z2093 57),Z5771,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2955 121),(R Z7693 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4584,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1224,Z5291,Z1224,Z1224⟩,⟨(R (R Z2316 u46 46) u61 61),Z6988,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3359⟩,⟨⟨(R u93 Z628 93),(R (R (R Z4847 u36 36) u76 76) u100 100),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5398 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2501 u128 128),Z7152,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3613⟩,⟨⟨Z780,(R (R Z4998 u36 36) u100 100),Z780,Z780⟩,⟨(R (R (R Z1787 u3 3) u36 36) u43 43),Z5616,(R (R (R Z1787 u3 3) u36 36) u43 43),(R (R (R Z1787 u3 3) u36 36) u43 43)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7468,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4204,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R Z5201 u90 90),Z1103,Z1103⟩,⟨(R (R Z2162 u46 46) u58 58),Z5829,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7747 u28 28) u119 119),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4739 u36 36) u76 76) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5315 u36 36) u90 90) u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2347 u125 125),Z7044,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3422⟩,⟨⟨(R u30 Z669 30),(R (R Z4905 u84 84) u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1584,Z5435,Z1584,Z1584⟩,⟨(R u114 Z2587 114),Z7204,(R u114 Z2587 114),(R u114 Z2587 114)⟩,Z3670⟩,⟨⟨Z811,Z5047,Z811,Z811⟩,⟨(R Z1919 u102 102),(R (R (R Z5658 u36 36) u100 100) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 Z2800 126),(R Z7512 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R Z5057 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,(R (R Z5664 u36 36) u100 100),Z1925,Z1925⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z7523 u28 28),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z269,(R Z4254 u90 90),Z269,Z269⟩,⟨Z1114,(R Z5207 u90 90),Z1114,Z1114⟩,⟨Z2177,Z5848,Z2177,Z2177⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7755 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z436,(R Z4747 u76 76),Z436,Z436⟩,⟨(R Z1364 u28 28),(R Z5324 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2390 126),Z7055,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3430⟩,⟨⟨Z685,(R Z4914 u84 84),Z685,Z685⟩,⟨(R u93 Z1591 93),(R (R (R Z5443 u36 36) u100 100) u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u114 Z2598 114),Z7225,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3986 u76 76) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R (R Z5084 u84 84) u90 90),Z917,Z917⟩,⟨(R u7 Z1995 7),(R (R Z5691 u36 36) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2850,Z7586,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z316 7),Z4350,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z5245,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2228 107),Z6893,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7819,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z496,(R (R Z4786 u76 76) u90 90),Z496,Z496⟩,⟨Z1386,(R (R (R Z5356 u36 36) u90 90) u100 100),Z1386,Z1386⟩,⟨(R u107 Z2438 107),Z7084,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3501⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4940 u36 36) u90 90) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5484,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2634,Z7309,Z2634,Z2634⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4051 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,(R (R (R Z5133 u36 36) u84 84) u100 100),Z969,Z969⟩,⟨Z2064,(R Z5727 u102 102),Z2064,Z2064⟩,⟨(R (R Z2926 u119 119) u128 128),Z7625,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4494 u36 36) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1200,(R Z5266 u102 102),Z1200,Z1200⟩,⟨Z2261,Z6933,Z2261,Z2261⟩,Z3328⟩,⟨⟨(R u4 Z555 4),(R Z4834 u76 76),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u93 Z1485 93),(R Z5377 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7128 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3569⟩,⟨⟨Z754,Z4983,Z754,Z754⟩,⟨Z1706,(R (R Z5594 u36 36) u100 100),Z1706,Z1706⟩,⟨(R Z2665 u119 119),(R Z7434 u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R (R (R Z4142 u36 36) u84 84) u100 100),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u93 Z1054 93),(R Z5186 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5781,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2963 121),Z7714,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4702,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1232,Z5303,Z1232,Z1232⟩,⟨Z2326,(R Z6997 u28 28),Z2326,Z2326⟩,Z3378⟩,⟨⟨(R u93 Z641 93),(R Z4864 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1563,(R Z5409 u90 90),Z1563,Z1563⟩,⟨Z2507,Z7163,Z2507,Z2507⟩,Z3635⟩,⟨⟨Z794,(R Z5010 u102 102),Z794,Z794⟩,⟨(R u107 Z1805 107),Z5630,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7483,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3882,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z5063 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5669 u36 36) u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2829,(R Z7529 u28 28),Z2829,Z2829⟩⟩,⟨⟨Z287,(R (R Z4272 u90 90) u102 102),Z287,Z287⟩,⟨(R Z1123 u94 94),Z5218,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2186 u122 122),Z5869,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7762 u28 28) u119 119),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z456,(R (R Z4755 u76 76) u84 84),Z456,Z456⟩,⟨Z1369,(R (R Z5341 u90 90) u102 102),Z1369,Z1369⟩,⟨Z2404,Z7068,Z2404,Z2404⟩,Z3445⟩,⟨⟨Z693,(R Z4921 u90 90),Z693,Z693⟩,⟨Z1597,(R (R Z5449 u36 36) u100 100),Z1597,Z1597⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z7250 u28 28),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4002 u36 36) u76 76) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z932,(R (R (R Z5090 u36 36) u84 84) u100 100),Z932,Z932⟩,⟨(R u71 Z2010 71),(R (R Z5700 u36 36) u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2885,(R Z7590 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z320 71),Z4367,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R (R Z5250 u36 36) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2234 107),Z6897,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7828,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z517 u3 3) u43 43),(R (R Z4794 u76 76) u90 90),(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨Z1390,(R (R (R Z5361 u36 36) u90 90) u100 100),Z1390,Z1390⟩,⟨(R u107 Z2444 107),Z7093,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3517⟩,⟨⟨(R u7 Z723 7),(R Z4945 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z5491,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2642,Z7366,Z2642,Z2642⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4074 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z977,(R (R (R Z5137 u36 36) u84 84) u100 100),Z977,Z977⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5748 u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u57 Z2939 57),(R Z7629 u119 119),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4504 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1206,Z5272,Z1206,Z1206⟩,⟨(R u107 Z2269 107),Z6946,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3339⟩,⟨⟨(R u4 Z564 4),(R (R (R (R Z4838 u36 36) u76 76) u100 100) u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5381 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2485,(R Z7134 u28 28),Z2485,Z2485⟩,Z3575⟩,⟨⟨Z765,Z4989,Z765,Z765⟩,⟨(R (R Z1735 u36 36) u50 50),(R Z5598 u102 102),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2675,(R Z7446 u28 28),Z2675,Z2675⟩,Z3803⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u36 36),(R Z4170 u84 84),(R (R u4 (R Z166 u3 3) 4) u36 36),(R (R u4 (R Z166 u3 3) 4) u36 36)⟩,⟨Z1072,(R Z5192 u84 84),Z1072,Z1072⟩,⟨(R u121 Z2128 121),Z5785,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),(R Z7736 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4730,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),Z5307,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2334,Z7031,Z2334,Z2334⟩,Z3385⟩,⟨⟨Z653,(R Z4881 u76 76),Z653,Z653⟩,⟨(R Z1577 u29 29),(R Z5413 u90 90),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7189,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3645⟩,⟨⟨Z804,Z5017,Z804,Z804⟩,⟨Z1879,Z5645,Z1879,Z1879⟩,⟨Z2755,(R Z7491 u28 28),Z2755,Z2755⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3911 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,(R Z5072 u84 84),Z859,Z859⟩,⟨Z1977,(R (R Z5682 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2836,Z7561,Z2836,Z2836⟩⟩,⟨⟨(R Z296 u102 102),(R Z4284 u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1128 u94 94),(R (R Z5235 u36 36) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 Z2219 107),Z6885,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3105,(R (R Z7768 u28 28) u119 119),Z3105,Z3105⟩⟩,⟨⟨Z473,(R (R Z4767 u76 76) u84 84),Z473,Z473⟩,⟨Z1374,(R Z5347 u90 90),Z1374,Z1374⟩,⟨(R Z2422 u43 43),Z7073,(R Z2422 u43 43),(R Z2422 u43 43)⟩,Z3469⟩,⟨⟨(R Z702 u94 94),Z4927,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1614,(R (R Z5453 u36 36) u100 100),Z1614,Z1614⟩,⟨(R (R u114 Z2612 114) u122 122),Z7283,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4020 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z942 u3 3),(R Z5117 u84 84),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u71 Z2021 71),(R (R Z5704 u36 36) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7594 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4472 u36 36) u100 100) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R Z5255 u36 36) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2238 107),Z6903,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7839 u119 119),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4798 u76 76) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1427,(R (R Z5366 u90 90) u102 102),Z1427,Z1427⟩,⟨Z2459,Z7099,Z2459,Z2459⟩,Z3525⟩,⟨⟨(R u71 Z739 71),(R Z4950 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),Z5503,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,Z7407,Z2649,Z2649⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4114,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u4 Z989 4),(R (R Z5146 u84 84) u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2083,Z5765,Z2083,Z2083⟩,⟨(R u57 Z2946 57),(R Z7650 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4524 u102 102),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1217,Z5285,Z1217,Z1217⟩,⟨Z2295,(R Z6961 u28 28),Z2295,Z2295⟩,Z3353⟩,⟨⟨Z621,(R (R (R Z4844 u36 36) u76 76) u100 100),Z621,Z621⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5394 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2493,Z7142,Z2493,Z2493⟩,Z3609⟩,⟨⟨Z774,(R (R Z4994 u36 36) u100 100),Z774,Z774⟩,⟨(R u114 Z1758 114),Z5613,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u114 Z2694 114),(R Z7450 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4187 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R (R Z5197 u90 90) u102 102),Z1082,Z1082⟩,⟨(R (R Z2157 u46 46) u58 58),Z5818,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),(R Z7742 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4735 u76 76) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5311,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2344 u125 125),Z7040,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3412⟩,⟨⟨(R u30 Z660 30),(R Z4887 u76 76),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u93 Z1581 93),(R Z5417 u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2548 121),Z7198,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3661⟩,⟨⟨Z808,Z5034,Z808,Z808⟩,⟨Z1897,(R (R (R Z5653 u36 36) u100 100) u102 102),Z1897,Z1897⟩,⟨(R (R Z2769 u119 119) u125 125),Z7499,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3978 u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z887 u50 50),(R (R (R Z5077 u84 84) u90 90) u102 102),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u7 Z1987 7),(R (R Z5686 u36 36) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2843,(R Z7568 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z305 7),(R Z4306 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),Z5240,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2223 107),Z6889,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7792,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4774 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1378,(R Z5351 u90 90),Z1378,Z1378⟩,⟨(R u107 Z2428 107),Z7079,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3475⟩,⟨⟨(R u7 Z707 7),Z4935,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,(R Z5463 u102 102),Z1640,Z1640⟩,⟨Z2623,Z7294,Z2623,Z2623⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4038 u76 76),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u84 84),(R (R (R (R Z5127 u36 36) u84 84) u100 100) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2044,(R Z5709 u102 102),Z2044,Z2044⟩,⟨Z2917,Z7601,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4484 u36 36) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1191,(R Z5260 u102 102),Z1191,Z1191⟩,⟨Z2242,Z6919,Z2242,Z2242⟩,⟨Z3319,(R Z7851 u119 119),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z548 4),(R Z4811 u76 76),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5371 u90 90) u102 102),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7103,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3550⟩,⟨⟨(R u71 Z746 71),Z4962,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R (R Z5588 u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u119 119),Z7418,(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4128 u84 84) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1047 u29 29),(R Z5171 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5772,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2956 121),(R Z7694 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4586,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1228,Z5294,Z1228,Z1228⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6992 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3372⟩,⟨⟨Z629,(R (R (R Z4848 u36 36) u76 76) u100 100),Z629,Z629⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5399 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2503 u128 128),Z7154,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3619⟩,⟨⟨Z782,(R (R Z4999 u36 36) u100 100),Z782,Z782⟩,⟨(R (R Z1788 u3 3) u36 36),Z5625,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2719,Z7469,Z2719,Z2719⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4206 u36 36) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R Z5203 u90 90),Z1105,Z1105⟩,⟨Z2164,Z5832,Z2164,Z2164⟩,⟨(R u121 Z3048 121),(R Z7750 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4741 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z5317 u90 90),Z1341,Z1341⟩,⟨(R u126 Z2377 126),Z7046,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3424⟩,⟨⟨Z679,(R Z4906 u84 84),Z679,Z679⟩,⟨Z1586,Z5438,Z1586,Z1586⟩,⟨(R u114 Z2589 114),(R Z7217 u28 28),(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3672⟩,⟨⟨(R u1 Z814 1),Z5049,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1920 u102 102),(R (R (R Z5659 u36 36) u100 100) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u126 (R u114 Z2803 114) 126),Z7516,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R Z5060 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,(R (R Z5665 u36 36) u100 100),Z1928,Z1928⟩,⟨Z2826,(R Z7526 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z270,(R Z4264 u90 90),Z270,Z270⟩,⟨Z1115,Z5209,Z1115,Z1115⟩,⟨Z2180,Z5864,Z2180,Z2180⟩,⟨(R u121 Z3059 121),(R Z7757 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,(R Z4748 u76 76),Z440,Z440⟩,⟨(R Z1365 u28 28),(R Z5325 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2393 126),(R Z7058 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3437⟩,⟨⟨Z687,(R Z4917 u84 84),Z687,Z687⟩,⟨(R u93 Z1592 93),(R (R Z5444 u36 36) u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u114 Z2599 114),(R Z7226 u119 119),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3988 u76 76) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,(R (R Z5085 u84 84) u90 90),Z922,Z922⟩,⟨(R u7 Z1996 7),(R (R Z5692 u36 36) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2851,(R Z7587 u119 119),Z2851,Z2851⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4355,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1146 7),Z5246,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2230 107),Z6894,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3211,Z7820,Z3211,Z3211⟩⟩,⟨⟨Z499,(R (R (R (R Z4787 u36 36) u76 76) u90 90) u100 100),Z499,Z499⟩,⟨Z1387,(R (R (R Z5358 u36 36) u90 90) u100 100),Z1387,Z1387⟩,⟨(R u107 Z2439 107),Z7086,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3503⟩,⟨⟨(R u7 Z719 7),(R (R Z4941 u90 90) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5485,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2635,(R Z7322 u28 28),Z2635,Z2635⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4052 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z971,(R (R (R Z5134 u36 36) u84 84) u100 100),Z971,Z971⟩,⟨Z2076,(R Z5728 u102 102),Z2076,Z2076⟩,⟨(R (R Z2928 u119 119) u128 128),(R Z7626 u119 119),(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨Z334,(R (R Z4498 u36 36) u100 100),Z334,Z334⟩,⟨Z1201,(R Z5267 u102 102),Z1201,Z1201⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z6936 u28 28),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,Z3333⟩,⟨⟨(R u4 Z557 4),(R Z4835 u76 76),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u93 Z1487 93),(R Z5378 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2481,(R Z7130 u28 28),Z2481,Z2481⟩,Z3570⟩,⟨⟨Z758,Z4984,Z758,Z758⟩,⟨Z1712,(R (R Z5595 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2666,Z7440,Z2666,Z2666⟩,Z3792⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u36 36),(R (R (R Z4144 u36 36) u84 84) u100 100),(R (R u4 (R Z163 u3 3) 4) u36 36),(R (R u4 (R Z163 u3 3) 4) u36 36)⟩,⟨(R u93 Z1058 93),(R Z5188 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5782,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7729 u119 119),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4704,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1233 u84 84),Z5304,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2328,Z7005,Z2328,Z2328⟩,Z3380⟩,⟨⟨(R u93 Z644 93),(R Z4865 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1571,(R Z5410 u90 90),Z1571,Z1571⟩,⟨(R u57 Z2518 57),Z7167,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3641⟩,⟨⟨Z798,Z5013,Z798,Z798⟩,⟨(R u107 Z1808 107),Z5633,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7484,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R Z5066 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5670 u36 36) u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2830,Z7535,Z2830,Z2830⟩⟩,⟨⟨Z290,(R Z4274 u90 90),Z290,Z290⟩,⟨(R Z1124 u94 94),Z5219,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2187 u122 122),Z5871,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7763 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z459,(R (R (R (R Z4756 u36 36) u76 76) u84 84) u100 100),Z459,Z459⟩,⟨Z1370,(R Z5342 u90 90),Z1370,Z1370⟩,⟨Z2409,Z7069,Z2409,Z2409⟩,Z3446⟩,⟨⟨Z696,Z4922,Z696,Z696⟩,⟨Z1598,(R (R Z5450 u36 36) u100 100),Z1598,Z1598⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z7252 u28 28),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4004 u36 36) u76 76) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,(R Z5094 u84 84),Z935,Z935⟩,⟨(R u71 Z2012 71),(R (R Z5701 u36 36) u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2888,(R Z7591 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4422 u36 36) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R (R Z5251 u36 36) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2235 107),Z6898,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7829 u119 119),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R (R Z4795 u76 76) u90 90),(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨Z1391,(R (R (R Z5362 u36 36) u90 90) u100 100),Z1391,Z1391⟩,⟨(R u107 Z2446 107),Z7096,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3519⟩,⟨⟨(R u7 Z725 7),(R Z4947 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),Z5492,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,Z7398,Z2643,Z2643⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4076 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u4 Z980 4),(R (R Z5138 u84 84) u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2080 u102 102),(R Z5750 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z2940 57),(R Z7632 u119 119),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4506 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1207,Z5273,Z1207,Z1207⟩,⟨(R u107 Z2271 107),Z6953,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3341⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4839 u36 36) u76 76) u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5390 u90 90),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2487,(R (R Z7136 u28 28) u119 119),Z2487,Z2487⟩,Z3577⟩,⟨⟨Z770,Z4990,Z770,Z770⟩,⟨(R (R Z1736 u36 36) u50 50),Z5609,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨Z2684,(R Z7447 u28 28),Z2684,Z2684⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R Z5193 u90 90),Z1076,Z1076⟩,⟨Z2136,Z5786,Z2136,Z2136⟩,⟨(R u57 Z3022 57),(R Z7737 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4732,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5308,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2336,Z7032,Z2336,Z2336⟩,Z3386⟩,⟨⟨Z654,(R Z4884 u76 76),Z654,Z654⟩,⟨Z1578,(R Z5414 u90 90),Z1578,Z1578⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7192 u28 28),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3647⟩,⟨⟨(R Z805 u76 76),Z5018,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1885,Z5648,Z1885,Z1885⟩,⟨Z2764,Z7493,Z2764,Z2764⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z3927 u36 36) u100 100),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z864,(R (R Z5073 u84 84) u90 90),Z864,Z864⟩,⟨(R u7 Z1981 7),(R (R Z5683 u36 36) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2838,Z7562,Z2838,Z2838⟩⟩,⟨⟨(R Z297 u102 102),(R Z4294 u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1129,(R Z5236 u102 102),Z1129,Z1129⟩,⟨(R u107 Z2220 107),Z6886,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3106,Z7780,Z3106,Z3106⟩⟩,⟨⟨Z484,(R (R Z4768 u76 76) u90 90),Z484,Z484⟩,⟨Z1375,(R Z5348 u90 90),Z1375,Z1375⟩,⟨(R Z2423 u43 43),Z7075,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3470⟩,⟨⟨(R Z703 u94 94),Z4929,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5460 u102 102),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2613,Z7288,Z2613,Z2613⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4022 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z943 u3 3),(R Z5119 u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z2024 u119 119),(R (R Z5705 u36 36) u100 100),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7595 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4474 u36 36) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R (R Z5256 u36 36) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2239 107),Z6905,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),Z7843,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4800 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5368 u90 90) u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2461,Z7100,Z2461,Z2461⟩,Z3545⟩,⟨⟨(R u71 Z740 71),(R Z4951 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),Z5505,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,Z7409,Z2655,Z2655⟩,Z3760⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4116,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1023,(R Z5153 u84 84),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z5766,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),(R Z7691 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4548 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,Z5288,Z1222,Z1222⟩,⟨Z2306,Z6969,Z2306,Z2306⟩,Z3355⟩,⟨⟨(R Z624 u29 29),(R (R (R Z4845 u36 36) u76 76) u100 100),(R Z624 u29 29),(R Z624 u29 29)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5395 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2495,Z7146,Z2495,Z2495⟩,Z3610⟩,⟨⟨Z777,(R (R Z4995 u36 36) u100 100),Z777,Z777⟩,⟨(R (R Z1760 u100 100) u102 102),Z5614,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2697,(R (R Z7452 u28 28) u119 119),Z2697,Z2697⟩,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4188 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R Z5198 u90 90),Z1088,Z1088⟩,⟨(R (R Z2159 u46 46) u58 58),Z5819,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3045 121),(R Z7743 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4736 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5312,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2345 u125 125),Z7042,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3413⟩,⟨⟨Z663,(R Z4897 u76 76),Z663,Z663⟩,⟨(R u93 Z1582 93),(R (R Z5431 u36 36) u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2550 121),Z7200,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3663⟩,⟨⟨(R Z809 u76 76),Z5038,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1911,(R (R (R Z5655 u36 36) u100 100) u102 102),Z1911,Z1911⟩,⟨(R Z2770 u125 125),(R Z7500 u119 119),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3979 u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z897 114),(R (R Z5078 u84 84) u90 90),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u7 Z1990 7),(R (R Z5688 u36 36) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2847,(R Z7578 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R u7 Z306 7),(R Z4308 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z5242,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2224 107),Z6890,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7797,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4777 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1379,(R (R (R (R Z5352 u36 36) u90 90) u100 100) u102 102),Z1379,Z1379⟩,⟨Z2429,Z7080,Z2429,Z2429⟩,Z3489⟩,⟨⟨(R u7 Z710 7),Z4936,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,Z5469,Z1649,Z1649⟩,⟨Z2629,(R Z7297 u28 28),Z2629,Z2629⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4042 u76 76),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z966 u84 84),(R (R (R Z5128 u36 36) u84 84) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2052 u36 36),(R Z5710 u102 102),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2920,Z7603,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4486 u36 36) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1193,(R Z5263 u102 102),Z1193,Z1193⟩,⟨Z2254,(R Z6922 u28 28),Z2254,Z2254⟩,Z3321⟩,⟨⟨Z550,(R (R (R Z4826 u36 36) u76 76) u100 100),Z550,Z550⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5372 u90 90) u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7104,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3563⟩,⟨⟨(R u71 Z748 71),Z4964,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R (R Z5590 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2662 u119 119),Z7419,(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4131 u84 84),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1049 u29 29),(R Z5176 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2115 121),Z5773,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2957 121),(R Z7695 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4642,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),Z5295,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6993 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3373⟩,⟨⟨(R u93 Z631 93),(R (R Z4857 u76 76) u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5400 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2504 u128 128),Z7155,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3620⟩,⟨⟨Z783,(R (R Z5000 u36 36) u100 100),Z783,Z783⟩,⟨(R (R (R Z1789 u3 3) u36 36) u43 43),Z5627,(R (R (R Z1789 u3 3) u36 36) u43 43),(R (R (R Z1789 u3 3) u36 36) u43 43)⟩,⟨Z2731,Z7470,Z2731,Z2731⟩,Z3825⟩⟩,⟨⟨⟨Z247,Z4226,Z247,Z247⟩,⟨Z1106,(R Z5204 u90 90),Z1106,Z1106⟩,⟨Z2171,Z5836,Z2171,Z2171⟩,⟨(R u121 Z3055 121),(R Z7752 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4743 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z5319 u90 90),Z1358,Z1358⟩,⟨(R u126 Z2380 126),Z7049,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3425⟩,⟨⟨Z680,(R Z4908 u84 84),Z680,Z680⟩,⟨Z1588,Z5439,Z1588,Z1588⟩,⟨(R u114 Z2590 114),Z7222,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3677⟩,⟨⟨(R u1 Z817 1),Z5052,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1921 u102 102),(R (R (R Z5660 u36 36) u100 100) u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u126 Z2807 126),Z7518,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5061 u36 36) u84 84) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R (R Z5667 u36 36) u100 100),Z1931,Z1931⟩,⟨Z2827,(R Z7527 u28 28),Z2827,Z2827⟩⟩,⟨⟨Z284,(R (R (R Z4266 u36 36) u90 90) u100 100),Z284,Z284⟩,⟨Z1118,(R (R Z5210 u36 36) u100 100),Z1118,Z1118⟩,⟨(R Z2183 u122 122),Z5866,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7759 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z452,(R Z4749 u76 76),Z452,Z452⟩,⟨(R Z1366 u28 28),(R Z5326 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2396 u102 102),Z7062,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3441⟩,⟨⟨Z689,(R Z4918 u84 84),Z689,Z689⟩,⟨(R u93 Z1594 93),(R (R Z5446 u36 36) u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u114 Z2602 114),Z7227,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3990 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,(R (R Z5086 u84 84) u90 90),Z924,Z924⟩,⟨(R u7 Z1997 7),(R (R Z5698 u36 36) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2878,(R Z7588 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z318 71),Z4362,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5247 u36 36) u100 100) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2232 107),Z6895,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3231,(R Z7822 u119 119),Z3231,Z3231⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4791 u76 76) u90 90),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1388,(R (R (R Z5359 u36 36) u90 90) u100 100),Z1388,Z1388⟩,⟨(R u107 Z2440 107),Z7091,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3505⟩,⟨⟨(R u7 Z720 7),(R Z4942 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,Z5487,Z1659,Z1659⟩,⟨Z2637,(R Z7355 u28 28),Z2637,Z2637⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4058 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u4 Z973 4),(R (R (R Z5135 u36 36) u84 84) u100 100),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5729 u102 102),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R (R Z2929 u119 119) u128 128),Z7627,(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z4500 u36 36) u100 100),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1203,Z5269,Z1203,Z1203⟩,⟨(R (R Z2266 u36 36) u43 43),Z6939,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,Z3335⟩,⟨⟨Z559,(R Z4836 u76 76),Z559,Z559⟩,⟨(R u93 Z1490 93),(R Z5379 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2482,(R Z7132 u28 28),Z2482,Z2482⟩,Z3572⟩,⟨⟨Z761,Z4986,Z761,Z761⟩,⟨Z1730,(R (R Z5596 u36 36) u100 100),Z1730,Z1730⟩,⟨Z2671,(R Z7444 u28 28),Z2671,Z2671⟩,Z3795⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u36 36),(R Z4150 u84 84),(R (R u4 (R Z164 u3 3) 4) u36 36),(R (R u4 (R Z164 u3 3) 4) u36 36)⟩,⟨(R u93 Z1064 93),(R Z5189 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5783,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3018,(R Z7734 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z386 u68 68),Z4716,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1234 u84 84),Z5305,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2330,Z7016,Z2330,Z2330⟩,Z3382⟩,⟨⟨Z647,(R Z4866 u76 76),Z647,Z647⟩,⟨Z1572,(R Z5411 u90 90),Z1572,Z1572⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7168,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3642⟩,⟨⟨Z799,Z5014,Z799,Z799⟩,⟨(R Z1814 u100 100),Z5634,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7485 u119 119),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z5069 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5671 u36 36) u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2832,Z7555,Z2832,Z2832⟩⟩,⟨⟨Z294,(R Z4276 u90 90),Z294,Z294⟩,⟨(R Z1126 u94 94),Z5220,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u107 Z2216 107),Z5872,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7764 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z461,(R (R Z4765 u76 76) u84 84),Z461,Z461⟩,⟨Z1372,(R Z5344 u90 90),Z1372,Z1372⟩,⟨Z2411,Z7071,Z2411,Z2411⟩,Z3447⟩,⟨⟨(R Z699 u94 94),Z4924,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1604,(R (R Z5451 u36 36) u100 100),Z1604,Z1604⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z7253 u28 28),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4010 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u3 3),(R Z5095 u84 84),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u71 Z2016 71),(R (R Z5702 u36 36) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2897,(R Z7592 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z322 71),Z4464,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R (R Z5253 u36 36) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2236 107),Z6899,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z7837,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R (R Z4796 u76 76) u90 90),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1392,(R (R Z5363 u90 90) u102 102),Z1392,Z1392⟩,⟨Z2451,(R Z7097 u28 28),Z2451,Z2451⟩,Z3521⟩,⟨⟨(R u71 Z733 71),(R Z4948 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1674 1),Z5493,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2647,Z7400,Z2647,Z2647⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4082,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u4 Z982 4),(R (R Z5140 u84 84) u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2081 u100 100),(R Z5752 u102 102),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2941 57),Z7639,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4510 u36 36) u100 100),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1210,Z5274,Z1210,Z1210⟩,⟨(R u107 Z2274 107),Z6955,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3351⟩,⟨⟨Z599,(R (R (R Z4841 u36 36) u76 76) u100 100),Z599,Z599⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5392 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2489,Z7140,Z2489,Z2489⟩,Z3579⟩,⟨⟨Z771,(R (R (R Z4991 u36 36) u100 100) u102 102),Z771,Z771⟩,⟨(R (R Z1738 u36 36) u50 50),Z5610,(R (R Z1738 u36 36) u50 50),(R (R Z1738 u36 36) u50 50)⟩,⟨(R (R Z2690 u36 36) u50 50),(R Z7448 u28 28),(R (R Z2690 u36 36) u50 50),(R (R Z2690 u36 36) u50 50)⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4176 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R Z5195 u90 90),Z1077,Z1077⟩,⟨Z2145,Z5787,Z2145,Z2145⟩,⟨(R u57 Z3029 57),(R Z7738 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4733 u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z5309,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2339,(R Z7033 u119 119),Z2339,Z2339⟩,Z3388⟩,⟨⟨Z657,(R Z4885 u76 76),Z657,Z657⟩,⟨(R Z1579 u29 29),(R Z5415 u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2544 121),Z7193,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3649⟩,⟨⟨(R Z806 u76 76),Z5019,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1893,Z5649,Z1893,Z1893⟩,⟨(R (R Z2766 u119 119) u125 125),Z7496,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3974 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z866,(R (R Z5075 u84 84) u90 90),Z866,Z866⟩,⟨(R u7 Z1984 7),(R (R Z5684 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2839,(R Z7563 u119 119),Z2839,Z2839⟩⟩,⟨⟨(R Z298 u102 102),(R Z4300 u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1132 7),Z5237,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2221 107),Z6887,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3107,Z7787,Z3107,Z3107⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4771 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1376,(R Z5349 u90 90),Z1376,Z1376⟩,⟨Z2425,Z7076,Z2425,Z2425⟩,Z3471⟩,⟨⟨(R Z704 u94 94),Z4932,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1637,(R Z5461 u102 102),Z1637,Z1637⟩,⟨Z2619,Z7290,Z2619,Z2619⟩,Z3725⟩⟩,⟨⟨⟨Z35,(R Z4030 u76 76),Z35,Z35⟩,⟨Z958,(R Z5125 u84 84),Z958,Z958⟩,⟨Z2030,(R (R Z5706 u36 36) u100 100),Z2030,Z2030⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7596 u28 28) u119 119),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4476 u36 36) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,(R (R Z5257 u36 36) u100 100),Z1182,Z1182⟩,⟨(R u107 Z2240 107),Z6906,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3263 u119 119) u125 125),Z7844,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4801 u36 36) u76 76) u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5369 u90 90) u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2463,Z7101,Z2463,Z2463⟩,Z3546⟩,⟨⟨(R u71 Z742 71),Z4953,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z5507,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,Z7412,Z2659,Z2659⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4126 u84 84) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1044 u29 29),(R Z5156 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2091 57),Z5769,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7692 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z4582,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1223,Z5289,Z1223,Z1223⟩,⟨Z2310,Z6978,Z2310,Z2310⟩,Z3357⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4846 u36 36) u76 76) u100 100),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5396 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2498,Z7147,Z2498,Z2498⟩,Z3611⟩,⟨⟨Z779,(R (R Z4997 u36 36) u100 100),Z779,Z779⟩,⟨Z1765,Z5615,Z1765,Z1765⟩,⟨(R u114 Z2703 114),Z7457,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3822⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4192 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1090 30),(R Z5200 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5821,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),(R Z7744 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4738 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1305 30),(R Z5314 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2346 u125 125),(R Z7043 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3415⟩,⟨⟨(R u30 Z664 30),(R Z4899 u76 76),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u93 Z1583 93),Z5433,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u121 Z2551 121),Z7203,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3665⟩,⟨⟨(R Z810 u76 76),Z5040,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1914,(R (R (R Z5656 u36 36) u100 100) u102 102),Z1914,Z1914⟩,⟨(R (R Z2771 u119 119) u125 125),Z7508,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3980 u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z909 114),(R (R Z5081 u84 84) u90 90),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u7 Z1992 7),(R (R Z5689 u36 36) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2848,Z7583,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z314 7),(R Z4310 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z5243,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2225 107),(R Z6891 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7799,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4779 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1381,(R (R (R Z5353 u36 36) u90 90) u100 100),Z1381,Z1381⟩,⟨(R u107 Z2432 107),(R Z7081 u119 119),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3498⟩,⟨⟨(R u7 Z713 7),(R Z4937 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5470,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2630,Z7301,Z2630,Z2630⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4044 u76 76),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z967 u84 84),(R (R (R Z5130 u36 36) u84 84) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2053 u36 36),(R Z5714 u102 102),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2923,Z7621,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4487 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1195,(R Z5264 u102 102),Z1195,Z1195⟩,⟨Z2255,Z6926,Z2255,Z2255⟩,Z3322⟩,⟨⟨(R u4 Z551 4),(R Z4831 u76 76),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5374 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7105,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3564⟩,⟨⟨(R u71 Z749 71),(R (R Z4979 u36 36) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R (R Z5591 u36 36) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2663,Z7421,Z2663,Z2663⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4138 u84 84),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u93 Z1051 93),(R Z5177 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2117 121),Z5779,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),(R (R Z7696 u28 28) u119 119),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4644,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1230 u84 84),Z5296,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6995 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3375⟩,⟨⟨Z632,(R Z4860 u76 76),Z632,Z632⟩,⟨Z1553,(R Z5401 u90 90),Z1553,Z1553⟩,⟨(R Z2505 u128 128),Z7158,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3632⟩,⟨⟨Z787,(R (R Z5001 u36 36) u100 100),Z787,Z787⟩,⟨(R (R (R Z1790 u3 3) u36 36) u43 43),Z5628,(R (R (R Z1790 u3 3) u36 36) u43 43),(R (R (R Z1790 u3 3) u36 36) u43 43)⟩,⟨Z2735,Z7479,Z2735,Z2735⟩,Z3826⟩⟩,⟨⟨⟨Z267,Z4228,Z267,Z267⟩,⟨Z1108,(R Z5205 u90 90),Z1108,Z1108⟩,⟨Z2173,Z5845,Z2173,Z2173⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z7753 u28 28) u119 119),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4744 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1362 u28 28),(R Z5320 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 Z2384 126),Z7051,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3427⟩,⟨⟨Z682,(R (R (R Z4909 u36 36) u84 84) u100 100),Z682,Z682⟩,⟨Z1589,Z5440,Z1589,Z1589⟩,⟨(R u114 Z2592 114),Z7223,(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3689⟩,⟨⟨(R u1 Z823 1),Z5053,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1922 u102 102),(R (R (R Z5661 u36 36) u100 100) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u126 (R u114 Z2809 114) 126),Z7520,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35888 ok35888)
