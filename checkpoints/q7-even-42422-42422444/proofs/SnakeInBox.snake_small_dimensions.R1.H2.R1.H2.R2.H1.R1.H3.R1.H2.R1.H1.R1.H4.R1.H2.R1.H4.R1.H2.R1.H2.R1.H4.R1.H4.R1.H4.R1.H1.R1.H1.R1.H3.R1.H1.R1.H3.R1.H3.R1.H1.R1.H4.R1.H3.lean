import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s22922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265060162915189489688) (lf 57349) (lf 57349)) (node (lf 53330676293661) (lf 7674737322161552801800) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111478853827) (lf 7674737355146901635140) (lf 117111478853827) (lf 117111478853827)) (lf 16175194343)) (node (node (lf 7379382255801213173892) (lf 136353670414390) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503646887) (lf 8191029990041315360788) (lf 15503646887) (lf 15503646887)) (lf 114912724033677) (lf 3482023)) (node (node (lf 14027071633) (lf 104463537258516) (lf 14027071633) (lf 14027071633)) (node (lf 11216124835161333678096) (lf 882806692101259286) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 117112082825364) (lf 3522881)) (node (node (lf 88520954912905) (lf 7674539163777948139528) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576050203) (lf 8781505950983259668512) (lf 34638576050203) (lf 34638576050203)) (lf 1892579) (lf 14228553863))) (node (node (node (lf 1597573) (lf 7084387479601361141788) (lf 1597573) (lf 1597573)) (node (lf 123708011454617) (lf 5903633720499123699724) (lf 123708011454617) (lf 123708011454617)) (lf 12027628456416746422278) (lf 16175194289)) (node (node (lf 112710479126669) (lf 1117004870659440704) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450121) (lf 7674584206371291693076) (lf 1450121) (lf 1450121)) (lf 6375989319) (lf 3260687)) (node (node (lf 10182728842672787832836) (lf 5534653800828964536328) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12550840499) (lf 8191291199919214952470) (lf 12550840499) (lf 12550840499)) (lf 1745049) (lf 3318163)) (node (node (lf 120409073885339) (lf 6272631650169745866760) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576148527) (lf 7305793448880598712356) (lf 34638576148527) (lf 34638576148527)) (lf 16577847527) (lf 116561655423048))) (node (node (node (lf 1409392645) (lf 1116992774689177644) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 7010483400919983849484) (lf 15235113123) (lf 15235113123)) (lf 1477224663142137864) (lf 1859763)) (node (node (lf 1187975) (lf 1117024662405906504) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 7674728321559367811092) (lf 97318390292621) (lf 97318390292621)) (lf 62127843434569) (lf 3277083)) (node (node (lf 117108525670533) (lf 5903624711100845686792) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 7305793443383040573466) (lf 1499191) (lf 1499191)) (lf 122060489179290) (lf 3359103)) (node (node (lf 88521223348365) (lf 7674593206973476683784) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028272) (lf 891813892698193962) (lf 175926223028272) (lf 175926223028272)) (lf 2040037) (lf 16644735115))) (node (node (node (lf 73735) (lf 16644735156) (lf 73735) (lf 73735)) (node (lf 15369281669) (lf 909828289194442764) (lf 15369281669) (lf 15369281669)) (lf 14698520779) (lf 210015244632126)) (node (node (lf 2214731789) (lf 16644735102) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 7453205264187376533526) (lf 7449468967) (lf 7449468967)) (lf 8855378520966094717072) (lf 3244331)) (node (node (lf 12282175639) (lf 828744803935240200) (lf 12282175639) (lf 12282175639)) (node (lf 12416639157) (lf 7674593220167616217120) (lf 12416639157) (lf 12416639157)) (lf 53332689952801) (lf 837753102903230488)) (node (node (lf 6375858207) (lf 882806691161735176) (lf 6375858207) (lf 6375858207)) (node (lf 1153027619828400288) (lf 891820490707484740) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 130857723052202) (lf 1116987275788779544)))) (node (node (node (node (lf 548869) (lf 136353670168600) (lf 548869) (lf 548869)) (node (lf 87046201075363972919787536) (lf 8781559980984648679432) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111478853765) (lf 8191264204709729747014) (lf 117111478853765) (lf 117111478853765)) (lf 16040911023)) (node (node (lf 614411) (lf 136351656689718) (lf 614411) (lf 614411)) (node (lf 12416508069) (lf 7674539170375017906196) (lf 12416508069) (lf 12416508069)) (lf 936861435992506508) (lf 3227913)) (node (node (lf 1812111379) (lf 104464342564896) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607919) (lf 999900282413105174) (lf 132504104607919) (lf 132504104607919)) (lf 1827015) (lf 3227975)) (node (node (lf 10805780617) (lf 6125039683181291503624) (lf 10805780617) (lf 10805780617)) (node (lf 105015911276715) (lf 7674737335355692335136) (lf 105015911276715) (lf 105015911276715)) (lf 1859747) (lf 1008906381149601846))) (node (node (node (lf 1597575) (lf 1116998271173656604) (lf 1597575) (lf 1597575)) (node (lf 8265006124671624773784) (lf 7231799293808627335180) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 13490512067) (lf 16175177937)) (node (node (lf 112711552835717) (lf 136354744238144) (lf 112711552835717) (lf 112711552835717)) (node (lf 90067113590792198824411146) (lf 7674593213570546450452) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14027448519) (lf 3195157)) (node (node (lf 99516071190675) (lf 6124949611188743929864) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388643) (lf 828750302701420570) (lf 12282388643) (lf 12282388643)) (lf 2040009) (lf 3514795)) (node (node (lf 8043492070650799079562) (lf 7305649318299359805448) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405487) (lf 8191291207615796346916) (lf 106115691405487) (lf 106115691405487)) (lf 15503777959) (lf 136352864723016))) (node (node (node (lf 4630683653) (lf 136353670332460) (lf 4630683653) (lf 4630683653)) (node (lf 1315075282931302404) (lf 7674566187574735667212) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 13490495625) (lf 16712130743)) (node (node (lf 1302667) (lf 1117012568046256204) (lf 1302667) (lf 1302667)) (node (lf 130303739076749) (lf 8191246162823429537812) (lf 130303739076749) (lf 130303739076749)) (lf 62128917192777) (lf 3244321)) (node (node (lf 7822122132367603810436) (lf 828743704423596040) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107957927) (lf 6272631663363885400096) (lf 101717107957927) (lf 101717107957927)) (lf 69825498701915) (lf 3506559)) (node (node (lf 86321998758028) (lf 7231889363602151653384) (lf 86321998758028) (lf 86321998758028)) (node (lf 141300197744825) (lf 882806693846089776) (lf 141300197744825) (lf 141300197744825)) (lf 2040009) (lf 136354475335776))) (node (node (node (lf 1122439) (lf 16644866228) (lf 1122439) (lf 1122439)) (node (lf 125906229436549) (lf 7305793435686459179020) (lf 125906229436549) (lf 125906229436549)) (lf 8043708269824413548682) (lf 17248952513)) (node (node (lf 3288473609) (lf 136355549839472) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 7231862349700968775702) (lf 16040468655) (lf 16040468655)) (lf 1745107) (lf 3244337)) (node (node (lf 1253401) (lf 7453160220494521352200) (lf 1253401) (lf 1253401)) (node (lf 136902151184567) (lf 7674638256163890004000) (lf 136902151184567) (lf 136902151184567)) (lf 17248821471) (lf 981868290979348504)) (node (node (lf 14966595743) (lf 999900281473581064) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 909835988728627270) (lf 13356277955) (lf 13356277955)) (lf 1941733) (lf 7084369463003828371480)))) (node (node (node (node (lf 286739) (lf 136354743910424) (lf 286739) (lf 286739)) (node (lf 123705863954589) (lf 5534689831825006821388) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377182341) (lf 8191291228506517274698) (lf 125908377182341) (lf 125908377182341)) (lf 202317723713616)) (node (node (lf 1663115) (lf 900822188511789114) (lf 1663115) (lf 1663115)) (node (lf 1450151) (lf 828750302298767380) (lf 1450151) (lf 1450151)) (lf 1695823) (lf 3178765)) (node (node (lf 12013707411) (lf 12349390886) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 7674701301061115166742) (lf 106114751766673) (lf 106114751766673)) (lf 1630359) (lf 3424585)) (node (node (lf 50031738724379) (lf 7010483398720960593928) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155454634) (lf 8191291205416773091360) (lf 104466155454634) (lf 104466155454634)) (lf 15906676933) (lf 100064887291958))) (node (node (node (lf 1335443) (lf 900805695837372444) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 7010456379322219577356) (lf 2617548835) (lf 2617548835)) (lf 15503777987) (lf 17248952497)) (node (node (lf 7527046280383705464964) (lf 136352327778368) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550791339) (lf 7453277320681902964756) (lf 12550791339) (lf 12550791339)) (lf 14966972619) (lf 3211543)) (node (node (lf 117110136283283) (lf 7010393326728413020168) (lf 117110136283283) (lf 117110136283283)) (node (lf 6863008549520194945170) (lf 7453205266386399789082) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1117015867118911640) (lf 3375473)) (node (node (lf 1286173) (lf 8781388844198808289288) (lf 1286173) (lf 1286173)) (node (lf 7084410014100092207262) (lf 891813892429758502) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 16711999717) (lf 136353133158476))) (node (node (node (lf 13221568645) (lf 136350985601068) (lf 13221568645) (lf 13221568645)) (node (lf 15369281699) (lf 7305649320498383061004) (lf 15369281699) (lf 15369281699)) (lf 99739700883462732043010058) (lf 2040055)) (node (node (lf 1433735) (lf 136353133084748) (lf 1433735) (lf 1433735)) (node (lf 1062944631225090188) (lf 828747003898052630) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 114912858317001) (lf 3309861)) (node (node (lf 30238650343447) (lf 7453151213295266594824) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322647) (lf 7231862355198526914592) (lf 135802505322647) (lf 135802505322647)) (lf 15101321435) (lf 105562176487435)) (node (node (lf 2214846487) (lf 7010555456314998652936) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 7305793455477668479024) (lf 106115288670369) (lf 106115288670369)) (lf 16040960171) (lf 136355549077616))) (node (node (node (lf 1122313) (lf 7379535399074901999670) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 5903633724897170210836) (lf 56628540203047) (lf 56628540203047)) (lf 42336231399437) (lf 3187075)) (node (node (lf 5436219409) (lf 82472499068936) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 7231871356900223533078) (lf 12819226791) (lf 12819226791)) (lf 1794259) (lf 3391803)) (node (node (lf 18143619751945) (lf 5903651732698609958920) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184565) (lf 909828290536620064) (lf 136902151184565) (lf 136902151184565)) (lf 15101206689) (lf 1035911486239457304)) (node (node (lf 12819095703) (lf 7674701293364533772296) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 936859785516154954) (lf 13624729795) (lf 13624729795)) (lf 16175177933) (lf 837753102030815256)))) (node (node (node (node (lf 1106053) (lf 136351522717724) (lf 1106053) (lf 1106053)) (node (lf 106113677893785) (lf 7010429357724455305228) (lf 106113677893785) (lf 106113677893785)) (lf 8412670170696942895236) (lf 132507192107217)) (node (node (lf 81000833945388945089052676) (lf 1117024661466382394) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450149) (lf 7674566191972782178324) (lf 1450149) (lf 1450149)) (lf 7449747535) (lf 3326221)) (node (node (lf 12013756563) (lf 14899675230) (lf 12013756563) (lf 12013756563)) (node (lf 16174686353) (lf 7453376400973216923670) (lf 16174686353) (lf 16174686353)) (lf 1108007568218308758) (lf 3178833)) (node (node (lf 102815008792731) (lf 7674566185375712411656) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 855785095276511268) (lf 1564735) (lf 1564735)) (lf 1892455) (lf 102263910547514))) (node (node (node (lf 872488965) (lf 136354743943196) (lf 872488965) (lf 872488965)) (node (lf 15235063971) (lf 6051252709085342334988) (lf 15235063971) (lf 15235063971)) (lf 44535120453701) (lf 2023651)) (node (node (lf 385055) (lf 136353670561864) (lf 385055) (lf 385055)) (node (lf 26941055131685) (lf 936849887495585812) (lf 26941055131685) (lf 26941055131685)) (lf 16040845519) (lf 3326231)) (node (node (lf 99516071190661) (lf 7674476113383164837896) (lf 99516071190661) (lf 99516071190661)) (node (lf 101167217918116) (lf 855785094605422618) (lf 101167217918116) (lf 101167217918116)) (lf 122610245066907) (lf 3449251)) (node (node (lf 18143888187405) (lf 7010510420318724866056) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144030826654) (lf 7674728331454972461094) (lf 864796144030826654) (lf 864796144030826654)) (lf 2040039) (lf 15302557831))) (node (node (node (lf 11074183301) (lf 136352865091656) (lf 11074183301) (lf 11074183301)) (node (lf 11611185285) (lf 7305703363693911605260) (lf 11611185285) (lf 11611185285)) (lf 120410416455883) (lf 2105581)) (node (node (lf 1695919) (lf 131956697890928) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 828750302432985110) (lf 4228259887) (lf 4228259887)) (lf 123709085556881) (lf 3260711)) (node (node (lf 10256632915856606773254) (lf 5903633718300100444168) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 828753601639006240) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14967070927) (lf 16644104203)) (node (node (lf 4228112411) (lf 7674638242969750470664) (lf 4228112411) (lf 4228112411)) (node (lf 869299194036617376) (lf 891817192172601406) (lf 869299194036617376) (lf 869299194036617376)) (lf 16040681643) (lf 1026906487148216344))) (node (node (node (lf 79791760533807327459983364) (lf 1026926280371077174) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745419427) (lf 828744804740546580) (lf 11745419427) (lf 11745419427)) (lf 114912724082829) (lf 3293443)) (node (node (lf 14026940557) (lf 114358336749576) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446959) (lf 7231916392896497319958) (lf 62126769446959) (lf 62126769446959)) (lf 14698569875) (lf 3350935)) (node (node (lf 101715631349911) (lf 828747002958528520) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711688377) (lf 7305766425083811184672) (lf 16711688377) (lf 16711688377)) (lf 15504023779) (lf 83572212875288)) (node (node (lf 1318945) (lf 7453367386077380771848) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 7674728344649111994430) (lf 15235375299) (lf 15235375299)) (lf 15906480301) (lf 7527172385566955733016))))) (node (node (node (node (node (lf 90117) (lf 1026932875427676184) (lf 90117) (lf 90117)) (node (lf 53330676293657) (lf 8191246156226359771144) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747289283) (lf 8191246189211708604484) (lf 117111747289283) (lf 117111747289283)) (lf 16175194319)) (node (node (lf 106507) (lf 136354744156214) (lf 106507) (lf 106507)) (node (lf 127005875298467) (lf 7010456383720266088468) (lf 127005875298467) (lf 127005875298467)) (lf 130306155323533) (lf 3514795)) (node (node (lf 14027202705) (lf 108861583835156) (lf 14027202705) (lf 14027202705)) (node (lf 11879702701) (lf 891813891356016662) (lf 11879702701) (lf 11879702701)) (lf 1827027) (lf 3547567)) (node (node (lf 10805780629) (lf 8191047997842755108872) (lf 10805780629) (lf 10805780629)) (node (lf 172627486793770) (lf 7305793446681575456800) (lf 172627486793770) (lf 172627486793770)) (lf 15504007363) (lf 16644472967))) (node (node (node (lf 1138823) (lf 837755301054070812) (lf 1138823) (lf 1138823)) (node (lf 123708011454609) (lf 6124994649384040972300) (lf 123708011454609) (lf 123708011454609)) (lf 98531217785703672605851654) (lf 141303419363537)) (node (node (lf 112711552868493) (lf 136353670496320) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515657) (lf 6494001592850987663380) (lf 1515657) (lf 1515657)) (lf 7449731143) (lf 3293455)) (node (node (lf 10182728842672787832836) (lf 5682227753418909384712) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12148170915) (lf 8781587010278994346006) (lf 12148170915) (lf 12148170915)) (lf 1843401) (lf 3342687)) (node (node (lf 120409073901723) (lf 828752500516749320) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216705591) (lf 7674728330355460833316) (lf 69823216705591) (lf 69823216705591)) (lf 16040911047) (lf 116561655455816))) (node (node (node (lf 2483134469) (lf 1116998272247398444) (lf 2483134469) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 7231844329804901122060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 13490512069) (lf 1728691)) (node (node (lf 1302673) (lf 136352864649288) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 8191237155624174780436) (lf 95119232770189) (lf 95119232770189)) (lf 53331750395977) (lf 3293467)) (node (node (lf 117110136348821) (lf 6051198663690790535176) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 7453376403172240179226) (lf 34638307581975) (lf 34638307581975)) (lf 120410617757850) (lf 3383707)) (node (node (lf 720662262378037388) (lf 8191102041038283653128) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926223028256) (lf 7305793452179133595690) (lf 175926223028256) (lf 175926223028256)) (lf 1876169) (lf 125359359058016))) (node (node (node (lf 188423) (lf 136354073051226) (lf 188423) (lf 188423)) (node (lf 99517413499013) (lf 936849886958714892) (lf 99517413499013) (lf 99517413499013)) (lf 13893198019) (lf 210015244501054)) (node (node (lf 3288473613) (lf 136354744451162) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 7674566193072293806102) (lf 7449600047) (lf 7449600047)) (lf 8855446076609906966672) (lf 3309867)) (node (node (lf 12282159251) (lf 7010438362724686807048) (lf 12282159251) (lf 12282159251)) (node (lf 101717107974297) (lf 8781397864592202580000) (lf 101717107974297) (lf 101717107974297)) (lf 193520556818512) (lf 918817895927611416)) (node (node (lf 10805829787) (lf 891813890416492552) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 909834889216999492) (lf 4765294659) (lf 4765294659)) (lf 129757540335786) (lf 125356406407192)))) (node (node (node (node (lf 155659) (lf 1026943870544117784) (lf 155659) (lf 155659)) (node (lf 87046201075363972785569808) (lf 8191291192222633558024) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 125908377247941) (lf 8781560015069509140550) (lf 125908377247941) (lf 125908377247941)) (lf 1080995317645164718)) (node (node (lf 1155211) (lf 7379562422871689527354) (lf 1155211) (lf 1155211)) (node (lf 1368229) (lf 6051252713483388846100) (lf 1368229) (lf 1368229)) (lf 1062963875027697804) (lf 3260681)) (node (node (lf 1812127763) (lf 107762877497376) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 1071957876451164182) (lf 12953460909) (lf 12953460909)) (lf 2023647) (lf 3260743)) (node (node (lf 12416458905) (lf 6272613635771236352008) (lf 12416458905) (lf 12416458905)) (node (lf 105015911276699) (lf 8191246169420499304480) (lf 105015911276699) (lf 105015911276699)) (lf 15906676963) (lf 1035927978913873974))) (node (node (node (lf 1204363) (lf 864776898818342940) (lf 1204363) (lf 1204363)) (node (lf 8265006124671624773776) (lf 7305586270103599759372) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 127007083520195) (lf 16175177905)) (node (node (lf 112711552966797) (lf 125357211500608) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745468587) (lf 7305676346494193844244) (lf 11745468587) (lf 11745468587)) (lf 14966989007) (lf 3227925)) (node (node (lf 117108257235091) (lf 6272523563778688778248) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388627) (lf 7010483408616565243930) (lf 12282388627) (lf 12282388627)) (lf 1646745) (lf 3162479)) (node (node (lf 8043618172539944263818) (lf 7453223270889304653832) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405471) (lf 7010555472807673069606) (lf 106115691405471) (lf 106115691405471)) (lf 131407143297191) (lf 116561923891276))) (node (node (node (lf 9463472261) (lf 1117015864433705004) (lf 9463472261) (lf 9463472261)) (node (lf 160531180961796) (lf 8191075021639542636556) (lf 160531180961796) (lf 160531180961796)) (lf 1712329) (lf 2023655)) (node (node (lf 1433739) (lf 1117015866581188684) (lf 1433739) (lf 1433739)) (node (lf 792728653582860428) (lf 8191291198819703324692) (lf 792728653582860428) (lf 792728653582860428)) (lf 53331750363153) (lf 3277089)) (node (node (lf 7822230220957885309074) (lf 7010429355525432049672) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107957911) (lf 6493992592248802672672) (lf 101717107957911) (lf 101717107957911)) (lf 69825498701903) (lf 3539327)) (node (node (lf 87971467526284) (lf 7305676339897124077576) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115691323553) (lf 891813893100847152) (lf 106115691323553) (lf 106115691323553)) (lf 1117024664420122824) (lf 16644866187))) (node (node (node (lf 1237127) (lf 136354878357606) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 7674728317161321299980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1679437) (lf 17248821441)) (node (node (lf 5435957257) (lf 16644866174) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 7305649325995941199894) (lf 11745452199) (lf 11745452199)) (lf 14698586323) (lf 3309873)) (node (node (lf 18143619768341) (lf 7674521149379438624776) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416639129) (lf 855785095008075808) (lf 12416639129) (lf 12416639129)) (lf 15101321377) (lf 1008889888475185176)) (node (node (lf 10671579287) (lf 1071957875511640072) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 936857586492899398) (lf 13624713411) (lf 13624713411)) (lf 1941709) (lf 1116992773347000344)))) (node (node (node (node (lf 548883) (lf 1117024659184680984) (lf 548883) (lf 548883)) (node (lf 106113677910169) (lf 5903624713299868942348) (lf 106113677910169) (lf 106113677910169)) (lf 8412670172896167502018) (lf 202317723713584)) (node (node (lf 1155085) (lf 136353670447162) (lf 1155085) (lf 1155085)) (node (lf 1515687) (lf 7010483405318030360596) (lf 1515687) (lf 1515687)) (lf 5436465227) (lf 3195149)) (node (node (lf 14161191059) (lf 104465013653546) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607917) (lf 7305793441184017317910) (lf 132504104607917) (lf 132504104607917)) (lf 2023575) (lf 3162443)) (node (node (lf 85231410240267290920763402) (lf 7231844327605877866504) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454618) (lf 8781587015776552484896) (lf 104466155454618) (lf 104466155454618)) (lf 15906676901) (lf 981886982677020730))) (node (node (node (lf 1597587) (lf 136353670201372) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 7231817308207136849932) (lf 2886000675) (lf 2886000675)) (lf 15503843527) (lf 16174948529)) (node (node (lf 7527046286980976582794) (lf 1026932878648901704) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550758563) (lf 7674638249566820237332) (lf 12550758563) (lf 12550758563)) (lf 16040714443) (lf 3227927)) (node (node (lf 86321931657349) (lf 7231754255613330292744) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973740181) (lf 7674566195271317061658) (lf 101716973740181) (lf 101716973740181)) (lf 1794139) (lf 3457393)) (node (node (lf 18143888236565) (lf 6272640657369000624136) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144299327662) (lf 936849888703545382) (lf 864796144299327662) (lf 864796144299327662)) (lf 15504023753) (lf 136353133191244))) (node (node (node (lf 10000375941) (lf 136351657132086) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 7305658327697637818380) (lf 125905692565667) (lf 125905692565667)) (lf 12175202411205714526218) (lf 2105593)) (node (node (lf 1695879) (lf 136354073313370) (lf 1695879) (lf 1695879)) (node (lf 1062946280693858444) (lf 7010456384819777716246) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 123709085573325) (lf 3162407)) (node (node (lf 84022336846697872777953286) (lf 7674512142180183867400) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 7305649331493499338784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 123710025195727) (lf 112159246352395)) (node (node (lf 4228128799) (lf 7231916385199915925512) (lf 4228128799) (lf 4228128799)) (node (lf 141300197695665) (lf 7674728336952530599984) (lf 141300197695665) (lf 141300197695665)) (lf 15906463915) (lf 16644104318))) (node (node (node (lf 40133852209157) (lf 1026922981836144694) (lf 40133852209157) (lf 40133852209157)) (node (lf 10846928735012479320070) (lf 6051207677487115059220) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 44535388872717) (lf 3195139)) (node (node (lf 9731940489) (lf 87970057289736) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 7305658333195195957270) (lf 16040452263) (lf 16040452263)) (lf 1728707) (lf 3440955)) (node (node (lf 88520954929301) (lf 6051225685288554807304) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416622745) (lf 936849888300892192) (lf 12416622745) (lf 12416622745)) (lf 17248821409) (lf 1080947482513244184)) (node (node (lf 14966579351) (lf 8191210127429340741640) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 999913478834339920) (lf 14161600707) (lf 14161600707)) (lf 16175177901) (lf 1026926278357811224)))) (node (node (node (node (lf 1138821) (lf 6863008536317934354460) (lf 1138821) (lf 1138821)) (node (lf 106113677893777) (lf 7305577262904345001996) (lf 106113677893777) (lf 106113677893777)) (lf 8412670172896167501956) (lf 132507192107185)) (node (node (lf 81000834017446539126980612) (lf 136351925125178) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515685) (lf 6125057704176870785044) (lf 1515685) (lf 1515685)) (lf 5302214727) (lf 3162383)) (node (node (lf 14161240211) (lf 114362363281476) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607889) (lf 7674737329858134196246) (lf 132504104607889) (lf 132504104607889)) (lf 1843413) (lf 3342673)) (node (node (lf 120407194837147) (lf 8191075019440519381000) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244535) (lf 891813892295540772) (lf 35738356244535) (lf 35738356244535)) (lf 61029808136231) (lf 918839886160166976))) (node (node (node (lf 1409359877) (lf 1117024659453116444) (lf 1409359877) (lf 1409359877)) (node (lf 11476983971) (lf 6125039685380314759180) (lf 11476983971) (lf 11476983971)) (lf 40136939708425) (lf 2023635)) (node (node (lf 647199) (lf 1117015866312753224) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 7305766418486741418004) (lf 26941055131661) (lf 26941055131661)) (lf 8781650092566125297862) (lf 3162395)) (node (node (lf 117108257235077) (lf 8190984947447971807240) (lf 117108257235077) (lf 117108257235077)) (node (lf 101167217918100) (lf 882806692369694746) (lf 101167217918100) (lf 101167217918100)) (lf 122610245001371) (lf 3187075)) (node (node (lf 88521223397525) (lf 7231871349203642138632) (lf 88521223397525) (lf 88521223397525)) (node (lf 860289795624386718) (lf 7453376409769309945894) (lf 860289795624386718) (lf 860289795624386718)) (lf 1892553) (lf 126458065379430))) (node (node (node (lf 13221666949) (lf 136353133527116) (lf 13221666949) (lf 13221666949)) (node (lf 15369347237) (lf 855785093665898508) (lf 15369347237) (lf 15369347237)) (lf 13893214411) (lf 2097388)) (node (node (lf 7600842271574581133446) (lf 16644866260) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 7010483406417541988374) (lf 7449485359) (lf 7449485359)) (lf 132505178579089) (lf 3309863)) (node (node (lf 10268893331) (lf 6051207670890045292552) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651826838) (lf 7010510433512864399392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14967070879) (lf 702645114081869848)) (node (node (lf 6375596059) (lf 8191147077034557440008) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620231119024) (lf 909831590682116158) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15235375275) (lf 1116978479695626264))) (node (node (node (lf 9740205138888510980100) (lf 1116998272918487094) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282290339) (lf 7231799298206673846292) (lf 12282290339) (lf 12282290339)) (lf 130305886871749) (lf 3318163)) (node (node (lf 10805715081) (lf 81373255860236) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446957) (lf 7305703369191469744150) (lf 62126769446957) (lf 62126769446957)) (lf 14295916741) (lf 3408193)) (node (node (lf 10805780631) (lf 7010456377123196321800) (lf 10805780631) (lf 10805780631)) (node (lf 136902151184537) (lf 7453340377673756033056) (lf 136902151184537) (lf 136902151184537)) (lf 1876195) (lf 136349911965724)) (node (node (lf 35736342749213) (lf 7674728314962298044424) (lf 35736342749213) (lf 35736342749213)) (node (lf 8338874188302428700867) (lf 7453376422963449479230) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1957999) (lf 954873082366459928))))) (node (node (node (node (node (lf 155653) (lf 8855355973274968883224) (lf 155653) (lf 155653)) (node (lf 87045020344130017658339344) (lf 8781541966586139164680) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907840311491) (lf 8191291225207982391364) (lf 125907840311491) (lf 125907840311491)) (lf 16175194287)) (node (node (lf 221195) (lf 125356540411958) (lf 221195) (lf 221195)) (node (lf 8486322024707295297670) (lf 7231817312605183361044) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 130305886822541) (lf 3178761)) (node (node (lf 7674638256168252833928) (lf 114359142055956) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751783085) (lf 909828289865531414) (lf 106114751783085) (lf 106114751783085)) (lf 1728711) (lf 3162439)) (node (node (lf 10268876937) (lf 8781343808202534502408) (lf 10268876937) (lf 10268876937)) (node (lf 172627486793754) (lf 7674728328156437577760) (lf 172627486793754) (lf 172627486793754)) (lf 15504007331) (lf 16644472971))) (node (node (node (lf 1204359) (lf 7379562406379015110684) (lf 1204359) (lf 1204359)) (node (lf 7084274890716363292816) (lf 828744804203675660) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12027736546106338197510) (lf 141303419363505)) (node (node (lf 95118293049477) (lf 1026943873228472384) (lf 95118293049477) (lf 95118293049477)) (node (lf 828759099600830600) (lf 828753600833699860) (lf 828759099600830600) (lf 828759099600830600)) (lf 7449862223) (lf 3326223)) (node (node (lf 1243006692703223812) (lf 5903588682303826657288) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12148170899) (lf 6051252716781923729434) (lf 12148170899) (lf 12148170899)) (lf 2040033) (lf 3375457)) (node (node (lf 120409073868947) (lf 7010501413119470108680) (lf 120409073868947) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 7674737337554715590692) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 16040911015) (lf 125357748445256))) (node (node (node (lf 4630618117) (lf 1117002670293975084) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 7305631306099873546252) (lf 1351717) (lf 1351717)) (lf 1646791) (lf 135255098540210)) (node (node (lf 1433745) (lf 125358554316876) (lf 1433745) (lf 1433745)) (node (lf 130303739125901) (lf 7453376399873705295892) (lf 130303739125901) (lf 130303739125901)) (lf 62127843418185) (lf 3178785)) (node (node (lf 117110136283269) (lf 6124985639985762959368) (lf 117110136283269) (lf 117110136283269)) (node (lf 170428463505430) (lf 7674737332057157451802) (lf 170428463505430) (lf 170428463505430)) (lf 999919527894007962) (lf 3408255)) (node (node (lf 87971467575444) (lf 8781397851398063046664) (lf 87971467575444) (lf 87971467575444)) (node (lf 175926222913568) (lf 7453376411968333201450) (lf 175926222913568) (lf 175926222913568)) (lf 2040049) (lf 1035951068658057312))) (node (node (node (lf 319495) (lf 125359359426656) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 999900281742016524) (lf 125906229502117) (lf 125906229502117)) (lf 14698537163) (lf 17249018049)) (node (node (lf 5435957261) (lf 136354744500320) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 8191075027137100775446) (lf 11879702699) (lf 11879702699)) (lf 8855446076609906933904) (lf 3178801)) (node (node (lf 12282224791) (lf 7231799291609604079624) (lf 12282224791) (lf 12282224791)) (node (lf 12953526455) (lf 828759099197227040) (lf 12953526455) (lf 12953526455)) (lf 193520556703776) (lf 116558434197528)) (node (node (lf 10805829783) (lf 909828288926007304) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 936856486981271620) (lf 5033730115) (lf 5033730115)) (lf 130857051963562) (lf 136351522684952)))) (node (node (node (node (lf 286731) (lf 8855446045267516456984) (lf 286731) (lf 286731)) (node (lf 88521357631641) (lf 8781587002582412951560) (lf 88521357631641) (lf 88521357631641)) (node (lf 117111747289221) (lf 8191291226307494019142) (lf 117111747289221) (lf 117111747289221)) (lf 1974385)) (node (node (lf 1269899) (lf 1026926280639512634) (lf 1269899) (lf 1269899)) (node (lf 12416589991) (lf 6125039689778361270292) (lf 12416589991) (lf 12416589991)) (lf 1062962225558880396) (lf 3293449)) (node (node (lf 10134659219) (lf 108862389141536) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 7305766419586253045782) (lf 11879686289) (lf 11879686289)) (lf 1826967) (lf 3293511)) (node (node (lf 6789122479188201341064) (lf 6493974564656153624584) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015911211163) (lf 7674755349754201849888) (lf 105015911211163) (lf 105015911211163)) (lf 15369789637) (lf 1080963975187660854))) (node (node (node (lf 1335435) (lf 8043681221830785957916) (lf 1335435) (lf 1335435)) (node (lf 8265006124671624741008) (lf 7674521151578461880332) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 13893181639) (lf 132507057660081)) (node (node (lf 6346382602072256233604) (lf 1117019164310814784) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11611234467) (lf 828759098391920660) (lf 11611234467) (lf 11611234467)) (lf 16040730831) (lf 3293461)) (node (node (lf 99516339626131) (lf 6493884492663606050824) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824099) (lf 7231844337501482516506) (lf 12550824099) (lf 12550824099)) (lf 2039961) (lf 3285391)) (node (node (lf 8043618171440365453450) (lf 7674584199774221926408) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691372719) (lf 7305703377987562766374) (lf 106115691372719) (lf 106115691372719)) (lf 9076870067985174806694) (lf 1008918475777507404))) (node (node (node (lf 10000343173) (lf 136354744074284) (lf 10000343173) (lf 10000343173)) (node (lf 11611185315) (lf 8781370831999322030092) (lf 11611185315) (lf 11611185315)) (lf 14027399305) (lf 16577781943)) (node (node (lf 1695883) (lf 136354744336460) (lf 1695883) (lf 1695883)) (node (lf 1062946280693907620) (lf 8781587009179482718228) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 62127843385361) (lf 3195173)) (node (node (lf 7822230218758660702340) (lf 7231790284410349322248) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015642841239) (lf 828752502127362080) (lf 105015642841239) (lf 105015642841239)) (lf 12913153249393756454942) (lf 83571943604235)) (node (node (lf 1302559) (lf 7674611221371986198536) (lf 1302559) (lf 1302559)) (node (lf 141300197744817) (lf 936849889374634032) (lf 141300197744817) (lf 141300197744817)) (lf 16040960227) (lf 1080990363466727526))) (node (node (node (lf 1368199) (lf 136355549446256) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 7453376395475658784780) (lf 1368103) (lf 1368103)) (lf 44535388921925) (lf 1157561459784024256)) (node (node (lf 3288604689) (lf 136355549003888) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 7674584207470803320854) (lf 12819226795) (lf 12819226795)) (lf 14295916739) (lf 3424567)) (node (node (lf 13745439023113) (lf 8191029983444245594120) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 882806692772347936) (lf 12953526453) (lf 12953526453)) (lf 123710025113761) (lf 1008889888743620632)) (node (node (lf 12819095707) (lf 7231979435594699227144) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 999907981276201030) (lf 14161584323) (lf 14161584323)) (lf 1941677) (lf 819738703521300504)))) (node (node (node (node (lf 548899) (lf 136349643423768) (lf 548899) (lf 548899)) (node (lf 123708011454623) (lf 6124985642184786214924) (lf 123708011454623) (lf 123708011454623)) (lf 7822338331541218279556) (lf 202317723467824)) (node (node (lf 42334217805837) (lf 136354744188986) (lf 42334217805837) (lf 42334217805837)) (node (lf 1368201) (lf 7231844334202947633172) (lf 1368201) (lf 1368201)) (lf 5436465223) (lf 3244301)) (node (node (lf 10403111059) (lf 104465416306736) (lf 10403111059) (lf 10403111059)) (node (lf 12953460881) (lf 7674728322658879438870) (lf 12953460881) (lf 12953460881)) (lf 14967005335) (lf 3195211)) (node (node (lf 85232590831888008332066826) (lf 7305631303900850290696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155389082) (lf 7305658340891777351716) (lf 104466155389082) (lf 104466155389082)) (lf 15369543845) (lf 1008908580441292858))) (node (node (node (lf 1597603) (lf 1026943870812553244) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 7305604284502109274124) (lf 11476967587) (lf 11476967587)) (lf 8486430125394151096454) (lf 141303419117745)) (node (node (lf 7527046286980775231620) (lf 1117004871196311624) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6862972516324592599178) (lf 855785094202769428) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14966972615) (lf 3277079)) (node (node (lf 99516339658901) (lf 7305541231908302716936) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517816152213) (lf 7305658335394219212826) (lf 99517816152213) (lf 99517816152213)) (lf 52232909840411) (lf 3539313)) (node (node (lf 18143888236557) (lf 6494001586253917896712) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299327646) (lf 7305766428382346068006) (lf 864796144299327646) (lf 864796144299327646)) (lf 1892581) (lf 123159530496096))) (node (node (node (lf 11074117765) (lf 136351925567546) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436579) (lf 828759097855049740) (lf 125906229436579) (lf 125906229436579)) (lf 12175256455500754599946) (lf 17249018041)) (node (node (lf 1433759) (lf 125359359688800) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 7305604289999667413014) (lf 3288719403) (lf 3288719403)) (lf 132505178595533) (lf 3211559)) (node (node (lf 10256524826167014998022) (lf 8781316786604770230280) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076653869361651925158) (lf 7674584212968361459744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101321423) (lf 123154362793995)) (node (node (lf 6375612447) (lf 7305703361494888349704) (lf 6375612447) (lf 6375612447)) (node (lf 141300197695649) (lf 7674737344151785357360) (lf 141300197695649) (lf 141300197695649)) (lf 16040878283) (lf 16644137086))) (node (node (node (lf 40133852274697) (lf 1116994974383554614) (lf 40133852274697) (lf 40133852274697)) (node (lf 10847144907794593103878) (lf 6124994653782087483412) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 114912724082885) (lf 3227907)) (node (node (lf 10805715085) (lf 12349145096) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 7674593214670058078230) (lf 16040583343) (lf 16040583343)) (lf 1728659) (lf 3473723)) (node (node (lf 101715094462613) (lf 6125012661583527231496) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622837) (lf 999900283084193824) (lf 16711622837) (lf 16711622837)) (lf 141302345375905) (lf 136349643497496)) (node (node (lf 14966841503) (lf 8781505937789120135176) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 1071971072872398928) (lf 15235342531) (lf 15235342531)) (lf 15906676941) (lf 1116998270905221144)))) (node (node (node (node (lf 1204357) (lf 7084369465202851627036) (lf 1204357) (lf 1204357)) (node (lf 123705863938193) (lf 7453151215494289850380) (lf 123705863938193) (lf 123705863938193)) (lf 56629748359235) (lf 17248952559)) (node (node (lf 112709673787525) (lf 1117002671636152384) (lf 112709673787525) (lf 112709673787525)) (node (lf 1351817) (lf 6493992585651732906004) (lf 1351817) (lf 1351817)) (lf 6375989323) (lf 3211535)) (node (node (lf 7748434236364146507923) (lf 114362497499206) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855301943827497320592) (lf 8191246163922941165590) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1745097) (lf 3391835)) (node (node (lf 102814874558611) (lf 8781370829800298774536) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823350956091) (lf 936849888569327652) (lf 69823350956091) (lf 69823350956091)) (lf 16040911075) (lf 136352327852096))) (node (node (node (lf 2483101701) (lf 136349911859228) (lf 2483101701) (lf 2483101701)) (node (lf 12013854883) (lf 6493974566855176880140) (lf 12013854883) (lf 12013854883)) (lf 44535120453641) (lf 2023603)) (node (node (lf 81605370723245044590002182) (lf 136354744303688) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 7674701299961603538964) (lf 24741897609229) (lf 24741897609229)) (lf 1712209) (lf 3195163)) (node (node (lf 117110136316053) (lf 5534689829625983565832) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517749035156) (lf 891813891624452122) (lf 99517749035156) (lf 99517749035156)) (lf 122060489244874) (lf 3219847)) (node (node (lf 88521223397517) (lf 7305658325498614562824) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 7674737338654227218470) (lf 1581121) (lf 1581121)) (lf 16712081637) (lf 131955623518320))) (node (node (node (lf 13221798021) (lf 119860995981402) (lf 13221798021) (lf 13221798021)) (node (lf 12148056197) (lf 882806691430170636) (lf 12148056197) (lf 12148056197)) (lf 120410282221763) (lf 69826438225983)) (node (node (lf 1187857) (lf 136354878619750) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 7231844335302459260950) (lf 3154468903) (lf 3154468903)) (lf 8855446076609906966728) (lf 3162411)) (node (node (lf 100615985504407) (lf 6124994647185017716744) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 7231871362397781671968) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1008928926708908190) (lf 774702707851493400)) (node (node (lf 4228112407) (lf 8781442887394336833544) (lf 4228112407) (lf 4228112407)) (node (lf 1153027620231119008) (lf 936853188446388286) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 130857723248842) (lf 7379472332187444281368))) (node (node (node (lf 9740205143287027277830) (lf 1117002670965063734) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12282355879) (lf 7305586274501646270484) (lf 12282355879) (lf 12282355879)) (lf 112713566560397) (lf 3326211)) (node (node (lf 11879456905) (lf 104463000387596) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 7674638250666331865110) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14295916693) (lf 3473729)) (node (node (lf 10268893321) (lf 7231817306008113594376) (lf 10268893321) (lf 10268893321)) (node (lf 9150449853405433594008) (lf 7674701306558673305632) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 15369789635) (lf 918828891043889196)) (node (node (lf 35736342732825) (lf 8191237149027105013768) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 7674737351848366751806) (lf 1613893) (lf 1613893)) (lf 69826572574823) (lf 8043681219631762702360))))) (node (node (node (node (node (lf 286725) (lf 125358553890840) (lf 286725) (lf 286725)) (node (lf 87046200935750735069642768) (lf 7674755336560062316552) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377182403) (lf 7674755370644922777670) (lf 125908377182403) (lf 125908377182403)) (lf 16040911055)) (node (node (lf 352267) (lf 1117024661197946934) (lf 352267) (lf 352267)) (node (lf 11879637157) (lf 7305604288900155785236) (lf 11879637157) (lf 11879637157)) (lf 1062963875027697860) (lf 3211529)) (node (node (lf 1543675923) (lf 104463939911706) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 936849887629803542) (lf 12953460911) (lf 12953460911)) (lf 1728663) (lf 3211591)) (node (node (lf 12416393365) (lf 6051252706886319079432) (lf 12416393365) (lf 12416393365)) (node (lf 1414164371814563866) (lf 8191237162221244547104) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1859779) (lf 864791193341919286))) (node (node (node (lf 1335431) (lf 1026926278626246684) (lf 1335431) (lf 1335431)) (node (lf 8264866511433774596240) (lf 7010438364923710062604) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 113812943986883) (lf 132507191877809)) (node (node (lf 112710479093893) (lf 1117015865775882304) (lf 112710479093893) (lf 112710479093893)) (node (lf 1400875) (lf 7305658332095684329492) (lf 1400875) (lf 1400875)) (lf 14027448523) (lf 3178773)) (node (node (lf 86321931657363) (lf 6051162634893771505672) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550856883) (lf 6125039693076896153626) (lf 12550856883) (lf 12550856883)) (lf 1843353) (lf 3490145)) (node (node (lf 6862900449933387776138) (lf 7231862342004387381256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405495) (lf 8191246171619522560036) (lf 106115691405495) (lf 106115691405495)) (lf 16577781959) (lf 125357748478024))) (node (node (node (lf 2483200005) (lf 1117004869317263404) (lf 2483200005) (lf 2483200005)) (node (lf 1315075282931302404) (lf 7453205258689818394636) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 1646789) (lf 2040055)) (node (node (lf 1695889) (lf 136353670594636) (lf 1695889) (lf 1695889)) (node (lf 97318390243469) (lf 7674737328758622568468) (lf 97318390243469) (lf 97318390243469)) (lf 62128917192781) (lf 3211553)) (node (node (lf 6641530511650192507012) (lf 6493920521460625080328) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015777091763) (lf 6125057710773940551712) (lf 105015777091763) (lf 105015777091763)) (lf 1826911) (lf 3473791)) (node (node (lf 87971467575436) (lf 828755799051681800) (lf 87971467575436) (lf 87971467575436)) (node (lf 106115691389089) (lf 7674737340853250474026) (lf 106115691389089) (lf 106115691389089)) (lf 1974473) (lf 1080987064931844192))) (node (node (node (lf 581639) (lf 136354475704416) (lf 581639) (lf 581639)) (node (lf 125905692565637) (lf 7674701295563557027852) (lf 125905692565637) (lf 125905692565637)) (lf 14698504387) (lf 17248952545)) (node (node (lf 2214731785) (lf 1117024664016519264) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 8781370837496880168982) (lf 12819243183) (lf 12819243183)) (lf 8855446076609772716176) (lf 3211569)) (node (node (lf 6715326495144419672198) (lf 7305586267904576503816) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719513) (lf 7231916398394055458848) (lf 106115288719513) (lf 106115288719513)) (lf 15101321425) (lf 981868290710913048)) (node (node (lf 12819112095) (lf 936849886690279432) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 1071964475802632260) (lf 5033746499) (lf 5033746499)) (lf 1974509) (lf 6863008534118911098904)))) (node (node (node (node (lf 548875) (lf 1117015863091527704) (lf 548875) (lf 548875)) (node (lf 106113677910173) (lf 8781650052977196253192) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907840311429) (lf 8781587036667273412678) (lf 125907840311429) (lf 125907840311429)) (lf 62129856716849)) (node (node (lf 1400971) (lf 1116998273186922554) (lf 1400971) (lf 1400971)) (node (lf 11879637129) (lf 6493974571253223391252) (lf 11879637129) (lf 11879637129)) (lf 1062963875027648652) (lf 3326217)) (node (node (lf 10403094675) (lf 114359947362336) (lf 10403094675) (lf 10403094675)) (node (lf 16174686381) (lf 7453340372176197894166) (lf 16174686381) (lf 16174686381)) (lf 2023623) (lf 3342663)) (node (node (lf 1269787) (lf 828750301493461000) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 8781559994178788212768) (lf 102816351084699) (lf 102816351084699)) (lf 15369789605) (lf 136351656796214))) (node (node (node (lf 1597579) (lf 8265042150715703230492) (lf 1597579) (lf 1597579)) (node (lf 8265006124671490523280) (lf 8781325796003048243212) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 13893165251) (lf 17248952529)) (node (node (lf 7526974222789667537028) (lf 1117024661869035584) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550774955) (lf 7305703368091958116372) (lf 12550774955) (lf 12550774955)) (lf 13893198023) (lf 3162391)) (node (node (lf 117108525670547) (lf 828739306377019400) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824083) (lf 7305631313796454940698) (lf 12550824083) (lf 12550824083)) (lf 15101239449) (lf 3342703)) (node (node (lf 8043618172539877081226) (lf 8191093033839028895752) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691372703) (lf 882806693175001126) (lf 106115691372703) (lf 106115691372703)) (lf 16175128805) (lf 1080976069815566412))) (node (node (node (lf 11074084997) (lf 1117019162968637484) (lf 11074084997) (lf 11074084997)) (node (lf 12148056227) (lf 7010501415318493364236) (lf 12148056227) (lf 12148056227)) (lf 1646729) (lf 2023607)) (node (node (lf 1302663) (lf 1117024662674341964) (lf 1302663) (lf 1302663)) (node (lf 1062946280693907596) (lf 5903651740395191353366) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 101553901350691461298487312) (lf 3227941)) (node (node (lf 7822230220957885309060) (lf 7305577260705321746440) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 100617327796375) (lf 7010501426313609642016) (lf 100617327796375) (lf 100617327796375)) (lf 12913288357932668928030) (lf 100064618266635)) (node (node (lf 2214846491) (lf 828759097586614280) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744801) (lf 7305766433879904206896) (lf 141300197744801) (lf 141300197744801)) (lf 16040960203) (lf 136354877988966))) (node (node (node (lf 1630343) (lf 16644472958) (lf 1630343) (lf 1630343)) (node (lf 30239724199971) (lf 7674737324360576057356) (lf 30239724199971) (lf 30239724199971)) (lf 44535388921869) (lf 3162371)) (node (node (lf 5436088337) (lf 81372987424776) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 828753600967917590) (lf 16040452267) (lf 16040452267)) (lf 14295916691) (lf 3359035)) (node (node (lf 18143619768329) (lf 8781325793804024987656) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288703129) (lf 891813892027105312) (lf 106115288703129) (lf 106115288703129)) (lf 17248821457) (lf 125354527219736)) (node (node (lf 14966579355) (lf 7305766411889671651336) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 1071965575314260038) (lf 15235326147) (lf 15235326147)) (lf 16175177957) (lf 7084387477402337886232)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987276057215004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521223381137) (lf 6493920523659648335884) (lf 88521223381137) (lf 88521223381137)) (lf 8412634141899923931268) (lf 16175194349)) (node (node (lf 80999653353768227677749252) (lf 125356808847418) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879620745) (lf 7305631310497920057364) (lf 11879620745) (lf 11879620745)) (lf 6376005711) (lf 3293453)) (node (node (lf 12013723795) (lf 13960151120) (lf 12013723795) (lf 12013723795)) (node (lf 16174817457) (lf 8191237156723686408214) (lf 16174817457) (lf 16174817457)) (lf 14161600663) (lf 3342667)) (node (node (lf 87421711769747) (lf 7453205256490795139080) (lf 87421711769747) (lf 87421711769747)) (node (lf 102816283967642) (lf 7010555471708161441828) (lf 102816283967642) (lf 102816283967642)) (lf 1062975421309026468) (lf 136351925231674))) (node (node (node (lf 7158066364012550996100) (lf 1117015863359963164) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 7674539165976971395084) (lf 12013838499) (lf 12013838499)) (lf 1646665) (lf 9445818464107209818288)) (node (node (lf 647185) (lf 125358554284104) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 891813891221798932) (lf 1417261) (lf 1417261)) (lf 16040714439) (lf 3293463)) (node (node (lf 117108525703317) (lf 7453115184498247565320) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973625493) (lf 7305703371390492999706) (lf 101716973625493) (lf 101716973625493)) (lf 190221820583962) (lf 3252619)) (node (node (lf 15944730714125) (lf 828753600028393480) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299262110) (lf 7305793449980110340134) (lf 864796144299262110) (lf 864796144299262110)) (lf 1974503) (lf 123159530528864))) (node (node (node (lf 13221601413) (lf 125357748813896) (lf 13221601413) (lf 13221601413)) (node (lf 12148121765) (lf 7010555458514021908492) (lf 12148121765) (lf 12148121765)) (lf 113813212455107) (lf 2039993)) (node (node (lf 1695903) (lf 136354475966560) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 7453178242589612261398) (lf 3288719399) (lf 3288719399)) (lf 132506252353741) (lf 3227943)) (node (node (lf 10256632915856673923078) (lf 5682272789415183171592) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076653869361651925142) (lf 6494001599448057430048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101321375) (lf 126452897726475)) (node (node (lf 2080595991) (lf 7453277314084833198088) (lf 2080595991) (lf 2080595991)) (node (lf 141300197630113) (lf 882809992917844030) (lf 141300197630113) (lf 141300197630113)) (lf 16040878251) (lf 7379400274593406222360))) (node (node (node (lf 9739988966106397196292) (lf 7379562420672666271798) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912193109417990) (lf 6493929535256949604372) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 130306155323595) (lf 3252619)) (node (node (lf 11879456909) (lf 108860778528776) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 7305676347593705472022) (lf 1450033) (lf 1450033)) (lf 14698569923) (lf 3309887)) (node (node (lf 10268893333) (lf 6493947543058389352456) (lf 10268893333) (lf 10268893333)) (node (lf 12953526425) (lf 1071957877122252832) (lf 12953526425) (lf 12953526425)) (lf 1153045214564843680) (lf 83571944439832)) (node (node (lf 8191210140627843104918) (lf 7305793433487435923464) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161633475) (lf 7305793463174249873470) (lf 14161633475) (lf 14161633475)) (lf 15906676909) (lf 864774699795087384)))) (node (node (node (node (lf 1335429) (lf 819740902544556060) (lf 1335429) (lf 1335429)) (node (lf 123708011454621) (lf 7674512144379207122956) (lf 123708011454621) (lf 123708011454621)) (lf 56630151028807) (lf 16175194321)) (node (node (lf 95118293082253) (lf 900825487046672448) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515697) (lf 7305649324896429572116) (lf 1515697) (lf 1515697)) (lf 7449731147) (lf 3244303)) (node (node (lf 1220629) (lf 5460866824533992112136) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 7674755344256643710998) (lf 12282405043) (lf 12282405043)) (lf 2040021) (lf 3162463)) (node (node (lf 120407060603027) (lf 6125057697579801018376) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956087) (lf 7674701308757696561188) (lf 69823350956087) (lf 69823350956087)) (lf 15504007367) (lf 105562445430848))) (node (node (node (lf 4630585349) (lf 136351522848812) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 828750301761896460) (lf 12013887651) (lf 12013887651)) (lf 44535120437257) (lf 1859795)) (node (node (lf 1187979) (lf 1117019164847685704) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 7305793440084505690132) (lf 26941055082509) (lf 26941055082509)) (lf 53331750412361) (lf 3244315)) (node (node (lf 99516339626117) (lf 5682263782215928414216) (lf 99516339626117) (lf 99516339626117)) (node (lf 101167217803412) (lf 936849887898239002) (lf 101167217803412) (lf 101167217803412)) (lf 122060489244826) (lf 3416479)) (node (node (lf 86322065875085) (lf 7453232278088559411208) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 7305703380186586021930) (lf 35738356162593) (lf 35738356162593)) (lf 1974501) (lf 16644735111))) (node (node (node (lf 1105927) (lf 15302557876) (lf 1105927) (lf 1105927)) (node (lf 15369412773) (lf 891813890684928012) (lf 15369412773) (lf 15369412773)) (lf 13758980291) (lf 210015244632158)) (node (node (lf 1140957193) (lf 136355549708400) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 7305631311597431685142) (lf 4228243495) (lf 4228243495)) (lf 8265082710607389065360) (lf 3195179)) (node (node (lf 10671562903) (lf 6493929528659879837704) (lf 10671562903) (lf 10671562903)) (node (lf 106115288719541) (lf 7305658338692754096160) (lf 106115288719541) (lf 106115288719541)) (lf 1843297) (lf 819738704393715736)) (node (node (lf 6375596055) (lf 855785093397463048) (lf 6375596055) (lf 6375596055)) (node (lf 1153027620231053472) (lf 999903583229689918) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 130857723248810) (lf 1026915283241369624))) (node (node (node (lf 9731907717) (lf 900819989488533558) (lf 9731907717) (lf 9731907717)) (node (lf 15503581351) (lf 7674521155976508391444) (lf 15503581351) (lf 15503581351)) (lf 130306155323589) (lf 3350935)) (node (node (lf 11879587985) (lf 114358605185036) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795126800) (lf 855785094336987158) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14295802005) (lf 3506497)) (node (node (lf 12416393367) (lf 7305604282303086018568) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 8191210140623480274976) (lf 1531963) (lf 1531963)) (lf 15369789603) (lf 1008900883591462956)) (node (node (lf 53328528777241) (lf 8781532959386884407304) (lf 53328528777241) (lf 53328528777241)) (node (lf 112713432342723) (lf 7674755366246876266558) (lf 112713432342723) (lf 112713432342723)) (lf 13503521126143398363182) (lf 8265042148516679974936))))))
set_option maxRecDepth 524288 in
private def p22922 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4041134c898e020f0a642c3ef07da1912164c05505921214058472185ea0ee2373c7210ac5010e16b80e300860afc3734c7f8202137a63bc4e519aa1382610c053038230821adc6d704e50d4e1a9863d06b502f607880bc8dcf020c373467f810619fa639c065195d09de03282768da703843694c4180de3102338c0670ce11cf60e88c768e770b6463f473985be32e239bc49d19111cbe0e88cc88e5b01bc662472b83a232ca394c1d119091c9e0418cb680f7018403d407780c201da03cc06100f1064e042819284e70194139409b8106026a0cac0850329108e0338422812f020c04b44538112114a210c06708411096033842482b3018c0ac415580c605520abc06302ad054e031815288a3022422840998106026222ac08908a91c4639c87108ddb1ce437646cf8e6e1b3a355c7370d551c8e39d8cb08cdf1cec33747138e761caa381c73b0e251c0638187008e431ca439346f98df21cba38dc6f90e451b4637c871a8d9b1c8436846cb8e5a1b2a339c73d0ce519f639e86cc802f19f400b46738ce6005a337c66f002d319e073806118cd312e085806318e530de0478c4a88d3024423440b5811602d2058c08b01610a160368284856b023c15a423b811e08ea21ac06f0869059e0358166810301a404040af811602ba056c08b015902ce04580b29837023460d41a9811a06a20d3c08d034d06b604681ac80a3014461b4c1380da304a652c5f50cb5319e652807682e70794035817318cd33662c3803699af19b432d4c9181d2324266ac4830ae9334e1ea865b0bea0db41354c2181ea022c05780ad044e08943358c209943076434d8c9f04091a6e0ec80650686328205ec0bd092e158434d873b0d8a1c6410482fb099d33462b9865a999f07a42b58226999b1574665c4f10a851c5e2f682ce8def1c8437b46db8df21c5a35dc73b0d7519e600b86790db53326083816b02a5331e25a85ac84eb019413a40bd81e2125c05e46a18d4202f2662c1030952036a410c1030956036a33ac0170cea1a5233fc67f0135206e40d839f1041330e18380da99831c1434247358e6a1c0c38083c4997f11ac270469d817a1c5434e4cbd8972146213bc277017932ee38387158e7a1c52384c0ff044d1a7e05e869b0d3e1cec39b86850e1201e40048420997307640428cb898cb0d0c6324cb982160d0c33b4cb78072026a370c6890dc132d631984e48d4b1a9405e46758e6e19d2659c06102de0552658c69b017932be62d82748d2f1a5c36d4cad80c232b203ec06100f932b601e8076990b05bc07382d718c931fe1df830098cb018463f87210db609cc008800718c931fe030868d0d6e321213bcc7f04ed32ae64086be8dc71c843714ca9846a0b3a387c6f90e1d19fe33f80bc994f1a7405e4c6d817a31b40c94ca5992a0812651c6890d29328608581528e7f0b9c1db42a9810e0aa2378c73f0de1327e64086c88d2f1c8434b4c8f811603dc1638c8e8cf719ec38d46798e4219e238ec73f0e391a8e35180bc993b07b41dd4c9b86ae0a4c1ae4c7981ea31e264cc3bb03ce0f8264bc4b90ab9315e06180c918ad1b7639d86dc8daf1cdc36b4c958d921a2639b868899230194648474382de081233bc0630ced1bbe3a186ee8d67035c1dd4677817a1a7c33b86b302b1324e14d82cc830301340c04c91807601da349c73d0d25323e02a80ac8dbf1cf436f4c7f98fe1b5a63dc21f07c11b4e0e781b5017a026433fc69b0e761a4233dc0bd0cfe1a92338c6d30db619c433d86850e1a31ea646c69f017931ee63d807a99171cdc3844c8987ce1092643c1010ae208b2642c077000a054a373c09705fa1a4c39e86e69907024425380da98fb31f405e4c818e6e1aca63fc7370d3d31f63508c4302a51bae33d86ea98f700242114c798116070462b46af8e761aba635c06318d531de031803d01ce05bc63ac07718b302f462c86848d831cb43604c6198c21b4a639c1d702a531c639d86d28d7b1cf435e47058e761c12637c195017a31b635e873d0d3906ae04681aa98d7042c634c0bd0d3e19dc359815498cf04340b346b58d6a1cb436c4c6582a601dc631c6af18c31cec34246a98e7a1aa262fc67b0db53176077820498b71b6c05e867b0d451b9617e80bd0dca316639d869a98af014c0564733818a0eea340c6810e650ed612f8c48835f02340d743b3876a03541d94c5582c20d62629c31f06751bfe11c80368d071c9c34186ff0785314609b81c4989f10c41fd431b864204f419d430986360c2406d46178c2e196a626c21b0142071a625c2ed05691d062fa840b090d139e32f86110e821d0c39844dd89ba031c2734c2b87e230aa624c36d0671311e06180c70ab9311606380d7044d060603480fb03020202621c72d0d69310621a859f0b4e191261fc321067130f606680d3006d08e611b82390c8930ee32b818b0a6130e625c80da986f03ec03481890892020261ac1830a611c7e39d871e986704340a4422f8182033c1154229845e030c1144c3189561392617c0ff063930b6174860a9857024425784688aeb15d432d4c2989561394061855c984f19ac32d4c2589e613d43218339184709a412a8036847708ec15a4c218bf2196a60fc05b039530763a187409837046c0d44c1989da13bc01b4c1785f6185260ac39b0705304e11d82eb0509232e26284c91195) (ReplayFast.packedGroup 6 0x10d26efc47d1bbb0fac2344ddb81fe0f2c2b5822a9bb314e40d746a3810e02144e6838d1301018e03181df0d450fe627983f90c89375e0df814e88b311642ac4cab83ae042c0d9816b19551be637c85fe9bab104402c85969ba702ac2fc848a9ba308442bb4dcf813e071a6e6c4e91b97193c322436386c6314a6cbc1e71b2d371e0e381c500a602c26e2c461091936fe32c845b091533e6192813106792f9e2fc80ab059d2e5e1cf83c28f6f02440478cf88f572f9c4f5843b17dd1e8e045808f0bee099416845bd84ae0cfa0bcc1790a4a16f20bcc1790b7b024404786ab0f9505e628f87b702f214a428f85bd019a02fc26f87a30f56130c48b4a93898a184252dc091011a150252bc61f09c9293e2dc82848b7b024404585bd0896111c24445bd819a02fc048808b005e006c2de841909121234518c62909c916f606680bf0122022c2fa85bd1b91241e5818961087a2c1a110c22107c1240660e866091fb17bc32d47d5811602346e347c18bc617943cfc5e70c1505e61bc81788f0b022c0468784857b0af415c8a568f1f293c15d8b968f0b087c0e3477b81220234275854282f30db43c2417582f2032c0648dc50f1e0eec01580c902ce05d4296877b0116023452d8b3902e636fa0bac37b02ea1dea0bcc78f1b8a00ac064816701960ec40bc47978b3a19120bcc52d0ef6022c04688fd120e1f043c281b7027a24020bac17902ea28c23c7c797005603240b3852d0f1d1e4634086108f1f1e3c1d187d48f0f1e7c3c8839d0f0d296e045808d14b528c6045808d143328c450c8a93036e29023cfc39b07461e7a518ca3116553726272848a9b8f08640e34dc5811602346e181730391370e0458dc1811a071a541c08b011a07223cbc02b0192059c2968796946f06e40d98a3694632a0c0dc8a30943306cc0da8a188f2715243c94a5b9672296c0db8ab49b7f296c0da8b6a9b7b015c058423f847e09043224dbb810e0b54351445589360f9c2128cbb08a9019603282310cdd342e1f48d0a9b73127c1f38db78b3610926dac089093a1c8a0f0c2df03c232326d9c0e301da2492123c231048d36c61b78daf82720cfa6d6c0f7058202c26d5c1ed071a069a6d4c47b0cb5369e07f81e901b508d611a82b4809f013c0404d9b9b360df46d381e7044a0ecc14d833d037635d41cb4da786420eca6cdc1e71b3534a669484209b4b17942f584689b4716e421a4da18072367e23780989b3b01640a645ab8b560a126cdc525045934160eb810b032518d666286948adb037c01c8d050ada137c0d886349b330a6c4d64d97811e0bb406d4d9587160eca6c9c119035d364633986869b1f00ec03b4c6980c631a2370c6e10551363611982a88d7f075c65886bf0325362e07d8189010136262c1864d0c89361e18885f901460b3a20dc4af08352a06540850914f930de1c68c369b0b146c29184149b070e9c19383909b0302ac0e54d7f85ce0eea6bec4b91859139e26384e69af704d419d4d7984ae0ce26bbc6650cb5053e08781a68297053c00e814a9aeb0bb41dc4d738bce196a6b8c4b90c1535be07c84e288370fc421a44138826008420d4d6d81f202c26b5c05708fa0fac20a4d698c82165a6b3c321072d359627585009ac7099419e4d6186420cf26afc40b0a01357632785189ab7193c1ab4d5984be0cfa6abc6670cb5355620585969aa7193c0b083569aa30abc1cb4d4f8af617726a6c21f07b9352e230853c9a93068429f4d478cd20c5c1f04d4585da0eda6a1c6690cb535060a085009a7f15fc2be80369a7b13ac29e421d89e214fa108c21d0422036a69dc143067934e615785de9a6f061c0e24d35855e0e4264ec2ed071a3272006c0650e1a322c62f8c8d001a09d2699c089093e1c8a626cc4d01b6022c0e34d3180ae02ba682c1011a0934be2118cc100f534ae69589d105c627724b1cd2f12c607844b64d2f83ba077c4f943a585b20efc1d24d2d8b021772695c2db05b227d2694ccc100f1349e02580ae8ab31564692c4f10a79348e0f58115034d34862fc848c9a3f031c2c08cea9a3b046419081a69a3705d40b3415383ba0d0c0a94d1989e2154429e46ab8bd21aaa68bc1a70356046c29e46798cf209d266cc0ab038d30462c48cd8980f304424b84a1180d3046608849518111ad61fa83f30c891a6e1a1869b0d6a09ca68ac1b10245344e1eb865a9a2312a421a4d0f85422792630c231195a31841394d0d863e0ce2685c443086934260f981669a0f17ac2f1463588d60262316c6350c5a196a682c56d0455340e32b853087030e040ec81929a030edc1dc8327072d33fe1d580da90430b9c0fa8820987307d461c4cfd8292053c088833899f7182c67cc5810bc5180e30180da8d8f081c04c86930d8d33de642841886a312e4675434d86a20d343224c3985ea30e2355c57b0bc5048609086ab0d2933d62f385e2992b32541034cef99de0482679c473013131de67880f518ed33c631786290cb50f261e4865a993f327c0aa4cef8d5e1a9a676c12d049e00da675c2f50c1532ae0aa8cab032933a615b80b08a2f145c6204ce7896e0fa421a4ce58bda0b32671c1f119c304340b34cdf83ae042c0aa4cdd8bd6196a66dc1d702a933560188117067609aa664c59508313316344807699730fa420c4cb780ee32ce34286af0e5532c66408154995f)) (q (ReplayFast.packedGroup 6 0x255c0c68ddb037a336c59e49578b5e01a4037879b13c601ac581816d12ad2cbe035806f1606041c03489e3007605b40368bb1018200645e582d705fe0adc68a80ac950301a403789e30076033c01380990e4e06c40dc81b7056e2dbc59e8c371bb62f0415d8bca946b01a403789e3007601ac581816d00ed04860dc81209413282459781b7148928260dc81b3146923de2df84168f371e6c21f85af097e130c26584c9086e1e84037806b11ee05a45048a810c762c4c5a9c16f17052a063d080cf018201bc036806b00520064113822d03760f541e387af0cb6260c20b8b13176e283e5fb873916811ebe32d85f50bde1eba504c8f702d21e6c21f85af099210dc3d080cf018201bc0358a81141e08b41ea8b5302da2c4c29884fb14112d4e2d7879b11ee01ac5408a0f019e05a4060822d07aa132421b87a100de1ef456485030a6228265048aab8b22196a540c17102de2a02507c06f00d62b7c0b68a9694131e8406780c10052006411683d50a02261632d8417130717c43e848f78f3610fc2d784bf099610dc037806b0052006447b89570a42260c20c89849307260c21f806f00d626163de8b13031600ec0838cb71705260e037806d00d6062c4c18af316be2a9c01d8107196d260e2ca858d00de01ac1b78a8115d600ec4b4c231195a1a1c33e824a86df01bc1b78969056e260c03786850d0e1abc33e8155000a00440838249153d25a603789690d0a260e6568d8f153d25a6037805f004e1abc0aa81570016041c08583430e462a1c55d82dd186e2aaa1b7c18b00de009401380b903ba075c0e88b7916a62cbc5c5850b0a0631843228341071636541b7833092af1e843ba493f89d2357a47bc7a10f77061c3ba479d8a7615723cdc06f0b5e01a447b478b8bf202ac24745af899216bc3d087d08df3172c14f829b0b32274c4d382311bd118ee0c384ff0a6116c606880cf06820ee42d845af8996130c25f843d1ae619a430e8631086e132432c863b0df21e2c2d7879a8f1714cc06780c100da01ac034805f136e270c4ae89c5136a14ec16d89bf01120f9c22886db0d4a07444c4869d831608b22d7c4f10a6601ac034869d0a7616bc4b7893f12d11a7606880cf00de01ac0348a0f0a32166c327864b077216c43c545af8a661e8401480190f3a148420c85af12ae074434e859b0f751a76034805f13ba282416b808907ce1a74228495780d21f3c2cd89eb031626723cec5330f42033c0608069045a1e744ce8997127f0f9c6dc8cbb08a11e763ba82030f391e6e21c843d097e130c25e87a1019e030403489e113fa387c29d8521090e08b43b1879b0406264a37cc4370992132c25f843d087235cc32c86690c3a18ec29984c30f42033c060806d00d601a410e86f913c226ec4b289ff12fa387c1708521045a261237cc533019e0304035806900be387427f8521045a1be44c182e1127e256449e8957021206cc04281cf18dd24fe37c8069130a25c449f81d1020e05ac709498581a2033c034805f010a042c0eb873918d6329c33b86bd068206541dc81ff1321260e035806912de26144aa8cab13391be6036806b00d225744ba89451956262231dc0d3019e01b4035806900be15744e1896d141e0b842cd863b130602140eb86f90d4918ee06980cf0aba01a403689c3141e166c037806b1c4216c431d85190c9e192c3c5463b80de01b4035863b0c7e190c2d6835d0f15388601280cf035e0344037806b071a0ee432785190c7e177a70fc069087201ac21e8965086e14c461d8169030e264c3de81d1020e055435887151c3e14cc655897d0a7627e41f384509c3f034c067855c9c3b00a400c85bf0831386e4918941123e06d449f4923924624940db8970924706e40d989229c3300a400c85f11c2f164420b4e15819e03040b4822d0f69048609080988ea701a404180890ea624bc23e89e49c2731a4290874c9a5f0b8416b89eb0c42273a3c6ce0b13c500563c68788800f00540038d2e9c230c4c1f04e0f887e2c4a706c76b0ac6130c2f887629c0701a44f047bd80de1ef421e843f157d1ef60378069129e10e44a647b580d601a470147a18a3e1ed42e483790f4213242e287bc8f1b13243c64e0b887a10fc5f044218d0a1c142104e09805200642c884189c0f17dc32d45638ed613243b94271995a1a14138872286f3158c29483789c073804701894900d601a4702c16b12c1380e0358e0100d2263a700ce0102de05c453c4e01952205b456c4a3192d605ac4a9437986f2195c06980c10cbe295a1bcc0cf0a3e05a4060806f0052006411686650cb61dbc1bc85c1083228c45f58be508761e82518c06913cd27ce0b68b068ee305bc5ba476f81a6030451847498182034c32fccf109c916c6035806912da0d0c4f945638b6214b43b587770ac61c9460e865f0bfa17143b945b18a5a1dc42d8876e8dcf198c37387489bfb37f432d4dff8e021d2a6fec019004e17d42fc826a9bf7041c6344df982de05c453f4df7864e0d726fac06f00d601a46f9cb0313c637c60b78b6e9bdf17dc1328d699ad20ce26f6c06d00d60c7c1ac4a5780d601a458389e702de2dca03cc0d30182295a004c68b0e1610f4210800900f10e960e983a498c7318c0ab4deb85ae00326f4c2d718e519c633882749bcf08c417082749bcb012c07980809bc730f421a4de1896e) (q (ReplayFast.packedGroup 6 0x18d615f86350e4d23de1538c148f370b5c0e8805f06860efc139875118b51b66060843701a61384014801911ed16c600c8d6d0b1717cc32d441f85ae08c415f867f0136107c34a86d704e90b56036806905ae0b544d942b981a201a401382b7056a162c49382b91255162e15d82bf1341056656184371c3a05621b7ccf109c105663cd8ac306de10dc036806b00d2017c564858b141627a44e1896d087212544fe8b530536196c4d7866b0ae608c42d8899b03a203bc14f89db05ae09cc36c86d71886323400581588b170dbc561879b159210dc2b585690b1610e40348029003230144fc8cbb13c1301603680690052006465d89ba97232d4c32d49f980d601a432d8b5312ca264c0e880ef0cae1be624a806913f2272404385e70bd21be24fcc0690bce17a42e986f9011227e25a9c4ff1c11162e3cd806906de2b0c4f3851b030e15a40128019029a196c199850b0a0619142c587b895931e6c034806f13c6195c561851b0f7d1e6e561836f0f362b2428d8b529717034c060862908ee13825a9c43b087e0ff4037806b16a6159c2b88bed163a2e2c0c3816f0ec92d4e037806b004a00645cd8c0d1636061c2b5814d02922e2419b81b101ce05bc0e88b9117492b26561836f0f3610dc0378b530ace15a456481870a5e37ac6024a35886e039c037806d087a2ec45408a3495932b0c3cd836f16a615a42b3843700de00a400c8ac9197630167058be495930dbc561879b16a6159c2b58569180a2b2428d80e7086e01bc0358025003205340a483370362196c7048e21087a2c4c70f8ba09c43039c0358b151746387e0e88b90980b10dc0378029003232ec5d34ba996e610f45b74ba7970610f45c24b53886e01bc0148019174e2ea421e8b53180a32ee27f8cba980b30142b88b8696a715cc2b78b52975301bc014801918062e2c27f8419082a15cc6524ba7959201bc03580250032039c5d48c0317da2c7427f818703a205340a4833703622e445d34ba9959210dc21e8ba91c3b15bc06980c119e2196c6fbc5eb09c132ee20c8ca508292ea6073806b004a00646028bf3164213fc0c381d1150205245d481b1172332546564ac9886e01bc035802900322b2427f8419082a17d432d85730ade15a45a9816f163a10f45904b53972210f45c54ac980de01ac564843d18062c4c2b58b5295932b246028b150ad605bc5c24ac98ace15c458b816f170d2b0e3cd87c38f421f223d6c64f1bed1e262df84e486df1e6c21b806f005200643c487c3158e1ef4561836f0f5a105c2628ac886df2b0c3c4806f00d2253c3e18ac7156e1ef40358a7d00da2a9c3cd80cf01820dbc3b5816f152e0a6c14f8227045a2a7c55781b1077a0f54021865b090a286a1b7c79b0f1201bc3e18ac7156e2b0c290816900de01a44a780eb0f7a01ac53e806d154e10dc0148019150210642c6836f09822b262df87c695871e2403787c3158e1ef456484370ad22b0c2978dea958701a4037894f00d629f4564856b152e05bc55b87738cae1dd23b1c7bd086e00a400c8415082e14bc3b184c50b7e1dca3e1c06f0f122b242b3879b086e034c06084e50b7e1f0a477c4e90a011e26477879b086e2b0c3a4843d019e0304036806b14fe2ae45548cbb0ed605bc54c822d078e0d9455e83430f1132ee6648377053e32ec5594ac3886e23bc21d843d15852b2e2da84189587146c70e8acb158615bc6f54e1d8a36159c5608e090ad2196a6f5ce090cb523be03488ee9bb701a4036894505ae365614f89468f37157c3cd4d8f80da01a44db863b13751e6e21b80d301821e6c32f84cb1205247614f89d8920701a447c479b899610dc3d0806d00d61e6c481863b030e363c48e843b1b2a039c3a48bb9162a08c40b78cad0e9a1a1414f8c7117a60b5c39e841f04e91b4e04286d29b2b1e8431d8d9519e229ae0c380cf018201b45354d95830e034c06780c100da1394535cb8517720a7c34e822703822f4c1de81b1008629aa48ec18701a6033c060806f00da24746ca84e5177a2e2414f869d044e07045ea83bd0362010c5374d9580de33c45c485e7195524766ca8cf100de24726cac7a101a60304037806b09ca2c6c0b787749b1f10dc3cd84cb1b1e10ec14d80d3018201bc32f8ba49b1f240c21b87a10f3618ec2658d8f05361e6a6c7c0d30182197c5d14d5f85be319266dcd43045932ae6a1869c920732ac037890299571e6c26584370e9232ac664c29b154132ae65587a119760db43c14cbb80da2aa416b80e9046201ac53f80cf0d3a2a646fc81d10e5232b463283410d0a2af4638872104ea166c566469d819e030434e4cab853e2aca637c76f0cb531ae01c8c748f37132c21b80d301821e6c32f8ab88f37132c3cd8183086e1e84037853109fe31863a48b9a8f3710dc3d0806b0f3605a46fa843b0a6213fc580816f16d91e6e3d0879b0ee92e6e5f5896988762f923cdc4cb086e01b4290879b08762cbc5d98b7317ca039c540896917392cbe21b8748950300a400c8cc892af37ac00784248f3701bc3a48bea899710dc3d0806f00da01a40148019099616bc3cd89e31762382c4ab8ab709fe14c420c81690b2a28d65cd8969807a25a24abc79b00de16bc03489e317da01ac581806d1762130c26584c9019e047c0b68107146a1a14343868d0d5e1a4c35486eb02a62f645408a5f165e) (ReplayFast.packedGroup 6 0x1d245604271886e002c21d843d01a603043cd84e51582002c0ac854713b61d5c138479b8a4a1dd23abc06f00d6192c28c84fd0ead1d960358b0114f61d8e32b87ba8eaf061c3b2471982de18ee2b88b6c86df10f421d800b086e02f448d42718cae10dc2e5829b049717a42cb4183887a10ec005891a817b034c060836e801710dc0148019030610542908019086e00a40c184170b221654005865700d2105427f84fb017a05642a380d301a20304037806b0a36146426f864b0c9e09c41be83d30b7e182c31d8953128e2554125860f0f9918ee250806d00d610f453f8aa915422acc56681df046203a42a7c2d70b361d5c639427182b2151c037806b086e00a400c8183082a13ec28c863d09fe105c2ca833c849701b403489450b3625520c1c437001609c40c384ff003200a420c81590cae18ec05e8b9103061d64125871f0e32153a38fc06b00d207540ef89588e3309c427f800b003200a421b84190cae18ec5c887590496199c47a8183017a16d432a80d301a201a430587190b361f3a38cca0d01de267232ac06d00d2270407789888a9f199c335829f0abe009400c814d066e128406980d100da01a402f86550d4a1c6c2a785b50c160d844d087cf0e32166c32e89b88e3301b40358069138a25bc4d889dd133a27d4118879a8cab199c0128019029a19541b089a08cab0a7c06980d100d234ac2da860a849702f421e800b04e2009427f8019030e053419b843702b2195c31d829f11ea1284036806b00be195407381d50eca01cc0b78af515fa2bb416b8231191a1b3c1254655817a09c427f800b086e195c31d818311ea10f448744cd83be107a138c159017a002c26687630abe128421b80690cae09c44a9871f0902135c2b8891f128203843e887190a362a044a142718016056405e84cd0ec61ebc0ef84a1053e09c432a848112091956036805f143e285450b84750ae22874509808902de24aa138c4a108d61ebc0ef829f00da017c04180df0caa11d42b8829b12a22a8c5478a9d127a05bc656827118c5254606f8039010601b402f895102de24ac03b8a9b0d0e0afc349809a92a301b402f8a8d083e2a2a49ec05f151e2ac454e816f0e6e330465646558caa2aca3d7c46b00d629fc2408571142229c40ea87af053e29da3d7c06b00d224f406f803900da29d402f841f053629ca3b1c4cd086e1d2448243d387a6196a32ac0df007201b4554805f083e3322266c159017a1284005843700d210f432a840b099a157c2b08c3b12811336034871f0b2a250c6ed806b127a077c235805f099a19ec0788d948cf719ec26744cd899a1c6238fc0830112247c23e89508e3301a403689450462376c035893d03be017c352871b0a9e31cc30680d301a201a42cc85fd0c16255232ac0bd087a002c0348ddb0cae0564035893d03be01b44a2846b094210dc01480190832195438c860d099a172c2cc829b001a250c2128231001e31ca38cc0691bb601ac49e81df01a6017c3b18e190f5e250407784cf0e321c7c6da87230a9a254404185331bbe247a3d7c51b19551d8e28d87c68cab002c05e8069087a195c0ac80cf0182157c2b084c9130625040c5822d02af0f5432d40bd801610dc0ac80cf018201bc014801902ae19545638657017a157c2b084c909862a5c0c5822d07aa1ebc4c240bd80de01a44a78a350cae01ac53e81df092e03ac0368aa7086e017c0148019017a27e464686a50d9e1b5c3688763082e11ac267860d0b96166414d827504622a7a3b1c595153e00f4118824a817b01bc034894f146a125c0358a7d086e00a400c8a57152e05bc05e84170ec616543aa89fd8e7a2a7a05ec06f00d629f4034894f02de28d40ef80eb0a8e017c23580bd143611f4562853d1b6a13ac3428a81195a2a7a05ec06f00d629f4034894f02de28d40ef849701d6017c04180390cfe02f44fe4a578a6601bc034894f146a01ac53e81df092e03ac02f8a570d4a1c6c2a64a79846209ca52bc0c100de00640418089010a286c5628a87037a11f40574a3580da01bc55382d713fb0a7c55749f981a601bc04180891436377c56249db80de01ac31f86390a31195621b800b09fe2e4432a87be8f1317f43b3c39f0cc1055e21b815708fe270a0abc43708fe01bc00581590a8e034c060806b09ca137c23a815714fa2b140ef849d0f1213ec29e852100de01ac53e8069129e32ac54b816f0ece1dac2a487768f1301bc06980c109be055c2408a1b0cae01a4037894f010601ac53e806d154e034c06084e500be14c40b4892b0c662aba0abc63b0caa2e42005c43701a603040148019001611fc0ab84190f12270e2b7865a91eb15bc5c84157801610dc0ac806f00d613fc55b8a790942077c0ab8a910ca715c43a4415780da2a940358a7900d2252406980c100be07e40b7818d0e9a24ac28d8cb51559002e0378069001613fc4a48ab7087a2ae2005c06902b210dc036806b00be194c25088f51572279c5838bb303be2a040c18b9d14ae2dcc01e80e700ee1a1438286af02ae1cac005801304e2109247ac653087a01a447a4653886e01bc55b8beb1386060e0c18b910ae6194c29849c380d201bc4f18df5146a2dba4d9c643135f18f428c49a181a2033c33583b8925703a416b872318d21a14002807688ff034c060847f1c321382393c0e900de01b45ca8a53007a)))) (q (q (ReplayFast.packedGroup 6 0x5646378a0082b31a74034806f00d6259c1e389ef03ba01b44de83d113aa0b5c1a1815901e2127433b8739010625fc0de8934893b12fc26087c70bce12720c3c06f00d2062c2b8806b12ce15ac50181df1402125c2b9810702b2087c03689bd0182146c0c3897f010a13f414f89d501e21ce433b89ef0682366a27ec06900de01b44de82d7053e27520c3c06900de28040d8806d137a10dc02f81bd126a196c041804101ca38244fb8cf3053e1a444ea82d70e4505660c5806d00de01a44de806b12ce033c0608025199e08941138a0307a20f1c2b881df13aa27bc50082d701e20d0c24b87390cee25fc3a787ad034d01ce0dc86c6808b18fc280400b808a2cbc005406391de14c2005c063001601bc034807313c6278421c89e680e7002c031804502b201bc034865700e61a640c38a010ac21f220c3c00b00c61ebc0c38657086e05642a3806f00d6011429884fd0a32192c39380730d3201b40348903087215844dd89ff0b361f12393c0d301a2182c37cc5e70d4b187432d469980de01a4071c993133210e44ca407382b2151c035806300d2002c3d78187019e0114060822d078e258c11381c1037606c41e883bd086e01bc0368657187613f428c863d07260a6c03984a103f20ae40718d8f0c1f10e44e042b9927210e449941f993a610e44ec40e38106017c16b80e305721b92039c06f00da01a44de89d5126a010c4d4404580c6002c0ac80cf00de01ac034805f0abe01cc0fc86990d4a27dc4ca8967129e062c2b88cd103be28046108497126a020c02280e508e60a7c4ea82d70cf619fc30782bb140a17444e546a5886e033c03580690d4a25344b28993030e077c2b88cd113f63084292893301ca1be2352c0690d4a15c4393829f13191c9e35285710cae15bc21b800d8cb60b5c034871f0942151c02f85b10e4e2e2c6d98599132e003439b46a587c610e425080d301a2033c034805f0f5e1f344cc818703be33446108939053e2764352870f084a16642cd879f14191a9604182d701c61a9234cc1f900c6002c037806913c627844c784390ae2279a0fcc07300c6002c0ac843700de01a40ea81f913c62784250843907c6279c3bb86990bde24ba34cc69901a60304034805f004a020c07080450d4a34bc16f82dd09c2277c4e3846b013206c40da87bb9b5625e23bbc06900de278c25080d301a21c3c21285990b361ddc4f545ef8ade16c432d41f98a3607e22d8c65901a6030424185b109c107e60ac854703f21eec32c85770bd610dc06980c109c217bc3dc47cd80d601a44b287bd887225aa3ddc1590a8e276c00580630cb615bc3d78025030e006428d814d066e165c3dc47af80d21ef44a947778c3e182a393c0d3018219642bb8cf109c217d42e54183886e034c060806b00d2017c4b2892108720114070896b19e2138414d829f08d6256c20f895e80e7018c005843700de01b403489bd137610e470e89c080c710dc06980c100de01b40358073030610fc0318bb115e62ef43a485710ade2d7c0b7865b19e2138414d829f08d6120c3938bac80c7018c3bb89c3165e1dde0318183087e01cc00581590a8e10dc06880cf00de01ac5f58ac71636061c0ef865705360a7c5ea87770a6213f44ed85190b2e192c32785cb1a8632ac1dc8b8917fa0d0c394477785ae03a4035806f163603440678cd1171215dc0b787290cd631941a083b917f91d960b7854b992a01da24ecd571955018e0c1843f00e6056421b806f0eca127403182310a960a6c5d2454b81a603042a5449d80de01ac53e8ac717160dbc51a8ac5152e022424e829b13f91d960c1843f001610dc06980c100de152c5cd47578d0a01da138c51b0291018e32b8187030610fc0398159086e034c060829f00c609c42a5c6291bed09c632c854700de01ac02f8b1b17aa2e242bb81df02de1d343b5892b0a961dda031c183087e01cc21b806f06de2f540c1843f00d601cc037843706de2c6c0ac854701d20b5c2f382710b3209d462f875900c612742528c070b9e303a38cc2bf01350dbe2b8876e84e317a42e5418380e6002c0ac80c100de01b40358be1157e2c4c5db818703be060c60080eb092e09c41b78b830ae6196c3ab829f17a20b5c38c827306820d0c5fb8763878e366a3abc06f00da2edc118829b17411c66037806d176e0b5c02f86d718be32346dd8083178629a41628c7886df01bc5f08abf030e01ac589816f0f3509c60378c01092e03ac0c3806b162609c45d3856102de1daa138c06f00da2edc0358b13019e03041168227078e06ec5074183886e1d24005807300de01ac5898571170605bc5f08763157d01ce005806f00d610ec21e82710eae01cc5cd8719160101ce0c187570ade15c41b7827100ea01cc21d800b02b21d9421d800b0eae15c4138816f12151d96235806d00d6017c5788add03aa196c2418a2905360a7c574841f15f11d5e138816906de10f421d800b086e01ac3b287570f5e05bc3a48b148f5f033c060874914d62e145d1822d07aa0cdc6fe4765886e01bc6304271887a10ec0ac84a1001610dc06980c100de01b4034805f0eca077c1388b9b175e1ebc27280790c661eac5e4859b01d2255c49547af8a4e1e6a138c437001610ec21e8271030e149c3ab427182b2002c21d843d0eca077c25082710e9a01b402f8cf1177224ac14f8bd28eaf) (q (ReplayFast.packedGroup 6 0xec05d806b160605b41058beb01d6041c0368bb100d2017c013824717da077c24b830104562f2c16b8c910d0a0e063918087010602145e08a5f167a0a941618c36845701d40ac800b00d601bc581816d020e10dc01d80bb04162fac075824717da077c24b8301019e03041e5822b036205540ac807500de002c01d806b160605b40838cee860301ac0378b0300da2ec402f835317b20b7c1a1874f18f9091e03a806f086e0564005803b017601ac581816d04162fac2a387a109961f22105c06b00de2c0c06980cf0182017c2b8819309be139403c8a5f08ea18343198bef0106037c5f4807717960b6c24f86850d0e1a3439186930dd6077c1808bed077a15b20f0c0c100323454057419381a631da03ac4370a96002c0ac80bb053e00ec037811f00d6062c27d829b0d1e05b403a8b1b15f62bac36a8b0d03c228ac1058193037a042456a41e180d601bc036816d15e6062c01d80c100be020c15f83810362333c1238b1d0d9e125c0f04381857e025c34a86cf048d064e035806f00da2bcc16b843709f62c6c0c580c100be006410581bd03262b5436186c1010a076437586a10982124c17f8b19056e11f4058420b819e030400c8225044e02bc2428c26832701ac037806d15e60b5c06980d100be009c0d881bd15aa02140ec8381032a064c57b853306fe377c15a8b19056e0b1424986e5077a082a36ac06b00de01b4579829b15d608c416b86570316033c060802900320f1c36f8225068206c413986d50d26025c515820b0b221b862428416812f0afc04b46df81a2033c1e383b11ac20df2347c0bb0cae062c3ba454b82b2002c05d854b0cae062c34786dd82da1dd21e2c2fb07891a3e037806b1c1e2c6a2a5c43709f7034c060836f0ae232ac27243e581a2030401480191c320c742fc85f7082d082e668869c83f707746af40bb817601bc48640bb8016056401d843700de01b403580e702e20f940fd86dd09f602ec0e88b0315e62c6c57d843f0d8e324458986870d161a3c32b867d0d961b44105854b0f9214bc3ba454b80d601bc0368af300520064540841515d611ac11884cf05f6092227dc159001605c4037806d00d6152c5de8b1b17aa041c27d454b82b2002c0b880e700761b1c2a546dd83f60564073800b007601bc03586dd0d8e0a7c38d8b028d8f157c36346dd87ca0564005806b00de2c6c0838171097f039c01d8cb685fb041c65941fb87ca0564005817101ce033c060806f00da01ac0128019036206e40d981fb177a2c6c5378b4503a202b40d382b706fe0bf464782c1174a2f1c656823105ba1b8217ec025019e069c1bf806b00de2c6c0368bbd17aa1ce46488c650d0a2ff436e8dab1b1a2f1a0fdc00b037206c40ac817101ce01bc060806d00d6017c00c843f0e4e12fc5818af314562c4c05780ad08fa0adc14f8b1915f61ce4044849319221a1434687230dd607ec17e44bf804a06c4067800b02b210fc39381a7037201bc060806d003212fc5d88a53176e02bc056829f08fa12145d68bbb0112124c36f8677071a2e545da82d90e791b7e14f8c92897f002c08381b102b210fc39381b902e201bc25f8a5f053e296427dccb3192112fe067802503520564037800b023e030400c80af015a17e425f8c8f053e0cfc36f8e0b0cb61e042b4847d09f614f225fc4bf0e72030400c80af015a17e406780250352074421f817101ce01bc23e853b17a2300c32d87290ac2125c63283410e6e2fdc4d08754897f1ce40608019015e02b42fc80cf004a07440d3817101ce01bc32d87650e6e125c25f8499092613046048c0b0ad218743e34765810e02245e2838d18ca2fea39cc06f004a0b5c16f82dd179e36ac5df473783a205c4073803b00be31d2393c1b3036205c4073806f018201b4035805f0032282459a8b3d15aa2d0405781d108fa2d0c14f808909262cdc64882d718b11c6e0e887648dbf0f940ac800b02e2047c037806b00d22fac0c686c70ed51a460e880e70ec90f961f281d100d601bc0ea8b1d0ace2cba1f2c3e5165d15366518c9087cb0564005817101ce00ec1f28cc50d910f962af8159001605c4073820700de002c0ac854d037201ac515810700da294c52f817101ce00ec21b89c308fe29a432b8b8b053629b403b8a510eb20f9403286848a9b10dc2f7415980de01a4005843700d6278c4b3810702b226540b581d102aa320436486910a9a280438d80e10dbd1c6e2af806900de01ac4b381d102d6081c0dc86df8bde24d22a6c55f00d201bc035896703a2041c0b5815519021b2435c871b019e0304012801901de081c0d881b9036624d44bf80af015a06a42fc85330cb615a450184970a991a46034806f00d6259c00589e302b226540e8810702d6055464086c9086e1d2450080ef0d8e081c0d881b90d2224d2363c56109951a46077806900de01ac4b381d1020e05ac0aa86b70dd6310c03689bd0182017c00c80ad056e1b1c4e586910582132426089d50eaa0b5c35046c781de01a4037806b12ce0744083816b02aa320436486b10dbe01b44de80cf004a021c16e823318d20aa425f837f040e069c0d9897e8d23030400c80ad056e01b40378069137a0b044ea82d701da0bfa0c3c1b9030d19de0608019058602b227ec087046619ca24ec041030f038404c415980de01a40358967020e10dc0c3869d07aa) (ReplayFast.packedGroup 6 0x1040dc8c9f040e081436383bd077e27c410587230d4e048a105c06901a2033c25184a1141a282c6b887210b4216741a381258a06191205cc29f0175026e03680690c1e26ea032c0bb031605a403a800b086e10ec092822f00ca056404d829f16cd026e036815916ba041c06980c119221a14357820b170e159c32f4065845e049403a843b001600ec05d818b02d210dc036806516ba28ec14d82bb01be2d1c235829f0c6a2d5a032c0bb053e08bc09280bb031601d4005824700ca037c0748a3c80cb10dc15d847508d6062c0b4810701a6030405c8c910d0a1abc105809b00ca292c306856709c90aee06980c10052006426f852f0829026e64886870d2600ec15d809a817300ec0838a3d01720a6c5a540658076041c64882d70d0a1a3437582ff0576291c14d808907ce019451c42bb820e324434286af02a61a1c349803b004a02e404c82bb036206dc14d8b4f169236ac5924247845e01d421d800b007602ec0c58169020e290c05c829b16a108be0058169045d049603a800b0176062c0b4822f087610f401d810700de01b45d38b61024a292414d80b916a90496092829b16a904960368b610076017c118812508fa0a7c5c68b6901120f9c6c88c90817308c404180df195a1a143578c7100ca055420e80b904e908be08384be83c303b463440bb8016047c05d87b502d201a403a843700d607844b0843d059227ca0f0c00b017605b40f080690016047c05d87b500ea10dc70184390ca6279a0f0c0690176002c0b6811f0f6a05a421b806d0592279c12381e11c2a15cc32d83e50549078603680690176002c0b689b7086e05a408f87b50592279c12389a3046208bc014801905fa0b6c20b859103c10bf605d800b086e047c3da85730cb60b7628d8e0885b702ec005816d08d61d4c083811f0f6a05a403a80cf018201a402f822703620784242847b125e2794072809907ce19d2164c0d3019e03041b7857119b61392123c0bb0016047c21b8a81048e146c70a4247803210dc0148595082e17ac61381e19a8601b403480bb001605b44db811f0f6a01ac32d83cf03c108be03680690176002c0b689b7023e1ed40b48437019e030403580410092011c49789e113460564164865b13ce15cc11683cf0cd207861a989df0686005205dc075001610dc035806901762584083824713ce10e424a89e105fa077c1bc89cf05ba08bc23581e100d202ec21b800b00d62584083824713ce01d424a843913c20bf40ef8379139e0c0435886a90d260b6c03689b701a2030402f83811c122a044d182310ce60f9c4f2847d1a2624bc072809b18d20adc697831c870301a40358961020e033c06081230362146c2908226845f01a405d8437001601ac4b08107048e279c03a84950872278417e81df06f2273c18086b10d520b6c06780c10052006420a84170b22165468989a3008e048c0d8822f0a5e08920f0c3010d621aa405d806900ea091c4f3843913c2002c0358961020e020c0018753125e11ac0f0437980d201ac4b0806d136e00a400c82d701e231a4709875308d6105217ec2db017601a403a824705fa279a180c2db017601a403a824713ce002c0358961020e082c17ec9e90ad616bc3e142db817601a412389e700ea1254005806b12c2041c08f818d131e1d340e880ef0d8e32c416d42dd808e0a644d142db80d201ac4b081d100da26dc02f80250d92323410382df05ba06c40d989df0f76271a123c06900d602ec03689b700ea002c08f824713c20f8c16d86b918861c3c17e818d131e1d3418085670eee27a2180c06900d625840e8807500da26dc21b80d3018201bc02f84e500f234bc31987ab139e128c07686a085fb01d403489e107c601b44db843700de15c403c87ab094636da16dc4370ca601a405d800b00d62584083898f03a20552123c43701a6030432f86d908d6002c03480bb086e0564497804100d625840838571131e08ae0e88187032732c434a415988fe034c060848109be355c27040bb8176039c07480df00ea10f421b8159179a29540c98b6482b302ec07380df00ea10ec21b80d30182056431984e109ca08ac240863a845715c451f415982b218ac318865a82b301bc03a843d173602ec06f8a63001601ac583810701ce2ea40368bb3007603440608299173a08c409284851a260c740558cd1045d049606080190162078415b86ad0d9a092205dc00b007601dc05d800b00ea10f40358b07020e1a1c354803b024902ee05d8159086e194a0acc159001601ac34286af00ea10f45b98b0703a2041c0aa415980d2002c08f806b031a10dc343869300ea10f401d80d3018211fc4e184df08d6120411581590a8e0de43ba422b95b2061c512415980161a14357810702b22dd4105c1df02a9056617e800a81771a143578075087a10ec005806b17ca2c0408380bb0ae21cac5b640bb80ea10ec0368baf087a2f943428713086e034c060806f00d2139403c860d0c661eac5e484a30b360b6c2ff4075886e034c060806f02b202ec03a820b1c162fac2b8865e8417002c035806f00ea2c0c0ac816d017600ec21b820b17d603ac3ab807502b2002c035806f160605b40838437007602ec1058beb01d608ac2b58bed03be125c1808573048e2f2c1e583e50cb5091e037806d176201a402f802705ee0b5c1c0422b82b201d403784370016))) (q (ReplayFast.packedGroup 6 0x5ac3a686c701de074403a8495087a041c08f80cf00d2005c205859502aa31a435c8c810da21b242678207041206c40d982f9053e1e044bb8d1d0679005e005801502d6009421b86c70ed600a400c851b0831005603a8495087a10dc05d8015002e009c03a843d00d223ca013c02900321a740908027078e0f4403680690cb63864242847b0bea24a44968931126e195c2e580f105ae07741a180890b3209da00bc01500ea10f421b80bb0016005c2b9856b008e125403680690cae0a6c32d8e19090a11ec2c8829f0b9624a449d8927125a24dc2cc81df046203c416b808918e5011e2b9843700520064013caab082d005e01480191b0a10f40348017008e02f200bc069087a249423e899707ce12140368989086e195c25e8107004e1d0400b4027811201a40368989053e263416b8d5700d201b44c4805f0b96166414d809b130d005603a8025001602ec020804900f2146c0728495087a10dc06780c100da01a402f80290032009c043869d044e04841e881b10cb638647068591082e11ac2fc809919a61a5464586570b9616641b28425002a0f9c0a889bf13ae107c4d54087887a10dc0148019010e105c2c880e0810f01a421e899708de024c25e84370916386414f8193131901e60058075017600940208437010e02e4091846b01ca10f432d8121053e0a6c034898d00da2624049805f130e0b4c03c4193887a01a4036898901ca017c2b1806580ca02f2091c4370172021c03a80bb087a196c070812187aa1a72070c019086e00a420b809300d2165414f898705a6263415f877f09861df205cc029003211ec70b4087801601d405d80250a36012203cc2bf0eba019611882d70e32107c34a815106b501260728041012610f421b806d00d2017c0148019082a11ac0248065150201e44c489871b5215a414f899b099a263203cc5731b51019621b8d02809310dc70480290032105425e848a804b01d400580bb00ca01240438079092a12f40c5806d00d202e432a8989137e1b1c0448025053e26d2012c06900da062c4c481d102d2041c012815518d2320416c82d50d9226e410381b1036636ac4ba40b98a4e01d400580bb00ca012404380790316148429680170d8e1f2200bc4370052006420a846b092a041c034805f132e02241f38a81130e011c11880170db6114a04dc2310cf101e60c58169020e01b4034805f0136020c0208079140e27044cc849b07ce07440dc80e1024637ec35386af0cde09bc3974079813610dc0c58169057611ac14f8041020e01b403480791312038409040798082024c083843700d202e44c689971b660b5c24d83e70326077c0eb81dd133625c44c8856703c21c1c6dc807913390786034805f004a1a4c27e8099131606c46d5419380be02e402080930106041c034802518fa08cc1a1869309fa264404c898b036236ac49140b98082041c115409b831605a4083843700da01a405c8159126e2494494808909360a7c04d892c8173062c0348999123a01a4503849b011201b44e08169020e026a043c049086e00a400c80870a421052043c0b9009211f421b808700ca02ec0c580690326020c49c89250d8e149c3aa4193809211f42358437010e019405d818b00ea002c08f80cf00d200940c98999131a249424a80f103c2077c0eb899b12e214ec0e581a883c30104034806d13120b5c02f867f057e02f20c9c04908fa11ac21b808700ca05a4005810700ea01b40348193127224a4496849501370b5c04d419383a205a400581070325021e23a82ba809301240f08086832706e40c9849c83c310dc5c580d30182270c32f40bd8536261a04dc1d103c1021e024843701a60304043809b09be1dbc246409b8ade196c2f584370179021e21b80d30182021c241865b0bde18bc2724087886e034c06085ef09bd012603a8065013601a405c81f90176062c34c80ed03a205a4005810700be082c306822f13f60f8c0248247010e327c119820509fa19cc0d881b9139a08c415c86771359021e0348087010a1d444e689810cd20d9c64e83de848f03440678069077a0efc4f882470d460eda123c06913f601241f181d10136041c02f82330ce608c46cc42338d620552117c07500ca026c03480b903f20b5c05d818b0d3203b40e881690016041c060805f004a006421c84950d8e08bc1df89ed05b6081c0d881b312fa36ac4e48087037219ec15c846b015d08be07681d10465082e03a806500d202e40fc80bb03161a6407681d102d2002c083822f04161b1c119cc9f0411082e04d82d703161a6407681d102d2041c0678069004a082c0a983430d6e320437b86c9074a08141bf81b10366069c4c0420b80d227ec02483e303161a6404d816913e20ddc0e8810700d2017c3a88c9f040a0b2410589cd09fa329a117c06900ca02e403a81f90176062c34c83bd077e08bc24a820b13e108be0348065017201d40fc80bb03161a641df822f0572026c16b80ed03a205a400580cf0182017c0128019048e10e436389ed05b6081c0d881b3015a25f415b81a71b560dfc4e4823305521b8c6dd42db83a2041c64f424783161a641df809b05ae03b40e8816900d227c41238dfa859301a401281b1036636ac4c04247877a034406780690d460dac1d8422f80ea019404d8069017207e416b80bb03161a6407681d102d2002c083805f0106) (q (ReplayFast.packedGroup 6 0x198226cc39f05b61d9a269c4d909a6036a29bc54901e21d1438e85368c67100c62746318c961914024c583009118ae201850086b70d94334835a8c2b093c12e80368c2713cc2c183be8c1f13cc6c445ff92021cc22f7ca4f054916c639a86148b5f0bec60b83c10b571a0437e456d81ae137a2b3c4f308520fea2b1c4f30c89153e27d854d80ae07222a5c3971aea0e4a0c5c18b1a6d14be32c83e089fb0d9c6a944fb838a072407a80b081730e9c05c44d78b7e19b2267c08b012202fc0668dc8899b023401184a08997124c1c844c18afe09442cb44bf88fe0e4c0f381c489430e4c1ca808f0925127e046808f0729127605f80c9045a370a249c32d065e00da15bc2b70a3111fe0e281c901ea08b223dc3fb006d11d628f866c88a30a642cb40b98c9e02e21bcc13706f1113617d8612884b059c28c441f8b8a0f1a20ec05301ee02b21f2c5f11a850f463208390878f16fc43443bf8c9619121d8c52110210e96275838180ba016428041878be6061a1bdc3b907210de610c81ca85e70a04179436f812a29921b1c64906d20d521adc31707b50c06326835885ff03541124047862e011a17ec4d70aed0be602a80b485ef0c9c1d3839285e7193405c42eb80aa02ba16ec2f705990b6e644874a85b3096c166418387d6060a16ac39103da06a2164c4a709c90af610081fd101505660ac8826857710346a042b980161ea215bc0d702cd0aa60198021029909de01881ae84df13cc01b420d841a036a124c357048f07ac08a81a882030404272416b861605aa11dc6470c8908ce109837b07b908be27a8644845713d40b18d5c843f19a4189829b07b5082e18882d284130354116420786160b4a0fcc40f03c3099c2cb41d58bfa19820c9c1e301b5061e18980468307096c2cb416b84b60b4a0acc1ff0fe505562e0866c82a30974676414f821a3352004c0eb0011048e15e878e82430b7c34d40158bda0052085c10b0d7d03b6076873a805307bc014411f8cd23842083c2f30b5503c61cf866281d307d439040e586da3562070c5e91a9d01e60f7807881a704d41b140d185d608ea003c59b000d033e0d08540818314fc3218396817b0bbc06d40bb843e15da05cc32706a9003e34f8003001e34a204dcda50bbd025e1908392800f001c33840938972021e0fa855c80f3046c6ec4075889a3792039c0f31a4d0196275853e80bf07bc0a740498b0a00da023c6690c6d010e1cb83ba8083168c6f0402989621e72013c5eb0b0e117c2ee4017821a0d2c68d4015855e0b32006c0570159002e0358069001a02ec03a8437019e030403680290032005c005802712ba25640c584fb02421a741138015077a0f440d8895f0536256c32d80430b221b84490402780d610dc06980c10052006421e802709be0054571841702422aaa013c43701a6030432f843d004e01ac00a8ae3090a048432d4027886e034c060865f087a01ac06780c100da2bd45718a2d03160a6c34e8227053e2bb41de81b100862bf2005c01700d6003405d8075001610dc0368041007610f40b8802708d6011c3a48af5145a0a7c0c3854d15f9011e013843701a6030432f846b02e2039c21e806b01a6033c036805f002a2bd423e829f163e2bf4044849b07ce0b5c64886850e061c8c22881d50a6615745904027886e05c4073843d007601ac06980c100da00a400c84df002a2bd420b8595053e2bb457e8231195a1a1c349867d004e09246748a2c808301a4006806b11e1009e0dc8096802f003403a800b086e005c013843b0076159c2b785710abe01ac06980c10cb617bc23f8add162e28a4073817103aa18a465f8072804f005c00680bb00ea270c2b8856700d601a44b6871f12b201b44ae843708fe16c40c14017801a01d421b801505ba01ac0068069002e25ac05d80750cae0a7c4af806d12ba0a6c4ad82310cb603c424a806900d601b44ae85730cce15a44b6871f004e16643ac8de8804f01a4035806d12ba034c068860b0a9e25ba00bc43700ea003400a806b0176002c08f8029003200ec21e8657002e2b8c6fc80e70eea14bc20a8a8108d62bb465686850d0e1c0c3498187145a35ac58f849b004b0f9c22940178cae01ac0368af50052006414d857315da08c414f8afd01d20b5c32d8e190b22105c2e5846b090a166451682750d2e1c6200ac06b0f9a10ec21e8b14801b009400580150176047c21b8041001600340b68016801b0054012800b017601d421b806d00d2009c0b58657008e01242b8856f0ace266c14f8989001a2632024c00b0176009400a802702d6011c34c85730cb6002c00a80bb004a011c28d85e90f71011e08f84370083195c0314027802a009405d800b086e005c681811f11dd005e012879a802b009405d800b0cae00540b58774802b002c03a80bb004a005401380170ee5009e05d8657004a002c36e84370176009c00a802500520064020851b1595010627d829b00d226b403689c1019e0304014801902421a74113865b053e0ef40d8859113b2010c20b84851271009e05d8657086e009c02081210cb638642c885ca8083146c2b984371bd5009e05d8657002a009403a800b0eea005e21b80d3018201b4034805f02da26244cc847f02b20a7c492898d008236cc4e184df08d6019200ac025001600a400c801502d61b1c3b58d85017611ac012800b002a) (ReplayFast.packedGroup 6 0x248e04580a70941248622d85eb1a5901ee23e8dbc807f00fc21f807a915710f403d4897993a0f62350c41b0bb9141e2bd85968497168c68580410b960fd4125417f82fe059c28385130d4122161f488848b4b1694305449989320b8c64644238946166c21146278b32182a139c62709c90046008827280f703ac03d488d8ad614623cbc5a10f2d2216221804090f3027c0e548738be60c3c41847f7910a22ac1cd88968fdb1fb443c83a311191fb61cf839d10e51cde28785050c8919e636786790fed1b3e39b87ec8cef19dc367474381ce1d0a389c71305a1048611881208fd30e5c0f683908e6f1cdc3f4491f8c82175c021491d8aba1b8406d41a78232069a35cc39f0d71246e27483be921f050c541490b826a2a0a3e4c091011e33d23bdc5f508161d220b5c5f702d51806047870f0c8218043e04713803600b448540f18f9203c2011c77b0046022c017802b003600b40a4871302992436045808f0e2d242e187826a8dc303340648091011a1b82482ccfb0bc1240e5b5816f15fd24060b68ab48f8f28243e347c1819a032c048808f0f8123d627f841891e7023c0468d6691e300d40198330911f095c33d404588160114188487b806613dc3d8c5430f6214f243ac08f01221aaa0f0c5f708220782438c2af002a0b4407b80ae9063095c1664635873a18d4366482d85ea177a405c4b319d503ee07d804e8fe716b42e5400f892a003a3f8c1a105ed1f9e1578d828fa70a441ed4481890234c23e8c28505491f3e07f82d28e13078c38442dd873630541e082a705b91cf610b803680bf150c02f853c8d5b1ab401b40cf88c2033a375c1ef0dd5076e0eb81cf03b62b92025c04b0e7918062c086008f9b0d8468640078946001a3e4cdff172d06e60dc81b70366290a0dcca3303722cb23e3ca1b152e06d454347c5847e0ad23e1c1ed071a345a3ddc3ef082d1ee60e98ad28f6b0f9c24d842289c3030c06b84e08f5f00743d747b183de069a3d7c033082d1eb601a8033066232123d4c831105e1524416479f88fe07940e2479d809a05323cdc0fb04591dae2f4876a8f1f0f6c32c82cc8f033794152477f88c2150a09ec13d067d1df610b814c8eef1a8c01b812906751dd60a18c528ee7097c3b7477188ce14f21afc35f18a51dbe1af8d0c88f3017436a400588f235ba000c08500020014636419583c6069a084c109039e0652120c2b5048217723b5c57b0bbd1d962c087508ebb171c305475996121dc44f447578c9e0d846f64755936e166c4f147538bee01142cb47518bda34e2119c665046518062f386008e5702ac69040bb8cd602ea0fcc5f903f10c462fa8d54802717ac6e2400982de002421e8c430e56004c0028d28860b0c4418280da8e9f0c9419d474d8a92198a105c09f04151d26045809109190d7604680910a850d5e20d8d11090d0a261ab828906b91ab634d86ac8b67023404580bf019216ca3a0c6431ab51336046808f0192032c68084cc82b7124c01b8127033a13d40ad473d81e602c239dcd8b03950a36146835c8e73190431c83568d7b1af43434737873a1f9a39ac53d0a8615640f780da82f7124c0bd469588221a52397ca83026e12720bdcc1902f600da104c0c504111c9e0f181ae8e43016c0a646cf8d9e22c2250c037033a128238fc4f307f5056e0ad811c8ac7193c2b146bf84d21afa389c1cb038e04b4389471d863e362238dce01131e38144a44719880e13b428046018c02177a117c64b045d1c4e04680368e1f0234047839684ef09dc15a456194c6158451f46d581221b5237bc55d00521bae0fa83928dcb04d411644e7833e139a371c4f11b951b8666685408dbf0b9417485de8dbb0b9415a456d818615b20f5c321067504560f5811502cd1b6e1ee86d983da06ba36ac3eb006d1b461fb8468830715ec0c14197832e07140f2811c8d9f226c1cd88888d9b0e741e146c7863e372a361c9d917a610ec5ea46c19752263a0cdc19b0a7d05ee097819d023a07140bd84be8d7f308c35186be8d2f193434d86448cef19dc34b46bf825a0cea35cc39d10e11ade1f486a28d63031406183b68d5b193c11746a98bc6181415a46a7825a00da351c323064a00da34ac4070d291a6e194869a8d430d2c322469d8d3a06340af81ae8d3f144c28386448d3b056c0c641838306177a34dc32b006d1a6625584de8d2b050c34a46718ce211fa34bc88f074621ea34accf9067a0c8c01b468f82860cfa346c64f09ea0cac32241f782be07da33fc64f18a919f60b083528cf704d419f467987361fc2007c067001d19de1cf839d10e919d60b28d5c842f04440898644841b085c106467388aa2ff2338c1e9038916ce11681c2830715ec2f685e30966096c16686210305139e27c853e83070b342da8c2c818315ec2f682af0bbe139c0c181a101820e5417a81f51a01060e0c185ed055e02ac12d82d089cf15ec2f682af0bbe178c04885fb0ce219cc2d98675034203041ca8d771a86151c61c87d30f621f4427387c88ceb060c2d9c673055e15ec2f685e30bbe12cc33880ab17ce0f941688c2d0b661654272848e83070abc2bd85ed0bc6177c259818308d10ea61d48cfe8ce717b46134671813e0c44167466f85320ce232fcb1512ca10f4589465586da351a329c6150671192627983f907f518ee14583588c6f0dc41ee46359bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5235fc00b0d7d0ea600583a88d47002c351469580161a52269c00b09a51a6e005869a8c2b002c30a44938016124a4a8c00b1b2d25160058da68423002c1084903801631320a8c00b02a124060058c389043002c410430980160c2247ac00b1849036e00580da806f002c01b48ab8016306244ac00b01ae13846e8409d8bf202ac168406b80161dfc0d28d4b08c2179c1c6806b0bc230e426d809d09150f4615783d112591fb62088dd50a011f0e1b98c3e86a30d441c6877e86a317ac230892b0bc216041a840cf9a96033c31f87c2875b002c0d083ad1a9204fc3f647c388c224ac3e185408ee3002c0ec8771006d0eb66b083210342033c1d68d5109f52246322888f80163042329c1290b57002c32943c5878a16ac226487b8bda196a341c6830ac91c9e39381ca8d4f002c09f86a6905f10ec5dc473d85c21cf2415c26505a520962fa8c26904719ac63d47bf82861efc69d481f8bda177a40ec43b1711206e29984688fef02240428ad68f7f190c28042b981562512005c2b900161efa15cc51d00160ae23d2c1430a02190c19d400b8b82172400587a48fe7086c6e747ed8c8607643dcc2b3072d153602d854c8f430a2c3f9479d8bba178c17787c4836f03641dd41b3836606dc0da8a98836723ec0d98a48832702340c94797819223cc1db46bd98321402356c5630d59076627c84f7006d06ae49684b30ea104262bd81aa8077042435e803a83af07640eb81d103ba2caa0ecc797039e076456d47978f722b3a3c8c90113bd1c5e1578716823b13e408e473d81be001a1cec0c301ae139212cc259073a208a034c069009a1cf23c6c1eb18a60eca03bc1f102cd00ee01d80e702e201da3c1c29d067d1d5e0b381e516e5040e08184e489df190c27684ef0c2a34ea16dc2db03a90036245800d090d06ae12d8930823706b40d58247023600cc06b8743886a146239ac1ef03551c8635c88908e3b1a6c01b85891b991bfe15585e08def058c08e46f58dea1b2212cc39d103509361268259006d1bd66408cde873b0e7441583a310391b9e07381fa873b0e741cd881e8da31f5c4128203105d1b1e1a383b28d531434691821c82771fb43fb412b825604ec01b466988ba21ea30dc1d10e8509ce08182728b1719a42c544a786e6223a002c4a7000904260d98108899b00bc26644818382254207cc0f90901186625886f68c2f13c439a46118bce1aa20a7c01d029d133600d84cc87e70fa41f98500817b17742f184b70179054e02c86fe8023320436b801102a517fe02b83eb08fa105a13bc38d0186031436c8277021e21e22e8c3cd0cb514ee3c68bea8a73152437340f1840203c217ec66705f90b662fb830b05b10c4e33483128a2b082c60983908a0f240c4ef44bd96ee2c2c0b789ea8107020c03080df18d509ce2568272892b0bac23081aa88f71cd423280db0337156c0cd401388c2017c27c814900b6014c009444b8bc61774177860a870f17fc308436b89fe227a19bc05b11e903fe07f822c84870acc121430596b22bbc0b789b685530a94105c2f1050904962f4850680db24ac31f877e80d7304467a401980d622ac17a81f5038e00640e5810f011a01b41dd81a10716024c1548c270c96049203cc31507c101b600c806d0cd2185a036c1f5038e00640e5810f074e1b642a8853b00f201ac455818f011a0e6425c85fb06a2347c2d187970d8e0ca40368337026614b42958185006e0fec1b582a7186e1744182820b020a165425e886d08960e1c44a444b8f221bd21b5c92b0d56104a19bc79d0e42004c141831502090a0e22584dc80db050427f847a80d70bd40fa81c7003201ac0368c970a7206841dd82830b3a1b1c3c1428386a203a63348d7280db0aa403585bb057101ae2a387a10b720aa200cc2f503ea071c07483b7034206740e580930506006428d806b0eae0532035c2f503ea0edc14180e90c9e01ac193806d06d60d62141c2f503ea071c1db81a101260a0c154c2e906a10a0e45580e903ea0bd40e383b70c9e072c0ce8327011a0a0c092c1250092347c02686190c360412141c2f503ea071c1db81a1012603a425c81cb071a0674193808d0b0237342f182a909a6123c02d86d50506090c28a836b066d002624a80088a2b193c19383590a2a1e5a154c6d108d21c7429382a89157370461c46258c4a186c32d46378cca18da35bc7450de20e12037c06f0d6d227e02d82a90831007e00f803102910bfe06282fe866f0cdc6ce467f87360e8c44f442191561254210467d838e014c0e243ad80b201540e4427b84f619fa137c11304dd09f61b5827d075a19f24a9cd3f04ca24c24a8c0f5129f014c05742e98cce35ca172c0d905d20b9404d494d8bc60b442598dde8b6313142d84949806a0ad41778026928f0dcc33d46058bda0abc16846038c0a180a206c40d0a010d7e3b7805906bd25162fc82d2928700cc0108146928319641ed493d960e2ae40b689e68e831d046ae493b83de06ba49ccd5b06a60c9c19581af03c60a441ec49378cd6353249ac2471ab50c4e18983da8fa716042bd85ca86c719943e983628f77179c07087bb0bb924ce192812d1ac524c62fb8596925b17b415785e292571184683426384c6051419e4929806e306431549278cb21fbe243848d0d9f03e405646798d9e19e41cf83a30fdd249630584b30bc5) (ReplayFast.packedGroup 6 0xcd415289691347082c4d1828492d303a447d836d028a05e435184dd0b6a10c445e84ff0a7523ee098814502f20ed423985ca8d671acc6228636901b192c02485ac8e9f262c037462d82e61d3c0b343098c5a02ec2ab8555061111f623e85db059d10e64068439087610fc5fe480d97f227b421e8bf68f8f160411741b98f8e386c21d81b911f620340da8a84845f08bc3a680369177377422548b5887e10f45e8480d952a10ec54b48058c7a1ddc218809312d903ee07d89aa90031dbc61f83ba890707d42414269921e050c13447f9918222d426388ba887327bc21c89f08fbb08d42f18659193225023ebc98b01220fac4ae47bd900a2034262880086df1f743fc836f0fad197e32f89690f79259e29d88bc8f7b1ef44b349a393460f624aec6a312b9201626184c9100926f6048845f00610bbe209841907d617ac01380330b0e178c17789bc840f17b410349bd856a05240f542a98cca16e415449bb824a1b5435549b588261b546834925924a177a4d8c2ef056926b62ef85e10122223a1b8c3710cca0f824d5c181067d18a63148575195d26a619c83230551254e4a98b72932f2f2c5e4843b139d20be4178996934f33f419f49a3818a035411349a18bea10146b4499d85ce13841dd44a98952040a4cdc9a9135a10e44d34997938226ec21c89bc905f20bc21f843d176d20be4178bbc9327274c21c89d492d310fc21d8b1a85530aa41ed48f9899223e24abc04f0102051419f40798cd601e229dc53b12ae25a44f3458589fe09a620182688b0719042c1858512bb257c19d48cf8986233a4abce0b08722782359c0d90d65254e21f8b6c929b0ce419d8059186506de0db84e4926316544b28338923f016c19b8033029109966f78265114b264c19f488b92ae21de34d8dcc875f1dec20583ae904f084433e4713811e022c16845f38be6023c0458713059d1f0e12f87c284c71e8c13282631ac61c6420886a284d309a419d45798af2246a35fc7a5121e101c35f4781828204bc4ab47538f161b546e944218b6a096c2fb85c305790f8e1f1842089970c3c2f982bc8983304c15242cd8bee096c4988753098215f40a0895c84ab097c12a42bd859a0b4c6098780808b0c443bd888b0089098e67c84cb126219041314159904e0af40ac88a484d3190c13446538642194a200c90f08011a564798876869f18f41a743ad94b60eb2004c0e70011095634a890f04a918ae276862a86d325342ef436386d20d8a125c4b7049521c617a891e88f713c423d4421887a108241ac5ed10e1001e1708006830717b40c144cb8f46254a24fc49f09951afe35f8984904f209c3ec82031069264e02d8cfc8d2b243c34a437b8fd20dea3bbc64b0c82264c35143338c860ccc3bb499591e60c840f5813108e51e5e0658796932710c42d6464d863e19341b0828106b2058c3078614931b01bc318498b84ba016c19f47778c5609a21dfc8f3077d10364af8615067d09a6191895f081a1a8a018c3730d461ddc01885aa84ab050c3df850104d20952329c3730ca607aa2b2c25d1b6107660ff856480772ce45ed89df17be2dac55a85350075068e0d181d888131bac2a543af8c7e0ebc4ab440186da050c3d2833b0812100435146a7930a097412786a68337066c27884e70849261619c833f027e1a8a353c6a70d460cea19ec32306790bae17582cc81f303e4169425584aa22aa4c1c407006d251e12f894692cb101c191895e834f13a429e854312ca156c0d343bf86e60c8461f81eb049e09740948049077d25fe10b814892fb097c3e6497784c2094401b482b8bee20aa445c57d0afe257a26dc40511150ebe097850086cf15ec346415d86ce0ebc0ae835285d70bac16744d589b6135406d48039a2212223efc7d9100602543ef496f861e00522a2c23f059907660ec854486b70e9c1ad496d89d214620cdc4f10335090612085e080bf13ac02f496589d619124b1c05305a50d3e321834f0a31257e0a2895e84930c9c1d3824905ed257e098803692bb04bc01b4927825e002a179c3a706ca0bca445c69b0d5921fe354851890ef0db40f583211892093c12e8581077f09bc1df474d89e618c203cc22300f11cce08781488ddf117c49346b7814a105a331c581123506461d1874d03221ada277c1e70e66089a1c2c90f09dd01961d18c1d0dde198c2a38385031e0192390c30b0f02081a35cc36d0b79088633582208cff181c30480da87370e6c33f88768d2300f4348467f873619fc445439b8e420e6c35c887e92ab1ad4620447389d218c2238c0c701ae0892236c47108e611bc2368a5c88e72f8c2398a6088e3298c5f8847117c91c9e39381c8912b050c0f547ad8f5a105a0f8c1f10a311e7e08a879e8907032406a80d703da079c44a895d0906071a19ec01f06791af618a8954816703dc059400b80161af20c9c00b0325076600581d88d5b002c356471d80161c720a9c00b02a513be00584ee849b002c126412b801604aa05ec00b017911ee005847a92a7002c4a9426f801609ba4aec00b1ba1012600580488c63002c31846038016180a491c00b124525660058c8288f3002c23c4929801624a234bc00b0d2d255e0058d3e923b002c48e49558016330a265c00b09951dde00587768943002c250415b8016056a106c00b0419185e005861682f7002c0bd46d58016)) (q (ReplayFast.packedGroup 6 0x11c034829d0edd01a603b8069008e01e414e867a80f305e43538021006601dc0238de501f6020406280c3062a0f841ec86590776071c34a81a104ee223c49240778caa011c0c0878280d301dc0238179076a097c072863d0c820c8c0348185030201344bf8081080e0c54297859680ef011c14e8047067e0ce4026863d0c8201dc296851f12fd01de0bc8339008e0cfc0268181187e0a5415085cb0eee0f6417a83bb01860614040404786da011c03b80bb0f0a0c7c03c40d38b8a14c205dc0bb0b8a011c03b80d306da1dd429840bb80ee1dcc03b864f008e0db43ba831f06be1dbc67b80bb005e02fc06684e502a214ec3d341518c9e0a2c28b8358817701dc18f804706da01e635385870ac501de023807706da24dc411866b0f0a309c1848483008e0db403b8823126e0b9c29387850d4e01e405d803309e6036c1da81670aaa10bc4d740bb808e0db403b8823126e0b9c293851b0f0a1a9c03c803309e6036c0b38555085e02ec28c84d312b218e4209871e80ef05e403b8047094e01dc023836d0d4e095c18580350d1e088a03bc0770b8201dc072804706da01dc35f81350a6101de074804706da01dc19d813f025a0ce40bc815f0c8e054427981b78b0e19120afc5cb0e9a1a9a03bc07702f2011c1b68321036e086409a867b031a0f640e5815f0a1a01540e283bb0d461a740628d2508ba02c20dbc22106460c8403b804706da088c19a85310cca0dc41ed820f043618b40db88b711aa2364264893d100d088e1548530844301dc1b68179008e1e943a783210a3e0c8c3eb868f0c8218f43d085cb0c121f7203bc29900ed08563c88afe80ef0c5c1b68047067205e4347867b187e261429883230dba19042dc830700ee10bc1f881738c16179203bc36d008e0ce431e81790d1e19ec61f833f0a620c5418383230dba19043218077041e05cc06d8519096212e42f240778c6e338c28c81f50679018e0b9888c808f011c3b7864f06da0c7c03180770c76088418f851b129901de023806306da146c293864f063e1dbc4a6828706b1011e1b680630796088433583e1042a088c03b81790c52179c301804687970c5c03bc07700c619ac1b68179081a08841f082150c5a0f2c19d86430c7a0c94446852504be185421885ca8797018c206817900ee01641b682210cd60f8410a862d0a4a097c127826f0b96192c1e5440d853201de031836d081a0c2c03b440d82f20ce431e8643067e19ac1f089a902e60f2e254888c80ef0db403180770796146c1838c3f0cd61034412899d0aee155c400440d80c60f9629288da80ef0c1c1b6833f187e0ce419186dd00c601e40bc86410c7a190c33583dd02e6085444680db0866106c2178de10bc9018e031866519ba01da19ec33d06e109fe22f86aa84171edc3e3406380ee0f94105806312fa172a125c5eb099e223a105c24b00c7018c1f2807680c7018c206820b02f209fc1b684310aca0cfc19d83250c29159613f840d06da12a620e8059066a093c2cf822e883b16a4152440d84fe01dc1b684a902f2103419f833b191e0c943a7848907e21852206c07700c609fc0bc856508360c1c185841d081a097c12e8cb909120e74396440d88360db419c840d0e9e200a2b2c36d0cde09fc21880630d461594298427f80ee0f94031817904fe01dc298856500621ae4206c36d1342172a13fc5b700c601dc1b6827f049e0974206833b0c821a8c34a82570ab7252423cc45f1a0d103619a863084ff16d434a88bd0c960db419f83390c8619041928323186a14c409c803102ee19a4614827f06161b744da853a84ff0a941ec827f08f1018e2ad807707ca13a4290836d02f216142878063026210342c18153066a1ad2206c4310819156e03b83e50ab61ae42c1c0450b95156e03b836d02f21614274840d0b0613be22f83fa88f307d41dd407786da01dc3b7831f0c9e11e4296851f129a18ea23cc07701d225f42e5824b92fa1dbc3e5864c80ef01dc12584790cca0db4323852d0b720a641b883db188a10d435a832109dd11e61b6851f0a5a30fc19f8cfd00421acc6d1433d9afe18da125c24b06da01dc32386650a3e14b407484dd0b820a6412b825d08260dc41ed82f909de0c840f5897f0292043c1cb85db0a7611b4459424b86da01dc074851f0a5a0cfc67e802100360ce43208643067a30fc2dc82a9060e0c5418582b50c8e14b435980db185a026c2ad887e80ef11e4125807706160c1c0bc80e906da0a642e58c3f067e0ce447a863d064a0c8c3e28531027226ea0bbc1770a3111e6125807701d20db40bc82990b960cfc4988124849701dc074836d08f205e4218840d05320a44125833f06721ddc09c8530881b160c48d83250646103223cc0e908f213741b685b5100b104c4b3447980ee0a641b680e909ba0cfc27f85b512cd01de074807708f2082e10580e50b95082e10586b984be172a105c36d06720a94191820b186a0f6223cc17900ee03a426e836d08f20cfc19d80e504ba104c45e86a3086214ea23cc17908f2016419a824f0c6309bc31881290a6111e6325836d06720a94321827f0b5230d41ec853102ee14640fa880080ef03a41b688fb01ca172c19f825d02f2093c35c828b06760c94320863d03d60cfc274852111de11e40d3807712821e7203bc6a3064a01dc40248fb8a4203a41b688fb0646) (q (ReplayFast.packedGroup 6 0xc8461f825d04be093c47980130f8e0ba42e5401f8026007c00d802b00f20ecc06480bf044a09c4020401f809e004c00f826507c900ee33b803a803f01e4009801f009a0cfc19d824f04be097419280370a4a026c2b58643064a065429f85730c8218f42b882ff08e222f4446806f00d1026e0f2862c80d3337411a8d73076619dc21c8c2b02e501360348079003e11c40278013009a097c47a833919fa18f401085b5086a018a026c013003e15cc66e8013003e013c2b985711ae6104c03c88bd08e20ecc17f8c2f0cee013421c83350a0a143c4aa401f8026149400f833b064a0cfc127825d006e1904321825f009e004c03c88bd015a0bbc04d40ad8e36204204dc1150a22059c1fd80c3015a04442b789c308ee35cc270401f803e01a62928012803f013c00f825f114a049200fc04f123e01e402783b3002601a404d801f00f225342868ce1021a1aa4320833505fa030c0a4802106bd01a602788bd00d201e41d9809b8cee141c404406980f20ecc2888ce10cee10e467884e0809f146c009404d917a0a942e585a90a75008e21d8b6e802701e41148013017e23cc3cb80770082008c0ba80cd019208a42ae804d0a0e1d643c387950f261e62026c75f0eda1de43b0875b03221da2020c1750116023438d867914321d6a01dc5071021004e0098d7904ae16f42f686430c7a1904190804d009e00ec67e88a504ca008402982d3061a01e4114853100d201042dc8113013622da089cc311a22146204dc489083614ea020c53109ba026c29d85b900821a8204dc3b30736141c3fd406999c20e7428881f0809f095c2db84ca809b01dc6f280fd00d100ee00985ed00f211d432d40138026171402640138026097404d814f067600ec4a6825f049e0bbc03c81490226043c3bf80330bd614c432387c7048206a428c8c29188e013c0f8c53b116d053e19086a312920c2204dc04d0b8a004c12f84dd00f2097405a803b049e0bbc04d814f0d461f1c0f888b68483152c06b86eb0e8507c612f825d016a0a7426e853b083611b446241a9886a378420d80d90481053e12f88b700f2097401981490f1a07ac05a825f053a1374114871b0cf21ef43ef8a66813708a408a894d029e1434288864106420cd4351816703e21c7c0618467009e04441cd8a190f521b445bf404d8a6200ee009829d0076004c12e824f12ba22ac02685e70b8a09740d485870136119c0f6c65b035b18742ee41a988061bbc32d409b83d601e41908587049e09744ca85150e6e026a082c953131d026e01981a70ada315c375809b0b0e08a427f83fb0a76230c082836f0ffe15243fe41058dd61d64182810503da0e5c2ec84bd117e166c6f941058722141c2ec865d0979013601d851f0026093c12e895d0b0e00cc455825f00f208a402688bd035a06e43eb846308be0fc405a81050676044431e856d07750416127825f0a3e22f42f3803304ba22ac19a81a9018a0c6415a81050c3e26b20dcc5e70c2217720d4c5870e6e13fc1fd853b08c6117c26f404d80660a5201dc0790026093c12e895d0b0e22ac12f803b0642265402641a78352152a04dc11519c60e4a01dc95d006608a404d833b0c5618f405a803b034e06e438d8077018a030c06382b506e1069e2c38467034d06e633c83b3045206b450c87d88077257431580b509ba00cc0b381151a12030c4ab8511076608a428f88bd02221b5409d803a82230ecc0dc82590871026e4ae858711560cd43e3804d8c8a191c2e54013867a034c19e88a5024a0cfc67e804d004201e461f83b306720c8c320863d0c86044411482e5018a030c06382b502ce026c00984dd076a10d41e5867907b50f2e26e83b307950ed62dc85308137026c29885b90c150b9609283b304520b9400984dd076a0f5c33c85310b720c7406c843507b710e445b43d789ba0ecc29885b9063a036421a83cb8a760e6c283431d863a1f421dac1151a120872172c35f02ce14c417280d9063a17ba172c55d01b61464172841d08690d7e06a80d7056a0c7404d85a505490cf619c833f067a2594092433d86720cfc61f832312be0cf4320863d0c860d7c2f3879d08c6117c19c86430c8218f461f85e70f3a30ac19f81110a3e22f41dd80c307690eee0b3855d12d90ed619c83230c86190431e8c3f0bce1e743eb895709be14ea1afc339067e044461f832312be0cf41af80c50186031c15a816706e31574320863d12da0fc40b9c43102e50d7e19f895706720c8c4af807906be10c41b6c51f0b950d7e19f851f09fe22f4336865b0bd6137429d433d88ce017a184c64108f21a8a173c6690dc200da03cc0790a56011a154c2b512490a5623387b080f301e4291804683e318f432181f503e10a1e28e88da84ef1f0435642238b0e26b461e860a8443161c2f240fb888e1c7a03cc07904be011c07d81518b92236a09fc4650ab103ee28e8046812f066404b40e587ae071a04bc3ab012d01e6023844f008e171c023836d067217243b785c3064601e415285bb1346100446d407986da0c1c023833f067205e41928c3f06460c2c15a8079130a04fc2dd83150c82190c214844707f611ec492846308be196406d80b1041e1b6c0e34079808e17241b680470b860cfc03c814511b502ee222851880f30cfc023851d19f901de0278081009a0cfa023c36d008d01a62f682d2808f) (ReplayFast.packedGroup 6 0x18c0a187bf1ac234ec363854f028635843368d3b0cb6190431e879f0f7e243c67c803b131a142402b87271a7a174c4898123109900ee2cc85ad12da00ec2e7860703de0eec299804d11d20ec4472816d11f1018e0a18d610ced012e02588bc803f0ecc33b801e804f1624013404b919a20e4474884d115220440fe82fb0b6100ee55d8abd087a252a017c2c90919009e44780fb011e26b2009c0270a4a004c12f80308027004c013802f0cce23f434785c511b500be0138523005d008e4c7802316d900be0178c3f0076009c12f85250b9500be01385250026012c19d812d06720974127803b004e00bc3538c3d011a022c3e081c70c7e18e40318523086900be01385230026012c19c825d067604b4017825f02bd012e009803b0c821f0435380210c7a190c013804b00d219ec00980270c8618f40258525007619043e086a7064a148c2e581250bd226841f4865b117615a415b4069866a095c1928727029e13ec05880c3035d012e1ae8d190aa21a9c1f88527033500ee01385250b6a00c628d88da804f009c009832111e61a9c2c3803109e608ea018c027187e097c009889511b5009e0098079004e04a2014c04b0e75009e009803b00d201e40148021006600d401385e701e226b4233803080d316dc0834031856a031406a80b1006100ee01d8029004d00ee0098029007601a403c83f5004200cc01780350bba08842f682b5018a035405880310a121dc201dc021006600d4014801300f2161c03b80e10bba08842f682b5018a0354058803109ee0fec0568529007502b6014858700ee17742f6822101a200d400980e1056a031401080b1015a01e401980d5006213dc22383fa806306bc01840ad8b960084019802f101901de05685c909ba0fac09e80130f4a119c1fb807900660ecc328807702760f6a03bc013053a19ec03b80c3188e1092056c01307d604f41f587a511b500a603c8013005201a405680d30d4e0fa40a840ad802601e405681298d4e034e485849c815b004c01483e90f4a034c2e280ac820f095c25385c70995034e0148035020e004c09485c907ea008403484b700f210c4088860b185a112c06a85ed0a5a191c0588077045a1ad406982a4825300a41f48129027b097c09241298052168c21485ca80d302441f886a6805300a403485f10d4901a60948029002604f42e08151131609a403485c9083101a601a803307de0ffc03482570ea609cc15c41518bd61d2439586a70293161c2ad413d80f200a409cc66d19b904a60948028826b171c29841298026024422f86a68063071c3728726805300c42e280310b9200c42e080290077147c2094029806216e4014803b0025044606280c70c1500ee01d83390676093c12e812d01f61f0408886a681f7223c2eb85cd0196088a01dc6430c8204a2018c6f9006214ac00980310cf6251c07d803a82530fec3e086a681f7148420940f18b0e06e2069c335039500c603c80290026127435380311af2095c32186410d1e0fec03fc4470a6100c637c80290062161c07d80130a6209542e540318b7600c2026cb0f08aa2c32018c079006600a400985310c96137412a81430f4a1a3c1c288bd0a9e1e7c28c84b903de0eec299859907660a7409d82150f7a19cc5ff40298026024425986a70066008401884a7026a00a42e285b90c16035423381af09f500a603c8013006235ec31e8135094e251c04886a707d60fdc01084b3076614ac45e813b005210e46b68c7f039500a6025818902fa070c01485188077137445e829d0a7500c601d85290062176443982570966013461685ed057901362dc803b8062176443980790cda21ea018c5d500260244353803107f20ce412f83eb0f4a01e4026864b0a62144c2e384b30c16031406a822d07660a7401d404d87d60442018c03100260244353807f0b8e12cc2dd804c80ff004c04886a707d61e94259853101a616e4026c60b01aa119c64b40318c7a004c04886a707d61e941fb8033006a12cc2ea851902ce03542e780310b761d72018c53101a616e415440138026149c078803111e6004c329807900fe04a432381eb006a09bc01983210a16013429e81a6809b01e401888f30026194c01a80f1063601fc0d188d7009a234c2a488e081e303c4009807f137904a647981eb006a09bc19081b681e303c42e280f10b8e00c447980130ca60c8407887c3063630fc14e81290a1e1ad2094ccf1100903c6009852d01e10446323864881e3004c01887c301e214ac2e540f180260efc018404d91ae20cc45188e101e22202018c01300fe01346bc85bd0c8618f432081110b7e16d42fb87a31bde00c41f583e901c2112c25c81768223004c296811082270fc4213844a8223004c0268257027a236a039c073098101360098527009901fe12e8dae809b01342968012809b013412f807e80d317ac68389b10bb90136009852b00d20134056c5bf11b501360348013067e061419c83230c7a190c09c812900f20ecc33b807f11be02b417385b5134201346f18176815b13745ee809b91961fe203fc06911b501be64b87a080d31484009401f8452007a027c1ff03fa229a00fc1591211004e009801f0b860542026c04d0aba311c06c831c809b0354061831c8083203c10087f480571f2430189ac803f1474009c01300ee01fc027829d134d004e0098525003e)))) (q (q (ReplayFast.packedGroup 6 0x26640b68ae28477297c497843b14b908d64bc8b3f087a2cf2117c06100ce278a116c4a509462fb2112c1cb0392078c3cd4085810a1262111c4ad0c1508862f481b8842b0c2c12d82b8840312e466341ff9a8a1cfc16741f189e61c7c28c84b10ab906ce0d98b33036628dc54441618bee15fc12985968153163434640638bee16d4327816b0152170c0f8816102fa14842bd83670212018c02b84150daa13cc00f851883fb048c29840a982d602a40ff817d03f907fe2e181f18b8207c429841fd8af6136c08441f184b6048a0f5c1e301fd079612682ca82eb0cac0ba41d5853a165a0e1c5250a3621820dcc57b124905260a4803712ee103c09240bd895e02f20dbc58d020d00be01784dc835305940f48740834f0c9c1d383628347250c315419b90961f840ff8816832b05042a68500822717ac08984ee831f117c3954189864e34d202ac0550d9d06164c88a4116b62de439e8b808137026c47388cf118105f6194827a82eb13d437b417388320d5a04ec2ad0139007e00f85dc82df117c01b415f811a03944864159833a049c0e241518396071c09386d8829f17ac22d84ad090d044e2158112828b03bc650413d8c821c3c2c485871246128460f813c80eb123403a8486827b16242c386410bd60e4449185db091904e609c84a0827704540b3832f0725028e23086e10bd613c422c8ccb1a9607bc09d848b0146247430186fe827717ac31186ff09a904e6159849e825b1b84035c461125a0f4431f806a82530abc69a81ab1b0e0ea208fc2af0eca18241bd40cf8b021a5a008c343002101ae0358351019d004616f801080630abc41a8079006200740108d65023e190416a8d50823f24b40d5846881eb047c1898c4501ea2542091c875024a15ec208840710ed041e31f87810a0103f62088407111503ee00e81410e4d03c611780370c8610c428c40e385b20c2c2108219112e314206ac0fd05a5034e2fb82d281a30abc1b440af97b22f7421e89de815b031c0574079906a015c3024077883637842f040158c7e1772009c01306c20c7c00a82810c960d5403c8797002a0c7c1b082810602183c0b185aa80d31b0c45a8992809b18fc2c384170a01012e6fc8a30806320d40298604802b00c4009801500960974127831f00f2193c13b835906aa161c0b187970c29012e14580318f9a004a00fc4b9089500561b08013802a16fc009803100260dd403c804b0cee007c009837500f20dcc47288a9119a2044101868311b6130c28e88bc803f00542e3801300f2007c1b9849d00260a6c02683331a75007e009837500f2012c1b9801e809f013c0348203106d0136009837501a5012e00a85bf009a01e40098373064200541ba85e7015a355c03b8143097e063c025407780ee0342069c3730a61034600a801306ea0dcc2f38d570a6101de2e38014809b013437c8014809b01e40098373002a0dd42e385bf05360a8c17485e71ac20c84479853119f205144d6888f056617744af83f10daa117c23381a70ada0132034c7f5009e20a2026c22902b222f4022c0e300772e9c21f881c802b00ec03c801306ea0dcc00a8045102622bc44388ed113201340fe80d4809b1b3431a86fb0bf61bc447b876a808b01e400a83b30076170c2da813d0af617a4031801304be0a8c149829f07fa0dd41b98677008a230c44d8815116222240788851009a0a9c1c186f30de21bb438886fb068a0f0c0b781fd088220f426282b911a1011603c801306ea005433b83b30076170c2da813d0af617a4031825f05460a4c14f837300ee011412a84ff04c603c4068404580ee19dc1d9857b0bd2018c06980fb105624cc15c8d6b014a1054070844b07da035c25684b902ce01140d884810cb619b42af80691172131446340fb909203c617d85af07822eac4e88bcf0dfa03ac21e8681000e1132069c0770cee0ecc2f480d3105635ac07085fb0cc21d143a586f10e02224c16e888081a7034417d891481a3213c40b85fd01a101de33b889d115a17f40ea87470d022a4c0694045935e358a00ac03b027a15ec12f807900260dd41b983211ac201dc00a8813115e221c476804501ab20ec12a88de808b016c0fe84d90bf6038436a813111bd005601d813d04be358402d80790af60c8403b887500260dd400a8045006e101c47040458262238200ac07900260dd401d85b5027a097c6b0857b064201dc06a80f1002a11343988c1d0ece13fc440401580f2004c1ba803b0b6a04f400a825f1ac215ec19080770b8603540788845109e21043c487470d022a4c4238045109103c602d85fb0bfa038436a813111b9035603c801306ea0dcc01d85b5027a170c12f857b064201dc43a889d115a17f406a8255114503566b0805b064203541cc8393021e260c39940d5870e1314069c8a1008a228a068c0d30fd6034442040d3873e1e2416d874703fa1a0422687e081a307f41e240ad8642068420483ac802b0c8403c8257055e0054181837a80ef090c159827906f500ee01d801306ea0a1a034cb9f13e22c443488b7c80c7106c67385dc809b17b4418403b802600ec018c375006100ee00983750076172a020c0410fb500ee00982a30075012e47288e31152220c29b88ea8077004c1ba80790272004c1ba83730a62004c1ba80790cda21ec009829b09ba0a4c14f807906ea0dcc0258385117a) (q (ReplayFast.packedGroup 6 0x12e401d80ef02d206c40e98c5d0d8a08bc4f589e5007234ca01dc21906ee0c5c1838315000e10dc00789e680730b8417182911371004618b8307062a0ddc10c8007086e003c00483dd0cb20c2c49b891d03de19f40f986650a06142c0e28127019214240b481b1046a0a4400880251afa16743ce837f0216241a012cbf513d610f45f740118bf6203405c400f8956003c49b8102800f08641bb8315060e0c5c003800f126e14ac618400f83ea20843c28062800f003c003821906ee0a844c7400f800e0ddc00782a10a12278a007c00f000e00241bb8315060e0c5c0088025054227ac2cd8291136d009618b8307062a0ddc004800f0022001c0b481b1077a1ed4385870d0d96317c0128c5d03a20a842868960804b279c5fa828f052e2ecc6f38b9c802308646be85990f6a1c1c38a8011003324040458018802335f425c849b07ce08641ee86590f6e19fc67d845303de11ac072867d1b59003e003800906ee343a003c50d007601c4004821906ee0c2c18a818d0266001c05b80e701be03ac5c68a49011602c435e846b096a12e45c48b9307ce003c383871508a5003e211829116c1001e10c837700e2063401d800902d206c418a807d0d0e1a4c0078011004a02340df86bd120200f425a8b71000e36845b94007948a001c1488a3a804b08640e3801102d201f434286af043200ec004808b0d7a124425a80251662337c570402586160ddc0388219031a04cc18a80b102d201f4342870316de11ac012401182d201f434586cb06ee06c41de82050c36073c568816900fa1a2c36581b1077a186c00786870d2608641bb8071031a00ec0048315011a06fc35e8901096a2c140088a2f1456001c1488a22802300e404c846f160d003e0b4807d0d161b2c343869306ee01c410c818d007600240d88315060e0ef449b891d096a12e400781d7037e004430d81d3144e2c3c6d08b10802300440ee8ae115c63684510401180e20a440c2400f86ee0c1c01d8315126e086448e84b9096a12440b4807d0d161b2c34386930d0a1c0c038818d001206c41de8205001e06fc01e801116f62de45be8a4107ce11bc229403d971e293401c8d9f1725004603082e3010634cc523400f82d206c41de8377060e00ec18a89370432247425c84b500120044148800e8077002410c837702d206c41de80d7039a07d40f781f30a1200ec03e868b0d9608145b583bd00fa1a2c36582050d0a1c143448061060e0c5c01e8ae10fee2b8c56f84990f6a189c573403d877a01f434586cb040a1a1435d86af0d122dbc5b88b2900ce312c1d08d048023004401dc0e701d62dca008c07d0d161a24365820516d60b7c0fd8ae100ce2b7a004c21906ee05a41858315062e024425886bd039a07d40f781f3126e0f7411980e500f600140088299052205742958008801f003c07380eb16c1003e030807d0d161a24365820516b62d84593808516c5002601d8509007a00245838aef160603ac16f800e801302cc5d88b5900122eca01ecb99007a038a059c34310f900ee0388509007620bc32f86e70871004615083bd062e06c41bb8219012212c435e81cd03ea07bc0f9893707ba0394002829102d202cc08f8961024225c44bd897518ba004436441218dea31744c881211311047e4e089f112d604844c040b384320ddc04884b10d7a07cc1de831703ea07bc49b83dd01ca0014148816913ce06c414c89a5133e256c4b98145130d018e04680cd1206138a006c00d0b7e21d4059836500c500362e18367023e00342e080b304a207f2006c5e90af60d9400685bf04fa05f42da82a8823f003443a81490b860d9405985c10b7e137404d891681c72f645eb83e317b9034623687b28167004c0e1400d874e0d94068800d126e193c68c8248801b003405985eb05ee03441b282f306b6360c15883a7034e038c1ec821b037a064c245822309a202e607085ca816702cc1d3836501720f62059c35b05060c9c1b283a7001a356c6c182b105ee086c0c980d105e60d6c0d380b30bae1a7a059c0e10a1a12ec21685ca801b0e9c1b2800d07b20bdc0f1832706b60bcc059811109fa089a059c365074e00344a080d10bba1ce4286811e801b0d940068919064e1c3c1b282f7074e1bac49a813f0d79003619382f7074e003427e8708801b151c18a80d106ca0c9c179835b1b060ac43f383a7034e0f7432c811f0bba088c00680b3002620fc00988670ac204a404a8818825323442a486e31191047e31f86390a7a0922068c0d105ee0c9c6c185db06ca0e9c3f8869f1271038e1b280b881a30c9c1b283a71ab6360c2ed832705ee1b8c12340b9852202e2067c21b01b501ce2da82d902d60c2c12d80e300e501ae2bd81f900d60abc3a8892d04fe127c249880b1aa204a43f4811f1836033a03cc5f70af60304157812501a224ac03c421384ce094c01b41f78c72190414687388113084c0fb406780ce022424d8c8c849f1b5c53c42438b7e08c6009886883bf10f45ec405b87160cc201fcb730462004c221888516ee0b8402d85990b4e09d463886850a2200fa02dc50f16e603ac122801300c201c4222850908362dd45b884970112016c2888ad9007e077c62c405b84da0a941708b77096e1884616403f81d601c401f8cad16da05a438d836b09fe016c2c6877c84830aac16841eb839607ac0e4416d9532) (ReplayFast.packedGroup 6 0x36040f582250412078c64387170772364c2458677117a198c20d80ae805732a4169401d8d6e140200dc51f046100662fb8868801f193c2748013001e1904194832b005a006c01e805d01221b5401b851b08ce0fc4231851d0a3e00640c08c7f003a14640f481f0803b0d2c0364019808a006c007832906560174009802d012200dc1f88521028e17b4274846700a619040e382c3013e177c00e864f069a006428c401d801e19042f6804509d2017400d83290656024401b83f108ce014c009802d0a42051c0e382c3013e0b1c28f865b0a3600740b2834b00560f64336401d803a0116274801b001e0cac009802d0652017436a8091006e0fc429081470a3e17b432d851d08ce014c231851b0c8200f4327804f00be177c155806106960d241a38519008a0b044a281c6808b17b41698481013e137c1b283410cda183442c8045105e10e432f806901da1ca416f86e9049e266a030c06105a6027c26f806d8a762162030c2c1038e039405c80fe80bf17646728625061619b202ec02d09fe006c0078329065617b432085e3011e00dc38f84310ace147c02e81090b95017600786410bda07b201ec5ed0062178c04780370a42250c201872a806302440b7402d805a006e009800f0a3e19040f088688013006c2f6865b014a03ec1d2800901be11ea016c51b001e0cac19483270c8217b4274802d0e2600dc28e88ef0daa0fa42ee85e30a420aac02780310cb6002430b87270582014c0e2805d007a0f541a782a480bb19c433a847e80a70cac193893b0cea06ba018c00f06520cac2f6802d0e2600dc47783e90a3e148432086d50bba1474091851b002600c411488590082014a018c00f06520cac2f6802d0e2600dc47785210c821b542f185dd0a3a18ac28d803080a717b4029804f0d82195c434405384e603e2027cde501aa0202018c07d040e0d9469880f5022100b60078641002600c443a802c8063003c19580130a3e23bc07e8868803b0a2c078400f8bda193c2748dcd0cc616242c3801d0a3600c428e804f00a61c3c157818900ee017401b8163001e08aa02ec05d0a01014e027851f0a3a1484018801d0a3637342c3857b0b12198c00985ed0c9e13a4280887b00ba013402b8053012605d401b85f30495014e27485010a3602ac2d98d811252065c64380ff0132122a027c51f0a3a1484018801d0a3637342c3857b0cc617b432784e90e26013c448817511de105c43d805300ae024c6c082b9032e03fa02bc0a30cd9014e4b7866c809f00746e684e90a0217b428f851d00ae013c16940318cc637342bd851f0a3a17b46a185ca803b37342c385890026193c00e80310a3a147c027c30f0fa500c6274890d025622440a0804e803b146c32780131b9a16242c380310a3a147c030805f00a637342c386630bda08ac00e807680bf058c3278c9a803b193c0098dcd0b12161c01885ed003a0aac331822b0a3a147c21a80d700be018607487d280bf058c32783b703ee0a24169401d825e02a400e8dcd0b0e198c2f6805f0456147421a83570159017e097851b0c9e004c6e685890b0e00c42ed805f188e04bc054851b1b9a176c2f6894f0a3a121c6788c3080a707d42c385890bda0edc6a281ff0d621cfc06580d900a6375c043803700da04bc17540318bda13a43878d51055e04ac087806102a60b42007c5ed09d204743878d51055e003c0d081a5025a3594448805d006104760fa85ed076e35140ff86b10e7e032c06c82f519ca021c2f0824d023a067c24a404f8bda24344a1815312c6051a020c04f008102a6054801309fe052a054c0330a5602a419b403d83d200f208dc3a90725044e26481d8820b16042d18c2b0bb9040e1ff811281e30a6c1a940ef85360492075c4eb1aca17fc2a140e7819a012410040e395ea166c58d40118af6207c0dc811100210386009837c80f3004c03c40678e1e019a06fc5ed048102e60f381a8816f022c0af40b38c0e248204ec64b01e102662fc847c809b15ec026402b8bce00aa049c7350235009e2c08026810b004c42b408390ca1704433407d86ca0a042f6872080f31f8c2e087e480e3004c42c406b8afa165a033c3a90721018e12d807880c3014c08781bf028d00b6016808f0036024413585ed0bc5016e3aa89ea807f004c0a3403d8972036a01dc01310c100e601c8cd91b02043c01d857b03f221d4109809d006d00ee202818e807300e42df8cdd042a055201cc87519ba02ac2fb8575030636fc1558210806b030403540258a36135a008c6df05d5003e04986190bc1002632c809f0f9e21e2003c01310d5000e10c8377062a0c1c18b8007086e003c001829905220a8408286c1169a263c01f8b5880070a8418a8219000600642848377062e0c1c18a8219000e10dc007853b00120c2c0128dbd06f20042012c00706ee0c5c1838315043210dc0078003004a0e9c29d80090ba212140e38151011a185a012c00706ee0c5c1838315043210dc007853b00060f3400480130faa1434480818d024e04dc0088ca50ba20cdc2428035038e016c2858c84802303842094003862e0c1c18a83770432001c21b800f02d206c41de8011092212d425c803900c2039c01d81d3040a319c36280030e460b8c012403b8072004425a821906ee0c5c1838315000e10dc00781df17b900e61bb89df002212d41de83770012))) (q (ReplayFast.packedGroup 6 0x5e027807b0162046c197801c8007004400c802f00da19f40e281c7002a005c03980c3012e0eac37580b1027a04e4197844b00aa05340c5800307b1005e017801900da071433e81c7009e008c0508017079209bc0178905071219f40e2804f002a0064016810d00ee082c2258639017500b6448888f089616842ee4017803200bc03681c7038a19f401180f70186013c1c983d90c820cbc00b80490895008e0088019005e036c058811b0752025c320832f0926112c02a8089029900663008018802b005404880bf0192032c06684cd0046309c48e40158cb60054016804f00ce0174321806507260e5c01b82ed104d01762b4805c805b01ac03140158cb600bc016806f004601c425c8014805f0ac41cb83950c8220b2016c067009e00b40e2867d092600dc1cb802f00ca01c42ed850b042d00b6036866d00da00b4106813480db083c067406780ce01b4038402d8e5e01a40168071009e0654036817a8107022c04880d080ef137404d807717e1008e03480228103035c06380cd01790046009801080fb298c5e682bf173901de5f98535167d018e031805c80af10ec02b40738a66157202ec53f00b901c62a1805c80df119402e406d88ce0172035c55300b901a60d0805c80cf13dc02e406589f20172031c4f100b900ae178802a80170314005404b8af6012a02ac4ed0c650126024809c8073161c081401190d216fc43685b5007217dc306801080732184004851b0106090c436803910aa21bc40c800f0a3a214c02b80650e4a044c02a403980ba21842df886d10de00e428d8082807300e4429800f10c100e6031803910b6131c0608855074614e2031c81900c6064442a406380c608c2013c02711fd01562908078808710bc22b871e805f139c02e402d89d60172005c0d90015008e2a0805c80170ac403340018346102c3bd85f508d6015c2bd829b04c2096c12885b500860a2c4bb87ef00160d5c4cb8911042e043c086845b0a7608bc16b802d00aa146c017823b0202031406e850b0046076c30582a9036a1eac1bf822d00021b4a030c5b500a7102c3bd8107004217d4029845f0895017e20384110d35017600988630a3e004c42e4011803203040084057810a170403840538622102c1308251124e25da027c32d0f7101360718b22807b0a6c01e404b8bd20752021c5e908a100f614c83d8806b101c035403197ca16545ce402d967a2cec21d897880570a14609823d0085009e42d8819012a20fa010c5eb08b6053c2ee4011855e00d4008401d8bd6121c24780a70061006604780910196033448240098a3a003c27485210012006428d8501039202ac010864b004e1e7c3388519005a0fa400e4027801200640e480ab001e009c0398027001200640e2820f0a3a008432581c9013e02ac29084e9032a1404025851b0a3e003c00e87af01d60fcc0b3896d192e1a640c38079013624f2013c51d008e008432580090032072404f80ab038a13a428081950a42003c3b183d50b6a196c3d682c5072900860048019039202ac28e84e9032a140428d851f0bda21ec0268021005a19b42ff81ac8043006428e80090bda21ec29081c5001e344c1ea82bd0a3a006400481c90156071443d83d50bda13a42808195009a003c16185e300e617fa00cc1430032147c1e340198032146c097851f09d200240ca85ed10f6009c49682af035619b404883950fe60ea200cc00f004200641d9402189fe147400484e9032a050c097851f0042162c015865906160f7c0e08179007a003c274864b08e60cc4478823f03c900ae00484e9032a050c097802b009e0c2c029404f82f20122015c51d0b1613fc28f8179007900662c5800909fe14742748195028604bc28f85ed10f6009c05b8057117a0064029803c8033147428d84ff00121fcc2c585ed009e21ec05b852109d2065400c83d30055015e0a1812f0a3e13a400481950a3a003c0b080370662184c01e4053801e13a4325891b066208dc2a2404f815600bc3c5402b8bda146c28f80090a3a137429d8509007a0874082402189fe146c28e8521001213a40ca80190a3e003c070887b0cda16fc45e867717ae277c21f862f17b900660c0808101e6071a004c51f0012050c0df812f0282023400784e90042192c024891b00560cc411b823f00320b42015c08d028204bc024864b0a4204540d08199092610c428d84ff03e10086010808d0a3a00ac01ec2cd0b9500ae27f8008804300240a1841e8013002407484e90a0200ac1f783e9080e18ac01080330a3a0024023851b0a42003c08a803d009e192c4b681ef12361eb41c581a1071e1574073830b05261e3a027c51d005613a4280840706d9012e028808101e6072a01ec4e90a0200ac1f783e9080e18ac010851d0012011c28f851b001e172c29081150c9625b40f787ad034201ba015c51d001213a4280851f0a361484007802b061600f420b85bf04b613742fb811501a6013c0de809b00f20116025816c807b002428e804709d2140428f841110d100ae004830b001213a415d80ab0bf2147c046800f17ce0ae40158c9d006e046410f80390a3a198c2e5402d8a3e146c26b8e068013147c27485010a36147443d866d0b7e00b4004802107d618743dd400989d2140428e8417003a00241c08604805b147c28d887b0cda16fc2f68521001e038428e80570156) (q (ReplayFast.packedGroup 5 0x240018de500a20a8403e8b731096080c42140078a3e0004290807909d214042c8858d0822147428d893f0b7e026c26e8005000e00242a78029022a000c0ab8044800f000427485010b22001c0ab851d0002148428f8005000e13a4280851b127e16fc26e809b0b1a0a8c0238079008a045434f811702fe030c69881b31031001e28f80010a4201e427485010b1a165428e851b127e16fc04d84dd000a000c6f2805105422dcc0b5807d0335000e55c893d13ce1a7c0b881170ead00062df8521001a000c005851d053a001c0988000800f1484006800300b200fa001c00b0bea147c0068059075e000c00380528017147c28e80150a36026c26e800f025e050c0068005002e020c2c78593053a25dc001800b11e21cda00bc29b001900562ca800c801f003400a82f90a42147c28e80050a36137404d8011008e003a00ac25b00190046070822900822dca007c16b004d003627f8124800f0014274864b0af2085c11c83350661001600d85c10036003400d8005000e01642088124800f006c002841111dd001600d8521000a146c00385b309d2140402f864f036e1912003c01b001e004c00380050a3624fc05a85bf09ba026c0134005800a0d9c00d4005803616fc00285f50a36335a005c00b17c9001600d80070a42004c0a385bf0c9e003c2748875000a15ec09185e90e3a03f4122879d0a3603bc02583f10506026c018800b93ce015c5f540078b86006a002c2310bd2000e01d82310b7e01841188011184e15ec00c85bf0006067400284e9000e1fb4196838f0716124c00a89ba800f002c2bd819d003216fc2bc84e904421fb41c68007006a005638c81bb0079004632d80250461001e01b82b3135a178c259881a800b01a400a400385ee0044017804f0032196c00180c7000a005c0e381c50cfa371c0598285003a0e4c1e4826f000e05640ad888f0072010c20285ca800f001c31c802109fe01fa003c07919c609bc059800701ae007c3228033025e15ec438802b004601d42248de4805710b40b9401f911e00dc44883ed0041007605980190c8618f4320832109260204010801f007210142018177113d005e32d800501ae0bdc1e78219072604ec321863d0c82020465e85dc800b035c06382f70022116c25784b11b8e0f3c10c8393027626ca001c2f7002200bc0278015003206c403681c70cfa000c002801701860284079881b0b0e0fc400e8393072e0f242ec837f04161a7c003802b004601e4295809b009a042c59f4023897a244402d859b1be22c0a00ec011003200bc03681c70cfa000c0028017002a028440d83f107ee030c03981c505ee18f44d9817719c1) (ReplayFast.packedGroup 1 0x6000400985c110bd000e00988610003147c118851f0a3a000428d893f0b7e026c26e800509d2140429085950b1a01e4003801101c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22922 : (runProg 6 (evenMask 217) (s22922,get4 s22922 0) p22922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h84 h94 h107 h108 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s22922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4852,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z774,Z6864,Z774,Z774⟩,⟨Z1740,Z7798,Z1740,Z1740⟩,(R u117 Z2852 117)⟩,⟨⟨Z189,(R (R Z5471 u42 42) u60 60),Z189,Z189⟩,⟨(R u84 Z952 84),Z7050,(R u84 Z952 84),(R u84 Z952 84)⟩,Z1963,Z3335⟩,⟨⟨(R u71 Z369 71),(R u58 Z6133 58),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1207 u20 20),(R Z7249 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R Z2187 u110 110) u122 122),Z3619⟩,⟨⟨Z583,Z6774,Z583,Z583⟩,⟨Z1461,Z7460,Z1461,Z1461⟩,(R u121 (R u117 Z2544 117) 121),(R (R Z4274 u26 26) u42 42)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4966,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z803,Z6902,Z803,Z803⟩,(R Z1787 u43 43),(R u116 Z2911 116)⟩,⟨⟨Z288,(R Z5606 u60 60),Z288,Z288⟩,⟨(R u116 (R u84 Z1015 84) 116),Z7090,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u7 Z1995 7),Z3386⟩,⟨⟨(R Z461 u26 26),Z6714,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u121 Z1268 121),Z7284,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u108 (R u107 Z2272 107) 108),Z3756⟩,⟨⟨Z635,Z6794,Z635,Z635⟩,⟨Z1564,Z7539,Z1564,Z1564⟩,(R u116 Z2644 116),(R Z4474 u42 42)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5220 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z6937,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1844 u44 44) u52 52),(R u121 Z2962 121)⟩,⟨⟨(R u71 Z319 71),(R Z5705 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,Z7147,Z1105,Z1105⟩,Z2036,Z3446⟩,⟨⟨Z484,Z6733,Z484,Z484⟩,⟨Z1341,Z7370,Z1341,Z1341⟩,(R (R Z2345 u110 110) u125 125),Z3880⟩,⟨⟨Z689,Z6813,Z689,Z689⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7645 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u116 (R u84 Z2707 84) 116),(R (R Z4584 u42 42) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5380 u26 26) u42 42) u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z906 84),(R Z6995 u28 28),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u117 Z1905 117),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5788 u42 42) u60 60) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z7196,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2079,Z3521⟩,⟨⟨(R u107 Z529 107),(R Z6754 u28 28),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u84 Z1422 84),Z7418,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2463,Z3996⟩,⟨⟨(R u7 Z725 7),(R Z6840 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1658 u94 94),(R Z7741 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R (R u117 Z2769 117) u125 125),(R Z4782 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4866 u42 42) u60 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z783,Z6873,Z783,Z783⟩,⟨Z1753,Z7820,Z1753,Z1753⟩,(R u117 Z2864 117)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5508 u60 60) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z998 84),Z7063,(R u84 Z998 84),(R u84 Z998 84)⟩,(R Z1972 u110 110),Z3353⟩,⟨⟨(R u1 Z392 1),(R u58 Z6313 58),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1217,(R Z7254 u28 28),Z1217,Z1217⟩,(R u108 (R u107 Z2220 107) 108),Z3645⟩,⟨⟨(R u108 Z590 108),Z6780,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1484,Z7469,Z1484,Z1484⟩,(R u121 (R u117 Z2551 117) 121),Z4342⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4989 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z807,Z6909,Z807,Z807⟩,(R u107 Z1793 107),(R u116 Z2916 116)⟩,⟨⟨Z292,(R (R Z5641 u50 50) u60 60),Z292,Z292⟩,⟨Z1044,Z7102,Z1044,Z1044⟩,(R u71 Z2010 71),Z3413⟩,⟨⟨Z469,Z6718,Z469,Z469⟩,⟨(R u121 Z1276 121),(R Z7297 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u108 (R u107 Z2276 107) 108),Z3763⟩,⟨⟨Z647,Z6799,Z647,Z647⟩,⟨Z1581,Z7558,Z1581,Z1581⟩,(R u116 Z2649 116),(R Z4506 u60 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5275 u42 42) u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z887 u20 20) u50 50),Z6941,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,(R u108 Z1859 108),(R u121 Z3048 121)⟩,⟨⟨(R u71 Z324 71),(R Z5730 u60 60),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1121,Z7155,Z1121,Z1121⟩,Z2047,Z3471⟩,⟨⟨Z488,(R Z6738 u28 28),Z488,Z488⟩,⟨Z1369,Z7399,Z1369,Z1369⟩,Z2404,Z3885⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6821,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1639,(R Z7689 u28 28),Z1639,Z1639⟩,(R u116 (R u84 Z2712 84) 116),(R Z4666 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5406 u26 26) u50 50) u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z910,Z7009,Z910,Z910⟩,Z1919,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z340 7),(R (R Z5860 u50 50) u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),Z7207,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 (R u107 Z2112 107) 121),Z3547⟩,⟨⟨Z546,Z6758,Z546,Z546⟩,⟨Z1427,Z7439,Z1427,Z1427⟩,(R u108 Z2486 108),Z4020⟩,⟨⟨(R u71 Z740 71),(R Z6845 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),(R Z7748 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 (R u117 Z2803 117) 126),Z4800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4892 u50 50) u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z788,Z6884,Z788,Z788⟩,⟨Z1758,Z7834,Z1758,Z1758⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5531 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z7072 u28 28),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,Z1977,Z3372⟩,⟨⟨(R u65 Z421 65),(R u58 (R Z6409 u28 28) 58),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1222,Z7260,Z1222,Z1222⟩,(R u108 (R u107 Z2224 107) 108),Z3654⟩,⟨⟨Z609,Z6784,Z609,Z609⟩,⟨(R (R Z1495 u94 94) u125 125),Z7480,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u116 Z2598 116),(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5001 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),Z6923,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u107 Z1805 107),(R u116 Z2922 116)⟩,⟨⟨Z296,(R (R Z5652 u60 60) u127 127),Z296,Z296⟩,⟨(R u117 Z1064 117),Z7122,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u71 Z2018 71),Z3424⟩,⟨⟨Z476,Z6722,Z476,Z476⟩,⟨Z1282,Z7301,Z1282,Z1282⟩,(R u108 Z2294 108),Z3826⟩,⟨⟨Z652,Z6805,Z652,Z652⟩,⟨Z1600,(R Z7590 u28 28),Z1600,Z1600⟩,(R u116 Z2694 116),(R Z4546 u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5312 u60 60) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z894 84),Z6952,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1893,(R u116 (R u108 Z3105 108) 116)⟩,⟨⟨(R u71 Z328 71),(R (R Z5752 u60 60) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1127 u94 94),(R Z7178 u28 28),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2057,Z3495⟩,⟨⟨Z499,Z6742,Z499,Z499⟩,⟨Z1386,Z7403,Z1386,Z1386⟩,(R u107 Z2428 107),Z3923⟩,⟨⟨(R u7 Z710 7),Z6830,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,Z7705,Z1649,Z1649⟩,(R u117 Z2749 117),(R Z4722 u60 60)⟩⟩,⟨⟨⟨Z141,Z5419,Z141,Z141⟩,⟨Z935,Z7038,Z935,Z935⟩,Z1931,Z3318⟩,⟨⟨(R u7 Z344 7),(R u58 Z5961 58),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),Z7219,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 (R u107 Z2121 107) 121),Z3591⟩,⟨⟨Z557,Z6764,Z557,Z557⟩,⟨Z1433,(R Z7447 u28 28),Z1433,Z1433⟩,(R u108 Z2498 108),Z4030⟩,⟨⟨(R u71 Z748 71),Z6851,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R Z7754 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2812 126),(R Z4825 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4950 u26 26) u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z796,Z6892,Z796,Z796⟩,Z1762,Z2907⟩,⟨⟨Z269,(R Z5584 u60 60),Z269,Z269⟩,⟨(R u116 (R u84 Z1009 84) 116),Z7077,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R u7 Z1987 7),Z3380⟩,⟨⟨(R u65 Z430 65),(R u58 (R Z6557 u28 28) 58),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1227 84),Z7272,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u107 Z2241 107),Z3689⟩,⟨⟨Z628,Z6788,Z628,Z628⟩,⟨Z1553,(R Z7522 u28 28),Z1553,Z1553⟩,Z2613,(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5045 u50 50) u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),Z6932,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1819,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z314 7),(R (R Z5670 u42 42) u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1077,(R Z7132 u28 28),Z1077,Z1077⟩,(R u71 Z2023 71),Z3430⟩,⟨⟨Z480,Z6726,Z480,Z480⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z7353 u28 28),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2334,Z3861⟩,⟨⟨Z663,Z6809,Z663,Z663⟩,⟨(R Z1604 u127 127),Z7607,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u116 (R u84 Z2701 84) 116),(R (R Z4566 u42 42) u50 50)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5361 u26 26) u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z902 84),Z6985,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1899,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z332 71),(R (R Z5776 u42 42) u50 50),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R Z7192 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2071,Z3503⟩,⟨⟨(R Z519 u43 43),Z6749,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1391,(R Z7413 u28 28),Z1391,Z1391⟩,(R u107 Z2438 107),(R Z3967 u60 60)⟩,⟨⟨(R u7 Z719 7),Z6834,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1653 u94 94),(R Z7734 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u117 Z2761 117),(R Z4745 u50 50)⟩⟩,⟨⟨⟨Z163,(R Z5437 u50 50),Z163,Z163⟩,⟨(R u84 Z944 84),(R Z7043 u28 28),(R u84 Z944 84),(R u84 Z944 84)⟩,Z1954,Z3325⟩,⟨⟨(R u71 Z364 71),(R u58 Z6009 58),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1191,Z7240,Z1191,Z1191⟩,(R u121 Z2128 121),Z3613⟩,⟨⟨Z578,(R Z6769 u28 28),Z578,Z578⟩,⟨(R u84 Z1438 84),Z7454,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u121 Z2535 121),(R Z4048 u127 127)⟩,⟨⟨Z758,Z6857,Z758,Z758⟩,⟨(R u65 Z1704 65),Z7771,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2818 126),Z4838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4853 u50 50),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z777,Z6866,Z777,Z777⟩,⟨Z1743,Z7800,Z1743,Z1743⟩,(R u117 Z2854 117)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5497 u50 50) u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z958,Z7059,Z958,Z958⟩,Z1966,Z3337⟩,⟨⟨(R u71 Z370 71),(R u58 Z6141 58),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1209 84),(R Z7250 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u108 (R u107 Z2216 107) 108),Z3620⟩,⟨⟨(R u108 Z585 108),Z6776,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z7461,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,(R u121 Z2547 121),(R (R Z4306 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4978 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z804,Z6904,Z804,Z804⟩,Z1788,Z2912⟩,⟨⟨Z289,(R (R Z5615 u42 42) u60 60),Z289,Z289⟩,⟨(R u116 (R u84 Z1016 84) 116),Z7096,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u7 Z1996 7),Z3388⟩,⟨⟨(R Z462 u42 42),Z6715,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u121 Z1270 121),Z7286,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u108 (R u107 Z2273 107) 108),Z3757⟩,⟨⟨Z641,(R Z6796 u28 28),Z641,Z641⟩,⟨Z1566,Z7541,Z1566,Z1566⟩,(R u116 Z2645 116),(R Z4476 u42 42)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5245 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z859,Z6938,Z859,Z859⟩,(R u116 Z1847 116),(R u121 Z2963 121)⟩,⟨⟨(R u71 Z320 71),(R (R Z5707 u60 60) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,Z7149,Z1108,Z1108⟩,Z2041,Z3447⟩,⟨⟨Z485,Z6734,Z485,Z485⟩,⟨Z1358,Z7377,Z1358,Z1358⟩,(R (R Z2346 u110 110) u125 125),Z3881⟩,⟨⟨(R Z699 u94 94),Z6815,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7660,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u116 (R u84 Z2708 84) 116),(R Z4650 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5395 u26 26) u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,(R Z6996 u28 28),Z907,Z907⟩,(R u117 Z1909 117),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z337 7),(R (R Z5826 u50 50) u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),Z7197,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2080,Z3524⟩,⟨⟨(R u107 Z535 107),Z6755,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1423,Z7422,Z1423,Z1423⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z4006⟩,⟨⟨(R u71 Z733 71),(R Z6841 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),(R Z7742 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R u117 Z2770 117) u125 125),(R (R Z4793 u26 26) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4883 u50 50),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z784,Z6875,Z784,Z784⟩,⟨Z1755,Z7822,Z1755,Z1755⟩,(R Z2876 u127 127)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5509,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z7068,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R Z1974 u110 110),Z3355⟩,⟨⟨(R u1 Z398 1),(R u58 Z6317 58),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),(R Z7256 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u108 (R u107 Z2221 107) 108),Z3647⟩,⟨⟨(R u108 Z591 108),Z6781,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1485,Z7471,Z1485,Z1485⟩,(R u116 Z2587 116),Z4350⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4990 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z808,Z6910,Z808,Z808⟩,Z1794,(R u116 Z2917 116)⟩,⟨⟨Z293,(R (R Z5642 u50 50) u127 127),Z293,Z293⟩,⟨(R u117 Z1053 117),Z7111,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u71 Z2012 71),Z3415⟩,⟨⟨Z470,Z6719,Z470,Z470⟩,⟨(R u121 Z1277 121),Z7298,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u108 (R u107 Z2277 107) 108),Z3818⟩,⟨⟨Z649,Z6800,Z649,Z649⟩,⟨Z1582,Z7579,Z1582,Z1582⟩,Z2658,(R Z4516 u42 42)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5296 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z888 u20 20) u26 26) u50 50),Z6943,(R (R (R Z888 u20 20) u26 26) u50 50),(R (R (R Z888 u20 20) u26 26) u50 50)⟩,(R u116 (R u108 Z1861 108) 116),(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 Z325 71),(R Z5736 u60 60),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1123 u94 94),Z7164,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2048,Z3472⟩,⟨⟨Z489,Z6739,Z489,Z489⟩,⟨Z1370,Z7400,Z1370,Z1370⟩,Z2409,Z3886⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6822,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1640,(R Z7690 u28 28),Z1640,Z1640⟩,(R u116 Z2713 116),(R (R Z4688 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5410 u26 26) u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,Z7011,Z915,Z915⟩,Z1924,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5862 u50 50) u60 60) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),Z7208,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2115 121),Z3550⟩,⟨⟨Z547,Z6759,Z547,Z547⟩,⟨(R u84 Z1428 84),(R Z7444 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u108 Z2487 108),Z4022⟩,⟨⟨(R u71 Z742 71),(R Z6847 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z7749 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 (R u117 Z2806 117) 126),(R Z4811 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4901 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z790,Z6886,Z790,Z790⟩,Z1759,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z247,(R (R Z5549 u42 42) u60 60),Z247,Z247⟩,⟨(R u116 (R u84 Z1005 84) 116),Z7073,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R u7 Z1981 7),Z3373⟩,⟨⟨(R u65 Z422 65),(R u58 Z6457 58),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1223,Z7265,Z1223,Z1223⟩,(R u108 (R u107 Z2225 107) 108),Z3661⟩,⟨⟨Z620,Z6785,Z620,Z620⟩,⟨(R (R Z1496 u94 94) u125 125),Z7482,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u116 Z2599 116),Z4392⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5019 u42 42) u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),Z6924,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u107 Z1808 107),(R u116 Z2923 116)⟩,⟨⟨Z297,(R Z5657 u50 50),Z297,Z297⟩,⟨(R u117 Z1067 117),Z7123,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u71 Z2019 71),Z3425⟩,⟨⟨Z477,Z6723,Z477,Z477⟩,⟨Z1317,Z7302,Z1317,Z1317⟩,Z2295,Z3829⟩,⟨⟨Z653,Z6806,Z653,Z653⟩,⟨(R Z1601 u127 127),(R Z7592 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u116 Z2695 116),(R Z4548 u60 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5325 u26 26) u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,Z6964,Z897,Z897⟩,(R Z1894 u53 53),(R u116 (R u108 Z3114 108) 116)⟩,⟨⟨(R u71 Z329 71),(R (R Z5766 u42 42) u60 60),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1128 u94 94),Z7179,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2058,Z3498⟩,⟨⟨Z514,Z6743,Z514,Z514⟩,⟨Z1388,Z7404,Z1388,Z1388⟩,Z2429,Z3931⟩,⟨⟨(R u7 Z713 7),Z6831,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1650,Z7707,Z1650,Z1650⟩,(R u117 Z2755 117),(R (R Z4730 u60 60) u127 127)⟩⟩,⟨⟨⟨Z156,(R Z5425 u50 50),Z156,Z156⟩,⟨(R Z938 u20 20),Z7039,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1937,Z3319⟩,⟨⟨(R u71 Z361 71),(R u58 Z5969 58),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z7220,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 (R u107 Z2123 107) 121),Z3593⟩,⟨⟨Z573,Z6765,Z573,Z573⟩,⟨(R u84 Z1434 84),(R Z7448 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u108 Z2499 108),Z4038⟩,⟨⟨(R u71 Z749 71),Z6853,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),(R Z7760 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2813 126),(R Z4832 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4952,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z798,Z6894,Z798,Z798⟩,Z1764,Z2908⟩,⟨⟨Z270,(R (R Z5586 u60 60) u127 127),Z270,Z270⟩,⟨(R u116 (R u84 Z1011 84) 116),Z7082,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u7 Z1990 7),Z3382⟩,⟨⟨(R u65 Z431 65),(R u58 Z6609 58),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1228,Z7273,Z1228,Z1228⟩,(R u108 (R u107 Z2269 107) 108),Z3696⟩,⟨⟨Z629,Z6790,Z629,Z629⟩,⟨Z1554,(R Z7524 u28 28),Z1554,Z1554⟩,Z2632,Z4426⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5054 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),Z6933,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1822,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z315 7),(R Z5691 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,Z7138,Z1079,Z1079⟩,Z2024,Z3441⟩,⟨⟨Z481,Z6728,Z481,Z481⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z7354 u28 28),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2336,Z3866⟩,⟨⟨Z679,Z6810,Z679,Z679⟩,⟨(R Z1605 u127 127),Z7612,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u116 (R u84 Z2702 84) 116),(R Z4570 u42 42)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5371 u26 26) u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z903 84),(R Z6992 u28 28),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u117 Z1900 117),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5777 u42 42) u50 50) u60 60),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),Z7193,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2072,Z3505⟩,⟨⟨(R u107 Z523 107),Z6750,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1392,Z7414,Z1392,Z1392⟩,(R u107 Z2440 107),Z3976⟩,⟨⟨(R u7 Z720 7),Z6836,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1654 u94 94),(R Z7735 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u117 Z2764 117),(R Z4749 u60 60)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5441 u60 60),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z945 84),Z7045,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1956,Z3326⟩,⟨⟨(R u71 Z365 71),(R u58 Z6029 58),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1197,Z7241,Z1197,Z1197⟩,(R u108 Z2164 108),Z3615⟩,⟨⟨(R u108 Z579 108),Z6770,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1439,Z7455,Z1439,Z1439⟩,(R u121 (R u117 Z2538 117) 121),(R Z4116 u60 60)⟩,⟨⟨Z761,Z6858,Z761,Z761⟩,⟨Z1706,Z7776,Z1706,Z1706⟩,Z2825,(R Z4839 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4856,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z779,Z6868,Z779,Z779⟩,⟨Z1744,Z7809,Z1744,Z1744⟩,(R u117 Z2855 117)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5498 u50 50) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,Z7060,Z969,Z969⟩,Z1969,Z3351⟩,⟨⟨Z386,(R u58 Z6149 58),Z386,Z386⟩,⟨Z1210,(R Z7251 u28 28),Z1210,Z1210⟩,(R u108 (R u107 Z2217 107) 108),Z3642⟩,⟨⟨(R u108 Z587 108),Z6778,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z7463,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,(R u121 Z2548 121),(R (R Z4308 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4979,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z805,(R Z6907 u28 28),Z805,Z805⟩,(R Z1791 u43 43),Z2913⟩,⟨⟨Z290,(R Z5632 u50 50),Z290,Z290⟩,⟨(R u84 Z1017 84),(R Z7097 u28 28),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u7 Z1997 7),Z3390⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z6716,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R u121 Z1271 121),Z7293,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u108 (R u107 Z2274 107) 108),Z3758⟩,⟨⟨Z644,Z6797,Z644,Z644⟩,⟨Z1574,Z7547,Z1574,Z1574⟩,(R u116 Z2646 116),(R Z4490 u50 50)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5256 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,Z6939,Z864,Z864⟩,(R u116 (R u108 Z1852 108) 116),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z321 71),(R (R Z5711 u42 42) u50 50),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1112,Z7152,Z1112,Z1112⟩,Z2042,Z3469⟩,⟨⟨Z486,Z6735,Z486,Z486⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z7378,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,(R Z2347 u125 125),Z3882⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z6817,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7667,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u116 (R u84 Z2710 84) 116),Z4654⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5397 u26 26) u50 50),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z908,(R Z6998 u28 28),Z908,Z908⟩,(R u117 Z1911 117),(R u126 Z3303 126)⟩,⟨⟨(R u7 Z338 7),(R (R Z5841 u50 50) u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),Z7199,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2081,Z3545⟩,⟨⟨(R u107 Z538 107),Z6756,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u84 Z1425 84),(R Z7434 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z4010 u42 42)⟩,⟨⟨(R u71 Z736 71),(R Z6842 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R Z7743 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R u117 Z2771 117) u125 125),(R (R Z4797 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4886,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z785,Z6877,Z785,Z785⟩,⟨Z1756,Z7824,Z1756,Z1756⟩,Z2878⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5515 u50 50),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1001 84),Z7069,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R Z1975 u110 110),Z3357⟩,⟨⟨(R u65 Z415 65),(R u58 Z6321 58),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1220 84),Z7258,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u108 (R u107 Z2222 107) 108),Z3649⟩,⟨⟨Z593,Z6782,Z593,Z593⟩,⟨Z1487,Z7474,Z1487,Z1487⟩,(R u116 Z2589 116),Z4358⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4994,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z809,Z6912,Z809,Z809⟩,(R u107 Z1796 107),Z2920⟩,⟨⟨Z294,(R Z5645 u60 60),Z294,Z294⟩,⟨(R u117 Z1056 117),(R Z7118 u28 28),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u71 Z2013 71),Z3418⟩,⟨⟨Z472,Z6720,Z472,Z472⟩,⟨(R u121 Z1279 121),Z7299,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u108 (R u107 Z2278 107) 108),Z3823⟩,⟨⟨Z650,Z6801,Z650,Z650⟩,⟨Z1584,Z7581,Z1584,Z1584⟩,Z2665,Z4526⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5301 u50 50) u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z891 84),Z6945,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u108 Z1862 108),(R u121 Z3059 121)⟩,⟨⟨(R u71 Z326 71),(R (R Z5741 u50 50) u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1124 u94 94),Z7166,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2049,Z3489⟩,⟨⟨Z490,Z6740,Z490,Z490⟩,⟨Z1379,(R Z7401 u28 28),Z1379,Z1379⟩,(R Z2423 u43 43),Z3895⟩,⟨⟨Z705,Z6824,Z705,Z705⟩,⟨Z1641,(R Z7692 u28 28),Z1641,Z1641⟩,(R u117 Z2746 117),Z4698⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5415 u26 26) u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,Z7016,Z917,Z917⟩,Z1925,(R Z3315 u127 127)⟩,⟨⟨(R u7 Z342 7),(R (R Z5872 u60 60) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z7210,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2117 121),Z3575⟩,⟨⟨Z548,Z6761,Z548,Z548⟩,⟨(R u84 Z1431 84),(R Z7445 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2489,Z4024⟩,⟨⟨(R u71 Z745 71),Z6848,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R Z7751 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 (R u117 Z2807 117) 126),(R Z4812 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4903 u60 60) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z794,Z6888,Z794,Z794⟩,Z1760,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z267,(R (R Z5575 u50 50) u60 60),Z267,Z267⟩,⟨(R u116 (R u84 Z1006 84) 116),Z7074,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u7 Z1984 7),Z3375⟩,⟨⟨(R u65 Z424 65),(R u58 Z6497 58),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1225 84),Z7267,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u107 Z2228 107),Z3663⟩,⟨⟨Z621,Z6786,Z621,Z621⟩,⟨(R (R Z1497 u94 94) u125 125),Z7494,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u116 Z2602 116),Z4396⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5036 u50 50),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z6925,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1814,Z2924⟩,⟨⟨Z298,(R Z5661 u60 60),Z298,Z298⟩,⟨Z1070,(R Z7128 u28 28),Z1070,Z1070⟩,(R u71 Z2021 71),Z3427⟩,⟨⟨Z478,Z6724,Z478,Z478⟩,⟨Z1322,Z7325,Z1322,Z1322⟩,Z2310,Z3832⟩,⟨⟨Z654,Z6807,Z654,Z654⟩,⟨(R Z1602 u127 127),Z7598,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u116 (R u84 Z2696 84) 116),(R Z4562 u42 42)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5338 u26 26) u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z899,(R Z6982 u28 28),Z899,Z899⟩,(R Z1897 u53 53),(R u108 Z3116 108)⟩,⟨⟨(R u71 Z330 71),(R (R Z5768 u42 42) u50 50),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),Z7181,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2059,Z3500⟩,⟨⟨(R Z515 u43 43),Z6747,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1389,Z7406,Z1389,Z1389⟩,(R u107 Z2432 107),Z3947⟩,⟨⟨(R u7 Z714 7),Z6832,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1651,Z7713,Z1651,Z1651⟩,(R u117 Z2757 117),(R (R Z4732 u60 60) u127 127)⟩⟩,⟨⟨⟨Z159,(R Z5429 u60 60),Z159,Z159⟩,⟨(R Z940 u20 20),Z7040,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1951,Z3321⟩,⟨⟨(R u71 Z362 71),(R u58 (R Z5989 u28 28) 58),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),Z7222,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 (R u107 Z2125 107) 121),Z3594⟩,⟨⟨Z575,Z6766,Z575,Z575⟩,⟨(R u84 Z1435 84),(R Z7450 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2500,(R Z4042 u60 60)⟩,⟨⟨(R u71 Z751 71),Z6855,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),(R Z7762 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2815 126),(R Z4836 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4953,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z799,Z6895,Z799,Z799⟩,Z1768,(R u116 Z2909 116)⟩,⟨⟨Z286,(R Z5596 u60 60),Z286,Z286⟩,⟨(R u116 (R u84 Z1012 84) 116),Z7084,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u7 Z1992 7),Z3384⟩,⟨⟨Z436,(R u58 Z6633 58),Z436,Z436⟩,⟨Z1232,Z7275,Z1232,Z1232⟩,(R u108 (R u107 Z2270 107) 108),Z3735⟩,⟨⟨Z631,Z6792,Z631,Z631⟩,⟨Z1557,(R Z7526 u28 28),Z1557,Z1557⟩,(R u116 Z2640 116),(R Z4462 u60 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5056 u60 60) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),Z6935,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1825,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z5696 u50 50) u60 60),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,Z7140,Z1082,Z1082⟩,Z2030,Z3443⟩,⟨⟨Z482,Z6731,Z482,Z482⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z7355 u28 28),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R (R Z2342 u110 110) u125 125),Z3868⟩,⟨⟨Z680,Z6811,Z680,Z680⟩,⟨Z1606,Z7613,Z1606,Z1606⟩,(R u116 Z2703 116),(R Z4578 u42 42)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5374 u26 26) u42 42),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z904 84),(R Z6993 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,Z1902,Z3231⟩,⟨⟨Z334,(R (R Z5781 u42 42) u60 60),Z334,Z334⟩,⟨(R u7 Z1141 7),Z7194,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2077,Z3517⟩,⟨⟨Z525,Z6751,Z525,Z525⟩,⟨Z1393,Z7415,Z1393,Z1393⟩,(R Z2451 u127 127),Z3982⟩,⟨⟨(R u7 Z722 7),Z6838,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1655 u94 94),(R Z7736 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R (R u117 Z2766 117) u125 125),Z4772⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5452 u60 60),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z948 84),Z7046,(R u84 Z948 84),(R u84 Z948 84)⟩,Z1957,Z3327⟩,⟨⟨(R u71 Z366 71),(R u58 Z6065 58),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1203 u20 20),Z7243,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u108 Z2166 108),Z3617⟩,⟨⟨(R u108 Z581 108),Z6771,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1443,Z7456,Z1443,Z1443⟩,(R u121 Z2541 121),Z4210⟩,⟨⟨Z770,Z6860,Z770,Z770⟩,⟨Z1712,Z7777,Z1712,Z1712⟩,Z2830,Z4841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4862 u42 42) u50 50),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z780,Z6869,Z780,Z780⟩,⟨Z1746,Z7818,Z1746,Z1746⟩,(R u117 Z2863 117)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5506 u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z997 84),Z7061,(R u84 Z997 84),(R u84 Z997 84)⟩,(R Z1971 u110 110),Z3352⟩,⟨⟨(R u1 Z389 1),(R u58 Z6257 58),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1213 84),(R Z7252 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u108 (R u107 Z2219 107) 108),Z3644⟩,⟨⟨(R u108 Z588 108),Z6779,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R Z1473 u25 25) u61 61),Z7465,(R (R Z1473 u25 25) u61 61),(R (R Z1473 u25 25) u61 61)⟩,(R u121 (R u117 Z2550 117) 121),Z4320⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4985 u50 50),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z806,Z6908,Z806,Z806⟩,Z1792,Z2914⟩,⟨⟨Z291,(R Z5636 u60 60),Z291,Z291⟩,⟨Z1023,Z7100,Z1023,Z1023⟩,(R u71 Z2007 71),Z3412⟩,⟨⟨Z467,Z6717,Z467,Z467⟩,⟨(R u121 Z1274 121),Z7294,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u108 (R u107 Z2275 107) 108),Z3762⟩,⟨⟨Z646,Z6798,Z646,Z646⟩,⟨Z1580,Z7549,Z1580,Z1580⟩,(R u116 Z2647 116),(R Z4492 u50 50)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5266 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z6940,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,(R u116 (R u108 Z1858 108) 116),(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u71 Z322 71),(R (R Z5715 u42 42) u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1114,Z7153,Z1114,Z1114⟩,Z2044,Z3470⟩,⟨⟨Z487,Z6737,Z487,Z487⟩,⟨Z1368,Z7398,Z1368,Z1368⟩,Z2401,Z3884⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z6819 u28 28),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1638,Z7668,Z1638,Z1638⟩,(R u116 (R u84 Z2711 84) 116),Z4662⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5401 u26 26) u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,Z7004,Z909,Z909⟩,(R u117 Z1914 117),(R u126 Z3304 126)⟩,⟨⟨(R u7 Z339 7),(R Z5850 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),Z7201,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2082,Z3546⟩,⟨⟨Z540,Z6757,Z540,Z540⟩,⟨Z1426,Z7436,Z1426,Z1426⟩,(R u108 Z2485 108),Z4018⟩,⟨⟨(R u71 Z739 71),(R Z6843 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R Z7747 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 (R u117 Z2800 117) 126),Z4799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4887 u60 60),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z787,Z6882,Z787,Z787⟩,⟨Z1757,Z7826,Z1757,Z1757⟩,Z2888⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5519 u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1002 84),Z7071,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R Z1976 u110 110),Z3359⟩,⟨⟨(R u65 Z418 65),(R u58 Z6329 58),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1221 84),Z7259,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u108 (R u107 Z2223 107) 108),Z3651⟩,⟨⟨Z599,(R Z6783 u28 28),Z599,Z599⟩,⟨Z1490,Z7478,Z1490,Z1490⟩,(R u116 Z2590 116),(R Z4364 u60 60)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4995,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z810,Z6916,Z810,Z810⟩,(R u107 Z1802 107),(R u116 Z2921 116)⟩,⟨⟨Z295,(R Z5650 u60 60),Z295,Z295⟩,⟨(R u117 Z1058 117),Z7121,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u71 Z2016 71),Z3422⟩,⟨⟨Z473,(R Z6721 u28 28),Z473,Z473⟩,⟨(R u121 Z1280 121),Z7300,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u108 Z2281 108),Z3825⟩,⟨⟨Z651,Z6803,Z651,Z651⟩,⟨Z1585,(R Z7589 u28 28),Z1585,Z1585⟩,(R u116 Z2693 116),Z4542⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5305 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),Z6950,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u116 (R u108 Z1864 108) 116),(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u71 Z327 71),(R Z5750 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1126 u94 94),Z7173,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2054,Z3491⟩,⟨⟨Z492,Z6741,Z492,Z492⟩,⟨Z1381,Z7402,Z1381,Z1381⟩,(R Z2426 u43 43),Z3915⟩,⟨⟨(R u7 Z707 7),(R Z6829 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1642,Z7698,Z1642,Z1642⟩,(R u117 Z2748 117),(R Z4702 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5417 u26 26) u60 60) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,Z7017,Z928,Z928⟩,Z1928,Z3317⟩,⟨⟨(R u7 Z343 7),(R u58 Z5957 58),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R Z7217 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2119 121),Z3589⟩,⟨⟨Z551,Z6763,Z551,Z551⟩,⟨Z1432,(R Z7446 u28 28),Z1432,Z1432⟩,(R u108 Z2497 108),(R Z4026 u50 50)⟩,⟨⟨(R u71 Z746 71),Z6849,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z7753 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2809 126),Z4813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4935 u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z795,Z6890,Z795,Z795⟩,Z1761,(R u116 Z2905 116)⟩,⟨⟨Z268,(R (R Z5576 u50 50) u127 127),Z268,Z268⟩,⟨(R u84 Z1008 84),Z7075,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u7 Z1986 7),Z3378⟩,⟨⟨(R u65 Z427 65),(R u58 (R Z6549 u28 28) 58),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1226 84),Z7269,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u107 Z2230 107),Z3670⟩,⟨⟨Z626,Z6787,Z626,Z626⟩,⟨(R (R Z1498 u94 94) u125 125),Z7513,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2611 u122 122),(R Z4416 u60 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5040 u60 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z845 65),Z6927,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1818,Z2928⟩,⟨⟨(R u7 Z306 7),(R (R Z5666 u42 42) u50 50),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,(R Z7130 u28 28),Z1076,Z1076⟩,(R u71 Z2022 71),Z3428⟩,⟨⟨Z479,Z6725,Z479,Z479⟩,⟨Z1328,Z7346,Z1328,Z1328⟩,(R (R (R Z2318 u41 41) u46 46) u61 61),Z3854⟩,⟨⟨Z657,(R Z6808 u28 28),Z657,Z657⟩,⟨(R Z1603 u127 127),Z7605,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u116 (R u84 Z2699 84) 116),(R Z4564 u42 42)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5357 u26 26) u50 50),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z901 84),Z6983,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1898,(R u116 (R u108 Z3117 108) 116)⟩,⟨⟨(R u71 Z331 71),(R (R Z5772 u42 42) u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),Z7182,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2070,Z3501⟩,⟨⟨(R Z518 u43 43),Z6748,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1390,Z7412,Z1390,Z1390⟩,(R u107 Z2434 107),Z3955⟩,⟨⟨(R u7 Z716 7),Z6833,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1652,(R Z7733 u28 28),Z1652,Z1652⟩,(R u117 Z2758 117),Z4739⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5431,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z942 u20 20),Z7042,(R Z942 u20 20),(R Z942 u20 20)⟩,Z1953,Z3322⟩,⟨⟨(R u71 Z363 71),(R u58 Z6001 58),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,Z7231,Z1182,Z1182⟩,(R u121 Z2126 121),Z3611⟩,⟨⟨(R u108 Z576 108),Z6768,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u84 Z1437 84),(R Z7452 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R Z2504 u110 110),(R Z4046 u127 127)⟩,⟨⟨Z754,Z6856,Z754,Z754⟩,⟨(R u65 Z1703 65),Z7769,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2816 126),(R Z4837 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4965 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z800,Z6896,Z800,Z800⟩,Z1771,(R u116 Z2910 116)⟩,⟨⟨Z287,(R Z5597 u127 127),Z287,Z287⟩,⟨(R u116 (R u84 Z1014 84) 116),Z7088,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u7 Z1993 7),Z3385⟩,⟨⟨Z440,Z6713,Z440,Z440⟩,⟨(R u121 Z1265 121),Z7278,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u108 (R u107 Z2271 107) 108),Z3750⟩,⟨⟨Z632,Z6793,Z632,Z632⟩,⟨Z1560,Z7534,Z1560,Z1560⟩,(R u116 Z2642 116),(R Z4468 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5206 u26 26) u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R Z6936 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1831,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z318 71),(R Z5700 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,Z7145,Z1088,Z1088⟩,Z2035,Z3445⟩,⟨⟨Z483,Z6732,Z483,Z483⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z7357 u28 28),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R (R Z2344 u110 110) u125 125),Z3875⟩,⟨⟨Z683,Z6812,Z683,Z683⟩,⟨Z1614,Z7636,Z1614,Z1614⟩,(R u116 (R u84 Z2705 84) 116),(R (R Z4582 u42 42) u60 60)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5376 u26 26) u42 42) u50 50),Z88,Z88⟩,⟨(R u84 Z905 84),(R Z6994 u28 28),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u117 Z1903 117),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z335 7),(R (R Z5786 u42 42) u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),Z7195,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2078,Z3519⟩,⟨⟨(R u107 Z526 107),Z6753,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1421,Z7416,Z1421,Z1421⟩,Z2454,Z3992⟩,⟨⟨(R u7 Z723 7),(R Z6839 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1656 u94 94),(R Z7738 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R (R u117 Z2767 117) u125 125),(R Z4778 u50 50)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5453 u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z950 84),Z7048,(R u84 Z950 84),(R u84 Z950 84)⟩,Z1962,Z3328⟩,⟨⟨(R u71 Z368 71),(R u58 Z6081 58),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1205 u20 20),(R Z7248 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u108 Z2177 108),Z3618⟩,⟨⟨(R u108 Z582 108),Z6772,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1447,Z7458,Z1447,Z1447⟩,(R u121 Z2542 121),Z4226⟩,⟨⟨Z771,Z6862,Z771,Z771⟩,⟨Z1739,Z7782,Z1739,Z1739⟩,(R Z2848 u53 53),Z4842⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22922 ok22922)
