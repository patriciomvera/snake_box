import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s27745 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 5637619723) (lf 155653) (lf 155653)) (node (lf 56628540203047) (lf 8633977040986658373676) (lf 56628540203047) (lf 56628540203047)) (node (lf 131956429357200) (lf 136347898544212) (lf 131956429357200) (lf 131956429357200)) (node (lf 206716307161176) (lf 7453223278585886048278) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1400971) (lf 963853888912588824) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 900819985864540214) (lf 3154468903) (lf 3154468903)) (node (lf 136903761928345) (lf 1103492968507588616) (lf 136903761928345) (lf 136903761928345)) (node (lf 3293463) (lf 7453367401470543560740) (lf 3293463) (lf 3293463))) (node (node (lf 98966248267922) (lf 8855419023669752184856) (lf 98966248267922) (lf 98966248267922)) (node (lf 11437260579116744491030) (lf 1035937872303685690) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15772442787) (lf 1130507971215212582) (lf 15772442787) (lf 15772442787)) (lf 3195211)) (node (node (lf 2214830101) (lf 1080969471201902620) (lf 2214830101) (lf 2214830101)) (node (lf 15235375299) (lf 1053952271081701448) (lf 15235375299) (lf 15235375299)) (node (lf 69826438324327) (lf 7453367386077380771848) (lf 69826438324327) (lf 69826438324327)) (lf 109960491499548))) (node (node (node (lf 1335443) (lf 1008911876090232843) (lf 1335443) (lf 1335443)) (node (lf 96768164659336) (lf 8412535051706494795828) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933972254741) (lf 8634112174264247173210) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058959936815292) (lf 7010483408616565243930) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 647199) (lf 8264952076524132401176) (lf 647199) (lf 647199)) (node (lf 8781505959783715651750) (lf 8412580088802280210486) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1126021967331803290) (lf 1130525561656688652) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162407) (lf 8191264187117543702566) (lf 3162407) (lf 3162407))) (node (node (lf 117657945956498) (lf 1116976278928293912) (lf 117657945956498) (lf 117657945956498)) (node (lf 1414164371814629418) (lf 119855223881786) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16577847527) (lf 16845766704) (lf 16577847527) (lf 16577847527)) (lf 3342697)) (node (node (lf 53328528777241) (lf 125351037141020) (lf 53328528777241) (lf 53328528777241)) (node (lf 15436677314) (lf 9150593976835685220424) (lf 15436677314) (lf 15436677314)) (node (lf 1974385) (lf 7969714092754625363980) (lf 1974385) (lf 1974385)) (lf 136347495137287))) (node (node (node (lf 10000343173) (lf 128652189450324) (lf 10000343173) (lf 10000343173)) (node (lf 1053937981860438154) (lf 8412616116499787612212) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16577650839) (lf 8855491120846208843872) (lf 16577650839) (lf 16577650839)) (node (lf 3219847) (lf 118757591285786) (lf 3219847) (lf 3219847))) (node (node (lf 11879456909) (lf 7379562404179991855128) (lf 11879456909) (lf 11879456909)) (node (lf 16174686381) (lf 1035927976699134006) (lf 16174686381) (lf 16174686381)) (node (lf 105784551419033653416149022) (lf 1130522263792844822) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178801) (lf 7969876242132420296752) (lf 3178801) (lf 3178801))) (node (node (lf 88520954929301) (lf 1035926877187244060) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115691372719) (lf 8486403099391829803072) (lf 106115691372719) (lf 106115691372719)) (node (lf 1925227) (lf 1130511271360757822) (lf 1925227) (lf 1925227)) (lf 3252619)) (node (node (lf 1335331) (lf 1053965465221333020) (lf 1335331) (lf 1335331)) (node (lf 14564270217) (lf 1117002667207360584) (lf 14564270217) (lf 14564270217)) (node (lf 2023635) (lf 82473304375316) (lf 2023635) (lf 2023635)) (lf 1116987274916986924))) (node (node (node (lf 9740205138888510980100) (lf 1053965467436007520) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 8412697181293080428596) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426865737) (lf 1117019159881777254) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195149) (lf 104464342564896) (lf 3195149) (lf 3195149))) (node (node (lf 14161191059) (lf 1008889885857841176) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 1053942376819408950) (lf 12282388627) (lf 12282388627)) (node (lf 17248821465) (lf 1130507970812559392) (lf 17248821465) (lf 17248821465)) (node (lf 3440955) (lf 7969903271426765963326) (lf 3440955) (lf 3440955))) (node (node (lf 32437673631771) (lf 109955995090972) (lf 32437673631771) (lf 32437673631771)) (node (lf 1153027620231151792) (lf 8412724209487914467392) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16175177963) (lf 7453151213295266594824) (lf 16175177963) (lf 16175177963)) (lf 3539327)) (node (node (lf 10773132750418740527108) (lf 7379508371979579588652) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1941701) (lf 1117015860944044116) (lf 1941701) (lf 1941701)) (node (lf 8121147447) (lf 7969786154746709934100) (lf 8121147447) (lf 8121147447)) (lf 100064886734902)))) (node (node (node (node (lf 286731) (lf 123154631229498) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 1035922479140995116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107619411) (lf 8412724221582542372950) (lf 6107619411) (lf 6107619411)) (node (lf 140754200461528) (lf 7453250300183650320406) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 80999653353768227677749252) (lf 1053925882802176024) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 1008906378532044854) (lf 7449468967) (lf 7449468967)) (node (lf 1117012018962432152) (lf 1103512759717183496) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3195163) (lf 7453250308979743342630) (lf 3195163) (lf 3195163))) (node (node (lf 1237015) (lf 8855446045267516456984) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503480342) (lf 119852807913530) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6778560549) (lf 1130525563401519142) (lf 6778560549) (lf 6778560549)) (lf 3359063)) (node (node (lf 2214846491) (lf 963880277192015900) (lf 2214846491) (lf 2214846491)) (node (lf 97926681115941660810297348) (lf 8265105225299742343240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69826438291503) (lf 7010429357724455305228) (lf 69826438291503) (lf 69826438291503)) (lf 119852807454731))) (node (node (node (lf 1089541) (lf 1080969471201902603) (lf 1089541) (lf 1089541)) (node (lf 11812520072) (lf 1008905279020417076) (lf 11812520072) (lf 11812520072)) (node (lf 52232775720983) (lf 1053962168028708954) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884563509310) (lf 91269800181786) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1433745) (lf 810731504266543128) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 9150449851752004452406) (lf 62126769446957) (lf 62126769446957)) (node (lf 745501) (lf 1103489670777962516) (lf 745501) (lf 745501)) (node (lf 3309863) (lf 118758665027626) (lf 3309863) (lf 3309863))) (node (node (lf 1253401) (lf 1026915279751708700) (lf 1253401) (lf 1253401)) (node (lf 11584834533905444192282) (lf 1080989262411497530) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1108016365720846502) (lf 1130525564072607792) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457387)) (node (node (lf 87045020344130017658339344) (lf 136347495596060) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1646665) (lf 8855464086054305038408) (lf 1646665) (lf 1646665)) (node (lf 1153054011731837104) (lf 8781415867995595816972) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 9329164316))) (node (node (node (lf 11074117765) (lf 136347495596043) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 900818889976905780) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106603593) (lf 8855473108646722584676) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293443) (lf 8781505947684724785178) (lf 3293443) (lf 3293443))) (node (node (lf 1187977) (lf 8855301930079440338968) (lf 1187977) (lf 1187977)) (node (lf 16174686353) (lf 963870384271835190) (lf 16174686353) (lf 16174686353)) (node (lf 123160269373654) (lf 1130494776270176282) (lf 123160269373654) (lf 123160269373654)) (node (lf 3309873) (lf 111063425695806) (lf 3309873) (lf 3309873))) (node (node (lf 119307817394327) (lf 98964502642716) (lf 119307817394327) (lf 119307817394327)) (node (lf 105565935550638) (lf 963875879145603136) (lf 105565935550638) (lf 105565935550638)) (node (lf 1630363545428901930) (lf 1103512763341062206) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3449251)) (node (node (lf 11208532131) (lf 1035953265466703900) (lf 11208532131) (lf 11208532131)) (node (lf 12175256455500754599946) (lf 1080981565829988436) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056371) (lf 7453178241490100633620) (lf 2056371) (lf 2056371)) (lf 864790088797028363))) (node (node (node (lf 10268778629) (lf 1080989262411497483) (lf 10268778629) (lf 10268778629)) (node (lf 103915460010125) (lf 8486511179185817124916) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287234073) (lf 1130485978969063432) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211535) (lf 7969849211738563002400) (lf 3211535) (lf 3211535))) (node (node (lf 12013756563) (lf 1080947480969510936) (lf 12013756563) (lf 12013756563)) (node (lf 169328347742228) (lf 105558753935418) (lf 169328347742228) (lf 169328347742228)) (node (lf 1859683) (lf 1130494776941264932) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 8781623061066245931070) (lf 3244351) (lf 3244351))) (node (node (lf 85232590957989897477251082) (lf 123151745237020) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1153027620096835744) (lf 8855464081656258527296) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 16175177957) (lf 87970057289736) (lf 16175177957) (lf 16175177957)) (lf 83568521052171)) (node (node (lf 15369281699) (lf 8412535047308448284716) (lf 15369281699) (lf 15369281699)) (node (lf 6375989323) (lf 1080989262411497556) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 122055723565076) (lf 7986798679) (lf 7986798679)) (lf 981884783653765174)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948912001035) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282355879) (lf 8855464070661142249516) (lf 12282355879) (lf 12282355879)) (node (lf 14430134467) (lf 9150611998930776129622) (lf 14430134467) (lf 14430134467)) (node (lf 2056429) (lf 104463671476246) (lf 2056429) (lf 2056429))) (node (node (lf 9731940485) (lf 7379472332187444281368) (lf 9731940485) (lf 9731940485)) (node (lf 12819243183) (lf 1080963973643714614) (lf 12819243183) (lf 12819243183)) (node (lf 6376087627) (lf 1130494775330652172) (lf 6376087627) (lf 6376087627)) (node (lf 3326235) (lf 107763280150566) (lf 3326235) (lf 3326235))) (node (node (lf 84023517438318590189256710) (lf 9150611964845915668504) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855784546461073558) (lf 131948912214074) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1099004218327990436) (lf 16845717546) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3277151)) (node (node (lf 4228112411) (lf 1035937872303685660) (lf 4228112411) (lf 4228112411)) (node (lf 125907571875973) (lf 963880279876485192) (lf 125907571875973) (lf 125907571875973)) (node (lf 132507192058031) (lf 84671790792716) (lf 132507192058031) (lf 132507192058031)) (lf 125353654517788))) (node (node (node (lf 4630585349) (lf 109960491597896) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 864790090139303988) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564384979) (lf 8486529217773582450784) (lf 14564384979) (lf 14564384979)) (node (lf 17249018049) (lf 7010528444612839030810) (lf 17249018049) (lf 17249018049))) (node (node (lf 1140957193) (lf 819738703521300504) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333678096) (lf 8265042165009354391606) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1826911) (lf 1130491477466808342) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 7969849217236121141290) (lf 3244331) (lf 3244331))) (node (node (lf 18143619768329) (lf 98959939239964) (lf 18143619768329) (lf 18143619768329)) (node (lf 105565801316524) (lf 1080992560946430010) (lf 105565801316524) (lf 105565801316524)) (node (lf 8121098343) (lf 16443326538) (lf 8121098343) (lf 8121098343)) (lf 3309935)) (node (node (lf 123705863905425) (lf 1117010363385823260) (lf 123705863905425) (lf 123705863905425)) (node (lf 5973286921) (lf 8855473093253559795784) (lf 5973286921) (lf 5973286921)) (node (lf 679987) (lf 118756651761676) (lf 679987) (lf 679987)) (lf 900814488306286599))) (node (node (node (lf 13221798021) (lf 1026938369496236043) (lf 13221798021) (lf 13221798021)) (node (lf 11068262641749675245580) (lf 1035926877187506228) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 66526963769431) (lf 9150639028225121796196) (lf 66526963769431) (lf 66526963769431)) (node (lf 3547567) (lf 7453223284083444187168) (lf 3547567) (lf 3547567))) (node (node (lf 1204243) (lf 8265042148516679974936) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 8412724203990356328502) (lf 3959857203) (lf 3959857203)) (node (lf 14967062742) (lf 1103489671180615706) (lf 14967062742) (lf 14967062742)) (node (lf 3473717) (lf 130855037943876) (lf 3473717) (lf 3473717))) (node (node (lf 119307280490633) (lf 100061195714588) (lf 119307280490633) (lf 119307280490633)) (node (lf 175926223028272) (lf 1035933474257272896) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407411962059) (lf 1130534361507938372) (lf 131407411962059) (lf 131407411962059)) (lf 3219847)) (node (node (lf 11476983971) (lf 125352782102556) (lf 11476983971) (lf 11476983971)) (node (lf 14698504387) (lf 1026940568519524436) (lf 14698504387) (lf 14698504387)) (node (lf 9224480056518695862450) (lf 7010483405318030360596) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 981883684142137396))) (node (node (node (lf 13490135177) (lf 128652189614186) (lf 13490135177) (lf 13490135177)) (node (lf 8707709976289488486540) (lf 8486529193584326639668) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 136904298930391) (lf 1130494775062216712) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178773) (lf 8781623044573571514400) (lf 3178773) (lf 3178773))) (node (node (lf 46731190542357) (lf 8265105198911463276568) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996881045) (lf 1035933474257109050) (lf 103915996881045) (lf 103915996881045)) (node (lf 15504023779) (lf 1103489671851704356) (lf 15504023779) (lf 15504023779)) (lf 3408193)) (node (node (lf 119857170497674) (lf 8456192028) (lf 119857170497674) (lf 119857170497674)) (node (lf 1614019) (lf 1053947874377547840) (lf 1614019) (lf 1614019)) (node (lf 15906676909) (lf 7453250292487068925960) (lf 15906676909) (lf 15906676909)) (lf 98959536390155)) (node (node (lf 15369347237) (lf 7379562415175108132908) (lf 15369347237) (lf 15369347237)) (node (lf 1974473) (lf 1080990361923141716) (lf 1974473) (lf 1974473)) (node (lf 16712130775) (lf 7969903248337021779988) (lf 16712130775) (lf 16712130775)) (lf 1026920777309929483)))) (node (node (node (node (lf 1597573) (lf 9329164346) (lf 1597573) (lf 1597573)) (node (lf 11879637157) (lf 819754092120686644) (lf 11879637157) (lf 11879637157)) (node (lf 981902380672499858) (lf 1080981566769725526) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2105533) (lf 7969849206241004863510) (lf 2105533) (lf 2105533))) (node (node (lf 139275) (lf 7379508360984463310872) (lf 139275) (lf 139275)) (node (lf 16040452267) (lf 864791189650931766) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 16845471756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 130853024677926) (lf 3211553) (lf 3211553))) (node (node (lf 118207768879251) (lf 8855491081263790243864) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974220062870) (lf 1080981565829988410) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7449927719) (lf 1130522265135022122) (lf 7449927719) (lf 7449927719)) (lf 3391845)) (node (node (lf 6375858207) (lf 109959619084316) (lf 6375858207) (lf 6375858207)) (node (lf 15503794371) (lf 981894678385999944) (lf 15503794371) (lf 15503794371)) (node (lf 1080995317913796782) (lf 6493974566855176880140) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 128652189450268))) (node (node (node (lf 2483200005) (lf 125351037141003) (lf 2483200005) (lf 2483200005)) (node (lf 129204361732267) (lf 900818887158333492) (lf 129204361732267) (lf 129204361732267)) (node (lf 14564384919) (lf 1026943868799320160) (lf 14564384919) (lf 14564384919)) (node (lf 1157561459784024256) (lf 7453277323980437848090) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 3288473609) (lf 1008889885857628184) (lf 3288473609) (lf 3288473609)) (node (lf 16174686383) (lf 900819989488533558) (lf 16174686383) (lf 16174686383)) (node (lf 69825498701911) (lf 16442900502) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375405) (lf 8191327239711350259754) (lf 3375405) (lf 3375405))) (node (node (lf 48930482233365) (lf 963869282075574300) (lf 48930482233365) (lf 48930482233365)) (node (lf 69823350956087) (lf 900825484228100160) (lf 69823350956087) (lf 69823350956087)) (node (lf 7584129097) (lf 16846143582) (lf 7584129097) (lf 7584129097)) (lf 3359091)) (node (node (lf 123156108083344) (lf 1117012562409111580) (lf 123156108083344) (lf 123156108083344)) (node (lf 1777865) (lf 9150639012831959007304) (lf 1777865) (lf 1777865)) (node (lf 2007251) (lf 8781505939988143390732) (lf 2007251) (lf 2007251)) (lf 1026915279751708683))) (node (node (node (lf 319495) (lf 1117012563684425818) (lf 319495) (lf 319495)) (node (lf 1351106279510409228) (lf 98964502904884) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 66526426882073) (lf 1117018060370149476) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227913) (lf 7969741125347505913888) (lf 3227913) (lf 3227913))) (node (node (lf 1812127763) (lf 9150485864056349065240) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 8855464076158700388406) (lf 12282405043) (lf 12282405043)) (node (lf 6510288929) (lf 1130494776672829472) (lf 6510288929) (lf 6510288929)) (node (lf 3424567) (lf 130856380121176) (lf 3424567) (lf 3424567))) (node (node (lf 972861642219094152) (lf 1080963973643681820) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115691323553) (lf 105561572671552) (lf 106115691323553) (lf 106115691323553)) (node (lf 9224444023324234498218) (lf 1130534362850115672) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3408255)) (node (node (lf 1351717) (lf 126452293746716) (lf 1351717) (lf 1351717)) (node (lf 1663173) (lf 1026943867054456916) (lf 1663173) (lf 1663173)) (node (lf 2023543) (lf 91269397528596) (lf 2023543) (lf 2023543)) (lf 1116991672963498036))) (node (node (node (lf 352267) (lf 83566776254488) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 8855473082258443518004) (lf 3288719403) (lf 3288719403)) (node (lf 136903762043033) (lf 16442785800) (lf 136903762043033) (lf 136903762043033)) (node (lf 3162391) (lf 111061680865316) (lf 3162391) (lf 3162391))) (node (node (lf 99516071190675) (lf 9150548914451132366872) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 105561572507706) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15772475619) (lf 1130496976098770982) (lf 15772475619) (lf 15772475619)) (lf 3547567)) (node (node (lf 15944730714125) (lf 1008911876090232860) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663171) (lf 981894675970031688) (lf 1663171) (lf 1663171)) (node (lf 69826572574827) (lf 118756383326216) (lf 69826572574827) (lf 69826572574827)) (lf 3892543499)) (node (node (lf 125906229502117) (lf 900814489111822380) (lf 125906229502117) (lf 125906229502117)) (node (lf 1974417) (lf 1117021358502264916) (lf 1974417) (lf 1974417)) (node (lf 16577650871) (lf 7969687076654419230742) (lf 16577650871) (lf 16577650871)) (lf 100064887291958))))) (node (node (node (node (node (lf 286725) (lf 9328820282) (lf 286725) (lf 286725)) (node (lf 10846928735012479320070) (lf 900814491930394668) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1728595) (lf 8412697199984778100822) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284696) (lf 7969732112650693017622) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1663115) (lf 981868287690506264) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 100061195747382) (lf 4228243499) (lf 4228243499)) (node (lf 1117015867454570696) (lf 1130514566271811592) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3326231) (lf 7969903257133114802212) (lf 3326231) (lf 3326231))) (node (node (lf 810731505810817156) (lf 8412724187497681911832) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512784544503578662) (lf 1080973869248479290) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8634112179769926238370) (lf 1103489671985922086) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244363)) (node (node (lf 2214830093) (lf 1116998268757737500) (lf 2214830093) (lf 2214830093)) (node (lf 1613893) (lf 1080973869248577608) (lf 1613893) (lf 1613893)) (node (lf 69826438324303) (lf 8191264170624869285896) (lf 69826438324303) (lf 69826438324303)) (lf 5637373963))) (node (node (node (lf 1597587) (lf 1008911878976176192) (lf 1597587) (lf 1597587)) (node (lf 11812520100) (lf 900818886352912436) (lf 11812520100) (lf 11812520100)) (node (lf 5704818709) (lf 8855473103149164445786) (lf 5704818709) (lf 5704818709)) (node (lf 69826438225983) (lf 7453205266386399789082) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 647215) (lf 8412526029114077249560) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 8486367065097252634678) (lf 1450033) (lf 1450033)) (node (lf 1126020317460381850) (lf 1130534357749841932) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211559) (lf 7453277332776530870314) (lf 3211559) (lf 3211559))) (node (node (lf 963870386017198226) (lf 900814488306286620) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1414164371814629402) (lf 1026943867054456890) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 135805726941351) (lf 1130507971886301232) (lf 135805726941351) (lf 135805726941351)) (lf 3359083)) (node (node (lf 53330676293661) (lf 126450682986524) (lf 53330676293661) (lf 53330676293661)) (node (lf 126458200129730) (lf 1008916276150272072) (lf 126458200129730) (lf 126458200129730)) (node (lf 7584210993) (lf 7453223273088327909388) (lf 7584210993) (lf 7584210993)) (lf 136347495137291))) (node (node (node (lf 11074084997) (lf 131948912214027) (lf 11074084997) (lf 11074084997)) (node (lf 1053936882281627786) (lf 8486403092794760036404) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 9076798002144061571222) (lf 1053965466563592288) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227907) (lf 7453340374375221149722) (lf 3227907) (lf 3227907))) (node (node (lf 1187981) (lf 864774696976515096) (lf 1187981) (lf 1187981)) (node (lf 132504104607917) (lf 1080963973643927606) (lf 132504104607917) (lf 132504104607917)) (node (lf 105785658228184424395685918) (lf 1130525562327777302) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211569) (lf 7969903263730184568880) (lf 3211569) (lf 3211569))) (node (node (lf 84122774184073) (lf 1053941275965161500) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565935550638) (lf 8633977051981774651456) (lf 105565935550638) (lf 105565935550638)) (node (lf 61030076604459) (lf 1130514569895690302) (lf 61030076604459) (lf 61030076604459)) (lf 3375481)) (node (node (lf 2617548835) (lf 1080987063388209180) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 1008923970718318676) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 7969669061156398088212) (lf 2023603) (lf 2023603)) (lf 94567329153068))) (node (node (node (lf 9740205143286557491204) (lf 1080987065200279648) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103915460059277) (lf 9150566944242804670516) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933972287513) (lf 9150666053121420951658) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244301) (lf 111061412429856) (lf 3244301) (lf 3244301))) (node (node (lf 10403111059) (lf 1026904284635758616) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 1080963974583681078) (lf 1482805) (lf 1482805)) (node (lf 15101272225) (lf 1130514567882424352) (lf 15101272225) (lf 15101272225)) (node (lf 3473723) (lf 8191264200311683235902) (lf 3473723) (lf 3473723))) (node (node (lf 50031738724379) (lf 5637619740) (lf 50031738724379) (lf 50031738724379)) (node (lf 1153027620231151776) (lf 8634085138372831739968) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906726117) (lf 82472499068936) (lf 15906726117) (lf 15906726117)) (lf 83564762955787)) (node (node (lf 10773348923200854310916) (lf 8412526040109193527340) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613965) (lf 123153758814292) (lf 1613965) (lf 1613965)) (node (lf 8523800679) (lf 104463537258516) (lf 8523800679) (lf 8523800679)) (lf 864791193341919286)))) (node (node (node (node (lf 286739) (lf 125351036928011) (lf 286739) (lf 286739)) (node (lf 11745419427) (lf 1080958476085788716) (lf 11745419427) (lf 11745419427)) (node (lf 5839151171) (lf 9150593984532266614870) (lf 5839151171) (lf 5839151171)) (node (lf 2056427) (lf 7969759134248457289750) (lf 2056427) (lf 2056427))) (node (node (lf 9887580933094851559428) (lf 1080947480969052184) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449600047) (lf 1026920777309962294) (lf 7449600047) (lf 7449600047)) (node (lf 9150593986187843141784) (lf 1130534357481406472) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3244315) (lf 96768163708966) (lf 3244315) (lf 3244315))) (node (node (lf 30238247673875) (lf 9150593950447406153752) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015642841239) (lf 123151745450042) (lf 105015642841239) (lf 105015642841239)) (node (lf 1603336999258325028) (lf 1130534359494672422) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490135)) (node (node (lf 2214846487) (lf 981894675969933340) (lf 2214846487) (lf 2214846487)) (node (lf 125907571876035) (lf 8412679177889687191624) (lf 125907571876035) (lf 125907571876035)) (node (lf 110620845065368920025317422) (lf 7453151215494289850380) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 119856096296988))) (node (node (node (lf 872488965) (lf 1080969473014235200) (lf 872488965) (lf 872488965)) (node (lf 11812503688) (lf 1026919677798334516) (lf 11812503688) (lf 11812503688)) (node (lf 12618104422856315822162) (lf 9150666044325327929434) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1720444884026638398) (lf 7453232287984164061210) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1433739) (lf 819738698957897752) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681342992) (lf 900819986669961270) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 794709) (lf 1103492969312894996) (lf 794709) (lf 794709)) (node (lf 3326247) (lf 130853293113386) (lf 3326247) (lf 3326247))) (node (node (lf 18143619768341) (lf 1035922479140667420) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559221) (lf 125352782102586) (lf 12953559221) (lf 12953559221)) (node (lf 7584145509) (lf 1130534360165761072) (lf 7584145509) (lf 7584145509)) (lf 3539307)) (node (node (lf 87046200935750735069642768) (lf 8456405020) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5973286981) (lf 9150611991234194735176) (lf 5973286981) (lf 5973286981)) (node (lf 974947) (lf 7453277316283856453644) (lf 974947) (lf 974947)) (lf 810742494416699403))) (node (node (node (lf 13221601413) (lf 136348770959444) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 981883680853753908) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426882133) (lf 9150621013826612281444) (lf 66526426882133) (lf 66526426882133)) (node (lf 3318163) (lf 7453367395972985421850) (lf 3318163) (lf 3318163))) (node (node (lf 11879587985) (lf 864774699795087384) (lf 11879587985) (lf 11879587985)) (node (lf 8855301943827497320592) (lf 8634058111277509328950) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123160269373654) (lf 1130496975293464602) (lf 123160269373654) (lf 123160269373654)) (node (lf 3375413) (lf 118760007204926) (lf 3375413) (lf 3375413))) (node (node (lf 119307280507017) (lf 100059450884124) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819284142) (lf 981890277923520576) (lf 12819284142) (lf 12819284142)) (node (lf 1630361895557480490) (lf 1130534361105285182) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506553)) (node (node (lf 11476967587) (lf 1053967664244621340) (lf 11476967587) (lf 11476967587)) (node (lf 12175328513094792527882) (lf 1117010363385823316) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1859795) (lf 7969687075554907602964) (lf 1859795) (lf 1859795)) (lf 98961684070411))) (node (node (node (lf 13490004101) (lf 125352782102539) (lf 13490004101) (lf 13490004101)) (node (lf 6936768500368374268044) (lf 8855446060660679245876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526963769369) (lf 1130488177992351752) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244303) (lf 8781505950983259668512) (lf 3244303) (lf 3244303))) (node (node (lf 14161240211) (lf 1116976278525345816) (lf 14161240211) (lf 14161240211)) (node (lf 103915996995749) (lf 963875879145439290) (lf 103915996995749) (lf 103915996995749)) (node (lf 7181475939) (lf 1130496975964553252) (lf 7181475939) (lf 7181475939)) (node (lf 3277119) (lf 8781650082664010203198) (lf 3277119) (lf 3277119))) (node (node (lf 85232590957989897410068490) (lf 125351036928028) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 1026926276613275712) (lf 1597507) (lf 1597507)) (node (lf 1974509) (lf 7453205256490795139080) (lf 1974509) (lf 1974509)) (lf 94560953008139)) (node (node (lf 125905692565667) (lf 8855256905078282829868) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731147) (lf 1117018059967332436) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 130851816718356) (lf 7986798647) (lf 7986798647)) (lf 1008906378532012043)))) (node (node (node (node (lf 1138821) (lf 131950724382778) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 1026915281496997932) (lf 15503581351) (lf 15503581351)) (node (lf 14430134419) (lf 1026938371241181270) (lf 14430134419) (lf 14430134419)) (node (lf 2056381) (lf 111060741341206) (lf 2056381) (lf 2056381))) (node (node (lf 11611021453) (lf 774702704428941336) (lf 11611021453) (lf 11611021453)) (node (lf 16040468655) (lf 1116992771199549494) (lf 16040468655) (lf 16040468655)) (node (lf 6376087579) (lf 1130496974353940492) (lf 6376087579) (lf 6376087579)) (node (lf 3440925) (lf 111061815083046) (lf 3440925) (lf 3440925))) (node (node (lf 84023517546408279848181766) (lf 1026904286380720152) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1107989974220161190) (lf 136347495596090) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9003074083391570215076) (lf 1130507971483648042) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3318163)) (node (node (lf 6375596059) (lf 1053952271081603100) (lf 6375596059) (lf 6375596059)) (node (lf 15369543813) (lf 8412697192288196706376) (lf 15369543813) (lf 15369543813)) (node (lf 131407411994799) (lf 7010456379322219577356) (lf 131407411994799) (lf 131407411994799)) (lf 126450682527755))) (node (node (node (lf 1409392645) (lf 119852807913483) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 7896071253637961613364) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14967054551) (lf 8634103170363527299168) (lf 14967054551) (lf 14967054551)) (node (lf 17248952545) (lf 7453250302382673575962) (lf 17248952545) (lf 17248952545))) (node (node (lf 2214731789) (lf 864774695634288664) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 8412616117599299239990) (lf 11879702701) (lf 11879702701)) (node (lf 53332690034775) (lf 1130494776001740822) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260715) (lf 8781505956480817807402) (lf 3260715) (lf 3260715))) (node (node (lf 48930482233367) (lf 864790088797028380) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564735) (lf 128651317035066) (lf 1564735) (lf 1564735)) (node (lf 7584145481) (lf 16845979722) (lf 7584145481) (lf 7584145481)) (lf 3342703)) (node (node (lf 123708011454617) (lf 1008926169741606940) (lf 123708011454617) (lf 123708011454617)) (node (lf 1646789) (lf 9150620998433449492552) (lf 1646789) (lf 1646789)) (node (lf 1666396739890462770) (lf 7231979437793722482700) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 94563637493771))) (node (node (node (lf 7231862348606289805445) (lf 1008926172627337306) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351106279510458404) (lf 1053941275965423668) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 53332287348761) (lf 1053967665586847844) (lf 53332287348761) (lf 53332287348761)) (node (lf 3383707) (lf 7969732118148251156512) (lf 3383707) (lf 3383707))) (node (node (lf 1543675923) (lf 8412616101106624823320) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 9150593966940080570422) (lf 3959873587) (lf 3959873587)) (node (lf 1843297) (lf 1103492969715548186) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 118760812511306) (lf 3522869) (lf 3522869))) (node (node (lf 119307817394313) (lf 1008906378532012060) (lf 119307817394313) (lf 119307817394313)) (node (lf 175926223028256) (lf 1053947873035190336) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407411962027) (lf 1130522267282505802) (lf 131407411962027) (lf 131407411962027)) (lf 3416479)) (node (node (lf 12013887651) (lf 1053968763756265500) (lf 12013887651) (lf 12013887651)) (node (lf 15772246211) (lf 1080983764853276756) (lf 15772246211) (lf 15772246211)) (node (lf 2040053) (lf 7453205263087864905748) (lf 2040053) (lf 2040053)) (lf 1026919677798285319))) (node (node (node (lf 900803498022609028) (lf 1117024658312331376) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8707709974640019669132) (lf 8855464075059188760628) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709622509721) (lf 1103475376321282056) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195157) (lf 91270471270436) (lf 3195157) (lf 3195157))) (node (node (lf 46732801155093) (lf 8412679151501408124952) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098981675319574692) (lf 1053947873035026490) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15772459235) (lf 1130514568150859812) (lf 15772459235) (lf 15772459235)) (lf 3440961)) (node (node (lf 18143888236565) (lf 900825483422728220) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 9150666030031676768320) (lf 13624713411) (lf 13624713411)) (node (lf 1941677) (lf 7453277314084833198088) (lf 1941677) (lf 1941677)) (lf 98965375057948)) (node (node (lf 12148056197) (lf 864785692092792876) (lf 12148056197) (lf 12148056197)) (node (lf 1646737) (lf 1117019159478976596) (lf 1646737) (lf 1646737)) (node (lf 16712130743) (lf 8781559987581718446100) (lf 16712130743) (lf 16712130743)) (lf 1053942377691824182)))) (node (node (node (node (lf 1204363) (lf 105558753935371) (lf 1204363) (lf 1204363)) (node (lf 11208532105) (lf 7379517383576880857140) (lf 11208532105) (lf 11208532105)) (node (lf 5704933397) (lf 8412724223781565628506) (lf 5704933397) (lf 5704933397)) (node (lf 2007277) (lf 7969903249436533407766) (lf 2007277) (lf 2007277))) (node (node (lf 385041) (lf 810731501447970840) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 7896071254737473241142) (lf 12819226791) (lf 12819226791)) (node (lf 122610245001371) (lf 1130507969470382092) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244321) (lf 7231979452087373643814) (lf 3244321) (lf 3244321))) (node (node (lf 118209782161559) (lf 9150638986443679940632) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 117656200593466) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16040911075) (lf 1130525563669954602) (lf 16040911075) (lf 16040911075)) (lf 3457381)) (node (node (lf 1318945) (lf 117653516222492) (lf 1318945) (lf 1318945)) (node (lf 15503909065) (lf 8412724213885960978504) (lf 15503909065) (lf 15503909065)) (node (lf 131957436268718) (lf 87970325725196) (lf 131957436268718) (lf 131957436268718)) (lf 131948911755271))) (node (node (node (lf 4630683653) (lf 125353654517844) (lf 4630683653) (lf 4630683653)) (node (lf 129204361715875) (lf 7896107282434980642868) (lf 129204361715875) (lf 129204361715875)) (node (lf 14430134423) (lf 8634112177562782056544) (lf 14430134423) (lf 14430134423)) (node (lf 3162371) (lf 7969786158045244817434) (lf 3162371) (lf 3162371))) (node (node (lf 3288604689) (lf 1053925882802421784) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607919) (lf 981884780365381686) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232909938767) (lf 16845553686) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391789) (lf 111062486171696) (lf 3391789) (lf 3391789))) (node (node (lf 48929945329673) (lf 981883680853491740) (lf 48929945329673) (lf 48929945329673)) (node (lf 69823216705591) (lf 7896107289032050409536) (lf 69823216705591) (lf 69823216705591)) (node (lf 8121000009) (lf 16443621486) (lf 8121000009) (lf 8121000009)) (lf 3391859)) (node (node (lf 123158188531864) (lf 119855223881756) (lf 123158188531864) (lf 123158188531864)) (node (lf 1646729) (lf 1053952272424058952) (lf 1646729) (lf 1646729)) (node (lf 2007219) (lf 7453367388276404027404) (lf 2007219) (lf 2007219)) (lf 1035922481624170540))) (node (node (node (lf 1122313) (lf 119856096591962) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 8265105214304626065460) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287332425) (lf 9150639029324633423974) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260681) (lf 7453250305681208459296) (lf 3260681) (lf 3260681))) (node (node (lf 10134659219) (lf 900803496814116888) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 9150611981338590085174) (lf 12148170915) (lf 12148170915)) (node (lf 15101321433) (lf 1130496975696117792) (lf 15101321433) (lf 15101321433)) (node (lf 3522871) (lf 130856782774366) (lf 3522871) (lf 3522871))) (node (node (lf 972865490711134344) (lf 1116992771199516700) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 141300197744817) (lf 8412679173491640680512) (lf 141300197744817) (lf 141300197744817)) (node (lf 9224444023324234301610) (lf 1130534363252768862) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441023)) (node (node (lf 55528894275619) (lf 1117021358502264860) (lf 55528894275619) (lf 55528894275619)) (node (lf 1941707) (lf 1035951066443415636) (lf 1941707) (lf 1941707)) (node (lf 8523817079) (lf 7453232284685629177876) (lf 8523817079) (lf 8523817079)) (lf 98964502642699))) (node (node (node (lf 614411) (lf 864774695634042904) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 9150620987438333214772) (lf 3288719399) (lf 3288719399)) (node (lf 136904298930377) (lf 16845438984) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211543) (lf 7231979450987862016036) (lf 3211543) (lf 3211543))) (node (node (lf 99516071190661) (lf 963853891597418520) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098981675319459988) (lf 109956800512058) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15504007363) (lf 1130500274633703462) (lf 15504007363) (lf 15504007363)) (lf 3178821)) (node (node (lf 1946378261) (lf 1026926274868150300) (lf 1946378261) (lf 1946378261)) (node (lf 1728707) (lf 1008916274136907848) (lf 1728707) (lf 1728707)) (node (lf 69826572574823) (lf 130851011411976) (lf 69826572574823) (lf 69826572574823)) (lf 9328607260)) (node (node (lf 125905692565637) (lf 7896107278036934131756) (lf 125905692565637) (lf 125905692565637)) (node (lf 16175079625) (lf 128651317035092) (lf 16175079625) (lf 16175079625)) (node (lf 1117028512710705334) (lf 87970996813846) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 105557411708939))))) (node (node (node (node (node (lf 548869) (lf 119852807700491) (lf 548869) (lf 548869)) (node (lf 10847144907794593103878) (lf 963864884029325356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5839167571) (lf 8634058128869695373398) (lf 5839167571) (lf 5839167571)) (node (lf 140754200477940) (lf 91269531746326) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1155085) (lf 1026904284635299864) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 963870381587251254) (lf 7449468971) (lf 7449468971)) (node (lf 1008925627905540248) (lf 1130522262853320712) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3490073) (lf 8191327236412815376420) (lf 3490073) (lf 3490073))) (node (node (lf 98966046916740) (lf 8486511163792654336024) (lf 98966046916740) (lf 98966046916740)) (node (lf 11437512784544503578646) (lf 1117002666804314170) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1876069) (lf 1130514568285077542) (lf 1876069) (lf 1876069)) (lf 3342667)) (node (node (lf 1946329101) (lf 105561572507676) (lf 1946329101) (lf 1946329101)) (node (lf 55531042054213) (lf 1117002666804412488) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438324271) (lf 8781559980984648679432) (lf 69826438324271) (lf 69826438324271)) (lf 9328820252))) (node (node (node (lf 1597603) (lf 1053947875249963072) (lf 1597603) (lf 1597603)) (node (lf 96768164659336) (lf 98961684119604) (lf 96768164659336) (lf 96768164659336)) (node (lf 12544182333624451366932) (lf 1035947769519194202) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1720444884563640414) (lf 7969714100451206758426) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 81605370723245044590002182) (lf 8855247886883911794712) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 8633941017687197483062) (lf 35737416622125) (lf 35737416622125)) (node (lf 794715) (lf 16442884116) (lf 794715) (lf 794715)) (node (lf 3227943) (lf 7969786166841337839658) (lf 3227943) (lf 3227943))) (node (node (lf 117659959230615) (lf 94563637493788) (lf 117659959230615) (lf 117659959230615)) (node (lf 1414164371814563866) (lf 1117015860944044090) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16040911015) (lf 1130514568956166192) (lf 16040911015) (lf 16040911015)) (lf 3391851)) (node (node (lf 35736342700049) (lf 128649974677532) (lf 35736342700049) (lf 35736342700049)) (node (lf 15436792008) (lf 8486529204579442917448) (lf 15436792008) (lf 15436792008)) (node (lf 202317723713584) (lf 91268860657676) (lf 202317723713584) (lf 202317723713584)) (lf 136348770959388))) (node (node (node (lf 13221568645) (lf 131950724382804) (lf 13221568645) (lf 13221568645)) (node (lf 1053937981793255562) (lf 8855337974269622157364) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1777753) (lf 1080987064327864416) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 7969849208440028119066) (lf 3252619) (lf 3252619))) (node (node (lf 10805715081) (lf 8412580072309605793816) (lf 10805715081) (lf 10805715081)) (node (lf 12953460881) (lf 1116992771199762486) (lf 12953460881) (lf 12953460881)) (node (lf 105785658223678075989245982) (lf 1130534358420930582) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244337) (lf 8191327243009885143088) (lf 3244337) (lf 3244337))) (node (node (lf 119307280507029) (lf 1080962874132037660) (lf 119307280507029) (lf 119307280507029)) (node (lf 12886466742) (lf 9150485886046581620800) (lf 12886466742) (lf 12886466742)) (node (lf 1630363545429098570) (lf 1130522266477199422) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3408249)) (node (node (lf 2885984291) (lf 1117015860944044060) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 1026938369496236116) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056419) (lf 84672327663636) (lf 2056419) (lf 2056419)) (lf 819754091852234763))) (node (node (node (lf 9740205143287027277830) (lf 123154631475296) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318390243469) (lf 981883683269722164) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426865689) (lf 1117021358905032810) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293453) (lf 118757993938976) (lf 3293453) (lf 3293453))) (node (node (lf 12013723795) (lf 1035911484024717336) (lf 12013723795) (lf 12013723795)) (node (lf 169328347856932) (lf 1116992771602710582) (lf 169328347856932) (lf 169328347856932)) (node (lf 17248821409) (lf 1130522264463933472) (lf 17248821409) (lf 17248821409)) (node (lf 3522875) (lf 8781560010671462629438) (lf 3522875) (lf 3522875))) (node (node (lf 85231410240267290920763402) (lf 117653516009500) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9445602264933595480224) (lf 9150593972437638709312) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1941739) (lf 7453160220494521352200) (lf 1941739) (lf 1941739)) (lf 83572212072472)) (node (node (lf 11611185315) (lf 7379517379178834346028) (lf 11611185315) (lf 11611185315)) (node (lf 1941645) (lf 1035953265466703956) (lf 1941645) (lf 1941645)) (node (lf 8523800663) (lf 111060607123476) (lf 8523800663) (lf 8523800663)) (lf 100061195714571)))) (node (node (node (node (lf 548883) (lf 128649974464523) (lf 548883) (lf 548883)) (node (lf 12282290339) (lf 1116987273641623596) (lf 12282290339) (lf 12282290339)) (node (lf 5839151123) (lf 1008923972731666518) (lf 5839151123) (lf 5839151123)) (node (lf 2056411) (lf 7453277321781414592534) (lf 2056411) (lf 2056411))) (node (node (lf 9887652990688889487364) (lf 1116976278524887064) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702699) (lf 1035927976698921014) (lf 11879702699) (lf 11879702699)) (node (lf 1117015867454455960) (lf 1130491476795719692) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3277083) (lf 7453277330577507614758) (lf 3277083) (lf 3277083))) (node (node (lf 47832447000599) (lf 1008889887871205400) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642742935) (lf 125351037141050) (lf 105015642742935) (lf 105015642742935)) (node (lf 1099008066820260036) (lf 1130500274902138922) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3211615)) (node (node (lf 6375612447) (lf 1008916274136809500) (lf 6375612447) (lf 6375612447)) (node (lf 15369543875) (lf 8855401035659521736776) (lf 15369543875) (lf 15369543875)) (node (lf 132507192090855) (lf 7969660049559096819724) (lf 132507192090855) (lf 132507192090855)) (lf 123154631229468))) (node (node (node (lf 1409359877) (lf 1116998270033264704) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 1053941275965210676) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151126) (lf 1080983765792981082) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018097) (lf 7969741122048971030554) (lf 17249018097) (lf 17249018097))) (node (node (lf 11678122122) (lf 7084369463003828371480) (lf 11678122122) (lf 11678122122)) (node (lf 11216124835161333678124) (lf 7896107283534492270646) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 794653) (lf 1130534358286712852) (lf 794653) (lf 794653)) (node (lf 3162411) (lf 7231979454286396899370) (lf 3162411) (lf 3162411))) (node (node (lf 13745439023113) (lf 1116987273641295900) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 1080990361923141690) (lf 12953559213) (lf 12953559213)) (node (lf 8121016421) (lf 16845881406) (lf 8121016421) (lf 8121016421)) (lf 3244399)) (node (node (lf 87046201075363972919787536) (lf 1008923970718318620) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933166948361) (lf 1026930674659786824) (lf 48933166948361) (lf 48933166948361)) (node (lf 974899) (lf 104463000387596) (lf 974899) (lf 974899)) (lf 819749693805658123))) (node (node (node (lf 11074183301) (lf 8456405003) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 1008905279020630068) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106603545) (lf 1035953267077333092) (lf 48934106603545) (lf 48934106603545)) (node (lf 3449251) (lf 7969903251635556663322) (lf 3449251) (lf 3449251))) (node (node (lf 1319057) (lf 900803493995544600) (lf 1319057) (lf 1319057)) (node (lf 1466419) (lf 9150566945342316298294) (lf 1466419) (lf 1466419)) (node (lf 15034212570) (lf 16845586458) (lf 15034212570) (lf 15034212570)) (node (lf 3391797) (lf 130854635290686) (lf 3391797) (lf 3391797))) (node (node (lf 88520954912905) (lf 864791188308672540) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581121) (lf 1008911876090396736) (lf 1581121) (lf 1581121)) (node (lf 13355938164155175485482) (lf 1103492972534120516) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3539321)) (node (node (lf 12013838499) (lf 1080989262411497500) (lf 12013838499) (lf 12013838499)) (node (lf 12175328519692063694858) (lf 117656200593492) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1859763) (lf 6493974571253223391252) (lf 1859763) (lf 1859763)) (lf 963869282075574283))) (node (node (node (lf 10268844169) (lf 1080992560946429959) (lf 10268844169) (lf 10268844169)) (node (lf 8707709976289488486564) (lf 9150593965840568942644) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526426767385) (lf 1130491476527284232) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260687) (lf 7969876233336327274528) (lf 3260687) (lf 3260687))) (node (node (lf 1220629) (lf 83571340115992) (lf 1220629) (lf 1220629)) (node (lf 103915996995733) (lf 981890277923356730) (lf 103915996995733) (lf 103915996995733)) (node (lf 7181492323) (lf 16845668388) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 8191327257303536304202) (lf 3350935) (lf 3350935))) (node (node (lf 10403070090) (lf 126450682773532) (lf 10403070090) (lf 10403070090)) (node (lf 5033730115) (lf 1035933475868033088) (lf 5033730115) (lf 5033730115)) (node (lf 16175177901) (lf 91268592222216) (lf 16175177901) (lf 16175177901)) (lf 94567328481308)) (node (node (lf 12148121765) (lf 864785690750566444) (lf 12148121765) (lf 12148121765)) (node (lf 7449862223) (lf 125352782102612) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 7453340371076686266388) (lf 7986667575) (lf 7986667575)) (lf 1008906381418037302)))) (node (node (node (node (lf 1204357) (lf 136348770959418) (lf 1204357) (lf 1204357)) (node (lf 15503646887) (lf 9150638997438796218412) (lf 15503646887) (lf 15503646887)) (node (lf 14698569923) (lf 8855473100950141190230) (lf 14698569923) (lf 14698569923)) (node (lf 2105589) (lf 118757322850326) (lf 2105589) (lf 2105589))) (node (node (lf 11610988677) (lf 9150359763266782461976) (lf 11610988677) (lf 11610988677)) (node (lf 11745452199) (lf 100064014319670) (lf 11745452199) (lf 11745452199)) (node (lf 6107586635) (lf 1130500272888872972) (lf 6107586635) (lf 6107586635)) (node (lf 3522845) (lf 118758396592166) (lf 3522845) (lf 3522845))) (node (node (lf 84023517546408279781031942) (lf 8855473066865280729112) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107989974220161174) (lf 8456405050) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1099008066820014244) (lf 1103489672254357546) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3342687)) (node (node (lf 4228112407) (lf 1080973869248479260) (lf 4228112407) (lf 4228112407)) (node (lf 1026930679425286276) (lf 8486484168583169130568) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131957436268774) (lf 7453178237092054122508) (lf 131957436268774) (lf 131957436268774)) (lf 126453166161948))) (node (node (node (lf 2483134469) (lf 119856096297044) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267570048622602) (lf 8265006135112823734324) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 122610110881943) (lf 8855464099248444571744) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248952513) (lf 7969759136447480545306) (lf 17248952513) (lf 17248952513))) (node (node (lf 3288473613) (lf 900803493190123544) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 8486403093894271664182) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332690034767) (lf 1130496975025029142) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309867) (lf 7969903260431649685546) (lf 3309867) (lf 3309867))) (node (node (lf 48929945346057) (lf 900818886352863260) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356244535) (lf 1117024657037197370) (lf 35738356244535) (lf 35738356244535)) (node (lf 8121016393) (lf 16443441240) (lf 8121016393) (lf 8121016393)) (lf 3482023)) (node (node (lf 123708011454609) (lf 1026940568519524380) (lf 123708011454609) (lf 123708011454609)) (node (lf 14564270277) (lf 1035937873914544200) (lf 14564270277) (lf 14564270277)) (node (lf 2023669) (lf 7453340366678639755276) (lf 2023669) (lf 2023669)) (lf 94567328809004))) (node (node (node (lf 73735) (lf 1053962168901124186) (lf 73735) (lf 73735)) (node (lf 1351106279510458380) (lf 1080962874132299828) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 66526426882121) (lf 9150666049822886068324) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178761) (lf 91270202834976) (lf 3178761) (lf 3178761))) (node (node (lf 1812111379) (lf 8486403077401597247512) (lf 1812111379) (lf 1812111379)) (node (lf 3691405347) (lf 1008906380545622070) (lf 3691405347) (lf 3691405347)) (node (lf 6510338081) (lf 1130514567479771162) (lf 6510338081) (lf 6510338081)) (node (lf 3359031) (lf 130855440597066) (lf 3359031) (lf 3359031))) (node (node (lf 720660063086346376) (lf 1026920777309929500) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 175926222913568) (lf 1080969471202066496) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407411765419) (lf 1130525565817438282) (lf 131407411765419) (lf 131407411765419)) (lf 3359103)) (node (node (lf 15235113123) (lf 1080990361923141660) (lf 15235113123) (lf 15235113123)) (node (lf 15772377291) (lf 1117012562409111636) (lf 15772377291) (lf 15772377291)) (node (lf 2007269) (lf 7969714097152671875092) (lf 2007269) (lf 2007269)) (lf 1026919677798285323))) (node (node (node (lf 106507) (lf 136348771008632) (lf 106507) (lf 106507)) (node (lf 8707709976289488437388) (lf 9150611980239078457396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 136903762043081) (lf 1130496974085505032) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227925) (lf 7453232293481722200100) (lf 3227925) (lf 3227925))) (node (node (lf 46732801187861) (lf 8486466127796380549144) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098981675319574676) (lf 1080969471201902650) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15369789635) (lf 1130525563267301412) (lf 15369789635) (lf 15369789635)) (lf 3473729)) (node (node (lf 18143888236557) (lf 105558753935388) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 1116998269160849472) (lf 14161584323) (lf 14161584323)) (node (lf 1957999) (lf 104462731952136) (lf 1957999) (lf 1957999)) (lf 100059182235659)) (node (node (lf 15369412773) (lf 8855301941074556616748) (lf 15369412773) (lf 15369412773)) (node (lf 1974497) (lf 126452293746772) (lf 1974497) (lf 1974497)) (node (lf 16577781975) (lf 8781623037976501747732) (lf 16577781975) (lf 16577781975)) (lf 1080963973643681803)))) (node (node (node (node (lf 1335435) (lf 105562445086784) (lf 1335435) (lf 1335435)) (node (lf 11879637129) (lf 8043600170231632674868) (lf 11879637129) (lf 11879637129)) (node (lf 5973385285) (lf 1008926171754922074) (lf 5973385285) (lf 5973385285)) (node (lf 2007229) (lf 6493974574551758274586) (lf 2007229) (lf 2007229))) (node (node (lf 385035) (lf 7896017195049270280216) (lf 385035) (lf 385035)) (node (lf 16040452263) (lf 8043645207327418089526) (lf 16040452263) (lf 16040452263)) (node (lf 1126021967331868874) (lf 1103489670241091596) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3277089) (lf 7453340380972290916390) (lf 3277089) (lf 3277089))) (node (node (lf 118209782145171) (lf 9150666008041444212760) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576050203) (lf 1053962166686400570) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407143526567) (lf 1130534359763107882) (lf 131407143526567) (lf 131407143526567)) (lf 3539301)) (node (node (lf 35736342749209) (lf 119852807913500) (lf 35736342749209) (lf 35736342749209)) (node (lf 15503909059) (lf 8486511190180933402696) (lf 15503909059) (lf 15503909059)) (node (lf 131957436235950) (lf 7010483400919983849484) (lf 131957436235950) (lf 131957436235950)) (lf 131948911755275))) (node (node (node (lf 4630814725) (lf 126450682986507) (lf 4630814725) (lf 4630814725)) (node (lf 783720904639398026) (lf 8043681235024925491252) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14967038103) (lf 8855473106447699329120) (lf 14967038103) (lf 14967038103)) (node (lf 3187075) (lf 104463939911706) (lf 3187075) (lf 3187075))) (node (node (lf 9731940489) (lf 1116976278525132824) (lf 9731940489) (lf 9731940489)) (node (lf 12953460909) (lf 1008906378532257846) (lf 12953460909) (lf 12953460909)) (node (lf 69825364451415) (lf 1130507970141470742) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440941) (lf 118759067680816) (lf 3440941) (lf 3440941))) (node (node (lf 48930482233353) (lf 1008905279020367900) (lf 48930482233353) (lf 48930482233353)) (node (lf 96111964126363120197550110) (lf 8043681241621995257920) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8121098313) (lf 16846274670) (lf 8121098313) (lf 8121098313)) (lf 3424627)) (node (node (lf 123158188531856) (lf 1026943867054456860) (lf 123158188531856) (lf 123158188531856)) (node (lf 14564270217) (lf 9150666034429723279432) (lf 14564270217) (lf 14564270217)) (node (lf 2056439) (lf 8191264172823892541452) (lf 2056439) (lf 2056439)) (lf 1053936880133685292))) (node (node (node (lf 9739988966106397196292) (lf 1026943867054456839) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292621) (lf 8412679166894570913844) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769429) (lf 9150666050922397696102) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 7969759139746015428640) (lf 3293449) (lf 3293449))) (node (node (lf 10403094675) (lf 963853888913047576) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 1026920779055136822) (lf 12148170899) (lf 12148170899)) (node (lf 123710025179297) (lf 1130500274231050272) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359035) (lf 7453367415764194721854) (lf 3359035) (lf 3359035))) (node (node (lf 972865490711117960) (lf 100064014286876) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115557105825) (lf 963875881829974080) (lf 106115557105825) (lf 106115557105825)) (node (lf 9224435015574619766954) (lf 7453115184498247565320) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3473791)) (node (node (lf 55528894341157) (lf 1117024657037197340) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663117) (lf 1053965465221333076) (lf 1663117) (lf 1663117)) (node (lf 8121147495) (lf 93468420816916) (lf 8121147495) (lf 8121147495)) (lf 100059450884103))) (node (node (node (lf 1155211) (lf 900803493189877784) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 1035926878798266420) (lf 4228259887) (lf 4228259887)) (node (lf 123709622395033) (lf 1130507969201946632) (lf 123709622395033) (lf 123709622395033)) (node (lf 3227927) (lf 7453340379872779288612) (lf 3227927) (lf 3227927))) (node (node (lf 810731505810817156) (lf 8265123213309972791320) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1499191) (lf 1008916274136809530) (lf 1499191) (lf 1499191)) (node (lf 15504007331) (lf 16443031590) (lf 15504007331) (lf 15504007331)) (lf 3195205)) (node (node (lf 1946378253) (lf 1035933474257109020) (lf 1946378253) (lf 1946378253)) (node (lf 1859779) (lf 1026930672914825288) (lf 1859779) (lf 1859779)) (node (lf 62129856897103) (lf 7453340364479616499720) (lf 62129856897103) (lf 62129856897103)) (lf 105557411463179)) (node (node (lf 8412526040113556504708) (lf 8265042159511796252716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15101141137) (lf 1117024657037197396) (lf 15101141137) (lf 15101141137)) (node (lf 2039929) (lf 7453205264187376533526) (lf 2039929) (lf 2039929)) (lf 105562444922938))))) (node (node (node (node (node (lf 286727) (lf 119856096297018) (lf 286727) (lf 286727)) (node (lf 10847144912193109417990) (lf 1008900880974118956) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5704933443) (lf 981902374967394390) (lf 5704933443) (lf 5704933443)) (node (lf 136905708437720) (lf 7453232285785140805654) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 24740152582149) (lf 1035911484024258584) (lf 24740152582149) (lf 24740152582149)) (node (lf 4228243495) (lf 981884780365168694) (lf 4228243495) (lf 4228243495)) (node (lf 1117015867454570648) (lf 1130525561388253192) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3162395) (lf 93469628776486) (lf 3162395) (lf 3162395))) (node (node (lf 98966248267908) (lf 8634085116382599184408) (lf 98966248267908) (lf 98966248267908)) (node (lf 11437512780695877238806) (lf 109959619084346) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6778806309) (lf 1130522264866586662) (lf 6778806309) (lf 6778806309)) (lf 3391829)) (node (node (lf 10477894764999764770828) (lf 109956800512028) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11953868501719538221060) (lf 109959619182664) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 69826438291535) (lf 81373255860236) (lf 69826438291535) (lf 69826438291535)) (lf 117653515763723))) (node (node (node (lf 873787397950750852) (lf 1080969471201902599) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11141415048) (lf 981883680853540916) (lf 11141415048) (lf 11141415048)) (node (lf 1761367) (lf 8855491117547673960538) (lf 1761367) (lf 1761367)) (node (lf 1720444884563640382) (lf 7453223280784909303834) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1187979) (lf 9150395792063801491480) (lf 1187979) (lf 1187979)) (node (lf 35737416605713) (lf 8855301946572114755638) (lf 35737416605713) (lf 35737416605713)) (node (lf 745557) (lf 16845537300) (lf 745557) (lf 745557)) (node (lf 3260711) (lf 111062083518506) (lf 3260711) (lf 3260711))) (node (node (lf 117659959222418) (lf 1008900880973791260) (lf 117659959222418) (lf 117659959222418)) (node (lf 1414162721943142426) (lf 123153758814266) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16577781927) (lf 1130522265537675312) (lf 16577781927) (lf 16577781927)) (lf 3441003)) (node (node (lf 53330676293657) (lf 131948912214044) (lf 53330676293657) (lf 53330676293657)) (node (lf 15436792002) (lf 8634103157169387765832) (lf 15436792002) (lf 15436792002)) (node (lf 16175194289) (lf 7453232280287582666764) (lf 16175194289) (lf 16175194289)) (lf 8455946251))) (node (node (node (lf 10000375941) (lf 136347495596039) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 9150485879449511854132) (lf 1417261) (lf 1417261)) (node (lf 53332287348821) (lf 1117015861346893920) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260675) (lf 8191210137324945391642) (lf 3260675) (lf 3260675))) (node (node (lf 11879456905) (lf 8633941001194523066392) (lf 11879456905) (lf 11879456905)) (node (lf 16174817457) (lf 100064014532662) (lf 16174817457) (lf 16174817457)) (node (lf 123710025195735) (lf 1130491477735243802) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260721) (lf 107764890763326) (lf 3260721) (lf 3260721))) (node (node (lf 88520954929289) (lf 1116991671687872540) (lf 88520954929289) (lf 88520954929289)) (node (lf 12886466734) (lf 900825487046672448) (lf 12886466734) (lf 12886466734)) (node (lf 1630363545429098538) (lf 1130525565012131902) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3424633)) (node (node (lf 2886000675) (lf 123153758814236) (lf 2886000675) (lf 2886000675)) (node (lf 58829979607107) (lf 1035945568885194836) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056403) (lf 7010456383720266088468) (lf 2056403) (lf 2056403)) (lf 98959939239947))) (node (node (node (lf 9731907717) (lf 1080989262411497479) (lf 9731907717) (lf 9731907717)) (node (lf 103915728511117) (lf 8412724202890844700724) (lf 103915728511117) (lf 103915728511117)) (node (lf 66526963769417) (lf 1117024657439916144) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162383) (lf 7453340377673756033056) (lf 3162383) (lf 3162383))) (node (node (lf 14161207443) (lf 1053925882802634776) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856916) (lf 900825483422728250) (lf 169328347856916) (lf 169328347856916)) (node (lf 1153045214564909216) (lf 1130534359092019232) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3211583) (lf 8191327250706466537534) (lf 3211583) (lf 3211583))) (node (node (lf 85232590831888008332066826) (lf 119852807700508) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1153027620231053472) (lf 1008911878103760960) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15906726061) (lf 7453178234893030866952) (lf 15906726061) (lf 15906726061)) (lf 83572212318232)) (node (node (lf 12148056227) (lf 819749695819005996) (lf 12148056227) (lf 12148056227)) (node (lf 129755929673868) (lf 1053967664244621396) (lf 129755929673868) (lf 129755929673868)) (node (lf 8523800631) (lf 118757188632596) (lf 8523800631) (lf 8523800631)) (lf 100064886947894)))) (node (node (node (node (lf 548899) (lf 128652189450298) (lf 548899) (lf 548899)) (node (lf 15503515811) (lf 981879285223211052) (lf 15503515811) (lf 15503515811)) (node (lf 14698602707) (lf 8855464093750886432854) (lf 14698602707) (lf 14698602707)) (node (lf 2105595) (lf 7969786155846221561878) (lf 2105595) (lf 2105595))) (node (node (lf 9887652997286160605194) (lf 83571339657240) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11879702695) (lf 1053942375476838454) (lf 11879702695) (lf 11879702695)) (node (lf 1794139) (lf 1130493675819008012) (lf 1794139) (lf 1794139)) (node (lf 3293467) (lf 104464745218086) (lf 3293467) (lf 3293467))) (node (node (lf 84022336846697872777953286) (lf 8855464059666025971736) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322647) (lf 126450682986554) (lf 135802505322647) (lf 135802505322647)) (node (lf 1099008066820260004) (lf 16443064362) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244383)) (node (node (lf 2080595991) (lf 1026930672914726940) (lf 2080595991) (lf 2080595991)) (node (lf 15369576645) (lf 9150548940839411433544) (lf 15369576645) (lf 15369576645)) (node (lf 132507192090799) (lf 7453160222693544607756) (lf 132507192090799) (lf 132507192090799)) (lf 125351036682251))) (node (node (node (lf 2483101701) (lf 105562445430848) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 7379562419573154644020) (lf 58827831877675) (lf 58827831877675)) (node (lf 12618104422856315822102) (lf 1117012562812010586) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 17249018081) (lf 93468823470106) (lf 17249018081) (lf 17249018081))) (node (node (lf 1187857) (lf 8412535036313332006936) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795126800) (lf 8043681236124437119030) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 696349) (lf 1130488178931875862) (lf 696349) (lf 696349)) (node (lf 3195179) (lf 7453340383171314171946) (lf 3195179) (lf 3195179))) (node (node (lf 48929945346069) (lf 819754091852234780) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058221) (lf 126452293746746) (lf 12685058221) (lf 12685058221)) (node (lf 6913040457) (lf 16443277380) (lf 6913040457) (lf 6913040457)) (lf 3285391)) (node (node (lf 106113677861009) (lf 1080981565829988380) (lf 106113677861009) (lf 106113677861009)) (node (lf 4899512329) (lf 8634112164368642523208) (lf 4899512329) (lf 4899512329)) (node (lf 811091) (lf 111060070252556) (lf 811091) (lf 811091)) (lf 94561892663307))) (node (node (node (lf 13221666949) (lf 9329164372) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 1026919677798547508) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287348809) (lf 8855491123045232099428) (lf 53332287348809) (lf 53332287348809)) (node (lf 3514795) (lf 8781623041275036631066) (lf 3514795) (lf 3514795))) (node (node (lf 1450129) (lf 7896107267041817853976) (lf 1450129) (lf 1450129)) (node (lf 3691421747) (lf 981884782781349942) (lf 3691421747) (lf 3691421747)) (node (lf 15034212566) (lf 1130507970409906202) (lf 15034212566) (lf 15034212566)) (node (lf 3424565) (lf 111063828348996) (lf 3424565) (lf 3424565))) (node (node (lf 119307817394325) (lf 900819985864507420) (lf 119307817394325) (lf 119307817394325)) (node (lf 35738356162593) (lf 1026926274868314176) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407546245347) (lf 1103512763743715396) (lf 131407546245347) (lf 131407546245347)) (lf 3187075)) (node (node (lf 15235063971) (lf 1117018059967332380) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 1008926169741606996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 87970862596116) (lf 1728691) (lf 1728691)) (lf 981883680853491723))) (node (node (node (lf 13490069641) (lf 1117021359777448042) (lf 13490069641) (lf 13490069641)) (node (lf 8707655931444491223180) (lf 1008905281033994292) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709622509769) (lf 1103472077786349576) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293455) (lf 7969903254934091546656) (lf 3293455) (lf 3293455))) (node (node (lf 29139004497941) (lf 8043744270026546003992) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 1026926274868150330) (lf 99517816152213) (lf 99517816152213)) (node (lf 6913024067) (lf 1130507971080994852) (lf 6913024067) (lf 6913024067)) (node (lf 3375425) (lf 8781623067663315697738) (lf 3375425) (lf 3375425))) (node (node (lf 14631002250) (lf 136347495383068) (lf 14631002250) (lf 14631002250)) (node (lf 5570650179) (lf 9150639008433912496192) (lf 5570650179) (lf 5570650179)) (node (lf 1941733) (lf 7453232278088559411208) (lf 1941733) (lf 1941733)) (lf 98959536390151)) (node (node (lf 11611185285) (lf 981879282807029804) (lf 11611185285) (lf 11611185285)) (node (lf 1843401) (lf 1053968763756265556) (lf 1843401) (lf 1843401)) (node (lf 16712130791) (lf 7969849205141493235732) (lf 16712130791) (lf 16712130791)) (lf 1026920777309929479)))) (node (node (node (node (lf 1335429) (lf 8456192011) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652258) (lf 9150666019036560490540) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14698569875) (lf 1035945570495938646) (lf 14698569875) (lf 14698569875)) (node (lf 2105581) (lf 7453340372176197894166) (lf 2105581) (lf 2105581))) (node (node (lf 774698310208405636) (lf 810731499703140376) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819226795) (lf 7379562420672666271798) (lf 12819226795) (lf 12819226795)) (node (lf 6107521051) (lf 16442818572) (lf 6107521051) (lf 6107521051)) (node (lf 3178785) (lf 122056931524646) (lf 3178785) (lf 3178785))) (node (node (lf 100615582834835) (lf 9150620972045170425880) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107986125593821334) (lf 1026938369496236090) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1892455) (lf 1130514568553513002) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 6375596055) (lf 1117002666804314140) (lf 6375596055) (lf 6375596055)) (node (lf 14430052547) (lf 8855419050058031251528) (lf 14430052547) (lf 14430052547)) (node (lf 1080995317913796782) (lf 7969687071156861091852) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 128649974218763))) (node (node (node (lf 4630618117) (lf 123154631229524) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 8412580087702768582708) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16577667287) (lf 9150612004428334268512) (lf 16577667287) (lf 16577667287)) (node (lf 17248821441) (lf 8781415875692177211418) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214731785) (lf 83568521330712) (lf 2214731785) (lf 2214731785)) (node (lf 12953460911) (lf 9150485880549023481910) (lf 12953460911) (lf 12953460911)) (node (lf 69825498701915) (lf 1130500273559961622) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326251) (lf 8191264189316566958122) (lf 3326251) (lf 3326251))) (node (node (lf 18143619751945) (lf 98961684070428) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823350956091) (lf 136347898544186) (lf 69823350956091) (lf 69823350956091)) (node (lf 8121098341) (lf 16846094424) (lf 8121098341) (lf 8121098341)) (lf 3539313)) (node (node (lf 105563922038928) (lf 1053962166686400540) (lf 105563922038928) (lf 105563922038928)) (node (lf 13490495625) (lf 8855491107652069310536) (lf 13490495625) (lf 13490495625)) (node (lf 2007267) (lf 7969849200743446724620) (lf 2007267) (lf 2007267)) (lf 981879286095626284))) (node (node (node (lf 188423) (lf 1080983766665396314) (lf 188423) (lf 188423)) (node (lf 1351104630041640972) (lf 1116991671688134708) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48934106505241) (lf 1080989263351119972) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211529) (lf 7453232291282698944544) (lf 3211529) (lf 3211529))) (node (node (lf 5570207763) (lf 8855337958876459368472) (lf 5570207763) (lf 5570207763)) (node (lf 3691405331) (lf 8634103147273783115830) (lf 3691405331) (lf 3691405331)) (node (lf 53332690018337) (lf 1130525562596212762) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408183) (lf 122060286967896) (lf 3408183) (lf 3408183))) (node (node (lf 972865490711134356) (lf 1035927976698888220) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 106115691421873) (lf 1116998268757901376) (lf 106115691421873) (lf 106115691421873)) (node (lf 9224444023324234498250) (lf 1130534361910591562) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3383707)) (node (node (lf 8338730055520019054755) (lf 1117019159478976540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1053962173196812426) (lf 119855223881812) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007221) (lf 7969732111551181389844) (lf 2007221) (lf 2007221)) (lf 1080962874132037643))) (node (node (node (lf 221195) (lf 810731499300290584) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 1026919679543509044) (lf 1433647) (lf 1433647)) (node (lf 119311441666201) (lf 1130500272620437512) (lf 119311441666201) (lf 119311441666201)) (node (lf 3277077) (lf 7969786163542802956324) (lf 3277077) (lf 3277077))) (node (node (lf 83418980732527781374738436) (lf 8855401009271242670104) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098977826827436180) (lf 1116998268757737530) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15369789603) (lf 1130534359360454692) (lf 15369789603) (lf 15369789603)) (lf 3522881)) (node (node (lf 2214830107) (lf 981890277923356700) (lf 2214830107) (lf 2214830107)) (node (lf 15235326147) (lf 963880277192114248) (lf 15235326147) (lf 15235326147)) (node (lf 62129856929895) (lf 111059801817096) (lf 62129856929895) (lf 62129856929895)) (lf 100064886702108)) (node (node (lf 15369281669) (lf 9150449846254446313516) (lf 15369281669) (lf 15369281669)) (node (lf 1843345) (lf 1080992560946430036) (lf 1843345) (lf 1843345)) (node (lf 16577781943) (lf 7453178242589612261398) (lf 16577781943) (lf 16577781943)) (lf 1080963975456096310)))) (node (node (node (node (lf 1597579) (lf 981890281211904064) (lf 1597579) (lf 1597579)) (node (lf 11879620745) (lf 8264961099116549947444) (lf 11879620745) (lf 11879620745)) (node (lf 5973385237) (lf 1026940570264436826) (lf 5973385237) (lf 5973385237)) (node (lf 1941693) (lf 87971265249306) (lf 1941693) (lf 1941693))) (node (node (lf 647179) (lf 8043591147639215128600) (lf 647179) (lf 647179)) (node (lf 16040583343) (lf 8265006136212335362102) (lf 16040583343) (lf 16040583343)) (node (lf 1126021967331868826) (lf 1130514566540247052) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227941) (lf 7969903258232626429990) (lf 3227941) (lf 3227941))) (node (node (lf 100065759912082) (lf 1080947481909264408) (lf 100065759912082) (lf 100065759912082)) (node (lf 32439015923739) (lf 1080983764853276730) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007335) (lf 16443113520) (lf 15504007335) (lf 15504007335)) (lf 3228009)) (node (node (lf 35736342732825) (lf 123151745450012) (lf 35736342732825) (lf 35736342732825)) (node (lf 14362935490) (lf 8855446071655795523656) (lf 14362935490) (lf 14362935490)) (node (lf 131407344877742) (lf 7453205258689818394636) (lf 131407344877742) (lf 131407344877742)) (lf 131950724382748))) (node (node (node (lf 9463472261) (lf 128649974677515) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 8265042163909842763828) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135804653068439) (lf 1035951068054077536) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195139) (lf 111061009776666) (lf 3195139) (lf 3195139))) (node (node (lf 10805715085) (lf 83571339903000) (lf 10805715085) (lf 10805715085)) (node (lf 11879686289) (lf 1026920777310175286) (lf 11879686289) (lf 11879686289)) (node (lf 69825364451407) (lf 1130514567211335702) (lf 69825364451407) (lf 69825364451407)) (node (lf 3457325) (lf 7453340386469849055280) (lf 3457325) (lf 3457325))) (node (node (lf 10330573015638421438472) (lf 1026919677798285340) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 96114251522628260181950494) (lf 8265042170506912530496) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1621357445350457416) (lf 1103489673596534846) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3539315)) (node (node (lf 1008911880453030032) (lf 1035951066443415580) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13490495625) (lf 1080973870188331080) (lf 13490495625) (lf 13490495625)) (node (lf 2023651) (lf 8781559983183671934988) (lf 2023651) (lf 2023651)) (lf 1080958476085460999))) (node (node (node (lf 79791760533807327459983364) (lf 1026943867054456843) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460059301) (lf 8855401024664405458996) (lf 103915460059301) (lf 103915460059301)) (node (lf 53332287332377) (lf 1080990362862747750) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178765) (lf 7453277327278972731424) (lf 3178765) (lf 3178765))) (node (node (lf 12013707411) (lf 981868287690965016) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 1035927978309894198) (lf 12282388643) (lf 12282388643)) (node (lf 15101321377) (lf 16442982432) (lf 15101321377) (lf 15101321377)) (node (lf 3391803) (lf 7969876249829001691198) (lf 3391803) (lf 3391803))) (node (node (lf 1269787) (lf 105557411708956) (lf 1269787) (lf 1269787)) (node (lf 869299194305052832) (lf 981890280339488832) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9224444022773874507946) (lf 81372987424776) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3506559)) (node (node (lf 55528894275589) (lf 136347898544156) (lf 55528894275589) (lf 55528894275589)) (node (lf 13624713357) (lf 1080987063388209236) (lf 13624713357) (lf 13624713357)) (node (lf 8121147479) (lf 7969759133148945661972) (lf 8121147479) (lf 8121147479)) (lf 100059450884107))) (node (node (node (lf 1269899) (lf 83568521084952) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 9150666023434607001652) (lf 7449485359) (lf 7449485359)) (node (lf 136904298930329) (lf 1103489669972656136) (lf 136904298930329) (lf 136904298930329)) (node (lf 3277079) (lf 7969849213937586257956) (lf 3277079) (lf 3277079))) (node (node (lf 83572884127876) (lf 8634058094784834912280) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638307581975) (lf 1026930672914726970) (lf 34638307581975) (lf 34638307581975)) (node (lf 15772442819) (lf 16845684774) (lf 15772442819) (lf 15772442819)) (lf 3162443)) (node (node (lf 18143888187405) (lf 1053947873035026460) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 1035937872303784008) (lf 14161633475) (lf 14161633475)) (node (lf 69826572574767) (lf 7969849198544423469064) (lf 69826572574767) (lf 69826572574767)) (lf 105562444922908)) (node (node (lf 1368103) (lf 8486403088396713525292) (lf 1368103) (lf 1368103)) (node (lf 16174882961) (lf 131949851967572) (lf 16174882961) (lf 16174882961)) (node (lf 8121147481) (lf 7969714098252183502870) (lf 8121147481) (lf 8121147481)) (lf 109960491499578))))))
set_option maxRecDepth 524288 in
private def p27745 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34ca65dc2e51ebe0c8a64cc7570db9301606681bf89c606fa3ddcf4b1a0919060c5818f198d18f63578fe3055d001e31e8cbb000e063c2e3cf9b1999001e3dd863d1f9e190414b80ab0b7a172418b8345069a3e1c6658d3d07d601ec690860d0c16171c6888543000e32647cd8ccd1e1634e424c8f3b017231ec01f8f371a6e110c2148c049e77071c7e5824704923ecc6764c8f8492323a66ac0411e75332e3dd8cfe999300b402e46418b9216f418b834a8c7b1eec66a87bb0c7a19043228d048cc31d44330486d9f260aba322c60b0c1a3d2a320cd3d0a3221b231ec17110da1eec69e863d0a32332231ecd3d0c7a150c43684970c22183c306860b185215ec2d48c268c7b05c47eb886d1a7a348413f87bb0c1a182c67c8ccb00b23d2c3e18fa91a2e346c1f581930932029433386690cd618f432086450d821c04352900504060bf41a2834d056215ec2bb8c28a00b182c3068f4b1a2e0fac7fd500381863eca436c1711a7a348413f87bb0c1a182c7a587c310da335467c8d1b1996345c1f68f9580f63ea402c87c31a36064c80180a51f2a19ac1a68645068a1a9417e82069f5302bc05d80b9016a336c63a8fa91925400e3e18d1b0932064c03d8059048e400c05280af017202d463a8fed1925400e03d80590cd219ac32086450e021a941028ffb801e0f2266ac60b01020a5c120824503ca088a436c7c302e234f4690827f0f7621b466a8543200233247fd8d08a00301e402c81c71fd23ffe11986a31ffb1d443574ffb9a7a1eec690886d19aa150c306860b0b8a16f424c8ff98a52308266ac0790f86182c3068f4b02e233546828d550326071c1f68fcb015e02ec05c80b519c6320c7d48c9e9feb00fc7d3486d8b4621b27edcfdb0d4921b63e1817104fe3fd41f585430b161cb432286a510da34247fbc0591fd121b6308860f0b521834305886d184e3fa424c8cc89feb092c12482470c1618347a58c9f19e601247f9c07d1fe3030c04b4fef814a022c333874f0cbd3fb603e803f012d3fae3508fe88c97192c1574fe9838e08127e7c6130c1e17242de831706d20d127dfc60d0c160fac7c1cf4b1a4905c603f81708f87183421e84d08f7734f47f48fcf1f7e0a6c7c1834b042a348464c824b0f761ef606680ac8f77182c3e187bd0b021eea7c1c29b0c26183c7c1400780f2092c05a80069fd33f3c7df8fa51a213f9e7a58cd49fcb0174000810e9fc71d443614fe1810602b27efc7410cf93f7633e8fdb8e8219aa364c07d0159192e32586c89fb33f6466b8197195d3f660c781931985001e13f860d0c160aac7ca86c1000e015c31e8cb50d5a3d2c1198543197d3f5e03b807919953f3e14d807d1f9e02b27c6c07d1f193f563a786789f6b015c7da4fd380ba3e3e0528f8f0ca93f46397868c9f9f184c30780bf1f053f3614882bd068d3f2e13d8059014a3e54335834d0c8a0d1435282fd04053f2617e83449f8f063c0874fc585360c5a7e1c74f0d413f063a886889f7f184c308860b04e209d40408297039609127dec7510cd13eee1488359068d3ee634b81aa9f0b184c3078f849f6f182c3cc822f0ef53ed606c80a50cce19a4335863d0c82191434b86890cfa06ac0b384b302213ece02480969f63036c08f4faf8cfe1cbc3534fad821e017433c874f0ca93eae3a886729f5300fc0a38fa7877601ca7d2c60b1f3b02047ce4fa38c961aa27c4c60d0c163e227d0c7590e4b1d4c3924f9f8d520294325866e82e318340b84f9d852e09027cdc60d02df01fc0b74f9980fe05c27cbc1c7040505c607181709f2b0aac7c9c0a51f231b047c7c74f0ccd3e3602380969f17183430583e91f133d2c6ab4f8781520d2a7c2c0a9018e3e0e1b483469f0301fc0b84f7f853e0d1a36dc6110c1e182c1a082c70b3e16a2328c6510db53d7e7af86dc9efb3d94329c6530ea93dee036815a9ef3046c18b4f778bb618a27adcf5b0db93dd61688f738c020b9c7b8c7450d9b1d4c3664f6f8bae3dba384c7090ca7194c3a186009edf0b6417a4f6d8ba618b43024f6b8bb618027b4c1cd004d3d9e32986ee9ecb179c3144f6386a60c1436ac6ef0d9f1d5c36a464d8d9e0d4c32686f29ec31d547afc7570d953d7616782e68e7b043418246858e7a16ca327c64f0d093d6e3ab87428c07174c3014f598c9a1b641824f578eae1c227aac7490d9d3d4e01080230a053d4614b823c9e9f179c19c830284bf072c12f823c9e9b10cc2644f4b81060de41eb4f498bae0cac17946098c5e18227a3c2af1e8b1a847a1c74f0d813d0621e84c89e7f0cb43104f3d874217d41cf4f3b818a053403941cf8e5e19fa0e6c1cd039e174279cc5f507413cde06681531e6b0f040394f33818a051c0db441981c21062798c5bf0b96110a797c6310c113cb62f786069e5703140a381b89e53053c2464f2782823c9606d80fe9e4711ec3044f218ba6182278fc4df08012cce3058b329e3b0d7478dc0cb05953c66149859c9e2f13943104c87990612646434f158bae07d428a4f13836e06e4788c6370c413c3e1d98f0d86e20e82785c4df09993c261dd83a0877f03241df80729e0f0eec1cf4f0587761002781c1d104791c663a987189e030ff40564eff8c4e3bf63a18efb8eae1d5277cc5df08b2180277bc5e10c013bd630085ad05c93bce169833506413bc60e88295042d) (q (ReplayFast.packedGroup 6 0x203c55290d121621f0c21986790cfe3c2c1fa83f70e9e1cbc6738cc1166202b434b86b3051e06b411a82a91a552a96305880f066617242de8aa521a6416c68587c305fe0c6c5474aa58666184c30685c90b7a183c30587c306362a945798f0b06c9435e1a78af2a1a70a4c85f50c7996e0a0c0c890b900ee015430680a50cd61d0433e84970f8632fc26880d9084e10cc08881351aa542c630684d1084e015482d843301b2044409a8d58a1270154858505b8f863312693c19100ee431a683c055000a018265bc60d0c163d2c0c890b90c1a433c8498cb707d642943e180812052429c7858ccb05fe338c8358d25051a42fa65bd0930516064485c807700aa1834052866b0e8219f465b90490f8632d426880d9084e10cc08881351a3132de849828b00ee064402a80a50cd61d0433e90b90c1a32cc24b87c321a632fa659c0550c1a1f0c65984d101b2109c2198111026a341a089c05520b6349c65b81350225435614580770322183467c87c321a632d2849d0b9219e0ccc30685c90b7a182c68e8d57010240a468590d5078a1f0c18d8cc51e162a9406c82ff19ce2a3c0b19092a1ab347404090291a160ccc845819100ee18343e18cc521a7134406c82ff084e331a822c66b0e821a94333874f0caa347404090291a160ccc84580550c16411414681c320da0914101812900420bf417f811f1989433e86790d1853a419a867c60d09a2064481190cb0f8610cc8648cf91a3232d409a90cd85fe1972865c27d050e33ea864c2992165408e30582932045431e06c82ff198d413e146904ea18b08dc0058164a1870bf41a550c1810642fe06780aca10b00ac0464cf380aa182c0409029048a341401281c103960a2467980a5005e199c7cf874f0a2e421285cc60d0c163d2c85c50bd9e761ac285bc60b216e166a85dc30d045142e624984971aa93d161588f451f2d325605c80b1192942ce30986110c1602041208245015a072c85950b7810642d61fc80aca167030c13a50b18a2e3e7a6a5ccc51a96036418e816aa15f32f465f90ada12e0f3a855cf4b1a860f362a183cca0cb188c83250a99ab612647c450a7998a0fac65f4fdb9fb60a0c14290671a953f6e8248d1320ce3f6a852cfcb07d63472851c60d0c16351c7a584991a8542867e584991a35427e02a8131022142760b2909b895205aa1e7c543079d3f6e1418fdaa133150c84a50678c16419a84bc283063a0034007816b078e08da84ac4971639424e0989034a123199c05249ed869e0c744f6508fa0d209f46894cef814a21b4333874f0d823eb4689824919dd3e460528f9105614236306860b07d23d2c6a1508ba1160a241458d00a117342c1438d4aa1133d2c6aa5087869e2d7a842c65520f1420e29483a4a1031834311831d09262c8283fc54316393e7e7cf8204a0bf183430583eb20bd417682e80a4a0fb150c689507b8aea001a83cc3a10752018239dc7530e7616ca831c60d20c60cd419c8b20a0ef183454e8b5f06762bb2836c05520d941d618e833ca0e73cec362507186e20e7a837c05500c941b6017805ca0d704c405b827b0cb9411668e904519ed3f4e02a8fd2a0d30a0c13c8d22a0cf14942cf50658a8635527f2c05500620ebc02f47bb8c1a182c3dd4fdb851634727d6c34f0561197602a865d0e261aa4101800b00063eb232ec0550cba1a047f24f8b87da3e2a103cfdb040d418e3069061959e0cdc543505f9e96338a82ec66d0dd71cbc375505b9a460bfc65b505985220d2a82bc0d9031e01e418e82ff02ca410482acfdf0d15414e5528af2a0a31c4c35a504583964112827c07d0c160974120504d8e261a3a825c669014941260409028a08f40ac1aa50458c16020412d82429983339466050258b8a16f43059024a0873cec331504181b2043a81fc31d046140f61488346a07701e41185039866e0d42814c60b205140de3ac86df8ea61b7a81ac055016e062c0d4810f1fbe1a6a819c72f0d6540c6044902f8d6a1c4c332502d80fa03041328fb2a0571d1c379502983a20a5412248e791ce03bc07989a491cf239c07a8888a04f1c4c3244ce599ca32c409e8c6899cb04d40998c6c9983330467281311909408e2d3859a8e8f1d243a3466f8cde029280ac70b0e2e1d7a383c7530e0d3ffe09582e696670b441734aa5869a182c552902316653d0e3568f4305553d9e0e38b719ffe3e5a570d015068d2a963058aa5066a0cec5b84aa58c162b8419b8aa48dbb0d447b386dca04b166c294502386722a3a810c21906253dc67b882e4a03f0ac42d08594a03b179425c8628a0370b4417250199a860fac6a55017875e00c40305015853e0a44003501385a60cec1915011817e3e323aac7570eaa3dda7c2c6730ea2195a643c0c51f0931ae6438c6aa01f183478550098546001c14f834b20120a8c003829f0c2617242de860f062e0d1c1b48229044603140a3900d80863e9a805c27904f633e2804c2a3000e0a7c3058f7f0696085436d85968f770fa43dd5007817a3fb2802c0c5036d32ee1688cba8c831904657818919613ef60528fbd0d5d323e3a786ac849f093c6478c929f9f04c402e4fcb8c1a182c7a58d169f531d04352424f849e092c6754f938d363cee3a08658999301646644d378a863412665c60d0c160fac3dd4cc780ae02947ee8114800f18343058f4b000e) (ReplayFast.packedGroup 6 0x3e0c28b8005184630a42bb85a91859308e306860b0b0215ec64f8b1c800b01dc02a80a50cce1d3c32a8f89000a3c3c0308d5107520eb41d28c231ab10a866488113061a2a94309860d0c1e0a8468e90d51a0e188c42d80ad019a0d948438cda9f07020405286670e9e1b0430582071f3e0bf40e09063048633a612382aa99233394186807700aa33a483480a50cce1d3c32a8c911a02071c8498f0f202e3502648c07700aa029433487510d5e1a240898aa50c1a0c74590880702d6002c1188247049609246488055014a19ac3a086a50cce1d3c360860b1f2e424c19c901e99d30c3467490c91a2533a66728113061a2a9403b80550b9216f413e80a50cce1d3c36090c91f9633e467485a105620c4c8314ce980ee015405286690ea21c04552860b0b2a3fec8494ce5832206248668ce4992332448018ce882270c340898f83000d3f6e14b90b29f07044c186807700aa182c2ba829f21660d2c2cf8d0d05fa145c8338cfb21be0a046948193040d044e1868aa500ee015469181911fb634ac14580a50cd219ac3a887410d121abc380867d1f06044c82490ad1a19044e6918d2b03222a94307861119f6044c69490458c4616a4306860b185217142de9035985a15dc2948c249fb743441868d2303222a9403b80552196029433487510d121abc3808f832192425c6864f838c1a182c7c14c9f866e0ac2611c4270872349c662400580ee015405286690ea21c0455280050791044e30684d1087a109c21981128c8318343058c2d184e160461143cd9a4641fc695430d954a183430583cd051e0c348338d3d019e02b442d858310a90c361e6828f061a06443208fbb201e3392186c3cd051e4124552860d0c163f6c7dd834706960d3417e830d20ce34f481a80cf218202b403e88550a861e2c6718175193d40d666d8cb5019e04c406c80ad206a01f40ba8c929fb70f341479049154a01dc02a90671fb6029433587410cfa41f48329045214d41f669e80cf218241f405650458c1a4112853c60d1a3a344c31180cf10b602b283fc60d063a188c590507d9596350a832c28f20922a943068d0709a23464822c31d100e42fa68cc42700aa10f42198cb51a32036409a81109a0f18343058d1b1ab63d2c18e907f1aa933ce8558d3c99cb06440c98d46879b0f34665caa5204634f4148860d0c163d2c0678d33015a020442a85431a2132c669e82c70b35081e10380a48d2f0a047cb43cd8c1a182c34b83cd204643821e6c69700ee015430683cd1a8e43340c4902309a2422c21380a50cd61f0c3a08cbd0cfa43921e6c697019e2a9403b80550c1a182c0c99023211634f405286690ea21c047a58d43159602b414683cc95971834305808120fa215234bcaa50c1a17242de860b03221a5c65884d1099a408c2698f4b0f8610cc18d90a720c6339466582ff159e160c5654ce580b618348588d591e1619e46728ce70e9e439a658c60d0c16408c7c58d5b07d6422234bc19100ee015467990232116029433587410cfa32cc679819100ee0154552902321160294333874f0d2e183426684d309a2109c02d85c90b7a349c78584db0f860c6c6588cc120c606b2679c19100ee0154811908b014a19b439787110cd21d4438086670e9e1954552860d0c163d2c8228cf3063a2c748328b2099e7182c3068f4b032201dc85c8d071f960a3467950b99a36420e067904e9a0f06448118aa50b8a16f426284271a0e0ea48414d07954a01dc6835045832201dc02a80a50cd21d4438086af0d122a948228f89212f425c1e4507b8ea21c02827c081051a02b2683cd070791406606580ac991b10e409043cd879a344a262c62309892cc664d904f1a252a9685c8aa5166202bc05b80b90162433466e8c8d1a8b0a443644b31a172184c307907b1662351414d8347201e0da26a2cb3120f64124552860d0c16348c7a590d1211e40646a24b31a0f6183485c84cd00b60a3c8078b3106960c3426d80cf1982056c82d876702c61d92598d07b051e419c5988aa52032437283dd0d921b6438c83d50e78d2e06b2872c0d9213d438e86d860d217213442e485bd05220d2c21e8316a1b743642ba8aa50c1a182c86d90e19e96406286cd0b91a7a408c86c90df9a7a0a7c1a3860d0c26183c7858368a1b342e4552860d09a2133481184d3084e01dc02d860b1a02348c86c90cd1e961f0c8648f0b201633940c48d43197a344c6a283c501b2071c84f86790cfe1d3c39786970d6606ac0b18236a1bb3f6c6a250dba116351685c860d09a2109c552807700aa1f0c2198cbd1a8a03640c781351fbb02947ee8110a19b183486650d989b63512866cf0b19c119060af81890c823384186834a99b3183430583d781060f5a552d0b90c1a17242de860b06662a9405780b7017202c466e8d53063a323403e905b0c8a3c2c6718cd90f86434c18d8cb119ce431e17f8543151d416e14780ac991b18347858c8c99bb18347858cdc9aa718347858cdb209e323265bcd1d209e328a552c60d0c163d2c5524b31851e4302552ccb7063a064485c807700aa183426884cd084e134c55287c3086632fc6a980d9026a044433c867d0e9e1d0434b868b02ca2cc47858ce3035a05d41a78c9f1a4a01f414790be966332fc14190cd1a092a9685c8cb7218e183426684d309a20c74141819100ee016c30583eb078a))) (q (q (ReplayFast.packedGroup 6 0x854787424f8c2618441388d2b19ce093c4f642b18322183c309836520920ac47eb86111a1a347466d83eb01760d3c10d85a90b46209c677466d86e20e52150d049000a31dc86882a08ccf1344002866d09a20014333867709a2087482480050c1a182c6458c750a860c7484a4677a1a21342336c21d18f9199e10e8c828b2f3ef411b44d189a2171a1dfc045077d13466968d33000e125c33340a38c160c7405143c798ae14b462f43c58a86356a102c05904090a86002860b191631d46368543063a435a118c66d014905c6239846f00e5028e2a19052810f016482b4007a106021c6728007199d021e7eb82a12046171c2cb8d2d0b9216f418d80a30c1a182c18e80871a0a32fc6ab8059038e036417f8a95151e188c2c08d550412134435484270e261a0408a4087863a17242de831b014618343058677018e021c24b8b1d02e2150c17f8d0a810f0c74306860b0fba1f845438a8f078a12640b88543078e03646858d5b038e13442138d27022a19fc39786470d6600441188029010e091c04b8ca28cf3252c19c895e8cef00143058c7118d2431c6454597a046171c2e485bd05420c6c05180050c1a31d46898cf9196a347402c80d905fe165c2688427022a19fc39786a7043e33ac0e182028b2f183468d90a10c462b3a150cd112046171c2cb82a10cee3cca150cd112046171c3e18597018e183430582a11a8633848518d3d1596150c0568583136e05d464d42a18f86171c33c86a121020a82350c31d0c1a182c84c4679863a1f0c063860d19ce42a440380ad0b06259c0ba8ca28cef051c06385c90b7a0c4c08f801b0cd70adc05645a5857202b22cbc0050c1a182c63e8c8319160c742a18b1d0f8631aa2c1c0c705663fb2051c0a305060a0468040a38146344a262d0250b2d0f363978676800f065400387c3195d0c361a781a882e305c466242b1a0d2423c6864207857e02b2002c0050b8d05c62a18cb481470a1c67c40a1825a0172003c1950332330c0b88cd6800b001405780a10146325403e800702270a7c05640a39996028600280b9016e2a9405080a3022633741e68d2882272a940508207051e044c83e420781462a9400280b1014202bc30685c50b7a182c0898c9b1a7a01f41ee8d430a8630a405682b9184e15ec7fc4113814608b45528005014202dc306860b063a2c747a5811320fe150c6838f0b19c5044e3068005015e2a94051831d100e02dc05c80ad05720adc58f8aed0b4a1cdc37c86f706a9028e55280050172028405b860d0146325466e8d231a56343403e8d292052188c67d81130a323092089c0050172028c0508c9500fa343481485c50b7a14a2051caa5000a02c405080b71aa62cc40519049051e429c68d40a3800a02c405b8d53014232dc55280af0c1a17142de860b2172188c614885b015a0ae481a40a1800a02e455286130c1e408c69182b1204600140578c9500fa02b414e84c4800b0c34050800701420014186860b0aea0a7c1a3834b0b3e166c1a682fd0b42044c85b82150146437c10385830f7634222c1c0551e89081e69283e91a51044e14f8575219242dc68b83e921be346a050c005061a2a94309860d0c1e182c08980a11f16081c335831d163a2c842c18d5b1e160d94673834f15d919ae00280a10c1a182c87040a1a1a2044c00280a10146015402d860d0cd642346808d4709a24334785843d0866109c65e8cc101b2427c33c867f0e9e1cbc32a86a700ba3fa40188517184519ae552830d0ccf184c30784c505630d8415844c58b9216f418943cf836e139a158d06320ed044e002830d154a184c30685c90b7a183c30581131f16081c69e83eb214a020481482a11e160d9482f8f4b0f860c6c6a1834f20ed0a86306860b2111081e7df8d2a8227001418690c91a263f2c1f490cf1a3500161868005000e0014305829f0696167c10a860b000a0a7c1868113040e09e4150859b0b420d1c1a6857500ee015486f8d0903263e42150c113040e09e4002829f06960bf41a3834d00aa182c7cb86a10e9e1b0415885a10b35081e002829f20ce044c1868005053e3f6c305859f0a2e42dc68b834b05fa15d403b815f00aa33e486f900b040e3e547ec400582260c34552807700aa18343058ce5000a412484780a50cd21d4434486af0e020a841e78cf3211e339403b860d063a201c0b5800b01aa036411882470496092432284c5215e41fc3e18d06898b32b46518cf7009a3fc21e7c2a119ca01dc02a8113061a0014824908f014a19b439787110cd61d0433e8aa50c1a183c3088d1d1a260f3c2688d070c4616a42d18c2c879f347455284271a32131468342a1a1a200166728113154a01dc02a860d0c16324484580a50cce19a4335874f0ea21d0432a86c10d121c0435280050542340469e8f4b1a863fa41e7851706da308e7878d4085432a94845860d0c160c7458e8645054234dc68542a199ca01dc552831d02d60004068860d164201547cb8fe900ba0bf46118129023e352a002cce500ee0154648908b014a19a43a88701154a183430580051a023d2c6a182a11e1e35041b683c88543029433487510e02145c7fd8f9e800b339403b80551922422c052866b0e8219f41868aa50c1e18440028d0b19664114684400599ca01dc02a8c9121160294333874f0d82044c1868aa50c1a183c308860b0542) (ReplayFast.packedGroup 6 0x19a435887410d4a064402c8d611ba602e41a780a51fd23eb428b85a10afa37cc2ce80a90dd2047a0d4c27d1ade38ac72b80b903220c741a781a91f62376a0d4c13702e619f40d4470180f209f42e380031d26071c380812902821eec3a086b1046e0c7471f47bb8cb235dc6f287b781723322380c11f002a036c3828cd30e010f961f28f168e6f016435887410cb21a940308fe90752145c1d04701817e01f404b81b70e0215cc196826c8e0b02fc03e831d012e06e40db85730c6e0cb431085d70b6e32ac2ae88e714591c0605f807d012e06e40db857304d23c42374c015063a01e413e807d046e1abc3a880970d8633a22e3c5c71d751a860a3811e8b8f000c74985c71d4d1a362b9826c8b8f09f403c81c70b8e1a343508d951c46092c33fc2330d5e1d44361867e8d43071c13e8daf1cc602d412581750d411b061258dae8d6b034406d86870d531aa40ba81731b151aa66cf81791ba51a8603c831d046e1ad438986650d0e0004044467f84fa19fa346ce3f038e01e413e831d046e02f47f682470d191a3e73181731bc91a3635787510d8609f4731867f81760d3c15545c7838e01e413e80c5028e047c06880db0cfe1a346ca80b5049608cc35787510d86171a346c1c704fa1a1c6d781791bc91a2612582491b451a1e03c8191063a1a1c0b2467f818a3ccc7958fed0c6e0cb41b0467d80f21a7434c872f0ea21acc34490c48c833f8c35740a1a06208d2001c0031d92028471c8e8d1d46383403b8191063a036414381c705fe08dc35886af0d6a1d043a887130cfa1b9c347816b20ea0594094834d033e401472f40a1814219047538e1305fe071c03c805904fa19fc6ca824b16e119fe17f81c700f2016413e831d0d51190613e8e891c56381c6d3807903220c7406c80b5049608d435786b50ea21c4c361868f02ca05d40bc8e571bb603140a685c785560d340db40a181423a9c71f81c700f209f418e82370d621d04352805904fa13147cb416b8322016417f9040814300fc05e8e891c56381c03c831d0322171c05d8e571e6e3a7c050816b02523e9a050c31d017a09f4050416b81b2015c35886b50e821c4c33e868f022205ac2138429091e3a8426f84c88b8f3a2418e85c7025200fc05e807304fa3fb405082470d5e1d4436182ab069a0d3c72b83ef0375171e70380d903223a2418e8079017a09f42e380a10d6a1c4c347909a8b8f381c06c805703220c7403c81650d161d0433e84c52081000e0018ec88b8b3c4c19681b6897f12940d5411580b204541d386550a2e1d3c7f544bb8046041208ac05d00ca00c41d490711db9000e08a84bf1d1a3a246b78e2b1c0e01e418e819101b2000c84e40a180f201f411b8235038a091c7d98e74800702e402a831d00f209f4345868d0e821cbc32c86b3046e08d4001824701423f3c72b40a180aa40440508dda867f12f425d905d067d12fe08a84c5050e016425f8d671c7238cc6fb80b900f2071c0ca906b1f2e197471186a5025a1d046e486b12022091c11944bf850e016403b86c11d4d04562e38115097e3a347448d6f1c56369c13e8079063a02e412582350d6a1c4c3329084897f0bfc3208df6822b171c35085c70b8a01dc0c884bf1d1a3a246b78e071b4e09f418e805501b2092c11a86b10d5e1d043a8867d0dce410408a9075067e04a40988135097a0d3472b8e9f0cfe3a8225fc19100ee016414384bf1ae63a8c7068dab063a071c06c802b046e1ac43a086430cfa1a94008811504120dac2138517074d12fe143805900ee12fc360c31d038e1aa611b86b10e821a947cb44bf850e06442478e091ae241ac05c8e5b0cba04d475a84bf09ba3d3225fceb701720644143865d026a3ad48358e5b09c60a1c3548d27097e12d456a46a9897a12cc56a45c79d3a3afc7218eaf1afa36d413d8077038e02e4015824b0b8e08ca350ce2b1c7236547198059050e01d41258f668d0f199c11b467f89ba06ea33bc4cd099e103c2514667a0661a32320c077050e0bfc7068d651c12363c05c831d038e00ac12582370b8f1ad438986650119171671f8ec9098a171474945bd850e01640c890750b7a3e5a2e2c28700b2064403b8ea71c260c7406c8f9702d6413435445bd8d4a1d043744367898a12848308a9c86bf0d9c30c835e898b3a4c158c2ff1c250a8605182910696028c148834705420af47d242a1849e028c2de85c9062e131415887c30b8e0a441a382910c1a17142de860b058e087c15085291a7a199c24c8c290c8215ec61046679a12346c6508cf50502093428c9000898b031c7f68fcd01450ac62de85c9062e1f0c2e380a31f760a441a3860b0cce0ac466d854319610ac630682b109321e2c4038175192608bc15e87b68563182c68d82b1098a3282333c0a3049e031c14880ac89a31bb438244c58b3605d41618fb70ed90f163a7868686cb004481386a8821f034c095810e85630f1468d40a39f36028a150c60b0989028e6668d2d0146134482486130c220a84158824f043609b4699900f063a18346908d39093227bc1248cec856313448248d108543134410e824f800a31ea051cd2d0c1e184c333836509a24124308860b014634946718d17069e0c7457c8af321a2355c2bc85a915e9028e30786130cce0d9426890490c220a8433b80c90562086c1368fed2092184412783e70146)) (q (ReplayFast.packedGroup 6 0xf8c76740a1814237925b8ceef07da3bb22bec1c700f209ec02c82330c7a1cbc7fe85a10a2e412c2be86c31da927b605e89ec8eaf09343ab4b3185a20c8258fc2e50d9a1bc41a84b1d8222073c3234af98b36146c2ae4af589be06f2576c0a9068d2a967a38204951f3f543384a2d8dfe3ee24f6c03f002202ec74981c700062bb413789ec93df108407b49ed838e09e455282328e83044482a8166879b03dc1e686468d8301740158dae8d13071c7e1820305fa0d0a1a4c1650cce08da008c01100b608a2156c1cd03f902fe05f80051a620ab2137c247012d0046749800300221b047318349038e016413c80790d123574125872f046618f428b86b11ffa41442d08fa90cca080c13782fd0dd235940c7904b0afa3614361c29f0b391a2609480c5201a09e43448daf0e8239e2360ce63002235dc05f81291fe90f960108120814b3794709812f077a3b4a008c011014a0d2605a8dae814b00440528d76855b0f940de40a5951e000c03e80af1d26071c13c872f04661ac47fe8fa90d86080c17e89ef055a0d3428c83491da900467498a2d1cc6071c02c827900f202946ae824b0e5e08cc28b86b120a23f7c7d4866504060bf413786e91aca063c06c8111084e0e9c1b58371002200dc6c0426f9aba1c041378d60814b1b040a680a48d8336bc12581c704f227b2052c0c5038e01e40db834d0d8202924f6c23320a219946f28daf13da09be019808884d709bc30f826a954b2a943584a2d945a398a31ec2790c7a08ca576c079069a2a3c0524a2d945a35da565c5650c412a967d48fc9040528b65478a2c953b008407282f503f9209e34b8faf104d2a3e1239006945b000c74981c704f208cc7fe86c3055e02fc03e89ef8b46044c76a49ed82f6379225fc05d0caa196c1e2869d097e059a4dbc1c5005e08cc85e805c8eaf00d40e28089205e08ca3a0c035038a08cc82886650e810dde1bb83750ba10d2614f83488ea71b3c36547518c5a3c823a7c69f0d611d260bc87488e8305f404446e78cae19840454319846e3ff437340039d26028c00182fd06323a4c051800305fa3a9c3a08e3e8e9303543434741838e09ec34b86a31ffa08dc18e8ec886333afc71c8ea305060c740e382370d623ea410143118622170c18c433f83320cfa39fc1931f69029613c80a48977006425d473980b23e7a39acf3908851a1e14186868e6701e481f4731850e349a087c18b021d1cbe14090008e3f174c791406180aa018202ec05500b9018e02a806280bf015402f416580ee0592101c0590405023603a808c846701e4119416780ee059a044c07501110f2e03d83ca82d301dc0b4420980b20822088c05702210f2603d83c8811701d4045408f80ea023a11bc079046d1a163a486848db31d2436c46bb8ea61aea321c7410c851c5e3a0871e8d3f1d0434f46758e8219d237fc74f212118ee3a7863a8df31d3c37f46f78df21bda372c6f90dc91b4e37c86d28d2b1be434a470b8e2e1c2a394c7350e511c6e39a871a8c931d5c32447238eae1c8a376c6ed0e651c8637687208e2b1bb438a47138e261cc2388c72f0e211a76397869c8c7f1d4431f46fd8ea21bf22d9c73f0b65192639c85b28023192400846478c8e0042321c643002118fe31f80108c7718ec00848e7863a0644141833c8d2f016434b482781b2015c7e346bf83121afa3eec0811ea118262e986088f87174c796425f8102097a3ddc5d31e5d1ede0648f048e6f033478f450f8baa143a17bc5d705ed0be62eb82f88ab3182c2ac42458102091211ec081047908fe040823e8483020412046a581023c0a121c0810485127e306849e8abb182c2ae44a18c1a1282251c60d09451276306849c812f01f404b450d8baa143228ac5d50a2914462ea85108a271754289455b8c16156a2afc60b0abd155e305855685eb175c17a42fb8bae0bea179c5d705e518162e986048c0f174c303416d80fe05b2150c3c3054119fe1bc839e8ce700146424659800a320a2e3c00518ed08d60028c7c8007000c76440a59e8608ca050c0bb0312035409b8173005a332432b86590ea21d04339869b01ee12ac0d540658ade1882001c0030b8e029475d827d046a01947158d951c66388c03a824b038e19fa032c0a11d4e09f40e380650d6a047a050c07704fa3a246b78e571b4e0c7405c81750056092c05042359d4e1ba413e8079046a37247158d671b2a00b40e380b9049608cc35887410cb21edc094811f00461cda11ac0790dd209f40c8831d046a071c11b86b10e821a9408f81290f751a9613e8079063a071c11b86b10e821a9432c805900460344343870101723fa428b87c3005a41e23e1c5171b1600ac83c47019ac205e46ae423580f2369c6ed824b01aa05e411a866702c91ba60a08fb0814b029475d46bf80ee03540b98164814b029475346af89fe009a356c6d103531cd435f40a58b8e000c38080a51d2638fc032c1c700b204a403c827d063a1abc11b86b10e8219646f281451da6398c6bb80b707620192052c1a9014a359c71186ad1f623722356c0b9038e01e413e807d026e332432a874f0d5a08cc12382492006389a052c6af1f620292357c27d00f2071c18e82370d621d0435286590c86016406a868702e635ac05c802d1fd2004403086698a2e0dac1d483a0814b09f403c81c7063a08dc35787510d86) (ReplayFast.packedGroup 6 0xc0008e930252032c0528165056b0d640db40a5819604a401f8c8300e63ccc0524141825206da07ec37d06f61742060c0cb036d02fe03c8283063a165a04dc04118f500067538e3f000203f40588daf000203f405b80030182026c73183592022099c05f409b8182000407e80b71d26026c73181c72022091c11986b11f521a5c17e86e9098a3b22060c0030182000407e809901363a4c6f280d5005a3b240e38059063a08dc3588f3b1f52190c03186691fed03f607e8e3e810f0bfc04340fd80023a4c00180fd02823eec0b0cdaf0166398a0a0cd7701360a440e39007048e08cc3588fa90d2e0bf415e834281fb0004749814101fa05841a482b5063e35740598d6a863f010418f434981fa050474980011aee011c764831f838e026c18e8687046e03443588fa9013602bc34b8ff705fa0ac428b814300e6048c1cb8f0882c3050474980ed063d03f60a080ed1d26000c18f80fd1b5e000c7498001028235dc04d804701da0c7c07e8161067f036c0a180fe863f0d9c6bb42b59b6a02cc73341419d26000c00080af0136050436441659d92071c08741418d1e35dc0a081611e660d3464181e11b6905860e381611b5e401c12382330d623b2415a8e1282c335f46b282ff104d04562df8604800f0b6417940019d4e3a4c0018001000e38fc08a8189052203040b08d9f0056017432a8fc321861a5a0b0c161018303046a24115822a059436086570cc236bc731802b0cf9059608a816185220a041ac86890caa1b0208acfbb0502045432a81c7191e08cc1238e6302c212fc6f2416181823e3208ac05d00623082003ce3f00023a4c001800701823b2414081c7063a12d411b410f82ca36ba003c0011d260a040e38003021e042408a8191000e36d4015805d0caa195c6478661046e0584045400783220cfc14081c700f2016400390111bda0354016805d0caa195c7e18c8f0c763eac34b8ff7046e13bc2f5831f02c203dc20385b30ca20c1208ac0031d2600040878281038e045425a8237063a36d4015805d0caa195c7e186610d2e0bf41a48ded0dd2399c33ec175011512d614086b11e763ea402e906f1fee00c401583a90a2e3c346dd411580063a4c000810f096a0a0400381151cce12fc7c68dec8cbb15942ae45838daa0d4225fc0d5005a05cc25f411580fa0a040e3807900b240446f680d5005a017432a86ff0c760dac0568293022a3b9421e83ed1dc512d614081c7063a08dc358902d1e763ea4836805d20de3fdc01883a90a2e3c34740434982f2022a0f0c1c70b7a0bf46d786e902cb1d246f2410f8502071c0b28e17063a08dc3588f3b20da0174700802b021d059614087310cba0bfc764410fa05a363a003c24704ca26dc73e40019d26000c0008e3f000e031c6bb40079aee043c003828102ca07820b5c4f30a1905960ba8e62800f0d647998359050205943ab800702d505960bc81b7029a3792087cd451b5d001e1ac829106860bf441340019d260a040e38003000e031c06080cb1ace35f46b58d5d067e0c740ba80010691001e0038e3e810f016408786811f461a5a003ce93038e000c003808701fa12d46be868700030594000865f011512d614081e18eae087c73c416b843e380207ec0850502071c0ba86a91ad6399c020831d046e1ac47ef869f02d637f435a8143043e03f472882e3006a09340f040878502071c0a084b51afa0c743a48087046e35846b286b10ece1ba225acec90502071c18e8687046e03443588fa902d231a43504141810a0a040e3817906ce35f4380831d046e1ac43598fdf0dd605ac1e28d65028206da1b3cec90502071c18e82370d621acc7d486eb02d23ccc1e28de482d3131434b40079d260a040e3807900b2160c003833f06ce35f46b5831d010e19f411b8d6503561acc7fe84d31fa2412c0b4848f096a3d046c143679b5e3a4c764803f038e1a1c04380d51c260d9c6f240078b063a4c14081c7000e35f418e8687010e08dc06a8d650d6635840a086eb078a06da3b3cfa918d1001e3b380071d251b2676481c70d0e03546f245838b061b246d74c83857a401a3b3ce930502071c0018c831b6a0c7411b86b11fbe05ac6c781470ece02b2641c281038e401c12382330d623f7c15e8f331d9205ac70947318322063c70b45839d26000c0038d770502071c2c18db50d520c7402082370d623f7c0b58d8f06cf050c7d3433f8322062473342b59fbe05aa003c00305260a040e3807900b20ad40de84df000e35f46c28d83063a06441f68596800f000c14981bd09be001c140807900b23ccc18885831b6a36fc6de8d8f063a13141b383ed067e1cc215ac2b51b5e401c6bb48e7816200ac02e43c5869a239c17e86e90989059618e8283078a323c0b2800b046d059618e819102c931f614890be8e9f15ac31041e3838a08cc3a781e298f7087c803826718ef03fc08380df05e52be657c859c98eb13e42ae400380063aea638c6ed0d5531b606d812698d70484011839e98d30bf434b4c238356022c4f6c6610d31000e0018ea68ccb0ddc1ca424b84f614642d1858a814310f41d2408f89e61572008c6750cc5000e71f8e93038e09ec001824b0466414433280b5002205d404740039c7e36bc0088e93000627b40508d7684df036c64640a183120284061804704dd15f67c981aa84df02ec137857c9843)))) (q (q (ReplayFast.packedGroup 6 0xc123e8c16300fa01fc70f8d9102fe37123bfc3050c021dce328874c8bd7087c1b444978bae17aa002c0ab0696006c076812710121f840848005092e1fa43f1832b0fa2206440944978fee00143f08109095203b424b877f06561dcc40987f986761ea224bc08300fe0cd471e84971d9100163fc861700091fe637483630036049c40487f30fc51fde25487768fe712a43f6c4a70f091f8e37487e90fda1e2a002c6e90036049c40480050fc61fa4429878b0c6e1fb6657881e8fc71ba43f080ab010602043f187ed0f1a18dc319877f15f21ea43cf83350ab63b342bc87988fdb02ac041808100fe32bc0b187ed0c6a18dc4318af910ca156c19d883510c11fb60558083010201fc4118633105e2be4415833b0ab639242bc88248fc702ac041808100fe1ddc3f681630c6e18cc3f18af90ff21fdc2ad83370fe620d62bc8e48800b006c37481270fc200142568776800b134c404807d00fe001440788190f1620767228e6902ea36da404c08300fe201e20784a2800b134c40e800506761ea40b188351012201a41ac0ab0106020403f8635109e2be422e855b1c9e393471a854310e12076657881c800b00140b1881d8f0a1174403400589a6020c051807f1c8a388426b86770009206619d885a9027178416982e70ea60c12407c83508ba214a404c81d08ba208a403c08100fe3904754831d1d951ffe2f082d3066a3d8a3f0c7e10ef51ff62f886028fc3006c08f81270fc211cc3fe47e18fc21ffc0558083010201fc30b860f0c6a18dc40988190cee2be440484a10ab6201c40784b70af23b6a3ffc0ab06961ffa380c32d0e011ffe00d8127023e1f8465f8815002633041b1832b020a01f403f81d502ba01c43ff84611005330600d8127023e1f8465f881500fa01fc0d986e91012075422e8802997f17c423c86310c0532f66e3817f1b2532de0b981751b1132d60bc8da08ffb12b440447e18ffa1f840558343195e1ff43f080ab068601f403f86e910320ce4658ce3d1b5a05e46f14caf80fa32c46578cb39b5a05d47304cb180fe38f4657c335067220620eacde71c8205e46d841d383a607542e84cad81b23082655c10707ad1bfe03d83e90dfd328e07d82fa9943178c313425b851a096c64fc1cb0479326e37886f30d9a1d1c77a4c93808601ca5d8c53b0a6e2ec25d4c5310a6a14b45d44c2b894e30aa3aac7550e85142e275850a86530ca477b43098be2324a180c3010b5a0c22376c49907911ade37686b6992b149410b4c9388e227b2044d043011132462b7850c93df00ec4f74c8f81020a5c0564c8b9e9632162b2855898f70eb42108c7b00bd320e148834298f73e1407b4c6981d23e02610c0571fb92bd6028802693db18bc30149b7818a054c039483d89f6209e2fb85d08f2702a42cd464184f20aac320903a8ecf038c093475788660e923a7cf550de51d2611785791d651cc619d8f7c8e0b11fc3044701857a0da2375c1ed05e51b263188620820f103c24f4101820e005408046c18af2189a35ac5d30c5a1d3a12fc29904bd1ace2b086208d5f0de41d046a98c5a1882350c6d305c91a7e1ea809a867b0cf43c94697866e0c9231ec5db09e60f5424e863d0aad1a3e2fc83148d1318d416385a88d0f0cac0fa82fa8cfb18cc310466980e2057231ec5750962189231dc2cf06720c122f5c32b0c4116ce16c82f68b2f0cac17a454987aa128a290c6e11eaa2cca28dc5f902360c52277c4b1093d13162bc8548897f13cc2ab44b587aa1272203c4f7004d0f1631a82c706d10ede14b834686cf1d1430040658baa01921a4c4f709ea009a19ec4af10790ca68158352863f0aa412a431985a20c9a0f1c07b00f2078a15ac2bd06c108de3a3860083c713ac2a541e185a60cec19441bf86e20ed41cf4169819a2bd2002c0051c8d059601880b9075e01820b0c4f90aad00de05a80368283038c0b6410f811227b40d540c181d205b2057c7bb0c1206f204dc40f098e1272047c0dd02d902361b8843d073d00de01b808c806b158c047400582da05bc075849c800709240e2863c80033a9c00080031d26026c0578035016e02c47318e3f025200146d79011008e099c0f14005800a04a47dd8ec90182043c0df40c19bca04ec7694035806a026c00080c11aee026c057800102520782060cd7701820f040b440c1815e04a4039803f02c1026e04d8165000204a4060814101b6048421c82368563140435742379cc604f476941419cc604c470940cb8a3614842e840c19bca04dc731409b9c7e000c0008e9302ca03047dd80cb02820a040e3809b1d91078e1328c76821f071c0f1810e81833eec0e38ec9021e04a40028ec90182078e0e38281063a08dc35986eb03220d3419e82fd0562047c00a870482cb00d46bb8e930002000c71f8129018e05940f0c0411f4d059610f828102ca04a40638ff482d3379473181391da505963548168814b0a4416540358006032c7498281038e000409480a5006a359c0db83591afa026e18e8319078900d67498281000204a4001821f19aa0594713809b1b2a00d412681e30a120edc72541658006000409481651d2505a66d787571cf1059666a821f0196026c0b282b503c1059614081c7063a059411b834d0d623ccc7d4816883c30a046da8e7d006a09340f18509076e3b720b2c1e1098a16f2052cd771c7e) (q (ReplayFast.packedGroup 6 0xb9c1678a8a9b77068c0cf890299cb33943004db78a6e14ec5224db58a6e14ec4ca4295852a25ea444c1a31111300e25c8c029b5f067c6ce4dab8a6e14e45dc4da78dc208de2ed82369b470cb43644da1866a0ca26cfc1a31b3b0ce41944d9787e602b26cac411004d364e82386009b1f0b0413a4d8b8bce0ce4313475f8ebe18926c4cf5f1661361e7b086269b0b0e3c4174d83819a10026c0c64d1eb9228e45183d69afb2fdc2bd8bee9aef28bc19c8a1a9ae715e42c08c3c9ae315e42c08bf09adf03d4079888e9a8f117c6a34d6b88a2119c5bb4ce599ca1d126b3c4130ba10d563a783548d53174c3544125824a056a364c5d30d910c6618c8f5f203535962bb8bf48eab1d54300454d89da16042a64ce999d23bda6b0c7290eba189a6aec1a30651356e6f18deb0c4637a26acc57b1941355e0f885149aab265c29b89949aa7116c22e8baa9aa307c42874295834223120e8c1d1052a09126a5c45b08ba111c5c74d4788b6111c4674d4588a223726a1c2bf04e9350619d90131a7340dc3134d378532166a699c45b08ba291a398c5e70e61043e059810e8c7b159431e40bf832202fa54ec0db153933de0598cf699f7035467d463f80b218fa12fc61f04bd2ec62968bb08e670a4480c428385061cca698c0cd022534160198d0499a718d46694c95853a3252696c3391ec91c7e317871e9a5701dc305860d00f63f9a25fc563097d1a9614a86a4809301240fe4d299016349e03b8079063134960ee825698db13cc2b1850e824b0494636815c8413071c1044d23809a0412684c87f10fa11844464cb59a1232d471245e98bd2177c2f28c609a43237c254887e989714e4299853d1895347646c853111a92ea65208b7d01ea263a5d2c52b0a7214dc5d9428797562ea45d2408980560222101c1c3050e080a19fc041067d346e27e8026811302c4044805c9a33159427f83d30aad345e0e482169a271134229845917c1344624f83d68ca7194c3124cf7806633da351c6a30409343624d8f809a17062c05d8c2089c313843104d0982fe05cc6cb4d0785520d52384c5df0e1210aa2bec18b016e15f2682c17f1a0918fe03c81c70c7d3416059808a9a0317e418d4cfb806605e407b4cf98cea1a2a67bc17f1845004601980b3002115f6098857d00b933d62b4882e99e7130438a868299df1c1c2124ced8bbe180239cc1c70e7133ae1408ff699d31d143668f5c99cf13c42874ce58d9a0ba2008c17f0021338e2ed862499c30f542ab4cdd866e3dda656c18f19590046045801101ed336e3268b3299af15a42864cd3865a0b0c1b44ccf8be61dda58fc2cf163d333683982ae99971bf41c34cc99af204cc6b14cc58256358a661ccc3026204dc6e04cc39b9e04b46fd4cc186723d9465fc351197b1bdc3b04cb78d9a0b9a659c18f03223d8a658c1c30512081205ec03f017a01ca657c0a90b3d31d606a817902cd228e208887187021742104c28104112196147825d03a208fa431c0e70876049a3a0c18f01b205cc095874090c31c8c365485790ae218444280f31341218607780f511c5215e451893f01e2293a42ac5f90ba1214e31b8f3e909f17cc3014841881e1abc24e425f89e600d412f8556906b0f541f3482f89e214321c8c57709da15121c5c38b0722009a415c33906a52096041808118e91c762f787768d431a8438e48238eda01f404082bd03da09aa3bdc1ed05f51db63b6877a903312a43d247d98fb203d43d247e78bde18123bbc6310c091db63b68777095e1f9a3f1c1b302ad1e660d983688edb1db440c879901561f8c25788370696213c19d83f5109e15040558081108a166c3a447e38eda20643cc87e3095e20da3f1c7e30f5221023f1c76d103212bc3cc47a98106020401a807d003e004c3f14799810601f400f801301021e343d48799006a1f8e2b287e28f530fd43cf80ab010215041a587a90b360cec3a4481f8ad2188240cc4ad09561e12407c55d0abe15842ce48038b1a16a23dac1f50a1d1db63da84af0ed91fe66e78dc502ea361a3f6c4650fd303cc7b947e387ce0fbc1ca471b8e361b423f0c2cf01de0b9a3e8c08300fe202426784a08ef71dec25788028f171d14366901a8e7b17b439e43438f4a12bc4254005868602ac00287e30696006c08f8127197e1e9403e807f0fa238f43748cb286871f8c00287e10036047c09380ab06861e2c3d284a9101221623c5c0ab014e020c04084790ffa185c317862d101213340de8af90ab61fb43f4878b0f1a1ea43cf8799096e15e477547e982c61fa23f6c083010201fc7188e431c8a391c7108e4909ae150c43047e990b6207c429885710aa15e40d18e6a8fc71f843f487e309521fb2138c573065a01f404082708fe71ca437147ed8ff21dda3f4c01b1012049a3f1c85b06761fa2138c2bd04e11f4603e807f1961052641587e2800b1f8400d811f000a1fcc0a481450fa21fb23f9c01b000a049c22288090fc204243f482d310321dfa002c01b024e20243f080ab000a1fcc3c588230696203a3bfc5e10efd203e00d812710121fa408f881900fa209441581b3101e37bc0bc8db6905732dc6e881791b39209603e807f1c8a371c6c9880f02fe06cc71048238fc21e2c3f485e105a60424055807d0686207c19a87ff060a32dc19186df0dad1fde7ac875a8fc732f471047738ee6) (ReplayFast.packedGroup 6 0x94e1178252998b131c0834cc3998635a46628d5e90c321842a345c7a012171a801c24906a140062c685589ff709245984d678bea359a7fac6a51fe93f8e0418fe29ff318642d44ff7866e0c8a7facfb90cfd0906146824090ab103c42a4ff19f720e7a33bc67709413fb614682930ab13fae146823c9fd3014428641cb8396090a7f3c0e3023d3f8e1b980269e873d0c57e846116153d0e22e8f429fbb034c0884fdb852e091266cccd901453f6609083169d933b242338ab08c9b19341724b37853e167a31dc5e70c752b9659b833515c93f5e19b83529fa313cc2b484bf0aba072c7724fcf81b2342a7e6c8710ea618ea703c07b07d6381a558caab1562117455b47738bb61dcc7b54fc38bee351c2e84aa99f862aa2759c33715013abe7598eae9e87119c57d4be39e862f8a7e5c3171f93039c2e84eff8bf2359a772c55d0b1e08f2771c9fd08ba27e275fc2db05ba009a6a3c2df05c2009a468c8d1119a11ac5bd48d188ca11744684d398bb63bfa329c5db0ca534ce14e821695532bdc19d8aa888d33b9475f846917c1311e2fc841305c217425b2cc471a8e3b8a5a2c11b062102266bc80891b610c9619b8d3906492a1619b833915092b4e5698ac488b734cc5a28b5708b62d92699cd3308c2117459f4c479782300422d8c469a8f118422e8ba29527362c549862696bf2d642538b5e91fb3b2c75e834f1cc922fe19a88be896f12dc47e84bd11e1113e6a3844e9f8f2ba419d8a989f870ce4549c33715253efe19b8321206e18aa7dec6d90eb53eee06f80e10ba135461708312982f406c19b8d88940b13cc2b38d5091b30cdc6ac44638bba305a226c45911d1112646c844908c611345c74891940a11842328890940b27e4236889291bb118423688dc93f72814230844b13f52816502845513f13ee62fa852891b32f2c47584571709112646c844911f13ede59d8a97021a230260cc5db0bbe30627dac52d0a6e29e2523ca7f0a72291a7d9c4eb0a893eb61148c9304453eae2978c5c9f4f043470a4c27894e309a7d0cf8905e53e7e19c83509f2f32f43134f958bde3e4e317847b0c053e461fb80ac9f1714ec5174d1b8bea174427dc4fb1a3510760ee841c9c7b1164486442da02a10b23aac5db0ea91a8631a8e3c846f407411b875a8a171a842854f8983ce07cc0134f85859e179c3424f798bf23de27c1c6bb0de130de208883c8e3730dc2558bea88471be432f43678bc20d9a20ec423083a107c38d4f3f88ca112c4784e2b867215e47154c1d84621c442604be3983a2f8a6b9cd731e7e31127bec2cf01e60b9a7b3c4ab17d93d8e2558bfa88eb11d430348ef9a5a3d8443844b7896e12e44774d619ac213ac2a34f518e9e0b9a266c0fd074d114e2668442889f113c5bb845311992e267a88b89089a234277fceff0c0111a62348b849ebf07d42884f59882217427a8c44908c623c2227c44f08d223727a6c6051e4217c42424f47871614327a2c5791b153d0e25284ab17ad3cfe2bb8c3e8c4b15e42f386249e73103c1cf4f3789e21442797c2cf06093cb62b48ce69e4715a428a4f1f9fa2191a680c11b1a013c4e0228224904f175427888269e2307dc28a4ee59dca3afa782c45d08c211944684f0388ce2f6a77ac38f0a193bae2f386269dcb117c2318ba09dc72f8c2338b8695a72b4c22d8ab69dbb1b3c76dc1ff1dab0b3c2f083029a673b545a64a6d9a66291c536845b14ad34ce76d8d3308ce28e276dca3f08c2293276ac46716713b2655e846115613afe48588d908b623aa6b5c0a70801352e7648d4b1ad63afa767cec91a963acc4758d1317953b2676a8ecf1d913b565e18be108aa2dea767c44b08c22e2244fc89f094e226a764cba10892302a75fcbcb089e2e1275dc5db0bc2177456f4a5b82420c42450c4ed0aee151a44ec89d1142116452d489d88d6114444e4eb78a7a290a759c46b08a2119c4674eaf9d5e11642368b889d5f234422a88f09d4f0f5c1f34ea385520d42750c1f70a213a762ed8f729b0b17dc10a84f10a5132fe65f8626989f15bc6c2447988f21f0a5eec5cb0a5126965ee84ab095a26925eecbdd095e27025d3cc4f0a6e14f45d34c4f989e14ec5db4e8d8552077458f4e898e9a3bda601c4b718053a062568948981312f46044e7d89ee07a42874e798bea174238dc71b0a1539d653684ad128d39ae19c8ef71b3a1d0c26a8efb1ec9399e2548a4a9cc716046e88fa119412f3e5e784a50952267a5e7cbcf095a267272fc339163d396e6e88fa11c95395e257897a9ca312bc4e749b3895e129c25589b29c9716042f1862486cf0b3c39d8366983b129c2558c1c915303c44544e4789721892721c4ab12a538fe2568be0880f14542878393080d38f616383608e371c6c1744e398a762dea719c4ad149938c62568be29c5732fc6c54e2788ba2632711c4ab138d38862fb83169c2f11e43fe4e1389e22102706c0f310f9382625589c49c0f034c6854e0183ba36fe6df8ef69bfb12ac4bc471989562d82211c6010e8a1c64366850b08460ba26fbc4ab127937ce2fc811b088537b62308ef68b4b0b242d24deb8be618126f4c1b309cd37960ee8871859e0b921bfc37f10e1376e0ec8ce69ba7112c22e8c089ba313b42c085449b933e842a24dc78aea1a226c0c3391b010e061c085029b7f0b3c7b84dbd9666))) (q (q (ReplayFast.packedGroup 6 0x1e9242cc5651049206600f807f074e331440c8858a01f326480750f59cc204c47084f51825a378a70ec6190c0937361688f509b33067c6e68d9902f23872879c56f1ad60e3c81350738ad241ca878c56f19cd43be31a8496a1db02ac1a3470da1d21c32407c0ab0106020440750eb82ea06aa874d07b07910ad619682b4880f15bc20350898b7e170c84450e7842a0b0411150e5a1ca25a42558962a1cb12b4585c4af1615438e011841521c305b425150df969a12b44ba4e099c1226a286ec4ad09562682584cb090952129c4b14b0992ce12bc58450db8102020c01a50d1865e07b41364f97866e3e5c7eb5053866e414c7eb50cf818a324a865c52d122942de06981970221132624d84c89aa7416c2944d3f8cc23412680c217044106560ca8fdc956306cc1e2484b9372129c4d447d985360d1a2c7cb9b1aa62df22aad0b71096432c86790d107f2432c3ec90db21ba17542dd86150ba6186c2aa83e30b1e0e7405682b90b520a7414f8b651a022ac47a1833b1a7e10845be852d16fd163e86e858e8aab43742aa83710b1d155686e861b07ce15541e8858f8c2a186c05682b90b5216441d045558c360f9c86e83790c360f9c30a8ea70b1e155482785a88b1f16dc30d85590b1e02b286ec5d50b6e186c0408013003e01f404188090aba0e5475350db8baa118429d846717b1433e42587d9219e434446850d996fe26462578990a1a3212c1fa90caa19f175423090d08fb3432c2e990cf07620eac3ec83f508d11f661fc87d8a1ab011433647d98fb243540348d2f21af175433650d58c2a186c63f8f0f015a164415c85a8a19f174c20f8b84a197433c20f85d50ba6432a867c5d5083e433c29d853d17d14346236853b11c5433e2ea90cd96fa14dc5c150cb97d62ff429c8b84a19317542e990bca18f2f6c23588e4a18b11742328904a18726a40798946a18311742328908a17b2fac5fe852b17e529ee2958910909742dc1cd90bd109629ec2e9841f1351212e2ea85d30bae212a85ed0bd07e229fa85ec421076634ba53fc5d514fe14c429b8be494ff175453acbe90a5a2fc2425cbeb14ea03d44e747d98ba6175c3ec884a94f70fc42e985d714f614ac5fe80f514fd29ee2e985d717e603d453d50b78ba642dc20f8bcaa1730ae41088228a16f107c2ea8bc50a6e14ec5e483f116ed42ce2c887bca16317dc18d4327845e0c9a857c4330cfd42b67dd8026a157023c25141f98ae207e467350a983e215c42874eff9dfe009a853c055017209e4118501d8a6e2722216c5e5085a18a2579c4050bca407425c8447085902fe18e83eb0a8602fc57981a51175400666c83730145387e19d82d30641364627c900095e32bc470f8d908a2b15bc28a4cbd81ba038424f4b6d8b1a0582578c17f1b212a8e5b68af106762a8a122c29904891b7677983350db920ae65e882a9b3703342734d8d9b1a372c0ba8dd49b23366c0b98d909c3f05e470f50a5853e166a363c69d0d8d3326664813d02623852851c0d90221428606c81668477164c11d8558a13f074c11e509d805615f284dc48f1f0142660e987dca12f0ecc83850958056017a073c0e7024d0c8e16983228c83071412486408c7f0a0431f50938be6181a390c0e30241040e02081028d57146465886ab0e4214fa830d06116ce232c0d08984a0c341844e3819f121941860d381a3111d1a8e2b48688860f158c830405980ae0164183463f8c7e1a8a848c0db024532de0798cb6999b046c0ad406181723334030508f873a351c7bc44758be211d208ac1f5211e0bcc30f8619022a143a847c5c30b9a181430b850e846f114411b508d9d7e009c07c82f4a11707d4278908985e6187c28750878b9e170c22150058bae4012842c4c102ce3f0438650838c16159436450818a1a0f64772507f89f214a283ec32b000d41e6195907783ea001a83ac215044541ce16386351e5a16a428784f30b3e0a74111506f80a23f8a7e6c5e71f9941b62558b4e8fef179c3fb8f64a0d701fc3de403d86da00f43234f218c123c843168400a0d300b406a8173016e059c805805ea0cf065c2148fdca0cb0324056506381aa06240b34d0d81c6343263dc02d18f534de2aa8d36a0c313cc2ac5053a0a61bc282fc2d11d3941767b08b32a0af32f47eb5055866a4132829c6df2099414607a8f5ca09b0b44191504b82be404a824c4f30ac63bd2823c2d3066a0c0a1b2c56d0c6a0b0c2d4420383860d94101504582564112800c56120012f3e19583c4936726cc5e748358aca20d20f5c57103d540d62f9862f206932ce0c48cb28e7f01dc39f504583163f72656c0771959410e0218f6886ab0d545995041808201ca375c32f0dd540fe2868e7d071540ee1978620a06b11fc3015033824e40c616e82f4a05f0b44816c0ef1ee53d467a88fd68f6b13c43da4ea185c20b7c278839907163a846a350299bce35e40968e14a04f01f404183e6a04b13d41d04be380fe020c25144b7896e2f8a811c2c90445407e536845b16ca23bc5694eff9a8e3bfa80cc117062d405e18b8315202308441a34df3823637cc2e7868ea01f08bc598500d8b9a16fc18a500b9f82195a804c5230ba13b2625884e691570cdc4554ad39d922b4a0f5c4f703d6143a7acc2e11f012b965728b748bd317e47ac44638bd2118a802c2d91079361e19b8d872035) (ReplayFast.packedGroup 6 0x30bc0b189de98bb319462e858118c531962bc857b18b515de6308c670aee319287ad0f51ae92e265ac80f5130909ae122826a91c30cb43508d31078920d61ea90ab082e03fc0278047106923762ae8557119f0a642ce44978c6e125a22bc45708aa237222bc45708b211945bb4457919a112c467444f889e2e245bd88e108ae2f0a891c04f072904c672a8e05026235b2890ce87063a3a3a88fc2210c7f0a6c10b41c7838e18fa88ec2f30b86180a36ac6d5060524962568924a23706bc88650d78ac6435a88cc2d30e75445e71f85cb0a91135619b8f6b0eaa1d3426a91168c5311ac7b544d9866e176c88a86290eaa1d8426c91178dee3f5a3a0c7f70eb21d8436686df0dee1d04599511589621354083815f20a51d067eb87411fed1e2e3c58f6aa22722fc294511196fa1194469510f8a7214dc5e0510d858a0da2885c13913dd41a609b9068a21303bc079897484e318b413851078c620cac1b15105871e1452881c0fd073d431e00b802101fd43160108025080e0e5281fc04f0cc940a60a383108c830cd419d8b46869f02ec1a7831d0c81408e1f484d7098131ee06a8c7a8ddb0fa43764d118d5e10ec21e85d109f23442810c43d08723b12807c0a703793f261068f789b2b03846ca4fab9f920c427bdc1af1ef53d86108834116893c462a387f30641201e04788069c5f41840dd8e6495372a1454d4c5585260a346424c4b8aba0f7c1394287850e312c62a853b0a6a312262acc4b1c5e3152670c56519c138be2828c4b1f553706012823d04860a6468c4d8f82a220ea288c3490a2119f62b5867c985b15b40f78d8e8d67182c359438ba07e39f41a4838b1e2130a64388f611b15309619582fa980f0cac83e804d1edd2e6616c80fb05ed0d560cf80ef06a92c8616c851a90b738bc0bd8ddc8b5b16b42ed85dd184a177c603839b0bb6216c60f853b1731283e287861f000d216e2ed85e1159e17746c28c248bb30b647bc45ad8bbe17742f085db0b5a17646038acf184a216c6e08a65185a163461490211e5a33d40ec8051116607a41ce8a0f004e351c08e82e5062a1b2c199900f164140862ed8c1f0bb6177461285df180e14ec8104c2d8bb630b42ed85dd184a177c603853d20430e6c5cc4dc18bb6177461285e1159e0b646e08c2d0a6e422c60f4dc18bb6216c2ee8c250bc22b3c2ef8c070bb2164416c8215062e0e7408e80ad1f12408a6b4c5732075358e19781ed000d357e19582d920fa40841b0498b895e262a689cd1301e203cc4a24d13934e03bc52a4a4b981626740778a4a981703c4079893a88bf344c22f846508d62f0a485d0c5218d23e630b861f06c1117e6898c0b1a26117c5e547398e72242c475844711f135168148d451b8204ec6b14d45826a04bc6af47398e723cfc470473988ba3512161c2c306c10a061408738999333246b4502d82be0c7425183c31cc51ab6167902c84a3094435682e4a077175c81d43078aea0c1a880c0bb10d9199e18284291ec908ce70f90130466199c0b350ff899e127a3b9c33b05a6043422c8772a1fb08bc70f4cb7859e32dc3a28ef89c7f0f5432e4e099c1212bc71f50fb8c2e3fce7f983e6917f17342df8312916715c40f88ce6915704a40808cc285ff22ac45f8339067622ca101c2ff04052ec60208f34974b0cac7b74287850e2ec45d28bbc89931374264437783920dda87cc3a90cfd43de0be80aca1af13cc28946ff831a1bfa868c1cf0cb6018a293c51f0a4e1742804c56502c1147628e9008a08302dc09e805e82e305c42004fff8b4e10027fec4390911166614e85989f9308741af4f0581ca3f22007c02302d90036006800f02223ebc1024af586f23c1a1bbc37715e926de00a89b69d67052c1df46b7850a08cc35b858a8e7301e439c4e4984921cba6fdc49b1e9531c6638820491a30b24064822a88d311a44688f0508da119c4704d1785e63dbc02680fe965f11942358bd895e315b416090d08ff32bc43fc487f90fe2b7e253888295472a8c597833515bd232e56e8b6b066a2caa415c82b15420cec577482b86720cdc545443795460ce44154431886e10c42e848bf915622fc46548b19a2e08aa455c8ab116135a67328d69026a37ea71bc10713652b965548ae49b733bdc56e48a9915223b26d4cd470d1d36362fc8442807b073c01e4d6f8cf63ff41414cb5808e04125aec04f02092c6e271848c8097012c86b48ad8b1a41fa455c8ab115922a66b788a912912a367ff8352951312ac61c4859866e4392422c33706722a2241dc0c9208120de19c8eb290632b1c58a833516b120b658d8ac9066a2d72415c33715191e7e06380ac8f2b085411447918ade1ed23c6cef71eb63bca3c2ccb51b191e060fa8f2c82fb05f43c084af095a0fd441b47818f0a12ac1fa878c82fb05f43cf853d0a621e443c084af095a20c41f788368f031e0462787948f2305f43cf8537107612bc3c8479f908a12bc3cf4819905634b23d2c01b002603fa33bc07d0102185c30c827282fb05f4041807f1366183433b417d803e05f4184839f1f2a0e9a0bec3f502f909c616085a882fb05f43e08271105905f63d28815103205f442c886e82fb21cc43a80ab00fa020403f8541045e15e42cd8e3702fa36a2416c0ab068e206442c882d102a21bc43980ab00fa01fc43a859b0af20cdc6dc8e4902fa)) (q (ReplayFast.packedGroup 6 0x21ee43d874101ea44dc825816311bd21ee25788eb20be22da26cc12d09b21dbe25784a917ad16b62548bd489b304b419784d909df24ec253893689b30cbc238812d1356129c4dc888312ce16b46058f74870b11c4096832d16be0cb41978385063725dc0fdc4a712e904b6197832d1c461364263812d03f60d54222831b130a260c4af893310f60b448848e9c8637111418d8385895e230c5188ae9120e2d5a1aac61d0c26186430f8d9b0b8a139a18dc4af16b107ee26c8473226904b626c84ef08e61114662815f09a6123c213832f025a07ec18d8355114e22a4825913686ab03c4077835514b10c6e4768385226e03cc82589aa83f704b426c84ef08e611bc222832f198a05040af84d3091e109c18d88ed03f60e164a489310ee21dbc7b5833721d61d7c3a68d3907da06740d286f7183a09fc81c41fb865e1364662815f09de1114239812d028211bc18d84c70c3a0e144b889991eea17844ae853b03f627421c2cf6b1d3a412c3a285b1059a0b3c4b189610e0e10944a5838508c6384c4b548ed911e21dc8258878863733140af831b114e12bc476904b116d229e257889a86370c6c1aa8841895e29621aac19f0ebe12bc512431b833e1864263840f0c3e12bc1aa8f6b0ebe360474e874d15060b3437b85f906a62104199831a86ab026c1e18b151eea0d54599869f0b560a8c3688bfb0e5215142ba85a30b522ffa096ce2309b213bc239832f08de3314263832d081e22ac09685f9114e21023a0c741218603c40778a56927b030466248a78282030450f412d82020d145548de3025a1d06475888d01ea229a096cde3028238445b1812d02da26dc6ba44efa26a1366711832d065e13bc6e48741095a3824255896309b225d23a0c4ad128e28a422e893689df0cbc54f84ef161625a2277c4ef0bf20cb471185f51b921d0425789c512f226fc4a985311712270c899841f16651d062778e230bea16fc5f08bdb215214b45ec44ef9b921d041968d57065e13bc54f84ef065e37dc256893689df13bc25684ab09b2258a277c40f09de127c25890e519ba0cdc1688b2521d61d643b086cd0dee0b9c1a9841f02e6267a277c15f09de12c43a0893d1b912b565888531161d24f6196832f127a12b42578b2715aa2d32593c32f14992b5659290e4927b2b5449e896912f22c9666e903720992b566ab84ab126e136487244ef9c4613bc70448ab93be12bc60044ef881e050422184ef08ee0ef4197832d037611140af8ad520c2040445588a91b9d2b568728d5709aa412c54fcdf714991d067118e0889df0504420840f09de12741bc8be30e8207bc6a38a1e8e83103c25a8141108213bc10a844321ce0c4485287409453251c6db8948943f1874309912e8e83388c10a848d1ef217347dc44ef881e0504221844502be388c19784ef1cea1d045378a1f171228a23a0c32f1d020cbc1968db689df0cb471184450e8213bc54f8b2716ce2b5482a8f5b1ded2a7e872904b17122a7a277c445081e2c942778be08e83123c21384ad1e8e25bc4ad898313be44543a04f47895a3d1c2f086010e8a1b7c86f897120aa261286fc4ad202639ac4af4f4792962574825894c9c670cd41914db7895a24c426a8932948f36dc52344ef895e13bc70484ab2096271a718c337066a2572277c98309de2532711c5f11c3937de2578df69bfb38cc49b485990b2355a6e4cdc91c4626aa6e4c4af1c6118ae6e4862a9b1b29a425689409aaf437c2578dfc988b12ac62243b58b9a0b847a341fb881e12741bc8be30c26187c1da882719ce07ec6a343b5881e1274083814106f2363430f83a1076a355a825cda720990c6e30e86130a4e0c6a815c3ed20551d7e3af8f6a9713179c19d87550c0212c43a281070dbe412a277c5e10c023dd43a2874317121b7c77d833b202613bc7b25137a26e258c0798878a26f03d407788b68e830cd416987411a5944d685184c707de1cd2899c3390bce186430f86cb0d9a3bec378862706a215d415185a8a2632c34828896aa25f149c18b4b639bc639840958e109383034c00849078bb640ba0d0c1a116c627040cf8906a25b242446481a3111544ae43e8973034e263239ac40f020e050439a505da0ba3372894c1731fad43ae19b8754a1c705b46624435886a43260a08106a14f2fb4465c4af13a120ae41588ca89df057c277504d866e41327d7cb0d095e25aa6dacdb5139933ae191832111123ebc675424581ca049a0e9c5cd0b8617242e781d303a209142944ac98bc2176c56448c78312231a314c1a70c5141a60c490689c8f179472350a387a2438a7ffc079214d2ec60678ffe8b3314942cc44fd82a22ec211dc4fd047529fe53f90c8a12b02c484a5067825e419a831c17320c5115e2fe84569b1f0f046c7416b8ac605aa5b6c56116d93f2e305860d1e9642940514f3985c23f2a772c5611dc92a7620a8f3890ab005454e44638c1a215222bc5db08c5112622b84489e7f117479f502b99e63f72458c8b104513da663a8cf919f525fe0268f68918f02cc8754889831e428a0d0c8890342069c4bf48899112231a314cfd7205618a2893c6d9060523864708364903f175440f512585a61cf2301c5ef0c053e9e22c8fa694a7411c3978ef29287250c2578a5298cb067c77c875fa0563f5a385c5e5080a10ac385875e85870cb431a82c2985f) (ReplayFast.packedGroup 6 0x3bd428c8fb514e102260be85e1066a0b4c222842709ce12c47808cdd069e33043fb8277017604cc444868101120f3a135c6190de21d641a9847119b907ae1238427000207ec04381ad01b20cbc0f5853d0a6214dc52188b3148107ae1238427000207ec04381ad01b207ac2f0833505a61864222832f04d611b429d83cf0882337425884e703363f5c3ff86f10de61b7c36c8ceb0605110653b88b314f90f3e16987590eb61b7c36c830319d60c12135c247084e00040fd8087035a0364096832f047324d42548a3c83d70cbc30c861f0a5a14d45228a4103e20b0479185a903d631b41f1826a81b3178419a82d310260b9c36586cd0d9e32643788ed506460d4c1a8827b1966036409980bb022233ac34080898a62192a043c1fb065e03b409680010612022404383cf096208e4220905d12b612a456644418472130407a8441158a05cc59243cf8c321114273819b079e08e422084c1883e2542220c0f51576058c82943cf9b9a08e21aac2d30d9a1b7c173832302c60aaa11cca1d095224ba104cb87095e2662101c16317aa03d453140ed865a08e40008445041203b408d8157040605a484342ab97ae03d45324209825a08243b784d884130cb411c8001088a0cbc155820905c2080a155c1ad03f608e415586191c2e12c4096832f03360d3e19b8dcd06a61bbc77d8f77076d0aae11c811b000211141969087040508e6000812d04720aac3b7888f135611944ef42ab865e04b400081fb035a08e41558741069e12c419b8f770ec21bdc7eb8139030221fa1a7c001088a0d52155c1ad03f60cbc196812d000208e42228619055612c41e742ab869e0edc155889b095e21da155c465055624da1dbca630952251a1a7d05d069e0e1647584af11190d3e82e8dcd033e212a18dc4a713710aae19b819f0952298c82b8f768507220c4a442398c32000422287fc818b1874309861f018a1712104c11b02ae333402081048407146c3ec8f7882c3164c0b041fb865a04b40fd8977095e2d2a0fdc32d095207ea0eac0ab1a8e0c6a0d6c12d1611043e50c894b01ea2a0a044ca870952252a043cacf0952257201ec0bf0cf10006096808702de11cc720808708e6000475e8619010e11cc01e84e7021e051c08d86e902be04a4133824703aa0222087c001010e1864239803d1b3604a4269812d084e3cc408781ad056643da0d6cec51d8608e47074001810e1864239803d1b36057c09484d3025a109c19681ad05063cc4101810f1dda386c647819311123ad434086831f461c541a282fd068e0a6c14f8e9f00022dc477782090b02130a141c11b0689080e70a84270252063c44486830e2a080c76b423983260e120d6c08708e6186401e84e70252134c213832d048e06b41ee826304d208e40c882ab069e0edc1418eb9070a382a1dbce851c060e1624c83e919e62222141c129084e071414186b11fbe222470a434f9d6a3a0c70d81c51ade2222155c427028e3b4c13e81911af2015405c8ed700ee12641f48c1c84733b9c7708eb1032612641f484c10e1e1c447ef8fff111235fc7998e18835b021c23981ad1d95080e24c83e9098106b6043861908e600f4273815f025204b4213832d1b6202d46f981ad040638543748ed703aa126405f8966840709f465683e91dad06b60438473040606b476941e583ca07bc01341ad810e11cc01e815f025a18743098441035a17341be83ef1a2106b630c8d9b0359080e30c808708e600f46cd812d1e6206b6769810f8c3e3f841bc8f4b07de08e42ac8593074100f60438473021e36c4043847309be39940c484b10252134c197832d048e01f41ee826304d2099c1f180c3040600fc0568277007a32d40ab811b068a23f40d69020807b09dc0c48129084e008c068811902ae037c18d834511fa06b47078057007906b605d82ab0d8e06b2101c15b02ba046465a403d80ee3a9473b8ec31d82383c0e2803d111102fe71880bf1309043e26f808708e6134c0948427021e080a18dc5f91f8a36a2087c32f0252091c08c8e6502ea06240878029006604146f342039c2a22247ef869b118e399205fc33b1299021e453843d025a05bc197810106360e14213832d0c3e021c1a28aed068e0edc14882fd036e09dc14f878507ba156c1a780bf0406058c0b98a4b11fe397473885431cdd0d3e6ea8dcb1b8637846fa8df100ee062406c80bb07d6331a043c8a706360e1404340bf913e44dc44b4087825a05bc1978101084e0cb430f8f0b0f0a01f41ee826304d2099c1f180c3015a09dc043829d0ab60d3c6ea8dcb1bde370c6fa8dd71be2377c02b81c5017d0d3e10181731cd239bc72e8e71063a150c44f88ba840738946fc8e4d1c76393c0958e06810f0d3c1018e251bf2391471a80871c59080e03b817301aa37fc7348e6f1ca639b472c805706da00e4101434f9baa372c6f78dd71bbe0d3c6f048a7870a0d5244fc0ef01e22892441c4a914c90c6e096832f063613ba1e7cd9b079d0c6e096832d065e136443f831b11060c2442544d989b226ea43dc9990a76274226cc4a7135511c60cd8ec8870b04b41978471070a136443d84ef109621fc441cb090bb618043a286cd1666412c8758493149521ee26c838508e20cbc096887b113e067c44188a7094e289a453c19f09521d7c531488394ae1d7c512487b90f6067c0778dcd1611))))) (q (q (q (ReplayFast.packedGroup 6 0x40f43ca8223200e0ef47c480db0f09266616c8ba51332036c18b4a1d95c2440a50ccf391fb127f610a8795056e05f411482c50159271610681e7044d26e60f98b98936f2e6c29e8c34935712e4228865293333e2483e497792ee2f924cbd0dd132726f42578bd892ef12bc4e44961973e12ac5c1495f9b2a39e2208c4111a3525760da910c9263037407f48ed91fe23b2497c4af2199248e4ca88bb895e2e0a45ac10b0fff24c44cb46898ad61a223b7c58d0d1112867c381b8821722ec08584a107ea1dba250c3f50ffd042e104899d0942042a3b7c8ff125d12867b587450dbe404c0af87310962225c083867f0941042e45d810b133a08243b784af15f51dbe7b5874512c20cec69c857506ca1b7c49190131c3e08bc0af822d1326445c44b44e786561a820d1c4c70509058e31984e68217190445d810b02c60fd47a184691a96116c2c78129084e1dbc3ff81a3095e2dea3ffce27130d1dbe16985e106a61ffc04486f10a5a1b7c67541638216253c555844b12ee257a085c641133a178408586010e8a1b7c0b181290ede22d480989ab1aad22d657389611b3e2bf23b7c999168e35745d14163933a178408586010e8a1b7c3208345091a1dbc0dd88b51cd22574809410b933a1904085812904123dac3a286df1186404c0b189ab9b3a05dc39f416392e612bc59c410b8bc219043b78f6b0e8a1d0c36f86cf116a0b4c809830502c63674085817710f9058e0af89731f6e058c6628b3c821736740cf810b130d22d657389611b5e22d23b7c999168e1dbc46d499d929e12bc555410b85a63bdc39883230ebe1dfc39f874507da0634314877302161b7c25390851fed1cfe1698ef70e620c8c3af877f0e8a1d341f686df0dee387c7fb903904f21cfa4c6c18d07da16140d2898b894e30723ecc4650fb126161178d608e7f02ec39f47998c6e1e6245dc89711762f045d58bbd156e2c145c285e70676262c372898493171d843138d590d8215d45d980d91771261619d85e72026387c0af822d09562e846629117171e2ee420286c109d644643ac48bba19a22ec4bcc4af1aa925de2228ad3155a131c04d83790e6925d627c8e3e92e322ec5be48c391862bea140c33b05a6176c1918ef71b421d143a1874d0e62063436f86cf0dee0fb470f8303207202ec14048a98aea036244bc897115125a61ce8ebe92cf2eb48878bbe926312bc5c248379262261a2c9c593015919060438a97010e19045734087810e0cd441b8ab892c712a45cb495f89522aba4aec1772255254e1598206929b02a414e80730449252e05481bc92932eac4698459171524ee6a38316818f089c11180c700e5220e4418b048f3f088c3cf8226926f226470642f9a18e0be2499c2c50cd524c64cb844b1311226607a80f1113124be2568b7a91db23b45bd4907833e03bc66d48ff895e12ac4c648ed895a261a475c4ab1735237e2eb82d92205230e2578960917712bc4c748a9930e12a45bc48a7895e265244fc5731b45225e253898a90ff0cac15e81ed10fd220e57f8537160509c62b6827090ff107c1158cd506d1212e1c9816a90832ae47008a028d8715941ea8e3f0ab613e436144b583ce3e2427f84d8860f08b4183441787aa12d4250841702d9206606d812090273c1409047fd865618dc0d98362892f15bc24b47f78aca125a3ecc0f31ee91dee2b590ee8edf067c194473983ea31b238ac33520063bca388c6330ada40ea387cce10b9612d236ac4591ed51b1e2ab855d0532427a358c38f19211a0e0ec91048d0317c43034679974e31446d58c628c9701fc05645e98c2a18741b445c59ba62f122bbc5df1591146e2f48efe88bf117c39c44d98c1a174420ac417082a009a261c0e11a451306279816111b9124e6918b5d0a2511c62578bfc80bb418c805805c889b3bc42ac44419ea235d220fc32f0ef50f3e6b98c40876f1a947ce831286ab112c22640bf8852222201ec03d017e25c21a7cc0918710c8e77b8efd1b150b9e230845d13f90aae02090ac850b103c22142839a26222c07a88a484d7105c07f41fb98c2319c2958c5880bb00b405b813700b907ae0678400835b31742bb412d8b86173429440ed8a72273a06cc3d52011022636a8352810f20dc5834001800204b44d94001825a109c19784d3000211140fd8309010e06b419a808901b207ac141826b0dbe0c8c0768285083e2672142c335088a09ac36f832301aa1b34438803905a6107c142849310310a162228619033604e427380f7096219c43fb8fd520890a0e06c8283083e26aa141c42703d60cd41aa82ab0dae1bc40b18ed506a232ec0ff82a30407076411141eb83d621044a441eb866a1114269826b0dbe0c8c076841f126d03b616985e11966058c0b98a4b1f2e206481587fe81b318642228427076e036460080f513bd03663a0812901b2414c40c8203092626e206cc33505a6134c0cd84e7096234b466087f70eb202ec0c590450dbe3f7c191869b040606aa044c08703f606b419a82d3000203b4184812d084e0cbc04483b705ce1b2c3668efb0d9e32643788ef30646349c61785e71b9a2a4c696863b20720fb414281331f9d022604381fb035a0cd4169812d0c3200042228309084e0cbc30f82470bc203640f5828304d61b7c191808903363f5c7cb834f0ffe1bcc25881090db23cc418183fb0736) (q (ReplayFast.packedGroup 6 0x2994228ca3f0a76299a217ca3b0a7629721aaca390a76293a18eca490a7629da0dec2c9037a177c1aa842f063a28d2217c2150bee0b6455b8312863b0854519889d085d06f62ef85fd08be0b24228831d149a06f44cf44518bbe114442a846b1219215616483550bbe114442a81bd12ca18a44404855895a24e2228c85506ab0b242ef845106aa29bc0de89c686ab0b242ef84510bee08542528e8105b2232418b84cf037a2b244dd42c985920c745a4835505920c745a68855842a2992164c2c9063a2154489892f178a14ec5bb492f9d5e0c7410a842f1c720c745ec442f9ed61d0c7ab8efb0bb608dc72384b9066610ba489c855063a23ee5c3853b17d9236e489853b11b511462288c0d08d623ea228c4511c7924362568880885f15d409690b1021210ba478c1d91ee1215616485fd08be232419983bb125d0d5616485fd08be0b242fe84871c5d0b2618e82c90bbe0d5429d8b3886ab0c745a742c9827e17f41648d4b11e2220a18ec2150bee04fc0be831d06aa0b1c47090750f2a010c45d81fd05b20cac18b88551a2d22ee01082df1fb10d561aa8963063a08542fb88bb05b20c4c576903d1f5922ee4a4853b11750d5618e890d0bb60d542558a92921b2a2479f84ab121a263c6064963863a2adc464431d827e05f4441831d06820b1c3ca806d01590c762ef827d0bfa352c09f8883042a0c7429d894911e22cfc59d8a7d168d252651f8a4914fa28ea441c2150bee05f4189812d0b2202b42d2806d0f290c762ef827d042a220c18e88ba84fb08542fb827c863b17f42418d4b027e17dc10a88ad1a6a23c418983111d96074c0a08faf1d520c7472048f1842a17dc54f817d066624bc03484fb0a5222e62c883468bbf0b2409f435589563cfc1aa88f1181a176c57f43558bbe263c1aa88b8925f08543ca82270546076451e48c9842a17dc6a88a5a859301c485c8795059243da45dca7714ce29f452e488396c22d6c53e8b6a827f220c09f852d0a6e2fc42968537081104fe09f88830a7614dc1cd8b830a7617f44bc485b97be12b44d347dd895e25123a5c4ab095e270a327c4af1115141e2558908827f220c2968537027e10b64ea842b895e2fc2204c4af13a90d56202844b19da141c3a2413f910614dc5138a9d027e08542fb88830a6e14ec2fe817d081210ac216896711ae291c22c899906aa2bf45cb442d827e220c29b842b144e05f42fb82150732266455d442b881204fc51382150bee220c29b8abb0bae0b646b18313062e1c8457081211026008406d84f90fba10ac2578b108857216c2578a0b045e2fda204c13f042a17dc49788830a7617f454f840913fa19fc4a48896881308542fb8aad148e09f62eb82d9143a0c4a09fc8830a6e306429d82e3027e09f45c689fd14bd09f651388830a6e306413e80ef08b214dc4c78f75162109f613e88830a6e289c25788e886ab10242fb842d097a1734215427d827e289c10a85f7110614dc29d8a9f13fa19fc4a48962827f24bc44185370a7604fc5c68aad11ee2c1c29b8b0511ed04fe44185370a7624bc51388bb06aa220c4978a270a7614dc45d8c19119212bc67688e90e961d34077819f0c9e1bdc6728d9306a604fc0ef81dd04fa018245dcaad1175289e10a85f7110614dc0be8a27135e2bcc6da894507322662579cb09110614dc579845911152bce58488830a6e2bcc4454b0b845e3aa2584ca27110614ec2fe89fd1aa92c1e2328bc8960b30645e48aff81e62b3e3008ce51ee61d1428485b119dd289e4418537159e289c6da4af3931e269a283c6cd05a2406c283873a919323245aa898f880a03cc2ef8ced0e8a1c1c4c78ce4959f24bc4418537155a36d2566cc3d09562fc255dc4af14a924be49788830a6e12b42578bde953b12bc5e44a7d880a12e422885f70856173445f831706660424579442b8bb617dc2948575085640546714a5f9792297c47b87d9163129ae4698a54931f1424212492f910614dc4e184ab134d234e2558a6a9107220c47941b188de046c0388ccd036606c487b8211062240f411448838a62220c469898e9107220c4c7853d125d263e29889c90a7a263c441c39b110529060be8a9f01fa009a4a4ca9d21c1220e44188f3939a12bc5f448838a62220c4e4853111a712bc5f242c5836a0b141af48838bee14f40be8abb11062e2c6098215073227f42ed8b17133223cc53e8a5c9107177c55d85f70a7a17f40be8215159a2b3c4b3898f1106234c4a4902f14820b644cc8afd085a2e4a57ec60d153a4012567c17d0bee08541cc89990bbe2b3c57e84af149d2bf657e85df095e238c8178b0c95fb116422588e2959f268449f88850fb225aa566cabb0a7a27f4497898e95772aec29e8970885b12f42048313062e0ccc084842c959305041a3849f053e2f724dac4af094e26d255dc997155a289e5138ab7a07a0eec3ca4aaf895e24fa556c399042a17dc0be847d00e21e541138a9f1f120794691815d1e360a441499112953f0b8480c474fa0361d3c81c4a1f866e287a549c9030fb22c8a543c4ab17d129f63ec8bc494cb17dc11b89ab0aea0ccc88949fd80e227f2531c4ab17c9292e25588e2947b326c1a84a2989562c32513c215062217dc6a8839b0241287e7b5874d0dee34e43c2c5a306a106f61cc82150bee05f416c8d6306260c5c5768141037a) (ReplayFast.packedGroup 6 0x23dc474891f097a112c3854283876a0ddc204859505060b8c0ea8bff17ee35c45e484591a72194c19984b1025204046898d5a876b102414181d506ee306409f80f308ca10941da868319c9109623280f31832317c60a86d5080a3394212874488130a0c09481d506ee3064171813f0baa05f427882151b0a3f2c2cd887d059a3a8442a8a5f11e23be2141c3770c9e0a0c2048bf10a6a1772204c38b07de0ed629a8377114d0e2e1bb84088507193c1bb81d507162f7c5ff8bf71ae20a0a1c5c377188a141c0ea864f0e0e1e4c09f817d0ade0e3c73e83b50716324408b85bf062e08446cb47938a6a0ddc5cf8b8d176e16044d5470786ee2b32327c1d506ee04fc261c5d502fa17dc27882151b0a3f2c3c980ad214a0a4c26188130621130e2fb821509e205f454f822311a20ede1b88c90850726ac5e441d583aa04fc1bb884b09860edc298853d0e0d07562fe813f06ee212c0ea84c305060edc29e864f08ca0fbc2d8c53d0a6204fc5da8a4320f22d0450f8b00876f04fc1bb828306ea212c2fc85b10b2a29545ff8bf71ae20b646b18a0b076e2c441178eaa8b6304fc1bb84c3109610b429a84af07de2652141c13f06ee212c14185310a7a130c45d85b108ca1c1a2d8c8bb050614f429884c3027e0ddc42585b10e0f0fbc5bf45b1827e0ddc42585b107de2ed22d8c0f30bb63dac74e8ce50e8a16c4212c1d90e0e109245dc13f06ee212c141853d098607542fe864f87de34722f4c57110a50a0e261813f03aa0ddc42588bb0a6a0a0c24884650bbb0fbc5c144918c9e23a2141c377027e212c1ba81d5098622ec2ee8535092207642ca82830c0233943a280f30d9a406c56a428385c60a0a248c4c3027e0dd40ea8377109622ec29a88c5092211948828b828923177430087450e861c9477d88e117fe2fdc6e88e4b078612442f448e18c021d1438380f31ee616c4212c42507061452462d10511ad22ee5f88c5f122a03cc2ed84651eea2cb22f4c09b17a50a0e474891f1232235c2c0846f02020a0c6fa44c3827e0ddc42585e903ea130c53585311b19130e09f85e903d20764261837706ea075442585f902fa2314298890b1176176c2b783b50716047418a833311c2339469c80f30af22fba470c8e509562412462c377027e075423585e903ea07644258acd0bba23146898ce4918b242425588e88bd3130c882813e88d743045ef846b11d10dd62fc85d502fa182c279856318da05ac41390a91cfa234483783750d8d075608d813f02fa17a40fb88c500e211dc0ad839703aa1ef2462c13f06ee212c8128f0f1921130e1bb813f10962314298853d09862e72462cacd0a6a25822f4c8c500e2089c10885e8918b04fc2b7813f0a1e0ddc812884b8baa05f427882151b0a0e6c1ce8fcb188e212c46288d10ac621542cd48d183ee07a4013485585263cdc42a894c918b05f46738e7d03ee009a425c2151b0a05f45a2908f10964292443cc7d06c521f62fb90a5102642c21bbc3f507e20dda413c5d50c1613cc623470988c23c0a1d1c023074519ce43e84af11990dde1bb8673027d1b6e0ea834686cb127c4d942c399a605f41b28d31058519ce8128f0f19ad0dde2fe813f06ee171667a838d073d0dde67a8f2d00a20e342e2848d08d20ddc3399001190e324a1bbc17d19ea3cb4028838d1a8e175427885f7104e311c1bb843b062d17160be811b03aa42d22c7caaf149d16267a98fba8b0f3dac3a686f70e8a1b7c19b878b1ff640e225cc885095e238a22ece57169d0ab61568bc708b22392156c465089623d213ec4af110d04fe13e813e837b0f4404d419d9ea6311a09fc6db13261b6c09f819d1ece06f45868b1708ba12e42028708837b0cdc26a82370b89067636d88e0827f06f429a86db027e17f40ce8b2f0b1e23140d2c90308ba238a0cec427037a14d436d82ad027e23445918c3910ba217c5b08b9b17b20cdc46289030ebe43ac69c819d034a16242c3898a91a31b6c4688f6711c2292c3148a2891c30ab483648d1837a14d436d813f118a23ac5be48c580e242e42f441bd8db606f445c48c1895a268a45dcc3f095a276236dc52d037a1b6c4df84af17b51b6e29681bd095a12ac4d145e980e205f423b87bd1999130e2558b7e855b04fc1fa82ac87ff2f4425489a0855b04fc156817d068242d2156c2ad027e0b1c1af80cd03710ab645d813f02fa0ab41ff84c2855b04fc0de82ad074a2e9407c82d920fa175c0be85f916421b6c07e8f88855b04fc1f888bb027e17f416382ad0906130c1a0817d015a3dec06490ba89870b1c1af88c121720a7481442ad827e06f416385f902363d8446086db058e05f447087bd015a17a406488d102aa013426182ac918305f43de835e91771a2409f48b994c630c21a7c34f1835177e2ef831687ff0d041ff80ac913b187c7fc45df85b2048406d82f48b4b2e2c2258b7c85932ce429d8b4e837b08540de813f0592177c0be85a507f23eb2441c8c50a762302440c17d0b2242d242ac0511e25177e1cd81bc859308547bc8b45059222e4096442f9f1628da1ccca230a7628aa13ec3f5027d06f609f827d07ea06f213ec2150bee05f416388e120ea1e54021827d059222ec8678bcf03f90b26163879502fa220c0368341015909f602182150bee0e640388999117607f20dec1bd0592085413e831d085e))) (q (q (ReplayFast.packedGroup 6 0x293c35689a0855f0d9c160856d0b420b0c1578a37064615d42d486331cd61142157cf6b0e9a1bdc3a186cf1df61d143668247084e14446968f7d055d0d9e09f85db144222bc55f87d91515042e09f85fd081223ec18e836708c2042a1b3c8cb027e14ec5dd8ab909d61784567841b06cd102609f85fd08ae04a41c48247084e04fc2fe84c3081211947b587450e861d343668efb0d9e1bdc21788b50a7a193c5b4442f89860e242328f6b0e9a1bdc3a186cf1df61d143668129048e109c2d0842f0c9f34b4157c32307da36747cf818d017609fc15786c51fbe193c3ea87d310d9193e7ae8fdd0c7510be1c484c3081211945a7842f0a233dac3a286cd20a225ea232c13f15662afc29e8ad9083b04fc2884409800204fc2fe82bd05861e6445a89b70a7a2a1a1c4c13f0712102432788fb11b611942618bad0a7a315c5098c5315ba17f4595822f083a139c5e78f9d16363aa2327c409071610241c484270986145c09f85dd0bfe139c163834b0152084c7d645ff8bba04fc415864f0ca60fd42ff464f954222bc3f887ef157e2b5c54590eb0c521d7c4c68d388bbb04fc2fe810b0a7a19e456c8a1116523bdc7ad90fc881304fc2fe810b0a7614f42048add18a62fb45098b2b18ae1184117859106ee10763c68b6a881304fc2fe810b0a7a14ec204813f0bfa0e24085853d0a76145c20e88f30b230d141a585910d11107609f85fd021614f429d841d105617745b48ad905022ca22eec41d0bba193c329c13f0bfa042c29d8b0d05020b22327c13f0bfa042c29d85ff08e63b2a2ffc719050239ac59145dd827e17f4085853b0b632afc288c4ab07ea2b4220ec13f0bfa042c29e853b09ce1ff45f484ab18690e261c488fb063a14442ff8461175a2eec20e8a028a230c742888bad0a7a315c25583f51871144609f853b10810e2e26184bd22210e2609f85fd08ae0e2409f85fd0a220e2c45a4511827e0d121c5c4c307160d5655783548717130c19985071b4e0e2a283c13f058e13d46df8f6b03b21d0c76e822289eb2afc26cc4af12a9130e09f85fd0a7622d21c4c13f0bfa0e2445a4399895e24d21c4c3890a760e6425ec46d08c2238a1ccc53b07310d265398ad917d20d244874399827e3dac3a286df097a250c51089e321fa0e6225ec13f097a0b3c2ed88571ee512f67b587450d9a22bc55f80f31b790e2609f85fd0712115e22b88b488b317f408544578a7614f4204c46108ce2fa41fa8bd8871304fc2fe88b5084e14ec0948517027e3dac3a287430d9a1b7c367838b06ee20ac69c8755074e10241c48398881336fc76a82cf1b7a32c43bf86a7032e073c7ee43a795162a84510858713d10e2e29e853b027e17f433c8ad9142243f45944389850228da1bbc17d0d420b1c44e90b306bd0d2616787e885c713d41db42ad93f214d450442839f7603fa13ecdf71bf907560ea85311d6d0756522853514f104fe1bb813f0506075463681f504fa295429884d914a109f609f81d502d609f41418465055a0b8c1c785b085c713640ea42ad827e07540b58c6d03ea0ddc14184d914f214d41c78a4483ab09f414181d506ee04fc15685310a7a0b8c1a482d920f2422c5a88ad513462fd46328bc6869329441c58a3885c70ab413e813f0506119417182d903ea422c88285b085c70ab429882830c9e12bc4a042ad84fa04a409f82ad05b241e40fa85b320ee283c844861f1e2a013c07f80db201a404418b42ad827e0ddc0ea8283098629e429a8a4507de29aa13ec27d09b20ab429e8531027e09f40b58283071e0e9a156c13f04fa05ac63681f506ee0a0c1718a790a6a0e3c1a4427d85060ddc09f864f04fa0e242988a51055a23921c4ca55055a23a213ec64f071214c413e813f055a04fc141864f071214c429e83a709560fbc53443a791aa290c156c9b905590e26327813f06ee0a0c1c48535074e22940fa88c4874f04fc1bb82830c9e0e2429a8349074e0e3c09f42ad82fa07d415643a7827e0e9c14183770c9e04fc1c4853506920fbc46943a782fa07d44dc85b301f214421a4c17d148a0d2446b438982fa29e448a834983ea26e4156c5b3141e03e41a4428383aa04fc14185310a7a0e241568c6d02d607641d38457076a11621d3c13f097a0ab61c48129050614f429881d506ee04fc3278457055a0e9c56a8531205e268a1d3c129055a115c07987d919ca07648828b0087131024141853d0a62075409f838902d60e9c22cc38f16fd0e9e22c816a8713102414185310c9e14f45bf8bf517de15e40ea83770b2a04fc1c7853111ca14f45bf8071027e14147688d7b0062018c32b83a70dfa0dac1c444098506102426c813f02d613cc854838f18da13cc29e8531094e2e5471f8ce10532327a26cc13f097b05ac0ea845986e2313c1cf44098506193c20483ef0506193c2988425895612bc4df44098a6214f44c8438b9b0a17dc10a90a502fa3a84189428383aa0ddc09f8c19050631b40ec838b076a2ffc5e484590f162c421dac0f308ca33921c5c13f050605ac1bb82e307162fc429a838f17050e2e0ea83770716112c25789ae87170a0c09f816b06ee0e2c29a83b5071e2efa1dac13f02d60e3c09f8c6d03b20ddc3c58b0287170a0c1c582e3827e05ac63681f70ac639f4279860b03aa0ddc2ea817d0bee08546c2857506e2351c26c8a411202) (ReplayFast.packedGroup 6 0x17aa343cbb918c60cac33c8533086e316a341c9db095e2fe2217c42f05f5199e25789cb0a56274a277c4ef095e399a1ffc9b507fd194e8518d468c9f20f427d8fc28c5341348948b328bff076412b45fd867635622eec4af124d16962568bc2844b08942d245b18c1a1c422cbc1811eb916262c480fe8b23165476c4397872e3afa2c2c899126e24d2288c28f042d0a560c08d06834f069c6dd829516c1141e278902488cb0074232440785c6101a185c60b0fed0916185824489ab15a484044c38bca199a233c2d91a2d064e0c9908488cb005c862445b831a408a22bc13b18f511467d29098834f25ec44281a71379112e0238ea685cf3b8c1738467140d10de27881f51ebe1a1c217c04f18ed10b6848812305ba165a159c21305660882049c5730126350a215c2130566088a212c8311f8e0ce4422862915050ede1db8b9108962e1a20ec60d1012103c68d440985b217dc10a83170bae047461b8f88876f11542308bcc874f3d8c62143999d7e0e62146c20f0446089c0eb828d00de0b2a0e9c57303a50ca62578328864f0b4c1934399a11a00847d0438b83ea4412136d0cb121d074e19585d703da0af437581d304d90e260d9812486ef07cc07d8c2486ab2aec4a24329865214c480e432993aa14b44e6410b82160fbc0ea810b06aa0c74627832886ab0c7429882ad884a0ab21a7c32d057a1e62194c537132d0c763a5885a85f30b3c54841359c2204d46ba42c998060d3a161d01b10e22a2a02ec49900b90abe17f8eca850310dc55141a5965e0692060c0c1011e0bd20b1c163058508de16d82f883ab0fc4085c1d5046e042c14042378a7a075429a810b13aa14f429a842a83ab0fd447685350a760754085856b07ea22e47878f1483ab042c0ea828107ea23b40eac1d5021608dc81290a8855b23045ed4281855a0ca20eac1d502160a04194810b055b264429888a685030fd418e41d5863a042c29e853503aa11841fa8bf083ab0a0418e810b07ea0752140c5350a7a042c216810b050214d429d82c917ca0abc15642c999d20b2407a82af13910a0629a813f05010d2651c84ab147d0ca65bf853117050c76476810b0a6a1c2429a810b1b1a042c11b85350a7a04fc1408acd055e0ab4164c5e119d236fc30080f50e8a1d34495896d12fa1b7c37b8714855b042c5f78b51055a0d5458742af9b7e07648394281958212bc4ab42378a6a14ec4bb41f78bb6189a085c10b1166042c3c881f7055e27e451c813f15560b240ec887117020a045c341f782161e4411b82af0a7a295409f8ac30216269c87881d903d207dc2568bdf09e236fc222845508da12a45e488e917a617d404d81a3192204647f142af855e042c0fa82c8855f042c15785fd027e0c7422284f111fe12bc44b8837076e0c8e2638734863b0e64257831d129d0abe09f810b046e14f4157431d863a36fa157c7dd08c20abc18ec1d921e10b26878810a855f36fc13ac4af12b108de08588b302163cb40fa82af0bfa09d4157810b1e5a08dc0ec813f07ea17d422285fd15a6407c22d8b6514da3f342588109050a26ca157c10b1e5a07d415742c3957a12b44a842af846e042c79682af03b233d409f85d5068a0cc4800867d058629645268a3109aa2892161cdbf15322a0c4f38587158d0abe0858781055e18cc161846111d90b0e08582af0c663cb40ec813f02c636fc6fb42af821608dc09f8331068a33d4800881e85031b2c64c90fd15f508de08588810d45058e2578e428217042c09f85fd02c622d433c853b0a7a08dc62b8c0f17d22b6443488670502091c1578b6906720c8c18e8754855f2b6419682bd095630d431b887f14e632dc3cc890e850304fc2fe8163116a14ec29e8c57021608dc2ee4163821617f40b1827587ea352a11bc53b044b11542308bc482c7130c0b1856d021604fc1618225157e23ec5e282c905820ce419182370aea0d9c5ec42258986429c085816309860b0c20e856d048e168409f8577058218043a18efb095608941918d2d0aea16a43198c3310be217418e422587ea2d820b1c4c30216145c1128275027e17f424482af10560ddc2ff8349046e1d5425882810652066c0b18b228693220c3b98aee855f04fc2d842758986089413a81290a2e0ddc329813f10560aba13ac13f09e90896112813f0b22139a112c4c3027e042c2fe822504ea12241a2882b1d9509d62618225027e09d41bb882b0252145c1a4437796d6314c5098b2b06ab08bc3c643498ca60abe257896b0e7e25ea13ac3a715b90896261813f021615dc1bb833306aa04fc27a82cf0a0e3dcc47d80f510f5042e1c480010216089409f85fd098622d429e8461055e2fa2112c10b071200041a4827503da130c5d6853d18ae15b41124275827e17f445a84c302160e2409f853d04ea2b640f68ef70e861b3c1c5431d8b0a0c721c5c13f15b2176c28b8b2905a60cec69c83030aea07fc0968f4905022da213ac34902160e24000856d03da08961608af104ea02f40e8822486cf18cc2d4434987120004085817d03da0bec17980fb12d10c7677b874d0dee0c8c1f68d9d1f3e063488042af8bae07b457881d305e5042e08582af11f60c7446d8367027e0d2456e4367827e14ec55c83498bc20b3c3f642af82160e2c2ed810b071204fc2fe84c3055e22d429e8348855f0d9c15785db11c6)) (q (ReplayFast.packedGroup 6 0x50e05183f1028505762ce80ec8287053c0ae832b08ce0374070819d199e050c0fa90ff03a5086e1e9865c833b175c0a781f502ba17e4177832b0d5a0c5c10a846704320c5410d85c7015e06720e9c13f0542074c185c9d7095e2fca0e9c52b0e3505760ae832b03a618c44d9883501e10af6235891c854330ac5fe424f9d7618020a7c32b05f6053c051806b18ed053e1158f490b861ddc113907d056e0e8c7a482db057a08f42e68525190a03c60858e08815f20d44d940a3829e028c057832b01e209143cc84730366087c10e82b70d42208c3cf4245992601cc02082fa829f093c5e780a306563354122814f05f5093e3db80a28183110470840a3865603042e482f301461914060c24f20f2093c05785f905b203041508359062e0cac3cc85d7042a119c185819c86b30cac3cc86c4854302bc12785f9018218dc15083591abd0a8612780c1015e0a842398ccc854317e416c907d06561ab410c8316849f093c0f6824f01820cac3b682a107f20bd416e82db0c6e02bc1958f89073a10da1fcc0c105421db4127832b0c6e02bc0f38411086d0da61ce828685431db4499424f818202bc127882306560bec31b841107f1093e15b832b018203c441180ac8183093c06040a3814619642e382190541030605780c103d717c43bb40c183d6358c06040fd904a0d6a060c0af03d60b646038ba520fa175c21680c1179e3c9c07e801f0741030621681eb015e0b646038ba520fa0cac2eb907703ce12840ce84670bb2046c06082191ad617e4332851b1b2a0e0425190fb08a63ca41b444a1815e17e416c832b20ee175c60386650aca188435790fa886335ac158442d83d641f4057832b0812085400d85d908cd07ae3bd81eb085a1abc195822b03ea07b40f381f30cda43ec21b442d9ad602bc195839d085a0bec17a82dd1f1110b605781eb0823175c115804d05de079c141851f04510fe6195842c878b31dc00c83a087473d2411382db042d03f62fc83170392365407e852707410e263749031023d044e2d483f902250d6e30584f905050aae27c84308507359c2088026848b433c1224143842a1282092c91d0a722442057c1250656050c17d85d71e921734057860b0b8641f441182db05560f4c14181430bae3d242e680af0c16170c2e7834f8aca1b1a141c32b02860bec09285d71e92173402080af0c16170c14182dd0b9e0d3c0b6830f8a9226ca0a1c125028603246494143824a050c05741af81060f4c1cc4143829e07d42e08287065607b40f3821b0086050c411839909f215941e9830e824b02bc19585d7035e049411580af03ea0d6c1959083050d0d8e2b28d1909fe0a6c2ae435b824a08ac0f681e7015e19fc27c8565061f19740b0823c824b0494195830f05f631dc00c839e861f0b1c0fa830f050e02bc33f84f904b61972187c3a3024b0494115812520fa3d2416d85cd015e0af415b8feb044e085c33f85250abd0496057832b0bae04940d7c6350d6504960f38377015e0cac0928229061e0d6c36a8823035e0e64011836311f20e244588ef1053a03b21c4c21301590d8e1e2863e86b70cac0f3830f03ea1e54143430f8c62333c38e8436824b0cac10c838909ce04941ac84dd05de0d8c0aec82312650496273838904320574177830f06b604941b1c1f50bbe0a1a187c4e7015e182c0ad832b06c6049418788de89cf0e24057830b09050e26057838906560ddc667882307322ec468c43c58b2634621a5c59d0ab10a6e14c823c83ab222c4428537111903b62ac855b01060ac2057c32b01da02bc0ea8bcf048b335417d40af815e03b419581d5219e0f120eac1d5015e03b427382c704520a6c19580cd015a0d2c00d846683ab2f3c07640af81da0cac0578667029f18d4195821f0bd60da41b08f6f104634c434440af81da091431a832b15622f3c88d814f015e075470442458c6a0cac17a85c31eda09140d9848309b90916195824506c5199e17d814d078910b67a482db085913767b7870a81db03b426e87110d0e0cac31887771e9a170c0788c9305e5170619587bb0eee05442e182f489bb03b438886870d4e18dc0768711065618243bb871d199e04542e085c305e60bd40f981e701fe10dc06e84dd20b2441a26ec4dd093e199a388c0ed0d4e0e24341c10b0d051a9e07689a48ccf1c4433386a68e23309c5fb468782161a1a385d03302b11c26011801901fd1c1e63b82fa8dab0cac3cc8483024903b608580ec8d8b0b643564143974a0b642fb8143062d177e2fb831289430cac24bc2d90bee177a122c2f5048a055221bc2290c7e0d82216d11f06c1074e1b484a106c104362998539117103c631b895c81db03b424b80f1088a182422440f187461ffc07883a3091216441958437021a0b642fb82150bbd04362168e150a723044488810d15b503c61d184890b222ff448e89dd01e2379c86381d3142e2cd41218b0a8b5b2ad42958ab287470cac38e87770b860bcc17a81f3074603fa24bce09090a1eea076c6c507121ffc36286d50712125c3c885ad095e03b22d6c53917d5125e0d685951a7a125c143431b8b5a12bc18d45ad8b5a26a236ac38908e311c44ee438986561e6431b903508fe447410f83888d8b3824318832b03d6360c1b446ad85e60bd40268f248d4f2fbc2958be68b2306b42c846a1a0fa087c66645eb829a) (ReplayFast.packedGroup 6 0x3ab20b0c4f902c2327c2ae410d85ea20ec11040938a3a031a036c0050c3201b40fa80930fce0c7408688ec8127024c07840ed828243fa049c00500da024c30f82ee8127079c19784f9062a085a036c00500da03b40a1809281db042c30c87e71c1101b6002832f0c3e01b417b85d70b86173c2e68613062a1b1a048c94b1e3a08aa029c053012202b47f6822a80db050c155806d012700f41a28595012501b614e8143069e03b4036840081db001415581430c3e0cbc14e834f01f603e40768d6b05620c8e1918220869f06ec8488485089e20d41a5883b19910d2e1a2839686473fb417a429d8556001430c829d1c2e1c241d0429d81e231b414e431587aa26ca076cef101d90a76155828681db187c21880ed053a0d2a155c143000a18643f382ab068a352c24182fb807a3b2a155c143000a18643f3861f05da0d141978613007a03c42fa85d719ce40fc0a182ab02ba03ec07e823b041e0bd4110900700da3f841f342f5819e0b2a0aec4691d950206158815d010203b2179cfed04410bbe35783a106fa2372126cead1cf609346d942c9840e34cc1114245848a081c1bb829d04410abe6ba8e611c2242746d640af868a23f415783451d962b9441580af0a6e3e9c55342bf8c5e1f9a15ec59b01020d1443787c1102a21d44398ae50e91024e766809309560f3c6b98315074d024e0498d711af909b627f821b9b82086a122c0a90b3905762ca82b10aa6153c055815c846f13fc1d1420785260b2a057c0af105907b62f38627224e1d6a057ca9b06762a14575409397fe35945fd4005800a081c0f682370126091423f80ae835f12043034093800a08dc15e8005046e081c13686eb0b92175c33e85730b9a06bc46e8005040e07b437585c91ad208dc33b83991a32024c2c94207800a09b410382370e0a0af201ec03d095e0a0215ec10b0565081e11b81af0f52081c1cc81e706c50ace18d90a306860e6214dc47306450a3e53a8bfc850320c47e3833706722a0a136c005046e09164d990a30fa20e6211bc1f3194508d61158511044d081e30582fb05e603ec2e785c30b9a081a10bc5650cba0a6c2ab42078bae06bc1a741fb897214dc248419d923a29ec48b416985de07ea09ac1351d95029e48d88bd123a22543a48920800b00141f7816903e6079c05382f505ba0d62053c169014e001423a81f301fe24c4070819c83ab265c18e852b0559069e22f8eca814f00141f880a6834b242c0d2852b08d5068e0d189170a5624720d1c53704d9029e0a180a683430af4295890b122d029e31c85d7014e3822092c2ff024905a600282fb05e608dc21787070b92170c023806b02d230b411582bf0342181430b904f04e504961a281bb024905a603585cd1ebe050c1a285c3037608ac113828f042e0e6c84881691992181c17f845f1cfe3b7c7348509034d05a6035822b044e0a3c0a185c3090e3db41f982ca829f00f457284af084904960d38e6082470b2460f84a51871029e208810a800b0014064824480fb0d9409240298a8619e2002c143068a00a4009801b014e06dc07f8004805300a40f6841f0e120e841598207045500a6091807d00520bd42e189ed00520bec17a81f31d7e1724091807d0bae19f40a181f5068a053c6a282ff06d21124765414f85ba047a014c02903ea10bc28a4029824601f430481430e12048c1a2807d0bae00a41c4816909ca33640a784490822042c5728eca829f175c0a7402980fa0fd4014414fa10e3cc47d08d67074100a60a1834502463ec466482ff0e1201f426981d5002a00a40238fa10b8608d422481a3029d08d67348e191afe15f40b6881c83ab0fdc07f809701ba075440e8449198a053a0dec62f1ad1048e03e84e300fa08d417d82f503ce07cc16e8027037a0c240918cc32146053a0dec23505ea0b7417d81e703e6009c03e8489023e330c0de814e846b01f41c283092122050c1a282350c8243d433942358bae01f41c2862f0fce0c248488143068a136c140823521ea18841ed814f214642ac65e83f8850304540a182808823182c56543f98b9e3e821e2c59502162b940d68ecc870b050c1a28fb1078a042c57290f507090f1603e85d70c16159427043658a7a14ec48740af8c5e447203ec143037602bc05390ed048a1e94002c00500fa01fc66182ff02921d920d0c1430c7235a2057c0af06ca068417a85c30286181c08583c4834320ec0a1810b03421d441e2c469068a3b2c5548e2e8343050c1a2810b0376175c7d88cc905fe382411a81150f8616541e281f301fe3d4c7dd85f1089e39a47749061034215e4896435986b226ca1b2c3d3091a045447689970a720c72057c365015e107a1e9c485091a17c47b6436586ca07cc0e982f501fe038406e830e83a73afc6e081d2878f364427c8b6d0b1a3fd2140c2810a5e20aa1d1c5611dca155a1cbc2ff099612dc773436585f631dc02082f305b617341b280a9047a321464a822686ef0b2c6804365815a3154115432b9ca22faa0e9c5cd04363afa0a1c1d30286333c1958e0886b3428c3e88026865704fc0a143158af630ea0a1c14306ee0cac4118399214626ca177c3c70a6214dc62642a1847a0d2a0a1c14303a70fbc051414f9a4212bc56f41438286053c19582f505ba173c0b6819d899e0d920a7c32b02860bd40a781ed174a1db40f983970145)))) (q (q (q (ReplayFast.packedGroup 6 0x50c59090110bb1030616c8313028616cc81e80c081fb428c281846281db090481e88bf03ad039e00a811d0db61a3a070c2111fda088a065c3d521c1030618b833f0441024616c85d7106a0f5417b81e7042e172c2df854902820242057c13f0009029e1ea81e7042e26e416c85d7096a105408b8091a01a1144361406f9c663bcc036c22d02be445a034c95b095e2b12033c4b100a715d4387403d906a0c6a00bc92d095e2832002c00507e2005a002c01707ea001402986190fce00f470b83a480a703c4002832f002e0f1c35783a1004a08da01ec01707e2005c0028619007a0fd47a6403d8286005c1fa834507a602440ae401780a60ecc02980050c32187c78a80170e3e1f9c0ea4017802e0fbc029401782860d1403783c500de014c002861f1e2a050c197801700d200f48038071012206ec1a2806702822d8c0d1812480cf06ec0a48ecb034a378c7638421135100f6002806f002e184c2eb806705d600f42fd84cc807b01bc00b806703e6079c0348053000a0cbc30f8143007a19a40ac900f1296046415882a0807b050c002861f1e2a01bc01e8069068a06ec765806d19920684092406d9fce01b42e5830e80db3f9c002806f002e019c17586130bae047c20985d1087e38da034c053000a01bc00b8143065e184c034848700e2019c175806d02aa252c78e88b080db17ec2eb806d0b9603b44d9406d81ce1742034c053000a187c78a806f002e0f040a1805308ee02441a28069018210d44d9406983f60672033c005065e187c0a1806c802f050c0298345014e00f400b806700e2069a033c06f002e17ec053800505e20bb419786130c3e050c2eb80cb0376431c848845f00ce33241a585cb011e43fa00bc7b702860014197861f00de029c1788069002e03ec03385cb0b7e3ec407e4069814e001417882ed00de187c197814301c203e4057850100d1038686380ff00ce036c07085bf01fb20d422940a7800a0bc4176806f0286014c30f832f0c26175c05384870bf601c4065c0f901f602bc01285010ba223741ea8418815f020403340a788ee431c1e082348123053c17f406f81e2175c002861f065e050c029806f0122029c0f382eb03e603f441280af0cd2252c3de40af868a117c17d40a789f2209417b80a70219024627c80050c3e20940378053065e184c2eb809103ce07cc17580fd090e01c405782290d4a156428e8415136502be27c86130c3e096c7f685591e3a055443180ca8123001430f882500de014c0a1832f05ee0b7404880a780d6074a048c0910736049c0aa848680df03c400282f105da014c30f8f15065e184c0a185d7104a13e414680a7021a01c4037833f037604d4035895f08be02ba09acfed059504361158fed217d029e002832f05e2050c02982ed09f20a3430f88250c26175c053806b00e2257c24340a789f220942eb822b044e0e6c7f584870ab2157407c80fb0a46024e1bf802680d32374034809280db0bdc2e682db00cf0a847f6810c80a7014c03381f500da029c143410d848a1134110406780da019c02980a786120e92049c5590d4a0c8a034c55101260912033c05302860d1403483c518da019a049cd370b3a082c0eb406780a60014197806705ee09b4891406980a6001430f8287204a144a033c005065e187c0a185cd05b60a840548fed05921134111405380da001430f82bf00a61ed445a405380a6042c03682bf00ce07d40f98069021a0e52034c005065e019c0f9861f1fe6019c03682bf000a014c17586130bae024c03480c9014e324a034c067000a01b415f805301260bac30985d700d2029e33f85f506fe0a6a049c10b063501a60028143068a01b402982bf02162b94033832f03960bac0f981e705e201a430985d71e96105433f8cc50282030406580a680d3042c05582bc80cf01b415f800500a6042c30f8ce700ce01a40499123021b428c18d406986e60e5400a816080cf01b415f8053021601a4033809385ee173c16e90e10635019e03480050c3e01b415f814300a6042c572832f068a019c80383e680cf0bb430f82bf065e184c2eb806701f63fca033c067008e0f9a033d0c7048603fc06d80e100ce024c053406980da0afc029810b0106043409a82f7042601a41074213821a01b4029813505ee0324039801907ae24f433f4135800a043402985d705da010441d80f9026a19fa086c06d00a6043417b82dd02c1083e75f83d1063505867a590e30cfd04360418005028601b415f805302160cbc176810d01f203ec27d831b2146009c10781d70482088209ac6130bea1074451410d8c3e339c0858ae5068a1c241eb81352122043209ac08f1989043603e8067826a138c87a4053800a014c2eb82eb03ce187c41281f306b60cbc33f816080a71ce40a1800500da0afc27c861f104a0cbc30985d7021a0bdc2e785c305b60b7436381d307aa31a4033806907b2014a033c8b5007a019c11d8213047a01141158f1b00fa047c661423d868a3b1a11dc03d09f2134c1a2823b07be01141108fed1e36047c0a482ae847700f427c88250a82145c1a280531d36401c126823d053241fa033c4f9104a0e0c029806704761a9464a8558847741fc1038222821b050c002806d09f2187c412832f0436043407c80fb004e08ec7c8410d89f220ec086821305ea08aa086c83b05e60432126c24d0e5e) (ReplayFast.packedGroup 6 0xc7487980910b9a06746484091936618340dd856f1b920694156857b0bc639f4002827d0d92355c2f990e510b2361c65f81d905460aa4636811d01221a320eac00504f906ee30c813f0375074e0e984ab095e26b20e9c5a5133506ee6f58e08836717bc2fa8488835f1614466898701de28e2078c1f1215216fc636860501e1064e05b8a2c81f335dc524408b86da1bb4211808a818f0b4c51540a78a820f2a026ca052092436c00280a706ea0132053c0c721b6029c0d783a4818f158c27990db03763d8406381af054102be06a8499032500760be801d06823e4200ec637056a03e400e80af023705f4499401d800a013400e801b01060484806821681f318dc3d480f912660d8207cc0f902361ea4162835d015a08441f78fac81f31ea407c82c506be0adc7f0411b823606cc2398fab02b503e62fc8637056a0b140e985cf0b76173407c866b11f1074e2fc82c503aa0c4a0e8cd89166507362f383031f7a3d920e5c22f10c22cca0b0c989095e2dda089c6f70da61b9431440fb8ba20734074906e810304fc0a1406b8aca020201ac03501f6327a032c63700c90136026811307de0fc4667813f090e117c0e5806a822704fc6678489089204043a08de680d741242c8404d820201ac02681d306823c02035c1e703ae074c31b804d199e0d3415a806b03a20c44390811303c901ae0358637056a0c44090802102c1079e49981d70451079617e8dd91bc637142de8ddc83af074c02682111e01074e66781b5827e3822089c3e51fd5013602681d706824192026c1e503a618dc0da81d7199e01341ab8886809b18dc38085f70226085411081d903fa012400a804d024205b466187f9111a342443c888f0f1621da0dac1d70682074c0da80ac83cb075c1a08ccf216a0a1a0ebc8c903a60b140eb8073002a04840ea831083af074c66781d7058e0a1a0ebc637056a0b140ea831104420484010801503f9075610880ac83a7333c2458ecf0202379c0e8c13f0e81072e2ea85f71d4208542788d851f962862053c5c5014d06ee2b48e7d18da209c7e8906f02d5029e2b48e7d058e1a8c0dd859f195e2cdc10890b9014e3eb20ddc4f309a906be499821509e217dc2ea8d851f963ce483a88d106e205ac28690a511f1069e2798ce0834b17cc3028617105e339c30784f10ba6085479c837111a1010e021814b127503d64e880f514ed06761c683931a8d03d607a8bec823b04742ee8a0682c307f4111415d8c1a08540ae872121fe17cc2e985cb0b9e28620aec2151c420c447bf812c82ab19fc83883e6829f08547104149809a07f208ec4ab1249031e16f8fc8803f08541ce80c71a8e007c0f240919fb60744189401f823a3882009c013003e0242089c02105be08347ec406f80de338437285750225019e6c580671a59050e0a18537063a0fc429d88ec828b21c44f041438a7614141f78458823f0b4417c41178cae018a08acefb0d9e130a089c7611b1504362b0880281ff15843b740fd949e3d7455f40fb8ac6130207cc60b0d8d03b62b38c4a81cf1b7c59840e18c6e11cc6f440c19f76124a057c1b306bd029e814835e81270c1c70f408187aa237201ec3d504bd001e0b5810a800b001c01e85f50286001416c8215062643b400382d9028617d410a831315c21024060403d800e00f43f385ef0f86186400282d9042a38847b780db028a3f6201ec0070286175c00282d90bee08541898ae1034a00f44dc8a9f018243b40f384150c9d00f60d28143000e00142fb82d9042a0c4c7108ae1066602bc6b185d714323f6424b87211032172c27484f90036005430f86190946127c576903d078612c404b81b7022622ac040803d16dd0206315857908e100f650a8c631236276c1548d98800f024c002810d000e001416c80e10126050c0f98080800f00f4070800505b2024c2f881550422050c184800702c226ca049c03d022a175c0028d6305b217cc07080a7137206bc07c8deb0c0e183c0a8903f138a024a053c005014e00f40ce80e681c300f4070800481cf121484940e18be638747b740a7800a068c01e4091872a409a01ec03d015e0fd4704403d800a0b6405785d7007a029c04881e703ea03f418d40918122001405385f9007a175c00380c10c3e184c10880e10e12039c2c48117009e112a073c0a7012200142fc80c1042202bc16c8143063620241a3868f01b6101a070c11f0009029e057803d012203840fa81f305e20c6c159830b0656029c45540e1815e03840a440a7814e069a070c005012202bc01e8d6305b2050c1c581a52146038407c80fb01ce0d0c01340e7841a13dc07681d704423e740ae40e1889212242c840a781fe09ac65e90ab09620f0c18584af1cb6276a048c005015e16cc0fa814881031c2407380fe807b15940a180051ac602bc048803d01f203ec040880f029e086c7c480e105ea088a048c0051ac616cc0f381a501220f5410b85cb0b7e2f8c0534149861606ec257814913b906ee5f581a78a562ff20d2c0af0635024e30b90fb204e024a0d1c5f3034318bc302419d800a0b640a185f31bd606bc30c86ad202d058630c884f068e10d4347411785b2175c863811682bb0cfc1884155800a0b64060831705e21ab20a7c20d04220a820a4c9d70a56273a092cc6d0215011e02380fe823f050c1a38b20822f118c1c08806821b)) (q (ReplayFast.packedGroup 6 0x36c33a80f719ee134c2238e950782120c3db83a501bb18b43f340db803637643318d0481a3006c6ec90451a7e19ea02dc01b1bb205cc06a80911d2a27bc02d40bf803637641ee804f9a0a3692023c06f1fc2006c6ec868b0d7e011c745904f05224482023c01b1bb203540c4868b02ce123c0378fe1017e024405d804703563a3c14b804f1d2a0de41dc8f4b191613e41d0404f89a6013c26b8f411d2d02fe0488293053e3a2c0238e8e809f006c6ec804f1ada02dc047c45700b70f64748404f8336006c22281571c0a376406a8091077e3a444f786711faa22242138af4808f02ec1864041893231d2015c3bd029631aa00dc01b1c0a036c67e8cff008203441cf8f3d08760cfc0be802a80830fbc000402b92fe089a00dc04f1d220004048804100460374714802b003635b401881370caa3f5444483ef0241006e0008041028200ac06f8023002a006c0108cfd19fe0eec7838f0906123de414184f1116900ae0278e9100560eac74a4041809e3a440158e95008e0eb402040478212023c71480bf008e01060208d6c808f39540278e9100563a5400084d30122016c094815b0cb61a7446380471b4902fe00080bf09be3a5a05fc08f1c5200ac74a8091017e073c32d812d1ada05340a0412d800202440378cff212a36942728f8d1ad232d2020c041025904a6018904081a3001425d404f8252013c045c3e31b49013e1b883b301b6381406e8e29031e03440158e950002134c048812102223f7c0e7869b0cb6231c72a8cd51ada0ec484a402b99fa33fc0a7813d00563a440278371025219b406f856f02aa0e842788d66805700046c78d6d029e369401580b10122138c26d8e551d2e057474983e906da022c714816302be1c0a0b1c0dd1d26426c1e4415f9e76239a045c17501150576000813d0cfe11cc0a0414f80de00046c78d6d012233f467f8f8d0ae6053c739802f09c6136c1ee84e11caa3a5c749826704c602dc0c683e900f63a2c74382791fa5053e000806f1f1a15cc67e8cff04d2138209ec00108fa050209dd09501621b9a09cc277015904de6b6809100c504a60028b5c8243109c1cf410386da0e1a048c0911caa04e40908d6d1d2a04ec6ec810300de04a409b81b682070fbc081413981223954094806f026504de05181008243024472a812900de0484099c4e3037104861dd81331d2a04a4037883b00e6376400a8005025e06bc702846d02420c243a04133825204cc6ec83bb107504ce0488e551d2a04bc7958e0482631ccc11441038122395403781290371024603780911ada040c702813302563a5427e8dd8820702446b6812900de040c6ec81391d2a323400a8f34820702446b6812901b600140814091833604a402d8137027a04c40488dd882830014080412d800a041208ec1411c0902461378e9480df033c064822880a70f542b2833b00a615d4387855b096208b47b290371c3d01b61ea8034807b08bc2bc83211e221b942d587610d81007e16883370bc616042768ca11e221d6436f873b209a100c8164001803e00f44cb81431c1200042ba806f063a01b4138811c80db007c01e899702863824037831d0ad626cc30686a9000215d46e481630122355c19c806d00ce269444e82a306a21bc436f90fd21c90246037831d0ad6371c000406f800215d46e489b30af615e415680d9134900064d9860d003e00f44cb81431c1200046ab81631b9201bc4d2889f023a43942f3833b1309000601e899700de26942758dc9003e058c6c587590eb601b436f811d025a0cbc000827d21ca074c1678f851fee057c048412d9b92007c0b18d8b00da04742f3803d132e01bc4d283391ac208b4002827d185232fc0ec82a30d1901be00f8dc91366058c02990e480db1d64366803d132e007c0b18de503a9014e2f3833b0c4e1d6436f8e1f00da404a01ec01f02c637242f389b30c1a01bc01e8e09113e0474872833b00a6189c3ac86df1c3e404c87e822d02be445c4d2405380de26cc6e48575034e26942bc86a3063900f66e4801f02c600f419d90e4807b01bc4d9860d00a60c7431a881f024a00f40854053803e058c6e485e7136604b47b286c10c4e12c402989a4825b007c0b187590d9a001413e80f190e2032e0ec812480df372400f81631366355c0658e09021613cc03790e48197355c0658619000a03c419840cb803e058c002827d1b9226cc30686b5063a032c156857b18520764882853311d9032e2b78dc9003e058c4598ce7023a076404ac2a91cbd024600f81630bda26cc20185af081610342a484a3134a0f0c2a287270e563d5436c86f70dca007c0b182cf1366123c1968d5721ca0cd44388e331eba349c02c835303be076c78f906280870b8c4688406803f26cc30681bb003e1ad40da401f836a02444cb831d199e032c6e489b30fa2333c6ab9093000a09f42f990e52146007c0ec852b0e9e0ab4151814f042a1e5421a804302b9007e6e48ccf10b243946ab800504fa26cc04a904d1662057c1169117134a15e4117801f0239025637286df0ec21bc446c8351055a0a8c83a401f9b9226cc3e885f30c0a185c6678d57037609cc3468095054632fc2f185e5055a074c23a8479003d032e6e489b30fa20c742e782cd05c2194c06590e510b243844d283c30af213ac7318f11055a08bc10a812d023a166c0f7842a8123) (ReplayFast.packedGroup 6 0xea466540218772003e0088d6d00423a441d7802b1d2e003c00d8dd9002235b40168091004e434407b4027801e024400d80211bb23a4474a8421119a00440ac8119002a3a4c0158e9707d20db46b6802d070e009c37d402b801e008474880111ada006c6ec8091087a10cc0ac805b1d29003e0078e55006600ac74b84df099d00ce0108e9100220ebc6b6402b803637640088d6d005a024403180151d260fa41cf802300423a441b68655004f1be41e486ed091e3e047144021810600446b680151d26006c6ec806f212e009c70283e31b4a02c401583b11d2a008474b83e9032e03dc06f867b1c523f04020402b803637640be80111ada024484a86551faa06547478c7d0451009e787909702fa0dc400d8dd9002235b401680151d2601ec048806f011a013c02f80ad1d2e1a0413b83e9004e3a3c0cc802b21a63a2c05c8fd280573a3c74b8e991fe2188c27c810b1781009e0be8011001e04c472a4011801e39541dd801109c6054c1e987b680230eec0078e5519fa33fc00890971e1e01141df85f5028e19b41f085070a5239f40be8283210e42cc39b40118036376474a8e9108420eec0378f21075600145c2810b027e05ac0a18ba8801f00441dc801100ba00cc0c680151d26006c6ec809100fe003c6d280b31a0a33dc331865f09663f7c37f904500aa38146b680f70055003e039801100ba005474980271d220db400d8dd9007600cc1f4818d00f60244037800f084e10e407b8e050cf6073c02b80d320f608c43238d0b016e3a2c6b68047007e0ae40b8407f80e6004400a8e93004e3a441b68033002a3a4c1f4800f01ee43a433d400f801e0e7a039c0151d26009c748836d0066006c6ec8e290932418c34884d10dd9004602e80151d26009c748803307d2063403d801b1bb23a540398d6d00fe38a4045848f011e3e64008408f802a3a4c03d80271d2200cc1f4818d00ba01cc1dd8d6c81170054749807b004e3a4401983e9031a017474a80731ada0eec74a801b1bb200547498033004e3a4403f8e2900f60fa40c6805d00e635b41b6801101161c3422d408b8962005467e8cff084e1d9c1cf83a506f620f424e8f5880ff03540b98499221633e4831405d84ee01bc87b405b88420eb4466404783820054749821f1ce60714743825d014e08fa013c0271c0a020c068808a804f016c0138d6d008e38a403f805d00aa0054749803307d2063403d809100de135c09c819280bf0ec402ece95009f10e484b40479ada006c6ec80151d260174019402780b60054749803307d2006c6ec83bf02963a5426b8083004e02bc7144027808a011c1d48cfd19fe01fc0718371212e3cf4013843b20861192023c04f1d2a0284714807f008e017c7598d6c80bf0054749803300363764048806f00aa00b405b805f0caa04e437f4047803637640488e05008e35b401680b700be19547ea808e8143013c74a8033002a3a4c00d8dd9093241a48318d6d0d160efc7ef814b1c0a023e8228083884e425a027c05b0066063404884d7009e06ac059808a809f1a6433083e30036013c6ec405b803637640bf808a8067066c00d8dd91d2e00cc74a808300b635b401690410caa3f540478e91076602341b88e0502424112047c19b1d2e00cc00a8e9301063a5400d8dd900b635b401690410cae1bf4210810280b7066c74b803301063a5400d8dd90776016c7488421002210f4050839f0f86008c5c2813f024d004600d8dd91d2a10840cd80911c0a055c06980bd00223692041ce9500360ea41d88d6d00b60eac748405b80b60efa039c055075a02dc7c7812880b702340ab403380663a5a023c3e301b63692019c06f004310cc26d83b908021d5c06e8482802b00541dc8021215e3a5a010c0211caa005401980f70cf6198405f40218042011c037805b0029011e02383d91d2200540488d6d016210cc74b80f7039e196c7f24047a1f201bc00d801507b237640238e2902f2016c6b68e910076042202dc1530265011e00a84c91d2e00ce00a83c30cfe04dc0964015802a00861ee8da4802b3a5400d8dd90122005472a80331d2e008471483d91d22108468689c11c09008600a8e55003637640bf80210cea016a010c69b008d00561e18015023a3a5c6b68e9500e6008471440738162006c6ec8179011d005674a801b1bb2024467e837907b23a4421083bb1e0e04ec03984271c0a00547148cfb151e222200ac0151f01008624d816e802b0de479e86af0cfe020c010801501d603a4221835b1bf501ce0a38e9500363764048806f19fa33fc35780731926011473980051e6e1f0c74884690842226c47181dd07b6224c0628f168067006c6ec80331d2a0244059818d02fe135c611413b8036376474a83d91d2210841bc8f3d0cfe04ec8648284823b35b4058811c8277123c00d8dd9012210f424d8e051c52063c7b4413789620ee433f80f70cf6198409b813b017e395209dc3b920d6138c1ee8d831b4a02c405a8d6d1d16054c15d8c04826f0de41dc8f3d0d5e19fc65580bf1caa138c4568d82825b0ee41dd811d9d263a546b6801b1bb200b404883dd07b2369474883ad00be04ec32a81791faa38a4833811c8213024409d40f7803637640488427087242dc70240df80ea006c6ec809100de034c0cb8c2104ee192a06dc01b1bb205fc01980911c0a034c0c580d1084e))) (q (q (ReplayFast.packedGroup 6 0x2fe0048b1c817b002451640b98012307205bc0091a1502d6004866e8167002432140a7801221b203ac0751a69027e5b98b7515ca2bdc4fb874916dd027626380e08133160c76a407b871e001a03cca05021501de382800080eb1554652405b8bce3502016c05b001301ec09f809f102e035c03c802d00ee3bcc3708f5500f61b7403a85e10dae411c04c8009013a029c29685371bca2a92053c07900f600b403b8ef30dc202844354077816601ec03b8079000a1f1418c81d9028631b43f8409f814e027c03b8079005a01ec2ed83250aea01d43ac8cdd0e8a1bc40598f6b20723f5c15185a309ae1fd43f5856106cd027e03b8079005a01ec2ed832500ea1b5c05985410012027c04e904701961b72053c00100ea00b43ef87591b161bc41fa8f9f0b46204203ac00500ea0764053407580f604fc36f86cd005a01dc03a40a7814e02f203ac0b51c66349c03a40b58f8e21c43ef40b3821601ea053c12500f501d600287c4805b01ec05b8143016a001401687d50f8a1f1c3ed835500ea01e405986e30dca06a43b085fd067a22cc87885ff0f5500b600280b5016e01ec0a1802d00f601dc03c80a7067a042c29888691022034463640a780f602e47b580bf014e202c3f888690dc21b94169833b0a7a1b643b084c308b20e6c42840bf80f601dc03a8079116643c40ec83190fbe1ebc05086bd04ad02e603b807910d6205c06890f0816b01ec09f80b501720fc403d810b000e03fc78640b980f602d40a183f112e2042c29a85610ede0cf2016c02d017102f600286df014e020403d40b981ba00143a286df1a4e00fc1aa402d816a02dc3a2807b02861b7c01687f110d6202c059c07700f20782016c0b3017a00b400040b380f6050c3a286df00ee02cc05c87f10f720c9c40540b98e4a01e4450833d0ade313c0518ddb0d9a1aec05c80bf0f5902e603a807904ad02ce3a280b9000a1b7c05940b98e8a1b7c05c80050f56349c3d740bf90e21eaa05cc0bf000a02e205fc7450dbe349c05f88050e8a1aec03c807504ae076436f8d2700f6050c40585a109e643c403540bf894e12a43c140b980f6050c3a286bb00ea01e43ea85ff09e6168487887cb094e01ac3e740b7827e01ea059c9431a4e2032053cd290fa901ee059807b014e02fc3d9407b800201ec05c80b7095e1c143b440b7816e01ec05c807700ea067c07780c5030e1a4c7aa87e107ea068c3fa40b7800a01ec25787ca80f701ec3ba8063017101ee05b877d014e1dac03d82a9007e1e7203dc0a70ed600143b882cf017201ec03a807904a207640ee878f18da1e5c12a86b90e46152c27484ed0a1e0cf430b87e6814f029c06d8789094e1e0a06dc4a9095e20ca059c0b70169029e05387a7014e02ca06bc0050fb5029e05b80a7016b1df4257881a814f029c3bc84af1001029e0538567016a035c000807700f21a5c372876111b20cf427c80b906123e5406d87870bca0c942ba867f0aad036e03b80790d2e1b943b083370172241c25780670ed240d43f240d780ee01e434b86e50ec2236419e80a70ace02e405e80010c5e0c2481d87cd0bca22a419240b5807e1e742578842814f029c05a80d7014e02d405b80db01be039425680e281cb01dc03c88110d2e20a2071c07700f2038c34b88210b621f22071c7c70b62000206fc0db014e349c06ec03f1021036e05380b500f601e4371872903c6153419e80df01ba12bc06d880081bf07e443484ad0b62217a06ec03f0fad036e257883900ee01e42b88ce701a3076418c40b580ee01ec03c87790f2e1e74068856d0dc61ca40f1854d0f1e0cf467381f903b20c643b840a780f601e405384ad0f2e02d406840a7814e036a068c0b700ee01e43bc86970ef9029e03d8079098a1cac372807701a21a5c053877881a302e405e80b70ff6208469381bd0f91029e03d8079098a1ca43ae872b0dca1a5405c80bd00ee01d434b8f4500021f7c0de90350f8e029c0cf80d081b71e5c06bc4af107d034607781868197092c28c8c70818b01d403c831f1f06341a05bc001016e02e205fc4af0ed502f67cd8d2a816f1eec23d80a308fe02f43e587690f0603bc05b8800817b1eec23d80a3095e1dc43dd847f095e1d8c25780f3016e1de205cc7a3095e212205bc5211a4d02d63f984c4816712bc426407d80fa19ca058cca5194e1882057c0e51acd02b6295852f1245015e02b828f217a050c2988be4815314dc18540a7916e12bc43c40a19eaa03c2048c57906723d1416785e70eb21d8436687250e761bdc7ae854506de035c1a9841b03020f32047c33b1dd502362f08f2e8117063c85040838196397a03fc99d00e7018c037c13f0ffd018e0d18000804f158c013405f867600f202ec05d03ba0aa412c805f030a0ba202fc6cd0de2060c683405d83ba1af40d48f550dea0a54174405b83ba13ac168822f20360c6428586d10d9600ec0d487291932349412985470a962cc405a817905160fac0c88fee80af04fc85e40558a6214d4491404f86120002023cfe90a1d01062f18cbe807f0fd400040338c660002016c5d50bd100ae7ca8000804f13c40df850c8043009400c81fc80371d4c80d4015867232fa008c0a90526354a007c00f00220ecc7484011801e0ea400d8dd9002235b40168091022e006c6ec80211d2a10840088d6d002a3a4c1b6800f005a) (ReplayFast.packedGroup 6 0x3e1f78013001e34bc0228018801f174c1fa85d5050e145c00980c90012004430e86150c36175c1d58d350a4a363c00782231f5a02c4239814b00763c1c0aa8cb906d6008413080d3038e343a009c03f002500a629580a88027004c008822a804b17542e982870a4a16dc30d85b9004a030c1ee84010aae136c085849d0635009630d804302a9008e06684e30801004e0098d2f00a200662ea83b30cd9004e00980110baa187430a85d30c36175c68f8c791a7609fc01882290392168c1d780610012091c0a480b1077234d4210805717d22ff43ca8142802700442ea861d0c2a174c30d85d7045214940e48013192e347c63c8165050e29fc32b83b90cc234d421080b10292091c01b4013839217542eb80490b3216dc30d826107ba1572008c5d50c36175c009801100320e7c0118155044e099401040238026008c008867f0526186c01285a702aa097457c40198032087463c40238046004400983a4804716dc2da85290c3616dc00980110cfe155c00c821d0432322463781550216006400980110cfe32042ea85d30096219463f8c730a12150c6284019802200241d780110026186c0aa804b073e008c027825d02da099401780190bae04141b583a50a2e00a468a8ca919a2149406a81c71a05013e00880130c360554042804e80530044009861b02aa012c33f8d4d010a17542db85d30aae353c02a8865009e3454160802880ab004400983a50b6e16d4294404f8022004c1cf8019212e00241d780cf012e3272017c031005e33c2012c21d0022004c2db85b50c360e7c33f83a5004a14a414985a71fd62be2008c17d126616dc30d800107fa0fec0088953026a042a008c00107f60ff449989530b6e16d42dd85d30c360b2c0528207026a416c00880548027013c2db85b5002602ac0084013809e0e6c2ea861b002642fa02ac31315ca06b46a4404f8236000401f85d50ba60a1c027846f084e175c0808074809f174c027830b007e17540b485e3050e05f415185b70c3606c41fe8c83209e3c644a9855918ba2aa465f809e809f00fc2ea832914fd010e23980008013010c0044047895e009a004c00921b1010e02185ef03420002004c209008e0024002804e808f011c00480051445011e004803f124615ec2fe805b0eb61d8400286d90dee011c7eb81771269002601f807f11860cec16780090bc6248c2bd85fd00b61d643ad86cd0dbe1c9436c887116662cc402c8303060a00e40bd80d5038a08040c78897091e022c119868b09da0e44059836f22310026004807e809f01cc50d4009801225c401f80ac8013178c01f89230af600241548014801300fc4918005009e19443b085fd144600fc491804f0ca21d842fe800915cd013e021804700120154339805f009e058202fc2cf05fa190439e405580ee010a004c2cf008600fc49180090eee16fc28781d905ca1b2c77d85fd1185011e0218005145e024451181eb02c244941a487050ce5002602180091246184430f86b480130014032800900aa002450d8047001228bc5248e2b055215cc4f040558aca250a004c05f0ae600245018047168e019455c80551246190474640558c3e184435a80428013011c30b800900c6015454b4063808e00242b589230aca2d0c2bc84eb0ae627c416785e71bca1b4436587291df619242a28625080612541e184b1093a2cf2004c6110086187c00486b5124500262b980630f62159450084eb0af201944f282cf0011019630b805480c7185c0ee82a9012a1d3c54080559bd6010a004cf45067230a402a87590ec2077c0ed86cd0dee2a3400440559e8a3ef431d40478c3e00fc49180430e3a011c2b78971210614ac5d7404780aa011c02fc56f12e1011e023850500be01942d6405f8ae6018c2d08065015a017a032c71d0085017e1698bb500be27fa031c0430e3a00fc2b78971015a2c0202ac03f1245011e66780438ffe042c02189710ffe01bc0a1404380de00fc0218923008e0aa43ff8005133a04940ec80550ec2021c58f8a4900ce08e202ac34d0dee1b4c43880f91d45011e3ff800500862674491812503b207c44f08a031852168c72f40438ffe0014021824700aa1d0c77d8001133a011c2b184f300c6339c035889680c707640368dbf0471011e2798563008e225c6708e3f00c6233c0f490f080ab13cc3ff8563008e00144ce85e10c02001c0928e7d00020154050875b112e018e86d869f082a18f41db40558c1628bc03283d904bd010e3ff8005133a178427980630c02015485489f113fe13cc85484450ac6436c2ea860b0086224417389fb0bea02bc06087e280c700144ce87450d9a018c0ec81f10289018e3a18efb0e8a1b7c3ff8563000a26744918ce700c6023c29889fe811f435c3a286cd011e25cc8288026811f13cc3a286df065a0824076822d1c3e230a031ca491446024c047403da262043a015c14307fd009e013802b00c62d5a015c13f004f00fc5aa802716a200ac2998b38804f009c5ab803f16aa00ac29e8b38804f00fc5aa802b1672009c29c8b4e804f00f4000862f0612009c301403d800a22cc4f98b53007a2d62015c0c516ae00ac0008f930b7e1ac201ec03f16aa2a6451882cf15d20a0401e40c580f600ae0158b5702862d3a015c0c500562d42062c03f16aa14ac5a740c18baa0302048ca490676288a004c0090121)) (q (ReplayFast.packedGroup 6 0xfc0058579000200dc3068007004600140018027066e002400981130e561d847d986270786179404d80328013000401b860d000e008c01380050036007c01d8337000613ac168803f001612bc29c80090736005420285e50d0a1d6c360400d805612bc01240078002001c1fa800a800f00140078003002e077400d80370002001c3418011095e00940298039003a00340134011800e1a0c00b800f0006001400d80370002004c01580530072007402e8026800f005c0078003000a006c2758579002212bc003802100550046007800309d6005c002803500420092002c005005a0062007c03700020fd4005800f002100b6257802e804f011c013401b805a12bc00d400b801612bc018400f89e215bc6488ce7212e131c007401180020fbc0088008801f183420781070bea003c24e400380060caa00bc003002d00ee001830a8073000c034403780060c6a01ac0030f4100ce0018bca8063000c4ee402f8006295a016c003180100ae0018b12804f000c4c14025800625ba00dc00313bd00660018946802b000c4d84013800626a2005c00317f9001e4238003800e01e400140078002004c001810b0016013400383f50062002429e82748027000c085800b009a006c0ec8007003200b2005c00300260fd4016813f024a076400a8025001500660178dbe801727d44f587bf1852020c7e6801911de0fb413f81970015009600a8007005a000c09281d90026176c1da813f07ea134c257898112b21e6c61480831f9a00646df88ef07da09fc15381970852009200ac0150005004e0038003005a04fc00d81d9004e2a546df84610026042a013c027000604fc00d81d9005a406c369874d0066180401585770a7a0e6c00440338006042c003802f88c2004a013c10b000604fc00d81d9005a0fd457188710da61d340038ded0025001e003800307ea2ffc00ac0150215001e00183f5005e009c085801d0036001c1ec8034806301ec001402f8216000c1fa802f002604fc29e8ac2805f00b4050875b1b1615d425f83d9000d006e882801a805b0014040858f00f204fc08584f3000a13bc0d390491c7e0a6464f801a805704fc1274025817212a405e4003827e00041f78002804715cc011400f801e03ea011c00f10a5008601681ca80370494001c1430036000c27a401b8012028c00d8021028612f401187450d9a215c07e8f5d09b1008e7b58db8804300ac0a180210002027411240218146006c01080230bc2050c674860101ea1d1439886cd0079008e258802b082e042a010c14309e9006e051801b0286002429e8a728037028c0a18009021603fc29a8a7080330b3c19c864c802b14f4009d04900110036154874e801702ec053400385fa050c22e800305fa050c853400385fa050c002802102161504001856100160a8c0068013002a07fc00c8575040630a200cc561006616a200ac2cf0546168419c85e1003607b40448575017616a400c863310b9004e17e810b02860084002800300160a8c53880330219003619c827f04f607b416780c68017168419c854105fa050c2f08cc1002a3e7c37987470db23bdc00582891daa29c401180091bda293a005c3ed067217842c5872d1fbe3ea438b853f08da115400681970222002c16b82051e9d0036180830505aa0812001c2fd028600140108339021617840098cc1002a3e7c37886f30dde1b343a386d91df63bdc001857f004a02340cb800c804b24fc254806714c1003619c85e1059e397c7ae8ed5011a016408a81c3025e00e4069800c80070bf40a180050005003600680be80270bf40a1800506721784012802f0026168c15481f71252278c3b08f5d0dee06041a9402f85fa050c4794025800a0bf40a1800305fa042c1238143000a008419c85410bc2004c2d181f70eb21d6c3b086df0db21bdc529835312d6165c515402387361bbc77d82fd02860fbc03381228043000429a83ef0011006e16783390bc202240e68ed509ae194474440138d961b3477d86f10f0a189a001c82b02160d54594811f000628442b3802080072b641aa8b691056176c0018cbf00260262001c82b16d20d545948ad9023e000c43385db0216150415282a70032004c0fb8d870eb20924073401383fe042c4158b6906aa2ca456c8003189213e42c385751f72004c60786cb08aa1aac161401983da02240e683ed0b16063438980b48007176c085854100320a8c1538023004a000c00d8ed480432b644338b6902160084017801980820d4428c8018805f176c151802304f200940f68089039a0fb405d818d014d00960ff8519044607646c340239662305c37081d90db23b6c11140218bb6150462484f90042008c59881d10f1a1b8437286df0db21d843788ed5011a189c7bb84c306a609ec09780d307da02da011c541045a15642ba8d871c9207b2010c5db197e1d3c36e8cc107da071435b40198de61b6476a401386aa303c56c811f02290046299853d0615003e00983bb0012003c00c83ab1a5d003e00780211a69003e00780130ba634d40a58ffc801f004c0118071004600c4009802f02ae003c008861b0c2a16a42ea85b70b6a174c14380250a51008e00780110c3618542d480130baa18742e98d3519720f046c7802300fa02c40958cde8063004c0a88d34805f054c69a4021877a004a007c00f0001006600985d521a9) (ReplayFast.packedGroup 2 0x40028003000e002c1d240058006001c004800b0009000e00086090005002e23d8002801311fc00140078612000a002c4890c5e12240d98604800700fc005800f000600a401b80090d06006c0038001001a18340118027000a0b4406c89750aea08b47df84b1082d0026007800d0036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27745 : (runProg 6 (evenMask 217) (s27745,get4 s27745 0) p27745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h78 h79 h84 h92 h93 h99 h102 h104 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u103 := (R u104 (R u99 (R u71 Z2010 71) 99) 104)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s27745 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4383 u93 93) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,Z5254,Z935,Z935⟩,⟨(R u104 (R Z2081 u103 103) 104),(R (R Z5788 u106 106) u127 127),(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7209,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4742 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5419 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2288,Z6006,Z2288,Z2288⟩,⟨Z3428,Z7540,Z3428,Z3428⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),Z4880,(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R Z1362 u28 28),(R Z5527 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2551 121),Z6416,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3663⟩,⟨⟨(R u46 Z665 46),(R Z4988 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u65 Z1704 65),(R Z5668 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2836,Z6857,Z2836,Z2836⟩,(R Z4076 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4443,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5321,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2151,Z5828,Z2151,Z2151⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7298,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4792,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1177,Z5437,Z1177,Z1177⟩,⟨(R Z2345 u110 110),Z6092,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3498,Z7620,Z3498,Z3498⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z4903 u127 127),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5565 u93 93) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u99 Z2656 99),(R (R Z6496 u28 28) u92 92),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3800⟩,⟨⟨Z771,(R (R Z5015 u78 78) u106 106),Z771,Z771⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),Z5691,(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨Z2878,Z6942,Z2878,Z2878⟩,(R Z4113 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4576 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1073 u93 93),Z5357,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u99 Z2235 99),Z5847,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3320,(R (R Z7358 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z363 71),Z4826,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1221 84),(R Z5468 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2423,Z6220,Z2423,Z2423⟩,⟨Z3545,Z7708,Z3545,Z3545⟩⟩,⟨⟨Z573,(R Z4947 u78 78),Z573,Z573⟩,⟨Z1584,Z5593,Z1584,Z1584⟩,⟨Z2719,Z6572,Z2719,Z2719⟩,Z3854⟩,⟨⟨Z811,(R Z5038 u78 78),Z811,Z811⟩,⟨(R u104 Z1862 104),(R Z5707 u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2956 121),(R (R Z7043 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4248⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4660,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1108,Z5391,Z1108,Z1108⟩,⟨Z2256,(R Z5868 u127 127),Z2256,Z2256⟩,⟨Z3373,(R (R Z7444 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z422 65),(R Z4861 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z5505 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 Z2497 104),Z6316,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3593,Z7783,Z3593,Z3593⟩⟩,⟨⟨Z602,(R (R Z4967 u78 78) u93 93),Z602,Z602⟩,⟨(R Z1654 u92 92),Z5632,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u126 Z2800 126),Z6742,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3886⟩,⟨⟨(R Z885 u20 20),Z5196,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5772 u106 106),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u57 Z3022 57),Z7124,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4396 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z943,(R Z5272 u106 106),Z943,Z943⟩,⟨(R u57 Z2095 57),Z5796,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3123 u92 92) u116 116),Z7232,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z268,(R Z4747 u78 78),Z268,Z268⟩,⟨(R u7 Z1148 7),(R Z5424 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2292 u106 106),Z6026,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3443,Z7572,Z3443,Z3443⟩⟩,⟨⟨Z493,Z4886,Z493,Z493⟩,⟨(R Z1366 u28 28),(R (R Z5543 u93 93) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u52 Z2576 52),Z6440,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3716⟩,⟨⟨(R u7 Z707 7),(R Z4993 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1736,Z5673,Z1736,Z1736⟩,⟨Z2843,Z6892,Z2843,Z2843⟩,(R Z4091 u78 78)⟩⟩,⟨⟨⟨Z35,Z4459,Z35,Z35⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z5333 u93 93),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z2196,(R Z5834 u127 127),Z2196,Z2196⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7322 u28 28) u92 92),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4798 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1197,Z5441,Z1197,Z1197⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6138,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3505,(R (R Z7648 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨Z546,(R Z4931 u78 78),Z546,Z546⟩,⟨(R Z1473 u61 61),(R Z5574 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2661 u116 116),Z6524,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3806⟩,⟨⟨Z779,(R (R Z5019 u78 78) u106 106),Z779,Z779⟩,⟨Z1818,Z5695,Z1818,Z1818⟩,⟨(R Z2926 u116 116),Z6981,(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R (R Z4120 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4583 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R Z5362 u127 127),Z1077,Z1077⟩,⟨Z2244,Z5854,Z2244,Z2244⟩,⟨Z3325,Z7369,Z3325,Z3325⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4835,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u84 Z1227 84),(R Z5480 u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6244,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3550,(R (R Z7735 u28 28) u92 92),Z3550,Z3550⟩⟩,⟨⟨Z579,(R (R Z4951 u78 78) u127 127),Z579,Z579⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5608 u106 106),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6598,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3861⟩,⟨⟨(R u65 Z840 65),(R Z5042 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1893 u38 38),(R Z5758 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2960 121),Z7062,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4263⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4683,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1119,Z5398,Z1119,Z1119⟩,⟨Z2260,Z5964,Z2260,Z2260⟩,⟨Z3384,Z7457,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z430 65),(R Z4865 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5511 u93 93) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2507,Z6352,Z2507,Z2507⟩,⟨Z3609,Z7793,Z3609,Z3609⟩⟩,⟨⟨Z623,(R (R Z4972 u78 78) u93 93),Z623,Z623⟩,⟨(R Z1658 u92 92),Z5640,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u126 Z2809 126),(R (R Z6783 u28 28) u92 92),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4011 u106 106)⟩,⟨⟨(R u84 Z894 84),Z5216,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1992 7),(R Z5776 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),(R (R Z7134 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4411 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z948 84),Z5300,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u121 Z2123 121),Z5805,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3197 126),(R (R Z7248 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u102 Z286 102),Z4772,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u71 Z1163 71),(R Z5428 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z2297 46),Z6052,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3449,(R (R Z7589 u28 28) u92 92),Z3449,Z3449⟩⟩,⟨⟨Z515,Z4892,Z515,Z515⟩,⟨(R Z1388 u92 92),(R (R Z5548 u93 93) u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2610 u116 116),(R (R Z6456 u28 28) u92 92),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3754⟩,⟨⟨(R u7 Z719 7),(R Z4997 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1754,(R Z5679 u127 127),Z1754,Z1754⟩,⟨Z2858,(R (R Z6922 u28 28) u92 92),Z2858,Z2858⟩,(R Z4100 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4476 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,(R Z5342 u106 106),Z1044,Z1044⟩,⟨(R u99 Z2217 99),Z5838,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u126 Z3303 126),Z7334,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4812 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u20 20),Z5447,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2401,Z6176,Z2401,Z2401⟩,⟨Z3521,Z7656,Z3521,Z3521⟩⟩,⟨⟨Z551,(R (R Z4938 u78 78) u93 93),Z551,Z551⟩,⟨(R (R Z1547 u78 78) u93 93),(R Z5581 u93 93),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R u52 Z2671 52),(R (R Z6546 u28 28) u92 92),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3824⟩,⟨⟨Z802,(R Z5027 u78 78),Z802,Z802⟩,⟨(R u52 Z1838 52),Z5699,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u57 Z2947 57),(R (R Z6997 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4205⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4599,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1097 u30 30),(R Z5377 u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2248,Z5858,Z2248,Z2248⟩,⟨Z3339,Z7405,Z3339,Z3339⟩⟩,⟨⟨Z387,Z4842,Z387,Z387⟩,⟨(R u57 Z1242 57),Z5488,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6262,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3568,(R (R Z7747 u28 28) u92 92),Z3568,Z3568⟩⟩,⟨⟨Z587,(R (R Z4956 u78 78) u106 106),Z587,Z587⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5612 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2757,Z6628,Z2757,Z2757⟩,Z3868⟩,⟨⟨(R u65 Z849 65),(R (R Z5046 u78 78) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1902 102),(R Z5762 u106 106),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2964 121),Z7073,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4284⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4720 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1126,Z5403,Z1126,Z1126⟩,⟨Z2274,Z5980,Z2274,Z2274⟩,⟨Z3412,Z7485,Z3412,Z3412⟩⟩,⟨⟨Z453,Z4869,Z453,Z453⟩,⟨Z1331,(R Z5516 u93 93),Z1331,Z1331⟩,⟨(R u121 Z2535 121),Z6370,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3615⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R (R Z4978 u78 78) u93 93) u127 127),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5649 u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u126 Z2816 126),Z6823,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4059 u78 78)⟩,⟨⟨(R u84 Z903 84),Z5235,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z5780 u106 106),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u121 Z3047 121),Z7159,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4420 u93 93) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z997 84),(R Z5313 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2131 u106 106),(R Z5815 u127 127),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3203 126),Z7261,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4787,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),(R Z5433 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,(R (R Z6064 u28 28) u92 92),Z2310,Z2310⟩,⟨Z3470,(R (R Z7596 u28 28) u92 92),Z3470,Z3470⟩⟩,⟨⟨Z523,Z4898,Z523,Z523⟩,⟨(R Z1392 u92 92),(R Z5556 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u52 Z2620 52),Z6480,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3776⟩,⟨⟨(R u7 Z725 7),(R (R Z5001 u78 78) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 Z1794 99),(R Z5686 u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R Z2874 u103 103),Z6935,(R Z2874 u103 103),(R Z2874 u103 103)⟩,(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4567 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1053,(R Z5353 u106 106),Z1053,Z1053⟩,⟨(R u99 Z2224 99),(R Z5842 u127 127),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R Z3315 u127 127),Z7347,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4819 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1215 84),(R Z5453 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2407,(R (R Z6194 u28 28) u92 92),Z2407,Z2407⟩,⟨Z3527,Z7682,Z3527,Z3527⟩⟩,⟨⟨Z559,(R Z4943 u78 78),Z559,Z559⟩,⟨Z1560,(R Z5588 u106 106),Z1560,Z1560⟩,⟨(R u52 Z2678 52),(R (R Z6560 u28 28) u92 92),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3833⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5034 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u104 (R u99 Z1849 99) 104),Z5703,(R u104 (R u99 Z1849 99) 104),(R u104 (R u99 Z1849 99) 104)⟩,⟨(R u121 Z2952 121),Z7008,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4231⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4644,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5381 u106 106) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2252,(R Z5862 u127 127),Z2252,Z2252⟩,⟨Z3353,Z7419,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z398 1),Z4847,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),Z5496,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2467 46),Z6300,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3575,(R (R Z7765 u28 28) u92 92),Z3575,Z3575⟩⟩,⟨⟨(R Z596 u92 92),(R Z4963 u78 78),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1640,(R (R Z5616 u106 106) u127 127),Z1640,Z1640⟩,⟨Z2767,Z6700,Z2767,Z2767⟩,Z3882⟩,⟨⟨Z864,(R (R Z5050 u78 78) u127 127),Z864,Z864⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5768 u106 106),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3018,(R (R Z7097 u28 28) u92 92),Z3018,Z3018⟩,Z4308⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4737 u78 78) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z5409,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2278,(R (R Z5990 u28 28) u92 92),Z2278,Z2278⟩,⟨Z3422,(R (R Z7525 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨Z469,Z4874,Z469,Z469⟩,⟨Z1339,(R (R Z5520 u93 93) u127 127),Z1339,Z1339⟩,⟨(R u121 Z2544 121),Z6404,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3620⟩,⟨⟨Z657,(R Z4984 u78 78),Z657,Z657⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5664 u106 106),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2827,(R (R Z6844 u28 28) u92 92),Z2827,Z2827⟩,(R (R Z4067 u78 78) u93 93)⟩,⟨⟨Z908,(R Z5248 u106 106),Z908,Z908⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5784 u106 106),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u121 Z3060 121),Z7184,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4368 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4384 u93 93) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z938 u20 20),(R Z5257 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2083,Z5790,Z2083,Z2083⟩,⟨(R Z3118 u116 116),Z7211,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4743 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5421 u93 93) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2289 u106 106),Z6008,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3430,Z7553,Z3430,Z3430⟩⟩,⟨⟨(R Z490 u106 106),Z4883,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1363 u28 28),(R Z5529 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2556,Z6418,Z2556,Z2556⟩,Z3665⟩,⟨⟨(R u46 Z667 46),(R Z4989 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1712,(R Z5669 u106 106),Z1712,Z1712⟩,⟨Z2839,Z6871,Z2839,Z2839⟩,(R (R Z4083 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4444,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z5328 u93 93),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u46 Z2154 46),Z5829,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3231,Z7301,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z316 7),Z4793,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,Z5438,Z1182,Z1182⟩,⟨(R Z2346 u110 110),Z6100,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3500,Z7637,Z3500,Z3500⟩⟩,⟨⟨(R Z543 u67 67),(R Z4925 u78 78),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5566 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2657,Z6500,Z2657,Z2657⟩,Z3801⟩,⟨⟨Z774,(R (R Z5016 u78 78) u106 106),Z774,Z774⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5692 u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u52 Z2885 52),Z6953,(R u52 Z2885 52),(R u52 Z2885 52)⟩,(R Z4115 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4579 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1074 u93 93),Z5358,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2238,(R Z5849 u127 127),Z2238,Z2238⟩,⟨Z3321,Z7364,Z3321,Z3321⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4828 u106 106),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1223,(R Z5470 u106 106),Z1223,Z1223⟩,⟨Z2426,Z6224,Z2426,Z2426⟩,⟨Z3546,Z7719,Z3546,Z3546⟩⟩,⟨⟨Z574,(R Z4948 u78 78),Z574,Z574⟩,⟨(R (R Z1600 u79 79) u93 93),Z5594,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2735,Z6580,Z2735,Z2735⟩,Z3858⟩,⟨⟨(R u1 Z814 1),(R Z5039 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R Z5754 u106 106),Z1871,Z1871⟩,⟨(R u121 Z2957 121),Z7049,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4664,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1110,Z5395,Z1110,Z1110⟩,⟨Z2257,Z5869,Z2257,Z2257⟩,⟨Z3375,(R (R Z7447 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z424 65),(R Z4862 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,(R Z5507 u127 127),Z1288,Z1288⟩,⟨(R u104 Z2498 104),Z6328,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3594,Z7784,Z3594,Z3594⟩⟩,⟨⟨Z609,(R (R (R Z4969 u78 78) u93 93) u106 106),Z609,Z609⟩,⟨(R Z1655 u92 92),Z5634,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u126 Z2803 126),(R (R Z6754 u28 28) u92 92),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z3975 u78 78)⟩,⟨⟨(R Z887 u20 20),Z5202,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5773 u106 106) u127 127),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u57 Z3029 57),(R (R Z7128 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4399 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z944 84),(R Z5274 u106 106),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u57 Z2097 57),Z5800,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7234,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4748 u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1149 7),(R Z5425 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2293,Z6028,Z2293,Z2293⟩,⟨Z3445,(R (R Z7578 u28 28) u92 92),Z3445,Z3445⟩⟩,⟨⟨Z496,Z4887,Z496,Z496⟩,⟨Z1379,(R (R Z5544 u93 93) u106 106),Z1379,Z1379⟩,⟨(R (R Z2585 u54 54) u58 58),Z6448,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3722⟩,⟨⟨(R u7 Z710 7),(R Z4994 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1741,Z5674,Z1741,Z1741⟩,⟨Z2848,Z6895,Z2848,Z2848⟩,(R Z4092 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4460,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5334 u93 93),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R Z2210 u35 35),Z5835,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7326,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4799 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1203 u20 20),(R Z5444 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6146,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3506,(R (R Z7651 u28 28) u92 92),Z3506,Z3506⟩⟩,⟨⟨Z547,(R Z4932 u78 78),Z547,Z547⟩,⟨(R u126 Z1539 126),(R (R Z5576 u93 93) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u52 Z2667 52),Z6532,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3809⟩,⟨⟨Z780,(R (R (R Z5020 u78 78) u106 106) u127 127),Z780,Z780⟩,⟨(R u52 Z1832 52),Z5696,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u57 Z2939 57),Z6986,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4191⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4584 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R Z5374 u106 106),Z1079,Z1079⟩,⟨Z2245,Z5855,Z2245,Z2245⟩,⟨Z3326,Z7371,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z368 71),(R Z4837 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1232,Z5484,Z1232,Z1232⟩,⟨(R (R Z2450 u79 79) u127 127),Z6248,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3563,(R (R Z7737 u28 28) u92 92),Z3563,Z3563⟩⟩,⟨⟨Z581,(R (R Z4952 u78 78) u93 93),Z581,Z581⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5609 u106 106),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6600,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3863⟩,⟨⟨(R u65 Z843 65),(R Z5043 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1894 u38 38),(R Z5759 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2961 121),Z7064,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4275 u106 106)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4691 u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1123,Z5400,Z1123,Z1123⟩,⟨Z2261,Z5968,Z2261,Z2261⟩,⟨Z3385,Z7460,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z431 65),(R Z4866 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1319,(R Z5512 u93 93),Z1319,Z1319⟩,⟨(R u57 Z2512 57),Z6356,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3610,Z7795,Z3610,Z3610⟩⟩,⟨⟨Z625,(R (R Z4973 u78 78) u93 93),Z625,Z625⟩,⟨Z1659,(R Z5642 u127 127),Z1659,Z1659⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6787,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,(R Z4055 u78 78)⟩,⟨⟨Z897,Z5219,Z897,Z897⟩,⟨(R u7 Z1993 7),(R Z5777 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),(R (R Z7136 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4412 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z950 84),(R Z5302 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u121 Z2125 121),(R Z5806 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3199 126),(R (R Z7251 u28 28) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4774 u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1165 71),(R Z5429 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z2299 46),Z6056,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3454,(R (R Z7591 u28 28) u92 92),Z3454,Z3454⟩⟩,⟨⟨Z518,(R Z4893 u127 127),Z518,Z518⟩,⟨(R Z1389 u92 92),(R (R Z5549 u93 93) u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2611,Z6460,Z2611,Z2611⟩,Z3756⟩,⟨⟨(R u7 Z720 7),(R Z4998 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1757 102),Z5681,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2864,Z6923,Z2864,Z2864⟩,(R Z4103 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4559 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,Z5343,Z1046,Z1046⟩,⟨(R u99 Z2220 99),Z5839,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u126 Z3304 126),Z7337,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4813 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1209 84),Z5448,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2402,Z6184,Z2402,Z2402⟩,⟨Z3522,Z7659,Z3522,Z3522⟩⟩,⟨⟨Z553,(R Z4939 u78 78),Z553,Z553⟩,⟨Z1553,(R (R Z5583 u93 93) u127 127),Z1553,Z1553⟩,⟨(R u52 Z2672 52),(R (R Z6548 u28 28) u92 92),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3825⟩,⟨⟨Z803,(R Z5029 u78 78),Z803,Z803⟩,⟨(R u104 (R u99 Z1845 99) 104),Z5700,(R u104 (R u99 Z1845 99) 104),(R u104 (R u99 Z1845 99) 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7001,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4215 u106 106)⟩⟩,⟨⟨⟨Z87,Z4624,Z87,Z87⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5378 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2249,(R Z5859 u127 127),Z2249,Z2249⟩,⟨Z3341,Z7407,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z389 1),Z4843,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z5492,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2454,Z6270,Z2454,Z2454⟩,⟨Z3570,(R (R Z7755 u28 28) u92 92),Z3570,Z3570⟩⟩,⟨⟨Z590,(R Z4959 u78 78),Z590,Z590⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5613 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2758,Z6660,Z2758,Z2758⟩,Z3875⟩,⟨⟨(R u65 Z854 65),(R Z5047 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1903 102),(R Z5765 u106 106),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7076,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4289⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4724,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1127,Z5405,Z1127,Z1127⟩,⟨Z2275,Z5982,Z2275,Z2275⟩,⟨Z3413,(R (R Z7491 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨Z456,Z4870,Z456,Z456⟩,⟨(R Z1336 u92 92),(R Z5517 u93 93),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u121 Z2538 121),Z6380,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3616⟩,⟨⟨Z653,(R Z4979 u78 78),Z653,Z653⟩,⟨(R u65 Z1692 65),Z5650,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6833,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,(R Z4060 u78 78)⟩,⟨⟨(R u84 Z904 84),(R Z5237 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z5781 u106 106),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u121 Z3048 121),Z7162,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4431 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z999 84),Z5315,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u46 Z2143 46),Z5817,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 Z3204 126),Z7279,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4789 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),Z5434,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2336,Z6068,Z2336,Z2336⟩,⟨Z3471,Z7597,Z3471,Z3471⟩⟩,⟨⟨Z529,Z4899,Z529,Z529⟩,⟨Z1393,(R (R Z5558 u93 93) u127 127),Z1393,Z1393⟩,⟨(R u99 Z2651 99),Z6484,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3780⟩,⟨⟨Z758,(R (R Z5012 u78 78) u106 106),Z758,Z758⟩,⟨(R u99 Z1799 99),Z5687,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R Z2875 u103 103) u127 127),(R (R Z6936 u28 28) u92 92),(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩,(R Z4109 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4568 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1062,Z5354,Z1062,Z1062⟩,⟨(R u99 Z2230 99),Z5843,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3317,Z7349,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z342 7),(R Z4822 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1217,(R Z5465 u106 106),Z1217,Z1217⟩,⟨Z2412,(R (R Z6196 u28 28) u92 92),Z2412,Z2412⟩,⟨Z3528,(R (R Z7691 u28 28) u92 92),Z3528,Z3528⟩⟩,⟨⟨Z561,(R Z4944 u78 78),Z561,Z561⟩,⟨Z1566,Z5589,Z1566,Z1566⟩,⟨(R u52 Z2680 52),(R (R Z6566 u28 28) u92 92),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3835⟩,⟨⟨(R (R Z807 u78 78) u79 79),(R (R Z5035 u78 78) u127 127),(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨(R u104 (R u99 Z1851 99) 104),(R Z5704 u127 127),(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,⟨(R u121 Z2953 121),Z7010,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4236⟩⟩,⟨⟨⟨Z141,(R Z4648 u127 127),Z141,Z141⟩,⟨Z1103,Z5383,Z1103,Z1103⟩,⟨Z2253,Z5864,Z2253,Z2253⟩,⟨Z3355,Z7428,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z415 65),(R Z4848 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z5497,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2485 104),Z6304,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3579,(R (R Z7767 u28 28) u92 92),Z3579,Z3579⟩⟩,⟨⟨(R Z597 u92 92),(R Z4964 u78 78),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1641,Z5619,Z1641,Z1641⟩,⟨Z2769,Z6708,Z2769,Z2769⟩,Z3883⟩,⟨⟨Z873,(R Z5052 u78 78),Z873,Z873⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5769 u106 106),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u57 Z3019 57),Z7101,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4738 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z5410,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2285,(R (R Z5992 u28 28) u92 92),Z2285,Z2285⟩,⟨Z3424,Z7531,Z3424,Z3424⟩⟩,⟨⟨Z480,(R Z4875 u127 127),Z480,Z480⟩,⟨(R Z1340 u92 92),(R (R Z5522 u93 93) u106 106),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u121 Z2547 121),Z6408,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3632⟩,⟨⟨(R u46 Z659 46),(R Z4985 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5665 u106 106),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2830,(R (R Z6847 u28 28) u92 92),Z2830,Z2830⟩,(R (R Z4068 u78 78) u93 93)⟩,⟨⟨Z909,Z5249,Z909,Z909⟩,⟨(R u104 Z2073 104),(R (R Z5785 u106 106) u127 127),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R Z3069 u127 127),(R (R Z7192 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4371 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4391 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z940 u20 20),(R Z5268 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u57 Z2086 57),Z5792,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7217 u28 28) u92 92),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z247,(R Z4745 u78 78),Z247,Z247⟩,⟨(R u7 Z1145 7),(R Z5422 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2290 u106 106),Z6016,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3437,Z7561,Z3437,Z3437⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4884,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1364 u28 28),(R Z5530 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2560,Z6428,Z2560,Z2560⟩,Z3670⟩,⟨⟨(R u46 Z670 46),(R (R Z4990 u78 78) u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1726,(R Z5670 u106 106),Z1726,Z1726⟩,⟨Z2840,Z6873,Z2840,Z2840⟩,(R (R Z4084 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4456,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5330 u93 93) u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z2160 u58 58),(R Z5831 u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7303,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4796,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1184,Z5439,Z1184,Z1184⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z6130 u28 28) u92 92),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3501,Z7639,Z3501,Z3501⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z4927 u78 78) u106 106),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5570 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u99 Z2658 99),Z6512,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3803⟩,⟨⟨Z775,(R (R Z5017 u78 78) u106 106),Z775,Z775⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u103 103),Z5693,(R (R u99 (R Z1816 u67 67) 99) u103 103),(R (R u99 (R Z1816 u67 67) 99) u103 103)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R Z6961 u28 28) u92 92),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4580 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1075 u93 93),Z5360,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2242,(R Z5851 u127 127),Z2242,Z2242⟩,⟨Z3322,Z7366,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z365 71),Z4832,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1225 84),(R Z5471 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2427,Z6232,Z2427,Z2427⟩,⟨Z3547,Z7727,Z3547,Z3547⟩⟩,⟨⟨Z576,(R Z4949 u78 78),Z576,Z576⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5596,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6588,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3859⟩,⟨⟨(R u1 Z817 1),(R Z5040 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,(R Z5755 u106 106),Z1885,Z1885⟩,⟨(R u121 Z2958 121),(R (R Z7058 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4255⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4672 u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1114,(R Z5396 u127 127),Z1114,Z1114⟩,⟨Z2258,(R Z5871 u127 127),Z2258,Z2258⟩,⟨Z3378,(R (R Z7449 u28 28) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z427 65),(R Z4863 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5508 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u104 Z2500 104),Z6336,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3596,Z7786,Z3596,Z3596⟩⟩,⟨⟨Z620,(R (R Z4970 u78 78) u93 93),Z620,Z620⟩,⟨Z1656,Z5636,Z1656,Z1656⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6758,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,(R Z3976 u78 78)⟩,⟨⟨(R u84 Z891 84),Z5210,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5774 u106 106),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u57 Z3030 57),(R (R Z7131 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4331 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4407 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z945 84),(R Z5275 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u57 Z2099 57),(R Z5801 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7242,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4749 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1158 71),(R Z5426 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2294 u106 106),Z6044,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3446,Z7582,Z3446,Z3446⟩⟩,⟨⟨Z503,(R Z4888 u127 127),Z503,Z503⟩,⟨Z1384,(R (R Z5545 u93 93) u106 106),Z1384,Z1384⟩,⟨(R Z2607 u116 116),Z6452,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3752⟩,⟨⟨(R u7 Z714 7),(R Z4995 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u102 Z1744 102),Z5677,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2852,Z6897,Z2852,Z2852⟩,(R Z4096 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4464,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z5336 u93 93),Z1023,Z1023⟩,⟨Z2212,(R Z5836 u127 127),Z2212,Z2212⟩,⟨(R u126 Z3301 126),Z7328,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u67 67) 71) u79 79) u103 103),Z4800,(R (R (R u71 (R Z333 u67 67) 71) u79 79) u103 103),(R (R (R u71 (R Z333 u67 67) 71) u79 79) u103 103)⟩,⟨(R Z1204 u20 20),Z5445,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6168,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3517,Z7652,Z3517,Z3517⟩⟩,⟨⟨Z548,(R Z4935 u78 78),Z548,Z548⟩,⟨(R u126 Z1541 126),(R Z5578 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u52 Z2668 52),(R (R Z6536 u28 28) u92 92),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3821⟩,⟨⟨Z783,(R Z5022 u78 78),Z783,Z783⟩,⟨Z1833,(R Z5697 u127 127),Z1833,Z1833⟩,⟨(R u57 Z2941 57),(R (R Z6992 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4195⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4587 u106 106) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R Z5375 u106 106),Z1082,Z1082⟩,⟨Z2246,(R Z5856 u127 127),Z2246,Z2246⟩,⟨Z3333,Z7384,Z3333,Z3333⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4839 u106 106),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1235,Z5486,Z1235,Z1235⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R Z6256 u28 28) u92 92),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3564,(R (R Z7740 u28 28) u92 92),Z3564,Z3564⟩⟩,⟨⟨Z583,(R Z4953 u78 78),Z583,Z583⟩,⟨Z1606,(R Z5610 u106 106),Z1606,Z1606⟩,⟨(R Z2745 u61 61),Z6606,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3864⟩,⟨⟨(R u65 Z845 65),(R Z5044 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1895 u38 38),(R (R Z5760 u106 106) u127 127),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2962 121),Z7071,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4279⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4709,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1124,Z5401,Z1124,Z1124⟩,⟨Z2262,Z5972,Z2262,Z2262⟩,⟨Z3386,Z7464,Z3386,Z3386⟩⟩,⟨⟨Z440,(R (R Z4867 u106 106) u127 127),Z440,Z440⟩,⟨Z1320,(R Z5513 u93 93),Z1320,Z1320⟩,⟨(R u57 Z2518 57),(R (R Z6364 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,Z7837,Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R (R Z4974 u78 78) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R u1 Z1666 1),(R Z5646 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2813 126),(R (R Z6808 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4056 u78 78)⟩,⟨⟨(R u84 Z901 84),(R Z5222 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1997 7),(R (R Z5778 u106 106) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),Z7139,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4416 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z952 84),Z5308,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u121 Z2126 121),Z5808,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3200 126),(R (R Z7253 u28 28) u92 92),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u102 Z292 102),Z4782,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1167 71),(R (R Z5430 u93 93) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z2300 46),Z6060,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3458,(R (R Z7593 u28 28) u92 92),Z3458,Z3458⟩⟩,⟨⟨Z519,Z4895,Z519,Z519⟩,⟨(R Z1390 u92 92),(R (R (R Z5550 u93 93) u106 106) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2612 u116 116),Z6462,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3757⟩,⟨⟨(R u7 Z722 7),(R Z4999 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1762 u106 106),Z5682,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2872 u103 103) u127 127),Z6926,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R Z4104 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4560 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1047,Z5345,Z1047,Z1047⟩,⟨Z2222,Z5840,Z2222,Z2222⟩,⟨(R u126 Z3305 126),Z7339,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4814 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,Z5449,Z1210,Z1210⟩,⟨Z2403,Z6188,Z2403,Z2403⟩,⟨Z3524,Z7674,Z3524,Z3524⟩⟩,⟨⟨Z555,(R Z4940 u78 78),Z555,Z555⟩,⟨Z1554,(R Z5584 u93 93),Z1554,Z1554⟩,⟨(R u52 Z2674 52),(R (R Z6554 u28 28) u92 92),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3830⟩,⟨⟨Z804,(R Z5030 u78 78),Z804,Z804⟩,⟨(R u99 Z1846 99),(R Z5701 u127 127),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u121 Z2949 121),Z7003,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4636,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5379 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2250,Z5860,Z2250,Z2250⟩,⟨Z3351,(R (R Z7413 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z392 1),Z4844,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),(R Z5493 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u46 Z2458 46),Z6272,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3572,(R (R Z7758 u28 28) u92 92),Z3572,Z3572⟩⟩,⟨⟨(R Z593 u92 92),(R Z4960 u78 78),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5614 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2761,Z6664,Z2761,Z2761⟩,Z3880⟩,⟨⟨(R u65 Z856 65),(R Z5048 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1905 102),(R Z5766 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7078,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4291⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4732 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,Z5406,Z1128,Z1128⟩,⟨Z2276,Z5984,Z2276,Z2276⟩,⟨Z3415,Z7495,Z3415,Z3415⟩⟩,⟨⟨Z459,Z4871,Z459,Z459⟩,⟨(R Z1337 u92 92),(R Z5518 u93 93),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u121 Z2541 121),Z6392,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3617⟩,⟨⟨Z654,(R (R Z4981 u78 78) u106 106),Z654,Z654⟩,⟨(R u65 Z1694 65),(R Z5652 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2825,(R (R Z6839 u28 28) u92 92),Z2825,Z2825⟩,(R Z4063 u78 78)⟩,⟨⟨(R u84 Z905 84),Z5244,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5782 u106 106) u127 127),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u121 Z3058 121),Z7169,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4432 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1002 84),Z5319,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u46 Z2147 46),(R Z5822 u127 127),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 Z3206 126),Z7296,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4790,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),Z5435,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2342 u110 110),Z6070,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3472,Z7599,Z3472,Z3472⟩⟩,⟨⟨Z535,Z4901,Z535,Z535⟩,⟨Z1461,(R Z5562 u93 93),Z1461,Z1461⟩,⟨Z2652,Z6492,Z2652,Z2652⟩,Z3783⟩,⟨⟨Z764,(R (R Z5013 u78 78) u106 106),Z764,Z764⟩,⟨(R u99 Z1805 99),Z5688,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R (R Z2876 u103 103) u127 127),Z6937,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,(R Z4111 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4571 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1070 u93 93),Z5355,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u99 Z2233 99),Z5844,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3318,(R (R Z7353 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z361 71),(R Z4824 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1219 84),(R Z5466 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2413,Z6200,Z2413,Z2413⟩,⟨Z3530,(R (R Z7693 u28 28) u92 92),Z3530,Z3530⟩⟩,⟨⟨Z564,(R Z4945 u78 78),Z564,Z564⟩,⟨Z1574,Z5590,Z1574,Z1574⟩,⟨(R u52 Z2683 52),(R (R Z6568 u28 28) u92 92),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3837⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R Z5036 u78 78),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R u99 Z1853 99),Z5705,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u121 Z2954 121),Z7024,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4240⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4649,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1105,Z5384,Z1105,Z1105⟩,⟨Z2254,Z5866,Z2254,Z2254⟩,⟨Z3357,Z7430,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z418 65),(R Z4859 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R Z5498 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2487,Z6308,Z2487,Z2487⟩,⟨Z3589,Z7770,Z3589,Z3589⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4965 u78 78) u127 127),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1646,(R Z5624 u127 127),Z1646,Z1646⟩,⟨Z2770,Z6725,Z2770,Z2770⟩,Z3884⟩,⟨⟨Z882,(R Z5054 u78 78),Z882,Z882⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5770 u106 106),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u57 Z3020 57),(R (R Z7108 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4313 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4739 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5411 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2286,Z5996,Z2286,Z2286⟩,⟨Z3425,Z7533,Z3425,Z3425⟩⟩,⟨⟨(R Z487 u78 78),Z4876,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1341,(R Z5525 u93 93),Z1341,Z1341⟩,⟨(R u121 Z2548 121),(R (R Z6410 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3633⟩,⟨⟨(R u46 Z661 46),(R Z4986 u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5666 u106 106),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2831,Z6850,Z2831,Z2831⟩,(R Z4071 u78 78)⟩,⟨⟨Z915,Z5251,Z915,Z915⟩,⟨(R u104 Z2074 104),(R Z5786 u106 106),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3071,Z7196,Z3071,Z3071⟩,(R Z4372 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4392 u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z942 u20 20),(R Z5270 u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u57 Z2091 57),(R Z5795 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3121 u92 92) u116 116),Z7221,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z259,(R Z4746 u78 78),Z259,Z259⟩,⟨(R u7 Z1146 7),(R Z5423 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2291 u106 106),Z6020,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3441,(R (R Z7568 u28 28) u92 92),Z3441,Z3441⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4885,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1365 u28 28),(R (R Z5531 u93 93) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u52 Z2564 52),Z6436,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3708⟩,⟨⟨(R Z673 u30 30),(R (R Z4992 u78 78) u106 106),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1734 u38 38),(R (R Z5671 u106 106) u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2842,(R (R Z6891 u28 28) u92 92),Z2842,Z2842⟩,(R Z4087 u78 78)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4457,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5332 u93 93),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z2189,Z5832,Z2189,Z2189⟩,⟨(R (R Z3233 u61 61) u64 64),Z7314,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4797,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1196,Z5440,Z1196,Z1196⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z6132 u28 28) u92 92),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3503,(R (R Z7646 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z4930 u78 78),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5571 u93 93) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u99 Z2659 99),Z6520,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3805⟩,⟨⟨Z777,(R (R Z5018 u78 78) u106 106),Z777,Z777⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u103 103),Z5694,(R (R u99 (R Z1817 u67 67) 99) u103 103),(R (R u99 (R Z1817 u67 67) 99) u103 103)⟩,⟨(R u104 Z2914 104),Z6965,(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R (R Z4119 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4581 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,Z5361,Z1076,Z1076⟩,⟨Z2243,(R Z5852 u127 127),Z2243,Z2243⟩,⟨Z3323,Z7367,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z366 71),Z4834,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1226 84),(R (R Z5472 u106 106) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2428,Z6236,Z2428,Z2428⟩,⟨Z3548,(R (R Z7733 u28 28) u92 92),Z3548,Z3548⟩⟩,⟨⟨Z577,(R Z4950 u78 78),Z577,Z577⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5597 u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6592,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3860⟩,⟨⟨(R u1 Z823 1),(R (R Z5041 u78 78) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1888,(R Z5756 u106 106),Z1888,Z1888⟩,⟨(R u121 Z2959 121),Z7059,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4681,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1116,Z5397,Z1116,Z1116⟩,⟨Z2259,(R Z5872 u127 127),Z2259,Z2259⟩,⟨Z3382,Z7455,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z428 65),(R Z4864 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5509 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2503 u110 110),Z6348,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3608,Z7791,Z3608,Z3608⟩⟩,⟨⟨Z621,(R (R Z4971 u78 78) u93 93),Z621,Z621⟩,⟨(R Z1657 u92 92),(R Z5637 u127 127),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u126 Z2807 126),Z6773,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z3996 u93 93)⟩,⟨⟨(R u84 Z892 84),(R Z5212 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5775 u106 106),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z3031 57),(R (R Z7133 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4332 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4408 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z947 84),(R Z5291 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u121 Z2121 121),Z5804,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3195 126),Z7244,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4750 u78 78) u127 127),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u71 Z1161 71),(R Z5427 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2295,Z6048,Z2295,Z2295⟩,⟨Z3447,(R (R Z7588 u28 28) u92 92),Z3447,Z3447⟩⟩,⟨⟨Z514,Z4891,Z514,Z514⟩,⟨Z1386,(R (R Z5546 u93 93) u106 106),Z1386,Z1386⟩,⟨(R Z2608 u116 116),(R (R Z6454 u28 28) u92 92),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3753⟩,⟨⟨(R u7 Z716 7),(R Z4996 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1750 102),Z5678,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2855,Z6911,Z2855,Z2855⟩,(R Z4099 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4468 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,Z5340,Z1032,Z1032⟩,⟨(R Z2214 u35 35),(R Z5837 u127 127),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u126 Z3302 126),(R (R Z7333 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z334,Z4807,Z334,Z334⟩,⟨(R Z1205 u20 20),Z5446,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6172,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3519,Z7654,Z3519,Z3519⟩⟩,⟨⟨Z550,(R Z4937 u78 78),Z550,Z550⟩,⟨(R u126 Z1544 126),(R (R Z5580 u93 93) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u52 Z2669 52),(R (R Z6538 u28 28) u92 92),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3823⟩,⟨⟨Z801,(R Z5026 u78 78),Z801,Z801⟩,⟨(R u52 Z1834 52),Z5698,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u57 Z2945 57),(R (R Z6995 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4588 u106 106) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R Z5376 u106 106),Z1088,Z1088⟩,⟨Z2247,Z5857,Z2247,Z2247⟩,⟨Z3337,Z7394,Z3337,Z3337⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4840,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u57 Z1239 57),(R Z5487 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6260,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3566,(R (R Z7742 u28 28) u92 92),Z3566,Z3566⟩⟩,⟨⟨Z585,(R Z4954 u78 78),Z585,Z585⟩,⟨Z1614,(R Z5611 u106 106),Z1614,Z1614⟩,⟨Z2746,Z6626,Z2746,Z2746⟩,Z3866⟩,⟨⟨(R u65 Z847 65),(R Z5045 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,(R Z5761 u106 106),Z1897,Z1897⟩,⟨(R u121 Z2963 121),(R (R Z7072 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4283⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4716,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1125,(R Z5402 u127 127),Z1125,Z1125⟩,⟨Z2273,Z5974,Z2273,Z2273⟩,⟨Z3388,Z7475,Z3388,Z3388⟩⟩,⟨⟨Z452,Z4868,Z452,Z452⟩,⟨Z1322,(R Z5515 u93 93),Z1322,Z1322⟩,⟨(R u57 Z2521 57),Z6368,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3614,Z7839,Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),(R (R Z4977 u78 78) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨(R u1 Z1677 1),Z5648,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6812,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,(R Z4057 u78 78)⟩,⟨⟨(R u84 Z902 84),(R Z5227 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5779 u106 106),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u121 Z3046 121),Z7141,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4419 u93 93) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z969 u67 67),Z5310,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u121 Z2128 121),(R Z5810 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3201 126),Z7259,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4785 u93 93),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1169 71),Z5431,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u46 Z2304 46),(R (R Z6062 u28 28) u92 92),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3469,(R (R Z7594 u28 28) u92 92),Z3469,Z3469⟩⟩,⟨⟨Z522,Z4896,Z522,Z522⟩,⟨(R Z1391 u92 92),(R Z5553 u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2613,Z6472,Z2613,Z2613⟩,Z3763⟩,⟨⟨(R u7 Z723 7),(R Z5000 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 Z1793 99),Z5684,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R Z2873 u127 127),Z6928,(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R Z4107 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4564 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1049,Z5346,Z1049,Z1049⟩,⟨(R u99 Z2223 99),Z5841,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u126 Z3306 126),Z7342,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4816 u93 93) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1213 84),Z5452,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2404,Z6192,Z2404,Z2404⟩,⟨Z3525,Z7675,Z3525,Z3525⟩⟩,⟨⟨Z557,(R (R Z4942 u78 78) u106 106),Z557,Z557⟩,⟨Z1557,(R (R Z5586 u93 93) u127 127),Z1557,Z1557⟩,⟨(R u52 Z2677 52),(R (R Z6556 u28 28) u92 92),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3832⟩,⟨⟨(R (R Z805 u78 78) u79 79),(R Z5032 u78 78),(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨(R u99 Z1848 99),Z5702,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u121 Z2951 121),Z7005,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4224⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4640,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5380 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2251,(R Z5861 u127 127),Z2251,Z2251⟩,⟨Z3352,Z7417,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z396 1),Z4846,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1251 57),Z5495,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2461,Z6284,Z2461,Z2461⟩,⟨Z3574,(R (R Z7763 u28 28) u92 92),Z3574,Z3574⟩⟩,⟨⟨(R Z595 u92 92),(R Z4961 u78 78),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1634,(R Z5615 u106 106),Z1634,Z1634⟩,⟨Z2766,Z6672,Z2766,Z2766⟩,Z3881⟩,⟨⟨Z859,(R Z5049 u78 78),Z859,Z859⟩,⟨(R Z1923 u103 103),(R (R Z5767 u106 106) u127 127),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7091,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4303⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4735 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R Z5407 u127 127),Z1129,Z1129⟩,⟨Z2277,Z5988,Z2277,Z2277⟩,⟨Z3417,Z7518,Z3417,Z3417⟩⟩,⟨⟨Z462,Z4873,Z462,Z462⟩,⟨(R Z1338 u92 92),(R Z5519 u93 93),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u121 Z2542 121),Z6400,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3619⟩,⟨⟨(R u46 Z656 46),(R Z4983 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u65 Z1695 65),(R Z5663 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2826,(R (R Z6842 u28 28) u92 92),Z2826,Z2826⟩,(R Z4064 u78 78)⟩,⟨⟨(R u84 Z906 84),Z5245,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5783 u106 106),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u121 Z3059 121),Z7182,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4440,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1008 84),Z5320,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u46 Z2149 46),(R Z5827 u127 127),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 Z3208 126),(R (R Z7297 u28 28) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4791,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1175 71),Z5436,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2344 u110 110),Z6080,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3491,Z7619,Z3491,Z3491⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z4902 u127 127),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1464,(R Z5563 u93 93),Z1464,Z1464⟩,⟨(R u99 Z2655 99),(R (R Z6494 u28 28) u92 92),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3795⟩,⟨⟨Z770,(R (R Z5014 u78 78) u106 106),Z770,Z770⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u103 103),Z5690,(R (R u99 (R Z1813 u67 67) 99) u103 103),(R (R u99 (R Z1813 u67 67) 99) u103 103)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6940,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,(R Z4112 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4575 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1072,Z5356,Z1072,Z1072⟩,⟨Z2234,(R Z5846 u127 127),Z2234,Z2234⟩,⟨Z3319,(R (R Z7356 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4825 u93 93) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1220 84),(R Z5467 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2415,Z6212,Z2415,Z2415⟩,⟨Z3531,Z7699,Z3531,Z3531⟩⟩,⟨⟨(R Z572 u28 28),(R Z4946 u78 78),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1579,Z5591,Z1579,Z1579⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6570,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3841⟩,⟨⟨(R Z809 u79 79),(R Z5037 u78 78),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u104 Z1857 104),(R Z5706 u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2955 121),Z7026,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4241⟩⟩,⟨⟨⟨Z163,Z4651,Z163,Z163⟩,⟨Z1107,Z5387,Z1107,Z1107⟩,⟨Z2255,(R Z5867 u127 127),Z2255,Z2255⟩,⟨Z3372,Z7438,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z421 65),(R Z4860 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z5502 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u104 Z2489 104),(R (R Z6310 u28 28) u92 92),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3591,Z7772,Z3591,Z3591⟩⟩,⟨⟨Z599,(R (R Z4966 u78 78) u93 93),Z599,Z599⟩,⟨(R Z1653 u92 92),(R Z5631 u127 127),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2771,(R (R Z6738 u28 28) u92 92),Z2771,Z2771⟩,Z3885⟩,⟨⟨Z884,(R (R Z5056 u78 78) u127 127),Z884,Z884⟩,⟨(R u102 Z1957 102),(R Z5771 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3021 57),Z7114,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4741 u78 78) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),Z5415,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2287,Z5998,Z2287,Z2287⟩,⟨Z3427,Z7535,Z3427,Z3427⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4879,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1358,(R Z5526 u93 93),Z1358,Z1358⟩,⟨(R u121 Z2550 121),(R (R Z6412 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3661⟩,⟨⟨Z663,(R Z4987 u78 78),Z663,Z663⟩,⟨(R u65 Z1703 65),(R Z5667 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2834,Z6852,Z2834,Z2834⟩,(R Z4072 u78 78)⟩,⟨⟨Z917,Z5253,Z917,Z917⟩,⟨(R u104 Z2075 104),(R (R Z5787 u106 106) u127 127),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u52 Z3079 52),Z7198,(R u52 Z3079 52),(R u52 Z3079 52)⟩,(R Z4376 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27745 ok27745)
