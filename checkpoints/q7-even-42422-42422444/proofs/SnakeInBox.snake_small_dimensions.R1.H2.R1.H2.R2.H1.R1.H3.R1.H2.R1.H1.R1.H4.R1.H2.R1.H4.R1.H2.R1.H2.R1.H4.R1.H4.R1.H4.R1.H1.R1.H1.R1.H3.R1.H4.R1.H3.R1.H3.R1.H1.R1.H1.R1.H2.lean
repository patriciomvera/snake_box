import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s32548 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125353654517818) (lf 57349) (lf 57349)) (node (lf 2885984291) (lf 8486511174787770613804) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 131956831289446) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056371) (lf 1044931881982099498) (lf 2056371) (lf 2056371))) (node (node (lf 1400971) (lf 85772107743256) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 126455917625396) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396716473473078771728) (lf 1130496975696117792) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3244301)) (node (node (lf 1286291) (lf 6641602571436743295004) (lf 1286291) (lf 1286291)) (node (lf 11215908654132681342992) (lf 13422362682) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245099679) (lf 1130534361105285182) (lf 122610245099679) (lf 122610245099679)) (lf 3440961)) (node (node (lf 1286173) (lf 8412724189696705167388) (lf 1286173) (lf 1286173)) (node (lf 1414162721943142426) (lf 136352327729216) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 132506789404873) (lf 6125039690877872898070) (lf 132506789404873) (lf 132506789404873)) (lf 3473785))) (node (node (node (lf 1597573) (lf 12885426183) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 136350985551916) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453641) (lf 137997836746760) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117028512710705334) (lf 108864402407486) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 647185) (lf 819738698957897752) (lf 647185) (lf 647185)) (node (lf 1351106279510458404) (lf 7896071254737473241142) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14430036119) (lf 1130512369127571492) (lf 14430036119) (lf 14430036119)) (lf 3490073)) (node (node (lf 47830836387863) (lf 8043591149838238384156) (lf 47830836387863) (lf 47830836387863)) (node (lf 16174817457) (lf 125351439925306) (lf 16174817457) (lf 16174817457)) (node (lf 1859683) (lf 138004682096720) (lf 1859683) (lf 1859683)) (lf 3244363)) (node (node (lf 2080595991) (lf 131951865233436) (lf 2080595991) (lf 2080595991)) (node (lf 11732417495893935505438) (lf 981902373625217110) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1630363545429098538) (lf 1071984264730230806) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 819740903148535836))) (node (node (node (lf 4630814725) (lf 14362402902) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 1116991671687921716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410416439491) (lf 1130534357749841932) (lf 120410416439491) (lf 120410416439491)) (node (lf 140754267504828) (lf 122059347443786) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1433759) (lf 1116976278525132824) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486540) (lf 8855401025763917086774) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16711950537) (lf 1130534359494672422) (lf 16711950537) (lf 16711950537)) (lf 3309863)) (node (node (lf 1253401) (lf 8855256896282189807644) (lf 1253401) (lf 1253401)) (node (lf 12282388643) (lf 8412616123096857378880) (lf 12282388643) (lf 12282388643)) (node (lf 129757943210210) (lf 122054918258696) (lf 129757943210210) (lf 129757943210210)) (lf 3318163)) (node (node (lf 8191210140627843104918) (lf 8264961094718503436332) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691421857) (lf 1008926170412744794) (lf 106115691421857) (lf 106115691421857)) (node (lf 110620845065368920025317422) (lf 10737975328) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 900814492534374444))) (node (node (node (lf 1122313) (lf 131948912394247) (lf 1122313) (lf 1122313)) (node (lf 11208532105) (lf 8412679166894570913844) (lf 11208532105) (lf 11208532105)) (node (lf 6375989319) (lf 1130491477735243802) (lf 6375989319) (lf 6375989319)) (node (lf 3318163) (lf 127556636950596) (lf 3318163) (lf 3318163))) (node (node (lf 11879456909) (lf 119856968712216) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 1035927976967716918) (lf 12819243183) (lf 12819243183)) (node (lf 794715) (lf 1130525564072607792) (lf 794715) (lf 794715)) (lf 3473717)) (node (node (lf 32437673631771) (lf 8265006121918684200988) (lf 32437673631771) (lf 32437673631771)) (node (lf 11437512784544503578646) (lf 1008911876761583680) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135805324288199) (lf 6272586616372495335436) (lf 135805324288199) (lf 135805324288199)) (lf 3285391)) (node (node (lf 106113677910173) (lf 8486367059599694495788) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624729795) (lf 126458870415456) (lf 13624729795) (lf 13624729795)) (node (lf 132507057856689) (lf 15570599972) (lf 132507057856689) (lf 132507057856689)) (lf 900819990092513334)))) (node (node (node (node (lf 548869) (lf 1105978) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 8486529189186280128556) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 16643981418) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121147495) (lf 1044943976610185258) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887580933094851559428) (lf 8412490000317058220056) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 90068884478223274941366282) (lf 136351522422836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839151123) (lf 1130512368859136032) (lf 5839151123) (lf 5839151123)) (lf 3162383)) (node (node (lf 12147957893) (lf 7379472334386467536924) (lf 12147957893) (lf 12147957893)) (node (lf 11216124835161333678096) (lf 117654858416186) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1008928926708908190) (lf 138004682096708) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178821)) (node (node (lf 2214830093) (lf 9150593952646429409308) (lf 2214830093) (lf 2214830093)) (node (lf 12685058221) (lf 117661166649416) (lf 12685058221) (lf 12685058221)) (node (lf 15638257865) (lf 91269531746326) (lf 15638257865) (lf 15638257865)) (lf 3219847))) (node (node (node (lf 1335435) (lf 963880280480464968) (lf 1335435) (lf 1335435)) (node (lf 11611185315) (lf 8264961099116549947444) (lf 11611185315) (lf 11611185315)) (node (lf 128106595147913) (lf 1130488178260787212) (lf 128106595147913) (lf 128106595147913)) (node (lf 25233924214) (lf 130854635290686) (lf 25233924214) (lf 25233924214))) (node (node (lf 81605370723245044590002182) (lf 8264961083723387158552) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460059301) (lf 864791191127326774) (lf 103915460059301) (lf 103915460059301)) (node (lf 1843415) (lf 138004279885860) (lf 1843415) (lf 1843415)) (lf 3277083)) (node (node (lf 84023517546408279848181766) (lf 8855247889082935050268) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1466419) (lf 126450951569466) (lf 1466419) (lf 1466419)) (node (lf 7181492323) (lf 7305586267904576503816) (lf 7181492323) (lf 7181492323)) (lf 3178833)) (node (node (lf 6375596055) (lf 7084360466799689891884) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372703) (lf 123159664394326) (lf 106115691372703) (lf 106115691372703)) (node (lf 16175177901) (lf 91269800181786) (lf 16175177901) (lf 16175177901)) (lf 900805696441352220))) (node (node (node (lf 1155205) (lf 119856096428122) (lf 1155205) (lf 1155205)) (node (lf 10846928735012479320070) (lf 8265006135112823734324) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1654924) (lf 1130494776001740822) (lf 1654924) (lf 1654924)) (node (lf 17248952545) (lf 15972810832) (lf 17248952545) (lf 17248952545))) (node (node (lf 1187857) (lf 8412580072309605793816) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 8855419040162426601526) (lf 3288719403) (lf 3288719403)) (node (lf 1117015867253129368) (lf 138000118349866) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3309867)) (node (node (lf 1261025489527685128) (lf 963856087936090140) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 169328347856932) (lf 109964048269376) (lf 169328347856932) (lf 169328347856932)) (node (lf 129757943210148) (lf 7305766411889671651336) (lf 129757943210148) (lf 129757943210148)) (lf 3375461)) (node (node (lf 53328528793625) (lf 8855256905078282829868) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557105825) (lf 125358956118106) (lf 106115557105825) (lf 106115557105825)) (node (lf 131957436235982) (lf 15570567200) (lf 131957436235982) (lf 131957436235982)) (lf 819754091852234759))) (node (node (node (lf 9740205143287027277830) (lf 16644137080) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15637733513) (lf 117659824472116) (lf 15637733513) (lf 15637733513)) (node (lf 14966972619) (lf 1130500273828397082) (lf 14966972619) (lf 14966972619)) (node (lf 3482023) (lf 1044946177512521798) (lf 3482023) (lf 3482023))) (node (node (lf 792721505079361672) (lf 8855446045267516456984) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16040452267) (lf 1080963973644107830) (lf 16040452267) (lf 16040452267)) (node (lf 1826911) (lf 16845946950) (lf 1826911) (lf 1826911)) (lf 3522871)) (node (node (lf 50031738707987) (lf 8855301932278463594524) (lf 50031738707987) (lf 50031738707987)) (node (lf 100617327796375) (lf 8486529200181396406336) (lf 100617327796375) (lf 100617327796375)) (node (lf 135805726941383) (lf 7453232280287582666764) (lf 135805726941383) (lf 135805726941383)) (lf 3408241)) (node (node (lf 106113677893777) (lf 7896107278036934131756) (lf 106113677893777) (lf 106113677893777)) (node (lf 55530236715075) (lf 131956428636256) (lf 55530236715075) (lf 55530236715075)) (node (lf 1153054011731837104) (lf 11140628518) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1008906381418037302)))) (node (node (node (node (lf 286739) (lf 900825483422728203) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 125355869110316) (lf 12013854883) (lf 12013854883)) (node (lf 7896134315035445444742) (lf 1130491476527284232) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7986798647) (lf 11811717168) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537279629) (lf 810731499703140376) (lf 10537279629) (lf 10537279629)) (node (lf 95669055742090) (lf 1008906378532044854) (lf 95669055742090) (lf 95669055742090)) (node (lf 52232641372183) (lf 138004279853088) (lf 52232641372183) (lf 52232641372183)) (lf 3293455)) (node (node (lf 1286277) (lf 8855211860285916020764) (lf 1286277) (lf 1286277)) (node (lf 16174686383) (lf 1035947767908483130) (lf 16174686383) (lf 16174686383)) (node (lf 6510338081) (lf 138004280164422) (lf 6510338081) (lf 6510338081)) (lf 3342661)) (node (node (lf 10805813389) (lf 125354795368476) (lf 10805813389) (lf 10805813389)) (node (lf 1564735) (lf 125357748158536) (lf 1564735) (lf 1564735)) (node (lf 15638241481) (lf 108861718052886) (lf 15638241481) (lf 15638241481)) (lf 702645113813434392))) (node (node (node (lf 1597603) (lf 1080973870792310856) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 9150404814656219037748) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 1130496974353940492) (lf 58829979639883) (lf 58829979639883)) (node (lf 140754200477928) (lf 1900612) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1433745) (lf 8855256894083166552088) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 8486403093894271664182) (lf 97318390243469) (lf 97318390243469)) (node (lf 16711950551) (lf 16845684774) (lf 16711950551) (lf 16711950551)) (lf 3277089)) (node (node (lf 100615985488019) (lf 7084369465202851627036) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557187603) (lf 136347495776314) (lf 3557187603) (lf 3557187603)) (node (lf 15369789603) (lf 1044923083607244808) (lf 15369789603) (lf 15369789603)) (lf 3293521)) (node (node (lf 12819112095) (lf 8486313016404165951532) (lf 12819112095) (lf 12819112095)) (node (lf 864796144030826654) (lf 8855473100950141190230) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1957999) (lf 122056126218266) (lf 1957999) (lf 1957999)) (lf 1035913685262712860))) (node (node (node (lf 73735) (lf 1117015862219309152) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 9150449850652492824628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 1130507970141470742) (lf 1695823) (lf 1695823)) (node (lf 3162371) (lf 891817184522174526) (lf 3162371) (lf 3162371))) (node (node (lf 2214731785) (lf 9150449835259330035736) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 1008906379203444790) (lf 3154468903) (lf 3154468903)) (node (lf 6107586587) (lf 1130525563669954602) (lf 6107586587) (lf 6107586587)) (lf 3178801)) (node (node (lf 1253527) (lf 1035913683047759900) (lf 1253527) (lf 1253527)) (node (lf 12685058227) (lf 963875880487796800) (lf 12685058227) (lf 12685058227)) (node (lf 13208400242012121219142) (lf 127552476184584) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359079)) (node (node (lf 53330676293661) (lf 1035922479140782124) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231151776) (lf 1080983764853407834) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1080995317645164718) (lf 127554086797344) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1116991672963498036))) (node (node (node (lf 13490069641) (lf 702645108646051864) (lf 13490069641) (lf 13490069641)) (node (lf 15637815433) (lf 8486511179185817124916) (lf 15637815433) (lf 15637815433)) (node (lf 16040845519) (lf 1130512368456482842) (lf 16040845519) (lf 16040845519)) (node (lf 3178761) (lf 130857453862992) (lf 3178761) (lf 3178761))) (node (node (lf 1237139) (lf 1026904285038542872) (lf 1237139) (lf 1237139)) (node (lf 8781505959783715651750) (lf 900825483422728250) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 105784551419033653416149022) (lf 2056424) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473723)) (node (node (lf 85232590957989897410068490) (lf 109961632350236) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107989974220161190) (lf 125357211287616) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8781695141208057757862) (lf 9395896332) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359091)) (node (node (lf 7084274890716363292816) (lf 8486466138791496826924) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1630279) (lf 1080989262411546724) (lf 1630279) (lf 1630279)) (node (lf 974899) (lf 122056931524646) (lf 974899) (lf 974899)) (lf 1080963975456096310)))) (node (node (node (node (lf 1106053) (lf 105560230330379) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 1116987273641803820) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 1130500272620437512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712130743) (lf 15570698288) (lf 16712130743) (lf 16712130743))) (node (node (lf 11611119757) (lf 8412526029114077249560) (lf 11611119757) (lf 11611119757)) (node (lf 26941055131685) (lf 1080963973643714614) (lf 26941055131685) (lf 26941055131685)) (node (lf 14967038151) (lf 1130500274499485732) (lf 14967038151) (lf 14967038151)) (lf 3277079)) (node (node (lf 1237015) (lf 810733698726395932) (lf 1237015) (lf 1237015)) (node (lf 16174686381) (lf 1026943867054456890) (lf 16174686381) (lf 16174686381)) (node (lf 17248821471) (lf 138004280197194) (lf 17248821471) (lf 17248821471)) (lf 3293511)) (node (node (lf 2214846491) (lf 1080949679992946716) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211759) (lf 13422641224) (lf 35738356211759) (lf 35738356211759)) (node (lf 16712016073) (lf 130851950936086) (lf 16712016073) (lf 16712016073)) (lf 1080947482781679640))) (node (node (node (lf 2483101701) (lf 13422362635) (lf 2483101701) (lf 2483101701)) (node (lf 12148056197) (lf 1008905279020417076) (lf 12148056197) (lf 12148056197)) (node (lf 99740291233317385788735498) (lf 1130512367516958732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056381) (lf 122059079008326) (lf 2056381) (lf 2056381))) (node (node (lf 1695883) (lf 1008889885857628184) (lf 1695883) (lf 1695883)) (node (lf 130303739076749) (lf 8265105215404137693238) (lf 130303739076749) (lf 130303739076749)) (node (lf 1843353) (lf 1130514568285077542) (lf 1843353) (lf 1843353)) (lf 3162407)) (node (node (lf 7895918115861830975622) (lf 8264961085922410414108) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959840787) (lf 16643981370) (lf 3959840787) (lf 3959840787)) (node (lf 1876069) (lf 9127362568) (lf 1876069) (lf 1876069)) (lf 3490135)) (node (node (lf 14966579355) (lf 819749694074175532) (lf 14966579355) (lf 14966579355)) (node (lf 175926223028272) (lf 131955757547606) (lf 175926223028272) (lf 175926223028272)) (node (lf 62129856897103) (lf 747685504442744864) (lf 62129856897103) (lf 62129856897103)) (lf 1080949681804935196))) (node (node (node (lf 1122439) (lf 1117018061242564708) (lf 1122439) (lf 1122439)) (node (lf 15503581351) (lf 8486403092794760036404) (lf 15503581351) (lf 15503581351)) (node (lf 7449747535) (lf 137998776270870) (lf 7449747535) (lf 7449747535)) (node (lf 3227907) (lf 891817185193279550) (lf 3227907) (lf 3227907))) (node (node (lf 5436088337) (lf 900803495471939608) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 1026920777712959542) (lf 7449468967) (lf 7449468967)) (node (lf 137453853434058) (lf 1130507971886301232) (lf 137453853434058) (lf 137453853434058)) (lf 3326257)) (node (node (lf 10805780617) (lf 10469457948) (lf 10805780617) (lf 10805780617)) (node (lf 1499191) (lf 8855419045659984740416) (lf 1499191) (lf 1499191)) (node (lf 128108608643239) (lf 6051207673089068548108) (lf 128108608643239) (lf 128108608643239)) (lf 3391851)) (node (node (lf 87045020344130017658339344) (lf 11543199788) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1597507) (lf 8486529217773582450784) (lf 1597507) (lf 1597507)) (node (lf 202317723713616) (lf 1044928583044513828) (lf 202317723713616) (lf 202317723713616)) (lf 12080734260))) (node (node (node (lf 352267) (lf 8486204919017992585240) (lf 352267) (lf 352267)) (node (lf 127554490237064) (lf 8486529193584326639668) (lf 127554490237064) (lf 127554490237064)) (node (lf 62128917192777) (lf 138004279803930) (lf 62128917192777) (lf 62128917192777)) (lf 3293449)) (node (node (lf 12013723795) (lf 126454038577176) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605713) (lf 981894675969933370) (lf 35737416605713) (lf 35737416605713)) (node (lf 123710025195735) (lf 1130514569895690302) (lf 123710025195735) (lf 123710025195735)) (lf 3309887)) (node (node (lf 8043492070650799079562) (lf 8412697168098940895260) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653868811560468630) (lf 1116998268758081600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132506789404901) (lf 1044943974596919308) (lf 132506789404901) (lf 132506789404901)) (lf 3375481)) (node (node (lf 8265006124671624741008) (lf 981879283881033772) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 56630687948871) (lf 131956697071716) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056439) (lf 1044943976341749798) (lf 2056439) (lf 2056439)) (lf 12214951990))))) (node (node (node (node (node (lf 90117) (lf 126452897726522) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 1008900881645305900) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 136354877866086) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859763) (lf 122057199960106) (lf 1859763) (lf 1859763))) (node (node (lf 1663115) (lf 6641602569237720039448) (lf 1663115) (lf 1663115)) (node (lf 58827831894059) (lf 1116991671688314932) (lf 58827831894059) (lf 58827831894059)) (node (lf 101553901350691461298454544) (lf 1130500274231050272) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3260685)) (node (node (lf 1482899) (lf 6715389547731715719196) (lf 1482899) (lf 1482899)) (node (lf 11216124835161333678124) (lf 981902372551442490) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1008928926708973774) (lf 138001997414468) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3473729)) (node (node (lf 18143888236557) (lf 8486511165991677591580) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559221) (lf 8412679177889687191624) (lf 12953559221) (lf 12953559221)) (node (lf 16175145191) (lf 87970996813846) (lf 16175145191) (lf 16175145191)) (lf 3506553))) (node (node (node (lf 1335431) (lf 12885426187) (lf 1335431) (lf 1335431)) (node (lf 55528357404677) (lf 819754092120686644) (lf 55528357404677) (lf 55528357404677)) (node (lf 44535120437257) (lf 1130525561388253192) (lf 44535120437257) (lf 44535120437257)) (node (lf 2039929) (lf 12751339582) (lf 2039929) (lf 2039929))) (node (node (lf 385035) (lf 7084369463003828371480) (lf 385035) (lf 385035)) (node (lf 1351106279510458380) (lf 8265006136212335362102) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16577650839) (lf 1130514568150859812) (lf 16577650839) (lf 16577650839)) (lf 3162395)) (node (node (lf 47832447000599) (lf 8264952078723155656732) (lf 47832447000599) (lf 47832447000599)) (node (lf 16174686353) (lf 1080989262411497530) (lf 16174686353) (lf 16174686353)) (node (lf 6913040483) (lf 138004280361054) (lf 6913040483) (lf 6913040483)) (lf 3260747)) (node (node (lf 4228112411) (lf 136349911810076) (lf 4228112411) (lf 4228112411)) (node (lf 11732417495893667069982) (lf 119861129461846) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1630361895557480490) (lf 6125039693076896153626) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 819740897712504843))) (node (node (node (lf 9463472261) (lf 1008926172627337306) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 12080070708) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 1130488178931875862) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17249018097) (lf 15570911306) (lf 17249018097) (lf 17249018097))) (node (node (lf 1695903) (lf 10201022488) (lf 1695903) (lf 1695903)) (node (lf 8707709974640019669132) (lf 9150548930943806783542) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101141145) (lf 1130500274902138922) (lf 15101141145) (lf 15101141145)) (lf 3162411)) (node (node (lf 18143619768329) (lf 100066027552796) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282388627) (lf 8486403099391829803072) (lf 12282388627) (lf 12282388627)) (node (lf 1062977070778040484) (lf 15570370568) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3342687)) (node (node (lf 1318945) (lf 8412535047308448284716) (lf 1318945) (lf 1318945)) (node (lf 106115691323553) (lf 9150593986731289870426) (lf 106115691323553) (lf 106115691323553)) (node (lf 13503521126143398363182) (lf 108862389141536) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 981879286095626284))) (node (node (node (lf 9739988966106397196292) (lf 136348770959466) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637733541) (lf 8486466143189543338036) (lf 15637733541) (lf 15637733541)) (node (lf 7449731143) (lf 1130493676758532122) (lf 7449731143) (lf 7449731143)) (node (lf 3326211) (lf 127556905418820) (lf 3326211) (lf 3326211))) (node (node (lf 10805715081) (lf 8412724187497681911832) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 8855473083357955145782) (lf 16040468655) (lf 16040468655)) (node (lf 745501) (lf 138004279984176) (lf 745501) (lf 745501)) (lf 3506485)) (node (node (lf 50029725442067) (lf 8412580074508629049372) (lf 50029725442067) (lf 50029725442067)) (node (lf 11437512780695877238806) (lf 8855446067257749012544) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135805324288167) (lf 90169349013516) (lf 135805324288167) (lf 135805324288167)) (lf 3309935)) (node (node (lf 123705863954589) (lf 864785693569187884) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235342531) (lf 1117015860944126048) (lf 15235342531) (lf 15235342531)) (node (lf 1153054011731837160) (lf 93469628776486) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 963870384875814966)))) (node (node (node (node (lf 286727) (lf 475147) (lf 286727) (lf 286727)) (node (lf 12013838499) (lf 1026915280154820652) (lf 12013838499) (lf 12013838499)) (node (lf 127007486173379) (lf 136355548954736) (lf 127007486173379) (lf 127007486173379)) (node (lf 8121147479) (lf 8781541985277836836906) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887652990688889487364) (lf 774702705905336344) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90068884532267569981440010) (lf 864791188308705334) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12470404365078690807826) (lf 1130514567882424352) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3211535)) (node (node (lf 1253509) (lf 7895981168451274506268) (lf 1253509) (lf 1253509)) (node (lf 11216124835161333661712) (lf 1117010363385823290) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1008928926440472734) (lf 1130514570432561222) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3195205)) (node (node (lf 10805813403) (lf 123155772080156) (lf 10805813403) (lf 10805813403)) (node (lf 12685058205) (lf 119860189937736) (lf 12685058205) (lf 12685058205)) (node (lf 136905372803301) (lf 6494019608349008805910) (lf 136905372803301) (lf 136905372803301)) (lf 3416479))) (node (node (node (lf 1597579) (lf 1008916276754251848) (lf 1597579) (lf 1597579)) (node (lf 12148056227) (lf 8412535051706494795828) (lf 12148056227) (lf 12148056227)) (node (lf 15638012041) (lf 1130491476795719692) (lf 15638012041) (lf 15638012041)) (node (lf 3080313) (lf 13288128580) (lf 3080313) (lf 3080313))) (node (node (lf 1187979) (lf 8412535036313332006936) (lf 1187979) (lf 1187979)) (node (lf 95119232770189) (lf 8855301946572114755638) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761481) (lf 1130534359360454692) (lf 1761481) (lf 1761481)) (lf 3178785)) (node (node (lf 84023517546408279781031942) (lf 9150395794262824747036) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691421747) (lf 1080990361923141690) (lf 3691421747) (lf 3691421747)) (node (lf 7181459523) (lf 84671522357256) (lf 7181459523) (lf 7181459523)) (lf 3211601)) (node (node (lf 6375858207) (lf 7379508371979579588652) (lf 6375858207) (lf 6375858207)) (node (lf 105565935550638) (lf 8486529212276024311894) (lf 105565935550638) (lf 105565935550638)) (node (lf 1941733) (lf 1044928582373425178) (lf 1941733) (lf 1941733)) (lf 963856091224653852))) (node (node (node (lf 11074117765) (lf 14630469639) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 8412580087702768582708) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15839346828) (lf 1130496975025029142) (lf 15839346828) (lf 15839346828)) (node (lf 17248952513) (lf 15571075166) (lf 17248952513) (lf 17248952513))) (node (node (lf 1140957193) (lf 8486367048604578218008) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 119858981978166) (lf 3288719399) (lf 3288719399)) (node (lf 1794139) (lf 1130512369530224682) (lf 1794139) (lf 1794139)) (lf 3391789)) (node (node (lf 153933775577096) (lf 981870486714007580) (lf 153933775577096) (lf 153933775577096)) (node (lf 169328347856932) (lf 8265105220901695832128) (lf 169328347856932) (lf 169328347856932)) (node (lf 1892455) (lf 855758701360300040) (lf 1892455) (lf 1892455)) (lf 3391845)) (node (node (lf 18143888220177) (lf 9150404810258172526636) (lf 18143888220177) (lf 18143888220177)) (node (lf 141300197630113) (lf 1035947768177016922) (lf 141300197630113) (lf 141300197630113)) (node (lf 131957436235950) (lf 130852622024736) (lf 131957436235950) (lf 131957436235950)) (lf 819754091852234763))) (node (node (node (lf 9731907717) (lf 6346382606463792283672) (lf 9731907717) (lf 9731907717)) (node (lf 11879620745) (lf 8265123228703135580212) (lf 11879620745) (lf 11879620745)) (node (lf 16040714443) (lf 16845586458) (lf 16040714443) (lf 16040714443)) (node (lf 3514795) (lf 127556637032518) (lf 3514795) (lf 3514795))) (node (node (lf 1204243) (lf 9150593950447406153752) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 12214681654) (lf 12819226791) (lf 12819226791)) (node (lf 53332690034775) (lf 16845979722) (lf 53332690034775) (lf 53332690034775)) (lf 3359035)) (node (node (lf 85231410240267290920763402) (lf 9150449837458353291292) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642742935) (lf 1026926275271098432) (lf 105015642742935) (lf 105015642742935)) (node (lf 131407143297191) (lf 93467883945996) (lf 131407143297191) (lf 131407143297191)) (lf 3457393)) (node (node (lf 123708011454621) (lf 900814490588217388) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530236715013) (lf 136354475212896) (lf 55530236715013) (lf 55530236715013)) (node (lf 1153054011731804336) (lf 108862791794726) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 1026920777309929483)))) (node (node (node (node (lf 548883) (lf 900825487919087680) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 1035922479409578028) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 1130493675550572552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986667575) (lf 108863462883376) (lf 7986667575) (lf 7986667575))) (node (node (lf 11611021453) (lf 7084360455804573614104) (lf 11611021453) (lf 11611021453)) (node (lf 94569476931722) (lf 1026920777309962294) (lf 94569476931722) (lf 94569476931722)) (node (lf 12618104422856248672326) (lf 1130534359092019232) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3326223)) (node (node (lf 1482909) (lf 9150359765465805717532) (lf 1482909) (lf 1482909)) (node (lf 132504104607919) (lf 119853881704506) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332689952801) (lf 1130534361642156102) (lf 53332689952801) (lf 53332689952801)) (lf 3162439)) (node (node (lf 12684861581) (lf 1035913683316555804) (lf 12684861581) (lf 12684861581)) (node (lf 35738356244535) (lf 1035937872572366920) (lf 35738356244535) (lf 35738356244535)) (node (lf 136905372803273) (lf 10066984982) (lf 136905372803273) (lf 136905372803273)) (lf 900803497418096664))) (node (node (node (lf 7158066364012550996100) (lf 1117002667811340360) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 100067638165556) (lf 12148121765) (lf 12148121765)) (node (lf 58829979607107) (lf 1130500272888872972) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056411) (lf 15972810820) (lf 2056411) (lf 2056411))) (node (node (lf 1695889) (lf 100065759117336) (lf 1695889) (lf 1695889)) (node (lf 103915728511117) (lf 900819988146356278) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430052505) (lf 1130507971215212582) (lf 14430052505) (lf 14430052505)) (lf 3326241)) (node (node (lf 118209782145171) (lf 7379517370382741323804) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959873587) (lf 868410) (lf 3959873587) (lf 3959873587)) (node (lf 15504007363) (lf 91268592222216) (lf 15504007363) (lf 15504007363)) (lf 3342673)) (node (node (lf 14966595743) (lf 8855247897879028072492) (lf 14966595743) (lf 14966595743)) (node (lf 105015575691422) (lf 9150621006130030886998) (lf 105015575691422) (lf 105015575691422)) (node (lf 62129856929895) (lf 15570518042) (lf 62129856929895) (lf 62129856929895)) (lf 85769020735495))) (node (node (node (lf 188423) (lf 15033171975) (lf 188423) (lf 188423)) (node (lf 12282290339) (lf 105565196386356) (lf 12282290339) (lf 12282290339)) (node (lf 5436465227) (lf 137998776172566) (lf 5436465227) (lf 5436465227)) (node (lf 3187075) (lf 104458973904958) (lf 3187075) (lf 3187075))) (node (node (lf 3288473609) (lf 105563317338136) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 8855446061760190873654) (lf 4228243499) (lf 4228243499)) (node (lf 6107521051) (lf 138004279935018) (lf 6107521051) (lf 6107521051)) (lf 3211569)) (node (node (lf 88520954929289) (lf 85769020981276) (lf 88520954929289) (lf 88520954929289)) (node (lf 12148170917) (lf 8855401031261475225664) (lf 12148170917) (lf 12148170917)) (node (lf 13208400242012121219110) (lf 1044943974328483848) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408231)) (node (node (lf 35736342700049) (lf 94565114003500) (lf 35736342700049) (lf 35736342700049)) (node (lf 9445602264933595480224) (lf 14630600794) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407076245678) (lf 1044943975939096608) (lf 131407076245678) (lf 131407076245678)) (lf 12080021511))) (node (node (node (lf 7379382255801213173892) (lf 7084252369413516525592) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96768164659336) (lf 8855446060660679245876) (lf 96768164659336) (lf 96768164659336)) (node (lf 1071978770998051014) (lf 1130514567479771162) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3211529) (lf 1071984269562069086) (lf 3211529) (lf 3211529))) (node (node (lf 1269907) (lf 8855464059666025971736) (lf 1269907) (lf 1269907)) (node (lf 1450033) (lf 1026926274868150330) (lf 1450033) (lf 1450033)) (node (lf 12913153249393756454942) (lf 16846274670) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211583)) (node (node (lf 120407194837147) (lf 8412679153700431380508) (lf 120407194837147) (lf 120407194837147)) (node (lf 1107989974220161174) (lf 1035933474525855808) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076843046387410583718) (lf 122055186694156) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391859)) (node (node (lf 8264866511433774596240) (lf 963864885371519020) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 56630151028807) (lf 1117018059967381604) (lf 56630151028807) (lf 56630151028807)) (node (lf 811059) (lf 15570616358) (lf 811059) (lf 811059)) (lf 1116992772206690358)))) (node (node (node (node (lf 1138821) (lf 1080969471201902599) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 11543593004) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 16845438984) (lf 1646665) (lf 1646665)) (node (lf 16577781975) (lf 130853695766576) (lf 16577781975) (lf 16577781975))) (node (node (lf 6346382602072256233604) (lf 8486313005409049673752) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 1116992771199549494) (lf 26941055131661) (lf 26941055131661)) (node (lf 16577716439) (lf 16845668388) (lf 16577716439) (lf 16577716439)) (lf 3293463)) (node (node (lf 30238247673875) (lf 7084360458003596869660) (lf 30238247673875) (lf 30238247673875)) (node (lf 132504104607917) (lf 1117015860944044090) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101321377) (lf 1130534361910591562) (lf 15101321377) (lf 15101321377)) (lf 3342663)) (node (node (lf 2214846487) (lf 1116978477548781596) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211743) (lf 131954818023496) (lf 35738356211743) (lf 35738356211743)) (node (lf 9150666052579048063176) (lf 1044939577221431318) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 1116976279532273688))) (node (node (node (lf 4630585349) (lf 13422911560) (lf 4630585349) (lf 4630585349)) (node (lf 15369412773) (lf 1026919677798334516) (lf 15369412773) (lf 15369412773)) (node (lf 13893198019) (lf 1130514566540247052) (lf 13893198019) (lf 13893198019)) (node (lf 2105581) (lf 15570878534) (lf 2105581) (lf 2105581))) (node (node (lf 1302663) (lf 1026904284635545624) (lf 1302663) (lf 1302663)) (node (lf 6936768500368374268044) (lf 8412679167994082541622) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 2040009) (lf 137999850012710) (lf 2040009) (lf 2040009)) (lf 3211559)) (node (node (lf 7896026202252887867526) (lf 8412535038512355262492) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282405043) (lf 7896107289032050409536) (lf 12282405043) (lf 12282405043)) (node (lf 55531981545509) (lf 108860778528776) (lf 55531981545509) (lf 55531981545509)) (lf 3178845)) (node (node (lf 12819095703) (lf 7084369473998944649260) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028256) (lf 136353804124246) (lf 175926223028256) (lf 175926223028256)) (node (lf 62129856897071) (lf 93469226123296) (lf 62129856897071) (lf 62129856897071)) (lf 10469212167))) (node (node (node (lf 1237127) (lf 15301640203) (lf 1237127) (lf 1237127)) (node (lf 15503646887) (lf 8855337974269622157364) (lf 15503646887) (lf 15503646887)) (node (lf 5302214727) (lf 1130525562327777302) (lf 5302214727) (lf 5302214727)) (node (lf 3252619) (lf 1044943977952362558) (lf 3252619) (lf 3252619))) (node (node (lf 5436219409) (lf 8855337958876459368472) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 8855464076158700388406) (lf 7449600047) (lf 7449600047)) (node (lf 137453853434010) (lf 1130512369932877872) (lf 137453853434010) (lf 137453853434010)) (lf 3375413)) (node (node (lf 1253513) (lf 7379562406379015110684) (lf 1253513) (lf 1253513)) (node (lf 30239992635415) (lf 119859653066816) (lf 30239992635415) (lf 30239992635415)) (node (lf 135805726957799) (lf 6272568601973985820684) (lf 135805726957799) (lf 135805726957799)) (lf 3441003)) (node (node (lf 87046200935750735069642768) (lf 7379562415175108132908) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4765294659) (lf 1026943867457142880) (lf 4765294659) (lf 4765294659)) (node (lf 202317723713584) (lf 1044931881579446308) (lf 202317723713584) (lf 202317723713584)) (lf 100059450884103))) (node (node (node (lf 614411) (lf 702645111867277336) (lf 614411) (lf 614411)) (node (lf 127555161342088) (lf 9150611980239078457396) (lf 127555161342088) (lf 127555161342088)) (node (lf 62128917192721) (lf 1130534358689366042) (lf 62128917192721) (lf 62128917192721)) (lf 3326217)) (node (node (lf 12013756563) (lf 10201415704) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446957) (lf 1008916274136809530) (lf 62126769446957) (lf 62126769446957)) (node (lf 123710025195727) (lf 138001460625470) (lf 123710025195727) (lf 123710025195727)) (lf 3350935)) (node (node (lf 981871590655615114) (lf 981870487788011548) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 34638576050203) (lf 12885770304) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904835916005) (lf 1071984264059142156) (lf 136904835916005) (lf 136904835916005)) (lf 3408249)) (node (node (lf 8265006124671490523280) (lf 8855419034664868462636) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 98530627489893313900199942) (lf 136354743648356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023651) (lf 127554489548838) (lf 2023651) (lf 2023651)) (lf 109960223064122))))) (node (node (node (node (node (lf 155653) (lf 131950724382778) (lf 155653) (lf 155653)) (node (lf 3422871587) (lf 9150593961442522431532) (lf 3422871587) (lf 3422871587)) (node (lf 113812943986883) (lf 1117024657037197418) (lf 113812943986883) (lf 113812943986883)) (node (lf 137455464104114) (lf 15570649130) (lf 137455464104114) (lf 137455464104114))) (node (node (lf 1155085) (lf 6715389545532692463640) (lf 1155085) (lf 1155085)) (node (lf 58827831861283) (lf 12080463924) (lf 58827831861283) (lf 58827831861283)) (node (lf 6107619411) (lf 16845635616) (lf 6107619411) (lf 6107619411)) (lf 3293453)) (node (node (lf 12147990681) (lf 774704901707366428) (lf 12147990681) (lf 12147990681)) (node (lf 11216124826914795126800) (lf 1008923970718318650) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8265145767599913156766) (lf 16844980292) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3522881)) (node (node (lf 2214830107) (lf 1008892085552283676) (lf 2214830107) (lf 2214830107)) (node (lf 12953559213) (lf 963880278534307912) (lf 12953559213) (lf 12953559213)) (node (lf 136904835915977) (lf 6272631657866327261206) (lf 136904835915977) (lf 136904835915977)) (lf 3539321))) (node (node (node (lf 1597575) (lf 12886040640) (lf 1597575) (lf 1597575)) (node (lf 55528894275589) (lf 7084369478396991160372) (lf 55528894275589) (lf 55528894275589)) (node (lf 15638012103) (lf 138004279656456) (lf 15638012103) (lf 15638012103)) (node (lf 25233924214) (lf 122058542137406) (lf 25233924214) (lf 25233924214))) (node (node (lf 385055) (lf 7379517368183718068248) (lf 385055) (lf 385055)) (node (lf 97318390292645) (lf 8412580088802280210486) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609976533143) (lf 137999715794980) (lf 122609976533143) (lf 122609976533143)) (lf 3195163)) (node (node (lf 84022336846697872777953286) (lf 8412526031313100505116) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607889) (lf 1117018059967332410) (lf 132504104607889) (lf 132504104607889)) (node (lf 7181475939) (lf 1130534363252768862) (lf 7181475939) (lf 7181475939)) (lf 3293515)) (node (node (lf 6375596059) (lf 6715425585324827770924) (lf 6375596059) (lf 6375596059)) (node (lf 11732412989545260630046) (lf 8412724221582542372950) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16175177957) (lf 87971265249306) (lf 16175177957) (lf 16175177957)) (lf 819740903416971292))) (node (node (node (lf 1122437) (lf 1026940571136852058) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 7379562419573154644020) (lf 56628540137507) (lf 56628540137507)) (node (lf 15906463885) (lf 1130491477466808342) (lf 15906463885) (lf 15906463885)) (node (lf 17249018081) (lf 14898937936) (lf 17249018081) (lf 17249018081))) (node (node (lf 1695919) (lf 7379562404179991855128) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488437388) (lf 117659958689846) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16711950489) (lf 16845717546) (lf 16711950489) (lf 16711950489)) (lf 3195179)) (node (node (lf 153933775577110) (lf 864776894657544220) (lf 153933775577110) (lf 153933775577110)) (node (lf 819754100241744018) (lf 900825485704495168) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 127558718603428) (lf 130851011411976) (lf 127558718603428) (lf 127558718603428)) (lf 3490145)) (node (node (lf 18144022470681) (lf 8486322023603420708908) (lf 18144022470681) (lf 18144022470681)) (node (lf 141300197744817) (lf 123159932829786) (lf 141300197744817) (lf 141300197744817)) (node (lf 13503516619794991923246) (lf 10738073632) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1116987274916986924))) (node (node (node (lf 79791760533807327459983364) (lf 868363) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879637129) (lf 8855401024664405458996) (lf 11879637129) (lf 11879637129)) (node (lf 7449862223) (lf 1130494776270176282) (lf 7449862223) (lf 7449862223)) (node (lf 3350935) (lf 15569911876) (lf 3350935) (lf 3350935))) (node (node (lf 11879456905) (lf 8486511163792654336024) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 9150620988537844842550) (lf 11745452199) (lf 11745452199)) (node (lf 794653) (lf 1130534360165761072) (lf 794653) (lf 794653)) (lf 3522869)) (node (node (lf 50031738724379) (lf 8486367050803601473564) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841255) (lf 9150593972437638709312) (lf 105015642841255) (lf 105015642841255)) (node (lf 128108608413863) (lf 1044925282898968588) (lf 128108608413863) (lf 128108608413863)) (lf 3342703)) (node (node (lf 123708011454623) (lf 8855301941074556616748) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235375299) (lf 15033253984) (lf 15235375299) (lf 15235375299)) (node (lf 9445818464107210014896) (lf 96768163708966) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 963870381587218443)))) (node (node (node (node (lf 548871) (lf 1138746) (lf 548871) (lf 548871)) (node (lf 15235063971) (lf 8855464070661142249516) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044291) (lf 1130480481410842632) (lf 127008023044291) (lf 127008023044291)) (node (lf 8121147447) (lf 1071984266072408106) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887652997286160605194) (lf 94568200896536) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 783720904639398026) (lf 963870381587251254) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1761367) (lf 137999447359520) (lf 1761367) (lf 1761367)) (lf 3244303)) (node (node (lf 1482905) (lf 8486276978811053899804) (lf 1482905) (lf 1482905)) (node (lf 11879702701) (lf 14362001466) (lf 11879702701) (lf 11879702701)) (node (lf 1004422578034032798) (lf 138001997496390) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3227973)) (node (node (lf 88521223397517) (lf 1026906484061798428) (lf 88521223397517) (lf 88521223397517)) (node (lf 12684992669) (lf 9150593976835685220424) (lf 12684992669) (lf 12684992669)) (node (lf 16175145189) (lf 104463671476246) (lf 16175145189) (lf 16175145189)) (lf 3383707))) (node (node (node (lf 1335443) (lf 1026930675263766600) (lf 1335443) (lf 1335443)) (node (lf 15369281699) (lf 8486322028001467220020) (lf 15369281699) (lf 15369281699)) (node (lf 127556839325832) (lf 1130493675819008012) (lf 127556839325832) (lf 127556839325832)) (node (lf 16712130793) (lf 655428) (lf 16712130793) (lf 16712130793))) (node (node (lf 1187975) (lf 8486322012608304431128) (lf 1187975) (lf 1187975)) (node (lf 103915460059277) (lf 105565330604086) (lf 103915460059277) (lf 103915460059277)) (node (lf 2040023) (lf 1130496976098770982) (lf 2040023) (lf 2040023)) (lf 3211553)) (node (node (lf 100615582834835) (lf 98966515908636) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959857203) (lf 15435874362) (lf 3959857203) (lf 3959857203)) (node (lf 15504023779) (lf 87970057289736) (lf 15504023779) (lf 15504023779)) (lf 3244369)) (node (node (lf 10805829787) (lf 7896017206044386557996) (lf 10805829787) (lf 10805829787)) (node (lf 105565935550622) (lf 9150611998930776129622) (lf 105565935550622) (lf 105565935550622)) (node (lf 15906676909) (lf 108861986488346) (lf 15906676909) (lf 15906676909)) (lf 1026906486007955484))) (node (node (node (lf 1351813) (lf 14630838362) (lf 1351813) (lf 1351813)) (node (lf 10847144912192639614982) (lf 8486367063997741006900) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15839346828) (lf 1130500273559961622) (lf 15839346828) (lf 15839346828)) (node (lf 17248821441) (lf 130856782774366) (lf 17248821441) (lf 17248821441))) (node (node (lf 3288473613) (lf 864774698452910104) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 8412724203990356328502) (lf 4228259887) (lf 4228259887)) (node (lf 6376087635) (lf 1130514568553513002) (lf 6376087635) (lf 6376087635)) (lf 3440941)) (node (node (lf 10805780631) (lf 1008892084880883740) (lf 10805780631) (lf 10805780631)) (node (lf 20669964338) (lf 8412679173491640680512) (lf 20669964338) (lf 20669964338)) (node (lf 61029808365607) (lf 8191210127429340741640) (lf 61029808365607) (lf 61029808365607)) (lf 3457381)) (node (node (lf 35736342732825) (lf 100067101294636) (lf 35736342732825) (lf 35736342732825)) (node (lf 869299194305052832) (lf 8855473103149164445786) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1080995317645164718) (lf 1044939577892519968) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 864790088797028359))) (node (node (node (lf 13490004101) (lf 6641530511643681980440) (lf 13490004101) (lf 13490004101)) (node (lf 15637815461) (lf 119858847760436) (lf 15637815461) (lf 15637815461)) (node (lf 14966972615) (lf 1130507970409906202) (lf 14966972615) (lf 14966972615)) (node (lf 3547567) (lf 1071984267951456326) (lf 3547567) (lf 3547567))) (node (node (lf 1812127763) (lf 123155503644696) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 131953610063926) (lf 16040452263) (lf 16040452263)) (node (lf 53332690034767) (lf 2056272) (lf 53332690034767) (lf 53332690034767)) (lf 3391803)) (node (node (lf 85232590831888008332066826) (lf 105563585773596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322663) (lf 8855464081656258527296) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076870068535266394310) (lf 1044928581433901068) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3482023)) (node (node (lf 123708011454617) (lf 109962706092076) (lf 123708011454617) (lf 123708011454617)) (node (lf 1459205866317692932) (lf 8855473108646722584676) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1153054011597586608) (lf 111061815083046) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 100064887128118)))) (node (node (node (node (lf 548899) (lf 963875882433953856) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 8855473077860397006892) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 1130494775062216712) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712130791) (lf 11811815472) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537246853) (lf 7896017195049270280216) (lf 10537246853) (lf 10537246853)) (node (lf 95668988559498) (lf 1035927976698921014) (lf 95668988559498) (lf 95668988559498)) (node (lf 12618104419007622332438) (lf 1130494776941264932) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3162391)) (node (node (lf 1482885) (lf 94568469331996) (lf 1482885) (lf 1482885)) (node (lf 12953460909) (lf 1080983764853276730) (lf 12953460909) (lf 12953460909)) (node (lf 6510223393) (lf 138002265931850) (lf 6510223393) (lf 6510223393)) (lf 3211591)) (node (node (lf 846764701413228684) (lf 8855473069064303984668) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738356244527) (lf 8855473093253559795784) (lf 35738356244527) (lf 35738356244527)) (node (lf 16712081641) (lf 122055857782806) (lf 16712081641) (lf 16712081641)) (lf 981868290979348504))) (node (node (node (lf 1089541) (lf 13422362631) (lf 1089541) (lf 1089541)) (node (lf 11611185285) (lf 864790088797077556) (lf 11611185285) (lf 11611185285)) (node (lf 12175256455500754599946) (lf 16845471756) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2105595) (lf 111063962566726) (lf 2105595) (lf 2105595))) (node (node (lf 1302667) (lf 963853888912834584) (lf 1302667) (lf 1302667)) (node (lf 130304007577741) (lf 8855337975369133785142) (lf 130304007577741) (lf 130304007577741)) (node (lf 1843401) (lf 137999849914406) (lf 1843401) (lf 1843401)) (lf 3178789)) (node (node (lf 118209782210711) (lf 7896026204447548293148) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691405347) (lf 1117024657037197370) (lf 3691405347) (lf 3691405347)) (node (lf 15504007331) (lf 96766150443016) (lf 15504007331) (lf 15504007331)) (lf 3342675)) (node (node (lf 10671579287) (lf 9150395803058917769260) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 126458199326806) (lf 1581121) (lf 1581121)) (node (lf 62129856929871) (lf 90170691190816) (lf 62129856929871) (lf 62129856929871)) (lf 85769020735499))) (node (node (node (lf 319495) (lf 15033491552) (lf 319495) (lf 319495)) (node (lf 15503515811) (lf 7896107282434980642868) (lf 15503515811) (lf 15503515811)) (node (lf 5436465223) (lf 1130512368188047382) (lf 5436465223) (lf 5436465223)) (node (lf 3195139) (lf 999903577189679166) (lf 3195139) (lf 3195139))) (node (node (lf 5435957257) (lf 8265042148516679974936) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 123157516910646) (lf 7449468971) (lf 7449468971)) (node (lf 52232909840411) (lf 1130534359763107882) (lf 52232909840411) (lf 52232909840411)) (lf 3244337)) (node (node (lf 10805780631) (lf 1080949679992553500) (lf 10805780631) (lf 10805780631)) (node (lf 12685058213) (lf 117660629778496) (lf 12685058213) (lf 12685058213)) (node (lf 13208400238163494748198) (lf 127552476282888) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457383)) (node (node (lf 53328528744465) (lf 1080958476085575724) (lf 53328528744465) (lf 53328528744465)) (node (lf 1153027620231053472) (lf 131956025983066) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1974385) (lf 91270471270436) (lf 1974385) (lf 1974385)) (lf 12080701492))) (node (node (node (lf 106507) (lf 7379400274593406222360) (lf 106507) (lf 106507)) (node (lf 127555161342116) (lf 9150593965840568942644) (lf 127555161342116) (lf 127555161342116)) (node (lf 62127843434569) (lf 137999044706330) (lf 62127843434569) (lf 62127843434569)) (lf 3227913)) (node (node (lf 1466515) (lf 125354526933016) (lf 1466515) (lf 1466515)) (node (lf 35737416622125) (lf 1116998268757737530) (lf 35737416622125) (lf 35737416622125)) (node (lf 12913153249393488019486) (lf 138001460527166) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3244351)) (node (node (lf 120407060603027) (lf 963856089278496796) (lf 120407060603027) (lf 120407060603027)) (node (lf 1107986125593821334) (lf 126456722931776) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076870068535266164902) (lf 15570403340) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506547)) (node (node (lf 8265006124671624773784) (lf 9150548925446248644652) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 56630687899719) (lf 15301689444) (lf 56630687899719) (lf 56630687899719)) (node (lf 679987) (lf 130853024677926) (lf 679987) (lf 679987)) (lf 12214919222)))) (node (node (node (node (lf 1204357) (lf 1080969473014235200) (lf 1204357) (lf 1204357)) (node (lf 55528357404707) (lf 9150666019036560490540) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535120453701) (lf 1130507969201946632) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781943) (lf 1044943977012838448) (lf 16577781943) (lf 16577781943))) (node (node (lf 139271) (lf 8855247886883911794712) (lf 139271) (lf 139271)) (node (lf 24741897609229) (lf 12214288438) (lf 24741897609229) (lf 24741897609229)) (node (lf 14967038103) (lf 1130507971080994852) (lf 14967038103) (lf 14967038103)) (lf 3326231)) (node (node (lf 47830433718291) (lf 7379508363183486566428) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030833297) (lf 15033172026) (lf 132503030833297) (lf 132503030833297)) (node (lf 17248821409) (lf 138003608223824) (lf 17248821409) (lf 17248821409)) (lf 3162443)) (node (node (lf 4228128799) (lf 10469851164) (lf 4228128799) (lf 4228128799)) (node (lf 34638576148527) (lf 136352864600136) (lf 34638576148527) (lf 34638576148527)) (node (lf 61030076604459) (lf 891795194960723990) (lf 61030076604459) (lf 61030076604459)) (lf 10201653272))) (node (node (node (lf 2483134469) (lf 1008923970718318603) (lf 2483134469) (lf 2483134469)) (node (lf 15369281669) (lf 1035926877187293236) (lf 15369281669) (lf 15369281669)) (node (lf 14698537163) (lf 137998105182220) (lf 14698537163) (lf 14698537163)) (node (lf 2105533) (lf 130855172161606) (lf 2105533) (lf 2105533))) (node (node (lf 1433735) (lf 1035911484024504344) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 8486466144289054965814) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1646745) (lf 1130525563401519142) (lf 1646745) (lf 1646745)) (lf 3227943)) (node (node (lf 7896026205551489900678) (lf 8486322014807327686684) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12148170915) (lf 8043681241621995257920) (lf 12148170915) (lf 12148170915)) (node (lf 195719848542276) (lf 111059801817096) (lf 195719848542276) (lf 195719848542276)) (lf 3162463)) (node (node (lf 14966579351) (lf 7379517379178834346028) (lf 14966579351) (lf 14966579351)) (node (lf 175926222913568) (lf 8412724223781565628506) (lf 175926222913568) (lf 175926222913568)) (node (lf 61030076833871) (lf 8781415878990712094752) (lf 61030076833871) (lf 61030076833871)) (lf 10469212171))) (node (node (node (lf 1368199) (lf 15301959780) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 109963242962996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 138004279771158) (lf 6375989323) (lf 6375989323)) (node (lf 3285391) (lf 999903577189777470) (lf 3285391) (lf 3285391))) (node (node (lf 9731940489) (lf 109961363914776) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 9150611981338590085174) (lf 11879702699) (lf 11879702699)) (node (lf 137453651968154) (lf 1130514568956166192) (lf 137453651968154) (lf 137453651968154)) (lf 3391797)) (node (node (lf 10805780617) (lf 7896071240443822080028) (lf 10805780617) (lf 10805780617)) (node (lf 34638307581975) (lf 8412724209487914467392) (lf 34638307581975) (lf 34638307581975)) (node (lf 131407277777095) (lf 6493929530858903093260) (lf 131407277777095) (lf 131407277777095)) (lf 3457387)) (node (node (lf 87046201075363972919820304) (lf 8265006130714777223212) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033730115) (lf 9150612004428334268512) (lf 5033730115) (lf 5033730115)) (node (lf 202317723467824) (lf 11006509092) (lf 202317723467824) (lf 202317723467824)) (lf 100059450884107))) (node (node (node (lf 1155211) (lf 8855139800492854706200) (lf 1155211) (lf 1155211)) (node (lf 127555161325704) (lf 125356405981236) (lf 127555161325704) (lf 127555161325704)) (node (lf 12396644407632502259728) (lf 1130493677161185312) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3178765)) (node (node (lf 1253523) (lf 131951596797976) (lf 1253523) (lf 1253523)) (node (lf 62125695672337) (lf 109958276907066) (lf 62125695672337) (lf 62125695672337)) (node (lf 123710025162959) (lf 1130525565012131902) (lf 123710025162959) (lf 123710025162959)) (lf 3375425)) (node (node (lf 981870491076804746) (lf 9150566931048665137180) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1414164371814629418) (lf 9150666030031676768320) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 128108608659657) (lf 6125012669280108625942) (lf 128108608659657) (lf 128108608659657)) (lf 3424633)) (node (node (lf 1335331) (lf 119858310889516) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 1080990361923174502) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023603) (lf 1071984265803972646) (lf 2023603) (lf 2023603)) (lf 117653516009479))))) (node (node (node (node (node (lf 286725) (lf 136348770959418) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 123156845821996) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 16107044970) (lf 127007083520195) (lf 127007083520195)) (node (lf 2023543) (lf 130853293113386) (lf 2023543) (lf 2023543))) (node (node (lf 80999653353768227677749252) (lf 7379472332187444281368) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 131953475846196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839151171) (lf 1130507970812559392) (lf 5839151171) (lf 5839151171)) (lf 3326221)) (node (node (lf 1286297) (lf 7084324429206577840156) (lf 1286297) (lf 1286297)) (node (lf 91882494649641645491191824) (lf 1026938369496236090) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1008928926708973726) (lf 138003608223812) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3547567)) (node (node (lf 1946378253) (lf 8855446047466539712540) (lf 1946378253) (lf 1946378253)) (node (lf 12953559197) (lf 9150548940839411433544) (lf 12953559197) (lf 12953559197)) (node (lf 16712016103) (lf 6493992586751244533782) (lf 16712016103) (lf 16712016103)) (lf 3187075))) (node (node (node (lf 1204363) (lf 963880277192015879) (lf 1204363) (lf 1204363)) (node (lf 10773132750418740527108) (lf 7896026217641687826484) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490512009) (lf 1130485979237498892) (lf 13490512009) (lf 13490512009)) (node (lf 25233924214) (lf 15570812990) (lf 25233924214) (lf 25233924214))) (node (node (lf 647215) (lf 7896026202248525037592) (lf 647215) (lf 647215)) (node (lf 97318390292621) (lf 8486367065097252634678) (lf 97318390292621) (lf 97318390292621)) (node (lf 1108007568553853078) (lf 1130525563267301412) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3244315)) (node (node (lf 84023517438318590189256710) (lf 8486313007608072929308) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8855301943827497320592) (lf 15301640250) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6778806339) (lf 82472499068936) (lf 6778806339) (lf 6778806339)) (lf 3342667)) (node (node (lf 4228112407) (lf 810742494819418156) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372719) (lf 1008923971389489238) (lf 106115691372719) (lf 106115691372719)) (node (lf 1974509) (lf 8781370839695903424538) (lf 1974509) (lf 1974509)) (lf 864776899422322716))) (node (node (node (lf 11074084997) (lf 119853881704455) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 7896071253637961613364) (lf 56628540203047) (lf 56628540203047)) (node (lf 1933514) (lf 1130493676490096662) (lf 1933514) (lf 1933514)) (node (lf 17249018049) (lf 1900624) (lf 17249018049) (lf 17249018049))) (node (node (lf 7600842271574581133446) (lf 8265006119719660945432) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 8412697182392592056374) (lf 1433647) (lf 1433647)) (node (lf 16711753881) (lf 1130507971483648042) (lf 16711753881) (lf 16711753881)) (lf 3244331)) (node (node (lf 153933305790472) (lf 900805692213379100) (lf 153933305790472) (lf 153933305790472)) (node (lf 1482805) (lf 8855337980866691924032) (lf 1482805) (lf 1482805)) (node (lf 129757741858980) (lf 855758700554993672) (lf 129757741858980) (lf 129757741858980)) (lf 3514795)) (node (node (lf 35736342749209) (lf 819749697295401004) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197744801) (lf 9150612001129799385178) (lf 141300197744801) (lf 141300197744801)) (node (lf 132507192058031) (lf 122056528871456) (lf 132507192058031) (lf 132507192058031)) (lf 11543863340))) (node (node (node (lf 9740205138888510980100) (lf 16644104312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637815463) (lf 9150548929844295155764) (lf 15637815463) (lf 15637815463)) (node (lf 13893198023) (lf 1130496975293464602) (lf 13893198023) (lf 13893198023)) (node (lf 3449251) (lf 130857453862980) (lf 3449251) (lf 3449251))) (node (node (lf 11879587985) (lf 1008889886529028120) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 126456051843126) (lf 12819226795) (lf 12819226795)) (node (lf 191321466421276) (lf 16845881406) (lf 191321466421276) (lf 191321466421276)) (lf 3359031)) (node (node (lf 50031738740763) (lf 864776897476165660) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642841239) (lf 123158187999296) (lf 105015642841239) (lf 105015642841239)) (node (lf 131407143526599) (lf 91268860657676) (lf 131407143526599) (lf 131407143526599)) (lf 3375473)) (node (node (lf 106113677893785) (lf 105564659515436) (lf 106113677893785) (lf 106113677893785)) (node (lf 124258371551427) (lf 9150666047623862812768) (lf 124258371551427) (lf 124258371551427)) (node (lf 1085498367919587504) (lf 104464745218086) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1008906378532012039)))) (node (node (node (node (lf 286731) (lf 900825487650652224) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 9150611975841031946284) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 1130485978969063432) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986798679) (lf 104465416306736) (lf 7986798679) (lf 7986798679))) (node (node (lf 95118293082253) (lf 6715425574329711493144) (lf 95118293082253) (lf 95118293082253)) (node (lf 783720904639398026) (lf 981884780365168694) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 65427317907527) (lf 1130525562998865952) (lf 65427317907527) (lf 65427317907527)) (lf 3260687)) (node (node (lf 12147990661) (lf 774704904928591900) (lf 12147990661) (lf 12147990661)) (node (lf 12953460911) (lf 1008926169741606970) (lf 12953460911) (lf 12953460911)) (node (lf 1843297) (lf 1130525565549002822) (lf 1843297) (lf 1843297)) (lf 3293509)) (node (node (lf 10537361549) (lf 9150611967044938924060) (lf 10537361549) (lf 10537361549)) (node (lf 864795044384964764) (lf 123158724870216) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16712016101) (lf 10066886678) (lf 16712016101) (lf 16712016101)) (lf 109960223064075))) (node (node (node (lf 1597587) (lf 1035937874786959432) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 8855256909476329340980) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663051) (lf 1130494775330652172) (lf 1663051) (lf 1663051)) (node (lf 17249018089) (lf 14898937924) (lf 17249018089) (lf 17249018089))) (node (node (lf 1302673) (lf 819738702179123224) (lf 1302673) (lf 1302673)) (node (lf 130303739125901) (lf 8265042165009354391606) (lf 130303739125901) (lf 130303739125901)) (node (lf 1761433) (lf 1130500274633703462) (lf 1761433) (lf 1761433)) (lf 3244321)) (node (node (lf 118209782161559) (lf 819740897981153308) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187619) (lf 131948912394298) (lf 3557187619) (lf 3557187619)) (node (lf 15369789635) (lf 720650712538939400) (lf 15369789635) (lf 15369789635)) (lf 3260753)) (node (node (lf 10805829783) (lf 8264952087519248678956) (lf 10805829783) (lf 10805829783)) (node (lf 105565935485086) (lf 125358687682646) (lf 105565935485086) (lf 105565935485086)) (node (lf 1941677) (lf 10335420442) (lf 1941677) (lf 1941677)) (lf 1026906486276390940))) (node (node (node (lf 1105927) (lf 14630871130) (lf 1105927) (lf 1105927)) (node (lf 10847144912193109417990) (lf 8855301945472603127860) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1933452) (lf 16845553686) (lf 1933452) (lf 1933452)) (node (lf 1157561459784024256) (lf 15973810286) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 5435957261) (lf 8855301930079440338968) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 8486511180285328752694) (lf 7449485359) (lf 7449485359)) (node (lf 6376087579) (lf 138000118448170) (lf 6376087579) (lf 6376087579)) (lf 3457325)) (node (node (lf 10268893321) (lf 1026906483658801180) (lf 10268893321) (lf 10268893321)) (node (lf 20669964324) (lf 8486466149786613104704) (lf 20669964324) (lf 20669964324)) (node (lf 61029808136231) (lf 1044939576281907208) (lf 61029808136231) (lf 61029808136231)) (lf 3539301)) (node (node (lf 53328528777241) (lf 963864884029112364) (lf 53328528777241) (lf 53328528777241)) (node (lf 1153027620231151792) (lf 126458467762266) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131957436039342) (lf 8781505950983259668512) (lf 131957436039342) (lf 131957436039342)) (lf 900818890580885556))) (node (node (node (lf 110511187435657) (lf 6715317487938654404632) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637717129) (lf 8412724202890844700724) (lf 15637717129) (lf 15637717129)) (node (lf 16040714439) (lf 137999044608026) (lf 16040714439) (lf 16040714439)) (node (lf 3383707) (lf 127556905467978) (lf 3383707) (lf 3383707))) (node (node (lf 5570256915) (lf 8486529178191163850776) (lf 5570256915) (lf 5570256915)) (node (lf 16040583343) (lf 136351656640566) (lf 16040583343) (lf 16040583343)) (node (lf 52232909938767) (lf 16846143582) (lf 52232909938767) (lf 52232909938767)) (lf 3440955)) (node (node (lf 85232590957989897477251082) (lf 9150485866255372320796) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 855784546461073558) (lf 9150611986836148224064) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076870068535266394278) (lf 1044931879968833548) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539313)) (node (node (lf 123708011454609) (lf 8412679162496524402732) (lf 123708011454609) (lf 123708011454609)) (node (lf 1459221259681832964) (lf 126459138850916) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 974947) (lf 11140726822) (lf 974947) (lf 974947)) (lf 1080963973643681803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008911876090232843) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 126455380754476) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489772093574) (lf 1130496974085505032) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16712130775) (lf 122057602613296) (lf 16712130775) (lf 16712130775))) (node (node (lf 11610988677) (lf 8264952076524132401176) (lf 11610988677) (lf 11610988677)) (node (lf 1417261) (lf 100062672142390) (lf 1417261) (lf 1417261)) (node (lf 12618104422856248573974) (lf 1130496975964553252) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3227927)) (node (node (lf 810733705035399300) (lf 6715425576528734748700) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 11879686289) (lf 14630469690) (lf 11879686289) (lf 11879686289)) (node (lf 1585320401457250336) (lf 1130525565817438282) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3227975)) (node (node (lf 1302559) (lf 126454307012636) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 126457259802696) (lf 35738356244511) (lf 35738356244511)) (node (lf 16175145161) (lf 15570485270) (lf 16175145161) (lf 16175145161)) (lf 1008889888743620632))) (node (node (node (lf 872488965) (lf 13422878792) (lf 872488965) (lf 872488965)) (node (lf 15369347237) (lf 963869282075623476) (lf 15369347237) (lf 15369347237)) (node (lf 12175328519692063694858) (lf 1130507969470382092) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2056429) (lf 13288210502) (lf 2056429) (lf 2056429))) (node (node (lf 1433739) (lf 981868287690752024) (lf 1433739) (lf 1433739)) (node (lf 103915460010125) (lf 109963377180726) (lf 103915460010125) (lf 103915460010125)) (node (lf 2040033) (lf 1130512369261789222) (lf 2040033) (lf 2040033)) (lf 3309861)) (node (node (lf 6715326495144419672198) (lf 8043600157037493141532) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691405331) (lf 16107044922) (lf 3691405331) (lf 3691405331)) (node (lf 1035953273856082082) (lf 104462731952136) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359063)) (node (node (lf 12819095707) (lf 98967589650476) (lf 12819095707) (lf 12819095707)) (node (lf 35738356162593) (lf 14362165334) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129856929839) (lf 91270202834976) (lf 62129856929839) (lf 62129856929839)) (lf 1080949681536499740))) (node (node (node (lf 581639) (lf 15033524320) (lf 581639) (lf 581639)) (node (lf 12282355879) (lf 8265042163909842763828) (lf 12282355879) (lf 12282355879)) (node (lf 6376005711) (lf 1130514567211335702) (lf 6376005711) (lf 6376005711)) (node (lf 3219847) (lf 127556100063294) (lf 3219847) (lf 3219847))) (node (node (lf 3288604689) (lf 8486403077401597247512) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 8486529194683838267446) (lf 4228243495) (lf 4228243495)) (node (lf 122610245001371) (lf 16845766704) (lf 122610245001371) (lf 122610245001371)) (lf 3309873)) (node (node (lf 10268893321) (lf 1116978477548388380) (lf 10268893321) (lf 10268893321)) (node (lf 103366241173668) (lf 8265123235300205346880) (lf 103366241173668) (lf 103366241173668)) (node (lf 131407277777123) (lf 1071984263790706696) (lf 131407277777123) (lf 131407277777123)) (lf 3359083)) (node (node (lf 53330676293657) (lf 1116987273641410604) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027620096835744) (lf 136354072559706) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 62129856716849) (lf 93469494558756) (lf 62129856716849) (lf 62129856716849)) (lf 12080021515))) (node (node (node (lf 221195) (lf 8412417942723020161048) (lf 221195) (lf 221195)) (node (lf 1044931881714614408) (lf 123157382692916) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 62128917192783) (lf 1130525562596212762) (lf 62128917192783) (lf 62128917192783)) (lf 3260681)) (node (node (lf 10403111059) (lf 1035911484293300248) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 12885426234) (lf 62126769446959) (lf 62126769446959)) (node (lf 12913148743045081579550) (lf 1130512370872401982) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3277119)) (node (node (lf 711654513434574986) (lf 117658213859356) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1107989974220062870) (lf 1080969471202246720) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076870067985174806694) (lf 130851279847436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3252619)) (node (node (lf 8265006124671624773776) (lf 117659287601196) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 56630687883331) (lf 9150666049822886068324) (lf 56630687883331) (lf 56630687883331)) (node (lf 1666396739890462770) (lf 127554489450534) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 12214255627)))) (node (node (node (node (lf 1335429) (lf 1116998270033264704) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 131952938975276) (lf 55528894275619) (lf 55528894275619)) (node (lf 40136939708425) (lf 1130514566271811592) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577650871) (lf 1071984266475061296) (lf 16577650871) (lf 16577650871))) (node (node (lf 253969) (lf 98966247473176) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 7379562420672666271798) (lf 26941055082509) (lf 26941055082509)) (node (lf 16577650887) (lf 137999715696676) (lf 16577650887) (lf 16577650887)) (lf 3408153)) (node (node (lf 30238650343447) (lf 7896017197248293535772) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953460881) (lf 1035953265466703930) (lf 12953460881) (lf 12953460881)) (node (lf 140752589668512) (lf 16846225488) (lf 140752589668512) (lf 140752589668512)) (lf 3195211)) (node (node (lf 6375612447) (lf 9150666010240467468316) (lf 6375612447) (lf 6375612447)) (node (lf 96111964126363120197550110) (lf 8265123247394833252438) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1630363545429098570) (lf 1044943975268007958) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 819740897712504839))) (node (node (node (lf 4630618117) (lf 1117010364392734806) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 1080962874132086836) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698504387) (lf 1130525561656688652) (lf 14698504387) (lf 14698504387)) (node (lf 1941693) (lf 13556645962) (lf 1941693) (lf 1941693))) (node (node (lf 1695879) (lf 83569997725720) (lf 1695879) (lf 1695879)) (node (lf 8707655931444491223180) (lf 963870382929657910) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 2039961) (lf 138004279902246) (lf 2039961) (lf 2039961)) (lf 3260711)) (node (node (lf 7896026205551422750854) (lf 819740901202378780) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12148170899) (lf 8265042170506912530496) (lf 12148170899) (lf 12148170899)) (node (lf 195719848542244) (lf 9127460872) (lf 195719848542244) (lf 195719848542244)) (lf 3277151)) (node (node (lf 14966841503) (lf 7896026213243641315372) (lf 14966841503) (lf 14966841503)) (node (lf 106115691421873) (lf 8486511200076538052698) (lf 106115691421873) (lf 106115691421873)) (node (lf 61030076833839) (lf 104464342564896) (lf 61030076833839) (lf 61030076833839)) (lf 819749693805658119))) (node (node (node (lf 1630343) (lf 126450951569415) (lf 1630343) (lf 1630343)) (node (lf 11879637157) (lf 8265105214304626065460) (lf 11879637157) (lf 11879637157)) (node (lf 7449731147) (lf 1130534358420930582) (lf 7449731147) (lf 7449731147)) (node (lf 3293443) (lf 1071984267414585406) (lf 3293443) (lf 3293443))) (node (node (lf 10805715085) (lf 117657945423896) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 125356540198966) (lf 11879702695) (lf 11879702695)) (node (lf 1126021967331803290) (lf 138000521101360) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3424565)) (node (node (lf 1269787) (lf 8043645193033766928412) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503578662) (lf 8486511185782886891584) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 131407277777063) (lf 82472767504396) (lf 131407277777063) (lf 131407277777063)) (lf 3244399)) (node (node (lf 87046201075363972919787536) (lf 8412580083304722071596) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033746499) (lf 125359358771296) (lf 5033746499) (lf 5033746499)) (node (lf 132507192074417) (lf 122056797306916) (lf 132507192074417) (lf 132507192074417)) (lf 864791188308672523))) (node (node (node (lf 1269899) (lf 9150287705672744402968) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 8855473082258443518004) (lf 1400875) (lf 1400875)) (node (lf 12396716465226540187664) (lf 1130494776672829472) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3195149)) (node (node (lf 12147990675) (lf 136349643374616) (lf 12147990675) (lf 12147990675)) (node (lf 62126769446929) (lf 1080973869248479290) (lf 62126769446929) (lf 62126769446929)) (node (lf 122610245099727) (lf 138004280098878) (lf 122610245099727) (lf 122610245099727)) (lf 3408193)) (node (node (lf 981871590588432522) (lf 119857237147676) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1414164371814629402) (lf 131954281152576) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15638257893) (lf 84672461881366) (lf 15638257893) (lf 15638257893)) (lf 3449251)) (node (node (lf 2617548835) (lf 8412724198492798189612) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 15435907174) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056419) (lf 96768432144426) (lf 2056419) (lf 2056419)) (lf 119856096297018))))))
set_option maxRecDepth 524288 in
private def p32548 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaac1484f6f8bae10ac68f4f6d88363d927b5c6c10e821c627b2c0791ed217e42ff8577059e18dc31a85e91eca3dac7b086b90d7a194c32d86d10d1a2ff42eb8d0d18ea347423181a501512ff65fe8b2b05020c127b5c079059e32ec6328cbd08b2175c0d28bfd165602a414086911e660c127b4c05500ae32da7b2c079059e18cc7b284590bae2ff45e68b2b05020c1436886530d121ae40548f611ecf059c6324f658c6632ec6868f6108c61b04330871907fa10041ef848d1a2a11a42864f6384963d7e0fe8294813b02741678f5f19623d86101824a9ebf036c050809d0d82198438c8ce908360ff41ed8d049ebb167426a84369eb70a045954f598c7218d430085f906ea0f5c1d54f5787be12442014f558c66327a7a7c54f07f93c9602a82491de207f466182e705293c7e0f58508993f1294286417f80fe05fa3e3ccf305d6327c7888f4f0f8e065c1d783b306d6335c1da82d500f230d414d81970c6e18d42f48a1f0bae316468f81a104c631d46528f0b03023c7a3e3ccf31e9e327c7888ef505d6017479281b1075e0ecc1b58cd7186a0ed4319829b1ea6114422c84650f8e031c0f785091a393c9617586390c6a0f5c1d583af06b20dac0df81b719ae01e46278f2504d233c27a9c079053603340054f519d52343a7a7cc9f1e223bd46624f4d8d2e04927a5c459199d3d2607580ed1e02319a7a2cc711d5231ca798c0ed1e613cd6031800502493c8e79a80a89e3f033401e8087060219fc369c7890da5327e79182eb00fa3c7c67986390c6a327c0cb81bf037606dc0d883d707560d641308c4f1e8a335a7a3cf3f01513d167968f249e633cc40544f438eee1a5a7a0c491189d3cfe34b8f3d8eee1a32792cc1b00a60b3c0698c8518d63c940a180ed1e631a3c74d8124993f0bac64f8f2300fa3c7c02e8cf30c7218d41d783b3018e0ed41eb836b031a3cbc14b8f309e6b1a441838f338cc21b5a798c6370c6a18cc79a8f311e663cec23485e91e7a068462c8c570bae1674597816717a13cf61318c789e773ce463b81a918853ce60d081a518b53cd679a8cd69e6f00241fe4f359e5a114400580d304c2098c612400b859e18cc1808eef0da2002c02980570ca6312c62a86c31d520a242ce8c569e5b01dc03c8c669843036c0698c209e470bac03e8f1f00ba33cc31c86351e460ebc1d983b506d6327c1eb80c7031a3cb46628c4f19ae31ac16a81a100ee11440298eef01b633b2799cc6903423132798cc670342312a796ccd71e5a326a797c07d03223b92796c29919893c8e7918c9a9e5701f40c08ee49e473c8c66b4f2980a600e406881431dd3018c0548ee90ce13c8e67982eb00fa3c7c66281b1037606fc0cb82991e46035c06d8c8c9e4f12440954f2385aa01e479186d10ca61a24792cc4f19de014c23280a89e470b5418285d719d93c861d583b303620f5a64fc6390c6a02bc06f8eda9827327c609841f19413c7e10782949e3b152c2014f1b9d4a0c0278cc2cb00aa02a4777868d076a196c1d586bd06b20922773cee71a4106360c68f0a9e2f0c0475282489e2b1e1c35c4f138f121a92788c6390c6e0b04162808105ce3c3e10482948e471e1c38946a98d4a19763c4868a801b05b435286a90cae197434587230152003421a4f0d83620b841e183ae9e0703b40298f029e1718cc784c07f02f53c1e1d982e107ad3b7e30085f900b601741ba8ede9e0b194c33880629e071a24345868d0ca6195c32d86ab0d4a1a5c0ed816d09d6049a780c1b71dad3bfe07881369dfb1d8435f4efb824a018c34a87870ce13bd60408ef49df3198436047598f161d6277bc6c101521984348417f8c6605fa77ac2e705213bce03f817e9de3080c124417f81ee05fa777c3011ddb02a4775c6d11dd31e1c3444ee78c66036c18086d10ca61a24054845308aa3b82772c04901353b8e319846108ba3b866898ea91a353b7e05d80bd07653b76057876b81620eca334c6690ed53b6e1eb83ae9db308ec7534ed78c660eb603f817e87570eb406083aa9dab0bbc2e980c3075d3b4e31b86350dd30c842f6466d8cda1ba2108c211042618121a4c21b069104be09783749da302442274ecf8c12189275cceb90dd53b361968ecb8c520d3439bc77b0dbb1e2c36e46678efa199c38083b88cdf1cdc33787790c513b2630783f509253af60df8ebd075d3b1e3218ec58b2a18c2761c20d00653b060eb83ba9d7f0eec1b086fd8dfa1b9e3c686e69d7b03142854ebb86560d32350c12306c119ae33586a09d731e343bc4eb78f1a1cda36fceb50c090c963bf86de86270c9418980c69d6b00b401785369d6717fc7444eb185fe074c1de4eaf85ca0a3a756c5ab088d0aa6173828e851b0824154828c9d570d4c07a81169d53020c23383e108853a9e1c183569d4b1ae4751c7870da13a861c286409d3f02cc06181f29d3b0164071815982b201ca74dc7610d313a6605c80bf00650836105820d0c093a5e02f846708211cf623880c683f71e1c39e41f583f602bc0fa4e9581ce0c9a749c3fb08fa3a463898e8f8f0e1ca2746c2e30ba1141e11d85488a07141c06185029d170e343204e89870e1902743c2e905213a16313853f1d071dec3a5c78b0e953a062d786409cff182c3144e7d8c1a18a273dc5b50b6e02a273cc2fb0bb939de199839306f939d610782e504b9) (ReplayFast.packedGroup 6 0x314c62584630a9e3d8436086610e320ff420d841f02b2303a32dcf2d0c663aa402a82cf198a33a4635820308c6153c0d0824b0d7a196c3468ced01b602a27bec65719d51bae3c686ea9ef701d414f808a9edf030c1d94f6d8c663aa46864c1181ae034c6084f6586963d4e39b8626979b066c0d08c608ebf1b1436983048caf027462787c7013a3d6421480c5036217e4300837507561d7c0d081a90c6631ac32b8cee8ebf1f1c04e8f5908520b9c2fc860106ea0eac1da81b119e6117c66b8cc51ea630d40c68c6b19e61f1c04e8f5908520b9c662859d0ebe117c03d8cd7059e18dc31a85e919da036c2eb8bcc9e3f011474e4f0b8c6606840d48c65197a195e78f8f0a885318042fc81b106ea0eca04ec7c719e6027432b842919d23d562a78cb09ddb32e42a78d0a8caf195c3af4edb8f1219fa61fceed06092f2e06d8cba8ebf1f1c658465799e61f1c0dd817f013a2f2c5fe875f1e5a18cc32b8ea919d5195e679854f0406015466b82cf187e3b6c14486c30d8a194c32b86d10d763bc41ac83ab076a0c0c79ec5d71a193b6e679854f0b7a16cc66b86370c6a18cc2f48d0d17aa2cdc06d81671e3130fe679854f1a22335c16786370c6a0a64650826f0bd2343461084590bae2f341408b36979b080c02a863317a22cbc5e681670ca602a4368868d0612196c1da86bd07560d647784bfd8c663194639854f1d5231c25e5c75f037605fc66b8cf30c6e18d42ce8bcb17fa17a46034bfd8bae31d25e5ccf30ebe16742698bca979b1a2436180a902ce0a2a5e5c63317a52e56686814f1a391d7e0dd817f1e5a02746798cd7059e1f1c3198cad18ce01542a78ccb1d52053c5ca8ccd19a2117c0d284d501521a24345868d0ca6195c32d86d10e3e1af43af824906b20eac1da8309108f16cc5e9475f8c66153c6658ea9199a117c3af45c18096026a04ec1bb02fe33cc66b82cf0f8e18cc04e8ea9029e17042148cad19a2319c66684650376053c66884d5034a01ec02a884701522e5606d8cce908f01ec02a868b0d1a195c32d871f0d7a092c3afc015086910a604082e705220a545e6822904ea10a478881bb00b618e431b8635008603741378073057a054c1738eda8b8306ec04e814f02fe33cc66b82cf0f8e17043af859d13f231944238cbc93f301e402a82031ec20a2435d89958f121b12423ccf30f8e335c04e81bb0b821d7c2ce845f04fe01e416786390c6e18cc2ff85f9034a13544238bcb13f215bc15e826f184202a4346865b19621af47b0475f80f206ec0a786331d5205fc6398cb91a2e06941018465132a3c622e0c079029e18cc754817f059e17042eb82fd0ebe31cc65c8d17034a01547b084651ded218679e86bc8ebf18cc2ce8d1d0ebe01545fe88468ebf117c2ce875f0cb61af47b08cba90bf07ac1eb475f8ebe17122e0c14f02fe0b3c5ca845f0b3a17043af865b0d7a217c65e80551ec1217e31b86350c6621842f2858310be30fc5e548618c6621845e88c3f9ec22ff626a8c64972b01e40a786331d5205fc1678c731972345c02a8f6108ca069435e865b0d1a02a44cac0db1a29053e2368f54813b1f1c2ff85f90aee2e5404e8b2d05022ffa04ecb950f8e3da42fc85ff0aee06ec0bf8cf319ae0b3c31b8635013a31947b086b90ca61b442f48c7501b6175c5fe409d8c7218dc5ca827f029e0af404e80790f8e17e42ff857719e6335c31a86330bd226542eb8b2d1976343468f820308c609bc6108f1902ce2f3a4cac0991329053e3e385f90bfe15dc50b409d972a1f1c7b485f90bfe15dc0dd817f19e6335c1678f11013a053c7c38079185e30a46158f6101ae066477b414f88c63e1c61c409d99ae33cc0a7809d08b2118c686414f81b6033461e409d9e222e543e38f690bf217fc2bb81bb02fe33cc66b82cf0c66027405880b3075e285c0f7829b0a1230fa04ecf11172a02743e385f90bfe15dc0dd817f19ae33cc7b28a17053630e461e8421029e303261fc079185e30a461f8f811ec12e563e38f6919e6335c1678b95179a32b46658c1708c6034c7b78c311ece3db27b9c6890f0e19f27b7cb950f8e2f3460b8ccb1efa3d9e2108cce979b020417382911ef63c425cac09d0376016c31c8635172a02041738291052a0ebc788801f01ba01cc0a983d6965701f4021809a932b18cc5e68b2b02ca26520a7c05b008a053c0394b9599e6332c04e87c70bf217fc2bb8cd70c6e18d42f48ccf0bae2e5420e8cc8813b1f1c7b485f90bfe15dc0dd817f19e6335c16786370c6a18cc7b78f111dea3cb404e8c311996033423185e9199e175c5e68b2b1ee63d9a7b6c0371e6e019c1258671002a194c38983fc813b06ec0bf87c719e6335c04e8f6c9f0f0a6c50b4f6f88361f1c0dd817f19ae33cc7b78f7d18423d927c2c45f08c6342a7c1c71b0ccb02a433286929e6f1ae436086530cc219c438c8f369efb1f1c7bd8f690bf217fc2bb81bb02fe33cc7be8cd69f031af40d2865b1eff1a340544f7d8c6e18d42f48f789ef701f41738291055609ca7bccc21059e18cc7968c671996333c60b84630bae2f3459581671eef02a4344868d0ca6196c33887171e6f3cdc0334f6f8f8e17e42ff857719e6335c31b86350bd23dbc6004f758eee1c5a7b9c2e719893d9e0dd817f075e0ecc1da835906121b4432986890d7202a41278f669ee3)) (q (ReplayFast.packedGroup 6 0x30405a8ef104923d7c62547df82fe06dc0078c5105ae06b462280d1014618042fc824306f2057c0bd80510c7218d41e98c4d076e1f7c7e5400f835a01840078f9301a230446414f93814606b40dc819700a23f4c16b8efb0286323c7698c2b00ea3f5c36087411f253f5e06080b51de209247af8c809df7014434d87410d82092400880071df5003e05181ad0372065c06080b500a23f4c16b8e7b001e323c0a1869b0e821b0477882491e6b3d7c668469b80a219e434d8f349cf706b406880cb1da630aa007cfd305ae028c0cb80c30182014473d87610d1e1afc124824f001e152c05485d31fab11947714e7b9fa60b5c051817f036e18042fc824306f2057c0bd81ad032e030c06080511faa04a43fb8fd70632173c5768c930b6639ec430c861049d3f5e54e8f21139a0a046404fd5814605fc0db86010bf2090c1bc8fd09fa7028c0bf81b70c0217e41218379035a06e402886331daa321c67e80d10286018c33b876102522b2a648cc910bbe324a7e8c63315953f3e6458ea9191104a63588699032e02d402886330286049409480eb09d605f40c081da9f9b02a41d18f0f8d1e31f63b086f6984f32041528c7c8147028c0af817b035a06dc0bf80510c7218d46228c5101a20b5c61383d31e1e0edc4118fcb82fe06b462281b718a20edc0dc8c5b1f8a065c77782971e42312c1408af6984f05fc0dc8c5b1f8a06dc62882d7035a31140688197018202d402886331f9202a434487870cfa3b4c613803701e605f40c080889e0b3c143444fc980f201d46258fc79f6a309a7e2c63308ba118462b8ea918a9028e0d681b7018202d4028863306ba3b5464380d10286018c33886730f0e1e24344867f1f8a028c16582d119b2331c7908fb5052a0a5c61b802d010e06040be4fc5836e06b464380d1037233f40cb80511da630dc03a80a91f87117422b84611eda33e2787ccd906ba313232ec0170152197432a4c999932330c0408f0e9f8303c47de4fbf85c6174a7ddcfbb18f50a9610482a49f7b016c0de849d02713eee1bd8cd48e1b1ddc3864fb984120b027dbc6fb0e353ed603e82a705213ece228865719820b8c7d8c5df0b9d3dce7b980a89f5f1a2c05446a986f602a4354816a9f5b02a4747ce8f08f93eae05484831d1f3a3c3444fa985c6178a0c6c0d1019631fc0c68c2e9f4f330c1bd8cd89f4b02041724fa39f220ef261ac18103060ac461a42a581020a941494fa18cc207627cfc0510196021c0328f9d8cb61a027cdc0ed02490a1e1bd82869f330b841d74f9780f20a1a7cac2dd05293e4e34880a908ae11742308f6d19151bb63c586ec9e870144068819b03b204947a186ae9daf03cc76b46c98e661bec34345c18d921d0434242b180fa038415885c09f231df438046658cca1cca172c20f05ca0a523bfc41f18dd197e3a0865e8efb1dfc3be4f8f8d2202a27c6cc6d02fe31427c5c32d06993da614a8cc69d470ed47b48b328d871b0c75183009f13015477882491ebe319a7c3c6bd04913da6575839316f505ee0bd8b329e93097c1b84f3b8e6e0d2a797c5d50b9505ee0bd8f8718d505ee0bd8ce69e4f0cb41a54f2180fe0a4c148802d01823b5a0bdcc6b07223c841c98b7b0c662f4c03f86390c6a0f440d6817b03d613845f24f2182fe0e44790418d835a0632790c6010bf20dcc5754f0198420f5a0bfc1b502fd3b4e03f86331da53b5603f8633006e30dc769c0f3031e05f2610c0df1e5d3056633859d18e5303e31a863708e21c962f685ce860703b40ac40a185e618e431a809d05de3c8477a830305e6027417786010bf218d431b835906ea06ec1d783b5014211bc36bc5d30b9e15742f640a182fe3cb43988f690dae028406d8ccf181e11ac2388cbb18ea347468a8d0d1de20f7c26a86c10e821c9421a4c0f8bfe17e42e985cf0b0615ca398c2c9059632b236bcf6902fe0c0436a87770d7a1b5c3988ef119611cc67b48cad049207fc669826f192d1b5e18086d50eee1af433a8f691e5a1b5c7788249182e332c0038f6700cd1b5e18086d70e821cc47b48c65196e305460785d50b9e11442388eef034a32f2607ccbb0c6611542108c3f090606942878cbd08e21422181c2f3013a0bbc31c86351daa0ed41eb81b107660d6412d836b0b96174c2ea8ed308de11c4131826918420c0c18586d50eee196434b8c230592303a611c05319a2332c7a481a91e4d303e02982ef0ba611c4237846b00f23c8c79d81a91e02343c6118ca71a2e03ac100803907be005a181cc2118960b241818c5918aa1b546238c0f0842015c3bb80390cea019a76ac3ab04b63b52329c46108ba194a595c0dd16553e1e0798f009dcb02bc05a8ee49e47172c2e985d508a23c8a5e6cbcd188606646224f81832e32040cc819b18ce05fc6254f7d8f0e1b0a7acc14300c53cfe3198ccd1d52332a78cc08105ce0a4414a829703fa3c62785c8611de12f2e3bb86bc8cc31abc32dc7770ce9195e319845f08c6194e65c8ea9196d056602980a91e7e04aa04ec7c719e6335c04e865702b232e43198ea9196e118c624805317960b3c30085f906ea3d641d581b108520ed406282e71e1632b403c80a90d1232ec32985d70da20c220acc09d19e6335c16787c70c6618042fc80551dbe0dd47ac8edd085202dc06282e71efa3aa42218021005e0f64780865b18aa) (ReplayFast.packedGroup 6 0x5fe3198b5a825304a434a8cb10c6a05fc1ac83ab0c72070c1eb81bf028603440cb8cef1866326c32b86750eee1abc0ef851319d930ce0078c6b00ee050c068819700a20a9461a8cc51e060b44054845708ba11847b68cea8caf014432b46958252050c068800f032e01446198ed31cf63bec6368cd901da3e6c7a186950302060c3c386a7186e19c403282b10072327277dc19718663b4c0a180d105ae3bea769cc330386046400781c10252050c0688197018201446328cb301da3e6c7698f430d2e30bc0c087770dea3b947828cad05a60e7e1bd839e986730cc6584f05852e01447da82ab195e325416680390602018c774c65b0da93b4e0078c6500ee04a40a180d1032e030405a8051030607642b586b106f61d84656868305220a5c01b80868ad703b403b856b02d530ce1ae8ce682530ed40948359075632c41ae86a7107a30cc01d8cf49867003c63680ed00ee050c06880c3016a014431980650ce21e1c328801707b2110c67c83dd19e920f606080b503fa080c7b446ad893233da353ccfb084633d234dc0d100a201a22b5c6330d4e1a943bb87890d2e1ab409381db031b123428785028253050c0688119001e065c028812902fe319403b8f9b0d2a1a643c387610ce21a3c0c680a90ad6325432bc03900c515ae06880af016a01440318035006e30bc158809b195e0aac398424d806e20f20c6c0c3018218cc30085ff0bf2195c3298cc1197a174c0df837919663f441db8ea3086232bc65c8fb31d5215ca0bfc14301a2003c0cb8e7b02fe31a41268c63054a0634633424d8286034400781970186030402881ff1df61a6c16c874118f61b04126417f832e39ec0bf814301a201447cd86950f0e19c42b58c33006e018a73dc14301a20b2c77d456b80a2050c0cb8f9b0d321d8435f86950f0e19c406880c3018215ac77d806305b2001c01c8725049b0934622c54b0ba520f60c180868e4b33541528caa8ad7050c0cb80d1031b0b4477d4129825218e40e1800f032a05fe0288143032e05fc7cd86950f0e19c434c87610d7e050c0688197018603040288efb00c60b2c16882d9000e00e464c824d1f6a152c2e98cd482ff050c068800f032e030477d82cb05a231a47da8c668253003c0c0814301a204640cb80510c66319403b80ed1f361a5434c86970f0e1d843bb86710d1e1a9c0b5816d025232e47548cb7197632d4210803b00c904a603b81970c0217e426a8cbd037e0de46598ea3072a10c4054400f832e030c06080b50c6618042fc817f036e06e40d6800f188a1c942b58379031a32cc65e8c7f1e523ba46568f21052a0a5c016803102fa110c0c08cb900f620f41db8fd1195e04a47da8761185e1a0c043483d82863ca40c681d90d621d843418ed3010e30ba2b5cc45035a06e40bf80c301823e947e9883d182615aa41ec6330bf218d403c807b1902333479f8ea90922129c28f8ccf0a2620f22b5cfd31f4a1c9462281ad037206dc0bf819700a239ec6638c8101a2050c2b580a90d1a3c143bb80051e9915ae7d28c81018603042fc863505b633542e9856b0a3e333c2538ccb0a2612445d44f05988a06b47d28c81028603447824e7b988a06b473d8ed58286321273dce7b0e4a31140db819700a23f740028ed5024a0b4c7a34fdf85a60b2466c4fdd9fa631140af817b035a06e40db817f032e030c06080510bf218d473d8f0501520b4c16a8283190e34042e9856b0a3e33ec2538cf70a2612445824f0580a23c127edc0d11fb303546464fd3837233ba392c1b90e4a33ba7acc56b0ba51c96622800f035a06dc0cb80c3018202d402886330e4a06346598c7f0286194c7948ee9195a3c8414a8297005a00c40be8443030232e403d8f590f1219fc0438c2f1f6a32bc1db82cd1ddd3d6634586ad01520e640ec4ee9801e3ca43298c45035a31fc0a181b7196606340cb805100f20b4c7744f29806e3b4c61746538c66194a392c0c301821c94609c46508c23b8c2e9856b01463442392cc45035a06dc0288c130e261e1c338872500723ca47ac8c869e531c9401c8c130e261e1c3388fa5188a06b40288f2919023d660688f589f970b6c66a4f2998261c5c3bb868d035a065c03c8fca8e4b304c38b87770d1a3e940d681b7032e331439280791f963272392cfa5198a0d640af817b0186030405d86350c6e081c12e825f04c63ca4675859d0e4a33ca7e5c05105a6321406880a89f930edc1844f298186030431985ff0bf23aa42b685cf0c6a18dc2f64c13988a3f247948c1304c633c2609c0c3016a0144030863319463aa42218ca107b2124460983fa9e53311402881b706b23f2478e8fa51e52331278ec0c3018202ec05a863319f23aa42218cf700620f642488f1d04b93ca603c8c45035a065c1698f2919093f267d2815f02f63f242ce8cc49f930d6462280511f923f2c2a58f5719e615ac6744fcb8186030405d825d0ba6081c6554fc980f63e9462281ad036e065c06180c11f96174c03d8fa500a2152c7ab856b19ee32247e48cca9f9734046498cd51f930b4c7944f938186030405d80b500a218cc754844318aa00c41ec825d18a6152c7afc41f07f931160bf8c4e9823028c62e47df8a26120a051c0c30182157c2e9400f835a06e40db817f032e030402880a3001e31146288c5b01a20b5c7e287df1f9202a434687770d7a))) (q (q (ReplayFast.packedGroup 6 0x314c09481bb0746003c319824d197a33f463b870919a20dec411845f08c62a767a88d1690471c246688203001e31dc03b8197018602d4028863301521a2c34687890eee1b1438b828b0b3a345c75484431a1e0f642a78f5f1a0d1c260078c7700ee065c06180c1017602d40288633052a00c40fe82090886329c68b803908be3b4c054854b0a9e1a2468787870fed09366298129035e06ec0cb80510c7218cc31a8465049a0f4c384882300ee02a434687770e2e2a745fe8c7f196632e460a8cae97fb2ff431a8639037606bc1e980c1016a18cc0fe81ff107a0a5464c8c81199a30561db84d516b52ff6232819700a201dc054868f0ec21cfc34687770d7a18d431c81bb035e0f4c76982490a9e0d646138bfd182a322c26a8694984f152c23281970186030405d80b519f233dc66384d5052a00c420c848d09ed2ff660a83b717fa1a5260ac07708ca18cc5ad8ea517fb135466e48238c6a18e409481bb035e0f4c232800f032e030405a8c6518da31846348c67076e0a5441181fd1d491c2631a8639025206ec0d7824d07a61194007819700f21c246328c6d18c231a410183b71d4909362328c53001e065c06180b500a218cc126817b18ca309c7968c67182a02a42ce8ea908861a345fe8c7107b21ddc63787171ebd309e00781970186030405d80b500a20a547da803103fa30a403a803701523b4c344854b0a9e1e1c63887f78ce21fda126c46518a604a40d78197018202ec05a805100ee02a4344868d0d1e1e1c3bb87610ce21c5c35e873f0e122a741268c7f1916320461384d5052a195c27b802d1fae05042468359027509362328c53032e014403b80a90d1a1ddc38b8709153a1a3c3b0873f0d121e1c338867d018202d464484d5199a0a447da8297049a30ea644cc53025206bc0cb84f30a26333c00780c10c7218cc7da82a5032a25fc0e781830cae30b254ec0c3018202d40288633085e110c01883d9052a33246568c891e7d1c262328c53032e014403b80a90d161e2438f86a5025206bc0dd86330bfe17e43848ea90aee2a72644c54f1ebd2a7605a80c30c6604a40dd81af08ca065c028807701521a2c3c486a50e3e1c2422183d91d521a343bb8717153a31fc6468c8908423d3a54ec3a3025206bc31a851f0c6606ec232819700a201dc054868b0f121a9438f87091d521a243c38729153a0dec5968b1d0a263db477dc54f19752a7667d8cf70a26108423e470980ee11940cb87091df633e426a859d15393bee319837b099e2c5a384c6330e12321a77bc59d1625314e09481af1fb51c26645837b0b3a13545894129874600440078197018202d40288c431892316c03b81291f8a1c2462582950062314c62f82d91dee3b4c06980cb1f8e313277bc0c30176152c2a78c5518ba10942094c538022003c62183a318b602d406180c10e12312c62482911f8a04a403b819700a2174c2e7854b18a63b4c165831918993b4e77b824a8e1300441d18c5b1f8a3124094800f188601dc0cb80c301820144168870918be174c2a5824b0d821d0434880a918a7035462c4709802231241d18c5b1f8a003c62186330e12315c26a859d17a52a7621c8013030a05b2384c0c3016a01443198ea9088631541ec854f18a600ec20f83fd0e261e1c38483ec8853030c0608fb0874700440de8c4e8253030405a81fd04060a5462540118c0217e408c8cb1002210a41c8837902520d7477d82d7032e014476981ff07460922218c63308be118c7e74129825232c4008842906ba046430085f907220de477d82d700a20bcc0698efd1e0610c454e8d2488630d7477d83910c7218d40d983d302fe10c45544a9d80ee0b5c7878cd106f62a72787c1970186030405a8633052a0a44018829708863bbc22f8d169e07014416b835d01a63bf477d8077001e065c06080b5153a3c0c2328fcc9e0b3c3c0544f039dce3eec14b82909dfb030c06085d30b9e152c2ea8c339866093a77dc2d7001e065c06080b51f120e8e35e87770dea0e8a769c0c1153a0dec64c8cc5054a326a214c42919cd3a9616c805101a602a4344868d0f0e1ddc36886bd0612092c2d98b7a986b0b2c06180c10ba6173c2a585d5049630ce75283088853030408c812908523212276c295190100460948119001e0304008869909da31b42148c608d3306cc0df8c8689db030408c8129002213b41da869919cd1fde209841b00cd1dce3c587730bed1a6665881290232030c060842907560d6434c82cb05a20b646418c8119263bd418c85ce8d33014407686991916117403b81970fed1a660cb80c3018202d43198ea9088632240188491052a04ac640869905a23bf477844ed99fa10a46474011996204a408c800f0c0217e41c8835d06f23f44751801103c633bc218c35d05ae06cc03b8431191232340d9819700a2035422a84ec886306cc03b819700a218cc7548c8b08621fde64680d509db02a434687770d7a3f5a0f1cc7703663182008c35d1fa20b5c0f1800f032e030405a80510fee004427784ed01521a343bb86bd1f1100463fb84e90232003c0cb80510c6617e456284a71d5231cc22e84ed0152056434680110eee3e1a276c00f01aa31d20f1c3910232003c27481c11fa2065c31985f900ee03b426a8a9d02ca250c0f18ad509d613b45628159094e03547548d148d2b18cc7e88393162d) (ReplayFast.packedGroup 6 0x34942488c5e814731a40d985f9035e0fc425381b1001603540088fa5199e316467d837b01463472634cfdb0015319e1bd817098cb3e946624c63886a3cfa630cea919f2314e2ce8436988f1a4c05446538ca60b4c16a8cf71eb23402329cfa5198e332c7ac86529877194c61d4c438c663b8261dccc705aa3402219c43319e930d63198b1706f6312c668849109ed304e0548c118d121e1c3388066801700440058b0d84ce33c23bfc49118ad1bde2ce84388d4f18cc26a897e8ca70b4c7e544338d121e1c3388051086300ec20f8066874318cc39687330eee1bec38b869307fa02a41ec83df05a6110c666428b8a263eaa126c7870e5211fa0b5c2d306f6004c00a817108660a2a005c00b19ad028e2488b0c8017004406180c10c6a18dc00585cf014617b2094c0511eed002e094800f00223e94796819700a21f1c1d1824d02d600447d287c70252003c31c863519e60e840058c6119020f4c1bd8af68743117c218400b801e00447d28f2d0f8e0e8c0cb805101521a3c3b086f702d60e840d78cf3198a003c0088fa51e5a065c1bd817b0502002a0b5c0111f4a1f1c1d18129001e3cb40cb80c3016a0144319865302d631ec6498fbb035e06cc62f8d2501da3b8c054868b0d1a1e243bb86a50e2e05c426a8d1b1d52110c68983d909221a661fd81e3883e34220b5c051001e004409487c71f4a0e8c3298f2d032e030c05a86330d4e30442ce843101521a343bb871702d631840f18c73035e3aa42218c4318e20f64248877f07f510c6319843108ca1a620b5c37b0c662c5c094800f00223e94796819700a202a4345868d0d1e1e243bb87610d4a1c5c37b83a506b232140d78c1301da138c0b54c1380223e4c62b4c119e5a065c31985f91902319c7a581af036602a46258cd10d161a3434780ed0f121ddc3b086a50d2e1cfc5fe8ccd1e7e3aa424884a702560e4c5864bfd81da13540b684e509e51a9e79681970c6605ec75183590d4e32047a581af0366312c66880ed02b212445e984d51e7d1a9e1bd8b328d33118c0d98a9c8ccb3aa468b46539f4a3cb40cb824d8d32321c6368d01198e33f40d78fc318a202a4076868b0f121c7c7ae81971f8602a434687770e2e18cc67c8f1d1d520d6467b849102b104a600880c3018204a42e787c7049a04a400880c30182173c3e386350c72070c1e986530cca3e941d1800f1e5a065c0288ee7001e00447d28f2d032e014477785b516f5199617d8b7b05f62bdc0088fa505023312329c6350c72070c00880c3018204a42e787c707a609345bf442982863d0a126c3b719cd04a60e180111f4a18e431a8637025210a43e385e507a60e8c1268263057915ae7c28d1308b6346a126c24d0baa003c0088fa51e5a194c2b580370cca0a6c5fe8c6d0d4e060c7cf4bfd876e279a332c6390386003c042819500223e946338cc703060edc4b6465380a200e403186750eee1b541828fc90532331a2b5c0111f4a003c0cb80af00a2194c0de8665188e32746318c2d1e56325c1bd856a8ccb098c008465384c6329a276c6890151093612681bd19dd10a600880a319e109360a18c4e8253004406180c11826175400780111f4a3cb40cb80510c6a18dc09487c70bca0e8c7d28263049904a600780111f4a3cb40cb805102520e8c05486890f0e1b447e48ce687473f7c1668cc6849b02a461f86890f0e1b447e48cc705323272094c0110376070c7d286390c6a0f5c1d5835902520b246624129801e00447d28f2d032e0144054868d0eee1a5c60881431f3631aa008c00f032e030c0608051074604a40dd81af049a173c2ea8bfd0022319463f8cb3197a194c03b80d101521a243c386d108523f246574429802209342148cbe80232ff406180c1049a174c2a58129035e0e8c00780b500a200442768c77191e01dc0688c3b18a633841db8c3503fa080c3324c53818603042e986330bfe17e421485731a3a3aa42298d169877065c054868d0eee1af406080b51da63d8479a4665852a3342276cbfd0186030412685d30a9604a40d7800f032e02d4028863309da3184068866518760a5401881fd08863b4c03d8c7298773cb46338c1584063b4a332c63308ba11847a244ed97fa030c060824d0ba6152c09481af032e014431980770cca13b47ec8ed308ba11847e744ed818202d40fe820309d91996068807700222ff406180c1049a174c2a5819700a219940ff8ed308ae30ec2148d1e8ccb034403b801117fa030c060824d0b9e175409481af0746065c0288c151876199405483b71dd60c2261dc0c30182174c05a845d08c230a41db8c3503fa080c14a8f3e9853338c2ae8cda8ccb003c1268c5300ee04a40d785b1018603042e78c3b17fa065c02886651851314e634842918f130ee6488c829853030c060824d0b9e17542e98129035e0e8c60a8ce30aba336c66f8513184f10842414c15818603042e986330bfe17e431a84290ae632a428f8d1f1d520a942898d1919a6135441ec37b161d00465fe80c3018209342e9854b025206bc0dd83a30022065c0288f8d190e20f467e807701a23f0c7694bfd8186030412685cf025206ec05a8bfd05ae0b2c1688cc7104633625fec0c3018209342e78129037602d465982d3059a32b4657882386320a42126c12903760934384c70905b20b6c659470999820b5c680424d99e6)) (q (ReplayFast.packedGroup 6 0x1a662108d1485e3078c16980770346014405482f109a61a6434487870e5234542108ca719ba32d62eb847e984f014460ac00900cd1a6617883f103c60b4c03b81a300a2134c65c8eed18290bc677386350c6e309c17886991a3611c4650c2ed0b9e174c2af85ec8d33078c169807703460144054868d0eee1c5c34587890d8a1a94773800b0c6605ac79a80c505da1434246869885e3309c67581e305a601dc0d1805101521a343bb87170d161e2436286a50d121e1c39486d104fe0e44773800b0c6605ac0c6856b1942143428482f1091a100c2a585c90baa337c28d8fc91919309e0f182d300ee068c02880a90d121e1c3948ee7001618cc65a82df1e6a346c23885cf0a12175468a850f184d3cd60f182d300ee068c02880a90d1a1ddc38b868b0f121b1435286890f0e1ca4773816b031a328265ac3f11dce17fc2fc8cb51a3611c4796c2e30b9e174c770c5df0ae532d60f182d300ee068c02880a90d1a1ddc38b868b0f121b1435286890f0e1ca4773816b031a32841718d209943002c02886330ad6143424684030a96174c690456b88e234820c6c0510c6610841fd818d08f9078e0d18ee700ee078c217856b12b631a46508c4308b23db2650c46308aa34824adc42f1e7e11546674725876e256a2b5c633001611a4286848d0106110c1ec802500623aa41c880510ad60b9463482950e120b7405486890d1a1e1c3bb86710e2e10c43928ca1196d1c9602883fb0806107c2a78cb48ad718cc00584690a12143c041844307b210bc79f8cc91dc2107c38987870e5211f466741e39dce002c77e81e31e0615aa0f1c1e305b6068c77380770016014431980a90d121a343c387770e521c5c3928fa5199a32ac7718cca99573e94028863307be32ac6678cc30bae1084241818d07f53b8600580510c6614342468f6707f532ae7d2826719a51c960f182db00ee068c773800b0c6632ac7708f2b09a6342c0a7846d0e4a315a795c00b0c663b8c65b4ca181021a343bb86bd0d121e1c368867105b6002c0288cdb1e560a5c149802d03fa08241248ca106b20d7432b8c55028204da795c2db1e7a0c12770c08105b601dc0d1805101521a343bb86bd0e2e1a243c3867100160fc46168cb91dda092c12781fd002a001c1ac835d052a100c0318c57017a12347704c2d80ee0144054868d0eee1c5c005863307be30b479680c50a1a123479583fa9e5b020434487870ce2014414a8209192a00e40338f2b883e32d2616c3df01020144054868d0eee1c5c00586330a9e100c246850d018a0a540fe8ed282c7020403b805101523b9c00582dd054a3a941488295052e07f40b18c2d1e0718cc771c46d19ab12642864c2d8d121e1c33e80771a0230e20b1c07700a202a434587890caa1a243c3867d185a00e46518cb9185e0f7c0b14ca380a23b8a616c68b0f12195434487870cfa01dc0288ca3185a0f7c01b816382c6021a655c2db00ee068c02880a90d1a1ddc38b800b0c6633346568c411996053c2368725189531062a78c89199d078e7738efd1a36078c2298d2083c7335404082e519820e4438481a300ee002c028863301521a2434687870eee19c438b81e31a26053c2368c5f0e4b1434076835d091a05620f1c3df03c6020400580510c660fec033848d006e00e42868c41195603147b840238d1a1ddc35e86890f0e19c466a808105ca33041c887090016014439282dd03fe195c14a82490282008c016835906ba04dc62f4efd88e23bf47d282ed0ba6157c6694efd8c66002c238850d1dfa3c7478184991e52342c2298d0c9e53116c22a8d149e3b0b3416b8cae9e07002c77e8471034601dc02880a90d1a1ddc38b86bd1e063c746658f0f05d2311278ec63308e2143424681a300ee053c36b8cad1dd6312a36bc6350c6e0ba436b4f0f80a232dc665808105d23d8a781c633001611c4286848d00a200441ef840307f6152c21085d305d2333a77ec63308e214342ff85f905c6173c2e985df093215ca775c0ed06ba0562773c4cf19dd3b8e2a78ed290073b8c03b81a306f6200a771c0d51a39200e692880319c2347476fc6350c6e175c2f48b36900718cc7548edf1a4a343c23182d500a202a434487870ce21a343bb87170d7a200c1338d229007349416a8d0f08c6002c02885ff0bf232f42bb82030a9e094440183fd08020d641ae8009091a316c0328ee1828204f276fc6331d52343c2108d1c9d4b0b747da416382c6005a751cf0d191934261ac83b29a0f03842274c7598ea110a218c0511a2610c46844d01806e022a094c54f025133d67768b2c99c7144c58e47f780a2020417282951972008c01881fd04120b6465180a900721a2476987870a961fdc7764ca980a23bc2653c2671a313226229805107be322264bc051191310841fe46b99de21ae479b8c778f0e152c3688c770b95320e02882e5052a32f410482d7001e329a63dcedf062531e62468141027131de2ea830898eb00940634c7385320282634c08105d20a54018863308d6110a608c5d30147152c769401180a2333468a808105ca0ba406a8295084232e410482d71946003e05480391821002e007800b01aa31d40518633162e31a40d8800b01aa00441bd8cfa8023004400580d51f4a333a638cf591a19028e051800b01aa3db468a8c6909aa002c06a81b31a3931be1bd8b1698db) (ReplayFast.packedGroup 6 0x30cc644854b0b9631562ef8cfe98671c5460ac7890e3e10d2181c42108aa01dc02881a3182a1c240548c33091a315405f800b0605315603b81a300a202a434787610e7e031405c8163186a31b46418295092207f46518c4898671a343bb87170d161e2435286890f0e1ca433881a30166108422a816300ee002c02883fb08020024009806502e205b40a0837b030211f4011850f039e153c0f98c7e82ab055405f86010bf20dc409e4c3180a21a2c34687890eee1a9438b816707f5305623581a308aa01dc0288637182a02a416982d7195a30b6752844a982b11ac062842108aa002c028868b0d1a1e243bb86a50e2e059c1fd8c97091a152c2e585df0852348c2488c5c885302fc181c6010bf203c40f1c371027d059e0d1816300ee004c1ef817106f600420b1c1e302c6034406980d519f63a8c66f41638606059c3198ee70016058c771430382ce058c60a8c2d06061f1c214430383c6058c7738633001614340b38c15185a33cc22c8fa5091a01dc16f842907663c341ac836b179a12646658c5505aa0c0a616cf4719d13056773800b02c63054214809d185318cc28686010bf20b841d9849d06e930560b381631dce18d431b83ff182a0b1c2e785d30bda157461482cb196d3056773816307fe059c214871b8016014431a863705de0ebc1d985cf0ba60ed41ac85d50bda152c2ae8c29186632da214c1671dce18cc00581630a1a078c35643ff8016303a0b3c16303c610a40b383ff0db21f1c67d46d98c6a18dc65043ff82ce10a40f183ff013a33ea1ffc1671a0a058c21481671dce18cc005850d091a078c1ff82ef19f50ffe38d800b00a2173c2e985d50a9633ec66f8c15075e0ffc1da86d88e3732ec1658cde8db31c6c18486fb0db130561ec83df1d1e3452349c0a90d121a343c387770ce21c5c60a83fa82cf10a43198ee70016058c284850f0a1a12340f1807700a211542108c2d1f4a30ac67987c7198e336416a85d709061ccc37d86930152059c76f4c2b85da30aa616c42108aa10a43198ee70016058c284850f0a1a12340f1807700a21c646798c2f1862059c61680a8986317e41f885ff0aee30c238cc42108aa014461582c705de0ba46638cb304061c641fd83d907be3a3c67c47198e261c643c387410e521b04241824b0baa152c2e44429961a10a25e6c15f03322f346438c4186d60eca615c4550b9e174c2ea854b188110a61f8816303c63b9c03b80511e5233cc231842919ea1a6438b87770d1a02a40cc8c2b1d46321a615cf0d19f51a6623183f10c66002c286848d00a230ac1ec83df1d1e3bb434c84009d1f18cc684c083088533d616c8cba9857118c319800b0a1a12340288efb080510a60f183f102c63ca467984630c663b9c00585090a1e01dc0288421185630b4214854f19ea32cc16a8f0d0152066463f442980a2058c77386330016142428783f11e5233cc2108c2d08c617e42ff857700ee10a45964cf587e218cc776854f0106110c65680311f2931062008e91090530b62318e8e985710841f881631e5233cc23186331dce002c284850f0a1a123402883df1d252ca6394847c8853059c05482d91961058e773846d19d233b40f18ee708e211a40b18b290f8e134c67c41639dce11a467584291dce11c467981630b3a2cca214cb291dce11a406281e3001605940b484d319f20ecc1d78f0d06b20dac1da8c8b0852315a594cee702c611a46158ceb1dce11c42fc846d0bfe15dc679859d1eaa2ca2615c1e31dce11c4679816305aa11a422880c500ee002c028816701521a343bb87170d7a32c4101854f191209446848cf882c73b9c23881e302c630ac7d287c7198d30ae77384710c6a18dc0b185e9084233cc234846d08a2031405c815f0bfe17e42bb8c2b05220a5c616816718632cb42a78edf195d30b6617807700a230b466e85d7187d30be16782d9195d30ae0288061198632b42a78f7882c731940f18ee708e233cc234846d08a201dc02885ff0bf215dc6178cf51862058c7528cc7195a3c3416c8c411f023e0a0b1c1e3186e058c7868199185530c631b8085089530be773845100ee059c0b28f2d0cfe058c7528cc482c73b9c2388cf308d211446188163185d3cb6773847119e611a42288ccd1972058e16c81628cff00dc1ef80890d0219fc3bb87890e2e1cac0c642f188da34320f1cee703c6034406a800b0c660bc4284851b19190bc6773846905e130f661e8ea5199d3ca62ff85f91e590bc60f180d509a634520f1c2f103c63ca27a6c6350c6e11646508c429e53020c3198ee708d2110c7548d0307b23db401d80510846019c33987890e160fb20f1c1e308aa33b20f1c6331dce002c17884690a12143c286848d0106110c1ec8ea903c60b4c0d1807700a202a4344868d0f0e1ddc39487171e52340c7b68f4b884611f2683c0830c66110c012863705be341c0634f459dd6127462a4f2980a206341fd8d05883e3412178cee7001618cc17884510a1a3ca47a284991a153d1e1768f589e8b3b9c1788f2908a618cc00584511dc71434770c4991a19303e2ff85f905c6173c2e98f031dc10bc6773800b0c660bc42698ee31a15157e17685d31a22157c6074f438c66002c653850d0932344a688c2df1eb2173c2ef8d109e7b2e5462c4f3580a2028a775c1a300ee3baa608c0511821329e23684711a25)))) (q (q (q (ReplayFast.packedGroup 6 0x944644431d8a96172c2ef831b0522334a128c16300ee30ca094c42100160b841d9835900a202a4344868d0f0e1ddc39487170d7a04a464b801504a104a62d88f0d05c2152c2e58c910baa1f7a051c0a319f6028c0b1800b0c6604a4228831d0a1a303c77084631a410c76228863305e23f54692846308be199441142f188a218cc7948ea91a3a117468a41298346028c03b800b00a204a41788c0f0e1202a434687770e2e348434c8f2b0252028c17881a300ee01440058c0f0e1202a434687770e2e348434c86330a1a12342748eeb1e790bc60b186330bfe17e423684710ad60bc466f8cba8253028c65d81a300ee028c094831d0e12058c31983ff07e2110c63786331d520fc40d180771a3a195c79f82dd0fed195e02f8163001618cc4278657018e0b74667465782be18e407080e7187a32340ca81830d4d110e0d1807700a202a434587890e3e1b143528163004605ac62143ff8146058c00586330bfe17e42bb83ff10450c760058f2905c6173c02f831d1976333c16b8203182104a60d180a302c601dc028863301720314094870901521a243c3867d0ce21ad458b837b199e30f41528295052200dc652801f005a07f414b8657044e021c0a083470302045a1ffcca11a4105ae0b58434825303140d180a300ee002c028846b08de345468e8cbb1a1a0f7c16b80a90d1a1ddc38b81291eae100c62c848d085104a62a585cb0bbe347a051c0a30252114422a845908a60ffc6214129825232cc0518163001618cc221850d07fe33cc35686330bfe17e41f88cde8887058c03b846d08e211a467b8cf319f2153c1ef8c3319110c0e38a81e38f121c7a094c0a3001604a4228845508b2114c6078c428253028c0058633025214346078709093218cc005850d091a303c03b81a300a202a434687770e2e06347a28cb6831b01442108c5c8253068c051807700a211b423884690e1202a4344868d0f0e1ddc3948717025232dc65c83df031904a603b81a300a202a434587890e3e1a243c3867d08d211b406280b902c604a42108ca71a1610dc21a859d0012110a094c07703460144054868b0f121c7c34487870ce217e423885ff08da15dc23480bf02c604a46858155984e10d2094c07703460144054868d0eee1c5c34587890d4a1a243c3867102c6002c319812906f605c458880eb00260014076854f07f6019463c8c5e825301dc0d18051015204a401140a382c601dc028863303c60554204830319fa32cc67b81a500be3aa467c883d0e1202a4344868b0f0e1e24338871f086a0f6400a8c270836028a41ec2e318aa173a204c63308ae114c54e4303834605540f1816300ee002c028863306061c24054868f0ec21cfc411805f081232f458b884f09e60dec2898cad18fe0b7407380c6881318cc7548077034601440548163107a211c637868b0f121c7c0b180770811211e20d805f00ee068c02883d9002a028e0518412907b18cc0b1884718de18cc754868b0f121c7c0d1816300ee008c63182dd086a1fda411c6330bfe17e46898577179e2c5c5e9884d0b660dec5ea8ccb05ba0c72181c6331e520b8c2e785d31d52177c2a58303197e068c0b1807700a20b5c054868b0f121c7c21a8d1889ef014405486890f0e19c403380071da50c0e1818cbe863b0204148831d018d0c0e00a81a300ee014416b8ed282ab078c0b1807700a218cc05c80c508a2055467e8cf7034a3aa42378cf90e1233cc05486890d161e1c3c4867d0e3e10d4004830318a6331a181cea505220c0c61b415588a2078c0b1807700a218cc0d1883d0e1202a434587890e3e208c754815518de102631b8435185a3cfa0aac1e300a2058c41e845100ee068c38480a91046002c34587890d4a1a3c3b0873f0c663aa40aa840908361a343bb86bd017e0f6400a84f7091a10542a5824a89ef068c2288eeb09ee316c250842882ab068c2288077197a32e427b84f3091a144c5fe8c7f02aa3122204c63302c618d431b8847177e2f4c5c58409179e16cc5ea85970bc52efe34587890e3e11440b18077086a310a423c6890f0e19c46134823818a02e40b186330bfe17e46898577162e2f4c5e7837b0b66332c4118bd4907b068c22880c5017201dc235846f1a1632dc16b80a90d121a2c3c387890cfa1a94362871f086a00240b5844399963a941488c3906070a5c04541e382c618cc2ff85f907e20c0c794857703c632cc6508cf283c70fc41818f290e12108422a816300ee002c02886330c0217e40d180a90d1a1a3c3bb87610e2e1cfc62e848d107a039c42380830886009401780c705ba078c61a48478d1a1ddc38b868b0f121c7c2fc83f10bfe15dc22a816300ee211c64b8bbf086a3bb25dfc45502c617e41f885ff0aee211c34587890e3e01dc21a8d1a908f18cc1fb8bce907b014422a842107e23ca434687770e2e317434587890e3e1a9434487870e5219c40d185f90bfe15dc0b18633107a2efc041844307b211fc4238c96977f18d428f842108aa0fc40b18077177e325c776854f087232f463f85b30fbd20f631a851f02c618cc6928c930046144c41e4bbf82c601dc02886330012004c1ef83f700ca05b464581cf177d31761f883fb08020f641ef8e8f1dda346a181c3f102c618cc2ff85f9060632cc62e8cf319bf15dc650c54f179d3176062845502c601dc2358cf907be) (ReplayFast.packedGroup 6 0x49a007c4210046058c31a8637001e17a418e8167034633cc18d85d705e2336218dc63317a90bc60288caf0636153c79b41678046003c04e8023001e0c740b3842100460c740b183a105e232ca1d0c07709ee153c679431d985e33ca0b3c023018a003c03b805101521a243c386710e52059c21083f108fe175c2184167995e326467281ff1945003e06284210046002c0288471001e02940d28443197a33841d783b3076a0d640b386b919a1059e06280b9052a0a440fe82971e2d003e23880c5004601dc0058051001e0ecc1ac8167197a338416580a91e160c720b3c02302ce09fc1d0873107ff0b4465743a182ce002c062800f07660d641d783b508d6008c03b805101521a343bb86bd19ae0c2c6548cb8861701dc02880a90d1a1ddc38b868b0f121c7c0b183df191210e42a58f230502195a0b3c0c50016003c1d783b508d602e4210802300ee01440b38295052200b41048297063a0e841658cb9192a00e403386710cea1e1c3bb87130daa3224185854b1e5d0e8606280bf0046002c0288cdd19320f7c01c80670ce21e1c38983fb091a1244626815102710c7606280b90842002c1d783b502ce0a4414b805101521a343bb86bd1dde0c6e00580c507660d6405c8f25195d059e0288cc3195a0b2c05484f718ee1a22007c471018a02e4210816300ee18cc0078cbd19fa0b5c64184f719a2152c1bd85cb1a46028e2cb8af8801f11ac06280b90842008c03b805102ce028c14a8209002232cc66c8c9d0596003a008c5b10842008c0b1807700a218cc31a86371e3a004405483df0d1604a461887890a96123c38f85cb087217b429485a10eae2e2c3c685930ef218945eb416788d60314210802300ee01440b0cfdf01521a2409487870a961ca42e585d508fd028e235802300ee002c0288cc3198e0b340548c31091a12442148c4a8047002c05182df004611440b0831b18e233cc22f816686370584228845b02cf341c68a416188a2115422c845318863d1c6838d0a8047008c676412781523054345402381460b7c02e816300ee002c31981270046068c0d08bcd1e1a039c2218c51018e1434252807d01061ffc67b8c3719f2058433f402380460ffc051800b05be0ecc1b58359075e3c340938fa502c618cc3568cf30cae173c63d831b10920a043e14023824e028c005802302ce0c741d08cfd1e0633da1d0cfa502c6002c31983a10a1a3d0c683843306f62c4c2ce8f031a1510ce24c8cca874318cc6878cd11a4a3aa41bd8ef71a2d0c767a3855f1a1d059e03b8051024e028c16f80230ca602a434587890e3e3e940b1863302ce0c743324167824e34440514023824e028c7d2816300ee002c028842102ce0e8461d80a90d161e2438f8023198e33cc3538d0719f1008e34687770e2e1a2c3c4871f0d4a028c7d2816300ee002c0288633086614342468d0707f6008c0098c668867058c03b8d2519a2200c3538d16874310841f880a305be3e942e785df08660e8467e44338842002c02886330a1a1424246850f18550e860b180610c660e84668416781463e9403b805102ce30ec0548433063b049c05182df00ba058c00586330d6a1a3c3b0873f01463e940b18633162e13cc1bd85131901059e09380a305be01740b1800b0c6e0c740b38c8701ce031c37bc07d0106112a0b3c4e902cd0c7605182df024e174c2a585cf0bbe17547d2805d02c6002c319831d0d6b039c42780c6863b13a421083f102c601dc02880610c6618d428f831d19020e861bd842d15f10c7631985130fbe210c1d0412781460b7c7d2800b063a0e4478683b3179a0d641b581270d3233cc356c07700a2331416a80a90d1a1ddc34b8c4f1daa3e6a34cc46f19d1049e18e80a300160b7c1d9836b06b20ebc1da83911e1a2f340b1807700a218cc210812719e61a64677846907fe0b5405486890d161a343c387890eee1aac38f87170d2e04ac24685030a1e1a9c6458c570286077a353c3df0ded04ae1fd801307be04ac62b469987e2058c2fc84e9094e3d043198ba2824f11c4677831d0146002c16f83b306d611c47868391179a3e940b1807700a218cc34c81270152195c1418bd28caf18cc58b412788d60c74051800b05be0ecc1b583911e1a2f34028868d0eee1a5c32b8c8b18ae050c0768491024d195e34587890e3e058c03b86568d3317e41f884a70c6a147c3198c811896144c2488b9e8ccb331c67b8c6119e5195e1ef84348ad705c4002806680471a343bb87170d121e1c3948fa5004632ac666416b81521a2c3c486a50d8a1c7c0b544438346069467e43ff98ca028a0b3c6350386144c28f8166863b028c7d28cc519ce058c178c63318dd059e3198bc482531a343bb87170d161e243528c89192e059c67c40a3801618042fc80a305c20ecc1ba812908a20c741ff8f29029e0bc21ffccf31faa118c5ca431d88a211546148408825333b409480a3001630a418e412999da04a4051800b063a3c0c674431d87fe3c3431a851f063a33ba1ffcf0d19090c760b186330a262f12094c0a31e1a04a40cc8c84825304a46798cb10016028c17083b306b201dc02882d90a9e0c72094c12919d90c7643080a88253028c7868471063a11bc0948ce8863b06940cc8c8e825332c4238812919dd09461688ef08253028c23580b905c2002c1d7807702520b4418e8ceb07be)) (q (ReplayFast.packedGroup 6 0x1a2637d87328cff1bec38846758e821d8a332c7410d6d198e3b086b08cab1e2432a465f8f121c2a2fbc7750bed19663b885f689cf1cec273448b8e6a122a00bc663002d195e32c80168cab195400b46518ca2005a219c0d100a210ca128c05504a1194e0408eae855302041544593809a3aaa146c0810519097602e825c852b020414a428f81020a3a148c08105210a4e040829289b718cc26d44dd8c66137226cc63309b1104e02f8412826f016c09b413d80b604f209fc05b027d01ce02c8072813701f404d413b80b604ea09cc05b027105e603f817882ef01fc0bb417d80fe05f226fc63309bd105602f8414882f017c20b441180be10422c0c42f014515ae1f08e968abf017473a44f78012307a277c009183112960048c16891f002460644438012307221cc6c3051110de2d5864088673e840314431835e016c0a68efe8853193c32044198eda1b3a204c1f3074207c21ffc64d1d410fc61c483d58b5e0af21e6c385079d0e8e36986c4874319341c28e80873f16bc223436b89de3c141d2431d8366146c0f9431b80be1062185c4dd0a110bc63a086f885cb0b5c02a81a3073e3bc435e87770de909361ea863d0799092e37d872683fb1e1c351418d9de20a0478d417f802e197c36041718012306a0b5c0091849059e0408e8682c70ba42e9416188da15da0aac29f029f0334777412980aa092a054c68f0151029e7b9808a814718dc223400b861e031a004c00b001231aa005c00b1dad01a6054824d0d11008e391867080231dbc38387050779002600480d519d900260048cec801f1a540bf40098046058c00586330c0217e431a863700121144053845508b2114c2048c431e9a1c6c00785ed00d23aa40a78cf91972004477e4069801e116422a84531886058c3198cf71a1631a44ad837b1a06108c051400f88b211542298c43081211440b1800b0c6618042fc85cf05d23cfc0078ea9029e33e465c801186f2315c1bd835d151d003e229845508b2310c22885cf05d23cfc2e481630c6617fc2fc8cf70ae60dec58a84750b122be2004c023001e02740078009004618d431b85e902c60042004c0230c6a18dc00785e90012058c3198cd919b633940b38ea919ba04a40b08ce100d205520b0c00b0c6633520aac1a300ee014416d80a90d221d043b1868f0ec21cfc34587890e3e1a243c3867102c613cc2e1847902a904a6011808105ca32bc16d81a302c601dc0288633018a0a540fe8ed300d32f4c2d98bd4801f0024011800f00d21a6436c4069804601a4094871b0e620b2c36b8cb68253002c17783b306b201dc028847108de32dc68782cb034a3c640548f0b199501a666d846f0dae3d1c38d83ff1985003e004802302c601dc028800f00d23e9436c83a308e211ac23784431a1633dc0b58cca80d30024007800b0c6601a409481a30342110c67b8c9f18a104a6004800f00d2008c0b1807700a218cc0948cf719663aa436b82cb19f2331c05482030d163cd43c485d30b921a9438f80b70162175461f829705360a6461b8c9d0096026c0c08437050205ba094c1630c6631bc094412b8aa21dcc3a94129804601dc0288009001e0b34054868d0eee1af403481290256108c664412985d21b5c2e9854b1e1d01a60b1807700a202e4062847108de110c65b8cf705ae02a4344868d0f0e1ddc36886bd00d2152c2e585d5187e0c2414b869505220d647788cca80d332dc0288f611e1d003e01181630c66336c23786d702c1002601181630c6617fc2fc86350c6e0fc400485e9001e1f1c679857702523284657400f804618d431b80090bd2058c0078fa502ce00460948cf2801f008c31a8637001217a4007816300ee014438480110152068c679812919b1004638486350c6e17a4210800b0c661a2434687870eee19c438b86bd031a12342868011025231b402d80688253175c18d4069891a002c0288cc118da019c0348007028209241ac813c80230fc42fc85ff0aee18cc6578ca119c9002600784210046058c31986350c6e002417785cf0ba617b42c08b8a8013008c00786d9001618cc00481a308861434284848d0a1e1c62004c00f0842008c03b800b00a200447ef80a90d121a2c34687870f121ddc33886a50e2e1af4178837b196613dc778806700d2152c1ac80090282174c1fd80bd091a048c09e8c508023008c00881291e3a0b2c65941298022003c210807700a202a40958c6905d23114094412b80ee0144054868d0eee1af434587890d4a1a243c386d10ce2058c6568cc709ee019c2a58005000e17240b882490baa0e4c1844011804633646618c6905d23bf40088ce0801f008c0b186330c6a18dc0078fa502561f1c2f481670616068c2218cf3198e11a42eb8cf90b3a2f42185c1630046003c7d2812b0f8e059c61d842100ee014405486890f0e1ca465a8cf285e3058c03b80510ad5059e31981619f4e2c5a095c00f018a002c238812b0886310479c412b88d611c40078fa5018a10841f8802302c6002c02886330bf205841d783b3076a0d641b584a702ce04ac16482f117420a0c581412b8842008c03b805101521a343bb87170d2e04ac1788cef06161dfa178cce1092231320b3c3f119a2333462583df1846124434e8fb707f5058623580c50842008c03b805102c211ac0078fa50046058c03b8051198e330c66682cd07be) (ReplayFast.packedGroup 6 0x83e10786528b970e343248cbe840f081c12e45c98b9203142e54cdb83e60ffc0f84c658c12148c6328626990f153c6434cd98d7604a266bc6670c553356265850499a7135c0bc4cd180ea01ec6b44ccf9c9a39042ce8e02999b0bec1de466f9cc2108c73544938c1619bc249406380c61aba665c07904061952664c5af0135331e2968540998b1e043154cc383fe0922660c2811ced32fe2d4864098e718342c0cf531d7513de63984a4804b02fc02c80251d1e160427b4cbd9b8a10846e14cb3997a32cc02c8d39083a34fa659c421196532f665e805f194632ca65ec05f00b234ea65dc6250cb21de22bac6dd069d15c62ba85fb0ae132e60cd8da29967017c6594cb79b1e050c6e04cb39c6e32be20f8e2c995b17d42f88492995716bc04c844e99530f7c21a4ca7872a0df21fecc350c5500566518d3a800f005400383fc994b16942a0411b823e046c32e4ca38842108c7154ca18ce21c8c1fd4c9f8c32314a64ec5ad0c81326630b8c528df30cac37c474787b61d1a3a7c74f1099325e7748304992b050c6e34c938dba0d32415c82b0f26075c4074c9180be016c02c8d911a76050c6e14c8f80ba016c19d8374991b017c02e852d0ae517de30785f71d911b0e3618128991706840d18ebe8dfb1bf41dd41578942055c09c4c8983fe321e16c81288db311f436c872c8087010c06e8072990b114c641c43507da1c343904c819d32104a63fc46f082531061758c4098f702cc05885d2874b06ac16d83a498f3014c0d48f8e8bd70f94302414d829a04e22f3c5e70c7617aa63bc18f0f1531c621e84fe98df075c3b8c7710c5531b634886da98d7057c1bf4c67885e167a632c77b0e9614f2631c61f0c093186292853c98bf136441184a68afb14b42be4c5d8c76113a62dc5b30a52167a62cc38d0b5e02641604c579a6637a420f8dea98ab1854629c6470c611ffe292853f0e9f1ffc3a74c5180fa02042d6823f0585313e11982ba989b38146ba829b1c3115f62be854098970a7c6b54c49810601f42244c45810601fc26f4c438c2a18c261ecd911a4e10846c94c3b8b06097261cc5a50c8130de11d8542986b1dec619c6dd1f1530c62d386f6985f14fc616c6950dc120961c3807d00fe20922e1c45f0b8619d47c74c2b864a3c9a614c77b0dba3c9a613c5250a7d20960f581948d43184c35045578aae1812336c3890cd91fe63fc8393104919b611982c286c318341b086290cda1e12612c08300fe1372611c07d00fe065260fc027016a04dc257813e90930e144244c1d9f060fea10bc215042e181260dc51b0a15194602a81ff0ca1100e22f83df0a9e100a60cc4db1a11305e0db8176982b039c0d980c6982311bc20b4c0f808e01ca606c5251d092ff67418626979b19a43c04bbf8ee239f25d0c5230a522b62125c24b002d2e7e26a8434972b16ac2a04b1381f60eb2588c6550ce52be614d82031f2d2a76299861d0c090e8e164830107463e5a144c2c904020a6414443098bae0c22547c49913f311b420b482388ce208a4adc3250e01218617083b2909b148c29f47498d1e1d22424c31507ad211e11983569087191c320483d8c861c2a411c3e10825200e32186408fff1a941a547f78c3e129a3efc61f06e51f0e32486408f1b0e0c320478b81e605da3c4c6ef064a3e2a3c3c1eb07a11dfe31f863d0bc51df6325832107ad1dde298852f00651dd631487719f220eea3b7c2fb05451db619683808ecb0824147476380f601e43ae47618c4a1d6e3be875a8ebf0c541e7475d8a4a168a3abc07d01be031a3aac63f088d1d461bd83a48e9b3b6c38a43fd87fa008c03347478076107c1fe802300c913fe27f84d88e8b06d407b8176889b16bc2264743816602c42e7474181f605da39fc0f3035a062c0bb473d819e00fc045473b89b23c2239cc67100cd1cd60df850a8ad302640ca4567805e03d418d85670ad21812399c5370c090f2661082b507911cc61f186048d5301e416986a88e4f0e2c1ab43c987960f24320471f894204ea38ec5fb0c611c6e19d83568e33109c039471788ae13b2368c03708461b4403247138dfa0ee2388c31516551c2e2d386408e1306fc382470787b60fea382c2ef0e791bee196837c8df30d2c36e86ff07710ae605880af075d0ade15c82b70c811bd601682408dcb083412046d98cb6019a36bc2ef0ba10afe078813685770afc31f82ba8d3b0b243af82888bef1a742fb40638cb6018a21cc0790532080421c46d3834a13b2368c6731db60222367c13906ef187c1b8436f86de17f41bb46cb9ed60ff20c6c0550319003603d800c88730b2421c415580ea0552053c075014d1b1602a8ed28d87015c79b428780f20a1a360c0d51e951af622b87de8d73066c73d46b780ea340235ac2d113f1019e028806680c70144031406580a20192124c0550491022e03a808a851301e4144416d80ee05b21fec05707f9021e03a808687f7015c1fd440380ae100a200c057080105be03b816e849f0154127412580a6049221ac07b0869022603a8088811b01d404646b18f161b2a32bc7770cad13b63c384ec8ca31e1c32846ad8f0e1c72353c7070e091a9638386e48d471d1c3a2469d8e8e1ce234cc76d0eb91a5e3b687548d2b1db43a646598f1a1962348c78d0ead1a3e3c6875089171bec245468d8df61d92345c6fb0e85))) (q (q (ReplayFast.packedGroup 6 0x13bc050848ea0430fd45dd4dff85320ee2625cdff1896375a80fcc7b0bcd40765218a81150a26dc29482810b45406e1c98a32a0330b7414844a5836a04e2050cef501420a6c2524d01807e340280bc209052540560da80f7026d404e0db83aca0230b9c14a4a83950626d227bcef509ed3a3e74780a2a01f0dd41b881bb02713f5e0578fd69f0f3e1c26e500d85de174a801d00314412bbe59c839315dd402e21f84468d9f1b3c1b74cbd997a34b2804c17309b5401e30e8ffd0c0940161c98b32950729041408a82a00730241408b3881ff03fc0195001867a0cfc0194ffd86823ff27f7c05d017a3fba7ffca0713fa13ac4fb4ffd868600ca35ccdf11a82385c6ca86b91b8d04be30f812e9ff70e4c4614ff991c213ac46f47f7826a1fda7fbc6191fe13fd607a86049fe702cc06181f89fe30d0c1b84a91865a0cac5484fef80b602ec1d7836e9fdb18245da4f2f84423cba7f5cb3b153e048c4624fe9955223340918b509fcf18345764fe384fe3f8a7f2c5b3142d3f8e21785a29fc3086c1394fdf8a4a167a235c46b18e93f7613d8c0f04e935ae6b585f319893f6e7e483569a3316cc68c44818d9212027ecc1e30e553f5e059850c9fab182c5d74fd38c960c4c1eb4fd18c36181466ec53319b93f3e2d384469f3714d47cd4fcd9e7600ca662ccc50a7d1ba62d386e89e1f192c787451585f639e428a83bc9f970c941a74fc9845608e40194fc78c3a096c29984070ae53f162d3844e9f871b2423e4fbf8d5a19f2662c69519893eee14c8fb49d073a0c3154c3f81b6175c1678c3e9977183465d4e839d06309a7c8c3bb1f2239fa63ac08318e93e867d08be89f6308847d84fb785f63e4a642c04119093ed629285a08bbb08843ff4011802217724adcec112b60d3234fc6dd0d3d141623485049f671a2c00b4fb186561d3a7d5c73106353ea6059850a8e0719a43814fa7885e111a7d1c2fb0bb51d9e2c78c528d1f1a3c3b34fa18b662f827cfc63b07ad3e6e12a85728d8f080432b86c71f2d3e562d285489f27075c1de4f8d8b1a3e2611e85489f0f11a4285479399661e4a7c2c60d0c122b9a7c1c13906dd3e06298822d0a8d3dee29485b30b413de6306860b144d3dde53684eb14d1308e05580b503f2308a7b8c0b30a093db623c8e789ed30bec1dc4f67847a15127b1c60b0c1a2ae27b0c3e700653b9e2d28ee69e63014c7984f5f8c3a096c296857f0add3d762fa834c9eb315cc2b7846f08213d5e2d5857c9eab16ac6634f538b0e18c27a8c58718a93d3e595842c8df30bec11086f88e6f1cdc1a74bc18092026a4bdcbc109ca25ea5e0cbc109c626127a6cebb138d3d2e75d8ad89e8f139449f499b89ca266a7a2c31104e53d0e4ce8f4189ca2f9279fc4e512593cf608384c89e77187429a8604978f2f1c2708bdc97870124535c0e1013525f64be8bc309c626224bec4e109ca25f204ac095089d2486490892309c629aa490c4e109ca2482563cacd09c22b1a4afc95f09c2258279ccb6509ca25aa79bc531045a150a2bcc5a50a5a15e42a04f358c3618121bcc61d04b60de2797cc2f069d29d653a84e512553cb648d84e514913cae23585e68dd3192c37446678cce189a5fecbfd18c125ee270897a99770cac65d4f29939a27dc091888c9e4b037c04d4f2384fe1d7278ec61906e13c661fa8f190c513c6e34787789e331e0434b85509d0b148c3048e849e2f0cac308865886470c8c2f64e418b6239042f44f0f86420f3a616cc2d069d3c367d485ec9e1716342f64f059f7e17b2781c61d06e93bfe06081f09dbf3b7c73e4ec58c863b1277ec321197d225e0e881cd112d3b1630c8ec49df716c42f44ef784423bc6195834a9ddb0bcc15e4eeb87ca14da773c58d0a813b8e23585d29dc308dc15e4edf86563cea76bc2ef0bd13b567c5834d06562a4a769c1d1039a238a75fc61b0aed345e1c28d169d5f18ac3bd86dd1f160d341958a969d5715d43144ea5820200ca39bc7370c553a8e18c85e6919323244b14ea183a221ea421c38510853a5e07981169d270e4c5df4e87996620da419ccb31065203e659880e9cf70aac15382729ceb12f408b4e61818a3422721c1b7075d390617983bc9c573e8c31446918d221d9a6d1c3e51a1134863248d208ec318243b08c5a9ad73cec3154d6988d6173a692c58f1a1d331e2bd8cc69a47048c6cc4d21863217a22bac5750ef5347e4ad83bc80d3036c0344d1d8c92147a68dc46b197d34661fa85509a2f0c541624d158afe150a689c1ad018d344665987ce9a1f08dc2a448c9839e2322686ccb30f51342e2c485709a0f075c4364317862e0b12682c60d14651b6606a86d88d53068c3544c8587ba3212184c0db06111d4616987508acf11bc2b3470580fa1c12681c03d1ef5332e02a8cca9a03033c0444c1b8366306a67fc5a70bd91b4606786d0850f0b4c14346bd81b21af263fc45318fd33f60dc8cd2829b06bc0a64c418376310235bc0cb0d6d33ee173828c98a30e246284cf980960902003c54f000d33de2cb842c8edb01dc03c876c99eb180c2b946c38bba2f343154007800e1b0a284c471037e1422675ce431c9e16747024ce78c1e182c601466f884219ba672cb970b662e62382c05901ba1c12670c1ff05ae092266fc1b90f15337629a8032997f192c2f44c7f87ba10d2329c55d18fd) (ReplayFast.packedGroup 6 0xa6410080670ce219e47be8f3305123e5c3c48301072e16d4276478985921e22889c42121ed44461678f7e8517067c145510f80761b62886c02100e5442e20e8706a2131244200510781aa304a09fc1bb027d441639884129837126460d40698bae01a2881c0f90c090a2e22b828aa203175c18250ff80b2039406350fd833a0b3427650fb80f20b4c7bf50f9837a04e287bc0d500cd1e2614c83048d3b175c34e455b8f12414a2abc55b0aad2f264c884e3179143d62d4831921a543ce5ba8b2d07262b9a878cadf16e20e4c59350ef893e1812876c9e721d727341c989d88d3b036c34e4ffb91663fec4694d87840e09f26aec5230aa935666ac829d053235726accd590536361a874cffd0fbd32de65b8d38a1cf28a44e0822115993546210841d1aa1439612d827aa1c708ec68a4c378b5630da870c5ab0ded437e73e8eb91ced19b603e80810cd9211603e807f21151ebe42284e30f5d0c2e31980b90615008e01b8023213143766df81431b19419e2d29066900f0a0440350db8c06151267ac5fd19e94366325878ca1af02dc05a83ae96af349478f45738c3a15ca3afc3850ebd15ce12d85730c060dc2587c031005e0d12401c5a910052536017817789ba05dc26c494b929a2c3c272894a929b138c270894c92ff25fc2728bc492bf257c27284e316ad113621f844ca1ab10f427d84d8846314c41188c8aa1a70e2411982bca1a30cc41a650cf885e3f7a866c0e3181d432e1218272840b07fc102834aa19317cc1a5448b8b2e0c6467f40178916005a863c2cb0251431612e8272a07f035481f4ff99ff223b2861c281070143066f98d9706ba389a776c3931cee0ee413f8eeca17f149485b8626a17b0bcc82350bb893215aa85ccff5006542de3bd90490ef142d626e8cdf09b142ce1108d6aa16315fc2968b94a15f038c0f94f3788e23cda856c6190c6142ae01b8c129a5301446944d2f81a634ba854c32f069934be06b80db1a5d34a602980571a51429e28981dc8153014406982c90151429631f8194a14718cc32050a1a0fe3ed265ac4591969427e35d8edb019942762d58548a13703cc26d506f887e0f9a6d5c07900ee36aa7cdc61b1f3641bc019400788c6001a84cc0cb00cd425e0ce80d9188d4256174829490b3096c13a45f58bea1252365c4630d951f4642c87c504421f42849c38307ad424617785cea11f00b408b508d9fea045a845c3870329422610b828ea10f1a2423e4ee99dd20c02031c06303bd421601b806486ff0ccc1bf508393663e2c4ea4177837205da840c1bd0279358603c80771ac141fe1008299074541f603c82c905323bba710cdeb06ba388233fc67f0d0d260e4c1887903ae25922a1c52d0af6150a252c0f7094941ee09e813b015e0074039507988ce0f8418d5077a0ee2d9c46981cf12d941de83b898b039a23b283bc1d703a2220268ac52d1a293366029805506c5332e6658cd8a0eb010c139507381e204ea64bc0d3192e019a838c1e7070e1df223fc45308fd1c7611d907106ae18fc31e871d0a8541c62fe86030c6218ec2a1506f8a6610342b94d799cb638746bc82a905363822836c3a9049941ae1c1871aa0d308ec38d43cd8642192c1e650678642192c78550658abe09d2831c0db08ae3bba823c5250d2a1a64823853ea0c3153c71d505f835a05da65ac0db1969304e0288c1287bf116c1ef83faa0bb0f1c1e086409fc30bcc7f0505b81a6019a82cc60b1d990e561ca83b89a17017c02e8d0aa0af139442a4837996620da40ac4ab102941461c9905298d70ccc6354247848e154a64ac50b1083365464a8d409013118c0ff86ca8fab1f5482888091081415673a84c8a0a70cb41bf47ab89ca1eaa404ce7f0ef61b747c588088ca313943d0447b88f61942330c0d103b219840324e65883e3992828ccb310ce20de25d8836979b176c5e68626a09f017402d904d8c0617ec1ba504b865a1962824c6dd065a3d7432c4d3b9a66153c69d473980762c42328c0390ca21ce2588cb1100cd0d7e199839306bd411e7da821b04fe0af2822c61d191d410e10b829482ff07fc0bf8ce086130b3c184475183461d42188c5830621410604c844c9f8f0e0c3be4f6b8b123f1a692c5970dd1340e2d68d24991716ac2a34705837e1c12066c0cd1a05321e078814c8237014c08d45c380f6170a201c19919150636141818c849f153c2018f6b049d1b2e2a786cb190d40fe211803b00c9347e68f8f8aa07b0c64119827ca077011403948478712211a81cc3891d01409e1c486409ecf0e347404f3785c63052782cf050bc530de2968c36991b1874646852d1f8e3d9c7fe4f0d8182030c2e74eb382263aca771c5a50c923c342f185791dc6111a759cf8d0b4a163479b8eb3206215242a0821b0c0617ec08086f70066016c05d80bd075e0dcc81350379046111a81ac63d0bd931160998374861701fc04180b5061631122e3cbb717ca13ac5e9412d825a0dd2188c3110b8e179a759c58d0b4a192c7598540a067187412d8f58a06314bc2a04f8d8b4a3e32817c6030bf60dca816cf130ce540ae0df83ae89ff136426e84ff0372031a814c61d0ae5409e688883319663b7c3f04fed820e308a577caef1701339e6738feca04b31ec2f4502386762a72150c281054113e627c84da98db37846ba829d1c09123e63685a08143)) (q (ReplayFast.packedGroup 6 0x1b24045416f83461d441bd86f31e2605ba6c0c4590bae120a6bec58f21591a7630485b31d9e1d6c7428bcd0f0241fc33480db0bb1080e101869c997332e40cc81a11b0132e665c8d7c8e9b06a4831473d9e221d3439e46d380ee1b4a8c6c1b70e81032e0658006987f30fc4ac50b989d62e22614cc290c491d6e767875b1ef527a602c804521711a7e4f48887137a1a7c4d5406988b201a28c4c741222e02ec4a6900087bf01e41648f7e8607116c18183dea25b17f4301856e8bef121427585f69e170e344d14eb9863218f478547bb8f7612a475c47bb8f7646348c4918f09ca3b34271912ca31f12a41c6898b09521eec1c684e112fd2ef64c084e31779324e1de8e2b0dfe17c4649518d89521eec1c683891241462e68a8926a3131eec1c684a91295461618c8f0aa03701f415d4ed7875e0b8476b4a91952224b279dc027022d388e58b84e312b1337e271894298bf08a411a8032987f388c4b64a9189c629b23ddc4a90f751ef627289308f770e241c684ad0f76187c58d86070f7a29dc5488eca8f7b0e241c684ad0f76181c3de8b1a92b7406c52147bd9e7e139476689588f77317c26d84e909ba12b41c2838d07120a5c58d84af0f76337c27283fd16391eee83b842f131624b44ac87bb0f7a25b4440899d065a3e2c68f8ecd12b61b8437185ef072e1a64351859f187e145a66fc4e514ed317e1c68cdf18bd3ae61c684ad1635317e2558c5e9637268c2728bea92af2c6c272895698bf3ae431c838d0e8a317c79d84d9094e0f8402f8c25213618fc0199051812e113a75cc38d070a057c256918523122fac58e8b6715aa414475c8e7ca31313944d184e512861834314877b0dda2564828896ca30f0e4c1bf518587120e348c1cf3f14ed388e1c989429c1f388c70785d71c51460604b8116a2ff099c7d282ba9b6b0b5c1698de2997b37046e18d2d1b6a371465e83db00823282750c63f130b010c22748e99d422d844c281cd11cd21f647488cf03a221f27cac58d046e3e5224ec49d0e8a136a8bec5fd0c02410a09fc0f9027d45ee30185fd0c02085c7d290950add445e07d817c999312bc25e856b082202cc664510b8c1a2b12884c0fd021600ca664c10b020e11246648446a1b708ec86d4af985962be2785c5a51e1535762309108929b10fc4a64ca98c123572054c0790151116e22d8ca89a1f16bc6874f1188aa442a60dc5af222d15b630d856c8e33056c38c446d88da306a050cf11014142160659084a13300dc84c4ce78c46339a6b0c0751ac11c762c7871c987f116461f51798c163c62127c2d9049d3cee1a08f3a9a37169c68d4fd98ad6112a6c3cd8704f506e626b81b89d87013476146c188ba144c63f8fd90d8145de1df83c50c810ba61748764802b005471b51758bf6180c2ff913ca2e704440808cdc9d433a840e781d712cd3a8675088cca2e30bdc2dd85daa2df16a47454ea58726458a652c5ab2062329429881111d4945b6091912ea2d70e1c18f81e907ad45a610490948b0b161462a5167870e192c8515165870e0f4288fc1b3223d200e1c68802a2c70ccc3504f898b223e228b0c52d1915457e20e90dc9a1f1644687515d8b22427242fc38710bd456e12d836ea2b3048408e865ca2af06dc78450dd8a461542770c5ad070a0c5477050b78c1242dc767500984421d3a70dcbd502ca2682703ce071aee0a6c70d4d999806302c2d98c089a6f437469b4d5b9b9636640a18d449ab31404804478d8c9a1e32042c0851ab2356a8aac0e703f1454e58787308d3f048c34f4c2d985a21328a8c58f193d453e6db8d89028634ca8a5c2eb04b9452619987728cff00fc1f6867f01114326110874b0dba432429f414980a601440a44ddb9f2e15ba189c3130c96376a827c2110689403618f83d69fa70bbc0df914922a20e1c806914b00fe11c47e987429ec304447b0500da29e40342c48e86a01b017c02e81bf05de11c41d9904f205240328a8c2ef2055453e238900ca29b066c0ed514b837e0bbc384807f2293422c1d74f659ada14dc75a801f022d141e2c885069b17191c1c183d09b0b18247b24085810a35646c2829f1b15451e042829b1895451639884109dff02c477f51438b0e42b28a0c39316912e7e22e8b9e9943444c22a8ca0a27f02ac05a81f6a0470a047bd4fcd8676408c7e6423f8eee08fc888469f828a1a7c75d513d8e62105289dc4e114d944e669a8e150846384289bc5a70f8544d61c981cd177d3e262a08f890eed436e76c859121b544ce026906aa26307343b8512f8c56051433587828adb14cc206856c825f0cec097512da2522f12895ce271c0a0dec6d951298c1612a45d14f49871208cc38d4dd987060cec8358f49079d35be31f844e9adb00bc01081169acb37646b78d65053235b2893c63b0c7e0f3a892c4eb1771448e27084e3131514160d690ae837306e4282512183720eb288fce9f0a154476133824c8f0f19341c387869de706d4779511b84ce0f3a88cc49908da1cd288bc633204d44562d985d8869317cc2908349191544462d68546a1ef18ec2234f978c0617ec1b84d158b5a08dc68a4f7d88ae06ac2764e0181ae44426edc38707a51c6602287189bb33764700829d1bb5376614f829b1bb11c5e06c871689eb144c27a47898a96100233cc72d08f90c0601d842321ed0a2603c80510072) (ReplayFast.packedGroup 6 0x7bc18f824c825b29f47668b268213187412d812d02121e3a170c61d05c20b8c6ed412d868604b25c6c10100652cfe319804d0dc92cf6078837495f717048354af183de40323b5c1b10ed607ca557c3831e1d25be1c6856886ff2e740bbc17716022adc199860d1d9629720bbc11316020dfc5c8897112de1394271877b171e2e2c3ac864d183627b45cc82810eba040c217817694af12a45c4437f928e2adc3068113160218943bd86ed06fe25c45a48185177d276e18a90751a2d25be313860d156d251e4848a9f12124504578490996020e4c55b4217842e0a4a46ac4e514ad221e29190b690cf139446a485585023ed2389c7131d4920fe081883e90870734666483f8f26181241bc93309ca2aba419c94709ca2bea418c42f105b0a043ae47b18f622e3202ece3b1aea392c7238d9700ba38c2414c0b3018607c2404c32d0bb91fee59f84e116791fd67ae8cba8d230a042d98f7b0d223e8a3f9cccd0e033f2c38046fd8726075c37e91628fc73a0c542411f871a047a3f0c59b0f9f09e413a87c181ca01ca3dbc27521fe09e2005c31f00151ec6272896e8033006468947ad80323b0a3d5c01918bd1ea600c91088f4300648b9479d803232923cdc0191ec108fe00c823e8f27006466e479180323f423c7c0191f990c4e00c83128eef006487447578032401a39dc0190eed002e00c800a8e7300647cd470980323cda381c0191f1113fe00c84fe8d3f0064800469380323ff22e0c0191f91153e00c8c1489bf00643ab44c780321c22063c019018d00ce00c803288071cec26f43b187720e7613f82f318b10d6e2d88fde850f0ccc8c3839306c2100c1dd80ed030a05b40fe84e683f316c486741f78b5e210a08fc5af01320b0a082c669217a176a07fc61b0991032e3b48fa2817f276c443869f039a242205ec0191fb502ee66687031f4502b62d5844e80bf00f414e8201010e1704143405d89221cf202dc019021e03fa02cc0f10271013e8818138803320dc00c40258a52346200cc0250032044c1d840258032044c012883319661fd43e7402583f21e74659810503ee00644198315004a1f04027917702261f3c2d590b31059013e419801900ba016c1b787e10c1a013c6c68de706b6044c7658d10809f20cc02d805d06de1f84306810503ee0c8441882f300be01640278d911b12349c6c982d701aa001c5e6404f83f2215402d805d06de1f84264848d0f1e04140fb83211062017c02c804f1c42047c1ae8d331bde035423b8693073a1fea00cc019095221542558cb6803337fc0fb8105064202fc05e80bb20d6411413685d11c9e02ec0fb805d00b60dbc082906b04da0f0c00c80ad020a07dc18a809b03f21e7402c84c7196632446ba80cb1a85131e02e805b00b2453a065c2d9019502ee0fc801903ee02b408283150136017c02d8059196602ec3cd883f0fe6048c6c88d271abe00dc84c86730cbe363c19bc3db07d902ee3f18cb30c521e043bc87830cd21b9c33580bb0fc235543d040bb83f202ec3c88d550f250cd61ed8808817732cc0fb838301760cdc19a84b50f510cde65981c3028a048c25a8828866b07dc3268cb3009e32441e884b507221e3c41484c70d42048c1ed8337066a05140a381cb0e7102ee0fc80ad0176017402d805910aa07cc64a914f1922139408281f706420bcc3db85db0b62153c68587b089670f0c1b741f9821a354a082c105096a3a1a082c8551bfe219c74381f700be017402c842d03f2041425990db0b1209cc3d5821b020a182c312877b0e9613943d6884d0f6107e60fb8dff070602ec056801903f2044c0f9809b18ba0f5a72fc32d1b0937fe1d88e869a1b086c2604c95821a132242fc64d10bd323e2d390d883f307dc02e8059062a07e2415c5b31f45203e78a867120b5134607684d08fab00dc36c44d1899605b200bc0ef09a2005a3d3c3931bfe39da3bac6090b662f32328c2f309830e3404c85af058907e6119827283ef07dc0fc879c83ef12f40fb41f983f207dc1d8c4ab0fa907e60a081f7017602b41d884b503f10ec60fb83b10f4e02fc05d805b00b2324425584b5022621540eb8d83098220fc2488c948983016c42a81d71b06016402e914f105619441b78c8f0722181c3ba41f787621e9c02e805b00b232cc41981f70982044c0868d0d0f2607348a78d83101e1f84415c35d177d13063d38d11076220cc65987f510aa397c415880f09821f8272fc107196f139468647f5996612a441490590ff507de1d8883319661e9c05d80ad038607dc0fc81f10fea1f8408984c11a21203e02e805b06de0e443b841f7876212e425780bb015a07da3fac05b00ba0dbc1c88cb309523e4441444c780b6016465b44c18c1a18a43bd86dd00ba0164195834b1fc238aa0fbcf3d03ed0ec67f78e870b321e9c05e80bb015a017402d80590762203c26088550fea131c3ce81f903ae453c69b835d1b05203e05e80bb076232cc40787e0902b16a4813480f80ba016c86047a7901e1e9c40a848d02261f523d3c7a7101e355625a90569aa712bc3ea47e38c1618343f1466f8cde35547328e6a9aa3366472f42e785ce45f2337c66f1aa2354a7bbc1d31c56034c0a54f318b6a11d42ec4ecf9f4a0af2689c07f1a251d467bb8a768de701dc79846c99b8e35cc0c18db08803118c20044538c16442a045c45308fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x306c2238cff0b6210bc17984d31fb61c9a269c3bd09a60ee212ac1671862160c089850112be25342d385831f9e113c188843d02061e3c77282550f6d14060fa83ab1c4e3724269c5011ff50bfe80c827482cf043417f879909a631241c181671fce18943bd86ed0206044c4d084e30f721fc456447b98f7223f23f8c94d0f4a02f23dcca1f17722cdc603916d06660a040c283808f33059c2548be909ca044c4d0465d89121972350c1cd22da2ee2269c167141a044c7f386270ef61bb448884d309c61a8429a8c07129a30343d2821b1fce189c3bd86ed1222138c35084d30eb22534603878f216a09542178f2304311a865e88b5915922c5478a89fa8beb2b242708ad289a71e6440e87b90fe244d44024167821a0bfc0b344cf881a15da17fc33b0c3a096c1b8837503760bfc02c43618c6630943c842ff8676187412d82a386ea044c254849d12f1089e47a8b71226226420c3c33b0c3a096c1ba8133153a17020b3c10d044e059c2a58187099d092e32e84890929061e311837f08a60bfc624818715d62b7c606821b02263a9c4a187a5129a138c56541878c9a0e0c31287790dce061c59988fb176e0ccc35083910f0e0f3c1e8899d061e039c0f284e3018e43545e94187870618943c086690ef61d6437686b11e62061c5fe8c0d0a4a0fac1f4821b02263a9c08a83290d3e1dcc4a68e2313fa08743b182810eba0e04269843501de212c12541878c9a2ebc47a8a11164e048c199828106c20e041c88787079e2644179818705450bfe22986250f0a1a9c39382ff1166273455682fb077233340898501839a30fa17fc6250f0a1a9c3bc86e70ef61d642fa82ff17fa3034292876307d6044c28088d310422bdc0948b548a033c546668959039a230a267c1670c46089c26442ff96f61e1435387790dce133c2fa42278952044c62481670c460dfc30d82ff12f218cc1138603067a140421f878e92f3448c4bf42278c36089a41fcd1313210bfe2a582ff0a6a18cc79a894d0f490bfe4af82ff0fd20bec361847915a914d629985350f1d1ede2e087b68d8b1384272897886bf139448742ff8c1a18943c286a70ef21b9c3c086690ef61bb44a5897b21be3a4c1c9918706be3cc403c8283050a0ee40cc82ff0d8904a61999149091204a23f4c90309ca27023d2c33d0f1d1c3e7a38ad08ccb45640a345f593ce27644468ea513ed133e17d9005077105f609185f50d41059e08984b502ce312425583830b120454081817d129a401a0bec17d0a0636cc72584cf12fd089e7538239107d059e25e84b502ce187419d825b06e20dd425581bb020604e20b3c589044e30944a6811502061e3c34f85c10f26059a113c4ab0c561e0c33587790dce1dec3ac86ed0e9616241a3895f12f6252c5d29057158e309c10d8103022a19943c98227067a059e12a82192032059c13b84270ae119963d284e50fd1089e020841b0f2600cc1ec840707ce0fb4217870f0eba19941408285044d415e78a918707263a4c0c2890b22c621aa5d2c97b18c22b1c5d2852b11c5407e2d7901e9cff12ac55d8e7f0ef61b7476a4d1389ca2f7a5d2cd131749238e47184e510ed14ae091852b1302258c0eb81448a5713945ae8ed302890b5e4a784e5163104a637381230d420d8c0ff82d702521aec32a852b090e1962822c533080e41ba81ac3332185409e31d863d0579407e1c18233062a211c8bd82bc92ab2b4c2728940922325044cc891112d233044aa50078d3e02f2800c4ab0b0340045378acd1ec61602800c4e5124a31cc49d4ffd86562a627f7d0f1187e3fec7ef8147029607347f44fe189ca23b2352cfe10d4a1e14314860d0c122b5a7f0cf271de22a4a7e4c2750abe0af2767cecf04ed273e58389cf1dee2a3251bca85148e28dc4d68cc1144d3d3e3048fc89e6f040439d49fd922a138c4fe4d5f8b4e12ac7e7844f20f23d3a393cf3715bd17960258d5e840f0c8413e827b040e0bb417585e4821f06dc3c5405b821e08ac02d44a7837e129a087c727021e1a7a7e6cfcd14653c3e190864b1e1e0f5c0d8831107650c4e05880af016607a41d983129fb73f7c5bd48a9839a22a27e8c04d00653f364e6822115bd3f2e87a8233063241927e4c60b0c1a2af27d4c5a722cd2b3e49e84e5159d3e6e759837e947f2a1451f89b29c3731cc8418a85147f293c78a8a3e941b2fc456d8a0d16463c545b64c699c362cda40ac81521ea31a40514f91808609da280c4d909ba32cc28087409f1313945ae4f7b927613945664f619e1a0eca79bcb7117ea28445938f158502437a761cc7315bd3aae13083749d0f03c487c4e838a5e2e5273bcf97009d3996059832694e7139453948e589ca2392715d09d04363aaa381c1010e05388625c8f3c9bff19347444ddb885a363e83c8446847b02cc04d422d847a08b40194d8d8a5e14c43c74d559aaa10b26afc09b0562407a6aad0790891260e4c181cd03a223926a9ceb51fe9319e60d85a718ce111a68cc1cd1c55319e2d88c669a2713944b94d11990e0dba685cf65211933760f083d08bcb192c89385e4997701641ba4cb7815e3ea2659c6330c09329631f903499231eec161478f822a1e3a62fcd93028634fa62cc4a119e9306e32485a70bc530563248cfe8a1b143428f4bcd89ca26425dfcb5d09ca258a0bec0f302f91e3e081803285c7) (ReplayFast.packedGroup 6 0x2af410f81cd1d6244c41de8145059a279a588c6250f021a5c3bd86dd0e962b6c6138c6104362c4458a8b4d07ea32a471d8243082a00843e74b4d8a76299258ac53b14fd2c46312877b0e9631843c086690d2e2a743508a8095b731cc54247f587ea38ea29dcedf0a761fd2464cadb15ae2b640128aba8e4f188c39384c88fbb1f7476988c916b92bde5b6802516992b4e7a786250f021a5c5d78bf9004a2fba393c17701d6188c2cd82330712045404985af00e61c9a54ec5b322be4452170c2df05c127f632485e893f7036c6c044f588ae13d23cec0d90f3927ce323875e827f0d9c09f49e780a645624e0c2971af105fe02a817e934f0144588428985920a22034c2cf00d126062108ca090970bcc8a340d781ae43f238bc19f0e2d13d60cf84f4800f0b64003479d833e429a29ec589191908fe870879c8253314411f40258c1e0092075c53d1eae059c075853d0b1204a44bf862b0ef21dec42589811cfe26868598525137e26e430590489303248c73f484b81d614f42c48129096a106c55488af157e212c568497f896a106c5128a27111e28a4425c1d709c2372431587830cd606040c8818b225e052c6ba8db3023a048484c902d02d904a629e8f570a7a059c315877b0dda1e04075812918e61624542884b146e0eac7138ffb024625ee8398d9690970e348398d970f9a22640918a608f9b0c642d490470b62179a094cc730251149e31587790dce42cc29389e28253059c542860d0a7a12d431587850d4e1de4373877b0eb21bb43a580eb0a96212c2928c61184e1d8c4bd8041146e28fc44887cd112604a451a489191063a944d38fb71471220e4418cc1112125ee54289238c56228e3bd87590e96199629285cb984e086c44b453d81d6188c29e84c90cca188c2c18cf11d6618ac3bd874b02ce228c2e586231d662b7a2e5c5cb115342cc1fe89b89147160c67885cb150a28ac7e68c268ccb31cc29e8623099218ac07581670b0633c42e587790dce1dec3768a371486227c7528a528a7b42c4332853d01d631cc56f862b0ef61b741a685f30e6e086c1fe8c730eb242cc4dc8897823e3f8c820466582ce294c311837f0a7a18ac3bd874b10961994613484b82ce29f2332c53d02ce18ac3c286a70f0619ac3c086690ef61d64376874b18c21d8c1f48041109628dc44b8a2f0f9226944478f311f4639e410e8eb10b6e108c33248978c561dec36e8e1b112e224478a8882912f1e0c33587790dce1e043348ea50246269c0a3886f884639e2425ccab01d514f60b388208a4f222c4e389f31d4a274a1f4c3e90a4e14f23eec96310ee075c4c040eb82ce03ac2c484b503ea37247ab88e90ac61f6e80086a10f7f1edc4518931039e2a8a3dbc7b709ca22a23dbc93903ae21ba2b1cf2d0ab3225c683892281d7188c26490b10ab203ac2c187b70c561dec3ac8c730ac62aec3058ecb0be6319a3dbc1670ab23de4312877b0eb203ac2c18a7d0ac7149463340eb8ab203ac311837f02ce18ac3c286a70ac631cc1868adb138622ac552884312750c3631587850d4e1e04334877b0eb21d2c8598c2718c21d8c10f89c91376221448187bf137e089418646a18c561dec36e85250fe9158e31587850d4e158c2f6ca25145e26944478843122d158e31587850d4e24b4529889f0d42073466689b68ab3059c54280eb0c561dec36e90b11e9a42cc7a540eb8c46132407585a90b060c6432485ec81d7059c4108d150c460dfc315877b0f021e143a586dd0cd21a9c075873718e60ff476a90a9125e2a3454c8a8b11421f6c3ee822518c20c367988eb1039a44c41f48c93225e0b348ac40eb82ce208468a8f790c5629f4606821b0b5e03ac31c8ea1089e025c159811704fa09cc2ac85631fe903ae2d78d150c460dfc3bd874b02ce208463083e90082086c3ac854b1096113c04b8043022e0c34393802d01d60a5415e844704ce10bc2b587b71fbe005410082d5199610746f7484b8b5e428c28c8c5d21364602410ceaf15092076039830c900b38c471d841d1c8d156613e855904e51e665428c73155222bc68c893e862f045418a879882cf04340b3430d84b20c3413940938b5e024c18b43118b5e41420e0ce5b1a9e107c72b416782ce08cc188858903820c543cc8049008a45fc13944cf8c36180c267869e8f730b143dc82c28fe3047c26087b9861a0a520e0c1670622188c3dc81c08f3308cc1f88fa50f311ee62d785830712211c3008641087712a432741c182ce040c7a4813b0622162431185831e920eac2d7866d0712211c08981150c021e948c48641129a193c62e80930a3a146422381c1087631d412c830d0f311ede5e4875d133a138c5e94799908e08cc139804300e6313c058917c8623059c11983111e923454311837f0b5e19b4423811522f61a7c3e783f104ca1c9c264840d0cdd1c9e25484470ad619ba280cecf00860b12188c167203e059c7a482330956345431183ab08a6044c25a81f50622193c87a83191f9e3e9413b85e7085e01842d886250ef61e0c3ac866b1fde41dc6e64311a072180442342558b5e0e2432790a312f1059e0b3857f186d059e0b3858304aa0c441908fc716ae4392188c25502ce0cec30e825b06e20dd40dd8311075d0956086816704aa0e0c787425584aa059c25481130b06114c31287850d4e1dec3ac86490b4e)) (q (ReplayFast.packedGroup 6 0x296a1ccc18503f20bc408e80eb1e9e2b6c27986250f021a5c1cc85b90a52139c2e1c89d004a22522dccc7311350e6631287850d4e1e0434b877b0dba3aec0e68399099a33348b68a64899b26b401289b2873329fc66689b0830b04740c2818998e6294a0c2c2f1023a06145c880bf216629720c2c623099207e4178811d01d63d3c312877b0dba2b6c3c286a70f0619ac3ac874b073206142d38189113e1a8447a41898a5218943c286a70f0619ac3c08697039a44c41de82f3123e0d740a241858c46166c2668189030a35d46d980491d2d13366e48829082e20121ccc3990baa133444d86a111dd133675d89b114f21334613439998e626c453f8843113507e608e81f918e6246a0fcc623099203ac7a78625023a26741cc852903f2139c48e41f983f203ac7a78625023a267417883990a521e0435284e7125213ce2c68ee289cf1dec36e87791eba3c5a1cccc73124d07e60758f4f0c4a1de408e899d0dce21b208ec11d02ff08ec0a4cc8b21c2363208ec623023a132209ec13b027a00b4060828e823b0bc4075814915d604740bf8a9f154e0e64550417f9e9e1894575817f0f0a1a9c3bd875909ce05dc294864903f222ac55d85a7039a39048bc41f983f222147e78831114107e632481cd077a0bcc2d38fcf03f217a2273c8ad21e644c20bfcf4f0c4a1dec3ac89031276169c4978831088d04767a786250f0219a434b877b0e96188c2cd8177119231841ad811d154e2a74555411d9e9e18943c086970cd21dec3a58c6107d60fa43ac8763184e1e1435384e3092e2a7456088b115920fd489890d51952105c839817f023a367a24bc9c5115a210c571435b928224d4012893c82930bc407585b90cba05245b88f4f0c4a1dec3ac81150b4e3f147e7809b085e03841ad89fc87333f147e783f5008615ac00a414982ee3d3c312877b092e1bb40a483990737222466088ba873344d459341499e9e18943bd87790dce1e0c33587850d4e125c27387590dda1d2c61383e909c6415c0a488b7116a43547e283f5082e010c00a41498ec6073489883bd02920e6c1cc87a721d9139e37684e71412330458f44e78baa1d64376874b184e415c4e888bd099b073489883bd02920e6c1cc82f905321d742e18fb4892f25b47a786250ef61a740bb86250ef61bb424b886b198221c224bc6250ef23adc373877b0a52143c376905712920fd4091917902fa125c24a85bd0736133427981fb09cd1a76376890d1982254232ec50f1e9e18943c086690d2e1dec3a581770cba1a745ba8af718c21ecc54e88ce8f6714a431287791d6e1b9c3c086690d2e1dec3ac874b184e31843b183e907d62a7440d8b5313ca138c1fa81231e3208740be8497092a16f40d584f309123eca34ec1771e9e18943bc86e70f0219a43bd86ed20ae1a743d987b5111220ac47947b58c4a1e0433486970ef61d2c6308a9d11f91ece7a786250ef6138c0bb87850d4e1e0c33587810cd21a5c3ac874b039a44c41de814907360e643d98bf90f0a1a9c3c08697004a33344f747b3984e31843b183e9153a27543d3c2f905321d747da845f024d1a767a786250ef21b9c3bd86ed20ae1e1435387830cd61e04334874b117a073434e8a09199a2fb234ecc6122da052c4f8886f176119767a786250ef61d6432e890712c625944b490230d3919767a786250f02265c32e86a58cd21a5c2d980251f46242a32ec6250ef61bb448845b985e203ac7a786250ef23adc2dc865d168a2d445b98fe907ea125c2748fc51842347232ecf4f0c4a19743c286a70ef61bb435288f7111623c474287a7117d1a9689a81cd22da2c2232ec7790dce259c43d89751d4a254a2dcc2f101d63d3c31287850d4e05dc2dc8b7b11f644d40e689d3199a2cba2dcc6250f0a1a9c3bc8eb70f0219a43bd874b12ce266443d87b30f6a264c4ba898d121e33348b88eb10a463a141fa812322f20fa410e8223038e12542dc865c85e30bc42d483190d4a3ae411b858d0a011a9631184c9130e0bc418c85a901d63d3c311837f0d4a21dc4c286491e9e3b347658a95151a17cc4b949858c9228ac5168a270a4a25ce77d917890ef2a147668a968d4b0bc44c380eb1e9e18943bc86e7157a21b443b821b181a1a9451d8a6114963a9444c487798e6189418c85a90f021a5c43b8529123e090c4c28272923f192477d8552923316a416287c3008605c243bca4d113644d451e486d90da1a8443b897312c63a944a7486d923e246c4368ea512312af6312877b0dba2c424c3c2f10c46132440ac5a90632192440a85e88e4f25a40eb898685e32af4393823701d63d3c31287830cd61de475b87810d2e208458a8b4d0a522b4c55a8aab145e250456088b10fde0fd478c91311d9a07347658cad0b7a0e942df81451eee0bc463c4b4d945a3b3454a4b15962a31cc5434b15846e18943c0869715a631cc5404ad38a521d6c2d9877504fe154c17982bb048641d255ec7270253040c08a81288e4f03ac7a786250f021a5c3bd86dd02ee1c9c55e88c915a62c4675d8a84957b188c075859b0e4e05dc7a786250f021a5c3bd87590dba1d2c5888aeb07d2309c630876307d62af45558a2f12822b0457188b121a20fd4898817f19512af67a786250ef61d2c63083eb0eb21d8c61383e90f0a1a9c3c1866b0f0219a434b8f31153a28b4456893d154e) (ReplayFast.packedGroup 6 0x21cc27288c6838b18943c08697049608143c1866b0392048c8b68147038a072c60941c9824625848b6814703aa0724609424792ba12d42728b4a83a73d3c12381d305e212d447142f18c4a1e0c33584b50a55074e7a786250f021a5c125820508361e1435387830cd61dec3ac86ed0e96309c6308763008212d40e3888109ca138c14388b8838f048c8b68147038e074c609424b8a5216f41fc8550848f3d3c25a86250f0a1a9c3bd86ed12ee139427182871609081629485bf048d056605f8159040a23340fc88e922d9081605f815903f223a4749895322da139447341f9896a02fa0acc97509ca12d45d3412581d602fc5da812512ca232c8b681cf096a2d7a092c0eb176a02fc25a898322da239443c40bf817e03ac7a786250f0219a434b862302b2049454f8ab1156605dc0fc89bd10563acc55a41f98c4608dc7598ad3156904960ac80bf01d63d3c31287810d2e16e40fc824b024a0814550802507ea0c14555420581d63d3c31287810d2e02fc0ac86230b7207e4125812505e219a42f983f5060a05640fc824b0a5203ac7a786250f021a5c3118669017e16e409282f10be60fd42aa91790b7e13343bd86dd040a092435f8c7d1df216f401289c90fde0cba2f9c9bf10563acc56044cd944e00941fa8a2f060b16942c69031082a38ea178cf4f0c4608dc7598ad315d904967a78625024a0bc418283a5937642cc55243058a523d3c31287810d2e0c141fa85550ef61b743bc91790b7a16fc10282490d7e3be463e89a10fd6270c197d17907ea18943bc8eb70ef61b747ae90491d92125463c83a505f2199a182cabb216626fa178c5290f021a5c3bd874b144e1f2c3e48a2b134a0fd48bc8c2707d2087411185550b7e288c12486bb0caa122419c8772824b14a47a786250f021a5c3bd87590e960bc42ea84cd155a0a5c29487791d6e1e0434b877b0dba3d743b9904b06620cbc2f983f522f23b242aa84950b7e06a412486bf17963a6c63e86d5024a0e94333877103a60c122f9c7590e96172c55d44cd8eb21d2c2e58a2a85e3172c464424b82b22baa0fcc15901d62b9a0bec5ad046e44447c0852f02222e320acc0bf02b2044c0be8c73148905f631180eb017e05f40ac81131e9e18940fc824b02ee3acc29487810cd2139c4d5882b14b5092e7a78abc82b302fc075815902260c345bd8a530a523d3c2738624848b14a42738a4682b302fc31182451d6616e40ac82f10a5205f40758f4f0c4a092c27387810d2e0094543424b8a523d3c312878109ce19a434b8a6510561332122c5b902b20bc4294817d01d63d3c31287790dce1e0434b877b0dba17cc1fa91790aaa16f42df8055048a092c75d83eb91323a9451d424b8c4a1de475b877b0eb21bb43a58c610ec60fa4350888307d645b409181c703a6092a2f9c77b0dda1b742e189ef14c233044e745c38d4228da2dcc113017d125e4f78cc1160d0e7631287790dce1dec376835b07321a844418ea514790e666398a788487044c56d417d817e03ac7a786250ef21b9c3c086970c460e341218399168a2d0c59d8feb118a14a40898a4506563c5c1b18487048a0e742d483191d6605f45a086cb208d0e760bb8b47046e2b4a1ccc243017e03ac7a786250ef2188c1cc8f9b071a1e1435387810d2e1dec3768f4f02ee08dc2d681131dda07e45698afe83f307e452c43998dce2e1446c8ea515f90c366398a4c848702fc1c680eb1e9e18943bc877b0e96188c0ac8113061a16a418c8eb304860e641ce83f5113e05f675b86e70c46048c24a817d090a003c3e184c8873b29846868c2687331dec36e8ef10436246426442439e9e090c312435b94c61a845d5430d81d63d3c312877b0f021a5c05f815902261b74178830d0b863bc410d8ad311f90c3617880eb017e05640898f4f0c4a188c186835b024625ec2cd8231846e08c43f8435b8a52139c532430d8eb60e743ba42f181d63d3c31280bf0226090e54081f98ef61b7475d4185857a0b142af907482b302fc08ec0eb1e9e18943bd86dd02262c4205fc0eb1e9e18943c086970ef61b74178811d017e06140fc8159153e28944dd8aa7154242cc012834f154a2aac10d81a78b1a42720acc0bf156e03ac08e82f1017e3d3c31287810d2e188c0c281f9061a05642c68ee309910566272815911562214859888e82b33d3c312877b0f0a1a9c3c1866b0f021a5c36e81cd22620ef417982cd06b64344765834f1eee052c0a285f3043601840d3827304860e642aa83f507e61f940ac4399938a42cc56b435b9452169c4c2430d81d63d3c31287810d2e0bc408e80bf030a1dec0fc87850d4e1b743bc85ed092e14a41868f5d20960d6c453802511610d6e7a786250f0619ac3c086690ef61b740e6834f0296086c645917519462a6473c89b8861b3d3c31287810d2e0c3446441f99e9e18943c1866b0f021a5c3bd86dd150a2b844578aa9157e2acc76581cd07ea0d3c3cc814b0be6155410d82f300c2432a0c2cf4f1206245c49a893d127e24cc1ad90b307ea14a449d85550aa216942c690612062105205fc11d01d63d3c31287810d2e07e456d8185017e31cc522839909ca16347718a488733291c5268025149d02fe31184c9030a03ac7a7862505e204740fc8adb073202fc27987810cd216e446b882b11b516e63c286a70ef61b7475d81cd199a))) (q (q (ReplayFast.packedGroup 6 0x1dec3ac89bb15562a2c81190b1154d092e31587850d4e092c12a8a0d11562b347db89c284ab18ac3c286a70ef61d2c61388a921ce223c4d28fb7145d092e1d28a24838f071c0fc801715be09164548a3283f307e4121c4a9017d07e605f87bb184605f405f87bb1846005c0fc862b0f0a1a9c49188ab159a075c56383bd05e60264260844d02021eaa0e2c1c5024907e600b8aac83930b348314017817e12a400b81c91e85074e1ed89808393090c00bc01702fe072400b80bf03a6091412590b10c1a18943c286a70ef617240fc84a903ea41dc6668fe51b95092e00b81c9017e1634254824783ea41dc6e442458c1a005c31287810d2e02fc3dd82371a2a04943bd86dd09563aec12241f98dba3aec54341d3839202fc30686250ef61b742548ebb1e59072608981d3017e07e4254860d0c4a1dec37686dd1d76220c0e48a76848b18345438ad31501074e08981d2847f11e488a41d383a607e430686250ef61d6436e80172162386c75d8a811352408c51a41f98c4602fc3dd80170b5a08dc6878d15030a07e40e9843b1d1507e6678827102e1074e00b81c78b1a08fa0c4c5970f99049618c85a9024a048200bc0bf095202fc0c481c703a6044c41f848d095618346068bfd008239f43bd87590ec614943c286a70e9605dc26983e9002e252c85a842f0eba2c7414c84e51209005e73e87790dce1dec376860d0666461c86f82852292336400b41d3817e044c254896d09ca2d9a0e3c60d017e18943c286a7038e07e408981d3048a12a40b386230b3608cc1c487dd077a0bcc2d783f1058a157c7c84245902a20fa0fcc0bf0c46044c25481f904a90816327903883f302fc0e3860d0c4a1dec25481130f0a1a9c3ac86ed04660e2487a85a904fe3bb43ae842f216a252a0e3c60d017e071c2548113177d071e31280bf0c46044c25482550ef6044c3ac90f504fe1d7421790b512bd06260e380bf0312183431287850d4e1dec37681f909520e6c1028b1921e23b02102cf1507263b044ff41f98c1a18943bd86ed0d42220c25481c9135e330451c41c992b631ba0e3c0bf0c1a18943bd86dd0392074c0e381f91d7629f20fcc7bb0c1a18943bd86dd0e963184613853b043612a42ac81f5012605dc0ea903b1a5907562118dc4838f072405f860d0c4a1dec36e81c70952075475d889883ab3aec53781d71d2628ea0e3c60d038d074e25580be839302fc25587bb0c1a18943bd86dd0e96188c0e48c27043612a40e981c50b5e024c188807302e210a20e9c77b0e96309c10d87bb0c4616bc09081770b3640dc40241c99d76292a0e2c3190b52160c2804121863216a40c2411d8b1a3f2a075c2df04b902fe08e80bf01d63d3c31287850d4e048425a8d0f038a1fb44578aa915a2271c0eb8ccd15d213942d28703127d071605f812101d6164425a811d1e9e18943bc877b027a07140fa87b71b910716075811d024202fc2c8811312fe3d3c715413d954e2a8c29484e51262044c51290491515048608e80bf024204f449f84e5096a2b4209ec11d024203ac570813d017e3d3c31287850d4e1dec3a58113150a12d456888af03ae2b6429383bd05e634344264121823a02fc0e28121096a3dea090c1c5024204f408e80bf01d612d47a786250ef61d2c61387850d4e1e043348759159e07243f487b710560ef414c875d085e3f3c4aa41c987120a5c7a786250ef61d2c6308c270082086c20d87850d4e1e0c33587590f021edc2d783bd07760bcc16683f1208e09fc2d9875d192e10bc0a58fcf116107160898121827a047405f841b01d63d3c31287850d4e1e0c33587810d2e1dec36e81c5039228ac49d87eb11562aec56b81cd22623ddc12583bd02960d3c0a282cd0072048460941c9838a04f408e80bf01d612d47a781cb03922b3a0e5c91709ca28a20e4c1f50c4a1dec3a58c61184e010410d87590ec6149420d87850d4e1b7410f87db077a37247ae842508561dcc6e18d2f197a34b419883f7134d071609e811d017e03ac7a786250f0219a43bd86dd0ef207240e289a112fe28b44d28597105628ba0e4cf4f14562b5c5d08f5d20962a4a0e2c0eb1e9e071a09ec11d017e03ac7a7813d038a12d455141c582261ef209eca251d9a2a2a092c5971f91047605f80eb1e9e18943c286a70ef21b9c3bd86ed024a04742c88113096a343c6398a85146e04f4448823f147d04f65428893135228d409182811b2e04f4702411d824a044c08e81c501d63d3c312830d048a0724525905915e507263508a52838f228c31241c5823a07e409280bf01d63d3c312877916d62dcc291881916a23fa45b0841b0dce044c8398a851b2e0cac78b8597085636141b18489090e2ddc6c9847b1a4d047609280bf01d63d3c31287810d2e1dec376811d038a0724089839d040a092c29487830cd61de4373877b0eb21bb43a584e711060fac6138c610ec601040e341c9892e044c2e141c5823a07e409280eb1e9e044c0e481c4838f106c0e341c98c4a1dec3ac874b039214a427385cb113229bc0eb916c839318943bd87590e9619941cc41c58c4a1dec3ac874b06b614a427385cb14c1047608e8125817e049425a81f50b2216ac2838c730ac637220acc5971abd049607580bf024a05640e98247038a258c25a8f88838b106c7a786250ef61d643a58c2718c21d8c02084b5038a) (ReplayFast.packedGroup 6 0x16bc21d8f008143167464780191892127c08184c701421eb41a98730814304341c18ea702920cf42cd80a1061e1562263c40d098d1676647859d0b8608ec2df45c3829216fe1bf859b0cdd16766248019098e25342b8c16712f9125e2e484968ab33a9c13c8535867a0972263c5350f4a3cd224bc4871c9d11ee8a5857104b90b6616c82d11c19053623d814d083e108c72c447b9ca6351c2108e50862f131c65f42f181d609f212cc291043100660898018829b352420e8d4a803304341c1801907e20c7c07183990ab21322050c27b08f6361c8a5864d0ae1006600c80a11d4e18043c6814d04f209cc2f0830f04b235a400c80a11d4e053413982590ad618043c682790bc212dc30185fd0aee05242cd42b18882031a12cc0190706193418b811505e211220a6c01901423a9c25b8383022a180c835864d062e05341eb83cf03ca0bac1d9414d84ce151415840a1829a2abc1908239062e0e0c00c83990136028489b414d87060c5c00c864d022a12dc24b814d047608ac12c847b05630ac421d42598456006408a814d18921e3c24b831704b209ec18784e70ad610ea12cc64d0706097c12c83d7079e07941d942b18ad619bc1bf414d892e0e0c00c83170c9a0ac4081810d029a134e2b58448829b143c1c1866f029a134c2e484871ce239b47338d7b1aae115401f86d8829b19341da825f041e096c1eb85c9090e146c0a6873f1ce235ec7068e1f1ce634a46d08d6105920a6c3a64497803208ec08684b70b3a0d4c08181150b3608ac24b85b9802a0dfa2cec23b0b390ac61588f008b3b166c13184d2892f15ac0518496862f043418b4019821a006426445718a0209322b0c27104ca33d22afc56b00290a766ef829d1c0515661c1864707ad0cbe1978dc48a7737546b3829d1bc514ce7098e11083e34d2295ce251b2a0d746f8452790ce21d2283c5612289140605880c103e5139e29985711ad20f9a269c33b0c3a0dc41d484cd8676187465d44978ac21cc474c914489270bbc7b04489971642e45c7448799ca2e6a23dc27b22960f3a22fc423083e367222ec3d70ed60f3a21dca6b08910fe67368e690b3a38221fbce471a86108c71843f1822a01ca1ccc64d15e10bc6610900d0135005600a8399195e34fa087c1ff213e431a00cc4b7021a0bc43238383021e362c1e78e9f223e039c187801907d5043e1ad810f07d7136c4bc439b87362fa21ddcf5b14290e965f581cf13450e762cd8e4e873744945ea43999946107469c4363818a3dba1adc1bf0e6a03141d9433381061122197c4231b810c362818cee860b266c5f142f1993e186419d906b0c8e37641d4826319750b5630a8f5285871cec3498c6285333c6c31342838eb23e9c7ef424b984a1eba0e5c94d0d25071e3ae8fb507ba117c641411d8c12182c5a7410b8506329a00bc299038e005c125870e802f0a6400b810d023a071c00b810701fa086c08587371451042e2728737122d03f68708c8b01fa042c39d411d802e04340e581c7002e041c08e41cb838e005c14b862b0ef61de43a586dd0eb2041c7bd81cb0a4a33143b182c3043e08943f38939095e3d7427190d115723d8c82584bd106e0fa432b82550e42116c21a845d09250b0e27282c30c16041c257893485871384272862b0ef61d6436e874b0ef20a5c0838f7b03961e7c3d189370a4a331410f84bd044a20dc2578f5d20920fa449a86590662095432b842f0e42136422d84e909250a168598a84838f0a140e38ada850f020403e82c2838f071c257801684ab1d8c7ef875d05aa1b1a0e3c285002e12e463982870c1a095431387810cd21a5c00b830521c2041c0e384bd05e203f4085873b172a0c3452f80250afe29c2186c4e508f239e488a918b12010c16143801721c203f4085873b1dcd0a1e00b84b90496095441f86a11242132c30686270f0a1a9c3bd86ed1e7e0a1c51c42f191aa247212ac255053312e400b425584aa0a16086801684ab092c6398f2c8497041c00b4243843645720fcc52d1e6907560e68726838f29cc49441c5906a421c84b4189991606160888f36827b322c094c111024b0404870873a817f05c42158cf0802f005c5758243024a05fc00b81c7017e062431587850d4e1efc09487e9199a2552094c0bf002e071c0c4862b0ef61e143a587590f7e1a9c7bd87e90b4e309c1de82990309049605f8017038e07d4315877b0ef21e0c3c286dd0cd61a9c08e87bf1b9216342c8857f0bda1fa441b85ab1b820d3481b85f11b8604f420f8ccd029622c208ecf7b0fd242cc0e540bf824a04a408e81250466059c05f87bb002e071c31181890c561e1435387b70b5e0ef417990d3058a157c255859b1f2104763158017038e04940b3811d0ef61d6487a827f0b523dec0c2cfa70eb9049605f87bb002e071c0fa862b0ef61e143a586dd0d4e07e40928d1503123dec3db85af095631841de817705e6075416280431a5904960e380bf0f76005c31587810ef61d2c36e81f9024a1e1435381c5155a16b43dd87b709560ef41798184838b005c31181c703ea02fc0c487b70956166c6e441898f7a2a8a092c1f5024a071468a858303121f746e441f9843608dc613834f1455071e0898243038e07e400b80bf04960954255862b0f0a1a9c3c0866915da2b5414288a51eda2212142c1d718de333487542558c56)) (q (ReplayFast.packedGroup 6 0xcf629185510e9214fa007c113001d0c2e58e8b6707262b5216fc0b101661742127c6250f0619ac0a3423d849e2f8211dc59b1aa103ae13e80eb04f108ce40387c4801f0434007405b839e07345b2400f801e12d402d420589c22f7a02dc00f0206028425d805b047208ac185801712f9074647581d111a1016e1ab800f096a12ec02d82050b2e0c6487a8fa504e9016e00784bb0142016c21583ab016f08cc713405b801e12ac25a8357016e02bc65b805a816f045404d8fc5014202dc13c827d05be0c9a05bc357001e12d405084ab067a162425380c1018a142c02dc74107d5003e02d83f1001e010c0558f1f04760d5c11580b70f1d08ee02d83f1008602ac035869f001e3c7c05bc0af016612a44a68c5d0a19016e00784b700b602dc2d7866c816f028402d80ab016e00a411e823b22c2069c253423d80b600ac05c800f095210442dc4233802e2bba090c5c9002e2bbc6cc8e2880b704844238601001e016c28e903880b7028425b84a920e6211c19e805b0f1d048600784b7095202841d581211dfe308428e8565002e2bbc1198c390476458474a83570a6a09ca119c37f09a60532090c00f095241cc08184b7014204842e0805b929a005c02d4121801e12dc254811506ae1a7c4a680a1002e41cc02dc3ab08f6005c275400f8142003c05590d707e2309460f81f500b634dc3fc880c80b71e5c2708794801f003c423833d0f1e180411985fd00b6048405083ab067e08f4256813b087600541f090b50a06110c7fc8ffb1cba39542118d4c888708f42568847014207d419f813b0c02050c3179038847b211c102c60101420812007c23d045608e43c7802f001e02842218b2b1dca0c2c2d38137088e10ec754801488f734dc47f44439f8a003a1adc1431ff508f6007823d05e3010c7e2423d86ae0cf408a8fc51786026c13e8273016230ea007c23d07e202bc3c582f104561e3c13780a10166005c1a9800f01fe0d6c20b83ab1c4e20144a3435b895a126c1ad400f8756003c713423d81420bc411d822b0472127421d844301fe11ec256801509ce08f420b40ff8c2a03fa221c2f106a60284115849d08761e3c1d5800f08861cc400a400f987e138c272800f0bd642d45e2447b83ea11ec2cd8142893b1e3c017813b026e128c77283530aca15c223dc01711fd0bc61ab833d02061e3c301811505e20fc405781371916010c30085fd042e02bc3a080a10e86039419e847b07561d0c05780b104ba1f3c2cd84ad196e04bc26783ab21da43cc24f80851c0e14ec2d9835d15d511ee02180af0e8202841d580e5093a132465b812f0b0e11ec267ce0f0736389224ec4cf04d215b2178c357067a1e3c3018c8b0142005c24e82f108770eac0fa89471a6e149a178c357067a045421d82730a560bc412e84ad018a105c00a452b8ab2005221dc115087513fe0628e64887700541f0843a893b0eac839849d095a12841bf814d09d730fc2718bd689cf11244118014824308cc09085832079016e1f8804301ca02c402d432f865e34b2263c0c1015e0c9a253c3272189127e1cd852b0be911ee6b290ec85e3166c17887ce86172534185803288bb366472640a1821a02821fcc1a91b61028605084b5003106fe326878710be07ac43081bf0a3d028608980a087cb344412643e384d605aa1c1c599193d028608180a112f230944a68afa8407061c72540a18032349408980a0825f3e1c26d40a181420f8c00c84bb0c423124097822b0f1e080c1a9838308ba18d430283e521ed0f8e624812f04561e3c00c858502ce41144be435b89b625f2175c4e117cd0aee5ee84e5131d080e08982028563356415884fe840704bc624822b04061e3a0a1cd431b92050c6cb424f979e13ac5da4203825e006425584bb06a6080c203907907c6188405186048407097c187826d04d6139c3108203216a25e2101c3e502e218120c3cbeb17ae13ac5dd412f82263a9c09786010bfa180c19e8c4913d225344bc412f80323a9c835833d025e09f41398589022611ea097c113025e1cfc624830f1d3e153c1f5412f9d4e41ac1c183151786028462e83d1231a0d6c1f540a18956006600c86010c6a0284753826b1e3e424a02dd043057500660508019091a0e0c1da849f00b60d6483591330676187c13582611e3e093409783750722010c039826f02663d2411580ab0166032405e82a9030e1b5c39885eb05d6093c1fc8e091bf239b470e89c10405093e1278f11083a1c542438b99132a38346fe8e1f1af6063457c424f9bee398c1278e6685d739c46fd8e6f049e39aa02dc49f05d60434624805b0042028478f8073016202bc18f83b30499127e7e38f1f01410bae17580a107063b6411d860302b63c7c0228073063e3e7c2a342eb80320284175826f1932129c24f880506fd129e05082eb008e3124115835307061e3c2f584c685d700642568c491d4e0284022869f067a17f478f80190b8616fc13a824d22960bac62083b3081a129a2dfc0a1008a03942df45c39d4e02840228f1f003209a4138859b099e093417783b3015e16fe0ad80728b3b121c70389ec8ae317ac22440a1822602842548018814305c405045658c6e113a050c019095a1594050838320d241ac1158019067644cc6318eeb098d1596050906b0032061c04190b50ae1156613e856504e5131e22384490c76) (ReplayFast.packedGroup 6 0x6960d283f91afd06960d081a51b290ffe3bd87810cd21d647ef85db085e0bcc223863b07a50bb66138a852166126a074c091063e03a2141c56d14ed08be2c1816a82cb1dec315412b890a04aa0a3c017001e051c0b2860d050505960a38165045e1494313877b0dba3d743b9832b05070bb456a422fa306051e0b281470b5e0e141178a911c4642fc3068cdf2251051e2e18165146634143138bfd0f062a4433584a921aa29a425a84b914ba227c8398d6d0246104422f814682f716c414141658b8e16bc4ce8b331e820e141ff822f02f605945e945c7950a170e8598c73139917063268e808b7f013437a81168b730cb47fe45998722335a2c2c25b0a6d15b68598a068ac30c842c18858856300ac15844e7895e139a2accb0d0f8d14ae029874c8a3b04043cd44f9801e1b92275cf2121110a2e06c828a89cf12fc71044cd83421bca144c0d30511128e0d684da8937274c72f8a1288d70e1c851444b950a0ff4599408b819e022a221ca871d9a2cda21dc5ff0a8d0fae39f812e873b2a144db902314850e267d2917d052a00b4367425984b232ca1abcff121f20dba0a9c24d02a60dba1aac1e120d907b6126836f03da079482f84f90271027618a809c8547039416242598e8204ba11cc649214508be32690a2843302bc7b8417f989a0172086c449087a031a084c20d0e65040e1c48357045e1e3a05ec0bd1586183c57240bd8c22184c5d940a18d8a2ef2007c00f067602f412d80a10c360a8a050c0bd01421854007833b04b63c0c0788151201d028605e80a102060434319800f0676187412d837121ae042419d8f030c3a0dc40dd8115894a04ba086c1130a56040e007833b017a096c781861d06e206ec25c84cc817b02f4256800f017a186419d871d02060454086900f04a6139c38d8263215a18d41f54167922613945024149887e13740c7844a817b044c10c8167029221a4007817f1e9202f20a4c1490472003c7a4821902b2169c28e8c948293003c7a482190b4e0cec38d863d0c7205242fd844304b20d5412b839d0b4e10ec2d38c7b0ba6111c061846a86ab169c24d827284b3094c12c422ba0422e7210cc21904560d541cec94d184a1e3a1aac167094605fc0b38d990b920e7210cc17f022a0434007833b1e9202841aa894d184a1e3c12982190a1a1f821aac16706aa128e25a897c86ab003c38d863f02fe3d24251414986760434385810306aa403c0a4825309cd0fae31d90f70dee0faa1c5c26109d601ca177c2ef0715154605580728a7f09841b7453589b606f4097433d87ea0cf2295c16712f9097612e899e82cf059c7a4800e8a4f113c024809b088e02cc6d1416782fe059a148c0392225059e0b3800f06760a4429380bd005200ac05c85371d1e318a05ec103022a044c30f85a70676028405e803109ce3f1438d809b0bca098c275c2b906e102f630f833b014200cc05e82530c7a0dc427583748a4f0a4408985a70a4e045428ec51d1f89149e148811302b2188c64a42599e8a096228ec09b01c20d42275c1351dad133e0a18ff8887718f42f482670efd0e2e721902b09b5086626390191f323e5c10c429182ce0a4421d821b02260e2c5e4443b852208ac10d800f02260cec27586070c4a1dec3ac843b099d0a4600781130c460a444bc871b0c7e044c25a84a38b36128a273c63909ce1cca148c00f021a040c08a81130676188c612894d0f1e094c3f084ab201e17ec10c82911dea0304367450d84ea10ac13944eb99663bac85a44e78bd61d52269c60b0c122eaa267cbef17f22c9c508902317e90e2e1c5843b8c4a30343bd874b109a2ffa1c5c5ef19890d6e7d3876085db13944a1405b80b60bb40eb898886a331ec4fe42ed91a2016c4b542d589ca268a12ec4e517cd08ee062825c84271e2c26d41d183a221fa0e0cc110bc5003e00784bf09720b5209dc4d91ff1048681d80ea801f003c1aa8121047618e431e863f022a04ec25a84b70952188417683230f9e01cc10880ea8277003c090823b07120e2c1768d5f0142005c007863d024218fc1aa82ed06460e2c0fa81150206069c1a8823b075618e43e7807301d600c410984ad0276105421d835b0381084e10983ab06fe2bbc26490ef03810bb608a823b0242003c31e863f0b2e0bb4138902500e50bb6050800f0242165400b8355034e0e241c583ab15de165c1bf8351047618e431e863f05da17a45e18fc485db165c2ef84cf04e60bb4109825c899f05348778c10894f109c2b0423b801e048431e858307120e2c31f81150646026c7e24121847612ec05083ab0242003c1c4823b0c7e0d542c4838b0947110c24fc49b04f90fae2f58032847708ec25b83eb014211ee1d5812087d708ec007863f07d611ec871837e88f7003c3aa823b0952003c31f80a107d6005c577838907560e2c2b58443029908ee007835504750b5600780a10716005c58d423b84760b54007835101420eac1c4838b0c7218fc08681f520e63254221849f1a6e149c1d5847a893f251c83981f506b618b4302849da2ea0052221cb2b089d08ee16a80a10756052425680170b922bbc11d42d5801e18f416a8c950142003c31e82d50885126e5e1844e88f7053420b8415018a02cc01884a68887005c1a886391e6a045408188690f250fc63988e991f550fae32282d4867f0e6c11e85b30b8d)))) (q (q (q (ReplayFast.packedGroup 6 0x33e4626888c80bb07dc02581ef006a0f0c02e8fdd0782166c326870a80bb012c0fb81ef0136010c866807304d2008420a8c410786146c70c8de11aea0a7c02e409b809631041b6836507820f0c0fb80350a3644f489b859b04fa392c3378d971c76086c2488a55170635ac5c3404b83ee19343af8787006a012c1268321021a026a12ccdeb08c237c204dc24d061e0c8432683d10ebe0b8c2cd8dc90356026c60782650625026e713830f076a0d6404d836f04f237cc252828d1b660b9470241ab88a2105c2e88e3b08c6393a04dc19d0135012e0fb81e50a363c7c025861d04b639dc8ad404b83ee0794326875f006a012c190800b0b3611447138e4b0356026c02c836e8137350c723820f04be38146f0807905a600e41fb9106809707dc0f2864d0ebe1e1c1718035076a449c025809b0861012e2cd8e271c323f7413e8e4b1c8e350c16680d3041e012c0d5845700a2381462680791ddd07de2648035896e18647628f5104b20ea417e80350b9214340fb83748867140c2e48487091239321bac61906ea0ca47628f510b92191c8b5903b030207ac1da856d090a12cc2818b13034a04547fc823d09120e6c6ad914f0a9a16cc2af8be4822b35047178dc7108216da01acec51ea217240fb82fd0c3209641d48f510a1a0dd41a18ec50b9204547848503193e0ed4299831f078609c45e08117006a10cc7fc833f1ab510ce0d28d411b8e1b2442084328a670bf4299903b016609641d482fd0c323d44286837506860e9c063806b80d6045a299c57704e50bf612c83a9074e327c30c81eb1d8a3d443238365188209a413182670b9645ac06385c903ee0a0c2e48451070e0f5c89e8d29076a121428186051dd63ad48098c21034a10e4244839b0a663ffc17e884b189641f46b144399a82385c06984388ba73d9430245cb8c323d4412c836503d635b4399429d802a27b42438489053a35da21ccccf1c2e380c21c8dde846708cc43145358c3e14d22bec5ad046e3b847d289da862f0c5c68e453d93f241e426c42938afe19346be85ab1f0240dc6cc85c905262e745dd8c0320060fd4705452d8c3a14f42be852d0b8f18dc30245c38b8614c45ca404b80963c922e1ce830f5115fe2bf852d1ebe096c814846f0b860c3c2e745c384b614b42bf8f5f205211bc2a09091224d16de01d84328af718642bd86310c76331a2bbc619095a07ac1fc456d8c3212b40f5811104810f8e30e83e28abf2f4c2fb8bb68ab3186412d858706de3fdc7cb85730ade12847868138886310c42238d6d1cc107de4f9809d03ed14d61a18c448a1b013c75a813889f734242244259895a13ec30c81eb193e3d440078d6d0a6e1434249825906de128c88e450d89f6191c64f85030a1a09341e882670c7e3c740f6911701863064223450d8a023a7c684850d035e111c1b78267224d143600584df1ade0f3a08ac11504b113ee32384ef070e327c88d81ec89f318ec31f83d68947447c25144f7822213e428641ed9fee3e0a04dc64d0ebe0b8c20180c70016095c89381ed003a026c227440389f610f42014115822a4132086c25b0c3a193425a82e322b63e5c7f8813903ca3c341e885770c7e2f047ec40e989561214129836f074e0ea409783eb031e03a408644ef870e0ea466e44b3896609ca19ec2210679126e217839e8927129429a448582220404019843f09ba063c224446d8b12096c036804d04f1114e1a180f107fd08fe4f6822114b9009611f868f004910c62d380c71a36111a209c22b1805103e2c490e487ff096c78143f9809a09021f1cf0301e2403a1e9d13707c630521bec385057a0b140c8901104990d8e2e4847286bb020403e82c08453094c1148274862709e402287ce85db07948364283a0223e941b842458182030c2e9422f8102406a0f5c02d0682094c80741e7857a3e9413941a38abe111a0bbcf9d2131053600b800d801e00320a3c577084a15ba07fcf0707a100360a38cab028e003407f81911f8903fe00681470322113c0a3800d03c207ac0f3862b0ef6068c2558f1f086206440c581110202312431b822f01fe1e841b18791090a2c3c0a6840f08da3064224414d8a7205dc61e814d18ae0d74122422f828e00340f5862303c2068c255853902ee166c402882308bd068e1f58558801b00340df814681df3b44039400d88a6051c176800d095612bc1c38111108a192c189870b00e608ba006c147108a0bb422987a1020212ac29c8177070e04440c0862b0ef61e0437687590cd20d8c1228283089615643068c730a4a132c1b08a87136e290c19483ff08f23cc41409149206a16dc361875d06fa03bc0d182fd00190d8e30d849309361bb41c884931d7e4464122855918e6136c6358a4285db3e140a38453095612bc1c38111108a18943bd874b05da0d8c32583130e1601cc19083d309ee13ba1b1c453028e12ac29c8177095e0444311859b07f20d8c76e856d00e605ac33790ef161e104a1fccf85028e114c312877b07f221141c382450ab2356463885c318e618ec540835b150d170e00583d28adb17ec30185ff06c63b7403991050cdd114e311862b0ef61d6436e874b08a6051c1fc8c2718c2010412282831d7613844db8a431e7a0a0420d81c68ab309141418c732275126e2ac8485a09e181222fc191089103a603880e887f32a148648ecd13a5) (ReplayFast.packedGroup 6 0x3e845b04063867e389202ec5030b92112483c829c8097140c2e48ff30322105c14e403586861b7a016c25704a60a3c12d859b0c32099c1348d6d082a14dc2e486050d26012400a859c803b001c016801d0b22106c29c83b506b214b46878d250b9200d484e8df31c62393c70282510d762f2c32f86d5009609ac70c83091c8d012e6a1803b07dd00d680b82fe803b001c833802d003a001c2be857f009600d402ac0430159012e673821b0c4a1dec36e8759069e110c1ce8a80806b09cc2d58c8b22ee3e5a00ec00720ce001c00e857d052500b6003802d04d2098484e402d800e00b42c8841b0a7242746a18e3104be00ec70c80d300ce19cc32f83ee805b001c8a884c90c9a00b41c38436805b001c8a8825b099215f410782571ada1054016909d04be00d40d585a5194a1f0a01acd4300a238141da835905da386402c878b01a60b246cb8db30342133402e8c21028500b68a8825b09921634133826305da01642d58c8b205e172400a905d090e356c46e401da2a21322003c007096a0072003c01d000e01b40168f6b04b61a4c1f1402d803a001c0368383006a0c54190826504e2012c1b783a9005a0404074800b22ee0f0c1df83210a06404c0ca84270b921114239402d87860ea413581170f161c4401682a91b6635d46e48c6d03062452025c26b00c2106c08c8059092603c487c80c31d1a109c02581871ff2339c127404b9be2377c7268e39066a38ba01ac01d1a4a007400380710096040401a842b04ea0f941d48059209a0e9c06383b500aa0a5c11487ab080a40442e4851d08d211048098df31c9638646cb8dab1c8e0b642954055809600d400e8007070610ac13a821b07ca0ea402c84f70c0e03a428180550c4e07a4725405d9c323584626814f1ae9012e01a801d000e0e0c215827504360f941d4878b025e140c4be806b1c9500d600e800700e201b41298257006a0ea41b2836d1882031c3028f65020200cc1f885eb1a4a172423980e90a0500d6130826904a6449c1268c87006a0d541be818b0322109c097820f0a0605fa01ac24d190e09a412b8d6d223e3a7c28284db006a0f342e88e4b1c9e386472385d7073500d612b820f1a4a0c6c2e8804a800f0074003861d04b6103c2c481eb062a09e42368240800f018c01a8321003a0e0c00383a900b20174080810d04da03a40c083c307520ed428183ad034a0452086c035003a018c003838306420ea402e810100b209e407483c51d12002c1e183210a060eb48458445084a0d8a02ec78b025e017402a4007863e0c8418a82f307060dbc08c8c8700b2124c06181bd1d1a0434277863b1bb6106c2128007030e3fe43a8839b225e0ff467186c2800f35046e38df11c9a38e40688006821b030c6b68bc109f5018e01a825f04ce094c18a801d041e018c0888101006604341b2836d0e6210b2086c111020200cc190841b021a030c0cb81e109de3a3431d81490a06389c6e48d431c0a37847258e4f05a6034403c803908ca304a086c111020200cc00584050859018e18f831517823552025cd09021900d600e8383009609ec2cb8273043600d41d483a7083601640aa816101d20d6428180630d72339c31381e98aea1d420b0c0590e7e07a40c8812f018e140c22881a502c2061c11e875119ce3a146148b2682c335046f88e171ae60b2c06980752155055602c821b06b21e2c097850302aa018c03586b882ab3a7c78486d712fa140c0358e171c8a39346d885d718d101ae11e8e851791012e01a836d06ca094c02584f900d6044408080330bd6111a08ac4cf022901ae01a836d06ca174a031c503030e210447f405d99ce0172025c03506da0d9412983a9074e0f1c1e08e81009501562e48503030e1172025cc210ba604440f48101018e15c474c4035849a344400e8035205e095c126804b079a01540618355035a06cc2e88d6d0636018c13e806b05563064086ce3b1c96365c8958ceb09222c22035c03501860d5412682971ada0c6c69481b3032e38c47138e191a8638ec7258d75007e034c1668461014d018e12683550946449c1c182631a2e012482a8ff50c0e25f402ec9211d9a252a02ac01d00960e1412b9127049a015402e819107120b0202ece9f1ada0c6c216405584c6345c0c88e9f09bd012e1268c21224e113a01acc870499007602583a9006a096c02a805d063e09c4039801d004204e4826903280bb0154025803503ee096c1d480591e06217c81d834300d5015602580350c3a07dc326805504b60ea402e800b00c6413428f809b88e20582031c04b0752016202ec64d109218740f5825b07f209ca02acf1f00960f0c01a861d03d6096c0fb827307f20f042e04035809607dc01a805d00aa018c18f903a80c70154031864d109213e41eb810d0086166c7ee8df304ea386405982df19f6105c7278e471c0a313483085d707761ad202ac06307520d6404d83210016166c2288df304f2350c6e48055054a0344702807904a20b445e58f7f033606646cb84a51b65026e27c827b021a166a031c64d10920e9c1da8c41041e018c021826504d2098427c809b06460c5a04dcd751b9238140d58e191b2e3784164805303360552031cc410a1e026c1da826704be37246a18d970286378406880390336018a04dc64d1092083c620825309f2026c086c351062d026e2cd827d0286)) (q (ReplayFast.packedGroup 6 0x55c22d80051bda135c12b815b1d0e36a465c816c837306646b380f71bd634cc6f7845500d6032484c80370ce619ec76d86890112139423e4157819202bc044845b02ad066600180f701ba037c12880651bd105de1c883b701ae0934408406581c2379406e8d331bde37ac22a806b019202cc058803b02ee1d1c032854b0ce219ec32d8689033217542eb85cd1be906666f787231e22123406f8db701c2379422a805700d60324658847f090637b428781b91b5201dc0cc80d71c020f7c6f38df504ca378a0bbc0dd01c209ea07bccb10166000c6f98499084a141c4fc40038006039e6f880af016202cc6f785131b6e137c6b380e71bca09f405780b1016637bc2898db709be359c0718d33011701ac0bb86b6800737c40018deb0116359c07b8db70353038c12740f780ea015c6f7845700d603240d480f71bde115c1048d3301ca37941648de304da1cac76d80cd22d23752104cdef08ae01ac064867900c2070c0358def015e3dd432d90850282453c02c848d1e2237a207bcdf501ee37940728d3301ce36dc02b806b1bde02bc104828b0d7a1cb4394865b03f6421427a8141229e123402c428b81ee37940728d331bde115c03580c90b7619e403580af1eea196c2008d5d210a12346c4814100b108266db80751bde115c03580c903531c5c59440f780ea015c6f7845700d6032416785d713f60a2c39587291b6e3b6c2768f7d0da6038c0d48de71b5234cc6c4803701ed022e06e8d331bde37c40358de908ae443a038cd3305223752001cdef1be2115c0018d6701ba34cc136872d0cb601c2001cdf11bde115c00186870d1209b2001cdf100060a346f683e10156022c69980e51bca0b246f18ea9019a375484d82091fa10a4e32d9098851b37bc22b806b015e09b4396872b0cb6078c76d828d1bca038407380e51ace34cc8428141229e128402c428d9bde0b346f3828d1ace37a463f8d01099613540c091571b510a3606e8d331bde01c61808de8800737bc6f8845700e2359c06e80df04da34cc0288db71bde115c03580c90e52000c3698141229e36a425084a484db01ac6f780c908f9000e028872d0e52196c38b800300c901c66f78df108ae01ac064807500e2362402981a91f5901c66f78df108ae01ac0388db701c61f54699424f9a66022e01b8def08ae01ac36c407180ea37bc6f8845700d602c4127848d04da1c5c02880011a6603946f280711bda022c13ec297053e0a6c6ea87651bc501c60288d3300e215aa136c06b1bde0324594424f9be2067c03a8def08ae01ac0648fad00d6014469980710942209a0b1c0531b11055e12b8dec80d737cc136841b1bde02cc0ab806b0aba128424c824f104636246f880e501ba038c66880531bca359c6db825f0cfa1c5c16481631bc5055e6fa8de902ae37c46f784590192108c69980e501ba038c6f28d671b6e175c12f85130901055e6f7845904da106c06480b3015e42ec24c8de91bda1044211807b005e00846998e9d01ca03740ab8db71bca359c6c4825f059e014c0cd8f7284db37bc6f5841d1bd10996173855718f5097e066826f1ba9095e0c081831b5203cc669425182823f048a740f781ee02240c08c16849f34cc123cdef084637a2115c2bf229d08a61508c2b0d99047e7c586db0dd60cb41c6811f098209fc17983811a3e057c0e1856883db0e4c0f6420f9c9238f420e8e32840f3a0c116909c83ef08dc0fb909c829f053c43e41f78b1e34540fb8c031a1e075421b87bb045646140fb858f1a2a16b46879037040e366471e4207a30a08dc0e741f78b5a081c3dd81f6840f461468a85ad001e339c225844306b62cb41fe8a8083ef075432041ef8d260dda0eac5f90bfe180411b81d483db3e2c36d86dd0dd61bfc1d886fa83d3192c8b741e18e063aca0eac5c70a8d073e8b085c8837b0f745cf8fbf011106ae00f908e834b1c147e941a18996140a0bfc4ad171105ee140848f1f1505762ca877d02ba081a065d0c9019505ae00d855082c3189c3048b9682ab0b2c661414f8e4e073c0ea8b62828735ac3f14119829a169c08c86f70f4104662c1825b2052169c0888107023205ac21380ee823304442c1825b2052169c37b875707c23f3a08ac3e7081a3cf2086cd3d1a82135469540c584420312074c6490b4e05ec2f440d38c9a10da063c49b0b3d03160078a3080db12d4021406b8aba3042031c03b00ca40fc0688db880bb105c20a80b32219012e6b68414806b35b408b8693167900b601684c90c323b1401a85590b0e0f8c3018cf5225a3d642059090806b00b4264801d006a011403980af057207b201ac01d005a132401a861903d63b1402e804b090a3d9c31788050865017600e802d099218646b6804b00ba1eac2c98b3c80bb132413c82730c5e16bc74082b3089d012e30c81eb1d8a0fe413984c71f3207b201ac417018a030c1d781ec805b00b476284c8805b00b46558035003a091a01ac25b04ce098c26085af099218642278049006a045a016c02d0096010c264861918ba18c2025c4c90c3218c431d825704a6007402583f904fa3b44193404b84a61864318863b07f2127a016c25704a60a3c12d859b04c6099c134801d005a18bc24285c90c32140c219849d0c0a0d941b4804b00ba064c320844522720cbc03583b700c638a2035c5030b9210e47fc85111ab6) (ReplayFast.packedGroup 6 0x160a080048027116422b8df50e1237c2001c141000634cc02280058002035c039400383860504030914f01e209446f88003000a128438f84a507c636a483c8de91bda13543608dee800b01846f48c571bd600ec06880050ce6019a002c65f066d000e03081c304a237c40cf914f01e203440288141000232c42fe86030006359c03a803700260d641b383411bce37a412380231bd6096401e80051b5201fc7798745094a0604158848d00be1eb46f7853b0e7900166f8819f01a2060c002403d81820b1c0278f7f091a3dd438340059bce00dc6f88051000a017c6f18db50079017e03a828f212a0a5c6fa808705b63dca011c0f11962128409c84a5016a36a40c181bd1bda0f8483c856b0f5a051c6ea909500be378a009c0031ace01840e18251229e03c40a090730e3e12346f5825918ae00166f483db00460fea001c60300c2070c1288df1033e453c07880d100a2050400181bb036a36a400290730e3e004c2c98c8b095612b462b837e802709646f5848d00ee379c060804900fa0604009821500660f6462b83fb1eea3dfc1668de5054e0a3a009cdeb1bc61aa487d80131eea315c1fd4005836a36a403b81bb1bce0304024807d1be2067c078835906820cec3498135022e0f640c084db000a378c6da837b007a2c0c26a8ded07c237ac12c8c57183900f61bd807706d605ba002ce7b051d000e024807d0c0617f4128914f028232c4115804f06ce0d040f7848d0942379c63b83d91bd609646d4807718ae0fec7ba90fb1efe378c16d90951be9000605580af000617f404880011ace03740028181007a0504115833b009200d201ec0011ace0374699805101c237940328df1012236dc0cf8def0a26022c22b800300d60324057869b0ce219dc33d86630d122c4c0ef86bd1b520bdc36940058002359c06e8d33012201ac00286af0cb600f40318de8807b000c0008d6701ba34cc0708de51bde01946f88457012236dc0cf80050cc602a46f1821500de03e405780b1028208ac19d8049051e023c08b40058002359c03780e11bca03740328df1012236dc0cf8def0a26000c06480af0f3a076c1db81411bce0d9c115400180ca37c40488db71bde144c22b806b019201d423e872b0e521cbc76d8663000a1e740448001007a00dc38b8dd51a6609ac6f282f5011900160488db7011602bc0c081830009024605780b10166137c6b380651be2039c0d4408b80ca132c26d808b0302000c05787408117022c03280e6811702446db808b1ace01940d48df08123022c6b38def00ca37c422b806b0192144c6f48fc31a01022e6f780651be2115c001806b019202bc06e80e101be34cc6f28db700a2144c0cf806f0116379c12683b7059a1e7435581fb02ee3df436984f1102e36a424684c30949022e07c819f027e0d9c246813709e2050434586b303b501be6f780651be2037c6db851301ba03246c4914f229a1abc32d815680cb000c0358def019203dc0458db7041237a40378d3301c6018c01d86710ce619dc0fe8edb0cc603ec6d480651a0219840ed8d670a1e038410c8de509960edc0b68de701da074a032c0f71fae03946b3808b0092000c07a8de900de038c032806b1a66018c33886ad012237bc05584cb18fe37b41f0869f1992045a07dcde900d6022c03780e31a66018c33886ad0122000c6f780af01f605e467e81b881cb37a4035808b00de038c69980630ce21ab40488db7000637bc057818304ae36a46f680fb02f2132c63f406f8122022c6db8003015e03746b3806f03061d046d4406f9bd237bc06e8d670122000c07b808b1b6e0824680867d03fa01bc09f918d1fae36242688da880df37bc06e8d671bd23404341866301ca3794048800301ee022c6db82090c0617f403580c9015e32c46f3824d04160edc037895d03b2013c1ab8d89024624c2048c08b0122058c06e90a51da1058e0488da9030237a400180f7011636dc104806b1bde032469980e300c600ec36886710cee19846b381fd0cc603840ed8de50a1e0edc10c8de7099604fc0b680ed1b1102460c08de91bde058c69980e30da202446b34163830237a400180f7011636dc10486030bfa01ac6f780c9015e32c407280dd1bca359c01f8d0103321a0c34286870cc63ccc3448cb51bea06946f383b7059a07740ec8307028211dc0278163014d082e6f28db71bce09343924209833a066c6f381d3827e3622071c08b01ee000c30185fd015e32c40a0804f229d022e05780b10166137c6b380e31a6602ac2a78de50006022c14b829f053637546f1820b051d06e626581b88333000c2fe80b1052e0a6c0cc41b998fe37b207bc1b901ee12646f540f79bd203746b3803f1bde1234788871503c63b6c07b41b9891a37a46f78d33093237ac01d81d2833313ac6f141579a6601ac34d40f781ba359c0718db7019202bc04481570302060c26580059e1236a2001c00301ee37ac0cc8d67037237a400280d7885637ca002cdef01ca379403580051bea175c65a8b9b0e56179c76d825e800b015c6f7845501ae379c03580c9000a14247eb850f091a11f47488f1081af038c6db80e51bca01d406b867d04be37ca002c3db00d6132c1048da909ae37b4181848d000908260718db700d603240c1867e800b038c6db8def08aa01ac06480af196e3f5c28784cb08fa1cac78981e31db6))) (q (q (ReplayFast.packedGroup 6 0x21c5e7802517a9041e25b84ad174623841da810917aa3b145658107178904262568ba3096e2f14084811522862f3c012c02517a5045625b84ad1746106c427863b0c6a18bc06790310af62f3c20a87f4821312dc5e28b5b11c22e8c56581078dfa2c5a07dc5b901f5034e1c281d501a503de62e851900c2136a072c38f0f85038e1c684ad00f7065426d81b3025d01e6007880b0fae1db437886990dde0c9403d807910ca1d8c2d1834910b5008629c8623029a038c0728113216629dc3ec8a4309c229b43198fa9150e04440108101150a18ac140877b0eb6001c3ac8a8109560d843ae87a10d2610bc08a40e581c6041c85980e3052e003c53b889f14a61f4c3eb81d718de18ac3bd87850e961d643538f93199a0be417a8a8702322a0463284e114862a1480e80e5072e16f41ee812681c7038c859800f125903965428fbb01ad038e85984e501c5021e04380e501ee0f346108fc481f3006c79d40f782e2169c82e40e5810e05c437485830b1a0c8432581410efa2124126838703563d941fc827322960db41b28604810f1ba42cb814105e101b60728a76803f3ee41624005895612bc0028087095a01b430f801f005e03e409481090e6207a42cd80f6825318d442490cd02e103e6017801f095e0014043806d0c3e011c631820d1dd6410207bc805025100be00f84af000a021c036802f01ee318c0078f6481ef187c023c04702e100be00f84af003212a4017863510921d7c01b8170805f12bc043806d1eca318a00fc005046a096c29a801f0b5e01b437b8790803f0014257804d003e03dc015802f02e209bc130873881ef3a3c0598c0f02e1025e81d8170803f0014036861f09423aac0b84005895e12ac2d78005003e1eec02487b8800b021c036861f012e318c07b800504221612002c00500da025c8268c6281ef025c036861f0bd6003c8208d6c812f1eec07b8170800b001408887bb01ee026430f87bb19220b1416e81712085001682881330009021e0ea85ad095a1eec11b809709523e3464e8049010d025e03681d518c614bc3dd85ad046e0a1c16181330fbe14d464e809704ce427204bc2370a624044813406d86760d041a1806d0b5e1bdc04b84af0066045c1f0904080db12bc036834306820cec30185af0dee025c019811707ce25bc21f80f880db0d0403680978f7616bc04b804d0f7101b630087bb00da3a02094c59b092d03ee1a58a8680db12a431d87bb00da1a4c1ae83cb01f501b619d8cab00d903ee7f6913e81f30d0c89087f7075903de02182a300e5016e02d81d081db105420b80310475039e0078a8681cb3e2c58e40e3801e29da070cea31abd037e7938b1c81af309c54240d5a1921bfc3b4851481a3139458e40cf801e12b425d802c819b069c0e740758c1201d2062d0e10b8502f67a780bc816320e40584047808e0e2a054cb9101522ada01cc039101e0552054c0c50b1e02a4580857b172a340c29089ed1732121c0bd40c5973a02ae055862a816303640e240ab8ef61b747c58b00815313cc7628eb30af2069c10d87b102c21dec36e8f27106502968b18b88813f16940f0409186160eac6cd408593ae0214047cb0b1182048c54d408d9ba6374420f8d3081171644032406f80de272a044c089097a12ec47f4089801e022425e889f20b2230a044c4ab097a237a043cd170c9d01f62a485410a5e08b203bc00f071d01d63078bba80e314bc2a3406f818a2b72036c4af1ad901ae0d88501215e361a033c5fb172901960948b9480c70c8460a4061809203cc0c7811680bf182414c8552807b2bb457385b315d500ee69d8d44806f06c48574023a02a420426d4021897a139a009c6430b06310a002c00f022d000e0ad903a800337bc6f480050002035c69940018002000c01d903f0ce6197c19b80131bd500166f78de90002000c00284af02b634cc01d903f0ce6197c19b83ed1bd60f742b58dec800b37bc6f4800100062372000c001083a108c6f587191a65000e6f78005000636dc6108141000200dc0018db7007a01840f88023013e029432683b51962001402f80211bd60a5c66d82b7056a3794774807080c300140a0806d004237ac0018db7035e36240d98df10922315c25a8a56804700140018db7184232c40008141000636dc0028037007a079402f8d3301aa19341da80211bd6115402b82b719b6375415782b50045017e2048b2a807b00dc0108deb00ae00140018db7028200040f981f5032e06b40d981b1076a36a46f88de700ee00f45958711052e07246f2403d804237ac0018db70002050401b81f3035e36240d98df1092206b46d480770362379c0cb8e9f03ea140422a8057000a32c46998c5701aa30841e483cd1bca01a41668df51efe17447ba8788806f001400181911b6d008e6f2907d1bc5008600280031b6e05040008cb1032230842d7831d00420f842338cdb035a3062010c39f1841004e2128df2800b37a46b380cf02820004002841b083a108c6f58d331be609bc03982711baa00846f2829f019a194c3428df51e660b3c88040059ace001401183331a6600fc0018db700260c0436c86731db613946804023800a34cc6f28d6705261a0439686b7019a32d414b829b1baa37d41748de2800b359c0028021008e37546f9803f085609c46f280cd0d021a1c3868689196a37d432983371bd5) (ReplayFast.packedGroup 6 0x2942cb8503040502ee007801d0c66140c0c38cee814b12ec25a80290c9e0294054d0a30326113a052c4b509760094040c4e117d5017e53a8039897612d40b3825d0976029401c86ff199a3ce201cc4bb0dba0d3c12182ba8053003c25d85ab0b5e169c25a8029007212f447f84ab0c6e309400e805f010226d453b8a85150e294429284e503ae333449586ff0eb22a0c52090230b42300c2d8861d04b61e840a34081801e309400e808111fd029611087f31e7102060408f8b0dba1bfc0528c0517c628647db8b78814b20245104081966a2c7457a89d705f608843808f9280bf29ec5078bf717ba2dbc17d81d71a3e2c9201cc4bb096a00a42d58bc7005212ec012800f0b5e12d42d3863709560bac2708a0514ee214425e8221003a058c17d8b64805312f401c825b0c3a12ac01485af0b56003c0f583f904f209d425383e28073169c2d7800f0b56020402f8038810316bc25a85a70b5618dc00784ab0042029404040298b5e12d42d385ab0c6e12ac2c480290152017c01080a597ea0084315877b0eb2003c5f78529014a168414084bd1002001a02fca1b142e0ed40078a1f00be050c508405f8a5218ac3c0866906b21d6c2d991150eea080402f80db02e902a601485a70b5e12d42558589001e16ac040803980722a145098a0b110e274a01cc41b095616ac2d785a7096a18ac3c086690152285c50881550a52331463280410c561e1435387830cd61dec3ac8359083613840e3808903ae3e4c637814b00720a2402f40a993c204744f189df13ba27942918bfd198a13843b08c852229020631587790ef60084269808116d2292c5b5852920922bca040c02109a618ac3c286a70f0219a43bc877b010202ec054851517d902ee294882b150e41245914081804218ac3c286a70f0219a45f8851517b500a62c485a70b5612ec0078c03031a00a404080bb02ee2a143488a8682ef0cb40bb900917e505de19686910bba2fda05dc5a716622cd42d980ba81032dbc0bb8b78805316bc2d586370976003c25584bd000e00a4040801b0fa208cc1208dd6831b16bc25d8a2082ef29442ee832d15e902ee2d584b5105602ec3b4817703ae12f447f417797ba432453b4175831a0e8a07dc4e100d9034e0c990770295005e00b8191001e05d42d5821b21623e14312877b0dba03ec1a7803d950a0d6c540401782ea04f40ba8191001e007c00b8a8707fa31cc54c4017a2c23e14312877b0dba16ac00b882106b62a0475d803c802f45847c286250f0219a43bd86dd002e176423c806c802f45847c286250ef61d646458521002e034c0bb90b5085e167c4104191802e419c0bac01702ea0034761417f89c200920bac019001a29f20aec735036e136a071c015003d035601686371b1e33a2055c00f14f902a65ec8021140102965fa85b317f1007e05584b70322007c05580a9095a0294319823d0619029600f80a901aa02ac0528b43095a12fc41780b1801e0072054c0d5015602a405880e3193e05c41378c9a81c702c431980a50ff502c605280b101aa02ac0718c9f097e204c06740e38b0e02aa058c0e301a902a606a80b10156086c2a18174814b03541ac80ab02ba086c0548539014a05d625f91430b0e096c31a87cf0036033a0aec01f172e035405583b50c3212fc07180471076033a071c57b0155035605580a51ea22d240078a5d156e2e3c05580d51de21b7437f84bf11ba242476040d5971e2974272897101aa2e4455b823f03da2c0206ac0a51eaa02aa052cb97003f007c055864701620294012846b01a9029607180aa803f02ac052801f004a038e2708194803f02ac25b863310762d242a580b101562e3c272897101320e3440184bf0222113407188dd02e605d40eb85c9090e00cc00f91551b9502960528b0113da003c52e832d06b2402405440a581562adc5a489ed014a2e3c25f8b0111ba1bf40bf40a5801e29745a480ab014a2e4403384c5173612c446e82fb1712251c3898b00814b02ac77b86db097e1b9c25888dd128e029458040d592e213940ca40b1832206942d789ed02ba2d240588ab701aa2e6c4a386f881ab18fc31b883d015502c6055819f0b5e27b40ae8b4905f6035486480cb0dfe1da466683b91cf20b6c22c80b082bb16bc0ae8019150a06640558f5102ba16ac5c88ab313d63ec45c941a58b562e420aec1990c7e06945cd801901563d44043815d11b906962ea8199003206945c88a5d156e0cac2ee85af13d906960558f510b1e125a0ccc5af0331067e7628b9a833302ac30c81990ece2e420ccc01914ba2e64580880913d9065625b8b8e81572e740558191801e29720c1cc8b020208b20bccac313ea3ec45d641778b56149c64540fb81f62a1a0b6c16d20a628ac8b18a6082db2c8c58f8c5b1641019e2c5864300ce18c205cc0b50172142a06fc0df14ed058e53b8be3140a05861148b1c82af2a448598bc882ab2f7c0108a06808f18040238c9a80f301e44f3406980f201a209fc079212d046e03c811a827301e432a413780f2311a094c0791f5d049e03c8f7e823301e47c74115a16213cc2c68f95018a01946af84c88213183c19e4107844230bc7784025820e2f5c01284bb171500960838bd7097e009207ec23701f900960128bd7020f003c53683fd162d0096012810716b5009625b8bc5095a2e8c00788e11ea2)) (q (ReplayFast.packedGroup 6 0x1dec36e800d00a63c9c0554053804201060068b26800f0084002800d008208d442e8005001e001c02f863502e23a744244041870a0c54007822f000e18dc2fc8601057a07ac14140219a1e03f42be400d8046007c010814d0c561de475b877b0eb21b743a5800d052e01041f48d6b043608940408525112e01ec00290b51eba10bc1a685f1066209540298057092a1ff2040c62b0ef61b740108f8b16650106020807b8c561dec6198020808300346558e22804318ac3bd874b001e035c10d8759150a0034292889715220084007814d0c561dec3a580d704361d64542800d0a4a318444b80410f0a1a9c03d8a8714a624b479f8a430116031c53b8005004642d42da8a69003e10bc25c83e90eba227c1008eb1039a01e4897407b801e2a14315877b0e96035c10d8759001a149444b831901d2460a010c00f0c561dec3a5800d062a0084260821b01ad008600780210c9a460a010c00f150a00343af800f0c561e040108a87070a16bc08285b1013a3a02010c3850b5e0c540078efd0b62411c542400d80f602040068021010a003c043888b140641c41af4085801e021c25c888a8043003c142800d810201ec006862b0ef61d2c3bc8525184e086c8358561010a00844db89d9142e18248244085810201ec190862b01d21dea040c0810c560214044408f89b20092044c00f136e020603d800d0c561dec3ac86ed0e9643240408089001e2a1406b8c610b6a16cc111821d0fa62a0412d80011486322441682810d760f740f18139086a0ce40b48380811318ac3bd90c901cd0206315877b2192039c03d800f0c561e0433485db0bb2036c3bd90c90eb21d2c1da8a8501ae2154850407b801e023c040807b030202240a683590c5642cc3bd87810f0a2a1c3a586b10d2e19a43538e791f463da4666819d01b20b6c22c90b30042143c52187d3024e04a408c813717963b6c33a868908fa02942e286090a463194426841d19c21552052cc61050234043b7409989b60092047c08f001e294a047d0b30101022e17b8394811301ec0b285a70046007c00780810042432425c8a85012a03a43e084a90345020600789b707fa276203dc62b010201ec1108085986a2762040c00f0c561dec3ac8539150a020401284e302ae2402040d0b5085e290c41689b680f7003c0a1406f889e2cac00a40178046005a02dcb27001e00ce1fe8a7c805319bc00f4023897600a42558023004a12d4019800f00b63d5c05e862500c31dec36e80fa80b700a425a805a8067018425a803280d32a241968b3880c312d4045802900b7008c0128081029a0812019c97d0047016c0198f57096a00a4011806102ce003c53a8957057620241824061829a2f340aa4023805212d402d80331eae12ac011814d001e1602011c4ab097a12d402d806101120e94011406189460faa011c05b216a10f40199045096a00a425584bd004630946c1808f00d20124030869f020501860d5806109b604bc6d28735018236fc14a837b1b75016e655811300663d5c0148051029a01ec315405196722a245fd8a2110123022019c4b5011200a425584bd0046003c02d808b00de018404c84db09ba04bc2348735048a00cc2cb8d25016d00ce05e8085180636640198d2300a10216314814d00f71dec36e8ed514f901be02d808b095600a43108089001e02f425a84bd004630943198fc500de2cfc10b847b070e01ec62e844902be062c0b9842f087a002c8b28391014a02142ad8a88814b18a40a6877b0ef21bb43ac86e702d901be655805a80d316bc227405b895612f40148621001e06ac319805b1aa63d941a2860480b712ac25e84b500521884056800f0c6601240308d0b025e343c772405180de2b746168a3080730884616403382f2299a014c4bd096a00e4315877b0dba003c01480fb004900a60078033014a022403080a90072016c25580290dee017c0fa862b0f0a1a9c3c186a30cd61dec36e84bb06b2106c26584db0c9e04bc27490a3032e3c3406982ad00da014427280b30176075c3b883bd00d2369c0b78dbc817725744a29059123502ce83b8516815300a42278033095600a40078d6d00c22f047728447016604bc68440a58052113a02dc0290b2e33c47e7800f006635b47e284ab0dee017c0d580491cea03c402d848b0632179c79590950ace34248138cf705de14fa02dc597095612ec08a8fc5001e357c5958bc307f2096c13b4033807218ac3bd86dd001e12d4036805b096a12ac01486f7001e02547e78fc5020201840bf8493029210f426d80330e6a094c1b7405b896a12ac01486f70072017c315877b0dba016c007806c80bf003c05f801c80b712d401484bb09c2009432780a8807312f405284b5097625f400780a5096a12ec01486f7095618cc00e81ab00b607d402f861d151202ec0ac8038817712ac85a843d01760474079812f0182091414a80d10b2e0382068c64f1b32428c6d38dcf1b7a3c2c1bd80d0823b003c73a8049089d02ee75e815d0425017e05284b5095600a437b805f1a1e113c0078633003a124c030804909b6072c6858ebd06f1017e00780a5096a12ac01486f70c66007425d805b00be3f145e08061196e136a02fc4bb001e017a052c029095612ec37b84b50176029404a8fc5023a124c8058101031e00cc26d82531d7a0dba08ec4bb095600a437b84b50176) (q (ReplayFast.packedGroup 6 0x86c006404d80b6002e00580230042001479e404999560082023c18b007300e4047403b8ad6111a01ac10d013e38e46d684d51c6900ce30185fd0ade11bc67a400b8972002a002c00f095a008400284ad19560142006c7ff00390016256800509e6008c7598032800b028c2d584ad095e00d40268023024a01940778171000a0274131800d0b92022c060803a806b12b409e8020800b001430d81f91fea08341a98344800b12b425780490142011c002800f0c3e01bc0318071022e03e42c980350266114c130837302e202b40458d5b017a4172038c00500920284023806322c202f42a48071016e01bc007811701f204cc29a877704d24174056808b1ab502f62d58004816f18dc21d406f895600140378049015a3d7c0458e330b5603bc00680bf1a8902b685885c88093001402480ac808f011c0888020808f011c0808020808f12bc2558005001e045c75990e10b560624254821b008e02b40c98428814b38b469f80a51c6d001600784ad000e00742928005002a3cbc00b4003800603bc31d916a814712b4010409b8106009201cc0b71c7d002e00584b710be0082005c4b70042002c32684ef037d002e32680bd078600e4412800b0a3e026c4308469014602c201cc0bd061e0ecc05e83c3001e00e407c809b8c9a002c27e851e807300e430e825b017a0f0c007864d01f2002c28f80b10bfe026a05ec4b70f0e008201cc039096e0c842e4808b0b5602f2060ce33017f029471e40bd896e33cc6ff8020807312dc04e800f000e005418a84b70072005a05dcd711c2a0a7c6ee40b79c8a13546d740b38dfa2cb2055c1b319a9007e1f9801e815311d400f40a5883e007a04fc421003d024e23c801e810f0fd400f402589ba009203cc43f004901d63198024808f17e4023406780ce0452037c0671d6501a606e856480c7003c043405f80ce027a01ec1a3003d00be215903a80430084017806f001e138c0128033007a169c11c802f0b06018c60a8319071d00f6029803309c6009431980750142008c00f805f007a003c0208539003a01a400a8f8b0ffe014437086db0dc61b74112821f07421a5433486eb0cd61bfc02d83e91e6207340858eb100f2051203ac4b9006501be858800680bf12a4019402f806612a4011801f00ea0274019802f000e017c2d380a50472005c01e806f0b62042403bc00f002901be77e807680bf0294011802f0a7a024c04585c9015500be03a809d006613cc037805f005e022c00e8529001e05ec543407580ea029601284e3004101d604e8033095201d4011853d014a024c05480530116172403780ab8b3639b2054c01d0b5e027427986491a42001c78285b10bbe43740748752814b030c201406f8b5600cc01184a9216202746c7806f003a16cc00f80cd041d01be2d58023003e08dc037408d811a007a019c0a50065001e0038bfa80a3001c0284069800e01a2052c00705a9028600388fe813b001c6014093800e104a045c0071b310226003881e810b001c4344081800e2bd203dc00716f901860038a5080bf001c50e405b800e2e02029c007181501060038b38807b001c5dd4033800e2faa017c0071669008600389a2803b001c6044017800e288200ac007151100364118eac800f00bc00381a70041001e0178015003a001c007800d006609bc0b8801701c900ce006800f002a00bc00e8007071e0f4a00bc5a7005d003600680170436005400e800f0c561dec36e80a1167e037c16b860709ca30a44924017802e18ac3bd86dd005e16942c690311f1a086c00e8007001e188c01190e12162045410380c5206e007c349861f026607d4755808d069e158a017c01d000e0054007838f0c46008487085ab1f0200bc3198437129a1ea4327800f01ed00be315877b003a003c54886dd003a3e2c711402180420034315877b003a014c4c84021801a12a47ea803c802b005400b801d004600bc00f85af0042363c4024021802e0084007801d006635b42d786f70f5608dc30e825b0081005600b8021003a00cc2d78023005e0052020c0411fe10056131826f0046005c00f801d0b260f8c6c78014806712e400e8021046e086c315877b0dba003c0068033124a3c9c4a74033801e18ac3bd86dd09ca037a010c023002e0084019801d005e0034269803d801a003c09640338042005c315877b0dba0074003800f001a096c01e803306520c443498d6d02a2056c139834d06de0bcc2cc8a4a806716bc8288032807b003400e824a806700cc01e404187220074003800d044d00f600e801704b61874011802f000e403c781837102620ae440e83ae8067005c12d81511e05008600b801d004600bc00f85af01fa34540fb8071082a18f4049903b0029007600e800d001e00cc020801d801e188c09e90e10b5642c410d809f0e6e00f45434007801a016c00b801d004218ac3bd87590dba001c311813d013e086c2bf805f0e6e003c521405f801e3e2c5438a851502408c4db4053801e1b74272806c803b007402983fd163a13944ac4053803a003c8c14021984a009400e800f00c218aa00ec017001e12d425c84a900420074412800f002e12a425c84b50042007400690e10495008631c8171073240ea003c017070a0c54315877b0dda001c02f821b004216bc1ea81e704fe3e940a983910df6014a010c021001a02aa02fc0210c56) (ReplayFast.packedGroup 6 0x7401080050002004c004825b001a4394170800307fe44b401985ce80070024000825b001a001413c90e502e2000c02b8006800700340098009001e02d40dd81350262000c02d85730f56101c0164007801201341b783711f2e316402740058046000401080050012003c0b5800700b600b2000c0050042008c0038001002a14e4004804d001e07ac005802d002201fc00d80270056020c0b58c810069001e004863502e201a40178006802b017c01180490046017c00c8017002a007c01c8c0103ae021c2d58d8f1b86038c02190cd0279007e00b801511f9006600b804511be00241ac80230061005e0118bef0012003c5d7885d010e0352008c009001e01d404c807f0059002e004800f034202e403a802c8013001401090730046002c85880210016006400b80290016004411b8009091a006400a80ed082e007c13d401780aa002a008c00b003215242d5800a8013002c00a801d000a008c00480491771002e0118037004a00f400e8009002e05040eb8011091a021c020803b0016372401f8e3a807700240248aec802300440028bae802300740118047006e009400b803b000a148c00481d7158a2ee4195810701261d3c4fb84e50022086c3288976808f009400e80230012005c0eb8141007600dc023800b00b217e40258ac5175e148c0838d971b923ca48b78042802f005c010800511bd005e01d801d0046002401b848d010e008447a88b30a46041c446801711fa01260498000802f011c00585a9002d00ee0118037004a00f400e800f146600ec004800f03ae01040028a68808305042468087024636446c1803f80a2105a01bc023006d00ee010889e806f00dc01e802111f100de012803d003a2b9c01b8005176900de0598008804b00940028044804b00940108040804b00ec01e801d0246123401b802509c2008c043805d1b2100f6011805300420014024800d007e18ec04a806100e600f2030c049001a00fc31d8ed080a701840068013003a000404980210086014c6e44061803a017e011800880bb15ac4fc808e800f42b400340138026001a02dc57b000d000e00184c680b33b1c003405780063e62029c003029d01460018ff2809b1864003404b8c2e001a024c615000d011e3218006808b000c5aa4043800607d2020c00311a500fe31880068077000c556403980062dfa01bc00316e900960018b66803f000c27f4001800e12ec00384bf000e000400f8005004a15ac30a90f70c61009600380050ad612dc0128a8f0276391200fc007000200942c38a8f1046391400284b70275000671b80571c8e38b407180431e3e00dc81d826f04e235c41348dc51b2603246ee80bb1c2a00fc000819b0596043c00f80a6804b00ec0118005004a15ac0524025800e12dc0018005007237140a081f51fe6011c0c580ab004900e6011803b0282317c07880e31f7a12842b584a5007100ee00384bb000e050401d80450f8238540218d71207603240028d931c5a00fc723858704d209bc02e80011bba38dc0ff810f0596427c1ed801f0236092201dc007095a001c0a08ced096e12ec0b5907b019e163c7234037800e001425d8059015e40ea018c00903ae138401884e5028216ac01d8007000616ac2c7807d00ca42745ca80f501e207d44a185fb1d560232004c007097e001c0018009000a2ea44768ec50b2a2b54839812301210026007800317d200dc5ef8b6714ee214c0048a0701960bec86486ff0ed233341dc8e7905b602a409f868d1e5e148c29285c4801332ac0044037801229dc5f48857030a00dc1188a07003215145f2821b02c100de0018b6710ae0bec0be8a068013000c4c58b670042000c0fa8003000a41dc01b8fe109ca2ea45f08be910ae01b437186dd0cd61bfc0a58145199a00240918a0715aa34540164037800641dc002854b008200dc6e14041800a012a01bc08709ca2ea2010c4bf000d007625b80068033163c0034017800e004c0e08e3a8007001c00184bb003212fc7504003800e12fc00b801904e2000c25b864707ae00dc1e74019800e005c2c380030976006425f80050096038a00bc007000612ec00c84bf193e3d4462985fb002e007401084f9049a150476e85bf03560482010c007097612fc18f903b000e00841df8c53193e005c2fc8f51000612ec00c84bf0c8e06ac07584370b7d0086003801d002e314c2fd8f51193e000c25d8019097e191c1e8863f0a8206ac2df80ea803b001c7a88003097612fc25b80051d3e105c78f80e2802f001c7a88c9f000612fc25b8647062a2124035875e8007001c00b8c9f070e12ec25f80050c8e31540888003003a03fc22f907901c500760038017097612fc088800318aa0014061841701c5005e0038647097e45ac0178007003a001425d85870c5a005c00c80e322a6105200ec007002e12fc0028c490161005e00384bb097e191c8b58096801b161c003400b8b2a001e024800f000e002c002800d01122d540308023008201ec010818501020cb400e90b1013a060c30780870b6614a4095801680830054003403180fe026a00bc00721c206142d58005006201e48588d8f0a3900560028066801b01040108007010a005c00a805f027a014c10d8f270dc2106417d82a10039001e0108077000e0d1c028400780820134003832d023e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32548 : (runProg 6 (evenMask 217) (s32548,get4 s32548 0) p32548).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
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
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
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
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h74 h84 h92 h93 h102 h104 h106 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u74 Z2166 74) 106) 108)
  have u110 := (R u108 (R u106 (R u74 Z2175 74) 106) 108)
  have u98 := (R u108 (R u106 (R u74 Z2177 74) 106) 108)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s32548 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4400 u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z817 1),Z5293,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,(R (R Z5867 u63 63) u127 127),Z1790,Z1790⟩,⟨(R u121 Z2960 121),(R Z7641 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4750 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,(R (R Z5411 u63 63) u127 127),Z1032,Z1032⟩,⟨(R Z2054 u38 38),Z6304,(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3375⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z4921,(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨(R Z1203 u20 20),(R (R (R Z5531 u63 63) u93 93) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2440,Z6600,Z2440,Z2440⟩,Z3616⟩,⟨⟨Z652,Z5036,Z652,Z652⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5652 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2698,Z7189,Z2698,Z2698⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4465 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,(R (R Z5312 u63 63) u127 127),Z882,Z882⟩,⟨Z1825,(R Z6012 u104 104),Z1825,Z1825⟩,⟨(R Z3069 u127 127),(R (R Z7734 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4799 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5434,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 Z2224 108),Z6376,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3437⟩,⟨⟨Z500,Z4944,Z500,Z500⟩,⟨(R u84 Z1226 84),(R (R Z5573 u93 93) u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2507,(R Z6688 u104 104),Z2507,Z2507⟩,Z3665⟩,⟨⟨(R u7 Z716 7),(R (R Z5055 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1577 u63 63),(R Z5792 u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7292 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4618 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z915,(R Z5338 u93 93),Z915,Z915⟩,⟨Z1908,Z6100,Z1908,Z1908⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z7756 u28 28) u92 92),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4824 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1126,Z5478,Z1126,Z1126⟩,⟨(R u108 Z2285 108),Z6448,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3505⟩,⟨⟨Z546,Z4963,Z546,Z546⟩,⟨(R u121 Z1276 121),Z5592,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2607 u98 98) u122 122),(R (R Z6845 u28 28) u92 92),(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,Z3756⟩,⟨⟨Z754,Z5215,Z754,Z754⟩,⟨Z1635,(R Z5819 u117 117),Z1635,Z1635⟩,⟨Z2848,(R (R (R Z7445 u28 28) u92 92) u98 98),Z2848,Z2848⟩,Z4206⟩⟩,⟨⟨⟨Z141,(R Z4709 u117 117),Z141,Z141⟩,⟨(R u84 Z999 84),Z5384,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1995 7),Z6236,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3326,(R (R Z7801 u52 52) u98 98),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4882 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R Z5499 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6524,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3568⟩,⟨⟨Z602,Z4984,Z602,Z602⟩,⟨(R Z1364 u28 28),(R Z5634 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2647,Z6920,Z2647,Z2647⟩,Z3823⟩,⟨⟨Z787,Z5242,Z787,Z787⟩,⟨(R u65 Z1698 65),(R (R Z5846 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2917,(R (R (R Z7529 u28 28) u52 52) u92 92),Z2917,Z2917⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4418 u63 63) u93 93) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z5298,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1797,Z1797⟩,⟨(R u57 Z3020 57),(R Z7671 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z269 u38 38),Z4778,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1046,(R (R Z5417 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u57 Z2099 57),Z6324,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3382⟩,⟨⟨(R u74 Z480 74),Z4925,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R Z1207 u20 20),(R (R Z5555 u93 93) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2451 u127 127),(R Z6628 u98 98),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3632⟩,⟨⟨(R u46 Z667 46),Z5040,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u126 Z1544 126),(R (R Z5679 u63 63) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u84 Z2702 84),(R (R Z7217 u28 28) u92 92),(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4478,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z891 84),Z5320,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1854,Z6040,Z1854,Z1854⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7740 u28 28) u92 92),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4806,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1107,(R Z5439 u117 117),Z1107,Z1107⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6396 u52 52),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3446⟩,⟨⟨Z518,Z4949,Z518,Z518⟩,⟨Z1235,(R (R Z5577 u93 93) u117 117),Z1235,Z1235⟩,⟨(R u57 Z2518 57),Z6757,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3689⟩,⟨⟨(R u7 Z723 7),Z5195,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1585,(R (R Z5801 u63 63) u127 127),Z1585,Z1585⟩,⟨(R u126 Z2813 126),(R (R Z7322 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4074⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4636 u117 117),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z938 u20 20),Z5345,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R u102 (R Z1972 u98 98) 102) u104 104) u110 110),Z6184,(R (R (R u102 (R Z1972 u98 98) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u98 98) 102) u104 104) u110 110)⟩,⟨(R u126 Z3304 126),(R (R (R Z7762 u28 28) u92 92) u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z334,Z4832,Z334,Z334⟩,⟨(R u7 Z1132 7),Z5485,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2293 108),(R Z6464 u98 98),(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3524⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4970 u93 93),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R (R Z1309 u10 10) u28 28) u30 30),(R (R Z5597 u63 63) u127 127),(R (R (R Z1309 u10 10) u28 28) u30 30),(R (R (R Z1309 u10 10) u28 28) u30 30)⟩,⟨(R (R Z2612 u98 98) u122 122),Z6849,(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,Z3775⟩,⟨⟨Z765,Z5219,Z765,Z765⟩,⟨Z1646,(R (R Z5827 u63 63) u127 127),Z1646,Z1646⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R (R Z7451 u28 28) u52 52) u92 92),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4253⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4732 u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1006 84),(R (R Z5389 u63 63) u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2018 71),Z6252,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3335,(R Z7821 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R Z386 u104 104),Z4886,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1171 71),(R Z5503 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2401,(R (R Z6544 u28 28) u92 92),Z2401,Z2401⟩,Z3579⟩,⟨⟨Z618,Z4988,Z618,Z618⟩,⟨Z1381,Z5638,Z1381,Z1381⟩,⟨Z2656,Z6965,Z2656,Z2656⟩,Z3827⟩,⟨⟨Z798,Z5249,Z798,Z798⟩,⟨Z1715,(R (R Z5851 u63 63) u127 127),Z1715,Z1715⟩,⟨(R Z2928 u104 104),(R (R (R Z7589 u28 28) u92 92) u98 98),(R Z2928 u104 104),(R Z2928 u104 104)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4423,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R Z5302 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1813,Z5972,Z1813,Z1813⟩,⟨(R u57 Z3033 57),(R (R (R Z7689 u28 28) u92 92) u98 98),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4785 u93 93),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5424 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2207,(R Z6344 u52 52),Z2207,Z2207⟩,Z3388⟩,⟨⟨(R u106 (R u74 Z484 74) 106),Z4934,(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,⟨(R u84 Z1215 84),(R Z5561 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u46 Z2458 46),(R Z6648 u52 52),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3641⟩,⟨⟨(R u74 Z689 74),(R (R Z5046 u63 63) u127 127),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1553,(R (R Z5697 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u84 Z2708 84),(R (R Z7250 u28 28) u92 92),(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4502,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z5325,Z897,Z897⟩,⟨Z1885,Z6056,Z1885,Z1885⟩,⟨(R (R Z3119 u92 92) u122 122),(R (R (R (R Z7746 u28 28) u52 52) u92 92) u98 98),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z4810,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,Z5449,Z1114,Z1114⟩,⟨(R u108 Z2274 108),(R (R Z6412 u28 28) u92 92),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3472⟩,⟨⟨Z531,Z4953,Z531,Z531⟩,⟨(R u57 Z1245 57),(R (R Z5582 u93 93) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2542 121),(R Z6791 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3694⟩,⟨⟨(R u71 Z739 71),Z5203,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1604 u127 127),Z5808,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2825,(R (R Z7359 u28 28) u92 92),Z2825,Z2825⟩,Z4102⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4668,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,Z5350,Z943,Z943⟩,⟨Z1977,Z6200,Z1977,Z1977⟩,⟨Z3317,(R Z7769 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z339 7),Z4836,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z5490 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z2302 46),Z6484,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3545⟩,⟨⟨(R u108 (R u74 Z576 74) 108),(R Z4974 u93 93),(R u108 (R u74 Z576 74) 108),(R u108 (R u74 Z576 74) 108)⟩,⟨(R u74 Z1320 74),(R Z5621 u117 117),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R Z2634 u52 52),(R (R Z6861 u52 52) u98 98),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3784⟩,⟨⟨Z774,(R Z5230 u93 93),Z774,Z774⟩,⟨(R Z1655 u92 92),(R Z5832 u117 117),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2876 u127 127),(R (R Z7466 u52 52) u98 98),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4308⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4737 u93 93),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1015 84),Z5398,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2023 71),Z6268,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3351,(R (R Z7848 u52 52) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4890 u117 117),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1177,(R Z5509 u93 93),Z1177,Z1177⟩,⟨Z2423,(R (R (R Z6564 u28 28) u52 52) u92 92),Z2423,Z2423⟩,Z3594⟩,⟨⟨Z625,(R (R Z5001 u63 63) u127 127),Z625,Z625⟩,⟨(R Z1389 u92 92),(R (R Z5642 u63 63) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2662,(R (R (R Z6996 u28 28) u92 92) u104 104),Z2662,Z2662⟩,Z3833⟩,⟨⟨Z805,Z5280,Z805,Z805⟩,⟨Z1765,(R Z5857 u117 117),Z1765,Z1765⟩,⟨(R u57 Z2941 57),(R (R Z7594 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4455 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,(R Z5308 u117 117),Z859,Z859⟩,⟨Z1817,Z5988,Z1817,Z1817⟩,⟨(R u121 Z3048 121),(R (R (R Z7695 u28 28) u52 52) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u102 Z293 102),Z4793,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1077,(R Z5428 u93 93),Z1077,Z1077⟩,⟨(R u108 Z2220 108),Z6360,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3427⟩,⟨⟨Z493,(R Z4938 u93 93),Z493,Z493⟩,⟨(R u84 Z1221 84),(R Z5566 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2486 108),(R Z6668 u52 52),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3649⟩,⟨⟨(R u7 Z707 7),(R Z5051 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1558,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1558,Z1558⟩,⟨(R u84 Z2712 84),(R (R Z7256 u28 28) u92 92),(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4511 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z904 84),(R Z5333 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1897,Z6076,Z1897,Z1897⟩,⟨(R u126 Z3199 126),(R (R Z7751 u28 28) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4819 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1121,Z5474,Z1121,Z1121⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6428,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3498⟩,⟨⟨Z541,Z4959,Z541,Z541⟩,⟨(R u57 Z1254 57),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2560,(R (R (R Z6840 u28 28) u92 92) u98 98),Z2560,Z2560⟩,Z3722⟩,⟨⟨(R u71 Z746 71),(R Z5208 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5815 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2831,(R Z7418 u104 104),Z2831,Z2831⟩,Z4112⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4688,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z950 84),Z5358,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1987 7),(R Z6216 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3321,(R Z7777 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z343 7),(R Z4845 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R Z5495 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2342 u105 105) u110 110),Z6500,(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,Z3551⟩,⟨⟨(R u74 Z583 74),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1341,Z5629,Z1341,Z1341⟩,⟨Z2643,Z6903,Z2643,Z2643⟩,Z3803⟩,⟨⟨Z779,(R (R (R Z5234 u63 63) u93 93) u127 127),Z779,Z779⟩,⟨Z1659,Z5838,Z1659,Z1659⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7510 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4746,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5403,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2047,(R Z6288 u52 52),Z2047,Z2047⟩,Z3357⟩,⟨⟨(R u65 Z427 65),(R (R Z4897 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1196,(R Z5524 u93 93),Z1196,Z1196⟩,⟨Z2428,Z6580,Z2428,Z2428⟩,Z3611⟩,⟨⟨Z647,Z5030,Z647,Z647⟩,⟨Z1393,(R Z5648 u117 117),Z1393,Z1393⟩,⟨Z2693,(R Z7020 u52 52),Z2693,Z2693⟩,Z3858⟩,⟨⟨Z809,(R Z5288 u117 117),Z809,Z809⟩,⟨Z1782,(R (R Z5861 u63 63) u127 127),Z1782,Z1782⟩,⟨(R u121 Z2954 121),(R Z7616 u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4368 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4402 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z5294 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,(R (R Z5868 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u121 Z2962 121),(R (R Z7649 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4768,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1038,(R Z5413 u117 117),Z1038,Z1038⟩,⟨Z2055,Z6308,Z2055,Z2055⟩,Z3376⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z4922,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R Z1204 u20 20),(R Z5551 u93 93),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R Z2448 u127 127),(R Z6604 u98 98),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3617⟩,⟨⟨Z654,Z5037,Z654,Z654⟩,⟨(R u126 Z1539 126),Z5674,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u84 Z2699 84),(R (R Z7192 u28 28) u92 92),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4467 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,(R Z5313 u93 93),Z883,Z883⟩,⟨Z1831,Z6020,Z1831,Z1831⟩,⟨Z3071,(R (R (R Z7736 u28 28) u92 92) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z309 7),Z4800,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5436,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u108 Z2225 108),Z6380,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3441⟩,⟨⟨Z503,Z4945,Z503,Z503⟩,⟨(R u84 Z1227 84),(R Z5574 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2509 57),(R Z6704 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3666⟩,⟨⟨(R u7 Z719 7),(R (R Z5056 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1578 u63 63),(R (R Z5795 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7294,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4063⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4624,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,(R (R (R Z5339 u63 63) u93 93) u127 127),Z917,Z917⟩,⟨(R Z1923 u117 117),Z6172,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3301 126),(R (R (R Z7757 u28 28) u52 52) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4825 u63 63) u93 93) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1127,Z5479,Z1127,Z1127⟩,⟨(R u108 Z2286 108),Z6452,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3517⟩,⟨⟨Z551,(R (R Z4965 u63 63) u127 127),Z551,Z551⟩,⟨(R u121 Z1277 121),Z5593,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2608 u122 122),(R (R (R Z6846 u28 28) u52 52) u92 92),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3757⟩,⟨⟨Z758,Z5216,Z758,Z758⟩,⟨Z1640,Z5821,Z1640,Z1640⟩,⟨(R Z2850 u63 63),(R (R Z7446 u28 28) u92 92),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4224⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4716 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1000 84),Z5385,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1996 7),Z6240,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3327,(R (R Z7806 u52 52) u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z365 71),Z4883,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),Z5500,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6528 u52 52),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3569⟩,⟨⟨Z606,Z4985,Z606,Z606⟩,⟨(R Z1365 u28 28),Z5635,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2648,(R (R Z6949 u28 28) u92 92),Z2648,Z2648⟩,Z3824⟩,⟨⟨Z788,(R Z5243 u117 117),Z788,Z788⟩,⟨(R u65 Z1701 65),(R Z5848 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2925 u104 104),(R (R Z7568 u28 28) u92 92),(R Z2925 u104 104),(R Z2925 u104 104)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z845 65),(R Z5299 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1803,(R (R Z5872 u63 63) u127 127),Z1803,Z1803⟩,⟨(R u57 Z3021 57),Z7672,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4780 u117 117),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1049,(R Z5418 u93 93),Z1049,Z1049⟩,⟨(R Z2105 u42 42),Z6328,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3384⟩,⟨⟨(R u106 (R u74 Z481 74) 106),Z4928,(R u106 (R u74 Z481 74) 106),(R u106 (R u74 Z481 74) 106)⟩,⟨(R Z1208 u20 20),(R Z5557 u93 93),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2452 u127 127),Z6632,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3633⟩,⟨⟨(R u74 Z679 74),(R (R Z5041 u63 63) u127 127),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u126 Z1545 126),(R (R Z5686 u63 63) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2703,Z7227,Z2703,Z2703⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4486,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z892 84),Z5321,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u108 Z1864 108),Z6044,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R Z7741 u28 28) u92 92) u98 98),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4807,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1108,Z5440,Z1108,Z1108⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6400,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3469⟩,⟨⟨Z519,Z4950,Z519,Z519⟩,⟨(R u57 Z1239 57),(R Z5578 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2524 57),(R (R Z6769 u28 28) u92 92),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3690⟩,⟨⟨(R u7 Z725 7),Z5196,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5802,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7341 u52 52),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z4086⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4645 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),Z5346,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z6188,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u126 Z3305 126),(R (R (R Z7766 u28 28) u52 52) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4833,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R (R Z5487 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2295,Z6468,Z2295,Z2295⟩,Z3528⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z4971 u93 93),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5618,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2613,(R Z6851 u104 104),Z2613,Z2613⟩,Z3776⟩,⟨⟨Z769,Z5220,Z769,Z769⟩,⟨Z1652,(R Z5828 u117 117),Z1652,Z1652⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7452 u28 28) u92 92),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4255⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4734,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1008 84),Z5390,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2019 71),(R (R Z6256 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3337,(R (R Z7825 u52 52) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z387,Z4887,Z387,Z387⟩,⟨(R u71 Z1172 71),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2402,(R (R Z6548 u28 28) u92 92),Z2402,Z2402⟩,Z3589⟩,⟨⟨Z620,Z4989,Z620,Z620⟩,⟨Z1384,(R Z5639 u117 117),Z1384,Z1384⟩,⟨Z2658,(R (R Z6972 u28 28) u92 92),Z2658,Z2658⟩,Z3829⟩,⟨⟨Z800,(R Z5254 u117 117),Z800,Z800⟩,⟨Z1728,(R (R Z5852 u63 63) u127 127),Z1728,Z1728⟩,⟨(R Z2929 u104 104),(R (R Z7590 u28 28) u92 92),(R Z2929 u104 104),(R Z2929 u104 104)⟩,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4424,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R Z5303 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,Z5976,Z1814,Z1814⟩,⟨(R u57 Z3034 57),(R (R Z7690 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u102 Z289 102),Z4786,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5425 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2210 u44 44),Z6348,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3390⟩,⟨⟨(R u106 (R u74 Z485 74) 106),Z4935,(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨Z1217,(R (R Z5562 u93 93) u117 117),Z1217,Z1217⟩,⟨Z2463,Z6652,Z2463,Z2463⟩,Z3642⟩,⟨⟨(R u74 Z695 74),(R Z5047 u117 117),(R u74 Z695 74),(R u74 Z695 74)⟩,⟨Z1554,(R Z5698 u117 117),Z1554,Z1554⟩,⟨Z2709,(R (R (R Z7252 u28 28) u92 92) u104 104),Z2709,Z2709⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4506,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z901 84),(R (R Z5326 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1888,Z6060,Z1888,Z1888⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R (R Z7747 u28 28) u92 92) u98 98),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4812 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1116,(R Z5450 u117 117),Z1116,Z1116⟩,⟨(R u108 Z2277 108),Z6416,(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3475⟩,⟨⟨Z535,Z4954,Z535,Z535⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2547 121),(R (R Z6808 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3696⟩,⟨⟨(R u71 Z740 71),Z5205,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5809,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2826,(R (R (R Z7360 u28 28) u52 52) u92 92),Z2826,Z2826⟩,(R Z4105 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4669 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z945 84),(R (R Z5351 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1981 7),(R Z6204 u98 98),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3318,(R (R Z7771 u98 98) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4837 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),Z5491,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 Z2304 46),(R Z6488 u52 52),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3546⟩,⟨⟨Z577,(R (R Z4975 u93 93) u117 117),Z577,Z577⟩,⟨(R u74 Z1322 74),Z5622,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R Z2635 u52 52),(R Z6867 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3786⟩,⟨⟨Z775,(R (R Z5231 u93 93) u117 117),Z775,Z775⟩,⟨Z1656,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1656,Z1656⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7472 u52 52),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4309 u63 63) u127 127)⟩⟩,⟨⟨⟨Z189,Z4738,Z189,Z189⟩,⟨(R (R u84 Z1017 84) u92 92),Z5400,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z2024 u104 104),Z6272,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3352,(R Z7852 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4891,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1182,(R Z5515 u93 93),Z1182,Z1182⟩,⟨(R Z2425 u63 63),(R (R Z6568 u28 28) u92 92),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3608⟩,⟨⟨Z629,Z5023,Z629,Z629⟩,⟨(R Z1390 u92 92),(R Z5643 u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2663,(R (R Z6998 u28 28) u92 92),Z2663,Z2663⟩,Z3835⟩,⟨⟨Z806,(R Z5281 u117 117),Z806,Z806⟩,⟨Z1771,(R Z5858 u117 117),Z1771,Z1771⟩,⟨(R u57 Z2946 57),(R (R (R Z7595 u28 28) u52 52) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4457,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R (R (R Z5309 u63 63) u117 117) u127 127),Z864,Z864⟩,⟨Z1818,(R (R Z5992 u28 28) u92 92),Z1818,Z1818⟩,⟨(R u121 Z3058 121),(R (R Z7696 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z294,Z4794,Z294,Z294⟩,⟨Z1079,(R Z5429 u93 93),Z1079,Z1079⟩,⟨(R u108 Z2221 108),(R (R Z6364 u28 28) u92 92),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3428⟩,⟨⟨Z496,Z4939,Z496,Z496⟩,⟨Z1223,(R Z5570 u93 93),Z1223,Z1223⟩,⟨(R u108 Z2487 108),Z6672,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3651⟩,⟨⟨(R u7 Z710 7),(R Z5052 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1559,(R (R Z5706 u63 63) u127 127),Z1559,Z1559⟩,⟨Z2713,(R Z7263 u52 52),Z2713,Z2713⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4512 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z905 84),(R Z5334 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1898 102),Z6080,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u126 Z3201 126),(R (R (R Z7752 u28 28) u52 52) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4820 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1123,Z5475,Z1123,Z1123⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6432 u104 104),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3500⟩,⟨⟨Z543,Z4960,Z543,Z543⟩,⟨(R u121 Z1265 121),Z5589,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2570,(R (R Z6841 u28 28) u92 92),Z2570,Z2570⟩,Z3742⟩,⟨⟨(R u71 Z748 71),Z5209,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5816 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2832,(R (R Z7424 u28 28) u92 92),Z2832,Z2832⟩,(R (R Z4117 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4691 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z952 84),Z5360,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1990 7),Z6224,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3322,(R Z7780 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z344 7),Z4846,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),Z5496,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2344 u105 105) u110 110),Z6508,(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,Z3563⟩,⟨⟨(R u108 (R u74 Z587 74) 108),Z4979,(R u108 (R u74 Z587 74) 108),(R u108 (R u74 Z587 74) 108)⟩,⟨Z1355,(R (R Z5631 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2644,Z6905,Z2644,Z2644⟩,Z3805⟩,⟨⟨Z780,Z5235,Z780,Z780⟩,⟨(R u1 Z1663 1),(R Z5839 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7520 u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4313 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4747 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5406,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z2050,Z6292,Z2050,Z2050⟩,Z3359⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1197,(R Z5525 u93 93),Z1197,Z1197⟩,⟨Z2429,(R Z6584 u104 104),Z2429,Z2429⟩,Z3613⟩,⟨⟨(R Z649 u93 93),(R Z5032 u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1461,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1461,Z1461⟩,⟨Z2694,(R Z7036 u52 52),Z2694,Z2694⟩,Z3859⟩,⟨⟨Z810,Z5289,Z810,Z810⟩,⟨Z1787,(R (R Z5862 u63 63) u127 127),Z1787,Z1787⟩,⟨(R u121 Z2955 121),(R (R Z7625 u52 52) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4374 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4412 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z825 1),Z5296,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1792,(R Z5869 u117 117),Z1792,Z1792⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u122 122),(R (R (R Z7650 u28 28) u52 52) u92 92),(R (R u121 (R Z2964 u105 105) 121) u122 122),(R (R u121 (R Z2964 u105 105) 121) u122 122)⟩⟩,⟨⟨Z247,Z4769,Z247,Z247⟩,⟨Z1041,(R (R (R Z5414 u63 63) u117 117) u127 127),Z1041,Z1041⟩,⟨(R u57 Z2095 57),(R (R Z6312 u28 28) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3378⟩,⟨⟨(R u74 Z478 74),(R Z4923 u93 93),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R Z1205 u20 20),(R Z5552 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2449,(R (R Z6612 u98 98) u104 104),Z2449,Z2449⟩,Z3619⟩,⟨⟨(R u46 Z656 46),(R Z5038 u117 117),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u126 Z1541 126),(R Z5676 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2700,Z7203,Z2700,Z2700⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4468 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z5314,Z884,Z884⟩,⟨(R u108 Z1852 108),(R Z6024 u52 52),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z7738 u28 28) u92 92),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4801,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1103,Z5437,Z1103,Z1103⟩,⟨Z2233,(R Z6384 u104 104),Z2233,Z2233⟩,Z3443⟩,⟨⟨Z514,Z4946,Z514,Z514⟩,⟨Z1228,(R Z5575 u93 93),Z1228,Z1228⟩,⟨(R u57 Z2512 57),Z6708,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3668⟩,⟨⟨(R u7 Z720 7),Z5193,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1579 u63 63),Z5796,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2809 126),(R (R Z7297 u28 28) u92 92),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4064⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4628,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z932,Z5340,Z932,Z932⟩,⟨(R u102 Z1960 102),Z6176,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 Z3302 126),(R (R (R Z7760 u28 28) u92 92) u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4826,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1128,(R (R Z5480 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u108 Z2287 108),(R (R Z6456 u28 28) u92 92),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3519⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R Z4966 u93 93),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R Z1282 u93 93),(R Z5594 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2610 u98 98) u122 122),(R (R Z6847 u28 28) u92 92),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,Z3762⟩,⟨⟨Z759,Z5217,Z759,Z759⟩,⟨Z1641,(R (R Z5822 u63 63) u127 127),Z1641,Z1641⟩,⟨(R Z2851 u63 63),(R (R (R Z7448 u28 28) u92 92) u104 104),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4248⟩⟩,⟨⟨⟨Z163,(R (R (R Z4719 u63 63) u117 117) u127 127),Z163,Z163⟩,⟨(R u84 Z1002 84),Z5387,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1997 7),Z6244,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3328,(R (R (R Z7810 u52 52) u98 98) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z366 71),Z4884,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),Z5501,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6532,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3570⟩,⟨⟨Z609,Z4986,Z609,Z609⟩,⟨Z1378,Z5636,Z1378,Z1378⟩,⟨Z2649,(R Z6957 u52 52),Z2649,Z2649⟩,Z3825⟩,⟨⟨Z794,Z5244,Z794,Z794⟩,⟨(R u65 Z1704 65),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2926,(R (R Z7578 u28 28) u92 92),Z2926,Z2926⟩,Z4335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z847 65),Z5300,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1805,Z5956,Z1805,Z1805⟩,⟨(R u57 Z3022 57),(R Z7687 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4783 u63 63) u127 127),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1070 u93 93),(R Z5422 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2189,(R Z6332 u104 104),Z2189,Z2189⟩,Z3385⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z4932,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R u84 Z1209 84),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2453 u127 127),(R Z6636 u104 104),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3635⟩,⟨⟨Z680,(R Z5043 u117 117),Z680,Z680⟩,⟨(R u126 Z1546 126),Z5691,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u84 Z2705 84),(R (R Z7248 u28 28) u92 92),(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4490,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z894 84),Z5322,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1867 u98 98) u104 104),Z6048,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u108 Z3105 108),(R (R (R (R Z7743 u28 28) u92 92) u98 98) u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u71 Z319 71),Z4808,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1110,(R (R Z5442 u63 63) u127 127),Z1110,Z1110⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6404,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3470⟩,⟨⟨Z522,(R (R Z4951 u63 63) u127 127),Z522,Z522⟩,⟨(R u57 Z1242 57),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2535 121),(R (R Z6783 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3691⟩,⟨⟨(R u71 Z733 71),Z5199,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5805,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 Z2816 126),(R (R Z7355 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4098⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4646 u63 63) u127 127),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z941 u20 20),Z5347,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),Z6192,(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,⟨(R u126 Z3306 126),(R (R Z7767 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4834 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),Z5488,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z2296 46),Z6472,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3530⟩,⟨⟨(R u74 Z573 74),(R Z4972 u93 93),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z5619,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2626,Z6853,Z2626,Z2626⟩,Z3780⟩,⟨⟨Z770,(R (R Z5221 u63 63) u127 127),Z770,Z770⟩,⟨(R Z1653 u92 92),Z5829,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R Z2874 u117 117),(R Z7459 u52 52),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4261⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4735,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1009 84),(R (R Z5396 u63 63) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2021 71),Z6260,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3339,(R Z7832 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4888 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R (R Z5507 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2403,(R (R (R Z6552 u28 28) u92 92) u104 104),Z2403,Z2403⟩,Z3591⟩,⟨⟨Z621,(R (R Z4990 u63 63) u127 127),Z621,Z621⟩,⟨Z1385,Z5640,Z1385,Z1385⟩,⟨Z2660,(R Z6980 u52 52),Z2660,Z2660⟩,Z3830⟩,⟨⟨Z803,(R (R Z5257 u63 63) u127 127),Z803,Z803⟩,⟨(R (R Z1734 u38 38) u42 42),Z5854,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R Z2930 u104 104),(R (R Z7591 u28 28) u92 92),(R Z2930 u104 104),(R Z2930 u104 104)⟩,(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4434,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z5304,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,Z5980,Z1815,Z1815⟩,⟨(R u121 Z3046 121),(R (R (R Z7692 u28 28) u92 92) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u102 Z291 102),Z4790,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5426 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2213 u44 44),Z6352,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3422⟩,⟨⟨(R u106 (R u74 Z486 74) 106),(R (R Z4936 u63 63) u127 127),(R u106 (R u74 Z486 74) 106),(R u106 (R u74 Z486 74) 106)⟩,⟨(R u84 Z1219 84),(R Z5563 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u46 Z2469 46),(R Z6656 u104 104),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3644⟩,⟨⟨(R Z702 u110 110),Z5048,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1555,Z5699,Z1555,Z1555⟩,⟨(R u84 Z2710 84),(R (R Z7254 u28 28) u92 92),(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z4020⟩⟩,⟨⟨⟨Z35,(R (R Z4509 u63 63) u127 127),Z35,Z35⟩,⟨(R u84 Z902 84),(R Z5327 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1893 u38 38),(R (R Z6064 u28 28) u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 Z3195 126),(R (R Z7748 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4817 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1118,Z5451,Z1118,Z1118⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z6420 u98 98),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3488⟩,⟨⟨Z538,Z4957,Z538,Z538⟩,⟨(R u57 Z1250 57),(R Z5584 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2548 121),(R (R Z6829 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3706⟩,⟨⟨(R u71 Z742 71),Z5206,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,(R (R Z5810 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2828,(R (R Z7401 u28 28) u92 92),Z2828,Z2828⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4670 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z947 84),Z5354,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1984 7),Z6208,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3319,(R Z7773 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z341 7),Z4842,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),(R (R Z5493 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2310,Z6492,Z2310,Z2310⟩,Z3547⟩,⟨⟨(R u108 Z579 108),(R Z4976 u93 93),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u74 Z1331 74),(R (R Z5624 u63 63) u127 127),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R Z2637 u52 52),(R (R Z6876 u52 52) u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3789⟩,⟨⟨Z776,(R Z5232 u93 93),Z776,Z776⟩,⟨(R Z1657 u92 92),(R (R Z5836 u63 63) u127 127),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2878,(R (R Z7491 u28 28) u92 92),Z2878,Z2878⟩,(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4739,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5401,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2036,(R Z6276 u104 104),Z2036,Z2036⟩,Z3353⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4893 u63 63) u127 127),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1184,(R Z5519 u93 93),Z1184,Z1184⟩,⟨(R Z2426 u63 63),(R Z6572 u98 98),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3609⟩,⟨⟨Z632,(R Z5025 u117 117),Z632,Z632⟩,⟨(R Z1391 u92 92),(R (R Z5646 u63 63) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2664,(R (R (R Z6999 u28 28) u52 52) u92 92),Z2664,Z2664⟩,Z3840⟩,⟨⟨Z807,Z5283,Z807,Z807⟩,⟨Z1773,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1773,Z1773⟩,⟨(R u57 Z2947 57),(R (R Z7596 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4460,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z871,Z5310,Z871,Z871⟩,⟨Z1819,Z5996,Z1819,Z1819⟩,⟨(R u121 Z3059 121),(R Z7716 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4796,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1082,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1082,Z1082⟩,⟨(R u108 Z2222 108),Z6368,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3430⟩,⟨⟨Z497,Z4940,Z497,Z497⟩,⟨Z1224,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1224,Z1224⟩,⟨(R u108 Z2499 108),(R Z6680 u104 104),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3661⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1564,(R (R Z5707 u63 63) u127 127),Z1564,Z1564⟩,⟨Z2735,(R Z7273 u104 104),Z2735,Z2735⟩,(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4595,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z906 84),(R Z5335 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1899 102),(R Z6084 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u126 Z3203 126),(R (R Z7753 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4821 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1124,Z5476,Z1124,Z1124⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6440,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3501⟩,⟨⟨Z544,Z4961,Z544,Z544⟩,⟨(R u121 Z1270 121),Z5590,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6842 u28 28) u92 92),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3750⟩,⟨⟨(R u71 Z749 71),Z5210,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5817,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2837,Z7433,Z2837,Z2837⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4692 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R (R Z5362 u63 63) u127 127),Z969,Z969⟩,⟨(R u7 Z1992 7),(R Z6228 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3324,(R Z7788 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4848 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),Z5497,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2346 u105 105) u110 110),Z6512,(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,Z3564⟩,⟨⟨(R u108 Z590 108),Z4982,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1358,Z5632,Z1358,Z1358⟩,⟨Z2645,Z6906,Z2645,Z2645⟩,Z3806⟩,⟨⟨Z782,Z5240,Z782,Z782⟩,⟨(R u1 Z1666 1),Z5841,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z7526 u28 28) u92 92) u104 104),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4748,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R Z5407 u63 63) u127 127),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R Z2052 u38 38),Z6296,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3372⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R (R Z4902 u63 63) u127 127),(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨Z1198,(R (R Z5528 u93 93) u117 117),Z1198,Z1198⟩,⟨Z2432,Z6592,Z2432,Z2432⟩,Z3614⟩,⟨⟨(R Z650 u93 93),Z5034,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5650,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2695,Z7175,Z2695,Z2695⟩,Z3860⟩,⟨⟨Z811,(R (R Z5291 u63 63) u127 127),Z811,Z811⟩,⟨Z1788,(R Z5863 u117 117),Z1788,Z1788⟩,⟨(R u121 Z2957 121),(R Z7632 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4385 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4416 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R (R Z5297 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1794,Z1794⟩,⟨Z3018,(R (R Z7651 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z268,Z4772,Z268,Z268⟩,⟨Z1044,(R (R Z5416 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u57 Z2097 57),Z6316,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3380⟩,⟨⟨(R u106 (R u74 Z479 74) 106),Z4924,(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨Z1206,(R Z5553 u93 93),Z1206,Z1206⟩,⟨(R Z2450 u127 127),(R Z6620 u98 98),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3620⟩,⟨⟨(R u46 Z661 46),Z5039,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u126 Z1542 126),Z5678,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u84 Z2701 84),Z7204,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4477,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z885 u20 20),Z5318,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u108 Z1853 108),Z6036,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z7739 u28 28) u52 52) u92 92),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4804,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1105,Z5438,Z1105,Z1105⟩,⟨(R Z2241 u105 105),Z6392,(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3445⟩,⟨⟨Z515,Z4947,Z515,Z515⟩,⟨Z1232,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1232,Z1232⟩,⟨(R u57 Z2515 57),(R (R Z6754 u28 28) u92 92),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3670⟩,⟨⟨(R u7 Z722 7),(R Z5194 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1584,(R Z5798 u117 117),Z1584,Z1584⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7306,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4633 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z935,Z5343,Z935,Z935⟩,⟨(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u110 110),Z6180,(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u110 110)⟩,⟨(R u126 Z3303 126),(R (R (R (R Z7761 u28 28) u52 52) u92 92) u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4831,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,Z5482,Z1129,Z1129⟩,⟨(R u108 Z2288 108),Z6460,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3521⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R Z4967 u93 93),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨Z1288,Z5595,Z1288,Z1288⟩,⟨(R (R Z2611 u98 98) u122 122),(R Z6848 u98 98),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,Z3763⟩,⟨⟨Z764,(R Z5218 u117 117),Z764,Z764⟩,⟨Z1642,Z5826,Z1642,Z1642⟩,⟨Z2858,(R (R Z7450 u28 28) u92 92),Z2858,Z2858⟩,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4730 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1003 84),Z5388,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2016 71),Z6248,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3333,(R (R Z7817 u52 52) u98 98),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z368 71),(R Z4885 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R (R Z5502 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R (R Z6536 u28 28) u92 92),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3572⟩,⟨⟨Z615,(R Z4987 u117 117),Z615,Z615⟩,⟨Z1379,(R (R Z5637 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2651,(R (R Z6961 u28 28) u92 92),Z2651,Z2651⟩,Z3826⟩,⟨⟨Z796,(R (R Z5246 u63 63) u127 127),Z796,Z796⟩,⟨(R (R Z1706 u98 98) u105 105),Z5850,(R (R Z1706 u98 98) u105 105),(R (R Z1706 u98 98) u105 105)⟩,⟨(R Z2927 u104 104),(R (R Z7588 u28 28) u92 92),(R Z2927 u104 104),(R Z2927 u104 104)⟩,Z4341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4422,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z5301,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,Z5964,Z1808,Z1808⟩,⟨(R u57 Z3032 57),(R (R Z7688 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z287,Z4784,Z287,Z287⟩,⟨(R Z1072 u117 117),(R Z5423 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2206,Z6340,Z2206,Z2206⟩,Z3386⟩,⟨⟨(R u74 Z483 74),(R Z4933 u117 117),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u84 Z1213 84),(R Z5559 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2454,Z6644,Z2454,Z2454⟩,Z3639⟩,⟨⟨(R u74 Z683 74),Z5045,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1547 u93 93),(R (R Z5692 u63 63) u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u84 Z2707 84),(R (R (R Z7249 u28 28) u92 92) u98 98),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3927⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4496,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,Z5324,Z895,Z895⟩,⟨Z1871,Z6052,Z1871,Z1871⟩,⟨(R u108 Z3114 108),(R (R (R Z7745 u28 28) u92 92) u98 98),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4809 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1112,Z5447,Z1112,Z1112⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6408,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3471⟩,⟨⟨Z529,(R Z4952 u93 93),Z529,Z529⟩,⟨(R u57 Z1244 57),(R (R Z5581 u93 93) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2541 121),(R Z6788 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3692⟩,⟨⟨(R u71 Z736 71),Z5201,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5806 u63 63) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R (R Z7357 u28 28) u92 92) u104 104),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z4100⟩⟩,⟨⟨⟨Z88,(R (R Z4648 u63 63) u127 127),Z88,Z88⟩,⟨(R Z942 u20 20),Z5349,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u110 110),(R (R Z6196 u28 28) u92 92),(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u110 110),(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u110 110)⟩,⟨(R Z3315 u127 127),(R (R (R Z7768 u28 28) u52 52) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4835,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),Z5489,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 Z2299 46),(R Z6476 u104 104),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3531⟩,⟨⟨(R u74 Z574 74),(R Z4973 u93 93),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z5620,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2632,(R Z6854 u52 52),Z2632,Z2632⟩,Z3783⟩,⟨⟨Z771,(R Z5226 u93 93),Z771,Z771⟩,⟨(R Z1654 u92 92),(R (R Z5831 u63 63) u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7460,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4266⟩⟩,⟨⟨⟨Z185,Z4736,Z185,Z185⟩,⟨(R u84 Z1012 84),Z5397,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2022 71),(R Z6264 u98 98),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3341,(R (R Z7835 u52 52) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z405 1),Z4889,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1175 71),(R (R Z5508 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2412,(R (R Z6560 u28 28) u92 92),Z2412,Z2412⟩,Z3593⟩,⟨⟨Z623,Z5000,Z623,Z623⟩,⟨(R Z1388 u92 92),Z5641,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2661,(R Z6990 u52 52),Z2661,Z2661⟩,Z3832⟩,⟨⟨Z804,Z5279,Z804,Z804⟩,⟨(R (R Z1738 u38 38) u42 42),(R (R Z5856 u63 63) u127 127),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u57 Z2939 57),(R (R (R Z7592 u28 28) u92 92) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4443,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R (R Z5306 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1816,Z5984,Z1816,Z1816⟩,⟨(R u121 Z3047 121),(R (R Z7694 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u102 Z292 102),Z4792,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1076,(R (R Z5427 u93 93) u117 117),Z1076,Z1076⟩,⟨(R Z2214 u44 44),Z6356,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3425⟩,⟨⟨(R u74 Z487 74),Z4937,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u84 Z1220 84),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6664,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3645⟩,⟨⟨Z705,(R (R Z5050 u63 63) u127 127),Z705,Z705⟩,⟨Z1556,(R (R Z5701 u63 63) u127 127),Z1556,Z1556⟩,⟨(R u84 Z2711 84),(R (R (R Z7255 u28 28) u52 52) u92 92),(R u84 Z2711 84),(R u84 Z2711 84)⟩,Z4024⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4510 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z903 84),(R Z5331 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1895 u38 38),Z6068,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u126 Z3197 126),(R (R (R Z7749 u28 28) u92 92) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4818 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1119,(R (R Z5453 u63 63) u127 127),Z1119,Z1119⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6424,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3495⟩,⟨⟨Z540,Z4958,Z540,Z540⟩,⟨(R u57 Z1251 57),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2556 u117 117),(R (R Z6839 u28 28) u92 92),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3716⟩,⟨⟨(R u71 Z745 71),(R (R Z5207 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1614,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1614,Z1614⟩,⟨Z2829,(R (R Z7413 u28 28) u92 92),Z2829,Z2829⟩,Z4110⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4672 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z948 84),Z5356,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1986 7),Z6212,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3320,(R (R Z7774 u52 52) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z342 7),Z4844,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),Z5494,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2336,(R (R Z6496 u28 28) u92 92),Z2336,Z2336⟩,Z3550⟩,⟨⟨(R u108 Z581 108),(R Z4977 u93 93),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R Z1336 u92 92) u122 122),Z5625,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z2640,(R Z6883 u52 52),Z2640,Z2640⟩,Z3801⟩,⟨⟨Z777,(R Z5233 u93 93),Z777,Z777⟩,⟨(R Z1658 u92 92),(R (R Z5837 u63 63) u127 127),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2888,(R (R Z7502 u28 28) u92 92),Z2888,Z2888⟩,(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4745,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1019 84),(R (R Z5402 u63 63) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2038,Z6284,Z2038,Z2038⟩,Z3355⟩,⟨⟨(R u65 Z424 65),(R Z4894 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1191,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1191,Z1191⟩,⟨(R Z2427 u63 63),Z6576,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3610⟩,⟨⟨(R Z646 u93 93),(R (R Z5028 u63 63) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1392 u92 92),(R Z5647 u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2665,(R (R Z7000 u28 28) u92 92),Z2665,Z2665⟩,Z3854⟩,⟨⟨Z808,(R (R Z5284 u63 63) u127 127),Z808,Z808⟩,⟨Z1779,Z5860,Z1779,Z1779⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7610 u52 52) u98 98),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4367 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4464,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,(R (R Z5311 u63 63) u127 127),Z873,Z873⟩,⟨Z1822,Z6008,Z1822,Z1822⟩,⟨(R u121 Z3060 121),(R Z7732 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4798 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,Z5431,Z1088,Z1088⟩,⟨(R u108 Z2223 108),(R Z6372 u98 98),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3433⟩,⟨⟨Z499,Z4943,Z499,Z499⟩,⟨(R u84 Z1225 84),(R Z5572 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z6684 u52 52) u104 104),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3663⟩,⟨⟨(R u7 Z714 7),Z5054,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1574,Z5789,Z1574,Z1574⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7276 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4061⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4614,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,(R Z5337 u93 93),Z908,Z908⟩,⟨(R u102 Z1902 102),Z6092,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 Z3208 126),(R (R (R Z7754 u28 28) u92 92) u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4822 u93 93) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1125,(R Z5477 u117 117),Z1125,Z1125⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6444 u52 52),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3503⟩,⟨⟨Z545,(R Z4962 u117 117),Z545,Z545⟩,⟨(R u121 Z1271 121),Z5591,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z6843 u28 28) u92 92) u104 104),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3754⟩,⟨⟨(R u71 Z751 71),Z5213,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1634,Z5818,Z1634,Z1634⟩,⟨Z2838,(R (R Z7444 u28 28) u92 92),Z2838,Z2838⟩,Z4193⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4693 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z997 84),Z5383,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1993 7),Z6232,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3325,(R Z7796 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4875 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R (R Z5498 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2347 u105 105),(R Z6516 u104 104),(R Z2347 u105 105),(R Z2347 u105 105)⟩,Z3566⟩,⟨⟨Z599,Z4983,Z599,Z599⟩,⟨(R Z1363 u28 28),Z5633,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2646,(R (R Z6907 u28 28) u92 92),Z2646,Z2646⟩,Z3821⟩,⟨⟨Z783,Z5241,Z783,Z783⟩,⟨(R u1 Z1672 1),(R (R Z5842 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2911,(R (R Z7528 u28 28) u92 92),Z2911,Z2911⟩,Z4319⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4749,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,Z5409,Z1023,Z1023⟩,⟨(R Z2053 u38 38),Z6300,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3373⟩,⟨⟨(R u74 Z472 74),(R (R Z4903 u63 63) u127 127),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1202,(R Z5529 u93 93),Z1202,Z1202⟩,⟨Z2438,(R Z6596 u52 52),Z2438,Z2438⟩,Z3615⟩,⟨⟨(R Z651 u93 93),(R (R Z5035 u63 63) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5651 u63 63) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u84 Z2696 84),(R (R Z7178 u28 28) u92 92),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3861⟩,⟨⟨(R u1 Z814 1),Z5292,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1789,Z1789⟩,⟨(R u121 Z2958 121),(R (R Z7633 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4392 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32548 ok32548)
