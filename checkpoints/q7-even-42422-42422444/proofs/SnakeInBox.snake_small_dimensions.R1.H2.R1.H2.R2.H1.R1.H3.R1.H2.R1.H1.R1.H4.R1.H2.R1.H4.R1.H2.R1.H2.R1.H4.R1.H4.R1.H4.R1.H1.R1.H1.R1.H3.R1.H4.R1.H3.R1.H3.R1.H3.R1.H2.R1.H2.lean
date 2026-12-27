import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s26581 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117656200593419) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 1080963973643763766) (lf 15235113123) (lf 15235113123)) (node (lf 13624713357) (lf 1130494776001740822) (lf 13624713357) (lf 13624713357)) (lf 2023603)) (node (node (lf 1400971) (lf 8043744270026546003992) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 1026943867054456890) (lf 1417261) (lf 1417261)) (node (lf 1540295950055694418) (lf 1130525566220091472) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3178773)) (node (node (lf 1220629) (lf 8855337961075482624028) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 131949851967552) (lf 12282388643) (lf 12282388643)) (node (lf 15101321425) (lf 828750302432985110) (lf 15101321425) (lf 15101321425)) (lf 3359063)) (node (node (lf 120407060603027) (lf 98960341942324) (lf 120407060603027) (lf 120407060603027)) (node (lf 1728707) (lf 8855473106447699329120) (lf 1728707) (lf 1728707)) (lf 9224444023324234498218) (lf 98960341893131))) (node (node (node (lf 1597579) (lf 1035953267949748324) (lf 1597579) (lf 1597579)) (node (lf 15369281669) (lf 8412724203990356328502) (lf 15369281669) (lf 15369281669)) (node (lf 1712335) (lf 1130517866014703642) (lf 1712335) (lf 1712335)) (lf 16712130775)) (node (node (lf 647185) (lf 8855473066865280729112) (lf 647185) (lf 647185)) (node (lf 8707709976289488486540) (lf 1117021358502264890) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16711950551) (lf 936849886690279432) (lf 16711950551) (lf 16711950551)) (lf 3227941)) (node (node (lf 12147990677) (lf 8486529180390187106332) (lf 12147990677) (lf 12147990677)) (node (lf 846776247694688404) (lf 8634112164368642523208) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15504007363) (lf 828755800662294560) (lf 15504007363) (lf 15504007363)) (lf 3391851)) (node (node (lf 103914386186381) (lf 1080962874132135988) (lf 103914386186381) (lf 103914386186381)) (node (lf 13490495621) (lf 9150639029324633423974) (lf 13490495621) (lf 13490495621)) (lf 69826572574827) (lf 1080963973643681803))) (node (node (node (lf 11074084997) (lf 136348771008632) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981531652258) (lf 117653516058682) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14027448521) (lf 138001058660388) (lf 14027448521) (lf 14027448521)) (lf 2105581)) (node (node (lf 5435957261) (lf 819740898383806492) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 1026938369496236096) (lf 16040468655) (lf 16040468655)) (node (lf 122610245066955) (lf 7453151215494289850380) (lf 122610245066955) (lf 122610245066955)) (lf 3244337)) (node (node (lf 963870386017198226) (lf 94562295431212) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 136901614297269) (lf 8855446079352376918102) (lf 136901614297269) (lf 136901614297269)) (node (lf 7449927719) (lf 999913478834339920) (lf 7449927719) (lf 7449927719)) (lf 3506553)) (node (node (lf 778271) (lf 9150593965840568942644) (lf 778271) (lf 778271)) (node (lf 126458200178882) (lf 1130496974085505032) (lf 126458200178882) (lf 126458200178882)) (lf 1080995317913796814) (lf 128649974464519))) (node (node (node (lf 9740205138888510980100) (lf 900803493190123544) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166882259080) (lf 1117002666804314170) (lf 101166882259080) (lf 101166882259080)) (node (lf 5839151171) (lf 1130525563669954602) (lf 5839151171) (lf 5839151171)) (lf 3383707)) (node (node (lf 14027202705) (lf 1080949679992553500) (lf 14027202705) (lf 14027202705)) (node (lf 16174686383) (lf 1080987063388209216) (lf 16174686383) (lf 16174686383)) (node (lf 69825364451407) (lf 828744804740546580) (lf 69825364451407) (lf 69825364451407)) (lf 3309887)) (node (node (lf 101715094462601) (lf 8855446056262632734764) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523358263) (lf 1008926171754922074) (lf 8523358263) (lf 8523358263)) (lf 7584129097) (lf 85766202163211)) (node (node (lf 1008894837687255184) (lf 963870381587251254) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 58829979639883) (lf 1130517865075179532) (lf 58829979639883) (lf 58829979639883)) (lf 141303419117745) (lf 125353654517824)))) (node (node (node (node (lf 155659) (lf 1080983766665396314) (lf 155659) (lf 155659)) (node (lf 55528894275589) (lf 8855337975369133785142) (lf 55528894275589) (lf 55528894275589)) (node (lf 114362766885004) (lf 1130514567211335702) (lf 114362766885004) (lf 114362766885004)) (lf 1859795)) (node (node (lf 80999653353768227677749252) (lf 8265123213309972791320) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 1117015860944044090) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827031) (lf 828743704423596040) (lf 1827031) (lf 1827031)) (lf 3293463)) (node (node (lf 10182728842672787832836) (lf 963856090620674076) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 169328347856932) (lf 963880279876485192) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101206689) (lf 999900282413105174) (lf 15101206689) (lf 15101206689)) (lf 3293535)) (node (node (lf 119857170497674) (lf 1026919677798334516) (lf 119857170497674) (lf 119857170497674)) (node (lf 1613893) (lf 9150639026026098540640) (lf 1613893) (lf 1613893)) (lf 16175177963) (lf 1026919680415924276))) (node (node (node (lf 873787397950750852) (lf 1053968765970890854) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1368103) (lf 1008906380545622070) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 1130494776672829472) (lf 14966972619) (lf 14966972619)) (lf 16577650871)) (node (node (lf 81605370723245044590002182) (lf 1116976278928293912) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 136347898544186) (lf 3288719403) (lf 3288719403)) (node (lf 2040033) (lf 8781532959386884407304) (lf 2040033) (lf 2040033)) (lf 3260711)) (node (node (lf 47832447000599) (lf 1026906485403975708) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512780695877238806) (lf 8855491107652069310536) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8634112179769926238370) (lf 936849888300892192) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3285391)) (node (node (lf 720662262378037388) (lf 8486403092794760036404) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369543813) (lf 1117019159881777254) (lf 15369543813) (lf 15369543813)) (lf 69826438324303) (lf 4295442443))) (node (node (node (lf 13221601413) (lf 8486204919017992585240) (lf 13221601413) (lf 13221601413)) (node (lf 12416589991) (lf 126450682822714) (lf 12416589991) (lf 12416589991)) (node (lf 15101206729) (lf 1130534359360454692) (lf 15101206729) (lf 15101206729)) (lf 8523735135)) (node (node (lf 3288604689) (lf 8412535038512355262492) (lf 3288604689) (lf 3288604689)) (node (lf 1071953480082866342) (lf 1117010363385823296) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1126021967331868826) (lf 6272586616372495335436) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3424565)) (node (node (lf 18143619768341) (lf 1035922479140782124) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711622837) (lf 9150611998930776129622) (lf 16711622837) (lf 16711622837)) (lf 16577847527) (lf 3416479)) (node (node (lf 53328528777241) (lf 9150611980239078457396) (lf 53328528777241) (lf 53328528777241)) (node (lf 4899512329) (lf 1130517864806744072) (lf 4899512329) (lf 4899512329)) (lf 1080995317645164718) (lf 131948912001035))) (node (node (node (lf 13490004101) (lf 1116976278525132824) (lf 13490004101) (lf 13490004101)) (node (lf 58827831894059) (lf 1026938369496236090) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728659) (lf 1130514568956166192) (lf 1728659) (lf 1728659)) (lf 3293449)) (node (node (lf 1812111379) (lf 963856087936139292) (lf 1812111379) (lf 1812111379)) (node (lf 16174686353) (lf 1053967664244621376) (lf 16174686353) (lf 16174686353)) (node (lf 105785658228184424395685918) (lf 6272613642368306118676) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3440961)) (node (node (lf 101715094446217) (lf 9150611975841031946284) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523309087) (lf 8855473103149164445786) (lf 8523309087) (lf 8523309087)) (lf 1621357445350457416) (lf 1026906486276390940)) (node (node (lf 1335331) (lf 1035927976698921014) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 1130491477332590612) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 9445818464107209818288) (lf 128652189450304)))) (node (node (node (node (lf 548899) (lf 1026943867054456839) (lf 548899) (lf 548899)) (node (lf 12148056227) (lf 8412679167994082541622) (lf 12148056227) (lf 12148056227)) (node (lf 1695823) (lf 1130491477735243802) (lf 1695823) (lf 1695823)) (lf 8523817079)) (node (node (lf 10537279629) (lf 8486511163792654336024) (lf 10537279629) (lf 10537279629)) (node (lf 1351106279510409228) (lf 1080989262411497530) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14430134423) (lf 7674521149379438624776) (lf 14430134423) (lf 14430134423)) (lf 3277083)) (node (node (lf 12147925139) (lf 8855419025868775440412) (lf 12147925139) (lf 12147925139)) (node (lf 103915996995749) (lf 981894678385999944) (lf 103915996995749) (lf 103915996995749)) (node (lf 7181475939) (lf 828750302701420570) (lf 7181475939) (lf 7181475939)) (lf 3514795)) (node (node (lf 15944730714125) (lf 98964502691892) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571876035) (lf 1117015861346893920) (lf 125907571876035) (lf 125907571876035)) (lf 16175177957) (lf 1116991672963498036))) (node (node (node (lf 2483101701) (lf 1117021358502264843) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 1026920779055136822) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040845519) (lf 1130511269347491872) (lf 16040845519) (lf 16040845519)) (lf 16712130745)) (node (node (lf 1433739) (lf 8043591149838238384156) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 1026930672914726976) (lf 3154468903) (lf 3154468903)) (node (lf 2039961) (lf 5682263784414951669772) (lf 2039961) (lf 2039961)) (lf 3195179)) (node (node (lf 84023517546408279848181766) (lf 9150666010240467468316) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 828762948696850582) (lf 1117002667207360584) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1603336999258325028) (lf 8781650066171335786528) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539313)) (node (node (lf 846764701413179532) (lf 8855401024664405458996) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15503909065) (lf 1117024657439916144) (lf 15503909065) (lf 15503909065)) (lf 110621361574202983892762670) (lf 119856096297018))) (node (node (node (lf 7231862348606289805445) (lf 8412526029114077249560) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879620745) (lf 8456241210) (lf 11879620745) (lf 11879620745)) (node (lf 16174948497) (lf 1130514568285077542) (lf 16174948497) (lf 16174948497)) (lf 17248952545)) (node (node (lf 10805715085) (lf 819740902544556060) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672337) (lf 1035947767908483136) (lf 62125695672337) (lf 62125695672337)) (node (lf 745501) (lf 6272613637970259607564) (lf 745501) (lf 745501)) (lf 3359031)) (node (node (lf 1261025489527685140) (lf 900814488306450476) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1414162721943142426) (lf 1053959969005453398) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1108016365720846502) (lf 3441023)) (node (node (lf 87045020344130017658339344) (lf 1035926878798266420) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1712329) (lf 1130485979237498892) (lf 1712329) (lf 1712329)) (lf 7584210993) (lf 8456192011))) (node (node (node (lf 900803498022609028) (lf 1026904284635594776) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 90068884532267569981440010) (lf 117656200593466) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569923) (lf 138002266783818) (lf 14698569923) (lf 14698569923)) (lf 3244301)) (node (node (lf 12013707411) (lf 1035913683047809052) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 1053968763756265536) (lf 3959857203) (lf 3959857203)) (node (lf 123160269373654) (lf 7674593213570546450452) (lf 123160269373654) (lf 123160269373654)) (lf 3162443)) (node (node (lf 12416458905) (lf 1053936879261270060) (lf 12416458905) (lf 12416458905)) (node (lf 175926222913568) (lf 9150666044325327929434) (lf 175926222913568) (lf 175926222913568)) (lf 1630363545429098538) (lf 85770362912779)) (node (node (lf 11208532131) (lf 100064014319670) (lf 11208532131) (lf 11208532131)) (node (lf 15772246211) (lf 1130500273425743892) (lf 15772246211) (lf 15772246211)) (lf 974899) (lf 8456241163)))) (node (node (node (node (lf 1335429) (lf 1117015860944044039) (lf 1335429) (lf 1335429)) (node (lf 11611185285) (lf 8265123229802647207990) (lf 11611185285) (lf 11611185285)) (node (lf 6375989323) (lf 1130500273828397082) (lf 6375989323) (lf 6375989323)) (lf 8523800679)) (node (node (lf 11611119757) (lf 1008889887871205400) (lf 11611119757) (lf 11611119757)) (node (lf 97318390243469) (lf 1080990361923141690) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761481) (lf 828750301493461000) (lf 1761481) (lf 1761481)) (lf 3244321)) (node (node (lf 99516071190661) (lf 8486511165991677591580) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996881045) (lf 8486529204579442917448) (lf 103915996881045) (lf 103915996881045)) (node (lf 15772459235) (lf 999900282681540634) (lf 15772459235) (lf 15772459235)) (lf 3539301)) (node (node (lf 88521223397517) (lf 1008905279020466228) (lf 88521223397517) (lf 88521223397517)) (node (lf 1646789) (lf 1053967665586847844) (lf 1646789) (lf 1646789)) (lf 15906676909) (lf 100064886734902))) (node (node (node (lf 2483200005) (lf 1117024658312331376) (lf 2483200005) (lf 2483200005)) (node (lf 15503581351) (lf 1053942376819408950) (lf 15503581351) (lf 15503581351)) (node (lf 12396716465226540187664) (lf 1130534359092019232) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2056411)) (node (node (lf 1187857) (lf 8855247889082935050268) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 1117002666804314176) (lf 7449468967) (lf 7449468967)) (node (lf 6376087627) (lf 6272559594774731063308) (lf 6376087627) (lf 6376087627)) (lf 3440941)) (node (node (lf 118209782161559) (lf 819749694074175532) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107986675685179542) (lf 9150566962934502342742) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 125909249589412) (lf 936849889374634032) (lf 125909249589412) (lf 125909249589412)) (lf 3375481)) (node (node (lf 253979) (lf 981883683269722164) (lf 253979) (lf 253979)) (node (lf 117661570236610) (lf 1130488177992351752) (lf 117661570236610) (lf 117661570236610)) (lf 132507192058063) (lf 125353654517818))) (node (node (node (lf 1122313) (lf 8412535036313332006936) (lf 1122313) (lf 1122313)) (node (lf 101166882275492) (lf 1026930672914726970) (lf 101166882275492) (lf 101166882275492)) (node (lf 132506252353681) (lf 1130500274902138922) (lf 132506252353681) (lf 132506252353681)) (lf 3260675)) (node (node (lf 11879456905) (lf 981870486714007580) (lf 11879456905) (lf 11879456905)) (node (lf 91882494649641645491191824) (lf 119855223881792) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 69825498701915) (lf 828759097855049740) (lf 69825498701915) (lf 69825498701915)) (lf 3473723)) (node (node (lf 84122774184073) (lf 94566456229932) (lf 84122774184073) (lf 84122774184073)) (node (lf 103915929829532) (lf 8412724223781565628506) (lf 103915929829532) (lf 103915929829532)) (lf 8121098343) (lf 1008889888743620632)) (node (node (lf 123705863938201) (lf 1080962875072053300) (lf 123705863938201) (lf 123705863938201)) (node (lf 114912455598217) (lf 1130494775330652172) (lf 114912455598217) (lf 114912455598217)) (lf 141303419363537) (lf 119852807749639))) (node (node (node (lf 352267) (lf 1116976278525181976) (lf 352267) (lf 352267)) (node (lf 783720904639398026) (lf 1053962166686400570) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14161584277) (lf 1130534361507938372) (lf 14161584277) (lf 14161584277)) (lf 3244303)) (node (node (lf 14161207443) (lf 85770363207708) (lf 14161207443) (lf 14161207443)) (node (lf 3959840803) (lf 1080992560946430016) (lf 3959840803) (lf 3959840803)) (node (lf 1843297) (lf 7674728321559367811092) (lf 1843297) (lf 1843297)) (lf 3178833)) (node (node (lf 85231410240267290920763402) (lf 8412535051706494795828) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624713411) (lf 8634103170363527299168) (lf 13624713411) (lf 13624713411)) (lf 131407411962027) (lf 1035922481624170540)) (node (node (lf 11476983971) (lf 1008906378532094006) (lf 11476983971) (lf 11476983971)) (node (lf 8634058124478159274122) (lf 1130534358286712852) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1666396739890462770) (lf 1026930675532202056))))) (node (node (node (node (node (lf 155653) (lf 1008926172627337306) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 1116992771199598646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027366541) (lf 1130496975025029142) (lf 14027366541) (lf 14027366541)) (lf 2056419)) (node (node (lf 1663115) (lf 8265105198911463276568) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 1035951066443415610) (lf 26941055131685) (lf 26941055131685)) (node (lf 12618104422856248672278) (lf 1130534362313244752) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162391)) (node (node (lf 29138736029715) (lf 900805695837372444) (lf 29138736029715) (lf 29138736029715)) (node (lf 12282388627) (lf 136347898544192) (lf 12282388627) (lf 12282388627)) (node (lf 15101321377) (lf 7674566193072293806102) (lf 15101321377) (lf 15101321377)) (lf 3408215)) (node (node (lf 85772310036618) (lf 900818886352912436) (lf 85772310036618) (lf 85772310036618)) (node (lf 1859779) (lf 9150621011627589025888) (lf 1859779) (lf 1859779)) (lf 9224444023324234301610) (lf 900818890849321012))) (node (node (node (lf 1335443) (lf 1053967666459263076) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 8486511180285328752694) (lf 125906229502117) (lf 125906229502117)) (node (lf 14966989007) (lf 1130525562596212762) (lf 14966989007) (lf 14966989007)) (lf 16712130743)) (node (node (lf 647179) (lf 8855491081263790243864) (lf 647179) (lf 647179)) (node (lf 8707709974640019669132) (lf 128651317035066) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101255833) (lf 999900281473581064) (lf 15101255833) (lf 15101255833)) (lf 3162407)) (node (node (lf 12147925125) (lf 8634103132980131954716) (lf 12147925125) (lf 12147925125)) (node (lf 846777897163456660) (lf 8855473093253559795784) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 15504007331) (lf 828759099197227040) (lf 15504007331) (lf 15504007331)) (lf 3441003)) (node (node (lf 88521223348365) (lf 1116991671687970868) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571875973) (lf 1053968765098475622) (lf 125907571875973) (lf 125907571875973)) (lf 62129856929871) (lf 100064014286859))) (node (node (node (lf 13221568645) (lf 7895909108658213191704) (lf 13221568645) (lf 13221568645)) (node (lf 11879637157) (lf 119852807749690) (lf 11879637157) (lf 11879637157)) (node (lf 16174948559) (lf 1130514568150859812) (lf 16174948559) (lf 16174948559)) (lf 2105533)) (node (node (lf 2214731785) (lf 7379517370382741323804) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 1035945568885194816) (lf 11745452199) (lf 11745452199)) (node (lf 122610245001371) (lf 7674512144379207122956) (lf 122610245001371) (lf 122610245001371)) (lf 3309873)) (node (node (lf 117659959230615) (lf 900814488306401324) (lf 117659959230615) (lf 117659959230615)) (node (lf 12416639129) (lf 9150593984532266614870) (lf 12416639129) (lf 12416639129)) (node (lf 16040911075) (lf 7674755369545411149892) (lf 16040911075) (lf 16040911075)) (lf 3539321)) (node (node (lf 1318945) (lf 1008905281033994292) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 1130500272620437512) (lf 1646665) (lf 1646665)) (lf 1080995317913796782) (lf 128649974464523))) (node (node (node (lf 9740205143286557491204) (lf 1008889885857628184) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1400875) (lf 109959619084346) (lf 1400875) (lf 1400875)) (node (lf 1761491) (lf 1130534359763107882) (lf 1761491) (lf 1761491)) (lf 3178761)) (node (node (lf 7674638256168252833928) (lf 1116978477548388380) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879686289) (lf 1117015860944044096) (lf 11879686289) (lf 11879686289)) (node (lf 69825364418639) (lf 7674521155976508391444) (lf 69825364418639) (lf 69825364418639)) (lf 3350935)) (node (node (lf 10268893321) (lf 9150593961442522431532) (lf 10268893321) (lf 10268893321)) (node (lf 8523358255) (lf 8855464095949909688410) (lf 8523358255) (lf 8523358255)) (lf 8121000009) (lf 900805696709787676)) (node (node (lf 123156108116120) (lf 981884780365168694) (lf 123156108116120) (lf 123156108116120)) (node (lf 58829979607107) (lf 1130525561656688652) (lf 58829979607107) (lf 58829979607107)) (lf 1153054011731837136) (lf 126450682822667)))) (node (node (node (node (lf 286731) (lf 1117012563684425818) (lf 286731) (lf 286731)) (node (lf 10773132750418740527108) (lf 9150485880549023481910) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129756332376204) (lf 1130517865746268182) (lf 129756332376204) (lf 129756332376204)) (lf 1859763)) (node (node (lf 9887580933094851559428) (lf 8412697165899917639704) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1351106279510458404) (lf 123153758814266) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14967038103) (lf 7674512142180183867400) (lf 14967038103) (lf 14967038103)) (lf 3490073)) (node (node (lf 10268876947) (lf 8265123215508996046876) (lf 10268876947) (lf 10268876947)) (node (lf 169328347856916) (lf 8265123239698251857992) (lf 169328347856916) (lf 169328347856916)) (node (lf 1153045214564843680) (lf 8781532967083465801750) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3318163)) (node (node (lf 1286173) (lf 1053941275965210676) (lf 1286173) (lf 1286173)) (node (lf 1459205866317692932) (lf 1053965466563592288) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 15906726117) (lf 1035926879670681652))) (node (node (node (lf 1089541) (lf 1080990363735162982) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 8486529194683838267446) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040714443) (lf 1130496975696117792) (lf 16040714443) (lf 16040714443)) (lf 1117028512710705334)) (node (node (lf 1187979) (lf 8412490002516081475612) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 963880277192015936) (lf 3288719399) (lf 3288719399)) (node (lf 1843353) (lf 7674755336560062316552) (lf 1843353) (lf 1843353)) (lf 3309863)) (node (node (lf 84022336846697872777953286) (lf 8855473069064303984668) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957927) (lf 1053952272424058952) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876069) (lf 999900283084193824) (lf 1876069) (lf 1876069)) (lf 3309935)) (node (node (lf 846764701413228692) (lf 8855337974269622157364) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15369543813) (lf 9150666053121420951658) (lf 15369543813) (lf 15369543813)) (lf 110620845065368920025317422) (lf 109955995090955))) (node (node (node (lf 11074183301) (lf 8855139800492854706200) (lf 11074183301) (lf 11074183301)) (node (lf 11879637129) (lf 128649974513722) (lf 11879637129) (lf 11879637129)) (node (lf 16174948553) (lf 1130496976098770982) (lf 16174948553) (lf 16174948553)) (lf 1720444884563640414)) (node (node (lf 5436088337) (lf 8486322014807327686684) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 117656200593472) (lf 1450033) (lf 1450033)) (node (lf 1126021967331803290) (lf 828747003226963980) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3473717)) (node (node (lf 13745439023113) (lf 1053936877918699564) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622809) (lf 1026938371241181270) (lf 16711622809) (lf 16711622809)) (lf 135805726941351) (lf 3359103)) (node (node (lf 53330676293661) (lf 1026919679543509044) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436416009) (lf 1130525561388253192) (lf 5436416009) (lf 5436416009)) (lf 1076488969238724782) (lf 131950724382778))) (node (node (node (lf 10268844169) (lf 83571339903000) (lf 10268844169) (lf 10268844169)) (node (lf 90067113590792198824411146) (lf 1035945568885194810) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698602707) (lf 1130517867491098672) (lf 14698602707) (lf 14698602707)) (lf 3326217)) (node (node (lf 1812127763) (lf 981870486714056732) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328720) (lf 1080989262411497536) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 105785658223678075989245982) (lf 828750302298767380) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3522881)) (node (node (lf 10268876937) (lf 1026915281496997932) (lf 10268876937) (lf 10268876937)) (node (lf 11732417493144888000542) (lf 1035947769519194202) (lf 11732417493144888000542) (lf 11732417493144888000542)) (lf 1925227) (lf 1035913685531148316)) (node (node (lf 2617548835) (lf 1053942375476838454) (lf 2617548835) (lf 2617548835)) (node (lf 14698537163) (lf 1130493676355878932) (lf 14698537163) (lf 14698537163)) (lf 1153054011731607728) (lf 131948912050183)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026943867054456843) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 8486466144289054965814) (lf 15369281699) (lf 15369281699)) (node (lf 5436465227) (lf 1130493676758532122) (lf 5436465227) (lf 5436465227)) (lf 8121147495)) (node (node (lf 11611021453) (lf 8634085116382599184408) (lf 11611021453) (lf 11611021453)) (node (lf 97318390292645) (lf 1117018059967332410) (lf 97318390292645) (lf 97318390292645)) (node (lf 14967038103) (lf 8191029983444245594120) (lf 14967038103) (lf 14967038103)) (lf 3293467)) (node (node (lf 86321931657349) (lf 9150566931048665137180) (lf 86321931657349) (lf 86321931657349)) (node (lf 103915996995733) (lf 8412724213885960978504) (lf 103915996995733) (lf 103915996995733)) (node (lf 7181492323) (lf 828755800259641370) (lf 7181492323) (lf 7181492323)) (lf 3391845)) (node (node (lf 18143888187405) (lf 900818886352961588) (lf 18143888187405) (lf 18143888187405)) (node (lf 1614019) (lf 8855473108646722584676) (lf 1614019) (lf 1614019)) (lf 1974509) (lf 98964502642699))) (node (node (node (lf 4630585349) (lf 128651317035019) (lf 4630585349) (lf 4630585349)) (node (lf 12282290339) (lf 8855473083357955145782) (lf 12282290339) (lf 12282290339)) (node (lf 1712209) (lf 1130514567882424352) (lf 1712209) (lf 1712209)) (lf 17249018041)) (node (node (lf 1695883) (lf 8264952078723155656732) (lf 1695883) (lf 1695883)) (node (lf 385067) (lf 1035937872303685696) (lf 385067) (lf 385067)) (node (lf 16711950537) (lf 5903624713299868942348) (lf 16711950537) (lf 16711950537)) (lf 3244331)) (node (node (lf 84023517546408279781031942) (lf 1080949680932519964) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107986675685277862) (lf 8412697199984778100822) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 125909316706469) (lf 909828291207708714) (lf 125909316706469) (lf 125909316706469)) (lf 3359091)) (node (node (lf 2214846487) (lf 8265123228703135580212) (lf 2214846487) (lf 2214846487)) (node (lf 15503843523) (lf 1130480481410842632) (lf 15503843523) (lf 15503843523)) (lf 132507192090855) (lf 123154631229498))) (node (node (node (lf 73735) (lf 8855247886883911794712) (lf 73735) (lf 73735)) (node (lf 12416491657) (lf 963880277192015930) (lf 12416491657) (lf 12416491657)) (node (lf 132506252353737) (lf 1130517866820010022) (lf 132506252353737) (lf 132506252353737)) (lf 141303889133792)) (node (node (lf 11879456909) (lf 85766202408988) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446929) (lf 1053962166686400576) (lf 62126769446929) (lf 62126769446929)) (node (lf 794653) (lf 828750301761896460) (lf 794653) (lf 794653)) (lf 3359035)) (node (node (lf 1261021641035644936) (lf 1026915279751872556) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12685058221) (lf 9150666042126304673878) (lf 12685058221) (lf 12685058221)) (lf 7584145509) (lf 3506559)) (node (node (lf 87046201075363972919820304) (lf 9150639001836842729524) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14027399305) (lf 1130488178260787212) (lf 14027399305) (lf 14027399305)) (lf 62129856716849) (lf 9329164346))) (node (node (node (lf 1138699) (lf 1035911484024553496) (lf 1138699) (lf 1138699)) (node (lf 129204361732267) (lf 1008926169741606970) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698569875) (lf 138002669437008) (lf 14698569875) (lf 14698569875)) (lf 3293453)) (node (node (lf 14161191059) (lf 1053928081825726492) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 1080990361923141696) (lf 3557187619) (lf 3557187619)) (node (lf 123160269373646) (lf 828759098391920660) (lf 123160269373646) (lf 123160269373646)) (lf 3195211)) (node (node (lf 6789122479188201341064) (lf 9150666019036560490540) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1597507) (lf 1080983765792981082) (lf 1597507) (lf 1597507)) (lf 1630361895557480490) (lf 94561892663303)) (node (node (lf 11476967587) (lf 900819985864589366) (lf 11476967587) (lf 11476967587)) (node (lf 15772377291) (lf 1130514567077117972) (lf 15772377291) (lf 15772377291)) (lf 811091) (lf 9329164352)))) (node (node (node (node (lf 1597573) (lf 1117015862219309152) (lf 1597573) (lf 1597573)) (node (lf 15369347237) (lf 8412697182392592056374) (lf 15369347237) (lf 15369347237)) (node (lf 7449731147) (lf 138001058578458) (lf 7449731147) (lf 7449731147)) (lf 8523800663)) (node (node (lf 6346382602072256233604) (lf 8486529178191163850776) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 1117019159478976570) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 2040023) (lf 7674566185375712411656) (lf 2040023) (lf 2040023)) (lf 3277089)) (node (node (lf 10268876933) (lf 8855446047466539712540) (lf 10268876933) (lf 10268876933)) (node (lf 846777897163571364) (lf 8855464086054305038408) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15369789635) (lf 7674728324857902694426) (lf 15369789635) (lf 15369789635)) (lf 3309929)) (node (node (lf 103914654638235) (lf 1026919677798383668) (lf 103914654638235) (lf 103914654638235)) (node (lf 15369576645) (lf 9150666049822886068324) (lf 15369576645) (lf 15369576645)) (lf 1941677) (lf 100059853537291))) (node (node (node (lf 4630683653) (lf 131949851967495) (lf 4630683653) (lf 4630683653)) (node (lf 15503646887) (lf 1080963974583681078) (lf 15503646887) (lf 15503646887)) (node (lf 12396716473473078771728) (lf 1130494776941264932) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2105595)) (node (node (lf 1140957193) (lf 9150395794262824747036) (lf 1140957193) (lf 1140957193)) (node (lf 909359) (lf 109959619084352) (lf 909359) (lf 909359)) (node (lf 6376087579) (lf 6493920523659648335884) (lf 6376087579) (lf 6376087579)) (lf 3457325)) (node (node (lf 118209782145171) (lf 819749694476828716) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107986125593821334) (lf 981902374967394390) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1062975421309026468) (lf 8191291214212866113584) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3408249)) (node (node (lf 6375596059) (lf 8412724202890844700724) (lf 6375596059) (lf 6375596059)) (node (lf 126457663258818) (lf 1130491476527284232) (lf 126457663258818) (lf 126457663258818)) (lf 132507192058031) (lf 126450682773511))) (node (node (node (lf 40133852274697) (lf 8486322012608304431128) (lf 40133852274697) (lf 40133852274697)) (node (lf 96768164659336) (lf 1035937872303685690) (lf 96768164659336) (lf 96768164659336)) (node (lf 8855446076609906933904) (lf 138001058709546) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3293443)) (node (node (lf 14026940553) (lf 1008892084880883740) (lf 14026940553) (lf 14026940553)) (node (lf 11216124835161333678096) (lf 1026943867054456896) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 69825498701911) (lf 909828289194442764) (lf 69825498701911) (lf 69825498701911)) (lf 3211583)) (node (node (lf 88520954929289) (lf 900814491930394668) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362559543) (lf 8486511200076538052698) (lf 4362559543) (lf 4362559543)) (lf 7584145481) (lf 810733704162213916)) (node (node (lf 123705863938193) (lf 1116991672091082804) (lf 123705863938193) (lf 123705863938193)) (node (lf 13490495625) (lf 1130496974353940492) (lf 13490495625) (lf 13490495625)) (lf 141303419363505) (lf 119856096297024))) (node (node (node (lf 614411) (lf 83571339952152) (lf 614411) (lf 614411)) (node (lf 1053937981860438154) (lf 1080983764853276730) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1613973) (lf 1130517869235929162) (lf 1613973) (lf 1613973)) (lf 3260687)) (node (node (lf 12013756563) (lf 8043681221830785957916) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 1117021358502264896) (lf 12282405043) (lf 12282405043)) (node (lf 6510338081) (lf 8191291198819703324692) (lf 6510338081) (lf 6510338081)) (lf 3244369)) (node (node (lf 85232590831888008332066826) (lf 8633895980591412068404) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 8855464099248444571744) (lf 14161584323) (lf 14161584323)) (lf 131407411765419) (lf 1053936880133685292)) (node (node (lf 12013854883) (lf 1026920777310011446) (lf 12013854883) (lf 12013854883)) (node (lf 14027415749) (lf 1130488178931875862) (lf 14027415749) (lf 14027415749)) (lf 2056439) (lf 1035937874786959432))))) (node (node (node (node (node (lf 286725) (lf 1026940571136852058) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 8265042165009354391606) (lf 1351717) (lf 1351717)) (node (lf 15906414733) (lf 1130500273559961622) (lf 15906414733) (lf 15906414733)) (lf 2056403)) (node (node (lf 1155085) (lf 8855401009271242670104) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 1053965465221333050) (lf 26941055131661) (lf 26941055131661)) (node (lf 1540295949585891350) (lf 1130534363252768862) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3227927)) (node (node (lf 29139004465171) (lf 8265105201110486532124) (lf 29139004465171) (lf 29139004465171)) (node (lf 819754100241744018) (lf 8486466154184659615816) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123710025113761) (lf 882806692101259286) (lf 123710025113761) (lf 123710025113761)) (lf 3490135)) (node (node (lf 119857237680266) (lf 981883680853540916) (lf 119857237680266) (lf 119857237680266)) (node (lf 14161633475) (lf 1035951068054077536) (lf 14161633475) (lf 14161633475)) (lf 9224435015574619766954) (lf 981883684142137396))) (node (node (node (lf 1597587) (lf 1080989264223535204) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 8855446061760190873654) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040730831) (lf 1130534358689366042) (lf 16040730831) (lf 16040730831)) (lf 16577781975)) (node (node (lf 647199) (lf 9150666008041444212760) (lf 647199) (lf 647199)) (node (lf 8707709976289488437388) (lf 1117024657037197370) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430052505) (lf 7453367386077380771848) (lf 14430052505) (lf 14430052505)) (lf 3211559)) (node (node (lf 6641530511650192507012) (lf 8855464061865049227292) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1499191) (lf 9150620998433449492552) (lf 1499191) (lf 1499191)) (node (lf 15772442819) (lf 882806692772347936) (lf 15772442819) (lf 15772442819)) (lf 3457387)) (node (node (lf 103914654638221) (lf 7896107282434980642868) (lf 103914654638221) (lf 103914654638221)) (node (lf 1876165) (lf 9150666050922397696102) (lf 1876165) (lf 1876165)) (lf 69826572574823) (lf 100064887291958))) (node (node (node (lf 10000375941) (lf 8264843990133075312664) (lf 10000375941) (lf 10000375941)) (node (lf 12416508069) (lf 123151745286202) (lf 12416508069) (lf 12416508069)) (node (lf 123709085573321) (lf 1130517866685792292) (lf 123709085573321) (lf 123709085573321)) (lf 1941693)) (node (node (lf 3288473609) (lf 8043600157037493141532) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 1053959967663112256) (lf 16040452267) (lf 16040452267)) (node (lf 120410684874907) (lf 8191020978444014092300) (lf 120410684874907) (lf 120410684874907)) (lf 3375413)) (node (node (lf 117659959222418) (lf 981879282807029804) (lf 117659959222418) (lf 117659959222418)) (node (lf 16711622839) (lf 1008923972731666518) (lf 16711622839) (lf 16711622839)) (node (lf 131407143526567) (lf 8191291225207982391364) (lf 131407143526567) (lf 131407143526567)) (lf 3187075)) (node (node (lf 53328528793625) (lf 8486529193584326639668) (lf 53328528793625) (lf 53328528793625)) (node (lf 5436416069) (lf 138001058430984) (lf 5436416069) (lf 5436416069)) (lf 8855513644349823500462) (lf 128652189450298))) (node (node (node (lf 9740205143287027277830) (lf 1026904284635545624) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 32438747504683) (lf 981902372551442490) (lf 32438747504683) (lf 32438747504683)) (node (lf 1794259) (lf 138001058758704) (lf 1794259) (lf 1794259)) (lf 3227913)) (node (node (lf 1204243) (lf 85770363158556) (lf 1204243) (lf 1204243)) (node (lf 16174686381) (lf 123153758814272) (lf 16174686381) (lf 16174686381)) (node (lf 105784551419033653416149022) (lf 6272586620770541846548) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375425)) (node (node (lf 12416393367) (lf 1008900882987483180) (lf 12416393367) (lf 12416393367)) (node (lf 8523358239) (lf 9150612001129799385178) (lf 8523358239) (lf 8523358239)) (lf 8121098313) (lf 981870490002604060)) (node (node (lf 123156108116112) (lf 1008906378532044854) (lf 123156108116112) (lf 123156108116112)) (node (lf 12175256455500754599946) (lf 1130534357749841932) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1153054011731837104) (lf 128649974513671)))) (node (node (node (node (lf 286739) (lf 119855223881739) (lf 286739) (lf 286739)) (node (lf 10773348923200854310916) (lf 900819989488533558) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129755929673868) (lf 1130525562327777302) (lf 129755929673868) (lf 129755929673868)) (lf 1728691)) (node (node (lf 9887652990688889487364) (lf 981868290106933272) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1351106279510458380) (lf 1035953265466703930) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1761431) (lf 8191020976244990836744) (lf 1761431) (lf 1761431)) (lf 3195163)) (node (node (lf 99516339626131) (lf 8412697168098940895260) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387137825643986964) (lf 8486484168583169130568) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1859683) (lf 8191291199919214952470) (lf 1859683) (lf 1859683)) (lf 3342687)) (node (node (lf 18143888236565) (lf 1080962874132086836) (lf 18143888236565) (lf 18143888236565)) (node (lf 13490495683) (lf 9150666047623862812768) (lf 13490495683) (lf 13490495683)) (lf 1941739) (lf 1080962875944468532))) (node (node (node (lf 872488965) (lf 126452293746699) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 8855464076158700388406) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1827023) (lf 1130500274231050272) (lf 1827023) (lf 1827023)) (lf 2039929)) (node (node (lf 1433745) (lf 9150359765465805717532) (lf 1433745) (lf 1433745)) (node (lf 401455) (lf 981894675969933376) (lf 401455) (lf 401455)) (node (lf 2040009) (lf 8191291192222633558024) (lf 2040009) (lf 2040009)) (lf 3326247)) (node (node (lf 84023517438318590189256710) (lf 9150620974244193681436) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 9150666034429723279432) (lf 101717107859607) (lf 101717107859607)) (node (lf 6778806309) (lf 8781532972581023940640) (lf 6778806309) (lf 6778806309)) (lf 3342703)) (node (node (lf 846764701413228684) (lf 900818889976905780) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15503794371) (lf 1080992561886003306) (lf 15503794371) (lf 15503794371)) (lf 110621361578709332567638062) (lf 109960491499578))) (node (node (node (lf 13221666949) (lf 9150287705672744402968) (lf 13221666949) (lf 13221666949)) (node (lf 12416508041) (lf 131948912050234) (lf 12416508041) (lf 12416508041)) (node (lf 14027399313) (lf 1130500274633703462) (lf 14027399313) (lf 14027399313)) (lf 17249018097)) (node (node (lf 5436219409) (lf 8855256896282189807644) (lf 5436219409) (lf 5436219409)) (node (lf 35737416622125) (lf 1008926169741606976) (lf 35737416622125) (lf 35737416622125)) (node (lf 1126020317460381850) (lf 8191048000041778364428) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3506485)) (node (node (lf 18143619768329) (lf 1116987273641410604) (lf 18143619768329) (lf 18143619768329)) (node (lf 1116994424628740248) (lf 8855473100950141190230) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 16040911015) (lf 3383707)) (node (node (lf 35736342700049) (lf 8855473082258443518004) (lf 35736342700049) (lf 35736342700049)) (node (lf 14027399365) (lf 1130534357481406472) (lf 14027399365) (lf 14027399365)) (lf 1974385) (lf 136347495383051))) (node (node (node (lf 13490069641) (lf 963853888912883736) (lf 13490069641) (lf 13490069641)) (node (lf 90068884478223274941366282) (lf 1080981565829988410) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134467) (lf 1130525564072607792) (lf 14430134467) (lf 14430134467)) (lf 3178765)) (node (node (lf 10134659219) (lf 1008892084880932892) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 1117018059967332416) (lf 1466419) (lf 1466419)) (node (lf 122610245099727) (lf 7674566191972782178324) (lf 122610245099727) (lf 122610245099727)) (lf 3547567)) (node (node (lf 101715631349897) (lf 8855473077860397006892) (lf 101715631349897) (lf 101715631349897)) (node (lf 11732696716321784971294) (lf 8855491117547673960538) (lf 11732696716321784971294) (lf 11732696716321784971294)) (lf 61030076604459) (lf 1080949681804935196)) (node (node (lf 2885984291) (lf 1080963973643714614) (lf 2885984291) (lf 2885984291)) (node (lf 15772278987) (lf 1130494775867523092) (lf 15772278987) (lf 15772278987)) (lf 1153054011597390000) (lf 136347495432203)))) (node (node (node (node (lf 1138821) (lf 1026943869671735392) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 8855401025763917086774) (lf 125905692565667) (lf 125905692565667)) (node (lf 6376005711) (lf 1130494776270176282) (lf 6376005711) (lf 6376005711)) (lf 8121147479)) (node (node (lf 10537246853) (lf 8855446045267516456984) (lf 10537246853) (lf 10537246853)) (node (lf 97318390292621) (lf 125352782102586) (lf 97318390292621) (lf 97318390292621)) (node (lf 16577650839) (lf 7231817306008113594376) (lf 16577650839) (lf 16577650839)) (lf 3391773)) (node (node (lf 99516339658901) (lf 981870489130188828) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517816152213) (lf 8855446071655795523656) (lf 99517816152213) (lf 99517816152213)) (node (lf 7181459523) (lf 909828290133966874) (lf 7181459523) (lf 7181459523)) (lf 3424613)) (node (node (lf 10477894764999764770828) (lf 963869282075672628) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15369543875) (lf 9150621013826612281444) (lf 15369543875) (lf 15369543875)) (lf 16175177901) (lf 100059450884103))) (node (node (node (lf 1409392645) (lf 128652189614186) (lf 1409392645) (lf 1409392645)) (node (lf 15503515811) (lf 1035927978309894198) (lf 15503515811) (lf 15503515811)) (node (lf 62128917192777) (lf 1130517866417356832) (lf 62128917192777) (lf 62128917192777)) (lf 140754200477880)) (node (node (lf 1695919) (lf 8412526031313100505116) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 1053952271081603136) (lf 7449468971) (lf 7449468971)) (node (lf 1117015867253129368) (lf 6051198665889813790732) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3260715)) (node (node (lf 100615582834835) (lf 1116978477951549468) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107986675685277846) (lf 8486484176279750525014) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 129757741859012) (lf 1071957877793341482) (lf 129757741859012) (lf 129757741859012)) (lf 3391859)) (node (node (lf 270367) (lf 8855419039062914973748) (lf 270367) (lf 270367)) (node (lf 15503909059) (lf 1130484879457419272) (lf 15503909059) (lf 15503909059)) (lf 132507192090831) (lf 125351036928007))) (node (node (node (lf 188423) (lf 819738698957897752) (lf 188423) (lf 188423)) (node (lf 12416589961) (lf 981894675969933370) (lf 12416589961) (lf 12416589961)) (node (lf 123709085524113) (lf 1130525563401519142) (lf 123709085524113) (lf 123709085524113)) (lf 3187075)) (node (node (lf 14026940557) (lf 900805692213379100) (lf 14026940557) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 1080983764853276736) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1826911) (lf 8191120057635816423436) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 1261025489527685128) (lf 1053936877918748716) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12685058205) (lf 1080981566769725526) (lf 12685058205) (lf 12685058205)) (lf 8121016421) (lf 3539327)) (node (node (lf 87046201075363972919787536) (lf 1053941277307781172) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1646729) (lf 1130491476795719692) (lf 1646729) (lf 1646729)) (lf 7583965233) (lf 109960491499584))) (node (node (node (lf 106507) (lf 1053925882802470936) (lf 106507) (lf 106507)) (node (lf 129204227498147) (lf 1026940568519524410) (lf 129204227498147) (lf 129204227498147)) (node (lf 1728709) (lf 138003608961118) (lf 1728709) (lf 1728709)) (lf 3162383)) (node (node (lf 10403111059) (lf 1080949679992602652) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 1117019159478976576) (lf 3557187603) (lf 3557187603)) (node (lf 123160269340878) (lf 7674638249566820237332) (lf 123160269340878) (lf 123160269340878)) (lf 3244363)) (node (node (lf 1269787) (lf 1116987274044571692) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 1117012562812010586) (lf 5033730115) (lf 5033730115)) (lf 131407546245347) (lf 94562295316491)) (node (node (lf 12013838499) (lf 963870381587300406) (lf 12013838499) (lf 12013838499)) (node (lf 129206509461699) (lf 1130517865612050452) (lf 129206509461699) (lf 129206509461699)) (lf 811059) (lf 981894679258415176)))) (node (node (node (node (lf 1204363) (lf 123153758814219) (lf 1204363) (lf 1204363)) (node (lf 12148056197) (lf 8855419040162426601526) (lf 12148056197) (lf 12148056197)) (node (lf 7449862223) (lf 1130511268944838682) (lf 7449862223) (lf 7449862223)) (lf 7986798679)) (node (node (lf 253969) (lf 9150611964845915668504) (lf 253969) (lf 253969)) (node (lf 8707709976289488486564) (lf 126452293746746) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1761433) (lf 8191075019440519381000) (lf 1761433) (lf 1761433)) (lf 3178789)) (node (node (lf 12147957909) (lf 9150593952646429409308) (lf 12147957909) (lf 12147957909)) (node (lf 846777897163571348) (lf 9150611991234194735176) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15369789603) (lf 828752502127362080) (lf 15369789603) (lf 15369789603)) (lf 3342697)) (node (node (lf 86322065875085) (lf 1035926877187342388) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490495621) (lf 1080989263351119972) (lf 13490495621) (lf 13490495621)) (lf 1957999) (lf 100064886784054))) (node (node (node (lf 9463472261) (lf 136347898544135) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298467) (lf 1116992771602710582) (lf 127005875298467) (lf 127005875298467)) (node (lf 101553901350691461298454544) (lf 1130496975964553252) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2056429)) (node (node (lf 2214731789) (lf 810733703289798684) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 981902372551442496) (lf 11879702699) (lf 11879702699)) (node (lf 6107521051) (lf 828743704692031500) (lf 6107521051) (lf 6107521051)) (lf 3178801)) (node (node (lf 100065759912082) (lf 7896026213243641315372) (lf 100065759912082) (lf 100065759912082)) (node (lf 12416639157) (lf 8412724221582542372950) (lf 12416639157) (lf 12416639157)) (node (lf 129757741613220) (lf 936856486981271620) (lf 129757741613220) (lf 129757741613220)) (lf 3424633)) (node (node (lf 253975) (lf 8486511179185817124916) (lf 253975) (lf 253975)) (node (lf 126458200129730) (lf 1130493675550572552) (lf 126458200129730) (lf 126458200129730)) (lf 131407411994831) (lf 126450682773515))) (node (node (node (lf 9739988966106397196292) (lf 819738703521300504) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101166211170440) (lf 1053952271081603130) (lf 101166211170440) (lf 101166211170440)) (node (lf 1728595) (lf 1130514568553513002) (lf 1728595) (lf 1728595)) (lf 3318163)) (node (node (lf 11879587985) (lf 1026906483658801180) (lf 11879587985) (lf 11879587985)) (node (lf 11879702701) (lf 1035951066443415616) (lf 11879702701) (lf 11879702701)) (node (lf 69825498701855) (lf 936849886958714892) (lf 69825498701855) (lf 69825498701855)) (lf 3244351)) (node (node (lf 101715631349911) (lf 9150548925446248644652) (lf 101715631349911) (lf 101715631349911)) (node (lf 4362559519) (lf 8855446081551400173658) (lf 4362559519) (lf 4362559519)) (lf 8121016393) (lf 85765799510027)) (node (node (lf 123705863905425) (lf 100059853570102) (lf 123705863905425) (lf 123705863905425)) (node (lf 14027399305) (lf 1130500272888872972) (lf 14027399305) (lf 14027399305)) (lf 132507191877809) (lf 123151745286155))) (node (node (node (lf 1155211) (lf 8855337958876459368472) (lf 1155211) (lf 1155211)) (node (lf 1053936882281627786) (lf 1117012562409111610) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14094467220) (lf 1130525565817438282) (lf 14094467220) (lf 14094467220)) (lf 3293455)) (node (node (lf 14161240211) (lf 8265042150715703230492) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 128651317035072) (lf 12148170915) (lf 12148170915)) (node (lf 53332689952801) (lf 8781587009179482718228) (lf 53332689952801) (lf 53332689952801)) (lf 3293521)) (node (node (lf 85232590957989897477251082) (lf 8855256909476329340980) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235326147) (lf 9150612004428334268512) (lf 15235326147) (lf 15235326147)) (lf 129207851638955) (lf 1080958477897957420)) (node (node (lf 15235080355) (lf 1035927976698970166) (lf 15235080355) (lf 15235080355)) (node (lf 15906513099) (lf 1130491477466808342) (lf 15906513099) (lf 15906513099)) (lf 2023651) (lf 1080973871060746312))))) (node (node (node (node (node (lf 548869) (lf 1035947770391609434) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 8486403093894271664182) (lf 55528894341157) (lf 55528894341157)) (node (lf 129756332376260) (lf 138001058545686) (lf 129756332376260) (lf 129756332376260)) (lf 2056371)) (node (node (lf 24740152582149) (lf 963853891597418520) (lf 24740152582149) (lf 24740152582149)) (node (lf 24741897609229) (lf 1080987063388209210) (lf 24741897609229) (lf 24741897609229)) (node (lf 1540295950055694358) (lf 5460866824533992112136) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 3277079)) (node (node (lf 29139004497941) (lf 8412679153700431380508) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 8855401035659521736776) (lf 1482805) (lf 1482805)) (node (lf 17248821457) (lf 936849887629803542) (lf 17248821457) (lf 17248821457)) (lf 3277151)) (node (node (lf 981870491076804746) (lf 1008905279020417076) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235375299) (lf 8855491120846208843872) (lf 15235375299) (lf 15235375299)) (lf 9224444022773874507946) (lf 1008905281906409524))) (node (node (node (lf 1597603) (lf 1117018059967332363) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 9150593966940080570422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695947) (lf 1130493677161185312) (lf 1695947) (lf 1695947)) (lf 16577781943)) (node (node (lf 647215) (lf 1080947481909264408) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 131949851967546) (lf 1433647) (lf 1433647)) (node (lf 1843401) (lf 8191237149027105013768) (lf 1843401) (lf 1843401)) (lf 3227943)) (node (node (lf 1237015) (lf 9150611967044938924060) (lf 1237015) (lf 1237015)) (node (lf 3691307031) (lf 1035937873914544200) (lf 3691307031) (lf 3691307031)) (node (lf 15772442787) (lf 909828290536620064) (lf 15772442787) (lf 15772442787)) (lf 3162479)) (node (node (lf 103914386137229) (lf 8265042163909842763828) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613957) (lf 1080990362862747750) (lf 1613957) (lf 1613957)) (lf 69826438324327) (lf 4295442439))) (node (node (node (lf 11074117765) (lf 8412417942723020161048) (lf 11074117765) (lf 11074117765)) (node (lf 11208532105) (lf 125351036977210) (lf 11208532105) (lf 11208532105)) (node (lf 132506252353743) (lf 1130525563267301412) (lf 132506252353743) (lf 132506252353743)) (lf 140754267504828)) (node (node (lf 5435957257) (lf 8264961085922410414108) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 1080981565829988416) (lf 16040452263) (lf 16040452263)) (node (lf 1126021967331868874) (lf 8781316788803793485836) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3391797)) (node (node (lf 1253401) (lf 1026915279751823404) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 8486529212276024311894) (lf 12416622745) (lf 12416622745)) (lf 15504007335) (lf 3219847)) (node (node (lf 35736342732825) (lf 8855464075059188760628) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535120437257) (lf 1130514566271811592) (lf 44535120437257) (lf 44535120437257)) (lf 1080995317913600174) (lf 131948912001031))) (node (node (node (lf 9731907717) (lf 1035911484024504344) (lf 9731907717) (lf 9731907717)) (node (lf 58827831877675) (lf 1008923970718318650) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728707) (lf 1130511270421233712) (lf 1728707) (lf 1728707)) (lf 3260681)) (node (node (lf 1543675923) (lf 900805692213428252) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 1035953265466703936) (lf 132503030833297) (lf 132503030833297)) (node (lf 105785658228184424664121374) (lf 828747003763834900) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3408193)) (node (node (lf 88520954912905) (lf 8486529189186280128556) (lf 88520954912905) (lf 88520954912905)) (node (lf 8523309111) (lf 1026940570264436826) (lf 8523309111) (lf 8523309111)) (lf 1621361844068073572) (lf 1008892087766876188)) (node (node (lf 123156108083344) (lf 1026920777309962294) (lf 123156108083344) (lf 123156108083344)) (node (lf 12175328513094792527882) (lf 1130488178797658132) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1085498367919390896) (lf 128649974513675)))) (node (node (node (node (lf 548883) (lf 119856096591962) (lf 548883) (lf 548883)) (node (lf 11611185315) (lf 8265105215404137693238) (lf 11611185315) (lf 11611185315)) (node (lf 129756332327052) (lf 1130534358420930582) (lf 129756332327052) (lf 129756332327052)) (lf 1126035161941164210)) (node (node (lf 9731940485) (lf 8412724187497681911832) (lf 9731940485) (lf 9731940485)) (node (lf 1351104630041640972) (lf 1053967664244621370) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14967038163) (lf 828744803935240200) (lf 14967038163) (lf 14967038163)) (lf 3244315)) (node (node (lf 10537312403) (lf 8486484144393913319452) (lf 10537312403) (lf 10537312403)) (node (lf 169328347742228) (lf 8855419050058031251528) (lf 169328347742228) (lf 169328347742228)) (node (lf 6913040483) (lf 6272613645666841002010) (lf 6913040483) (lf 6913040483)) (lf 3490145)) (node (node (lf 18143888236557) (lf 1116991671687921716) (lf 18143888236557) (lf 18143888236557)) (node (lf 13490495683) (lf 1080987064327864416) (lf 13490495683) (lf 13490495683)) (lf 15906726061) (lf 1116991671687872523))) (node (node (node (lf 1409359877) (lf 1080992562758418538) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 9150611981338590085174) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1958095) (lf 138001058627616) (lf 1958095) (lf 1958095)) (lf 25233924214)) (node (node (lf 1695889) (lf 7896017197248293535772) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 1008916274136809536) (lf 7449485359) (lf 7449485359)) (node (lf 1646745) (lf 5534689831825006821388) (lf 1646745) (lf 1646745)) (lf 3162411)) (node (node (lf 84023517546404981246148614) (lf 1035913684658733084) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669479) (lf 1080973870188331080) (lf 135802102669479) (lf 135802102669479)) (node (lf 6778560549) (lf 8191291205416773091360) (lf 6778560549) (lf 6778560549)) (lf 3482023)) (node (node (lf 846763051944411276) (lf 8412679166894570913844) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15503843529) (lf 1117021358905032810) (lf 15503843529) (lf 15503843529)) (lf 110621361578709332299202606) (lf 117653516009483))) (node (node (node (lf 13221798021) (lf 702645113209454616) (lf 13221798021) (lf 13221798021)) (node (lf 12416589989) (lf 136347495432250) (lf 12416589989) (lf 12416589989)) (node (lf 16175079633) (lf 138001058676774) (lf 16175079633) (lf 16175079633)) (lf 17249018081)) (node (node (lf 9731940489) (lf 9150404801462079504412) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446957) (lf 1026940568519524416) (lf 62126769446957) (lf 62126769446957)) (node (lf 794715) (lf 8781343810401557757964) (lf 794715) (lf 794715)) (lf 3522869)) (node (node (lf 18143619751945) (lf 94566456180780) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959775259) (lf 1035945570495938646) (lf 3959775259) (lf 3959775259)) (lf 16577781927) (lf 3408255)) (node (node (lf 53330676293657) (lf 9150620987438333214772) (lf 53330676293657) (lf 53330676293657)) (node (lf 1646789) (lf 1130484879725854732) (lf 1646789) (lf 1646789)) (lf 7584211025) (lf 136348770959418))) (node (node (node (lf 13490135177) (lf 1008889885857677336) (lf 13490135177) (lf 13490135177)) (node (lf 90068884532267570048622602) (lf 1117010363385823290) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14430134419) (lf 1130534360165761072) (lf 14430134419) (lf 14430134419)) (lf 3195149)) (node (node (lf 10403094675) (lf 1026906483658850332) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 125352782102592) (lf 3691421747) (lf 3691421747)) (node (lf 1008928926708973774) (lf 7674584206371291693076) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3227973)) (node (node (lf 10805780617) (lf 9150638997438796218412) (lf 10805780617) (lf 10805780617)) (node (lf 4362477601) (lf 1053962168028708954) (lf 4362477601) (lf 4362477601)) (lf 1630363545429098570) (lf 1116978478823964700)) (node (node (lf 2886000675) (lf 1116992771199549494) (lf 2886000675) (lf 2886000675)) (node (lf 14698504387) (lf 1130496974890811412) (lf 14698504387) (lf 14698504387)) (lf 974947) (lf 136348770959424)))) (node (node (node (node (lf 1204357) (lf 1080987065200279648) (lf 1204357) (lf 1204357)) (node (lf 12148121765) (lf 963870384271835190) (lf 12148121765) (lf 12148121765)) (node (lf 7449747535) (lf 1130496975293464602) (lf 7449747535) (lf 7449747535)) (lf 8121147447)) (node (node (lf 11610988677) (lf 9150593950447406153752) (lf 11610988677) (lf 11610988677)) (node (lf 95119232770189) (lf 1053968763756265530) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843415) (lf 7674539163777948139528) (lf 1843415) (lf 1843415)) (lf 3178785)) (node (node (lf 10537345173) (lf 8412724189696705167388) (lf 10537345173) (lf 10537345173)) (node (lf 103916265447573) (lf 1008916276150272072) (lf 103916265447573) (lf 103916265447573)) (node (lf 15504023779) (lf 936849887898239002) (lf 15504023779) (lf 15504023779)) (lf 3457381)) (node (node (lf 88521223397525) (lf 981883680853590068) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369543875) (lf 1035953267077333092) (lf 15369543875) (lf 15369543875)) (lf 1941733) (lf 100059450884107))) (node (node (node (lf 2483134469) (lf 1117024657037197323) (lf 2483134469) (lf 2483134469)) (node (lf 12282355879) (lf 8855491097756464660534) (lf 12282355879) (lf 12282355879)) (node (lf 12396644407632502259728) (lf 1130525562998865952) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2056427)) (node (node (lf 113261375783050) (lf 8486313007608072929308) (lf 113261375783050) (lf 113261375783050)) (node (lf 385063) (lf 1080973869248479296) (lf 385063) (lf 385063)) (node (lf 1794139) (lf 6124985642184786214924) (lf 1794139) (lf 1794139)) (lf 3309867)) (node (node (lf 118207768879251) (lf 9150395803058917769260) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 8855419057754612645974) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 129757741858980) (lf 909828291610361904) (lf 129757741858980) (lf 129757741858980)) (lf 3252619)) (node (node (lf 2080595991) (lf 9150566944242804670516) (lf 2080595991) (lf 2080595991)) (node (lf 15503909071) (lf 1130485978969063432) (lf 15503909071) (lf 15503909071)) (lf 132507192090799) (lf 125351036928011))) (node (node (node (lf 319495) (lf 819738699360550936) (lf 319495) (lf 319495)) (node (lf 828759099600830600) (lf 1008916274136809530) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 132505178546321) (lf 1130534359494672422) (lf 132505178546321) (lf 132505178546321)) (lf 3195139)) (node (node (lf 10805715081) (lf 963856087936090140) (lf 10805715081) (lf 10805715081)) (node (lf 11216124826914795126800) (lf 1117012562409111616) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332690034775) (lf 8781415867995595816972) (lf 53332690034775) (lf 53332690034775)) (lf 3440955)) (node (node (lf 1261025489527668744) (lf 1116987273641459756) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12684992669) (lf 1117010363788755030) (lf 12684992669) (lf 12684992669)) (lf 6913040457) (lf 981868290979348504)) (node (node (lf 88521223381137) (lf 9150666023434607001652) (lf 88521223381137) (lf 88521223381137)) (node (lf 14027399365) (lf 1130493675819008012) (lf 14027399365) (lf 14027399365)) (lf 1657386792661942320) (lf 117653516058635))) (node (node (node (lf 221195) (lf 1080947480969347096) (lf 221195) (lf 221195)) (node (lf 129204361715875) (lf 1035947767908483130) (lf 129204361715875) (lf 129204361715875)) (node (lf 1728661) (lf 138004682702958) (lf 1728661) (lf 1728661)) (lf 3211535)) (node (node (lf 12013723795) (lf 1116978477548437532) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 126452293746752) (lf 3959873587) (lf 3959873587)) (node (lf 122610177982670) (lf 936849887495585812) (lf 122610177982670) (lf 122610177982670)) (lf 3293515)) (node (node (lf 50031738724379) (lf 819754092120686644) (lf 50031738724379) (lf 50031738724379)) (node (lf 1614019) (lf 8486529217773582450784) (lf 1614019) (lf 1614019)) (lf 131407411962059) (lf 1026915282369413164)) (node (node (lf 15235063971) (lf 981884780365217846) (lf 15235063971) (lf 15235063971)) (node (lf 129207314768067) (lf 1130525562193559572) (lf 129207314768067) (lf 129207314768067)) (lf 679987) (lf 1008916277022687304)))) (node (node (node (node (lf 1335435) (lf 123154631475296) (lf 1335435) (lf 1335435)) (node (lf 15369412773) (lf 981884782781349942) (lf 15369412773) (lf 15369412773)) (node (lf 14027448523) (lf 1130514567479771162) (lf 14027448523) (lf 14027448523)) (lf 16712130791)) (node (node (lf 385041) (lf 1026904286380720152) (lf 385041) (lf 385041)) (node (lf 8707655931444491223180) (lf 1080992560946430010) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101255881) (lf 882806691161735176) (lf 15101255881) (lf 15101255881)) (lf 3195173)) (node (node (lf 10537312389) (lf 1008892086894460956) (lf 10537312389) (lf 10537312389)) (node (lf 828761849185206420) (lf 1026930674659786824) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15772475619) (lf 8781388857392947822624) (lf 15772475619) (lf 15772475619)) (lf 3359083)) (node (node (lf 103914386186389) (lf 1053941275965259828) (lf 103914386186389) (lf 103914386186389)) (node (lf 15369576645) (lf 1117018060370149476) (lf 15369576645) (lf 15369576645)) (lf 62129856929895) (lf 1026920779927552054))) (node (node (node (lf 10000343173) (lf 136347898544139) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 109955995140154) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396716473473078722576) (lf 1130500274499485732) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 2056381)) (node (node (lf 3288473613) (lf 819740897981153308) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 1008923970718318656) (lf 11879702695) (lf 11879702695)) (node (lf 52232909840411) (lf 7231790286609372577804) (lf 52232909840411) (lf 52232909840411)) (lf 3211569)) (node (node (lf 117657945956498) (lf 819749698637578284) (lf 117657945956498) (lf 117657945956498)) (node (lf 101717107974297) (lf 8486511197877514797142) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892455) (lf 936859785516154954) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 6375596055) (lf 8855446060660679245876) (lf 6375596055) (lf 6375596055)) (node (lf 126458200178888) (lf 1130494775062216712) (lf 126458200178888) (lf 126458200178888)) (lf 131407411994799) (lf 126453166161978))) (node (node (node (lf 79791760533807327459983364) (lf 83567179153432) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101166882275464) (lf 1080973869248479290) (lf 101166882275464) (lf 101166882275464)) (node (lf 6107619411) (lf 1130517867088445482) (lf 6107619411) (lf 6107619411)) (lf 3514795)) (node (node (lf 14027071633) (lf 1035913683047759900) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849709) (lf 1053965465221333056) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825364451415) (lf 999900281742016524) (lf 69825364451415) (lf 69825364451415)) (lf 3277119)) (node (node (lf 10805780631) (lf 8412724198492798189612) (lf 10805780631) (lf 10805780631)) (node (lf 8523358267) (lf 9150593986731289870426) (lf 8523358267) (lf 8523358267)) (lf 8121098341) (lf 85766202163207)) (node (node (lf 88521156264080) (lf 900819985864540214) (lf 88521156264080) (lf 88521156264080)) (node (lf 1663051) (lf 1130514566540247052) (lf 1663051) (lf 1663051)) (lf 132507057660081) (lf 125351036977163))) (node (node (node (lf 1269899) (lf 900803496814116888) (lf 1269899) (lf 1269899)) (node (lf 1053937981793255562) (lf 119855223881786) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1761367) (lf 1130534361910591562) (lf 1761367) (lf 1761367)) (lf 3326223)) (node (node (lf 7748434236364146507923) (lf 8412616103305648078876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 1117024657037197376) (lf 12148170899) (lf 12148170899)) (node (lf 1585320401457250336) (lf 8781650059574266019860) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342673)) (node (node (lf 85232590957989897410068490) (lf 819754096684089396) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1663171) (lf 1026943868799320160) (lf 1663171) (lf 1663171)) (lf 9224444023324234498250) (lf 1116987273641295883)) (node (node (lf 12013887651) (lf 1053942375476887606) (lf 12013887651) (lf 12013887651)) (node (lf 14027415693) (lf 1130493676490096662) (lf 14027415693) (lf 14027415693)) (lf 2023635) (lf 109960491941960))))))
set_option maxRecDepth 524288 in
private def p26581 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc6dc8e7e8def0a0431b8c170dee020473e4e7b84ca0a0431b88351cf636e460b86f71cfb07a413e497b8c0618f431b897b067a267c18482050a6e3a2a4bdc63713fd0be613286070bf618dc17c897a85ef181c2fd863704ca0d4417c82f712f70bc437b8db91cf60d7c73e8e831b7201fc31f86390c0e17ec31b833512f60c7407781889cfb18fc3038637133e27fc19e831a8def0a0431c863b0c7a18dc60b808104fa09ec01381f303f202d415382bd058a0fe46098c151832309460f828900ae08ac03d841b17a61aac385867d0dee0f9c1ba8c1d080630842f480cd0ba602a41b48bac84cb099473e8e891d0e0d7c7468c1b086e09141278bb9182a306402980c51b760a1435586a317a61c2c3a286690d7a0b6c2ea8c21080630741e4803300c13a366098c1b0c0618f431b853713fe3a2e19e899f040e2ba2743c6030c7a18dc51c8e8b18263a3419e8e869d1b18fc30386030c7a18dc18d8e869d17306c31b863b0c7a093c1a18c1915fa0a14167836f17a62eb460880d10bda113c0f34e898c6e3a12743c9d5040e14dc5cc4e7d8c6e39f4742c36706b62bf2740c55f173139f66dc86070bf618dc73d835f1cfa3a04741c245067627fa740cdb90c0e17ec31b8e7e9cfb36e430385fb0c6e39f473fc33513fd39f66dc863713fe181c30185fb0c7a18dc19d834504762bec29b8af10aaa2ba273dc6070c0617ec31e863714720cd419d8345048a08ec5d78537174615545cc443784aa094c60c82831825071606580a9038a10da73cc07f0c7203bc0ce81869b5b03446d64e77982e15b460f4d5d9aba2ee273ac6390c7618f431b8d59086239ce2f685c69ce3109405b4e6f88323922736c0cf1c3939ae0778d9a97d72fac0a48bfe9bab02a46ea86b09cbf1d143574bd79cbe2f5c5ed4e698c7218dc6bd8c5c9ccf1cdc3534e6598062fbc5e08e63829604aa730c0c5017e2eca72fc289050a30f272ec6990ccb1cdc3324e5b8c7218dc6bd8bc69c7f015c71f4e598ada314272bc14d03a1395631c863708363922729c055015237cc0994e51819a02a2727c74d0da5393603a82890119392e31b8d7a9c9335ec6284e47819203145dd4e458c6e2bc457985a515f9390e3588dfb05ad39060c5817a97af0a0c5eb4167807e059a71fc02f00b938f63a3866e9b6b36d416b4e3b8c6e18e46bd4e39864a36ea71bc639019203346148d5918a538d67068c809c6738345f14e318b4a167c5b74e2f81aa38b6023809a9c5700441f24e2984da1a94713c7470d61389601e8d6a9be337c43534e2380ae384a706c42d1c19022e054808b1c4319d43a2866c9c3f02fc14482d69c3b01f401e809a9c3718dc54e85a1152d056631f8e1900e2056c0ac81aa9c3318fc01e803f035d385e33c80a89c2b07a413f4e1383de08b2706c6391c193846011827e9c1f377c6164e0d892613da705c6390c6e106c704cd7b18d1381e06f8e058a12079a6dcc07f1b71380e28184f29c03140c0f34dff9af6307a6fec05d000604aa16cc0cd082e0b62361c6c3082e2f226fdc7470d7d37e6041841f016d37b66f680a89bef1cdc3424af38c6e2c0457c85a715e537d631e863b0bc937ce3428df18e6e19e26f6c67b1ae204aa361c2af1bda2f2416cc0a90ba619f416c865d8cba1b0a6f7c07700f2305a6f6c0cd018a2f226f5c3950a6937a66f48c409b5b01f40d18dac9bd30a0c62d4de78e8a1a0a6d8c05d015236c43314de58ba20b6a348c7290d21378e31b81f904fd35de6bb82d49b8f371c3514de1836e04aa6efc1991ba137763a286a29bb71d1c3464dd9854a07cc13f4dd781521a346eac7470ced374e0548db10d2d374631c818580fe061232ac6550cc601726e7c22b1b9b1a1c39486a89b9704ac02e8dc98d06371e3a286629b8b00f46b64dc38d1207bc1158dc18cba1aaa390c7490e4136fe35580a90cba19f26dcc6391b7136f603f8db89b7707bc1154db981ea06226dbc2d51b6b02a46d9c6bd1b631d1433a4daf8c7218dc06682d50d7a195433a80a9082636a26d6c045013536ae31c8637083236a66bd8c7e9b4f18ec2fd8da5868a18d26d1c4d50a1536861d285349b3f180c2fd8d9d847615426cdc6391b3301fc0c44d878892178a3a5c5e50bda10942e541fd9b0e1b4a0fdc1fb03fa183a330c6610e950246048840e9b2f0bc46cac62f0616364e39d86c78e921b1a380c7010cc3198439c862e9b230bec18e4d8f82020c2a6c6c64d0c69362e308862e9b1307d401446e58cc21b92368c74d0da1361e3a686c48d170bbc185465f8cbe1a2a6c2c74d0e01360e6c0860e8d931cfc3644d81804600942944d7f8252120a6bec597074a101a247c493091e03fa6bdc083084e0dfc1fc4d7985ae35de3518d758e8a1af26b9c3bb0c4a0ee20b3c0d702ce01c26b8c7290d0d07de059802883eb07d40fb860e9adf109c1dc4d6d81be05bc6b5c3dd00e135a606b815b03bd10ee209843a9acf035c0b78d6587b601c26b1c4b71ab235726b0c5050846116a551c6371545357e06e82ea9abb2f1c25f8bca9ab710841e6837707753566282842309e50f6606d83d900e1355e21083d3077135561ab86469aa707e413c47138e921c4a6a8c59b0c8d11562a68d46888b111422a80b69a9f1d343a54d4d8c2a18ba6a5c6170c5d352623384690051351e0fc82c30481) (q (ReplayFast.packedGroup 6 0x15b41f44de38566378a752c7450df210e2751c6650df53a862b68e9a9c5318dc7144e9f85660d3c007801102fe0f8c1384e9d8c9203ac25f817b09a6139a74dc4bd14f11f0e0a687c29d3319d40544e9786de0d3c4a04e959bde305c0f78dbe9bff18e431b84191bfd3a4e054836f1b6736cc16d4e91869e29ca747c2bb056e315a746cd7b18f93a2e1b78ad89d07198c7414e898aa20efa743c6390c920d3c25d8a7e9d0b15b453c4dbf9b7e08b25d1c6390c6e106c5d14e8387760f0c03047358e921cd42fc4bad8c722eb4740c35b06c229fa73fc63913ee2b6473ec367148539760298e5c86d70d3c1b54e6f8cca1b02032c05300c93976018805c9c8b053406182ab1b9538b663189551891195602986549c5315342e54e158ada31f26fec02d005e2f6473c8bec9be318e431b8e6e9bc70aec6314dd386de0b6a6e5c0531b561c2c355822b001a00146e54dab80a619a43448dfc9b3710746d54d759be208ba5d6c639143e0d7c4f14ba39af630ca32ac6550ce92e6620c80a896a30c9c6024437886e292a57cc67d04d61ade38586b695d32ba4612495583e62552578c48b027d2ba61a78c628ddf1cdc3774aa383e60a8214ac07d0c6e0a5413d4a9f9c4202a254bc67701512a3e16085e294730d3c62c497181021dea359c6b306e1255631b8081052609f241ace5d03a120ce03c826a8fd31c1405447e7857a09fa3bdc6370ef51b563a486d48f87014c06181b303a204ac6fb86988f831adc3858672853301f406982991c591ace35986e88ef707e4161827e8ea71c2c32d474b802e00f40d881868e7b374c0e947058e5219ea369c5dd0b8d1ace39f873c85f319f405442d98e0a1c443a9426f85e20c2a132c26505f209bc6dc86d305b21acc31f86070bf618f419d8335046e378c122829d0f851b4e359863f0c0e17ec31e87c3086e0cec19a82371bc61d2a21bc637086d09be31b826f0da610de51c843715451b4e13782d88d5f1abc6ba82d485b318dc3bd426f84de02b417c8c19055a099430385fb0c6e0c9411b8c1506660cec02b8345067a0d0c3e08263058a309416c8c1106de2bf4324897085b3309460c82ad0c7218dc0f387e90da62bf41b486491846356461087e705b11fa66128c190c7218ec31e8637154619246118d59184217a43e2c5d3153d1b4e31b835f13aa2ebc17883510da61d3439c8d4d092e2d423e1c6370f851f0602b8c171bde07bc7148dba84df0be4132826f0d6618dc6f187c10f8725544a547c18c7e18f414e824518351dee51c8a4a8d6718fc31e8637010201f4150877a84df305417c8c19055a099431f863d0c6e2a3c60887c11546252c3e287c314960d844f58a9718361a9c1a187370d6609bc60b827f03e60a94068809903bd1f065478c110f82305417c8c1904ca181c2fd8a3906660d0c3f480b9018a033405f81df03ce2ee46108bd302b201f422247e994720c9402b82ad0c6e1fa41af835d106a2a5c35586a30e161d1433e86bd05ae1734574883301512ba631b8411016e171c06f8c25082e308254bc0570c6e2a5a3f4c0570c6e1fa416a86c10e6e1a9c54bcdbb0456385460b4a8f8f82305402b82f918320ab413286390c6e06d41b780c90fce2b4c57e8db709c225c67068c228f83305430385fb0c6e2fec19d8327147227aa3a5c24505390be613282f90c0e180c2fd863d0c6e25c41728a390e960d7c5d687c10666090c11d85371746154c5cc47c18c0618f431b824f068a14dc7408bae8e970be43e0897114720b7417286070bf62a3c11d874b06652a3e31b85c31c8a30924b8c2f90c6e25564b8835f12a91f0617c86070bf636e43e08249067628e631b8e850c6e28e41af89fe8e9718dc301824f0c7a14dc12485fb12aa2ba417282dd15f2154c3a58af08dcb1b9436947c19b72181c2fd833505f218dc3e089ff06ce2bf23e0c6070bf60cd417c863706be0d6c51c42f98c0e17ec31b8aa312960b9416e8a9f14960be46dc87c1066a10da3e0c637153e180c2fd863d0492093c29b8a8f0aa62a5c3a5c551085e171a17ccaa30c0618f431b836113d6306c12783450a6e2a842af8a8e84cb0be41328aa30c0618f431b874b1836093c6098537151e081c4c5833d0f811d2e55186070bf618dc6dc874b1b3539ee211842908151d2e6dc8aa30c0e17ec31b824906761f0217cc2651546181c30185fb0c7a18dc17c8db91cf61d2c525836113d60cec19e8245131630fc29b8207151d1d2e31b874b1495364e6c983088e9736e455186070bf618ec31e8637059e2a7c1b089eb067608ec11b874a9cf736e455186070bf618dc6cdc3350f83292c21bc36113d50be660d8c1904ca18dc5518639086e02d417c8c130506305c1628c250c92308c27987c1153e0b3c52547c18c7618f435fc44f0bd10be61328c19086e18dc3e28281048a094c5dc80c505f2305405a8c19055a18dc3e187c11546305c16481ef04e21acc35887370e8e1a9c35f8dbb1c260d8429f897b85b617342e04437855a18dc13287c30f8a1f04551828104f6305c141843718262ee412280c5182a07bc13886b30d621cdc3a386a70d7e36ec70983610a7e150416d8c250b9a170a37bc2f106110bde03f863705ed0be60f9827c84cb18dc742826485ef09f40118d9a84cb099417b86d30e9a1b1430385fb0c6e0be473d835f12f6) (ReplayFast.packedGroup 6 0x18e431b8c61190a35ec1a78e8518f92ba603b80531aea004415f8eb501522ba46ba8eed00212ba66ba8011057e25c425d81750c72390406e80b70f62203c3248ae89c8319ec394870709aa00444b884bb0c723a443248a7f09ce0d3c27e8c2a9c5b01f4041840a9c2b18e453f8a7309b629926bac1b9002225c42178de300ee014c054867b0e521c1c33b87470d1a02bc21984bb0c7218ec31e86371e46057c6ba834f14f229fc2d085e314f535d62168c6082bf25c403b86390c9213ac53f84e708fe0d3c27c84fd1cd23a746158c0302be04fc0f080e51c811b4e6ba80a88d3b0ac46dd420b8c6e0b043694011802218e410584111dc618e431b869d1b36321420d8e8c8d3b104431c86370582171c6bd85dd1902106463d420b9de606e403b80530022082c34e8e8f015219ec39487070cee1d1c37986750e8a198c25d86390c6e35ec7168e83069e29e470a8a7e9d0718dc31c8d7b037201dc7558e891cd20af47414eab990231840708ec69d1301dc0dc869d0976180c2fd84eb08fe3aac1e18e889d5712ec03b8a549c5b06e403b8053015219dc3a386f30d621a3425d8e2d1d3e36a234ec6370582171c2ee8f1d18a6317c15b81ef1d91082e0dc8011097601dc02986390c6e02cc05a842f1d1e02a433a87450cda198c34e84211902320c3248a7f069e317c782895504fe09ec0168c450032008c0f482811cba082c0448147060e041c0c5812517e93a7e74f83e48023004431c8eab1dc53b1e04082bd016d3af61a787b09d5710b40084a559df20f92008c01107d318e431b841508263a32008c1b91d5612ec03b80530c72295474780a90cf61ca4383801118aa315c3248a7f101e139c1a784fd189630a415e837381ba02da008c6370c7235ec03b81b900a602a433b87470de612ec75e801106e60d3c53f83e9037201dc25d86770e8e1a341a7817f01ca3a44761815f1d5b123409f43738cee1d1c37984bb00ee3ab2008c3c300ee06e4029837300223b1c1dd4ebd8c6e18e46bd86770e8e1bcc34686750e8a198c0dc84bb00ee014c7908ebd069e29fc0be817f0316000c02f81471e4a0fa61f48f189e4b3c947484ebd8c6e18e46bd86770e8e1bcc0dc84bb00ee38b475e82bd07ca3a0a792c0dd03bd29560dc84bb00ee014c31c86370582171c2e585cd0a7e3c747928c5518960f2c159834f015229fc52a867507621d1453286f909b610f2792c1b900ee0adc1e58f1f80a602a433a87450cc601840028dbe9e3b18dc040827b05ce02da755c411097601dc02986390c6e06e42178e8f015219dc3a386f31af63c8c7558ead069e0fa453f8f198c9231f2756c4330c7a0f9478c8e689d57014c25d842f082201dc0dc8e8f01523c8c33b87470d1a19ec39487070c6e18e46bd8f1d1d5a0f0c33c87370d4e0dcc007801102fe0d3c755847f077a14fc1164eab8372104405a80b30c6e3b842758c0d18c209fc2468f1f1d553c8e33b87470d621a340dc80771b5238b474f8f229e3b06e4208807718aa314462b864909ce13e427e8e9d18523c746004ead8c6e18e46bd86770e8e1bcc21984bb0c7618f47908f231d5a19245b78b11075e2dac2cf85e316e53ab60dc8411016a02cc25d80771d593c8e33b87470de6104425d807707ca36a2756cead18fa0fa463044eb8c9213aa790c6750e8a198c77c4e91886618ec28584bb0c72321461c8e2d09fa3a4278fc02302be04fa78ec15f1e3702bc0f34f19852a102a755c6070bf63aac0a2813f02ca0cca755c1b9016a02cc03b863700460394076827f02fe05ec1a78eaa9e2f02a46f9812c9e2b01f42054f138c7218dc788c08307f1386e70d8a989e1f174c6da4f0d864e15b44f54f0b857e02da784c639185a35646354f078c723c146ac8c2b052a2f52782cbe1052a317a781cc63052a2f92780c63b0c7a18dc21984171b5239ce1638e729dff0dbc5254efd889e17b2605ce3518153bee0298ec69dc306e403b8ee09d93014c31b8ec89df3014c00380609def108c2188c8289773bcc25d4ef583d236fa779c639085a3b8a778c2bb00ee06e431c8c4b1c1a10b460184f701d60c9c23f8e529ddf14042794e2d8cf21cdc35386750e8a198c63180810ef6315c74780530c6e38b415e81eb1cba09fc115814700460c94193813d181d3bb61638e289dd70c9c6e54ee9855a0adc6264ee78c7618f431b82c50b8e3b2c2f64ee58c7210c4771c48909ed3b8607583271ca50a5615e82949dbb020c76e4edf86f2034c2074edd883e038405b4edb82ba381276ccc7b0c76142c61984fd15153a0e029863701021dec13f8c51004e07a40f982b9188602a401886751b7e1d1429f8e82897718e431b8d7b097612f463e4ead80a618dc3bd827f18aa07cc15b8ead188d3b5e06280bb17b93b5627e87b29da72f7c1508ed1850a3a5a765c63f0c7a18dc040827b04fe02dc0f98eca9d9f173416d4ecd8a7e10bc2e54ecb81aa0a92764c5cb1d8f14fc6df4ead815200c47564ec598c22f6c62f84bf07fe3172761cc0f01d60d3c0bf4ec198123afe74f83e89d7b0f947344e158c92385275dc67f01513ae660684bf18113ade64284bf1b513ad64b88e291bc53ace734841b18c536a631c86371b513ac673484bf18c13abe0548ead8cea1d1433180609d5730ac0c68bee9d53014c0a6812c9d4f099473b8c2487d3))) (q (q (ReplayFast.packedGroup 6 0x383419d8e5986de39fa724c6390c6e3a3271dc6391dde3212718c343066538ae003800f0c7218dc641841b1c1735ec63d4d759c1631ba63cc0070022311473484191dca3182622c4111dcd30ee6358c59058a3b2a003cc79001e004425d807700a606e40038971055a02a433b87470d1a1ac43798c3b188a0ab40dc80770c720d3c3d8817f02fa35d400680e901d6062c1358281050a0a0c71d8e2b1d823a747068e409c572fe45f28c4900963a126bac63914fe18dc53c863b0c7a17a46ba8c82988b30ec00781b900ee014c63c8011000e25c415680a90cf61ca438384bb0c7218ec31e8c631d6a311427b8e411b5319242f285d116e5311663184bb08fe12242758e40975b2eb473f4c3b801e06e403b805318f2001c15680a90cee1d1c358868d1b52003c00884bb00ee18e41a787b102fe05f400680e9031609ac1408285050630ec5fa8be1188a39cc02580af013536a64b88c5f187710947764007837231e403b805318763a3c05486750cee19e43a287470e6e198c35e868d0d4e001c25d8e8f0c7218dc1a78a791c7636a472c8c569b5306e403b84bb069e05fc00180e50c7229fc0298dbb1c2601741928da9028e04f476140079876004425d863b0c7a001c62b8ef31c923152003c00f037201dc0298c3b1d1e02a433a87450d7a31e400884bb0c7218ec31e86371c623a2c7158ebf016a14fc0038da916de167c2f28b729b5318e431b85a70b4a3c6453c400780ee014c05486750e8a198c6d4800700c20f0c74183be9d1730ec63c800f002212ec31c82c918c63ad47788e410c92203c05b80df1d1630aa718c6390c7618f431b8c5f0bd2320c75f853f1c622db275fc081015219d43a286bd0c6e1b4c6df832503d22eb413e828105a938ae0408c790c6e38aa742c0d5013538be13e82811b6938ae13f8e8504f530ee0dc8e2b056638bc03b8053015219dc3a386b10d1a10bc63c84bb0c720d3c53f87b102fe05f4006818b04d60a041428283187625ee02980a90cf21cdc35386750e8a1af431b8dbb1df60d844bd4e2f801e06e403b80531c560acc05486790e6e1a9c33a87450d7a10bc63c84bb0c6e314c0f78dbb1df60c942e08bad1d9d38ae75f81b9085e31e400884bb00ee014c30385fb055a02a433a87450d7a3b9c7348c4b1c56173416d8dd3175a30ac19d833301be3b6a715c07700a602a433b87470de610bc25d86370b8238ac77d4c3b97b238bc61d4ebf98f2003c31b8c5318be0adc04082c504fe09ec0dc8e8583d20a0477c4c79801e004463584bb00ee014c0dc8c7918de0aec05486770e8e1a3435886f302be3a144b88ebf18b13a162108c6f097618ec31e8e8518da392632485e50c7218dc5b786030bf638a65b9859f1c1315445b54c798022003c63584251dda003c0088c6b084a06e425d807700a63ba405486770e8e1a3435886f302be3b9c74f8c58801f004431d863d0866003c20884131e0217b420b84131b520fa420884bb0c72181c2fd86370b8e0b147348d7b1c1a314419d8c0914ab0d3c19389e282bf18e431b8e08801f10cc008863b0c7a003c2f484bb0c7229540af8c7912e239247148ee31c8139260078c7912e2378c03b8053097606e405486770e8e1bcc358868d1c9131e60dc800f1d1e01dc02980a90cea1d1435e8a550866004431d863d0bd212ec31c8c790ba62dcc53d8f1986be0b6a63cc00f1d1e01dc02980a90cea1d14331815f1b52315c003806107860f1c63c837707723a0e23f848d1dc2303a003c07700a602a433b87470de612ec00383e482bf003c74189711bc606e403b8053015219ec39487070cee1d1c37986b10d1a25c4057800f097610b4720815f1c913a0e0dc800f14aa3a3c25d800f0866004431d863d0bd210b405a80b30c6e3a0c13f827b03d20a0477c8c571c52315277cc07700a602a433c87370d4e12ec6db822b064a2eb2741c07700a602a433b87470de61ac43468433002218ec31e800f0bd212ec7208e291c9336a474f8c629c5318e42e9864916e5295621980110c7618f400785e9097618e431b8c6f1c5235ec6348e831d0a31b43248e4914a93a1631c8ee294ab06e403b8053057602a433e870b0e5619ec39487070cee1d1c37986750e8a198c25d864909ce16bc21a8a549d070044040877b189a0aec0dc84bb00ee014c31c8637016a10b413f8c6d03d219246df8e4996de167c5b9400f88660044007842f1ce5003e0dc8433002218ec31e85ed00ee014c2198e85055a02a433b87470de61a3421784bb0c7218dc2e08e83069e05fc007800d1df60f947244e8388663a1421786370b8e0b141e58e829d0b004403b863b0c7a18dc0dc842f1dce3bb462c8c4d1dd207bc77d85ed0b8139ce31d863d0c6e39ca741c07700a602a433c87370d4e19dc3a3868d0cea1d1435e8663097618dc6258f1f00c214fc00180050b8205fc11585cd06b60b6a714c6390c6e28e46378a7914fe35d62d08a7a96db18e431b8b7316da169c5b44ae99d3a31ba008c01112e20afc57484111c52366c7414ae995d2004415f897109763ad47148e851d9218e46ba4ec98c72318c62f864901c2203c05b4eb5885a10bc7448e911c823a7631c834f0c9229fa748c42f0842320a744c42118bd35d61a78a7f0f62192405b80e119052ba60dc8d7500222ba47768e8592e23a0e25d8ef31c83) (ReplayFast.packedGroup 6 0x14fc1fc8e1300f207bc3558efb0e161a245748c09064e04ca574c6070bf60cec003826507c22eb2340c109085e12e403f8db91ba2057c31c818901de25ec1628ee900a61a046258dfd18022fb462a8079029637c46d84681821210bc25c807f1b7237440af8639031203bc4bd82c5004a3ba41fc8bf715d21a025fbc6370b8218ec31e83bb07a217b2574c1ef00f2014c29f8efb1c2610643558c0d17ee1c2c193814b1b5525ee31d863d0c6e171c05b85ed0c7e2ba21fccbef07f2300a25ccee9000e18e460f8c151dc6001c7738c1703de099403d8c19018a014c31c86370022308c6ff8efb12f617042e68db504ce12e453f4ae981be03540d8468398a21a066048bf307f30c9c0a58dca87d3001c31c81bd036a00447018bfc82bf030c0628e0f1dad04be15982ad18b104260af86390c7a18dc574810912e20afc1f48e2118f210cc04183f91dbe3c2a084c6390c6e35ec0af8e8f15d2001c13280530c72181c2fd8e7700fe36e46e8818907d20cec0c580e501de0af470884f708fe370c734856d18a230245f98327005e052c09786830e8a1a040844e699b72317460181bd0175370e0298c0f18c6315c0de83271b86398a708c2bd0c7201fc0c480ef01ca36e4003826500a6004470880bb1cd239246288c0917e607bc3248327029627c409582670d0e24fc39482df0d5228ec2cf8230817718e403f818901de03946dc800704ca014c03d841b0ada312c5f78c0302960c9c09586870e5219ec05480c3017630ac6ef8bda9c23001c008863900fe062407780e51b72014c6318c851cc601e46cd86870e5219ec70880a89cef18dc63c8081057a09ec732c2e3016d384606180bb1c210fa631f863907d131e60038ea695d3001c13286390c6e31e457489711d223a242b68d7b084231ea710c00704ca30846128edd1ced2ba60038c791c42004405a80b302be18e431b8e8f1cca36e40c4802301ca03bc13f8d7b013e10845744e6588423082710c0b50166001c13286390c6e108c77b8429184231ec0c4856d004609fc62f4c79816a02cc0af80070c7210b40088e6512e2378c7108db90312008c0778c790a7e25c46f180070022031c208826500a60ebc7418079015219d433e87450e16198c3958e8b0ada392432485cf0b5d3a2e0638053181e2fe4017814b0796017a741c63b0c7a10cc2f18c6318c219242e783cb165d3996003842d0022057c74780c7016a02cc31c86371c4236e40c4802301ca03bc13f8d7b013f1044003826500a6027c03c80a90cf21cdc3428e630ada31446048e2917e5398e0298c0f17f238a462b409f882202d4059805300b2027c6258c0300f60c9c0548df31cc938860638411016a02cc003826500a618e431b8c251af639dc60f8955052a09ec03d8c1317a60a0405480311c42023271ac1bd181e3024715c56d180538a61938e629c2330e46ef8be49c1718f47164c798c0e17ec1208249066912ee15b8c4a82bf082c16080070c7e18e4217815f18420fa603f8dd1031203bc25d80b682bf18dc1058ae9085e0b042e3815f056601e400380531de600441f480a90cea1d1437c85cd04162ba41e5843897c302a4752867495d3001c06180bb018e30d45f08ddf18411cc601785d7829601720afc20b000e18fc31c815f12e2305c03f8dd1031203bc2178f0b0977034c06e81b084171094105415f82be0b040038637085e172c2e3853f1e3a39a462f8c4b00f6104c15b83cb1de6004478f415f8176031c782409f800e18e431b8c1f18ba38440c44011837a07046068db91845001e00380c7018a030c25d801102be027c7848ae918d9027e0af82630976001c06280bb018e004404f80c30c7218dc1a78a791af6175c74e856d1c82356461945d78c72001c05c84bb02be0d3c3d880c3018e004406280bb013e108405b82e114f6290c2eb87310ef71bb4375837082bf12ec00380c5018e0044061863902be3b5c7848c6f18b201f4636877b0c92313463c854116d531e600380c502be004476b807d18b21dec30185fb0aa130ee284845a82bf12ec00380c50176031c008809f01863c1c0af8971057e31842108ec882bf001c05d80c3018e3c1c0088f03097602e431c86030bf618dc0af8eab0c922dbc40780b705c238a20afc4bb000e031405d80c70022108404fc6390c6e31ac6418f05069e29e42b68e0a802312ec5d68011084a082c00380c7018a30ec1a784bb01723b5c03e80b7058e31340618c2d013a027c03b80530c0e17ec192833b066636ec0ae8e350d55004600380c70176031405c8c6b17c20b0403e800f885e02da003c007002212ec31c863718f2003c6cd8d751c560d3c53c8a7f0b5232146ac8c39014f0dbc521400f800e104477684bb0c0e17ec7418e8b097631e4007815f000e2eb41a784bb0c72315405280a700ee014c30385fb064a0ccc6dd83430d56290c385836f0d2630dc0be80df0316077a745cc79069e12ec31c8a7f000e138c5328bad0c0e17ec742c48d067538d638581df0d26062c0be4c0b850a2512007cc79000e10440078011097618e430385fb0c6e39cc1a78c531af631ec20c8c0b1c6a0c9c19d89e282bf001c2088eed0022001c25d86070bf6057c20c8c6d1d07383419d8bac98f3001c2088011097618e430385fb18f2366c6ba8e2b1c76106c75980810ef639246ac8ba31cff)) (q (ReplayFast.packedGroup 6 0x29e425f8c371da22f8a53cc639148625141b7828517a9295631c8c2d17ba31b40c784bf11b11e5631c8c5917b630ac630818f06de12fc47540a7800e18e45e08bc3177635741a780a686d7021c1b586810f2a312c1a78087189a0dac31c81091852033c01e836f148612fc35a8c548f2b021c1b586810f2925ee2188e0283b3104c7284179807a035c31e8e1d03b2359420340e981d205e2469c5d5087122fe31f863d054218e45ee8be3097e25145eb82530f33181c2fd833317591e56043836b1dd218e408480cf007a05f435ac431094713cc27b849f8946127c038417d819e015c0dc80770d0e0d3c0f787950cee1d1c34686b104d60a0470e86b5031605f40bc80eb1d711e5636f8c6b186a32040648b988dbf104c05480cd019630b235ac0cf0c7a38740ac83db080d1a1e31d850b0c7231646158c6118be0dbc25f84fd15990dae77481b900ee001c5df8bc917822f0c02b80cd08260d3c0f780a90cee19ec3a387290d1a1ac436f826b05020a141418bb3177a01f4023836b1b5a03445da809b01d2062c0bc436b869e06e4003863917761a1c1b7843109ee0dac193848b176d1a0e25f8e9d0d051a1e31d850b000e18e46ae8bcb17922eec27e8a72810f021c04082bd052a042432cc0e10977108405b415f884602da0adc20b0815042631e840a811b2a7c0464087810e06e44bd40879bde04240ad8ea702be181c2fd833b017618e431b834f010e31446048c7f00ae07bc075832713e227ac32485a718fa08c421684f70d5611fc38586890265021e1a786070bf60cec05d86390c6e12ec06c8087097a29e425c856d064e315a043c34f0c7218dc3ca879913c627ac1f084bf097215b41f180eb18ae321421681ef09ee11fc77081330d0e1a1439487370cb21ad4347801304d605e401580870502062c04d8be48de722fc1b088d28baf15b421b44bb800e18dc5df8bb71e1a2f320afc15b1d4e181c2fd8109067602ec00386391782312c6018c6300ae03ac193815f085a13dc23f81330d0e1ca43548251187a07ac115415f8c7231847588649143d056e00382c10416175c084815f085e3bcc10582c10c7a12ec06c815a8d0318f42058407007a359a25dc6070bf60cec0038639177e2edc6ae8a5482bf082c16080070c7a2f0406c842f02b73c5405b410982be056c75384bb0d02057c0ad8ea70de612ec7068ea702122ba47438e4895d30d3c31c86371d4104261a78e0d01b218e461c8eb70f6202dc34183d302b2042446c818f17c91a0e642863b0d051cc617080b68d07142c3418c828de7056c0af84bb0de61a0624686808de7057c0ad8e0d08421bcc63e8c7f069e192476c46f38c76142c37984bd1c811bce25f8eb50d0718e41a78e9d14e613f461c44bb800e18e431b8bc7179a0d3c2b68a791c1a35720adc15f000e18dc16084bb01ba10bc2e580b71c1a00540ad86831771056e06e815b0d020ec40384683800e18e46ae8ebc8d03056c30385fb0286095419946558de61ac434684bf1d3d12ee10582c1000e12ec2ebcbb901b210bc70580b68977082c160815f017637bc31b842f0b96383429f84bb18aa31f461b8c8100ae07bc20980cb1b7d12ee105863b1c1a142c16080070976357425f80d9069e31ec6198ed5016d12ee105863b1c1a142c1a7848d1c290fa60038bbb01962f220afc0071782095462d410981b2056416e8e1c81770acc25d409f84d600340f7817f18a212fc62a402f886239ca003c6370c7235ec003826507d2027c4b88c791b7238d41f4809f12e231e431c807f031203bc084815f1b72378c02980bb18122fcc62e802f029601e432a80a90822366c7718c7c81770fa404f897118f218e403f818901de04240af8db91bc6014c03d80bb0152104420c841b1dc6321205dc00704ca25c425c80530cea1d1433180bb0ada1cc45f740bb8cea1d1433180530e622fe204fc3e90212001c31c863d1d1e1a046dc809f037a06d40088bfd1ab2377c205409f82120fa474786810c7201fc0c480ef02be36e434183e91d1e0424340807f1b72057c31c818900460394077809f0176175c20c841b082638ec64145d785ee01ec31c807f031203bc072815f1b72014c05486750cf21d1439b86630d0a398c5748be71bfa30042eb8bec97cf01ec02980a90cf21cdc35386750e8a1af43368281000e099416b859f1b7e08bc00281eb064e02345ff829717a12ba60298c0517e238a462640bb8c7201fc0c480ef01ca36e405d8dc28d03001c6128c791832307c60a807b08361a044bdc1bd002238345fd4681818a0204003826500a618dc05486750cf21d1439b86630d7a1a9c3408bfb064e1b4c115859f03d238ba340c0c50102001c31b8681004603b413e827f17ce0a040568e3f05ae051c0a785d31822381461046818102001c02986811cba0174609802b006607cc014837718391a060a38eac897338ac60743f998d231642b68c6e813f18dc05a827f013d0fa62178eed085e042425c8db907d2042421784b900fe36e46e8815f0c720624077897b058a039477480530d0213dc23f83f9189630045f68c5100f2052c09686870e5219ec57480a887f310bc31c868109e6042425c807f0312009431d863d0c6e0fe42e083bb08a617b21fcc42f0c721a0427b847f021212e403f8db91ba2057c0c480ef12f60b140728ee900a6) (ReplayFast.packedGroup 6 0x180c2fd863b0c7a0b2221bc0071782357474e8bca82f73ba40dc8077000e181c2fd8bcd18ae321406b80571b3612fc3cc8bad02da094c192833b189235a40f581e7031608ac27c86ab0e161a4c384817b09ca039423f813e87f317942a885d10a822e9a164c5e50aa218e431b84bf0c922db45b7859f16d5074e6378c6d097e19246378c4d0c72180c2fd85411c1105f6141894482ef18dc1fc8a39086d029e043809f1dd206e403b80070c72029c5e38c5118d231fc619805706de03240be817718fa074c01e80cf0946104435a41d398d230cc06480770c7e18e431b8bdf035a07840c780b511f223cc27985a909f21cf20bbc007178e30cc63f81b900ee18fc31c8d9b0c9202a456c8a510cea05dc3a288f90d2e38640d681d303a2033c27e81471ad631ea0becc6918660dbc0038bc718fe18ec31e8637059231741b5834f00fa00f40678a4b14a2127c05b85a1084617a452640a7810e027c77481b900ee001c31c80a709c205f432a84e718522eec61c803d019e128c02b8ba3010218dc05a842304f630d414080cd1e1d139e77480070c721a0c2738bbe8d0703241b781b900ee18e4341841b0d0e00f406784a30d6b015c0408637016a09ec1408db68d0f06e403b80c900ae106c1b780070c721a1c27b847f1dc238345db46878102001c31b80b5084609ec14086c28d070dbc0dc8077000e18e45e6803d019e128c02b80810c6e02d477b827b050236ba32ac4d51dd218fc31c81ad03c202d427984f709f211fc32a8c2918722e8c5ea80bf1dc238345fe4655837201dc1b780c90d062f640c7875f0ca91a0e0dc807700ae19540c78be508363b847198bd08cab18e431b87e882fb021c04f86390caa1a1c1b7868318ae395462a84bf0fb205f2343c63b0c7218f461c8c37097e36a2341c6390c6e0dbc34184bd15a62b642d08df515a91a0e06480571dd206e403b8c851b3612fc05487991cb219e419287370d4e094c11581eb189119560038639179a2eec6ae8bcb06de192456c44e19dd2001c31c8bc3189a30b46ba8c6f00ae05f463684e109cf00f4067842d094508b602b822c89c318e45ee80bd03c202d427b847f1dc2383460241e1810218fc31e86371bb209ea0becee9037201dc31c86070bf612fc3248799175a2b6419d8161111a073c0e684e701521c1438340a7810e027c16484e1014e05e40be807d019e10b405b417d810e027c31f84e1035a05f41a7863d054212f453c417d9dd218e46258c2b17b6015c1b7818f1732133c4754179800e18dc5e68bc1177615b41a78efe814f021c04f84e102f2029c3ca834f02fa29540f0417d8f2a029c774817d0d063152270c6390c6e0fe451c8e9a813f021c31f863d0c6e027c04082c504f609fc0f982a509c2034400744e1813e0b1431b808104f60a040438ee9037201dc2708c5118d230cc02b836f019231146db44e1810e027c31e863f0c6e0204162827b04fe07cc15282811dd206e403b8007188a138421880b7019e19545e144e19dd206e403b84e10caa033c0074655800e2efc5dd8e4700ae0dbc6db44e1800e18e431d8bc3185a31b406784bf016e10942858c6b09fa09ae5668a7306be2d820f0cc55097e2a7a0bcc08718962954343409f810e3ba40dc8077000e18fc31c863d03c22f1c6288c5d00ae07bc1a7865504d6027c21884f31ab205e414e825318e1027e0038bc7007a0d3c628805718d23ba40dc807718fa027c3a3867701d2138463d468d82da31c2336c0d71ad513860038d6d178d03a606684150151027e0038bc701ae01dc34686b1013e0a0470e8dad031603a45f9426b98ba31a431f86390c7a0a845ef8285017e2514135894f0d621d1c33b80a909c231f46ac840a8cab31741a78007178e31a431c8c3306de0dac067803d0d6a127e31c8a4314a2001c5e38c7d09be1364520849f14890dae62e8c690c7e18f476941e1810e18e41b587a71ab2078433687731b8a18e46ac80871dd206e403b8007177e35745e58057083219543a386a51c722eb23b9c34f010e3ba40dc80770c7e18e431e863705422f8c45f8285017e25143b9894b097e0f8462a80a903de2be25f1c0070c7235746058bb28cdb0d3c31c8d59000e18fc31e8bc318da12fc3cc8253053a30fc4a282871b8a2f720f0c0df0c72356477481b9000e2f0462c8c4b18c2015c20c84bf0f3205b47128007178205b406f807717b602fc05486750cee1d143a3866d0d1a2f8c28481e097c702fc03b818b02f6094c0018bd701111e9e1b58425010e3ba40dc8077000e18e431b8be3177e312c6268c2901b60d3c1b780c90f4e292c52183e1097e02a462a867509e61d1427c84490d2e074c0ea818d031e051c5f68bd9008a01c25f1c36b084a18e47778a54973306e403b86390c6e31645ed8c2b031e02fc1b787e983a623cc475869b07c21fa2574c67b0151295602b80871dd206e403b8637014e1e5452a834f15d22a7c25f8c3706de032452583e1015219dc3a3868d0d62027c1418c4704a631d254fc03d0c72181c30185fb0c7a1e645d68a4306760dbc0b083d904a614ec6188a9f184d2ba601e86390c0e180c2fd863d18da12fc3cc8bad067605841ec825318ce14ec61f8a9f8a5e29d252ac03d010a036c21986070bf631646158ec51cb21e6419d81611ad51e5631f863d054206b43ca834f14aa)))) (q (q (ReplayFast.packedGroup 6 0x37440cb818b1bbe36e4003863917862edc7308bb3176a0ab402a81bd006a05dc044866f0e8e19dc0ec80a9179210646ac8bca82ef001c140828505ee2f02043c9710c6e1f9404384b8825b36e40038bc31c8e2edc5dd81bd06de39ac5da80e70292001c6dc8bb700aa01ec31c8dd10316074434c869b0e6e1ca4342867b025a02a423f8411083213dc5e5415b80f61b7c0548c6b019230d205dc0e7029204aa017c007005e09241258bc4805f0044017807f0c720624011815b002e377c0ba826501760564084cd6d021102ee12a80ba82b718dc3f340bd817a301a0acc007178902ee003863d178e2f042b6815b179900be008807f0c7e18e431b802f01b203a405d8295057a09fc01181870362056408440bb802200bc12a825101b202ec0bb863f0c0a37440d8840308f905de074815982d635aa074c03f00fe18fc31c874a817700446dc86070bf60cec05d8c710c06181c1018bad1b7202340ba826500fe18f403d83e107c6316c60381bd017a102c2038e79007a313c0f78dbb0d561c2c33e865b0dfa03a40a3807107860e3401480e5002605645f48039184d05660e28c7281d319f434480a90256039c5f480cb17e902f61938c4e811b015402b8c00805f05d41328db900fe001c5df8bc717762edc02b82b700f606d4193802f179a106c2b68bc105ee255414a8281177a2ecc05e8037011900be03d8057000e18dc160820b17920fa420980a90cf21cdc353802f046207a40f7827f178100be16086371d9900460038011005e2ee41268c1a805f03a400889710c7e181c2fd863d02b205dc017824d048e0a74638817902fa383419a83d882fb0b1c73a4179869e18e46328c75097e25141418c40805f05dc1a7815901d200444b8800702f200bc0be8245178905f60038bc30c7e18e431e8bbd053a05f2017c0071aba358c0174179800e2f0c5e386390c7618f45e684371ab217a40e94177802225c40038bc1049a316a0acc0110496001c1248bc481d318ec074801112e2001c31e863702b22f1c6348c3318ba0dac1b7834f007a033c5288a4b093e05dc63f85a10bca29320bbc03d12e218fc31e8637058e10c473985c706d2091c14e41598c7e03a400889710c0e17ec31e817905a206ac06d82d307a60934123829d087638740ac833502ee16a461c84e1189110ee4b8863d087610342d4823b1ab513861418e96887718fc31e82a118de30e45eb8e9685a706e431d8971025e37bc31e8c5918c630ac20d80c906de17942e887eb1d2506ae00880e902f225c4123863f0c7a0a741698109019e18f470e8407073218fc0d5816b00e10f662d48c7686d3036c225807101b618fc70e816b03550b4e31e803d008610320bcc971000e2f0c043817881d3004400380e905a200441258971000e18e431b8bcd178215b41a78e9a85a3021c00840e984962f1a04fcdd504e1021e2178eec802318e431d863d010e027c60f8c191dd201ec1ec80111ab2308420980cd01d230942f485d31836309460a8057000e2ee430185fb04a6304c2a881eb0a822e9c6df83691c3503a631c897a80230f6404f8c1f00f6021c6118011184a19240748c1b184a30640038bb90c0618ec31e816d04a605ec60985e50a6e30742e8852f173903a60038681177100460748c1b182a30642128c231bfe00440038bb91dd2180c31e816d04a605ec6098537183a14bc16882d3017e2f4c01e866c85a707ac02b86371b7e36d429f828309c2172a168cc19084a18fc31e86370b9a10ec2e382d305a20b1414e895281d3308c6ff8011182a015c7748c19000e2ee461080cd01d219d43a286f909ca306a270c2c5182d0f6604f8c1500ae307c03d80871dd230641328637182206d41b780c907b213847538c250102106c05486750e8a1af46db8dd30502167c77a827c89c3305413286070bf613841f08e7e89c303240da807b09c217342ea843b1841138606481b500ae3a4a1ecc087013e30547748c191822032460f807b036a015c6118dff015219d43a286f90d7a0f646e985cd08761744612443b80ae18dc21285c70b820b1429f8e9487b3308c60880c9183e308427e85d508750b2600c807082f7010c1ec40a7858a172a04fc077010e001c31c81b91dd2027c053817b1ab20b245e38c5118d231fc63d8057082e03342e980a90cea1d1437c868d01ae077c0f38e1909f21382164c2c9097a1e62164c087013e029c0bd86391ab2139c164841b0c7618f42f48ee9037201dc00385d70caa2efc71b8c5301ae05b42e981df03ce386427c8071078610f437f86e30cfe07643e3835f10751956043809f014e18e40bd8d590c7618f42f484e70592175c32a80d702da380232ac6391ab2001c30385fb1792174c08480d10caa0cec5db83270d0727b41af8a3a8cab057470045d78c0617ec2a885d115e516a631b834f0bad139e77481b900ee31bc62b8c8300ae104c06680a90cea1d1437c8c77019a001c5e684e581ae05b40ef81e71c3213e42ea84e180e20f0c21e44a3973a15545d343f98152174c6d942c98c7618f431c8d590bd2070c30185fb1e1215442e784bd16d9074e003863717822f241a7856d0f8905ee04f808702f631fc63e864918fe31a462886030bf618ec31e83f882f7029c04f808702f6074c1648c550c0617ec31d863d0bca15442e8854115e6386c1af8ba68593) (q (ReplayFast.packedGroup 6 0x942521c07d00fe06b251dc01d027a12740a247b189b21ec22f9cdc9025517be2f785f3090108060ff82010c1d28e603c82a905f1140e28184f481d703ac3f149dd8ea63c424bdc07b083215fa4aac2b70382385a4a9c42f077d0a4e15e8293129707cc13c4041808201c24a2c5630abe2c8a479c5590aba155458d48bf892e079a41dc5110a61034606f80d1198520d62a68240905b3a8c21c47eb8b2e14d23f4c56d0b591f9e2c682d281cf039c0758cb08fcb03ec6cc47e380aa3c5a3ecc04f00511f1e06b816f00e11f1629087c18c4e183a05dc2a905aa02ec419426d855207b4141826c8f7b12243d3c42d077d1d2621387488f330bec1aa831c8f2b1b243744773813206c23afc21706351d4e23582948d2b193434a474d8a1a15ca3a5c5890c8d1d261bf83ba8e8f193432347458b2217b239fc4e106111cf6305853a8e6f119423e471b8e361ef2399c3a508f91cbe31483348e5b1944323472b85f60c7a394c3f304a11c9e1d2853a8e4b094438fc0ef03051c7636b86c904dd1c6e416835f0fc51c5e1f9820a8e2b1cec3174711823e11f2387c51d0a3600a2386c46504151c2e28581db83b602da384c12106410a36167828c8e0f0bc41a847058a2215ca37fc07b083615fa37ec07d01a202da378c645080d1bb61bb83cf0771057e06f815e8dd700cc06286e387920182370c51f03a113b6276846b04151b7e07a81828dbb166c20646d381f6060a097c36f036a04ba367c37709260a1a340c58b0d0119be14181ed0cdd1b0e04c81ac8d7700c4030412d8a4e04b235ac5430a92183a358c46504a11abe294860e87070e0c1c0860e8d570f2c03046a786aa0c6a04fc07905660d3c04f46a39b8e08b2350c42107751a7e1e883be8d3b0bec18d469b885a0f022edc5930bb6191a34cc58d0509178628c85348bbf17842ef86468a1f143c29846958b26191a346c51f05091a1e2da80b68d0b04fc01283b88d031464142467f9b9a08ba143c42d0771022614380888cfb10841dc467b855615042e88d79045919e60868211005119de1bb83c08ceb11fc29f83c08ce707d4113429f8cca018214dc29f0c8a0a6a337c2a91c8609b21bec58d0c8d022601b81ed01121f04136415b80f20a0c0f6815a86f70df41bd860e8cdb196c09f4369829a0da232dc62906650ce624683b886630cc43008338887f175421f402f80ae00ba0adc2a902b5195e02b8dbe8cab015c36945f9807e35aa043c057010d17a61568dd289d7107427545d7856e3b822d4c1b31d51161e0d98e4480c3014c030405d80a60172031c05300c5017e029805e8457015c115426d80f209b20bfc07702fd022603a808887cf01ec1f3423180ae08c2117c057045d04ce02a813282630154098412b80aa04aa1f2c07b07c909c603c82708b0b1cfc38a45838e921a522c0c7370d4115fe3a28e9889fb1d1439344e78e8a1bc2272c6ed0dd5138637686ce899b1c4438744cb8e5e1c92264c72f0e2d0e363a6838c898f1d3438f44b98dc61cb224fc6e30e3910ee371870c886f1b8c37f43e98e161caa1f1c70b0e350f86394870687b31ca434d40138e8e004a1e9c7470d3d0e3639985f88027195c009412f8186014c097436b80ae1a721b4c0eb00aa378217bc0df1ac10b4e31b858084ff020413f4279810209e213dc08104f50b460408d5284fb020413e42958c721322142c6370b09099631c84ca84a318e4266420b8c72131a04dc07d0135076631b858283a718dc2c341d18c6e15fa0c1c07f030507161ef80108357001c72d418986fe35ba0c3c0431acd05f60038bca82f3001c5e34177800e2eea0b6c007176505860038bb882b71abc136412f906a0172096c5250051042639786ba817b0ab405e40e982c204f205ec0c906de0b5205dcdfb0d6102a627984f508d61332046c70b0dc1021e15b81b9069e36ec1b686a70e6e1b7201ac44b080d004605d801118e100be6dd82671aed0046008802f010e00d431c807f0312005c6ef8108810f004401780bb02b201ec0ba86070bf636e419a8265175a0f840468971048e04bc043812f18ca30bc0de805501920dbc6f48db6810f01ec6dc8bfd180a05dc1b78086811b004430385fb1b7202ec19a802f02b202a46dc817504ca3ba405e808d175a0f84074807f0c7e18e430386030c7a37440c4802301ca03bc0d8831d019e0264113853508060e6c0388147180e06f40958df302b502ee01780111b72001c05d8bc718d2302412682531dd201546288c43064e07ac11586ab0e1619cc0968ddf1ba22f7c0c58075017e0a2401b8088825b004401780bb000e2f1c1268c5104a6310c0f58ee91b72302402a832704561a8c3a286bd0c0e17ec19d8c6902ea099461980c906de277416a826705020bdc62e40bb9b7201fc31f86390c0e17ec096824d04a60cec05480d702da37440c48197002e0c8403881e709660d32054cdb90c0e17ec19d807b02ea09945d683e107c636e40468ee902ee01fc31c818901ca03bc0548c29184e2fa419381eb007208ac00987530d5502a631c807f031203bc6e8818b037a3ba46dc808d017603241b780a91b6e19d4140874505ee1a5c0e8814917d60a0c5f740bb811a31345f88c3f16a207ac6e780ba82ef36e45fe8c0517fe06d4064836f1b6e0a0414182f7180504b60038bc3006a0ab4096403580f6) (ReplayFast.packedGroup 6 0xd046fa4dfb94320d845b04df582420c726f9c2cf1b8d37c61c48530966f136426d8b369bdf133c5b9488189b2136c4404abd89b22af26f4c5110ae1378e2678b629bc3359c39a4ddf88562f647884c4d888231326ecc0af09e91dee236860e8eab1dec3aa4dd588d635b26e9c5170a71373e2c8853c9b8f073c1b84dc58086096a3e0c5170f81370e110853c9b7f165c00d80950752316a6ddc42307d6101a6dcc42909e9294603e8083015602cc5284db781be02426dac13f066136ce28e82130a7536be087847c9b53144c2cf85709abb357423e49a98aca26a26d2c0ab03ce290a62dcc5b0819366e06a845a9b27088429c4a0f8c2a185c5074d8f8c2236526bcc5a117f135de313823b0a2e15426b3c45d0bee359a55ec4db157935d626f8bf89adf08f46b6c5511ad710bc1dc4d698b2e311a6b3cd8f08f935962cb8d63874a2f0a6b0c0450135316626c8c58917b134c45e4d5d822e12d26acc6270a46183a6a9cb65099e2df2692c0451a27034c04d4d0f89be13645a149b393662d7c268891c9367133c2698912916702541d3840e916322c445984d1136522c626784d31161341651084cf143533a6267891499cf04045fe48eb91d6133c4764ce589be2cf2670cae319a3134c47b4cc98a3a084c29b4c9d8c4a183a5a8cb511075324e313823b067527064e084d31175324621585e6991f1194646c04f009611f263bc2cb18ed18662d386190c951c5617787350e29320e54785ca9903136c3254b5196a20c3a547ca8f0bd931fe1038c6398c6352a63ec0d30bcd31ee3268c6e98f3113c2854c7783860dc2638c44f0bc51cc6174873098df188c6d24bd9870a2f62636c205180131ae103830e98d3144c2d3856e861b2d441864c6585ca31921c3c3870a51319e17285ec8b9710ac2e54c6584360a72631c2ef1b25107e20f845a98c309bc18582ef13cd317e0e581c7111d2ff65fe862e98bb043c0144c5b9e22107c2074c31986223ba62cc4db1665315e1d3871098ab0e6423e84af0249314e5978ba70aae2e72628c023004a09fc05a8f108e0f05d43834c4f80463662626c44d016d1ace359862e98970e1c7884c4988560b1413f80271e21311e1cd8bc2988b037c22d4b238b42169c5914bfd97fa1cea621c46f0c1d2cfe26f8b3e8f2b1e541b84be1819a2f8261fc6510a1507f638381fd0ded30f61af8a92963b2c745944c39809e103a1cec44d073a103a345c68b1a9530de1d482250a7530d62ae8b769867086c29e4c31839221c2617c1f9058609fa616c2c50b8d19e610e8678813f06e404f495580ae25522fcc0db0bf12f6e06e81e6979300dc72641bb83762f6a4a2c555128917a606485e889d707042754835858e20d25dec3531779045608a8bc885a30b0c1684c2b808e089a614c07700f21c1a613c431184b0b1405b4c23885a1224376428f840e0a3a610c5190b1614da05ec283017917ae0f785ea972b157c2ac8a8c8c3b187430a861b17512c962b0855b0aca2e52590cb1d164e167c5954b1d8b4a16845904b198aa615842af8b2491e72c744798b18983f37340984c1d88ca0a5260dc60f06f630662918028982f0ddc33e44c581fa13146cc46f586a61bd2338c58d0a4a0fc40e841c58ca207122e1c1f1048117062e080b50b850126024809a8b0319c42c0820c982b0a5478846618cc2192a277c4b709dd304e1678370834b069432347018c2a1c042404c118b2614da607c3a50a6a3036304847c981712d4604c46308f9301e1938586980b16445e14c0383de195a158c2b11c4507162ca864682f307140bc468b8e761b1c3454c018a2e14da5ffc2b71dd52ff6363830e97f734140a68d248be317dc2f884808e67118c3994bf98c22192a5fbc3f303a12fd62cd8099081d1bbe0f586ee97e7164c2f140eb836e03aa389c7130e052fc62c8853497df39bc16b4bed8292323a5f5cbeb029a053c6704beb99d6052c6804be9846237340994be7992205246454be5829a34aa3b9cc93193a0524646473d86ae1dca37dc14d029e338a37ac59904461cf418d46ef8556195a0b1c48d02c604fa1f2c1eb057208b214fc29f0df500f601e80cf00e10e2e1f2838b0dde1bd25f1c1f707752f7e21783ba97bb02bc05685ca97b712fc0bf4bd9870e183a2f5c2b10461179e2f386410bd5124607c849102892f5e0ce871e97ab06f409944ed87d613b25e9c47b081d131e26386c497a304fc00e80b6979b118c5e5c6290c1d2f2619f8798978f11ac3a4820a978b0fcc2064bc38a2e14d25e0c64107da102a283c6410a0e103a5dfc2ff02220c821d1c3570b360264150439187220e8c014468d81060204346473f8e7e1c625dec07d0102166411182a29777085c19146a38d4601825dcc81b0d62202e267880a976f020c03f8264976b187c31a4bb39012157c40244bd84ce344c25e8d3297470a140e985890b912e662d985e496df087c29b4b6d99d6339c0c78cbc94f3164c53c4b5189921b2a58dc2ef020e0c2a57cc07d00fe06ba579c5af07d20be2569c6c90ded2a7e39d86c70ded29e6041807d089e102a52ac2670f4b02043d28a55031e06446744a558f4a01f40408cb9031a3342358c08300fe1ac23f9c59505411e9603e808100fe3324687819319c91e763f987a506be1e723f9c35b06ce1fca528c45b0815292e041807f08d6))) (q (q (ReplayFast.packedGroup 6 0x1e342af85650ab21e243c18d690f152ece5d984a083cf02ac0f34f13802a007c7894f1586aa048457c4817899e205a5dcc4a10ac615543fd47cf89a21da2250c4a10f9e2ee2789c2e5044d02a631c80b301513c3e3218da48f9f02cc01084ad09360ee2250c0b300421f3c25084b3077121062c7868c8f9f1fbc3e7835f10811fce03e80810fe53c361cd8e889e130e9429e4f07850632ea782ccb50a5e32fa5d1c815099e2012417c0b30162020c0408ba28efb1df441782670f95079e53c81e69e07020c03e844b0b26102a633c6430c8a319a687c027004a0c12164c23b05ca165412c825b068600f4152829b0c8617b42f280db0592343a3a3c5950e8d30361d28c0d0e4d3c0601284711dff060c12848db91b629cc26988d891b7134426788da9df724542698b6091d723ac26984d115993be61c983ef0db91a0604080830d010c2e1a982170539041617a810506153bde06b8040938f384c4e28559138d3bd60f582ab04593bce12082569c47034c0d848819102388c44c43f9819a0fe2778c62706753bbe178826706a113062448188870b0e142608f109ddb03c40144e1b866e39045e6813e9b43165c6d044319c3600a21b9c43106e53bae12c825b00de0d32774c43108521b82202c40503493b9e32281ac9ceb18e43234bf989b22fe2688ce4906f200420c9c51f1ce906360c98d1103193b962cb853c81e703bc07982948d3b0cf434e4ee3889e101a770c5b30dc1064e0c9818c95ef0adc11749fd95ee29241b389fc9dbf0b1413f4ccb88420efa0c6ccd3031a332a688c1911a21160601b82890b022f2276dc0f102493b662df827705a53746100827882c337440b043cd879a305a1fcc2af07f102ee0f682830175056e65d8cb502b632e276bc027004a0c141bd4849923221240e788f09dab03d409f4ed381ae079a768c42706fe0f02436c54107ca1ab424f8568908721b40e781cb108521b643681c911d13b3e7678ae510f6072447c4ecf9d9e247c0e388989d9f073c0e5884e9d9b10742d84ecb81da0502764c11d06452fbe0628bef00c110e620984389d8b04843cc4df585f637d2761ca8106ce2882760c51f0aa13afe0278e4c9d5f014c7574ebd81020b0c05b46cf879a1b3a616c57b18593ae606280609d6f0e646b34eb38c2a365a684c1010e6d328e2328eb097cb34245f28ca29b2b0bc47598d949d6b09bc759c1011d630e6423e4eab8bfa0cda754c2f107193a9e36382f11ace0e32752c599181a14ea751c591188d3a86100827e9ceb162473a4e9f81321b7261bc59b186d31262bd8c489c33166461947278b2e1c9a5e4c0bf17912f162c68bc49bdb166470c426980aa37b2017c269005d3a761e3803300bd3a6e354866700ba001411640eb80ee03aa3cac79504dd3a66172821704c13a5e01f80708ebf0d4c3af4e958a6a33241c84d5186a63542748c3530c8d3a3e1ab8d509d1b0bc46c9c1071b290dce160837296df145c5b74a8f86060c0428b83ad0722364c71a45cb874a1644328844f151e178c6028535080e14642e54e8b9cfe164466483a51bd614d4304847d021e00a4744c07d01061032350c7490d42101a743c6430bd9386e71a8e3a976f01fc03e80ab1c3502a603f808301522eda170c2e10b6e179a741c627047635b26f5c51b1bd539fe2c883ab1b8539e630585fd0669152e2a5860e90ab0d7c42a4e7395f2045c6d24e198a3a085429b4d0f8b6616ec13f4c89815a079a5afc3031b312ce66878b3916bd28f651e8b029783110c5e0477b8c521dea30ec61d1c312fb615182a505be09fa086c355036206b40868e728517099c1454beb97d632645f68c88898f131c2b84e77874a103a73ac5b305a5310e3128c429ce701fc0144e6f85a2398a735c643036139a65ee85e69c9b020c7264c918886324249cc36106be24e2211c42309e937562ff8dd49cc727fc0c4427b857a09ea5e5c46b179539864ff83b89cb70af416082d29cb30af413c4e55809e14d2728c1ad1cd606c2726c3790051274e4e989369c933c4c0084e47827e0cda6dccdb904a128f6554835b147919b633683309c8b1a845ef85e69c5f189c71a860e93df27bc71749df86be277a721ca8909b629ba720c3371c7f03e430749d3931e099c4e94e3b8c52310a71cc2850b6e09e271bc2fd05fe00a271ac301060600a257ac35f15e9198630886609c670b1c1204e2f949e0d9c5014b3989b62ce2715cbbf06420bf40144e298c5211bc181860e9c4b0264205413982720cc24f0c35f06c22782435c35b10d52206440888909be220a711c88d110f135c44349ef86c20d7c4f74e218c463872078c0f101e6183a70ec3030665075e0eb80b69c37079c0d4409f83de027a70cc613169d0ff61fe864693ff18942a8487593fe21d40948ac49c2b184430a8b549c2715542af89cc9c2301c412b4e0f86ee0ef2706c5110add382e2ab8ba48d93186c3644d7f89be35fa6d1c1c31b4535fe22f8d7e907725cc10389d685b3186c16c864a861b081c186883a9c13158c4c94e0588ce35b260cc6250c1e14862908c18806b164c1cc80348e7f119c70046c99b0a117c26f8483024e0cea16cc2d9090517d639f883a8b0b1614364830f061204042fa8df108f9380e6a48e01872611f26ffc211043a00a26fec593081d1c5630b871488af0ba422b85e69beb) (ReplayFast.packedGroup 6 0xa9c00e8023016e09fc65c82a9197615342a5c2e90b8915162a2854a89870adc65b44b9885615dc4ee44918a820ae411686ad086e12e426141e98a4616740138023179e07a4657814509220edc31283b103f639820f4c53f03d208d465b41e9837a031c0f4801f057229c403c807b1972330415e81f3084e32d441280b7190e0374659822d029a37743318e5c94e30ae420b80c703d2195a52ac4170836330c76e8cc0947b0b0473849e9864e307c57b40cb803601c2063c0c7019627a251ac5dd08b51a8e15c86a293fb0f443a4494f8796253a4fcc0c9018a27a665980d7190d277e1578de4929f10547574941883a105c20d8cc5198633041e884c0927705bc64347c789ba32ea2b3c079197113761248cbc89870ae4208842d0842109c2d78cc5198633041e580c70a86137421e43e5885e0f0206bc0d702df093465e40d781ae32dc1f2816f030e0f5426187c7008232e400d802b196a3c140f78bdf0a7e0ac435283d3197a083412a8f0687cb061c663893b197e32dc2a0816f128232d4782886d07ca0f0c1e286ad1986127c28485670c5a302a4a0c16f01ae0f54020493b8ba2205a436ccb51e0a21b233fc67f026116ae1e183c907760ddc65f44c3885e035c0408c2481cf0b0c65c8079057e32ec1638cc700aa0a9c05a80cd082e174c75d8a970972376c2d585af0ada19246608cc509ee12dc2618cb101ce0d3c0bf4339998e174c20b80cd0a7e0a9c05a847f07620ce46578055037a08c465b82c3197228e41f485af0c922172118c1bd00aa0c9c49c8e171ca6399c0068230927300240058be886730ed419c487b8ba62f82435ccc7083a21762448cc490af03dc71f4855828e053409e8cae905b0f446614245997a091465a482b8a0632d2414c00d0459209606c80b68307062c0c14373836a0ab42bf415d82ba32f20afc0a1014a104c20a84171982331466380831da20dcc0af8cba90470dfc6ab47d986f61f62410c0c700c1205e65d82551979205614182d6865b0cb465e438588520e123bcc07918051a8e2a082f70ef1140e1298cbc887f330c29f82ab05ee2f3c78f8417082a331c662815f1966301c65784930a06062217bc00100161a8a0afc53f085a153465b82ab021a0bdc0af80b71986035c64383cb0a86330421f84c08a8701ec2098f1e8a070eb41d8810d0a8614fc40a832515ee3774331806500c2051c015813f01f238ba21fc3b1085a140a17bc54d196e0aac29f82c50b7632e403c81ef0562195c3568437087e0bdc66184130982330221fc42d07860ec427a84f90a0a10fc6614815828a124407b86b49013091465e416582ca32f2403c2e90bda036c130430b8b2a0b94185418d831a2db2401cc3d15d91ff64fe87fb953a0d6c51a47f994621fde577835b15291fa63f489fb0feb0d9c52347e986c20d7c4f347e193fa0d841af89e88f9f1f3c49d894106ce25623e7c939127e1f2e1ad894e8f7f1dac435887a8b87170c130476b8ed621723dcc9ef14791e966a58a308f3f27e41b38a448f1b030c72b478b892a183a3c4c789031a33aa3c4c36f031a33ca3c2cbfb193d1df64168060853f031c14f84388ef30ae478f47779e260a8a15ac2b50fd11db62d98ec08ed7215442b476986be0d844f2476589e602a405b476381b63a5a3adc36113bd12f65388a1706b62b2a086c787021912862318c9c83cf1ffc1af87ac821b12840f3875b021a158c04180350fed04363ad81e7021a0b943f983570f9d04363ad8081021a064c7818764821b1ddc41181e7021a020c040807f0ec60d0c25e87b88ec71f843dc835b0f3d1d6e3c387630eb612bc08647678476097a0f3c6b103cd1d962508bb90ff2157441047638942158c2b288248eb712843fe855f0ff1079e0f384a101061e1c01a88050ac61fd20f3c4a1176620242b285590fea35a4403410d8ed204340f386b10f09079e086877d0eca12843588763101215942ac87f50f4a201a086c10d0efa1d9425087cb0aca15643d68d690f7d043608687650ed21e22086c10d0efa079c5de84a10eca1a043b385590eb6165c5b7475b80fa01fc0d4876b105229543bc410d8eca1da40f3807d0042005400f84d10eb61e34086876c8eb713443be876903ce12842b285590eb51d8e10f877c8eb701f403f87630eb61e2c3c18ee7188d1d8e09087630ed6087c3d2c39f1ba51e1e2cb88148efb1d94415476780fa01fc0d4876d0efa1e923b2c1e70ed201f40108015003e1ac44018787021a1d9426787668f0f1e142678a790f0d1da63fd8f030ed11d9e53c87668ed31fec3b487f70d621fd23fbc4cf14f21fda3b4c7fb060e079c250807d003a005403f85630ed21ac40928ee714f220545d1476980fa01fc0d488170ed2164440a48178d62200e26984d114f2200a3fdc1e709421fec2b2855910563c3403e807f102d3c3678684d109a61ac440184a70fe93c363b18d690ed520ae25087fb0aca157c0f387f90d622ecc03e807f09a21da477383991d11205e7738815874a3a223fdc1e70d62202403e807f09a21db477381a908f63a220f3c4a103ce1fec40a8f0d0ffa15746b2882a902b1ac40f387fb1012128441285630ffa020c03e83990812112440b47fb83ce1ac4250808300fa157c2b285590ff62ecc3fc83990812112426788148ff73c346b287fa9e1b165c78647898942)) (q (ReplayFast.packedGroup 6 0x331c07d8cb100ee06dc07e82f90cba0fa426e8cbb0ba2277c1b085ae81fb039409b8cb7047200741ec40fb81f603f426141378142027c1938cae81ef05bc65b40eb81420c9404f8caf00462504663883501ed039601280e5077620b401280e507822174063802501ca0eec04f8caf037e105407583d5190d03ae01280e507760f0c0508325013e32bc1e78cbf006603ac07bc327196d03ae1598d47197201e475740e581420c9404f8caf056603940128017004602d40578411085a109c210842f048233146608cc3198e32dc0df807b018e03ac3f1814701ee0ef403888bf190e053465940f787860f543518c8681d7108466180c7013e32bc02a8411085a33140df82b3084e330403d857f0cc60284012847f02520ef41e783d5197e3a7464340a1813e32bc02a82b301ca00940508411085a109c210842f198a33046618cc7037e01ec0638ebb1ca610dc23f80eb077a0f0c2e7843881d702842168cc5013e32bc20881bf0842330c06380e50566109c660807b1ca609a40a380551d7610dc17c83e9085e331c05780170a7e0ebc0388c870796173c21e84db0b5d028604f8caf0566009400b80a107720eec23f853f026e330c0758c8701ae12ec06d8cb300e206cc11c81470cfe32da075c0f7197604dc661802501420ee4237847f0776027c65780e5091233140df81331ae203ac0eec147029a381c65940eb93f214fc04f8caf05662f3c74d8cb70986153407d8cc71962107407540f7826e330c01280a10772007407b80e1147a21aa09bc02501420ee442e80c7004a02841dd853f077211bc23f809f195e0acc0728bcf037e10547298077127232c465b80fb098502860ee8d710cce0f5464380a1196e04dc65d83cf05031bac65f4137803a2f3c07b82bf1e16196452a8137198502861ea8c8703ba35c433386891b820f0c15982d7050232ec05080f685030f0c159828100c10b5e75c8281800a08aa0eec3c3013e32bc15980e5004a06f45ea812b08fe0f0429f83d5190e053437683d1196632fc661815f0066031c07b81d5197632dc2ea854d1d5e179c11d87a083ab0bdc32a40f7813e32bc02a82b301ca00940ea82bf057a32dc65c81bd00f203dc70b80c719860f441dc83bb08fe14fc5ea8dcd0bd5075604f8caf0566039400e80b70cb2209405c80dd1986321c659814d036604ac1348d710002199c1e5805e8377137465b41378826331c660854d0aee152a07cc0dd196605346e540f79bee399c09986750bd503d6193822a813f0acc0728025179e03d407b80f9196201dc04f832d026e331c16082c5058e32ec65c8cb713f20d3c02b81d50a8e331425c8cc1037610646eb41d5826e07546634137813e04dc65d82bd057e32e465b81dd0d4a0a0429f82b08503027c09b8cbb057e32dc07a8cb1057a32e41a780f7016a00941e0848f198a19242a08a9c83bb03d4658809f026e32ec15e8cb9069e0afc65b81ef065a02d415980e5004a389c6ed827102fe15ac2b684b71e22330209bc137196e027c05a8025047212341e0413793f20cb407a8cb100ee0774662841d026e321c2a089f90dde20aa09bc32d00ae03d465880770566385c332809f016a04dc35183c3091a1a1209bc025028e04dc03283c3077107764fc82b3004a005c01183e5082e106c0ee8cc3198214fc249867d0d9e208c1e18cbf190e1744375886d0cc619a46ee865d07c608bc16b8569064a0a042958143197a0d1c11343e580ae27e419680f5196201dc15982f90cba0f9464380d7088b32cc214c5d10bd10f9619680f5196201dc159809f016a009424983c1077214fc1e18f1e865b03d40dc8cb083ab2f3c07b80f90d69027e0ea842f03aa03e407b8bcf0d6a00940ea854703aa10a407a8cb1065a32dc01280f701f216c4222869101ca008c5e78cc5013e33040dd834f197209fc2bc860f092a0f9204fccb1182a015c2b5857b013e32e22d8cbcf0a8e331420c8cc109730f9425c878a8a8f124c1f2444583aa10a407a8cb103720cb465b805700ee03e407b82b3004a2f3c5748547198a11142098cc109261ad47684445804a03dc07c81d5179e11122a3cbcf082a111635a882d17bd10a600e80b9018e02dc2128cc283ab00740ea83d98172031c05b84211985075666381d5091a03d46588077056606e41968cb700ae077417c83e907b233142a0864905663b342b5854687b3009434d41dd81ee03d420e841b198a33042478ed083ab331c1968cb700ae03d4012801d0a7e17142fe86250c4e050c2a381d50822107420b8cc5198613d4222867c83ab15ac29f8cc7196206e403b82b300460be457483e90d220f642d88649198a07542148ee903a6163c13c41d5828e06e4072801d016e13dc27a84b709f207740bf8cb306be07522a3c0f5196206e41968cb70566008c2a345c58a7e331c07a8cb103720cb465b80f901ee0acc0118bcf0c1e147c2a3c27f19721de407b80f5004a007420e8417198a330c626848f0cf90cb619680f901ee008c5e782410987151c2a7860e856717142618bcf056633042bb86ad198d15de0128023106a15342bb8303152d1ab635684c2856729c418185c5098600945e782bb0566331c65c854d0af22a5e71d83e48977007406d84ba94e30f7c2e284c3054e008c120883513bb163437045c58986171466386ad855e1f1a2e2c42f0986) (ReplayFast.packedGroup 6 0x1f0a02bc005017200bc64383c700ae19ac21b88d280af00bc06b8c8680a30c940518caf037a001405c802f190e014c2bf8e170cc61a5c6fb805700a2035c65f4057814632bc0de8005005e321c04f8cc301a203846598cbb06d20dbc65881830f1901460518caf037a00bc6438005017202ac04f8bcf197a0cac1978051196a00c41e58eae80a307c43ec400f814632bc0de8005017200bc6438bff064a028c65781bd000a02e4057802f190e053465980d1001e01443768cbe80a300cc06b83c71d5e198c0058ddd0455003e0178c87000a028c6578229037a02e405680ab013e2f3c23f86290bae08c419d8cb10a7e18346cc848904162f1c1bf83c3079e38d4015805104323abc6e88566800b039c002842d03823312002c0e7000a06f4657400581d202ec66180a1001e015c65b82ab005e321c04f8145027e0c940a380650cc637741b5822b045e32e4002853f01023b4433b80b7198232fc1628087198d019607480bb198600bc643800f13f2035c0328cbf078603de1bb83b881d3039c2468caf037e2172073c0bb198602840078057196e0aac0178c8713f2027c0738cbf00660f1c06b8eaf05ee198c03d800b0a7e377466087491da208ac1928327195e129409e40e781ee32e404080bb198602840078057196e0aac0178c8713f2014c1bb80e71c2e01ec6608427016e0b1466380e90a7e0ce417b83c3031103a602b8cb70a821c6a073c0f71972020405d8cc3001e03a407383bb016e0ee4162833881cf03a42138cc100f603ec1de853f01cd03ee23f800f00ae32dc15589f9005e321c02980a1084e330403d8ebb087610b4662897b0d7a02ec661842f198e174c32485e909d232f465984f902e23c6a07bc0bb198602840078057196e0aac0178c8713f2014c03c81ef0ef228e470b853f0d6e0fa433280d7197e0ddc074874917be3304663856d0ba60fe4138835f0b5903a60178c870176330c33280d7079e32fa06bc033078e208205dc0d70176330403d80e7001e015c65b82ab13f202ec660807b005e321c02980a107a214fc6ad8ccb197e00cc2468db103ba32ba073c0a1001e015c65b82ab005e321c4fc8053013e195c32a8005064a0c9c6d880e9195d035e21081bd038206d46578cc51966124c28284f4817727f429f83d100ae003c0508cb7055627e40c4847f0462123465740a1814632bc208800f005e321c4a08cc70176331420a8419198633041e88df90e9202842dd8c3b196502ee6118489197e02ec0728cc2817700bc64380a5001e015c65b8413078e330407e8ed08147027c0b28eac80af015c05d82c7198e003c07b8cc3058632e415389f9005e321c1e580a3047232d43a480d680af02ec1638cc7001e03dc66185d3082e0b0c65c8079054e02c44fc802f190e027c1e180a3196a07c402b8cc502ba14fc1d8823f028a32bc0de80e680af00bc6438053013e07044a7857f00561be402b40a380f2014c018828303da018433186691cbe1974136883301460b541ae85a30afd03de05d82c319720b1c663800f13f200bc64385d1101232d433780a30ada1b04660866507f60a0206bc1f1001e00bc64380bb054e02d4058809f198203ec3758cbf009e031e1bb8028817702ec6618421021a02da05dc00f059604340b780b681470aa440a400f801e32ea043c3c7053e0dd4410859f0cc6139c1f3406390aa32ca007c1bb00c604342a0800f198d018e0518cc7021a00bc64380c7196e0ae405d8ec7016e32e4031807905621aa47338ddd07c2198c06b8065028e021c65781bd064e25040ea40d7805e321c1e48cbf184625044aa8cc4818f035c0518cc7021a031c78540e9828e04f2063c411057e043404f86590766330c063802b03ee08f40f440c7805e321c15f810d0cb2330c1e585cf018e1df206bc1bb0146331c086802f01763b1c05b8cb900c60ac46ee8663005e321c2d5802f190e01840198cbf06ee0f3c1dd40bb821a00bc64380b50cb2330c2e7849103de32e414981eb1969028e086800f8582003a02bc02906ee0dfc65f8cc1078a10e2017c8170a0600bc663810d00ae330c06d8421016e32d407b85d1054e035c659854103d608b473386c10bd100be08680571986036c21080b713f20b2c06b8cb3013e0b1c1628cb719720dbc2818cb504b2056c05d802f064a0c9c0748cae80af03dc04f805702c632ba02bc0d7196606cc15580570baa27e405183d51d26104c20a8cc109823312051c07b1982028c15589f907aa06243a4847f0a7e08c20b7ccbb084e33042168cc5085e331c0e0893b0796014c03d82af082221ea0aecc230796122465f8ed10066330426e8cbb0baa0a7a07ec433055627e429f8543087e330204ec5190a75018e64389f919760afc65b82c1198e150415e8cb905621aa41f080c31966018c0ae8087813e04fc09e847f09260c94662864909d6021c25b80fc80c7030c65980c7198632bc03181471c0d018e4fc8cbb057e32dc19382c1198e150415e8cb90562377433186a91ae2031c661809d13d204ac23f800300c60f0c1e48c17197d04de2c782a481fb366465840fb9d7a32e4334865d0cc613f4029810d016e3c2c1638cbb198e27e42e8841b0dfe277c1b282b481d72ffc65b40e58a02104424484f481430b1c6038cb6813f027c657805505662f3c05080e50a7e03ac09b8cb70a9a))))) (q (q (q (ReplayFast.packedGroup 6 0x1064269845f08aa2914178849d1b2621ba22fc35307d111561af84990e66295c2b184328833115424c87330832158c477445586be126439984458832158c46e443d88760d5c38f843d09321ccc21fc9030ac624a221ec4d309321ccc58b856316fd10ee1ab849b08720d5c24d843706be338221cc93509a62e4221bca8909a6238a219ca8115b60d7c5bf442986be0d6c4684427937a134c45b44199206239c1af88d4882b2bac548835f1739104e2be860e8823225443b81cb10950fe610d8dce87d3261c4cc835f13850f9e24586df0ea50f963f487f887c7117c26f848087c3185c3088a1682372ce45ba410b8216046c01443d98ac62dd207ac2b701e90f3e30d8c80878f0fbc78043418c120d02136c0e104d90ac62cd82b08017038400543c18b263b8a1ddc5231db10e9e2158c2c865b18b4196439d8b1617821c8c5891dc10e0e31c8d7b00210dae31c8e4b00210da61818e4086bb162471c434f8b2a2fb21a0c4711ba90cfe31f8e508673186c6bf432f8c722f2a196c6110c390cae2cc8c64864f0c046ac408f811e0e7217cc189182e102a17bc5c304bd0b6e0258d8885af190420341c18382192457942d5823e043c29042c38b2e0e946f58bf10c12147423e8c5718b90ae61d28e1883e707cc76f42b586ae1d1a0f7c1ef13a90ace28b872685630e6c61942af858e097a153c46701ba380214fc65118f10a0e1d28c0485030a045d285a717550a062d085a5174109c65d48bb10b3e2eba136c425146909a676f829a848b0a140e882c50b9108fe687838284630d546fa409d8b160272117c93d18de2572115c61117f908a602a805302a9088e54f8d8a83f30f7c38641f1805615420f7c99f06be262a0f6c5610abe2cc200cc0dd0a52360400c812483d311941f9872508f907761cd8ee483ab0e0c1dc41bf815a077a0ddca57039e28fa0dbc35b06ce2aea0dac2671b5106ce1a982231c55060e1a08d9082df0e0c1de41658ca204aa0b1ce371c92183a0afc9e113e9056e59c8b9080130024592815b0ac615745c9415b964a056c5cd415d8b1a2fda0adc52b164a382a0a2c02704f209f41628670827b05ac3b141318b261cb2097c46308ce3a0a095c6370e95046674a8cc90e1e0e446e140fd8b6e1a1a07dc5390a7a182c322832081f30e9c23e40eb85f60cfc08c831e81d3197c3a040e78c22038c5b040e585ca165477e40e38c22185424b8b3a81bf0d4c10b869c81bb009400d812481af341c67b814b194103562e785d11a75034626b8b54817b2cd426d8b5a81772d7459b8b7281730e6425a40a58732103a051ced5096a188c19a40a185de364a04fc5990a75021e0808d9680cb0d54384406387e61a6202fce030051015e320840700a3103406a809a805f166c712402b8c1617f4199400f8b32086c600400d8ed61efc1b0836710bd002e16085dd05d50026479894516322cb2002c5c10b9210ac142400387da2772000c001000632dc15687c680070adc000c0050002000c068815f082a2172001c001005e003400280e30012330465980a3195e321c0158cb70006198c6f38ddd07a206243a4847f0a7e20a42d4400988320022001ccb3005632dc0518caf005e321c0a6800d000a038c00780b900ba002c1e88003197e356c60b853f08fe3a6c6b885a8805709140518caf005e321c0a6800d1976001405c8e5d0cd2197401580bd197100ae334865d001a32ec00784550852331a006c001014a028c6578005017200bc64380e101ba330c659800d029a03aa007c001014a028c6578005017200bc6438325001e32dc07c8001064a003c65b802b082a33142198005005e038c244815e8057028c6578005005e321c66180d101c232cc2c38cba801f0c9405280a3195e001405c802f190e202465a800d19860344659814d1cba36ac331865d1bce04c423f800f198e15341e88952801f00140068cc301c232ec0688444801b00bc6438415082e3314663854d02b900260728cc48003028c6578005017200bc64381bd000232ec06e8cb3029a03ac3e38001800a02e40178c8700a6028c65781bd0002385c7338df70afe198c00480af001632fc0078cb7064e195407a853f001a2f5423f8676801f00240518caf037a00bc6438053000a02e4000857f0cc6002c65f800f005600c465a81f1000a02ac04f80c6801f00240518caf037a00bc6438053000a02e4000857f0cc6027c6d8885519660194068400b805e321c0198050800300240518caf013e01e403d8001001632e4660800f196a07cc75f8cbf00a2198c6ee80f5101232da028c005017200bc643809f01ae01740688062801f0b2c017820504b60014004800f1966034406f802f190e01e465c8001059602e46a3853f0baa0f2c03086630cd213f432e854d05b6331c2f385af06c21e82007c02f190e01dc6588001014632bc04f814d030604ba004c0a3195e06f400280b9005e321c04f8325001e32dc028807900f6002465c8cc103f2015c65f8ebf196a021c0688cb3029a017a043c0050012000419280a3195e02bc03286631bce2f5423f86ec80cb00bc643800501721aaa02fc12b1b92397202bc0510012000419280a3195e06f400280b9005e321c02b8cbb01c203746618cb3078e05342f9805e80af014403b8cb100120c940518caf000a00bc643809f00ae0344659836f0306) (q (ReplayFast.packedGroup 6 0x2c2af856300de2c54316823b160e07b41a181f080df002c2af84af0b3e1bcc5a086150abe22542b18ae11a9a071c3a086b30cbe0ab4037833d137e041c5fe81570412081c5f746f389a6167a33cc60d1c6a0e84388459f8b3e002c2af867911ea0d7c47046798016157c6c587391a9e1a8c2ce867915c20f3c56346a38476189c08685510c121a5e16a8eb08cf319841af8a8709b629b22cfc00b0abe24cc005855f01d62e3c5aa89d9154e3acc0808ca31bdd13a639d873907323a9a25cc637097110560888028866f189c22e860d0676049c242400b882a159431686f3094e002a08ac35f14b1002e0058adb00162dfc1af8a8081d7189c08a835505f60434274859f067a1a7411d8679066e0ed409f400b882a03ac32c800a83e3189c26d86610b3a07c22bfc639191e19ca005c55901d6002c5ca89c515ce1a5c44d81cf0afe2d1c3168499001115fe2ac86151a9a1acc39d82cb059e1b1c2bf89668d2f18b425780088bab0b6c23e45879d66133c0808ca3159d141608785468227049c778400b8aca03ac316865300160d0c08985050c22133c2c38a4713362b3c6cb81011945161e6c5874309ca133c1af886514ea073c31c8c131d1e251a282ca9513962bbc44f81cf0a0a18546a686b30e760b2c16786c712d615fe2ea86f680171594005806f022718b4379406f84760cc43138e1d076204fa005c23b0c4e38c425d842f0aca03ac31686f3047612ec08683ad00de38d43b3825d02260864023804f0582002c0eb85868a0b12645a5434189a62492075c3410afe249446e8917124615942ac88ff12420eb4313823b11de1a5c17d833d01be0cdc455850501d6099c0f18847039e348234bc917116a133c1cc890d0932119448386a308f915fe2bf84d316f615645bb457f8d2e18b42b2857f0de719540f686eb86be2ac22bfc23b0c4e0d041d684d315022b6c37589bb05f60cf406f833712be1414075857f03c6223c0e38d208dd70bc424c8b3d095e18546c9888e8d2f134c5bd40eb821a01bc07586968d9f08ec31382fb06651a5e34b813500511a5e119821104b903ae10e80ea868318b436780090dd60d042b286968683189c28f823b0aa216745ce866109aa13645b183410e2d1bae589856516f51b3e36786ea8ddf136c33046eb922e13441cc81e916b11b3e26984cf073207a4486446d88da306235bc3f100ad1ab626e847c8d57164c77e46a989aa0a7a0f6cb1f03da2cba260c5bd0b7e02da0dbc4c113e613040db8a3e898313041ad875b14191a8e0808eb28d37118c60c469789a623fa344c8c309a62812343c2670e091a1607c80288cff0b74732467d815a0b1c038825a82c718343058e0101f2058a33bc60f1bbe11d420341df815e077a33acd99035d19c655784cf155919be60986698b0a1ba2333c73d18ee16da312c3570c49197612e865d04b1199612e82590086197606c80708cab19545304659824213a232bcd0f03a90abe16082ae825f1824097465594b2157c52f46258b360264151461d8c4a12d22f9c12d0c1d150e1088dff0a4a150a2f5c58f0c8d0d3e6a68b0285cf02642db82df05ce06bc2b38443005e0fb41f58c4f069d17863288d868bbb03b409f45d790ae04fa2eac2050b6d174e08e84b48b9f0c842e2c60d08f9170e0e784fe8b6f0d5c04c859b054916b632885ac8b6304841aa85af88fa183418e45ad8b2a3a422d5c39f073916a60e88285058a37420e6c1cd0d6603140ab45a58b2e303a2d1c39b0fd5167e01284e90cf21a722c3c1b10c8a103a2bfcb7904ce2a022bbcc2f053915b6552856114c1159e03f80b6819b159c66e80cd19b1159e05f80c11a71152e6958cdf031e34621f0c61507c1151e6a4847c88631dec21845438c72183c238c47308e200a22a0caa515fe0d7c5d8453b9a8e0b4a291c35317751416168833288bf0204613442988be10a4472450399ca2dfa27ec03f1dd9105e20b887a89d72ea45d88553173d0a06070845a84e30a0413840d38ca2113c2f6840b01a60122274c33d0f311376306846708d237fc03244bb8c02182c2a840498816012420344a586ae125647b88e306be24d2249c399001109a6321864504d1123e0c2848e84d30b9410d8c2104d2179221dc4d3137909a63218645043630cc3a28ded04d1106620c84970875106620c84950976124c25284d31b2e134407344a589ba125c1ab84a509761254249826f09c21d0c24b841906ae362c2678efa89bb10641ab84dd09a6126426788fa89cf245c2688b5889bb125c20c8357093223f42688b0a89831d6c53144bb892e10641ab83531161125624b841906a60d5c24a88b0897338d40148527179912561ab8497092a1064475449589321252252c5630aba245c0078918892b1274249841906ae1254252835f19d112962698495892e10641ab8495111213444224495892e0d5c080810708c611f424a83a5122d12561ab8497020e158c47e449388320d5c24b88da84d3100c134449184e60762247c60b0c1203fe09d80fe89132ab42b18ace890316fc370445f88521bca22ac20f043200a2214c42908aa23e2182c1fb098608ec182445586ce2302030c3c300c1106624b8418887b1da43cf4439887210f45718361144d10f666884d308791066235841909120a5221ec8e306b6233a20cc3570e3e10ec21e861106ae) (ReplayFast.packedGroup 6 0x10cc11186130aba082408a8b1f0c5e1cec36384d3125219644e584cf16ce119475a8a94822b111c111855d041207b408a843f09b635341af86ef0e821d0c3db87b510ca0d8c1b284cd09ca073c2e1841706e104560f682230aba082424c811483db088c2ae82091562291c24c8ac103da120c32c899a890715742c38ab088b3134c4834447888e088c2ae820906be12bc52c44478446157410484af156110fe1af8a68859b37640244223841201ac546820900d62e5c035835f15cd08262aa806b04122a0c56e835f1709082622c843f0aaa01ac1118a9d09320cb4317873b0412274419e8ec509a624ba104c6c71d6e0822111c2230c2201ac2aa871b0ac6002c1af8d8b0f76219c225849907321d040e7844714d62fd426686b309b61bbc4a484ff059a0d9420b42238aaa01ac5248223133a0cf476284d311e1088e30882231b1614b42744459895e10fa223c44706be2a0a223c35f09a6237a222c35f14d510fe03584158aaa158c5598b2706be296a1a1cb1f0aba2e5a19bc50316b10b6e00c8eda8593119439241f98b1216cc2f141db8c72119430741d58c8a3a1a0e6cd491c5d03ae20c82a281d3048c20a406d9a0e0534650406b81d20554035806d01d504e6328859318e1044e32886aa80d701ac11d81130976189c742411380d60ed400585b91c92044c23186b4822701ac005846304760ed4313810d0c0e182c18183011c6a0434089812708fa0b6c27e825a824f013c6e24113860e0b942ed8c5706b103a624c806a80df08ec1a1813880d701bc035815501d203ae704899a81d301ac037815500db07e41af89830ac62622035c00b00de03a432a806d047601ac0e6811303aa167409380ea83ab362c39c8d851a9e127c3088d7509120cdc0c4820a839b1354330859d085a03aa089cd8b0e72127c31381130976154436486090312082c24441138016194408685b90b761c2c22c80b681d301bc11d806b03aa044c0744127888e077c61f411386be362c3a0865f0c22049c0898444824f21942b1886081d3049c21f81cd0c2a3534074811283ab002c036865103aa16e42238bf283ab002c036806f021a03ac2ce85bb03b60754354866083ab01bc0ea81cc83e313dc28541d59a9a1cec39086c7001601bc075859d0c4e08ec3b681d50ac62cac5318de90dee099c10282c912b507560978a951d660404376847c81d708ec3138d9f09760752037c4a700db18b407584b501d601b411d834300de07e424181f1134e158c4dd4483934a158c4d741f9935a158c4e540eb80da07e40758155133208ec2418994869f0bec19e833283f301b407581f902aa0d7c4c341f980da03ac25781f90de6055426988ae83f30d3c075c06d01d605544e140eb80da03ac45e8155867a1b3a075c3ad0c4e04340758679099e26e431c846519460b54307406d847601b40aa865503f2120c24fcac10ac62aaa0fccadb0ac62aba0aac06d0016189c11d876d02aa127c5608abf158a362c269873b11d21c84351859d0cc2383426a81f91579127e0aa861100da01ac005862704761db41a78adb10de2b7c6c5873b0e721c8424f88ed1d1a291224fc3ad0476189c08686a30cf2167436486611c1a2b3426a81f8869f08ec241415580da18b4005862704761db457e8acb15ca2bbc1a7873b09a61c840aa88f880db01ac316806d0969120e6c587391b0a353c3088482839b2d2c2b18b08824f227c2b1887e80db01ac0368d8b0e82197c308823b0d2e049c0e689051106044e0838d93038e05441768112839b0d7c26988d6824f362c3a0865f0e7236146a786110786002c313823b0eda14fc2e6856f039a127c093859d0ad1049e3088d4f1b0a15bc11d862709763bc436481271daa121c24284d50bee30746c9890a8ad3362c39c8d4f0e761c843308d7506be13545428a7303f2383224fcd8b0e761ce430888930a220e647538862839b15a44478917093e071c083866b17fa055c0e686ba8d2f1a5c379835f14cd1bce11d8d8b0e72353c1d6810d0d4619e42ce8ef10cc22fe476a835f09aa307453246978476189c6c587391b0a353c30883ad021a15bc35186790b3a3bc436486611daa0d7c26a8c1d14e515be11d8483879e136c2ce84bb1de2049c24341558d4614442ce856f07be00d2036c3ad00d608ec086848300b201a471a8ef1024e01b476786f31a9a1d0432f81551132134c427406d80d608ec08683ad090601a471a8ef100da002c35185b90b762f42241c06b0d2e3b3c24186f3968a134c4844483847618546a686b30e761ce416586c71b0a096c10283090dee17dc1768ef1024e3b5424184d5183a236a34bc3ad001608ec08686790d4616e47248697168a133c59d84650d691a5e313810d0c2a353439c8d85066e1a5c30746559576158c577457f88ca15fa2cfc4d311d107b626988ee80d7002c1a1823b0c4e043471884bb085e16ec05b873100d61d9a037c23b0c4e1952005c00b0abe158c0378ab70016158c316859f03d901be24c806e8cab0bec718406f80de002c2af85630c5a129c0f68ab70b3f0d7c32a42098d8e0bc437b852d0e6901be005855f0aaa01bc5c084d3001615542af806f1256002c2aa855f00de2d341048b80810f11f40438a988413002c10486591c25082600585550abe133c5b486150c5a00242328d95153101be316806f096a))) (q (q (ReplayFast.packedGroup 6 0x3c630a86171429029e17789ec80b301ac079805901e20b94185844b014e00d2078c06b01e60164086862d00161654172839b18ce17b41d7829d0432083c219863b071e360424c83990c5603c42a3439b889601aa02cc0f30b2a01ac623800b05ca112c24c8399006a319c2f384af07c22fd41ef859d0736085c2e7810106e20164317873b0e821c8432f83e508520034706815302ae071c43a443b89a622621cdc06b089603cc1728035021a16541cc840f012e179c2ce83df001612641f08c67188e18b4317873b0e420e6c102820f07ca151c706810117fa07ba1c7c4af024a00a41c785468867112c01782e50746029e2f38c91014d10762aa8362875f0b942ca800f04360a767758d4705390e6e2bb8eea86e315dc12d43638fc21ff2104c61304110d1e3048daf0e1d02f605e84d9167d03ce03580f3053312647688034808f011c1b840fb87420e3c71b40f381e601ac086839901f608f609086ac81f701ac01a83df001612641f08ea30c5e1cec363872101f60a643fb823d0f96256211ec23d18fe1c1413389908533002c03580fb1d460d843fa87cf06ce31fc4c040fb89320f84317873b0d8e3a8c07d8ea306c612641f0862f0e761c84363803507be0e643e7815f047a3834382864904ce1c046b38976847b07bc1038c630dee27aa07dc97f13e203ec37b40f380d603cc086859308960e6401a840f07be39b41d68d7b0356119439b81231c6e026c35a8c7c838310740e040fb927e081c51840f380d6112c2c98399093200d420784a7075e35ec39b8465008a315427a80f280d703ec21f862d001201ac111c21f074a3b9207dc00b036e01ac21f823d01f615742b1800b1d16088a11ec00b06a61654185821705ca351c152825b04b20d1c01e42098c2a185c50940fb8aba158c035843f01f62484104843f01a503ee2c983a50b4a373c088839a80d7133421f85630aba01ac07d89c51d16157445b8563138a0a6421d406b8aba15942b1843f00d62e4c11e8283874a111a11ec06b087e15942ae892b001628cc30b85631726165c14180a1114101ae035810d058615742b1843f0016088e1118a2a80d710cc035843f09d2165411e44e98aba158c490820989a60822219c4e908660a663288591089e0e94355840f0532373a219c4e9087e13dc30b83a50b4a040421944f78aba002c46584d3144513a621f85630aba248426980d3041113960058a070ab22822111c55d0ac610fc546835b044510fe21f84cd801606da24fcaeb145a0d845ce4489872e0bf4074432d8aca158c1968b9c89072d9c26b8b4a887f359400584038ac60f921dbc8c909a628821b1ca3113ce0d7c4fd432d8aca158c0058a2d06ce2a4211ec21b1e1101be28b810d1bd614d46b6823d00dd04be28d812e865714cc1b142ed815e0baa0ebc269065504be1ca87ea81cb075c0d8406f872e100a005c00b00de04bc1cf808709320edc0728559094e26f42698221116d0396005812f073e021c072806f05da088445c42ed894e134c4df412f80de0394005812f039a1594115c9ad0427260c1af8992839b26344ec835f134104be19e821f0e5611ec04340fb81f615644d440fb935615744e64087843e03ea037c00b00de021c1db832d0829021e00583a500de021c2b2855900160e740978b05065a2c9c590866109be2c3439b81011b2e296a097c00b00de021c2b2812f039a0dac3e0847d040a0bb40808d8f17fa1854584406f810e15942ac80e5001601bc24c8b27074a002c6048ee50202081411540878016021c1d2839c810f002c10980e5010e385420ac1dd0b4a0814673421384260e940054213810e0394109855d16522c1c59785a71b16198439d84d509be1c84587870d07be31a2109c0e5010e38541098415001610fc49584478b2e1694772810f0735021e24c800b010e157430983a501ca118c23e81011b2e297a043c00b074a039420a8ba70c22118c043443f820e10ce5fe82051dc9084e20a80e5087e084c25788a71146228444285a70dde129c44a4221821a165c2d2810f0231084e20a843f01ca10cc00583a501ca3854005810d088e0814110821317fa04042a34447821a14e4304851b0a3a042c23e443f8932039424e84339142157443e441581ca002c28b806f076e04bc70a8e83039a0e5c1028ce708f90ede313823b06d604345478e3108290ec6057809a80df043428b823b1aee0ec41da836b076e38a403784330886162c21f85c6888708841098028887f0b046e981270cf910ce0868c011992088401444158a2e105207dc10d0a7203ec20bc51b0a3a03a220ac6270bae3bc20e6c5170c4e043429b8dd30c7a0eac1cb8d6f0399100e28b83ab03990e6e6f5810d0a6a182430185fd0ba90396072800b073616442258d6903ba0e7473f8c3308063a2c1b844038b22103a1b8c09b053239a21b2c849038e072c448436388ea183a1a1c4030bcd0396072800b0b2237ac1d286a085d336ec27a4283821a37ac1d285a50a6a147408541398e92356c72282e905ca012208ac451088602da072c28300170454253800a80d71944072400b801601ac08a8363068604e41114363822a01ac25384148273362c39c8d4f0c22194409c86ab089e1674165864b1b461aca111cae70aba2ac2069c6510272164c2278c8301a508262b18c3483db360471441158412) (ReplayFast.packedGroup 6 0xf406c80ad05350ade05e875f05fa148c09184cd0b1e085c31b8e910ca6197416e82b704c10b7617e82dd05c60fd412045039c6e05142d443f78326147c1c885b31cdd02f605e821d042213341fb85890a050d8e1b1855707c9140e31b83930d6e191a1aec58906ba07421fbc0bd042208742668d490a06087c10883f709ba02b4292853487ef0fdc39f456f804a15ba1fbc0250282149431b81e3062a0fdc30784b5001a187c278858b17c9140e05e8211043a087c266873f099a14946a48637062a140c3078621001113f61b2887289130bac77940bd86360c8c05e8489013902f618d832305fa03a430586010c1a18dc05e858909f902f618d832305fa048c05e80ad04f216a22ddc3e50ac206da05ec0bd001916e6329837d8c6e0df205ec5b909ba0c6c19182fd01d20fdc0f18ecb09e22f9425a80bb017a0fd6260845b097619041fa45b98c6e126c329837c89ff13fc32e43f787ee0b222d4c60b090638da2d3c3c7015200a2251c4a30ab2157c5cb458b817a02ea2c3c525090515de13c80048adf0fdc77f45698c1a03ec23e453584f2120a218c82f086107de29281d903ee1722299c00b1365120e1f88698852b36e414a4337899e2e320adcb7d09a6249a05ec15b017a154c62c8482817b02f45b584d7169d056e0ad8553066d056e05e8b8482372ce40ad811b09ae2d5a14dc29b054a163c750452d8c7a344420745218d1a140a104c07d010602ac05982088a371634528812c8a2b004c4d9450b88020a842be8c508a0718dc28f8c4308da00a2250c6370a3e12820b3cef702cd034678a812101a113fe1d782608783177c130437983120f02081c10301060de426644e989fe13a45f244ff914a158444e448783121022230c48708c1133671b84cc89fb0fc42d443f5898208e437083f5016d001600282d2858b0b1413c41d985a60764041812c82cf059c19144fb88420a02243cb21090d10b621680f689ef344c2044485890a0f2c1e28c9e89d313a42b08b4916ca137c5cf44e996a62dc426f8bb089bb010403881230645109e23d80d18726109a05dc0d101751336074831c890f2c8c59740bb96822e3c26f80ba81a32cdc06880ba890b32841e48d3c836706cc37a4461963a2caa22dc61f069218d21a3c787074a0d1a22cc3c71c690e2e3e285211c5d0af615e8ea086eb1c146f4837508360e2a224c181005102e605c8736888f231c2688a18887f30341d28ded044a151a151c08100fa0a8a219c595010201f43bb82a0884f00e418e4417840a077220ac1c7071d0f8e08f810f0e1d0f3e5fa8e4d005d0ede3298d50837f06fc37e43af857e090204fc5990436027c7528db30a36047c62e439b9bd60ef21cbc7270f0e105c606438f91ea073c48d41b3872e0eac23d81b286830d0462f8c3115b500e6306803885cf0d5c173438d8c360f8a1b9c44f1bf906ce5de81b28143185c05040c981920dca1a0c8ef108e073c48b432984720b7412b401b8036025c0268c5a84ff0a9415182dd04fd0bbe1b882b7807a0a92158c60d08d2119c6ff831e853b134c214423d8c72292c2358c1884433bec26784d1123d082622d840882070874026832281e7133c269890c810f0c7c035c60d1c0200e202cc0e91bfe0c8a01cc2fd01d203e471b4013810e002c03580590abe004c01c8979094e12645088d4d0e7634143638465073211f40808c60807301ac253806b00b2004c0868399047a157c00583b680270ac4104808700b2157c03580f30732004c4478851099e1a2c684888a802701ac02c855f0ab2021c10480f306820e6430b862f0e82197c39c8d851a9e004c26780390252040c080868b02a207bc27d8d791395040e094861708fa11742424039935e0a7459940138c2e18bc39c89bb1022204c5bc8b3d05de318c34580390206004a079c06b093201ac086839b041201642af808701e6002c6a587391a9e088448b8923125208b62d083ce8443134c7618b7e81e7116459e40138da204a419481eb056e08b435280130a2a11841c6408780d60824043822101e50ac6257806a80b301ac257805900d6002c1c783af146e28b4288849901e20ac44be862f0e761ce41cc8ea713d90ebe035849900d60e6430b8059041218bc3a0865f0e72361439d86c705620e3c1d7868b18c6359c08087150e6e14b46f18b7a875f016430b8853137e26c42678129136a1cdc080815109f6121a158c10d00d60ac41cdc12109ba3ac21c7c2830561021e035839f010d0ac602c82b111ea016400588cd06c224ca158c06b094e0ac21a0c49900d50ac602c800b0562185c02c806b09320d0431787410cbe134c5708b41038e04a40a884d10732040439b8b5c8683016426988948563289426988cc8413129c03540f380d6082407984991ad23b446be420987360ac402c806b00160d042ac855f071e08246b48426841312640058d69041210521a0c39906820ebc4df8961040a081c0ee8b7a87c3002c516855514650ebe1d7834118c626fa1d7c34114490ac6158839b889201aa158c06b056203ce035800b01e6157c1c7c39909320e3c4dd8a21122e283c05084af111d0e3e26784d3121a22d414e88c881e7016403583990932002c0788059001618bc39d86c701e60d045128b87137e0bbc2888de08683133c2698911119a22e414ec73702021a2a079c34116f5)) (q (ReplayFast.packedGroup 6 0x162043ce89010d026e0ec8399000a026c0ec82b100b20d54322873f02710b2610f8c110c160c7a162c70d1101095e3ec831e83b3001404d81d91b1a17fc23e41d981360ac412b816c813711ec02c8319000a0ac431f86430c8a048c04d84a70952125c31588070cba01c40e5847703f5026e00282b10532026c00980590c8600143228319100e048c15880710396009c3dc849b0779026e02c835502460d4c32180050c8a0c64403809b02220ac414c865d00e2351c13081d904da37f2158c0590c86116c00282b102da0f440fc42bf808601c2158c0590c86116c13cc353000a0fdc0b6400584f20e640024279800a12b40b682790562095e12b847d042208740a042b180b209e400283130c7e191424c8123022211dc315860f0537149c058427982da0164322868d04f20a6c108821d0a8d0a6e12b827980b20d4c002864506320d5413c8e6d07ba103a13cc26104ba0afc160415f9cb60baa035cbd9005100160af821f00d60014254800882bf0014254815e83e30344014415f82be05b403581f108f60c7a0f8c05906a6191430582fd0aee02b472d81f10a7609620afc16d00b2095c08e8111024601ac1a986450cba351c0ec81f700e2057a028c0510de101ae0358005053605b212bc5c5063d021e158847c80d7001402c864506a6125c03581890a3e12044a5828480d7016403586450d1a021a035c0590c8a18fc1aa8353000a0c4c18c84ab024601ac1dd8235095611ec16082c704ad01ae28f868d1a9201ac16982d104f239640568e1080d7151432e400580b2190c002821f00d6116c05d406b80b201ac1aa801308710ade5448b9106ce289a035c059000a01ac10f80ba831f0fcc38b8423059901ae188821d04220d4c32285210a3e06240c7400580b2001418f864514a201aa157c41f0819001616282b700b20d4c1aa8645023a048c0888005055e39b43b18071058e102c0578dd9072611e438f8c14800b001432e42c79cda1d8c20740059a8e0012162c2b7072e126c00440058c8a146c0ec82c700090ade02c864308b6174c02c864308b60ada160cd2505d6038420742b7862612840b642af877e0ef405a80af004e1222058c12d016202040ec41f183e238cc12c429b8c9e116a0a2c52501a30514241405980b203442d8805885272a2c572835b145107de05680af0b9102c62e0812d0af215d405881f683e30b04175415f855e172417682f6820712f40af836713c2290202cc0590206085c76441d38b120fdc0e8c5b30bc1040e02c84ab0205072e13083af04b906ce405881a831f163434c82c503a1040e02c810309621ee2081c059023a0c743058ec90422004c0c7835d020616ba0c7c62d0b72004a0b1c4a309d502f60e481c715c5016602c84a701790506304882f1a9103ee1f2841d0f7102f602c80bd043a08440b1831d01f60f6c2d740fb828203ec2a34163817a085c02c816308f6063c73683dd1bf9063e02c80bd02c608440a080e9075a0a620b1c05902c60c7408884ad0ca602f410e82110b4e0df428a416380b2058c07d83db0281058e05e83150b5d058644b81cb10f102f618d82fd0646016425384ad02c202f4172830b0fe609640748c2f07e200d20b0c31b0c0e01640b183dd07820984070816082cf2e0c269892c82c701641ea832300b20c6c17e8163015602b4074825d075a09020b1c32308f6048c04d8dfd02c3097413082bf05d501660b084dd00b2036c01e80ab02ce058c18d831d0422063c074416382c2137405786010156058c0b084dd01b600f405580671c6e01640b3818f815e125c23d83c70a0e07c20b0c161004202cc02c8497077105b600987b882c3058429181230ebe0bf410b84ff042e0ca4291875f05fa03a413083b31cc905860b084270b5d058602c849708f605842848dad090d058623d8059092e05841bc805882c3088c02c84971d9611ec08884a9036e05846ff816d090a14041e3801309d105b608881611bfe0c5402c84a9092e11dc0918637025a183c31586370c1e0dfc2a484c303a60a4c12f416180b212a40db849708f6048c18d8e3702c20f1c0098ecb02da1404274416d86fe13dc13041618246140a02cc059015613740a0c6b1147602cc0f184f302822f943ce87b30f621f4a0a0c759099e1d5a02cc0590a461d7c17e80e90c0e085c306860105363a6400685230366058424d875f03c60bfc0a081b706fe0b2427882b682c31d7c05ec607076d016616e8211043a133439f82dd04220874266802500b202f423d81610136169c2c984511af6101a0b0c2dd062a084410e84cd043e01640f182e30ec605840db816d0d2a12d20b6c02508da0d8a0b0c16102ee05b40c7842885c7016423d8dfc85bb0164191847b05ba137401e80db1bf90b7618d832308f6181c1e08dfd1a4a098205dc363036d016602c8211043a133439f8059043e087423d80bb05c6002424d8ccb05ba0ec41df42e38c3e187205dc059062a084410e84cd085213442698bad17b20b246fd88ea80b30c6c17e8bbf00b2182c191812305c6137439382fd017602b4120865c817700f4369860d076a376414a81e3085216ec05d854a85c70c6c17e8bbf00b20c8c130812309f60b8a1fac0b505d90b8e23d837f09ed0ade5f280bb0ac20f9205ec637017a1d7c10b860d0c020a6c74c82b685bb1d24204429b89ba) (ReplayFast.packedGroup 6 0x29c09b802e81cb045c072402f81f6029c054801305ca0e8c017857b0bcd03ee05380fb026f112c09b40fb800a029c009862d0a56158c17081b7095e0d3407d819312960b441ea825c82cf025461c416384ea18920afc2730745029e05381378ac606da078c189080d029e25380a70c5a02a40d98012814f004c295862d0152163400281370a3e058c1a68563036e157c24c839901e2059c317815f0e761b1c0e88205000a029c0e641d187aa09820e0c3f1005106ce2c686370ca635520c7c20f0432141422a40a7814e0c220b3c44d0121058e2b184af036d058603880db012105062fd864681fb129c0b140d38596044a054c0a901fa157c069835b06c22a9a069ca4d06ce2c02054c0fd0ac606dc00980a90b66147c069815d02c223aa054c563036e004c21480fd0aaa050405484a706b629dc2678a828283155426880a915a103f62af80fd0d06280207ec563036e004c01a83f3094e0502054c3f30069024e1f980a90b1a11ac276871702ce102c049876501fa12420b3c58d0bb2124408a4141888e134c0a0416387e6163424c839905d21c320a0c4cf11890446328814102220e442d9851f0486398a053c2f1014d055611d8528828316245cc41378aaa157c4e383e118fe25b209ac1db0ced04b6002830480df311c03740e595f20392091c0050ce5047615d81c08223114c0fc40f39a1e2f62074c60907c611f200bc017023e19d206cc0d9054901261f9815d048a07dc212804881bf194473a40d38b120742068c6370be502e65ec8e9e81630dec0fa86ae810f0e74009406b81e6139a02bc13f1daa11cc14a40398ba20a2a002c03902aa001424d800500ae08c401c4057807201ac002862305f6037c1a4811102460474723823318de18ec23d805680d7001401c862306923644321863480cb22b42698962808f11c41f7825104160674211840a800b001432c8038800b01940358005021a00e4043823704460cf406f8115008d021e01c8629069d00160438123022201ac24e80390c52019417d833d02c604b40028a790365021e035849d007218a417d833d02c6364439581ed092e302431f8211040604dc0c281e304ae090c03e876f0f121fba035c06b00ca00e419e80df010e12ac09a86b103c9021e01c806b00ca037c14c80d3096901ae01c80df00ca0a6419e806b0222048c08e8217042207c2035c06500720bec19e80df0e56084410e8141010e03441f980b90e520d7403586df1d55021e0b18087095626ca043c039067a1cac108821d1b22190c06f80650b260a6410b84b5003a113c2f185b50e62044a035c243022501960358039067a048c03282110632021c1e386b10999021e0b180b1010d02de6428646810f088c004406580d6019401c82fb067a037c04383c70d6203a4119816704b1021e0358163010e02c625389b2810f00e434e86450246047419e80df016d01ae01c833d0e56087c249808680cb00e42c6806500d618dc17d8bcd0222048c14d406b8072163431b82fb067a1cac13c8211043a10c424780b080cb01ac2c68039067a037c08e81110246063c14d821704220192035c039067a021c1cc8e0e80af190402b8e8900d5021e6c88645010d07661238332815702ac0384005800a1194358811d0ade04446ff81d883db001417d832f08d618e43958211043e09e40f683871dfd09e60028a4b0e56087431482fb0a8604ec397412d825a18dc70d860f0466050213bc803173d07960b189b280b3016449841738df62f9a028c3a10e6d011e0b9811102463b1431482fb03ca009c1c980511bfa011c34e41e58c520bec0148233066505ce39f8d910e5618fc0f68dfe80a3048c0888050826b04743958d910c861cfc7628dff026a09dc22881e502e6091c19842778b26178c5ee8c830091085e0c781d284070bec32d41f1846619720ecc72b02220bec35384650ade03a4119866c83a704b40f8418f905e04fc73c416784f600ac1014163801600e209bc48f1c51034635884650ade1334322849d0956063a05bc65d046e11ec16382c104c1014631f864500a214a4014860f08f23a22032c69d0c8a1cac08e81231d8a0bec06880e90466080c32e827707320b0412c40518c8a0e4c5ec80508073088c05b803900ca00141a487b9002618dc2d640b78072019400283490f72004c1f281d308390196002834902da00e4032821705ca04dc04780990539023e21e829280cb00141a487b907ca023c20e8039032616cc1fb82d1089612ec170894b00c9023e01c80b7053202dc0028349036e0764047855702cd02f605e8163039e24720ecc403036d02de01c8589072216cc34683f707da112c22b82e1016d058e43c80bd11ed04e62c9844b0149023e5178b9f06c22bb201cc223000a0d243dc8005069200e404785590aaa127a047c163011e2a641b38a32811f157c5158367151900e60028349007205b202cc4d3171900e609c80590072085c1a988410ad20c8201cc13900b2147c1cc858d0e7e11f434680390bfe11a46ff82790b7e1304626808f080e151c2a681d884f3147c3f382d10aa107661d3820282c30d6c46d4139800a0c5c02c8349094e16e205ac0b5048104de1a9813680b300141a480588177166c13f409b82c2213202cc1b7065a1ee2002c005095e026a002c09b0962026c08e8059000a0b2405d405984f2)))) (q (q (ReplayFast.packedGroup 6 0xc04181804f0b363a24025849d181200a4092837f1d3d013e02783010606020403e80c68103125c180804f05f6013420c849908f602ec2cd87330e7e38d45288f13026d013e180804d00971064231859b012e03e4025827e809b0014027860b06020c0c049804d0b1e020c14280810052127406e83931d3d020e04181c0809b024c2c78637009a012c02284970932103420783ed0195024e23180f9009e0c0418184190b1e024c151805e814f00f406c80708127013c305800501261a0413c4093809e0c0418180a70051013e068849b0932127405e84970c6e2f3429285190a4e00142c7841908c611f407d804f012606ec0c280ff005210cc28d41bb88c611f424b841901322edc39e805f1c0e2f6c0dd840a81a3126c24e80bd092e163c314841908c60a8c15480d101fe03ec04981850e7a2f6c2db40938126194a154c0bd08c603e205ec637179a001405e849d092e11ec29285270b1e10640c8804b008a03ac2be86dc832300a46d28124817b043c23d84970936064429940b585ca194a04dc0bd0135009e1de83bf004e02d214bc2a707710a2e2a98557048909f625481e2846f09bc10a414d9a1632a40a68d2c844b157c12e41df9086072411b41bf837e06640ef421786ae03ea108c345000a126c2568016814f166c053410b8f0e042a001c5bd0005011e01380468377166c285412d8a9e04b2037c1e9051609a463786411b4e188c6f5806f0a321a04610839d052e085a037c3450962084463786411992369c10e82a90572126c112824504fa01bc10a8a3f12862974430822d059e06ec3aa406f8936188c12282af00de0d7c4a842af86be2ad2037c5a104ce34d403785c084230d1415487ff14c608441d28da10b4a38641ce850d0202256c595846104850aa663d82698016088a0ebc5911992086c1fc81d704d20b9413f8edf06850a2e0f4828b048a0a0c2e58688851707a4141828b0b9a282c6b284e4851712a434441e994b21bac58f40a9801602a20dcc35f042906ce1a282108323119439b8bc503d20674394408b8c8606ca01dc2070a220bc413386f703fa17d4365803b0212132c147828b0ae215cc05f81910576106c0dc808a811314240444215855e085416085ab15020aa415842c1842a004c2568a88855f002c54482a9895a08561548a890582295c15789e5042a15745414215800a08544c342af8552002c54442a98582359415482af150d0b0654082c11512158c52b42c7979205fc0ca42c18962001404787b3068a31bc31d82b38936005a158c02f15110abe2568a570ab62a0a154cc7b011d06fe0cc81be853b12bc256829d054321e4434835f11510a76043800b095e063442c886506ce227a043c39f010d0a6e5e284650e6e09ec39442979caa14da14ac94d12ea0d7c4ab42938bfa3682140c3a5010d09ee02280ef033a04920d7c357013206bc3124279803e020400a8083044e163c14240c98bd2032435e4275896e3c42139c64d1769098e002812482d705ac74b42378252230210ac23718c5083e1458ad30d7106be0d782630e0d070e13786c51c9e0bc41ab86250b6e098c16583510f2a05d40e186c283e716dc0f983a283cb07942084203841e13f20b1c27304ea043c1018519186e1a0410a81630051080e1ca820284eb09cc340843e84e702641ab85991bda086c13f425d95362bd45d442598f72095e01783e48497004c1384247896e13c204ec3a9013a36fa122ca5f165e0d7c55b424384ce131c13741e183c20e8a11bc205056508c60c48390844b2c24555835f14a502ae00a80aa842b089410a802884472cc455c835f14c1083e0a3884906ca072456e41e5871e072420a8ae083a30b5423e418d801600ba0a5c2070a1d038632b83b8819b081c17885f48197106415285df0501028e5ed81b081133c6c622406799da326c0a58d0280870efc1de80af0195005e00b820f0969005e00b8c7b0969005e00b823b096a188c11986350486166c25a86230086047c087847b00520f3c70382228087026432181af0e7e010c5af80a280c70a9c1de4043896a188c031846504621a1200bc4b50c4618d43208017007a010c0338ed31cd5010e00b803d096a188c31a86410086019e3b18bd28087005c01e84b50c4618d432082330086151c2078067055d010e11d84b5054e005c01e82470496188c31a86410466010c0bd8475005238d420580cd0462183c2b5857d03c6028c0c68089068221242a985571201005e25a86230c6a190411b82330486005c0f2847b04c20bac0708090802f188c31a8643002e0742121c2a704760ef2044cd231a3a348466982a9011108c61818d8284470d5c04c8e9f008e06b45af8bd881ff0c0c07f421f8f4e3b441de8381041508763278c6e8093165c28c80488217042c28e8da0821704bc08585a4842f38d4195415d8a320572108c6230c6a19045e18c010c76145c11d836906ee110a00bc623093615fc01182271856005a0c9c62703260b443b6420f9c4236d2028c11f00a1018e23280630e52182c76a833484070fc474f41f793ae154c4e741f183120be420640638e2e05740318dd908bd07b6232829483cb012c11341d184ba098411b81b385d6357c71140ff88de03fa09bc08100fa0a8208bc20502020b9a07dc6370bd5029e2c3839307e20a5c206402380460c041198e46805f) (q (ReplayFast.packedGroup 6 0x1acc31780a11d1a364c156873b0e721d0417982f50b06361432f822902ae05442c0805b037a06540bf868f0d261a446fb808d012e04cc1b684e30be1042e07c8acf0b96159456a4079800a2614002899701f626dc1af8078820b041407d891301f2158c2b28013121a24440888c20820b03ec489855d121d03ee25480f991d609ac26988d901d70d7c03b40e3894e01ba06ec4ab1115033e2ad856504b901f62a9822480df033c25480e301d601bc559807d0c7201bc338407d80de01f40db80cf09621f54108407d81f206da037c0eb00de296c03780dd019e06dc3118345096203e403e87ad042103760db80dd019e08146008345021501be0db8325019e03ec102834500de14ac082810b896231bc11d863b0cba0054108410581d6041207dc0eb01f604161af8b2681f706dc06783450c4612c407c807d03ce084203dc10100f503e62958005064a033c0d9806f0f0503ae07d80eb000a26b419280cf18f603e207dc0eb141a2aec1ad8a6281f30a2c03740eb81f603e412280eb0aa601ba07dc005042503e607580cf18f61d6c4f940eb864a06da071c005045503760db864118de033a06cc345002d033e06781e9044609a401740d185be057a067c2810445032e0b3822681932a4c103898e818f134c1f440bd8b2202f4063824f1e11031e32682930c6902f62c8864d0bda0f440978d651c8902ee05984f48173276c4d1835f131d02d65618445169d02c61f48b8912c6029e107821480fb181c03e8c408147165c73b401b8036032204ec01b0239025e00d8ae88127002425a40839aca172c0858299096902065da8641180101ee0d786e50ccd01de03c8b7500ee12b4588407980ee2c440c6808716cd01de03c8b75096201da03cc0051372159400580130aba158c5b98a1f0b122dac5b38c6d18c501de56c807716ea00144dc807b044201e41028c630016287a03cc0790ac62d9a03dc005137201dc5ba888d01c618bc39d87410b061b1c32f807b122a2c6c0e38107020a3a34359815117fa06f4156836d0db6376c71e82c680f701dc5ba800501c618bc39d86c7137201ec5b38079040a1bdc53f407b80ee0f6203cc09d068e1c9a03bcad900f22dcc63d807680f301e463784a9101e18ec10881b30ab62daa03ccad900ef287c1ad8a7e806700cc37140398072090a01dc01b007501d608081ae8037006c00580968037006c03b877100ee01d426984a9103901de03b807500f212a43ee407980ea0d7c254821480ef134c00d875d06be1d8203ac83f0fda0d7c3e6401b80361f3400d87ed000a1e3c03a877f00ee01e4614808103fa1b5408082050dce199a03ac01b0fda01dc03d807500f200143c787cd185207f436c8205040e04242658827051a20dc6108c110e9a20c200dc4a9012e0d1400d8097010601dc03d807519b634540d0819d0306024a00dc0970c46020c00d807b00ea01e4051834519b634cc0cc82d11a4e0ccc1b781ff1cb234da051c07700f60d1468a4097812e028c3e883610f2d028e04b80a306b61e8a051c35f012f1ea43f883670f35024e00d87750f521e0403b8079010207f41038101040a30343ef4083893612b40c4401b803602642cd840b1d3e01ce24d83cc8037006c039842b012e024c1f6808280e7029c039867f0745025e04c80a30036025c40e84cf1019029e05386210c3e3b42053c01b1892024c3f284c5010618dc20940938146006c04c807700ea3334667849b0c92024c40e84d71019028e00d80990b3639ec279409780ea01e466b864919a9006e31c82b501320d5c03981630b36126c2568ef908ca07b42588c57030200a400d80a30202048404b80a70f921edc2b087aa814f02041af8780812f1f44040879281271f5c400835f0f5d020e6288d9881031c7461440678b261afa027c23707d1013624b8419093600240b680fb0ca63a2c12c404b830e01c406781b0803f05cc033401b95460a9200cc01f003a0642004c4990032013c00d82b900960134314846301060024058833f08020042004c0810036013424d82b9009e006412780930c7a18ec00481f30bc9024e00c86290096006c0418419148602e40c740838102013c00d82b90936012c026862908c6020c058863d0c76093c00485ed07f60042041c0810032127400d804b0c521064231849708fa39cc64481a3031e093c74f81e117b1020600c804f00360ae4025804d0c52118c03e8bcd03ea02c41c38e9e8033013c24e801b0572126c025804d0c52118c0408bcd0162001400c847c810318a424b81e300fa094c0bb800b013501f60ec8158809f006c10c804b0c52013c11d813b0675013e03e84190b36012c34d8e2d026e177c24b8a508037127424c859b08c6006c23e8419009a0bbc20c804f007a100404081790c8d020624b849b0169013e231804f092e013407580810c520af2040c0eb0c0618e44b889ff1af609b4205404f8036118c07c82b90936013420c804e8037166c15c804b009a18a4231807d179a020400d81fb02a9006e00d862900960cea040c07d009618a45ec847b000a3a7c06e407d809a0e0a00dc01b091601f4040404f809e0022040c497013210641528dbd17b606b203ec11f02760ae4025804d0c52118c31c81db047a082c60e838717ae0804075401b809a0f9c00d813b04c5013e2ca82e5014e0dc2025c04d05f6) (ReplayFast.packedGroup 6 0x4de009806f1aca033a03cc13900f20d7c09b410982d611f2069c20716a231ac1c486cb06e6042404280d30521049e09781c480f3028c26980788143075c1ab843300d6002c0508127025505960c0805a824f01ac0938215002601bc04c804d099e016c31c84651df207b462b8e3503020e2c2ab8140824f01ec03ec35f00f901ee009804d06be0bc403d80a3040a17d407cc4cf0712016c2328d5c8143013428880b701fa044408b80190c36136c09380750e9e18640a080a1013201343628ea9099e117402d8c570c723be40f683270891026e2b08283001501ae07c806b06be026a005c00b04ed00b6005802c8193002c064415f8016390a0adc00b054105560058294829b002c24a41418016097209dc00b107504e60058436826f002c670413580161502099c00b0ad904be00584a48257002c3dc4127801627ba091c00b0f2104860058838823b002c3f7411b801620f208cc00b14dd045e0058a4e8223002c571410b80162bfa082c00b126103f600589a281f7002c4c740f980162bea075c00b14050376005897281b7002c4ab40d5801625d205cc00b171902de0058b028163002c5d840a580162aa2051c00b1721026e0058aa0812b002c4a6408780162a9203ec00b13b501e6005893480d7002c5d740698aae01ba033c46500b50196328806680b31cdc02d405783a2183a028c2310779011e105805a808b307402d403f824e096c23a8122807310bc070402f992a12fc6524019805e2b1c00c8a41159631ec1b389f4805f00bc560803580260232017c019005e12a455f402f8506167a00ccac90017002c06e4013895a00d40438019094e00d40178039002601aa01cc4a705060a7400c84990026016c01c84cf056d00e601780790e7236142678b3d14420ce45bf401381fa004c01a402d976200b4554403580321ee2016c9db173e25d401c8bae8033002c253800500320e64257829b00b612b42678ae303722e4200cc4af0032129c25689b3000a006425382a7095a0a8401f849900ae026c0f1802d0bfa189c2d180b9006a0a6402c403589320e6439b8465006a03bc0f6403587323a240028c5508aa01a402281390b8209c468f814d0a5e09da016c019094e12641cc803f1d121cdc0168e19006a0f440524035800a18e402b804508b2324c16d402d800a00642538499073212b404d8737005a04e46b0827b1bb23072016c4ad000a019200cc4990732129c00c8139005a1cdc0ce81ec805b00646bd8034803312b425382a1073200fc744800509320f0c32980190c721cdc23280511d1e04040878047023200a406d8327005a07da00cc4a7095a194c1508399007e3a2424c805b09e2046c03e8095014619e400c847d0a8e11742ff86050c1208cc0d280b107a204d2058c55104e233fc69884cf02922d0c16c8b908033129c2568653093213c408d803f00b601f4051809507323a2408781a70052191c0a0802302fa17e419b82550032035464240a3807e12b41d6873f0b8209c40d380b680fb12b402d803f073202942068c5b0882312c1d685a31aa601f419b40659382016625684a707321cdc080846500ca016425680eb01461b9c6098ce0814712b4363830f082e056a01fc005095a19042cb859b0b1a164c253803f0146040405884af0542126435880db078603e449b83e903de07344d1851109a6073c60988bb0dce1c844e9898f036a15c412e859d0c4e08ec16a855081f300b415040eb840e19bc670402d88ca0404075826f0d8e1b9c0168bab171225bc6f98afa805b040413786cd0cbe1b2c265810905e212dc07c8973171a2bfc133830d039e0a3c1ba802d02ad03e6080826f0d8a353c1928039045e258c11689748073144413786cb0212081c01c40eb954a0854527894d059e081c3348dc681b727244b48b9b16fa2bb416781cf0f2a2a4a058c4ad094e00fc2cb8d53007e1634256805b000a166c2538593066e133c4b183e9040e02c41678ae281471634002859b095a129c01f85970b260e6439b847d0bfe18246a980a30b3a367413840a380b6133c5c4896310320fa428882150076090a01fc58d002500662e08169007e1774002824d075a006471a8ef0808300f402080db0145039e210829681c707c42108d9a81bb0a0412b4097991a048a03ccd8b0f4901de311863480b701dc02d80971cfa27da02dc09700f20d143118d8d15aa016c0718ad080b7025c3ed807900b606cc567405b812e01e402d821d1599016e03c852b000a016c27c80dc81c7039c05440dd896231bc1a284ad0c763c3c159409781ba025c03b835f01ce038c03740e7895a01e2071c0790ac231ec53d40dd80ee0d7c1b089e28153156c0374097812e02a403c8c6f0c7612c4402821100f102a6141805a812f12a403cc077012e016c05480791d162b3c1b08a1a80f3063403c40a9801601e2049c09902720d5c09580d1178203940b2809281431bdc08b826e80eb1b5436386f704de081403a409780f2004c03c800b0142025c5b1802f00f1028603c80970016157c5678e811435025e03c80a1012e2b52050c0791d0202840058a1c814301e404bc5650b5601ba046c56100dd01ee03d81c280b703e4255805b011a03e425482a0811b02a414080f901ba016e07c80e301f6016c03ccad701d629f202dc10500f2041c07c84f901ce158c08581c717fa))) (q (q (ReplayFast.packedGroup 6 0xc41a2834b00c200cc02e8cf9001203dc78d801f8286007a012c003001e0954645834b01862f6c676400f800612b400184b1000612a40048025001e002a012c003095200240128059001f003c0168086804b000c004847b004a062430f82d70c6900960018009031212a400787bd058a3502007c0130012062400184a9001201346948025001e035c0a381e31e3611dc02a819709de04ba012c009000601346948013028e04fc01284a91e360ee2026c013001e32840a3814f00da33dc0768af1091a062476a80730089003e00184ad000612a40a3800f009a045467b80091d2e02bc27a83b9031200940ae813100e50136001849b0006051c76a804d001e34a463984a9095a02ac01e8143042206a463d81b303ca02a4101404d80121772007c0030952051c769400b801210b4005400780062b94003864d18de28a41ad8214800f00145c78007011a2dfa003c00707d22e3c40f83a501d2003c0b18965073a14e45c58205014d003e572881f059e027c4b24007923e2b940328003009a002476780630876041c2698b45170a2e3c40f804f0d9a1b1c32f86e702ae0544609800702522594514800f01b1013e083804e80c714fc004806280d709f400140658962000a028c4a90005013600184a9018d01261a28002807f03bc13d813102261022017c00901cd006e01d802f007e04e400d8c96807f350c25f8d1a805f01bc0a6802e807700ec037814d194d00ee65681391a8900b60168887113100b626f84d9110500a60048082800701241418002801706240ae4003809201340098009005a002c2c68029028a00ec1de803f000603da01dc0130012002c014814500a100a6005802d002600241ab8099042e0194329400b807600b40148307002601ac00580a1019d002e0058511060e00241af8119012a032410a815f099e019c6ae83890bea14c438985f0807700b401480130016002405280a3007601ac03d80b901a900ee016803a80cb03445e080c08077028c00984cf00fa059a016c013012601940428167005a041403a402d81aa046c183800b00d600ec069802c810b01941af802880cb12ac00980850b26194422780651166101c1b9816107be06ac32381a5034e0a7c066838508f902160098133001501960058093012a002408c80a50c360c1c06485930162021420080b7053e11d426a85850d721d4414880650c9502de3288011034902c62c98013001207c2049c0130012166c03cc09903e101d603c80b08053062c0048019016e045c049802900ea1c0c1c680bd024e033e03c81348053045c17880b70012006408e80130016036c10383090d8a393c6c28367071a03ac05e806718ae03741c4847d021e059c19381d3005201ac067816b1ddd037608b82f101b6081c18486cb0992052c06e81408127045c17880b700120064009800b0222136c04980db040e0c2436586c5099e13246c280670bde37c46ae40938256002408b80b700320c1c03a8703071a02f474786530126028206ec2f10bea023403583f702150336009810502cd0136002804c817303e4066407d800601f2043c2471a8101f600484f501be057202fc4cf00b1015e23e8057021e04b425d405588ee065c0398046807f062407184068013126c004812a803732ac25f8cac8013126c00d8009023e0122004c01b00120eac604401b80121ccc00d810f0091006e24e8009000a0a0c0924009800a126c24b800b007e0404024810f023e017c0358009002612740ad8463009a0554046820718d62d442c286cd02721c8c32f815302ae015400d8215039e045a00dc2070a22090c10786870836006a02fc009028a043425c404d81f601f407e403f89360124043849b00be118c23e83890932125c004803f00160fa410a8207017100fe24d805f0016021c231847d0712126424b849d02b618a40048c570e7e03745db82071c6a161426786e9017a183c28685310e32138437b81171b8e0b2c026816703aa08ec025803e81bb18a40918e35099e02f40b38c1b02ca03fa05cc2f10bea03940b34087893600240aa405f80be002c24c808c80bf125c23181210172021c07f84990092133c62b805f017a0c9c0b34087892e02e4267817500120374090800b08c600140e6813b0b0a012436b816518ae1cfc04384b91dde01aa072c19300d5030607284b480e701cc69f40bf818202fc67a41159a0e052469440739a8212fc68b403580e600d204bc4b102f500d61d2800b006a04d4026c0491ab6013411c810d022901361eb8d5b009a17fc30484631c09013608682c307ae10841bb83cd1ae6013424e83fb02f6004404b873104b505ae0ba812e82d32164034885a82cf0504034800a82bb019c02340658b3a0b2c032406f879601ba0a6c3c500dd04e61e4806e826f10d40374131896e366202dc26500b504be128805a82270fac02d40df87e6016a067c3ef00b502f631c805a810702f4041409b88421a7a03cc013013601ba024c14d0092033c00284d100b601e4097859301be044c1728358825f00d409a41058ca2113c0fc40cf9aca002a024c01300de0504024855700150126067814100f2172c09b83a501ba021c08284d100b6012439b813900d60404289800504860732067c07902ba016c268812f019e04141b58130819f004c067806e82bb004c03c8497043d04e62ce815d0495) (ReplayFast.packedGroup 5 0x4c00580650012001c00280ab0032015400b400b801201940098019001614ac0038033000a008c00a80168033001c31d806c8017004c0058007009e19041cd400b8026001c0198005004600640128015002e31d4039800a802b005400e802117c500960038005017a011403f80168033001c0028247017602f400b400780120194003400f83121bb400d805a800f050c0098007001e01743208d62801f01940128007001e086c00c847f0052009c1df83f504bd00960078041000d003e0038063004a00bc664853d039601940078664805f165c003402583ba001a00cc019000e359400380290012004c05a802501522d52012c009016a004c0548007001200a41b08a14801f090405682be800f01940078007004a21641b08870804b01940078013000e00940b4806906c221ca007c065002600240128051009601940098009004a010c0098beb08f61e14017814d001d00be00480250135001e0098047005e0094028800700ea073c018806100d228c2018c0130062009403880468063004c0238053006201a45a540758026011c0328069113d01c60548c5280c3051c23f81291a02012e78d83be808f00bc01287fa805f00bc00cc009003100be012805108fe2b94267801300ce011a012c013005a00943208051005e002403c8009005a0094320806101c60194004802d004a190403088b3009601c403a80f107ea1bb2025c02d004a190445980650c860184056809108f6012c0458075805a0094320800504be098411a80ca805f01d401680250c8201840288077001e0014032802e80ef04dc004806503c607940378c99007a07c203ac0510026001c03a8077011a0d8456d4077802601440468a2080eb01440308ae106c22892023c1890f4e011a039c4d709be001a001c097000501b603b800280c70204001406184e6000a02ecbb5000501560d9800280a73634001404f98de000a026c695000500de31880028067188c00140318c42000a016c61f0005009631a8002803f18cc001400b9696136459e40018012002c1ea80008017000c012800f068a0d2c6458013027233e40058c2301ee33ec78d801f00590096001803109660006001800f049a33c41298cef03d6009467a82ab069600f400080bf051219ec67e80331dea14fc4a94033806e0a243528e6707a61b04106808d1c3d00c6001802519ea322c02980c5096604e467c8e0f06ee308c29f8d6b19f633f42e8809c804b000c254800f049233c41278cef03d600943318ddd0062123407a8ce28063000c00783450696050c671800f049233c41278cef03d600943318ddd01e900960018025001e0954645824f19de)) (q (ReplayFast.packedGroup 4 0x340048001000a00740e480070851001600b800502ee0062003c0090206001c0008017003a004426b817d000a0062008c015017a01140ae8059033e0ff2003c009003a13e421180018012005c000801d09f2091c05e8005047e0a1a000c009002e007400086050c12183423a806708ce040c26b803b000e35b40b7400180ca002400b8005031200440708143015e02cc01c815d003e0074081800d09ae0004010847d021200fc00d402180ca11ec15f806f0ee500060328017001234bc68681cf0292077c000847b00ad007e00b8009000a3b441de8011047d0076028808e803310840704007849a001a00bc037000d005600f8006801f001c0b8806b00a20024003801302e2005478d8c89003e00b400b859309ea00646db8567008a007400781a507fe004200ec00700920014207840d07be09d439f80f30bf206aa00cc00702e23c6c00b84f50092164c00f8015000a00b46888ed708ea1014026819b182a00d42054017800e004c0b88089002a3c6c644802d0b8e13d400b8209001e14b400c806700ad003e0038171037e00f40074019800e0124002852d081203cc13a4017800e05c478d86ec802b001c00981711e3618dc0048007000a012401680e080170124003c05100ca001c005823b002a05640038033066200ac24685d6802b) (ReplayFast.packedGroup 1 0xb0012007427c8001001e019478d8013077d0006009801d00020014001813d00bd0016000803500ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26581 : (runProg 6 (evenMask 217) (s26581,get4 s26581 0) p26581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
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
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h79 h84 h93 h96 h99 h102 h106 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s26581 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4619 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z5440 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1957 102),Z6184,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4868,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z5566 u93 93),Z1076,Z1076⟩,⟨(R (R Z2210 u35 35) u44 44),Z6680,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,Z3412⟩,⟨⟨Z440,Z4999,Z440,Z440⟩,⟨(R u121 Z1276 121),(R (R Z5651 u96 96) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2485 108),(R Z7192 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3716⟩,⟨⟨Z632,(R (R Z5327 u93 93) u96 96),Z632,Z632⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5844,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,Z2767,(R Z4263 u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4676,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z906 84),Z5488,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6276,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z306 7),Z4895,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1126,(R Z5582 u93 93),Z1126,Z1126⟩,⟨(R u108 Z2274 108),(R Z6843 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3491⟩,⟨⟨(R u106 Z485 106),Z5042,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1339 u122 122),Z5698,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2547 121),(R Z7424 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3803⟩,⟨⟨Z686,(R Z5349 u96 96),Z686,Z686⟩,⟨(R u106 Z1753 106),Z5864,(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2827,Z4359⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4732 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z969 u67 67),(R (R Z5512 u93 93) u96 96),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u102 Z2057 102),(R Z6364 u28 28),(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z338 7),(R Z4953 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),(R Z5619 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2332,Z6895,Z2332,Z2332⟩,Z3547⟩,⟨⟨(R Z543 u67 67),(R (R Z5222 u93 93) u96 96),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1424,Z5799,Z1424,Z1424⟩,⟨(R u52 Z2620 52),(R Z7760 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3863⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z5401,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5984,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R Z2872 u127 127),(R Z4405 u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4814 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5530 u93 93),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u57 Z2097 57),Z6484,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3341⟩,⟨⟨(R u71 Z370 71),(R Z4976 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1215 84),(R Z5635 u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2415,(R Z7043 u28 28),Z2415,Z2415⟩,Z3611⟩,⟨⟨Z580,Z5295,Z580,Z580⟩,⟨(R u31 Z1560 31),(R Z5822 u127 127),(R u31 Z1560 31),(R u31 Z1560 31)⟩,(R u52 Z2678 52),(R Z4071 u96 96)⟩,⟨⟨(R Z806 u79 79),(R Z5422 u93 93),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1885,Z6084,Z1885,Z1885⟩,Z2924,(R Z4448 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4640,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z884,Z5451,Z884,Z884⟩,⟨(R (R u102 Z1972 102) u110 110),Z6212,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u121 Z2961 121)⟩,⟨⟨Z268,Z4876,Z268,Z268⟩,⟨Z1088,(R Z5570 u93 93),Z1088,Z1088⟩,⟨(R u108 (R u99 Z2220 99) 108),(R Z6738 u28 28),(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,Z3428⟩,⟨⟨(R Z462 u42 42),(R Z5028 u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5679 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2498 108),(R Z7254 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3755⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5334 u93 93),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1712,Z5848,Z1712,Z1712⟩,(R u126 Z2800 126),Z4292⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4696,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z917,(R Z5493 u127 127),Z917,Z917⟩,⟨(R u71 Z2018 71),Z6300,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z317 7),(R Z4903 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R (R Z5586 u93 93) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6862,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3503⟩,⟨⟨Z503,(R Z5046 u127 127),Z503,Z503⟩,⟨(R Z1365 u28 28),Z5702,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2556,(R Z7448 u28 28),Z2556,Z2556⟩,Z3823⟩,⟨⟨(R Z700 u110 110),Z5358,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u102 Z1757 102),(R Z5868 u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2839,(R (R Z4371 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4746,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1001 84),(R (R Z5516 u93 93) u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z2067 102),Z6400,(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u31 Z3231 31)⟩,⟨⟨(R u7 Z342 7),Z4960,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1177 u95 95),(R Z5623 u96 96),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2344 u110 110),Z6920,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3566⟩,⟨⟨Z547,(R Z5230 u93 93),Z547,Z547⟩,⟨(R u84 Z1435 84),Z5805,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u99 Z2656 99),Z3875⟩,⟨⟨Z771,Z5406,Z771,Z771⟩,⟨(R u52 Z1834 52),Z6012,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R Z2876 u127 127),(R Z4411 u93 93)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4824 u93 93),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1038,(R Z5553 u93 93),Z1038,Z1038⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6512,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3357⟩,⟨⟨(R u1 Z392 1),(R Z4982 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1227 84),(R Z5639 u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2426,Z7070,Z2426,Z2426⟩,Z3616⟩,⟨⟨Z586,Z5301,Z586,Z586⟩,⟨(R u31 Z1569 31),Z5829,(R u31 Z1569 31),(R u31 Z1569 31)⟩,(R u52 (R Z2689 u20 20) 52),Z4100⟩,⟨⟨Z811,(R Z5426 u93 93),Z811,Z811⟩,⟨Z1897,Z6112,Z1897,Z1897⟩,Z2928,(R Z4456 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4649,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z892 84),Z5475,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1977,Z6236,Z1977,Z1977⟩,(R u57 Z3019 57)⟩,⟨⟨(R u102 Z288 102),Z4884,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5574 u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u99 Z2230 99),Z6759,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3446⟩,⟨⟨(R u106 Z476 106),Z5033,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1319,(R Z5686 u127 127),Z1319,Z1319⟩,⟨(R u57 Z2512 57),(R Z7297 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3763⟩,⟨⟨Z657,(R (R Z5339 u93 93) u127 127),Z657,Z657⟩,⟨Z1741,(R Z5852 u127 127),Z1741,Z1741⟩,(R u126 Z2809 126),Z4308⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4715,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,(R Z5498 u127 127),Z943,Z943⟩,⟨(R u71 Z2023 71),Z6320,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u71 Z325 71),Z4944,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R Z5592 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6885,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3519⟩,⟨⟨Z518,Z5054,Z518,Z518⟩,⟨(R Z1388 u95 95),(R Z5707 u127 127),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7487,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3832⟩,⟨⟨(R Z704 u110 110),Z5387,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u99 Z1799 99),(R Z5872 u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2851,(R Z4392 u93 93)⟩⟩,⟨⟨⟨Z87,Z4793,Z87,Z87⟩,⟨(R u84 Z1008 84),(R (R (R Z5520 u93 93) u96 96) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z2072 102),Z6428,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z362 71),(R Z4965 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1198,(R Z5627 u96 96),Z1198,Z1198⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6934,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3572⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5235 u96 96),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5813 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2661 u116 116),Z3883⟩,⟨⟨Z779,(R Z5411 u127 127),Z779,Z779⟩,⟨(R u108 (R u99 Z1849 99) 108),Z6036,(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,(R u52 Z2885 52),(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4832 u96 96),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1049,(R (R Z5558 u93 93) u127 127),Z1049,Z1049⟩,⟨(R u121 Z2126 121),(R Z6548 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3375⟩,⟨⟨(R u65 Z421 65),(R Z4986 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R Z5643 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2450 u79 79) u127 127),Z7102,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3661⟩,⟨⟨(R u108 Z591 108),(R Z5309 u127 127),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5835,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R Z2741 u54 54) u61 61),(R Z4119 u127 127)⟩,⟨⟨(R u65 Z840 65),(R (R Z5430 u93 93) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1903 102),Z6128,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u57 Z2941 57),(R (R Z4467 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z902 84),Z5481,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1992 7),Z6252,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u102 Z293 102),(R Z4888 u127 127),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1114,(R Z5578 u93 93),Z1114,Z1114⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6783 u28 28),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3471⟩,⟨⟨Z480,Z5037,Z480,Z480⟩,⟨Z1331,Z5693,Z1331,Z1331⟩,⟨(R u121 Z2538 121),(R Z7359 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3783⟩,⟨⟨Z680,(R Z5345 u96 96),Z680,Z680⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5859 u127 127),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R u126 Z2816 126),(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4724,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z950 84),(R Z5505 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2053 u38 38),Z6348,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z334,Z4949,Z334,Z334⟩,⟨(R u7 Z1148 7),(R Z5596 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2297 46),Z6889,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3530⟩,⟨⟨Z529,(R Z5208 u93 93),Z529,Z529⟩,⟨(R Z1392 u95 95),Z5794,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7692 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3858⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z5396 u127 127),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5968,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,Z2857,(R Z4400 u93 93)⟩⟩,⟨⟨⟨Z141,Z4807,Z141,Z141⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5526 u93 93),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2076,Z6452,Z2076,Z2076⟩,Z3323⟩,⟨⟨(R u71 Z366 71),(R Z4971 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1206,(R (R Z5631 u96 96) u127 127),Z1206,Z1206⟩,⟨Z2404,(R Z6982 u28 28),Z2404,Z2404⟩,Z3594⟩,⟨⟨Z574,(R (R Z5246 u96 96) u127 127),Z574,Z574⟩,⟨(R (R Z1547 u93 93) u96 96),Z5817,(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,(R u52 Z2671 52),Z4024⟩,⟨⟨Z797,(R Z5416 u127 127),Z797,Z797⟩,⟨Z1857,Z6052,Z1857,Z1857⟩,Z2912,(R Z4437 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4836 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5562 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u106 Z2171 106),Z6628,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3385⟩,⟨⟨(R u65 Z428 65),(R (R Z4990 u96 96) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1253 57),(R Z5647 u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2454,Z7147,Z2454,Z2454⟩,Z3689⟩,⟨⟨Z620,Z5321,Z620,Z620⟩,⟨(R u65 Z1692 65),Z5839,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2758,Z4236⟩,⟨⟨(R u65 Z849 65),(R Z5436 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1923,Z6168,Z1923,Z1923⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4624,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R Z5441 u96 96),Z859,Z859⟩,⟨(R u102 Z1963 102),Z6188,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4869,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z5567 u93 93),Z1077,Z1077⟩,⟨(R Z2212 u44 44),Z6688,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3422⟩,⟨⟨Z443,(R Z5001 u127 127),Z443,Z443⟩,⟨(R u121 Z1277 121),(R (R Z5652 u96 96) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2487 108),Z7197,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3718⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z5328 u93 93),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5845,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,Z2769,Z4268⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4680,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,Z5489,Z908,Z908⟩,⟨(R u71 Z2012 71),Z6284,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z310 7),Z4898,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1127,(R (R Z5583 u93 93) u127 127),Z1127,Z1127⟩,⟨(R u108 Z2275 108),(R Z6845 u28 28),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3498⟩,⟨⟨(R u106 Z486 106),Z5043,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1340 u122 122),Z5699,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 Z2548 121),(R Z7434 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3805⟩,⟨⟨Z689,(R Z5350 u96 96),Z689,Z689⟩,⟨Z1754,(R Z5865 u127 127),Z1754,Z1754⟩,Z2828,(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4742,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z997 84),(R (R Z5513 u93 93) u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z2059 102),Z6380,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z339 7),Z4954,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R Z5620 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2336,Z6896,Z2336,Z2336⟩,Z3550⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z5223 u93 93),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u84 Z1428 84),Z5800,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u99 Z2651 99),Z7803,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3864⟩,⟨⟨Z758,(R Z5402 u127 127),Z758,Z758⟩,⟨Z1818,Z5988,Z1818,Z1818⟩,(R Z2873 u127 127),(R Z4407 u93 93)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4819 u93 93),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1023,(R (R Z5531 u93 93) u127 127),Z1023,Z1023⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6492,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3351⟩,⟨⟨Z386,(R Z4977 u93 93),Z386,Z386⟩,⟨(R u84 Z1220 84),(R Z5636 u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2418,Z7048,Z2418,Z2418⟩,Z3613⟩,⟨⟨(R u108 Z581 108),Z5296,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u31 Z1562 31),Z5825,(R u31 Z1562 31),(R u31 Z1562 31)⟩,(R u52 Z2680 52),Z4076⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R Z5423 u93 93),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1888,Z6092,Z1888,Z1888⟩,(R Z2925 u116 116),(R Z4451 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4644,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z885 u20 20),Z5452,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6216,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z269 u38 38),Z4877,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5571 u93 93) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 Z2222 108),Z6743,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3437⟩,⟨⟨(R u106 Z470 106),Z5029,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5680,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2504 u110 110),Z7271,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3756⟩,⟨⟨Z652,(R Z5336 u93 93),Z652,Z652⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5849 u127 127),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u126 Z2803 126),Z4296⟩⟩,⟨⟨⟨Z35,Z4700,Z35,Z35⟩,⟨(R Z938 u20 20),Z5494,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2019 71),Z6304,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 Z318 71),Z4931,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5589 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6869,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3505⟩,⟨⟨Z514,Z5048,Z514,Z514⟩,⟨Z1369,(R Z5704 u127 127),Z1369,Z1369⟩,⟨Z2560,(R Z7450 u28 28),Z2560,Z2560⟩,Z3824⟩,⟨⟨(R Z701 u110 110),Z5360,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u106 Z1758 106),Z5869,(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2848,(R Z4375 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4748,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1002 84),(R (R Z5517 u93 93) u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z2068 102),Z6404,(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z343 7),Z4961,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,(R (R Z5624 u96 96) u127 127),Z1182,Z1182⟩,⟨(R Z2345 u110 110),(R Z6922 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3568⟩,⟨⟨Z548,(R Z5231 u93 93),Z548,Z548⟩,⟨(R u84 Z1440 84),(R Z5806 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2657,Z3880⟩,⟨⟨Z774,(R Z5407 u127 127),Z774,Z774⟩,⟨(R u52 Z1837 52),Z6020,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R Z2877 u127 127),(R Z4412 u93 93)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4825 u93 93) u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1044,(R Z5554 u93 93),Z1044,Z1044⟩,⟨(R u121 Z2121 121),Z6516,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3359⟩,⟨⟨(R u1 Z398 1),(R Z4983 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u96 96),(R Z5640 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2427,(R Z7072 u28 28),Z2427,Z2427⟩,Z3619⟩,⟨⟨(R u108 Z587 108),(R Z5302 u127 127),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u31 Z1574 31),(R Z5831 u127 127),(R u31 Z1574 31),(R u31 Z1574 31)⟩,Z2719,Z4104⟩,⟨⟨(R u1 Z814 1),(R Z5427 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1899 102),Z6116,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z2929 u116 116),(R Z4457 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z894 84),Z5476,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1981 7),Z6240,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u102 Z289 102),Z4885,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1103,(R Z5575 u93 93),Z1103,Z1103⟩,⟨(R u99 Z2233 99),Z6761,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3447⟩,⟨⟨Z477,Z5034,Z477,Z477⟩,⟨Z1320,Z5687,Z1320,Z1320⟩,⟨(R u57 Z2518 57),(R Z7333 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3776⟩,⟨⟨Z663,(R Z5340 u96 96),Z663,Z663⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5854,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,(R u126 (R u102 Z2812 102) 126),(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4719 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z945 84),Z5500,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2030,Z6328,Z2030,Z2030⟩,(R u108 Z3116 108)⟩,⟨⟨(R u71 Z326 71),Z4945,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5593 u96 96),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u108 Z2285 108),Z6886,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3521⟩,⟨⟨Z519,(R Z5055 u127 127),Z519,Z519⟩,⟨(R Z1389 u95 95),Z5790,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2596,(R Z7646 u28 28),Z2596,Z2596⟩,Z3833⟩,⟨⟨(R u7 Z710 7),Z5390,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 Z1803 99),Z5956,(R u99 Z1803 99),(R u99 Z1803 99)⟩,Z2852,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4796,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1010 84),(R Z5523 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2073,Z6432,Z2073,Z2073⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u71 Z363 71),(R (R Z4966 u93 93) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1202,(R Z5628 u96 96),Z1202,Z1202⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6936 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3589⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5241 u96 96),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u126 Z1544 126),Z5814,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u52 Z2667 52),Z3885⟩,⟨⟨Z782,Z5413,Z782,Z782⟩,⟨(R u99 Z1851 99),Z6040,(R u99 Z1851 99),(R u99 Z1851 99)⟩,Z2888,(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨Z194,(R Z4833 u96 96),Z194,Z194⟩,⟨Z1053,(R Z5559 u93 93),Z1053,Z1053⟩,⟨(R u121 Z2128 121),(R Z6552 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3378⟩,⟨⟨(R u65 Z422 65),(R Z4987 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),(R Z5644 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z7118 u28 28),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3663⟩,⟨⟨Z593,Z5310,Z593,Z593⟩,⟨Z1659,(R Z5836 u127 127),Z1659,Z1659⟩,(R (R Z2744 u54 54) u61 61),(R Z4197 u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5431 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1905 102),Z6148,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u57 Z2945 57),(R (R Z4468 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4668,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z903 84),Z5482,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1993 7),(R Z6256 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3030 57)⟩,⟨⟨Z294,Z4889,Z294,Z294⟩,⟨Z1123,(R Z5579 u93 93),Z1123,Z1123⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6788,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3472⟩,⟨⟨(R u106 Z481 106),Z5039,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R Z1336 u122 122),Z5695,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2541 121),Z7372,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3799⟩,⟨⟨Z681,(R Z5346 u96 96),Z681,Z681⟩,⟨(R u102 Z1750 102),Z5860,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u126 (R u102 Z2818 102) 126),(R Z4319 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4725 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z952 84),(R Z5507 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2054 u38 38),Z6352,(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z335 7),Z4950,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R Z5597 u96 96) u127 127),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u46 Z2299 46),Z6890,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3531⟩,⟨⟨Z535,(R Z5209 u96 96),Z535,Z535⟩,⟨(R Z1393 u95 95),(R Z5795 u127 127),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2611 u122 122),Z7724,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3859⟩,⟨⟨(R u7 Z720 7),Z5397,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5972,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,Z2858,(R Z4401 u93 93)⟩⟩,⟨⟨⟨Z159,Z4808,Z159,Z159⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5527 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2081,(R Z6456 u28 28),Z2081,Z2081⟩,Z3325⟩,⟨⟨(R u71 Z367 71),(R Z4972 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1207 u20 20),(R Z5632 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2407,(R Z6995 u28 28),Z2407,Z2407⟩,Z3608⟩,⟨⟨Z577,(R Z5257 u127 127),Z577,Z577⟩,⟨(R u31 Z1554 31),Z5818,(R u31 Z1554 31),(R u31 Z1554 31)⟩,(R u52 Z2672 52),Z4060⟩,⟨⟨Z799,(R Z5417 u127 127),Z799,Z799⟩,⟨(R u108 Z1859 108),Z6056,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2913,(R Z4440 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4837 u96 96) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1073 u93 93),(R Z5563 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6656,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3386⟩,⟨⟨(R u65 Z430 65),Z4994,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),(R Z5648 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2458 46),Z7164,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3691⟩,⟨⟨Z621,Z5323,Z621,Z621⟩,⟨(R u65 Z1694 65),Z5840,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2761,Z4240⟩,⟨⟨(R u65 Z851 65),(R Z5437 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1951 102),Z6172,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u121 Z2954 121),Z4496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4628,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,Z5447,Z864,Z864⟩,⟨(R u102 Z1969 102),Z6192,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u121 Z2959 121)⟩,⟨⟨Z247,Z4873,Z247,Z247⟩,⟨Z1079,(R Z5568 u93 93),Z1079,Z1079⟩,⟨(R (R Z2213 u35 35) u44 44),Z6708,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,Z3425⟩,⟨⟨Z446,Z5022,Z446,Z446⟩,⟨(R Z1282 u93 93),Z5675,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2489,(R Z7249 u28 28),Z2489,Z2489⟩,Z3722⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z5332 u93 93),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u65 Z1703 65),(R Z5846 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2770,Z4284⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,Z5491,Z909,Z909⟩,⟨(R u71 Z2013 71),Z6292,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z315 7),Z4901,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1128,(R Z5584 u93 93),Z1128,Z1128⟩,⟨(R u108 Z2277 108),Z6857,(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3500⟩,⟨⟨Z487,Z5044,Z487,Z487⟩,⟨Z1341,Z5700,Z1341,Z1341⟩,⟨(R u121 Z2550 121),(R Z7445 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3806⟩,⟨⟨Z692,Z5354,Z692,Z692⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5866,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,Z2830,(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4744,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z998 84),(R (R Z5514 u93 93) u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2061,Z6384,Z2061,Z2061⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z340 7),Z4958,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R Z5621 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2339,Z6898,Z2339,Z2339⟩,Z3563⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5227 u93 93),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u84 Z1429 84),(R Z5801 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2652,Z7809,Z2652,Z2652⟩,Z3866⟩,⟨⟨Z765,Z5403,Z765,Z765⟩,⟨(R u52 Z1830 52),(R Z5992 u28 28),(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z2874,(R Z4408 u93 93)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4820 u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1025,(R Z5551 u93 93),Z1025,Z1025⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6496 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3353⟩,⟨⟨Z387,(R (R Z4978 u93 93) u127 127),Z387,Z387⟩,⟨(R u84 Z1221 84),(R (R Z5637 u96 96) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2423,Z7056,Z2423,Z2423⟩,Z3614⟩,⟨⟨(R u108 Z582 108),(R Z5297 u127 127),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u31 Z1563 31),Z5826,(R u31 Z1563 31),(R u31 Z1563 31)⟩,(R u52 Z2683 52),Z4092⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z5424 u93 93),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R Z1893 u38 38),Z6100,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z2926 u116 116),(R Z4453 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4647 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z887 u20 20),(R Z5453 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6224,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z270 u38 38),(R Z4882 u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5572 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u108 (R u99 Z2224 99) 108),Z6745,(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,Z3443⟩,⟨⟨Z472,Z5030,Z472,Z472⟩,⟨(R (R Z1312 u28 28) u58 58),Z5682,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2507,Z7284,Z2507,Z2507⟩,Z3757⟩,⟨⟨Z653,(R Z5337 u93 93),Z653,Z653⟩,⟨(R u102 Z1739 102),Z5850,(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u126 (R u102 Z2806 102) 126),Z4304⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4707 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),Z5496,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6308,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3071⟩,⟨⟨(R u71 Z321 71),Z4935,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5590 u96 96),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6875,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3506⟩,⟨⟨Z515,Z5049,Z515,Z515⟩,⟨Z1375,Z5705,Z1375,Z1375⟩,⟨(R u52 Z2564 52),Z7467,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3825⟩,⟨⟨(R Z702 u110 110),(R Z5362 u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u99 Z1794 99),(R Z5870 u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,Z2849,(R Z4376 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4749,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1004 84),(R (R Z5518 u93 93) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z2069 102),Z6408,(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z344 7),Z4963,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1184,(R Z5625 u96 96),Z1184,Z1184⟩,⟨(R Z2346 u110 110),Z6929,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3569⟩,⟨⟨Z551,(R Z5233 u93 93),Z551,Z551⟩,⟨(R Z1443 u96 96),Z5808,(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R u99 Z2658 99),Z3881⟩,⟨⟨Z775,Z5409,Z775,Z775⟩,⟨(R u99 Z1845 99),Z6028,(R u99 Z1845 99),(R u99 Z1845 99)⟩,Z2878,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4829 u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1046,(R Z5556 u93 93),Z1046,Z1046⟩,⟨(R u121 Z2123 121),Z6524,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3372⟩,⟨⟨(R u65 Z415 65),(R Z4984 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R Z5641 u96 96),Z1235,Z1235⟩,⟨Z2438,Z7077,Z2438,Z2438⟩,Z3620⟩,⟨⟨Z589,Z5304,Z589,Z589⟩,⟨(R u31 Z1579 31),Z5832,(R u31 Z1579 31),(R u31 Z1579 31)⟩,Z2735,Z4112⟩,⟨⟨(R u1 Z817 1),(R Z5428 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1900 102),Z6120,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R Z2930 u116 116),(R Z4463 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4652,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,Z5478,Z897,Z897⟩,⟨(R u7 Z1986 7),Z6244,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u102 Z291 102),Z4886,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1105,(R (R Z5576 u93 93) u127 127),Z1105,Z1105⟩,⟨(R u99 Z2235 99),Z6771,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3452⟩,⟨⟨Z478,(R Z5035 u127 127),Z478,Z478⟩,⟨Z1322,Z5690,Z1322,Z1322⟩,⟨(R u57 Z2524 57),(R Z7356 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3778⟩,⟨⟨(R Z673 u30 30),(R Z5343 u96 96),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u102 Z1744 102),Z5855,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u126 Z2813 126),(R Z4313 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4720 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z947 84),(R Z5502 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2047,Z6332,Z2047,Z2047⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u71 Z332 71),Z4946,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R Z5594 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2293 108),Z6887,(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3522⟩,⟨⟨Z522,(R Z5056 u127 127),Z522,Z522⟩,⟨(R Z1390 u95 95),Z5791,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7651 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3835⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z5394,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u99 Z1805 99),Z5960,(R u99 Z1805 99),(R u99 Z1805 99)⟩,Z2854,(R Z4397 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4799 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1013 84),(R Z5524 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2074,Z6440,Z2074,Z2074⟩,Z3318⟩,⟨⟨(R u71 Z364 71),(R Z4967 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1203 u20 20),(R Z5629 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2401,Z6979,Z2401,Z2401⟩,Z3591⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5243 u96 96),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u126 Z1545 126),(R Z5815 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u52 Z2668 52),Z3886⟩,⟨⟨Z783,(R Z5414 u127 127),Z783,Z783⟩,⟨(R u108 (R u99 Z1853 99) 108),Z6044,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,(R u52 Z2897 52),(R Z4424 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4834 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,(R Z5560 u93 93),Z1056,Z1056⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6560 u28 28),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3382⟩,⟨⟨(R u65 Z424 65),(R Z4988 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),(R Z5645 u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2452 u79 79) u127 127),Z7123,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3665⟩,⟨⟨Z599,(R Z5312 u127 127),Z599,Z599⟩,⟨(R u1 Z1666 1),(R Z5837 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2746,(R Z4203 u96 96)⟩,⟨⟨(R u65 Z845 65),(R Z5434 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1909,Z6152,Z1909,Z1909⟩,(R u57 Z2946 57),Z4484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4671 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z904 84),Z5485,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1997 7),Z6264,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z304 7),Z4892,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1124,(R (R Z5580 u93 93) u127 127),Z1124,Z1124⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6790,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3488⟩,⟨⟨(R u106 Z482 106),Z5040,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1337 u122 122),Z5696,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2542 121),(R Z7401 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3800⟩,⟨⟨Z683,(R Z5347 u96 96),Z683,Z683⟩,⟨(R u102 Z1751 102),(R Z5861 u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2825,(R Z4320 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4729 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z958,(R Z5508 u127 127),Z958,Z958⟩,⟨Z2055,Z6356,Z2055,Z2055⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z336 7),(R Z4951 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z5617 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 Z2304 46),(R Z6891 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3545⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5213,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u84 Z1422 84),Z5796,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7743 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3860⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z5398,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5976,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,Z2863,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4812 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5528 u93 93),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2083,Z6472,Z2083,Z2083⟩,Z3326⟩,⟨⟨(R u71 Z368 71),(R Z4973 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1209 84),(R Z5633 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2411,(R Z6996 u28 28),Z2411,Z2411⟩,Z3609⟩,⟨⟨Z578,Z5283,Z578,Z578⟩,⟨(R u31 Z1556 31),Z5820,(R u31 Z1556 31),(R u31 Z1556 31)⟩,(R u52 Z2674 52),(R Z4067 u93 93)⟩,⟨⟨Z802,(R (R Z5418 u93 93) u96 96),Z802,Z802⟩,⟨(R u108 Z1862 108),Z6060,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2914,(R Z4443 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4846,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1074 u93 93),(R Z5564 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6664,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3388⟩,⟨⟨(R u65 Z431 65),Z4995,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R (R Z5649 u96 96) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2463,Z7166,Z2463,Z2463⟩,Z3694⟩,⟨⟨Z623,Z5324,Z623,Z623⟩,⟨(R u65 Z1695 65),Z5841,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2764,Z4244⟩,⟨⟨(R u65 Z853 65),(R Z5438 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1953 102),Z6176,(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u121 Z2955 121),Z4504⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4632,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,Z5449,Z882,Z882⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6196 u28 28),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u121 Z2960 121)⟩,⟨⟨Z259,(R Z4875 u127 127),Z259,Z259⟩,⟨Z1082,(R Z5569 u93 93),Z1082,Z1082⟩,⟨(R (R Z2214 u35 35) u44 44),Z6713,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,Z3427⟩,⟨⟨Z452,Z5023,Z452,Z452⟩,⟨Z1288,Z5677,Z1288,Z1288⟩,⟨(R u108 Z2497 108),(R Z7252 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3754⟩,⟨⟨(R Z650 u93 93),(R Z5333 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1704 65),Z5847,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2771,Z4288⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4687,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z915,Z5492,Z915,Z915⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6296,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z316 7),(R Z4902 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,(R (R Z5585 u93 93) u127 127),Z1129,Z1129⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6860,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3501⟩,⟨⟨Z493,Z5045,Z493,Z493⟩,⟨(R u31 Z1358 31),(R Z5701 u127 127),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u121 Z2551 121),(R Z7447 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3818⟩,⟨⟨Z695,Z5356,Z695,Z695⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5867 u127 127),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,Z2836,(R (R Z4369 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4745,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z999 84),(R (R Z5515 u93 93) u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2064,Z6392,Z2064,Z2064⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨⟨(R u7 Z341 7),Z4959,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),(R Z5622 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2342 u110 110),Z6900,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3564⟩,⟨⟨Z546,(R Z5229 u93 93),Z546,Z546⟩,⟨(R u84 Z1434 84),Z5802,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u99 Z2655 99),Z3868⟩,⟨⟨Z770,Z5405,Z770,Z770⟩,⟨Z1831,Z6008,Z1831,Z1831⟩,(R Z2875 u127 127),(R Z4409 u93 93)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4821 u93 93),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1032,(R Z5552 u93 93),Z1032,Z1032⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6504,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3355⟩,⟨⟨(R u1 Z389 1),(R Z4979 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,(R Z5638 u96 96),Z1224,Z1224⟩,⟨Z2425,(R Z7058 u28 28),Z2425,Z2425⟩,Z3615⟩,⟨⟨Z583,Z5298,Z583,Z583⟩,⟨(R u31 Z1566 31),(R Z5827 u127 127),(R u31 Z1566 31),(R u31 Z1566 31)⟩,(R u52 (R Z2688 u20 20) 52),Z4096⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5425 u93 93),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1894 u38 38),Z6108,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z2927 u116 116),(R Z4455 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4648 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),Z5474,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6232,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨(R u102 Z286 102),Z4883,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5573 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u99 Z2226 99),(R Z6754 u28 28),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3445⟩,⟨⟨(R u106 Z473 106),Z5031,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5684,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2509 57),Z7295,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3762⟩,⟨⟨Z654,(R Z5338 u93 93),Z654,Z654⟩,⟨(R u106 Z1740 106),(R Z5851 u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u126 Z2807 126),Z4307⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4712,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z942 u20 20),Z5497,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6312 u28 28),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z322 71),Z4943,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R Z5591 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6884,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3517⟩,⟨⟨Z517,(R Z5050 u127 127),Z517,Z517⟩,⟨Z1376,(R Z5706 u127 127),Z1376,Z1376⟩,⟨(R u52 Z2576 52),Z7480,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3830⟩,⟨⟨(R Z703 u110 110),Z5384,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u99 Z1797 99),(R Z5871 u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,Z2850,(R Z4387 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4750 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1007 84),(R (R Z5519 u93 93) u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z2070 102),(R Z6412 u28 28),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z361 71),Z4964,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1197,(R Z5626 u96 96),Z1197,Z1197⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6931,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3570⟩,⟨⟨Z557,(R (R Z5234 u93 93) u127 127),Z557,Z557⟩,⟨(R u31 Z1461 31),(R Z5810 u127 127),(R u31 Z1461 31),(R u31 Z1461 31)⟩,(R u99 Z2659 99),Z3882⟩,⟨⟨Z777,Z5410,Z777,Z777⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6032,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,(R u52 Z2884 52),(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4831 u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1047,(R Z5557 u93 93),Z1047,Z1047⟩,⟨(R u121 Z2125 121),Z6532,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3373⟩,⟨⟨(R u65 Z418 65),(R Z4985 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R (R Z5642 u96 96) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2449 u79 79),Z7090,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3635⟩,⟨⟨(R u108 Z590 108),Z5308,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u31 Z1614 31),(R Z5834 u127 127),(R u31 Z1614 31),(R u31 Z1614 31)⟩,(R (R Z2740 u54 54) u61 61),Z4116⟩,⟨⟨(R u1 Z823 1),(R Z5429 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1902 102),Z6124,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u57 Z2939 57),(R Z4464 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4664,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z901 84),(R Z5480 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1987 7),Z6248,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u102 Z292 102),Z4887,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1108,(R Z5577 u93 93),Z1108,Z1108⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6774,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3469⟩,⟨⟨(R u106 Z479 106),Z5036,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1326,(R Z5692 u127 127),Z1326,Z1326⟩,⟨(R u121 Z2535 121),(R Z7357 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3780⟩,⟨⟨Z679,(R Z5344 u96 96),Z679,Z679⟩,⟨(R u106 Z1746 106),(R Z5856 u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u126 (R u102 Z2815 102) 126),(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4723,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z948 84),Z5503,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2052 u38 38),Z6340,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z4947,(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5595 u96 96),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2295,Z6888,Z2295,Z2295⟩,Z3524⟩,⟨⟨Z523,Z5206,Z523,Z523⟩,⟨Z1391,Z5793,Z1391,Z1391⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7691 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3854⟩,⟨⟨(R u7 Z716 7),Z5395,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 Z1808 99),Z5964,(R u99 Z1808 99),(R u99 Z1808 99)⟩,Z2855,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4800 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5525 u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2075,Z6448,Z2075,Z2075⟩,Z3319⟩,⟨⟨(R u71 Z365 71),(R Z4970 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1205 u20 20),(R Z5630 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2402,Z6981,Z2402,Z2402⟩,Z3593⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5245 u96 96),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u126 Z1546 126),(R Z5816 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u52 Z2669 52),Z4020⟩,⟨⟨Z795,Z5415,Z795,Z795⟩,⟨(R u108 Z1855 108),Z6048,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R (R Z2902 u54 54) u64 64),(R Z4435 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4835 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1062,(R Z5561 u93 93),Z1062,Z1062⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6568 u28 28),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3384⟩,⟨⟨(R u65 Z427 65),(R Z4989 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R (R Z5646 u96 96) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z7132 u28 28),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3668⟩,⟨⟨Z609,(R Z5313 u93 93),Z609,Z609⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5838,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z2757,Z4232⟩,⟨⟨(R u65 Z847 65),(R Z5435 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1914,Z6160,Z1914,Z1914⟩,(R u57 Z2947 57),Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4672 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z905 84),(R Z5487 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2007 71),Z6272,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z305 7),(R Z4893 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1125,(R Z5581 u93 93),Z1125,Z1125⟩,⟨(R u108 Z2273 108),(R Z6840 u28 28),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3489⟩,⟨⟨(R u106 Z484 106),(R Z5041 u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1338 u122 122),(R Z5697 u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2544 121),Z7410,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3801⟩,⟨⟨Z684,(R Z5348 u96 96),Z684,Z684⟩,⟨(R u106 Z1752 106),(R Z5862 u127 127),(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2826,Z4348⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4731 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z961,(R (R Z5509 u93 93) u96 96),Z961,Z961⟩,⟨(R Z2056 u38 38),Z6360,(R Z2056 u38 38),(R Z2056 u38 38)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z337 7),(R Z4952 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R Z5618 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2310,Z6893,Z2310,Z2310⟩,Z3546⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z5221 u127 127),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1423,Z5797,Z1423,Z1423⟩,⟨Z2613,(R Z7754 u28 28),Z2613,Z2613⟩,Z3861⟩,⟨⟨(R u7 Z723 7),Z5400,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5980,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,Z2864,(R Z4404 u93 93)⟩⟩,⟨⟨⟨Z163,(R (R Z4813 u93 93) u96 96),Z163,Z163⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5529 u93 93),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u57 Z2095 57),Z6476,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3337⟩,⟨⟨(R u71 Z369 71),(R Z4974 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1212,(R Z5634 u96 96),Z1212,Z1212⟩,⟨Z2413,(R Z6998 u28 28),Z2413,Z2413⟩,Z3610⟩,⟨⟨(R u108 Z579 108),Z5292,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u31 Z1557 31),Z5821,(R u31 Z1557 31),(R u31 Z1557 31)⟩,(R u52 Z2677 52),(R Z4069 u96 96)⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z5419 u93 93),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1871,Z6080,Z1871,Z1871⟩,Z2920,(R Z4447 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4848 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1075 u93 93),(R (R Z5565 u93 93) u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2189,Z6672,Z2189,Z2189⟩,Z3390⟩,⟨⟨Z436,Z4996,Z436,Z436⟩,⟨(R u121 Z1271 121),(R Z5650 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7171,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3696⟩,⟨⟨Z625,(R Z5326 u127 127),Z625,Z625⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5842 u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z2766,Z4247⟩,⟨⟨(R u65 Z854 65),(R Z5439 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1954 102),Z6180,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u121 Z2956 121),(R Z4512 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26581 ok26581)
