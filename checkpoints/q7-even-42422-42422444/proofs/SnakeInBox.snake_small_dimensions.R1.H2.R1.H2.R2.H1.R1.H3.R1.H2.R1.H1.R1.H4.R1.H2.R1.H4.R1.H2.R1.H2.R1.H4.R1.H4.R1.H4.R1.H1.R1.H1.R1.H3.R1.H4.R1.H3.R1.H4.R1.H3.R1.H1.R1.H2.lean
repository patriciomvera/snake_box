import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s27360 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14631010439) (lf 57349) (lf 57349)) (node (lf 15235063971) (lf 125354795368534) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595480224) (lf 7453160220494521352200) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 69826572574827) (lf 909828291610361904) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13490004101) (lf 1116992772475125814) (lf 13490004101) (lf 13490004101)) (node (lf 15772000427) (lf 900818887292551220) (lf 15772000427) (lf 15772000427)) (node (lf 5436416009) (lf 8191237149027105013768) (lf 5436416009) (lf 5436416009)) (lf 16577781943)) (node (node (lf 14027071633) (lf 1035953267949748324) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766673) (lf 900825487046672448) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151123) (lf 7305631310497920057364) (lf 5839151123) (lf 5839151123)) (lf 3195163)) (node (node (lf 10268893321) (lf 900803496814116888) (lf 10268893321) (lf 10268893321)) (node (lf 12953526453) (lf 1080990361923141718) (lf 12953526453) (lf 12953526453)) (node (lf 129757741859012) (lf 828753601639006240) (lf 129757741859012) (lf 129757741859012)) (lf 3539307))) (node (node (node (lf 1335429) (lf 10470121598) (lf 1335429) (lf 1335429)) (node (lf 15369281699) (lf 125354795581540) (lf 15369281699) (lf 15369281699)) (node (lf 15235375299) (lf 8191075019440519381000) (lf 15235375299) (lf 15235375299)) (node (lf 1080995317913796782) (lf 1071965575314260038) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1206973497100812292) (lf 109960223178824) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 95119232770189) (lf 119858848055348) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504387) (lf 7305586270103599759372) (lf 14698504387) (lf 14698504387)) (lf 1720444884026638398)) (node (node (lf 14161240211) (lf 1080992560946429963) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 9150611986836148224064) (lf 12282388627) (lf 12282388627)) (node (lf 12618104419007622332438) (lf 6125039690877872898070) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3178801)) (node (node (lf 14698127515) (lf 1035911485635477528) (lf 14698127515) (lf 14698127515)) (node (lf 104466222497946) (lf 126458467958886) (lf 104466222497946) (lf 104466222497946)) (node (lf 135805726941351) (lf 999900283084193824) (lf 135805726941351) (lf 135805726941351)) (lf 3506553))) (node (node (node (lf 2483101701) (lf 94566456066059) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 981890283426283564) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1876165) (lf 7453232278088559411208) (lf 1876165) (lf 1876165)) (lf 141303419117745)) (node (node (lf 385035) (lf 14630838358) (lf 385035) (lf 385035)) (node (lf 4228243499) (lf 9150485880549023481910) (lf 4228243499) (lf 4228243499)) (node (lf 129756332327052) (lf 7674584201973245181964) (lf 129756332327052) (lf 129756332327052)) (lf 3514795)) (node (node (lf 99516071190661) (lf 119857237655576) (lf 99516071190661) (lf 99516071190661)) (node (lf 846776247694688404) (lf 109959619199048) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8523604047) (lf 6494019608349008805910) (lf 8523604047) (lf 8523604047)) (lf 3375425)) (node (node (lf 6375612447) (lf 119858848301108) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956079) (lf 1117019159881777254) (lf 69823350956079) (lf 69823350956079)) (node (lf 8121000009) (lf 7305703376888051138596) (lf 8121000009) (lf 8121000009)) (lf 85772108619800))) (node (node (node (lf 7231862348606289805445) (lf 1116991672963498036) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416508041) (lf 8855464070661142249516) (lf 12416508041) (lf 12416508041)) (node (lf 127007486173379) (lf 8781442887394336833544) (lf 127007486173379) (lf 127007486173379)) (lf 1859763)) (node (node (lf 2214731789) (lf 125358956437604) (lf 2214731789) (lf 2214731789)) (node (lf 35737416622125) (lf 9150611981338590085174) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966972615) (lf 999900281742016524) (lf 14966972615) (lf 14966972615)) (lf 3293455)) (node (node (lf 83573018345606) (lf 810731504266543128) (lf 83573018345606) (lf 83573018345606)) (node (lf 135802505322647) (lf 9150639012831959007304) (lf 135802505322647) (lf 135802505322647)) (node (lf 7181459491) (lf 8191237156723686408214) (lf 7181459491) (lf 7181459491)) (lf 3178833)) (node (node (lf 106113677893785) (lf 119859653607488) (lf 106113677893785) (lf 106113677893785)) (node (lf 175926222913568) (lf 8190984947447971807240) (lf 175926222913568) (lf 175926222913568)) (node (lf 1071986469458690218) (lf 7453376409769309945894) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 1035911486507892760)))) (node (node (node (node (lf 548869) (lf 125354795368459) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 136349911810134) (lf 12013887651) (lf 12013887651)) (node (lf 5033730115) (lf 7010456377123196321800) (lf 5033730115) (lf 5033730115)) (node (lf 69826438324303) (lf 7674737344151785357360) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7379382255801213173892) (lf 105562176667712) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8633859947400709554314) (lf 8855337974269622157364) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512009) (lf 8191246156226359771144) (lf 13490512009) (lf 13490512009)) (lf 141303956299961)) (node (node (lf 1543675923) (lf 1080989264223535204) (lf 1543675923) (lf 1543675923)) (node (lf 16174817457) (lf 1053947873035206720) (lf 16174817457) (lf 16174817457)) (node (lf 1728659) (lf 8191102047635353419796) (lf 1728659) (lf 1728659)) (lf 3227941)) (node (node (lf 101715094446217) (lf 1080947480969527320) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622837) (lf 1117021358502264918) (lf 16711622837) (lf 16711622837)) (node (lf 129757741613220) (lf 8781397864592202580000) (lf 129757741613220) (lf 129757741613220)) (lf 3457393))) (node (node (node (lf 1335431) (lf 864785690750451723) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 1117021360918298730) (lf 15369347237) (lf 15369347237)) (node (lf 13490495683) (lf 828752500516749320) (lf 13490495683) (lf 13490495683)) (node (lf 1076488969238724782) (lf 7453376426261984362564) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10537279629) (lf 119860190339144) (lf 10537279629) (lf 10537279629)) (node (lf 130303739076749) (lf 8855473082258443518004) (lf 130303739076749) (lf 130303739076749)) (node (lf 129207314768067) (lf 828747003226963980) (lf 129207314768067) (lf 129207314768067)) (lf 141303889133760)) (node (node (lf 29138736029701) (lf 1117024658043895920) (lf 29138736029701) (lf 29138736029701)) (node (lf 169328347856932) (lf 1035933475868033088) (lf 169328347856932) (lf 169328347856932)) (node (lf 2039961) (lf 7305631311597431685142) (lf 2039961) (lf 2039961)) (lf 3375413)) (node (node (lf 88521223397517) (lf 9150666008041444212760) (lf 88521223397517) (lf 88521223397517)) (node (lf 1548469) (lf 131956026097776) (lf 1548469) (lf 1548469)) (node (lf 1071983720075411622) (lf 8191237162221244547104) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3416479))) (node (node (node (lf 2483200005) (lf 900818890580885556) (lf 2483200005) (lf 2483200005)) (node (lf 15503515811) (lf 981894681472860204) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 6494019600652427411464) (lf 1630279) (lf 1630279)) (lf 9445818464107209818288)) (node (node (lf 1187979) (lf 125351037157387) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 1035927976699150390) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 7010528436916257636364) (lf 6375989323) (lf 6375989323)) (lf 3211529)) (node (node (lf 12147990677) (lf 1080949682677350424) (lf 12147990677) (lf 12147990677)) (node (lf 34638307581975) (lf 1080983770759037000) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827022) (lf 8191147084731138834454) (lf 1827022) (lf 1827022)) (lf 3547567)) (node (node (lf 4228112407) (lf 1080962877085319220) (lf 4228112407) (lf 4228112407)) (node (lf 11732696719070564040734) (lf 5534653800828964536328) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1925227) (lf 891813892295540772) (lf 1925227) (lf 1925227)) (lf 819738704125280280))) (node (node (node (lf 319495) (lf 900819990092513334) (lf 319495) (lf 319495)) (node (lf 12416589961) (lf 1116987274044571692) (lf 12416589961) (lf 12416589961)) (node (lf 1035941177416278150) (lf 909828288926007304) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 8523817079)) (node (node (lf 5435957257) (lf 128657491288170) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446929) (lf 1035927978309894198) (lf 62126769446929) (lf 62126769446929)) (node (lf 7583965263) (lf 7453376395475658784780) (lf 7583965263) (lf 7583965263)) (lf 3227925)) (node (node (lf 1253401) (lf 8486322012608304431128) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 1117002667207360584) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789603) (lf 8781650060673777647638) (lf 15369789603) (lf 15369789603)) (lf 3424599)) (node (node (lf 88521156264080) (lf 1080969474155085888) (lf 88521156264080) (lf 88521156264080)) (node (lf 141300197744825) (lf 7231790284410349322248) (lf 141300197744825) (lf 141300197744825)) (node (lf 16175177963) (lf 8781650069469870669862) (lf 16175177963) (lf 16175177963)) (lf 83571944439832)))) (node (node (node (node (lf 548875) (lf 128653330300939) (lf 548875) (lf 548875)) (node (lf 55528894275619) (lf 128657491460202) (lf 55528894275619) (lf 55528894275619)) (node (lf 13356277955) (lf 6125039683181291503624) (lf 13356277955) (lf 13356277955)) (node (lf 132507192090855) (lf 909831590682116158) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 352267) (lf 1035933476472012864) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 1026919677798563892) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399305) (lf 8191291192222633558024) (lf 14027399305) (lf 14027399305)) (lf 2105581)) (node (node (lf 5570224147) (lf 125352782102539) (lf 5570224147) (lf 5570224147)) (node (lf 3691421747) (lf 1035947773948379200) (lf 3691421747) (lf 3691421747)) (node (lf 1728661) (lf 999900282278887444) (lf 1728661) (lf 1728661)) (lf 3260711)) (node (node (lf 12416458905) (lf 1053962169773539352) (lf 12416458905) (lf 12416458905)) (node (lf 9150449853405433594008) (lf 1035953273251348580) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 6912794663) (lf 7231916398394055458848) (lf 6912794663) (lf 6912794663)) (lf 3391859))) (node (node (node (lf 1597579) (lf 119858310512651) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 136349911859320) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543875) (lf 7674584199774221926408) (lf 15369543875) (lf 15369543875)) (node (lf 62129856716849) (lf 8191291226307494019142) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11610988677) (lf 1035937874786959432) (lf 11610988677) (lf 11610988677)) (node (lf 8707709976289488486540) (lf 7379562420672666271798) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027415693) (lf 8191048000041778364428) (lf 14027415693) (lf 14027415693)) (lf 3227907)) (node (node (lf 86321931657363) (lf 131949851967499) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973740197) (lf 1080969472141819968) (lf 101716973740197) (lf 101716973740197)) (node (lf 120410684874907) (lf 6493992586751244533782) (lf 120410684874907) (lf 120410684874907)) (lf 3522869)) (node (node (lf 720662262378037388) (lf 864785696924631084) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953559213) (lf 1035953267077333092) (lf 12953559213) (lf 12953559213)) (node (lf 7584145509) (lf 828753601907441700) (lf 7584145509) (lf 7584145509)) (lf 3441023))) (node (node (node (lf 11074084997) (lf 119858848129076) (lf 11074084997) (lf 11074084997)) (node (lf 100617059360931) (lf 119858310856748) (lf 100617059360931) (lf 100617059360931)) (node (lf 56630687883331) (lf 7453250292487068925960) (lf 56630687883331) (lf 56630687883331)) (lf 974899)) (node (node (lf 1433739) (lf 131950455947350) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 1035947773277290550) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 8191120057635816423436) (lf 7449862223) (lf 7449862223)) (lf 3326217)) (node (node (lf 47830433718291) (lf 981879286967664664) (lf 47830433718291) (lf 47830433718291)) (node (lf 11437512780695877238806) (lf 8855464086054305038408) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376005665) (lf 909828289865531414) (lf 6376005665) (lf 6376005665)) (lf 3227975)) (node (node (lf 35736342749209) (lf 119858982518838) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819292335) (lf 6272523563778688778248) (lf 12819292335) (lf 12819292335)) (node (lf 1630363545428901930) (lf 855785095410728998) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 900803493189845003))) (node (node (node (lf 1368199) (lf 1026920779927552054) (lf 1368199) (lf 1368199)) (node (lf 101166211170440) (lf 8486322028001467220020) (lf 101166211170440) (lf 101166211170440)) (node (lf 4899528773) (lf 7231979435594699227144) (lf 4899528773) (lf 4899528773)) (lf 8523800679)) (node (node (lf 9731940489) (lf 131956026204272) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 1116992771602710582) (lf 11879702701) (lf 11879702701)) (node (lf 16174948559) (lf 6272568606372032331796) (lf 16174948559) (lf 16174948559)) (lf 3227927)) (node (node (lf 18143619751945) (lf 8855301930079440338968) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639157) (lf 131956025983062) (lf 12416639157) (lf 12416639157)) (node (lf 15772442819) (lf 909828290133966874) (lf 15772442819) (lf 15772442819)) (lf 3514795)) (node (node (lf 2617548835) (lf 119860190478408) (lf 2617548835) (lf 2617548835)) (node (lf 106115557171377) (lf 8191020976244990836744) (lf 106115557171377) (lf 106115557171377)) (node (lf 16175177957) (lf 891813892698193962) (lf 16175177957) (lf 16175177957)) (lf 100066028216374)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136349911810059) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 1035953269090599012) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13624729795) (lf 7231844327605877866504) (lf 13624729795) (lf 13624729795)) (node (lf 132507192058031) (lf 999906881764573252) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1400971) (lf 1116998269764829248) (lf 1400971) (lf 1400971)) (node (lf 1351104630041640972) (lf 1035947773143072820) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12175328513094792527882) (lf 6051207673089068548108) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 69826438225983)) (node (node (lf 14161191059) (lf 1117019160485757030) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 119859653361728) (lf 12148170915) (lf 12148170915)) (node (lf 47834326425623) (lf 7010456384819777716246) (lf 47834326425623) (lf 47834326425623)) (lf 3391789)) (node (node (lf 155033153003530) (lf 8855464059666025971736) (lf 155033153003530) (lf 155033153003530)) (node (lf 12819194011) (lf 125358956331108) (lf 12819194011) (lf 12819194011)) (node (lf 131407143526599) (lf 882806692772347936) (lf 131407143526599) (lf 131407143526599)) (lf 3375481))) (node (node (node (lf 7158066364012550996100) (lf 1080958476085461003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540137507) (lf 981884785868062764) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490495621) (lf 828753600028393480) (lf 13490495621) (lf 13490495621)) (lf 141303419363537)) (node (node (lf 139271) (lf 1117002668079775816) (lf 139271) (lf 139271)) (node (lf 3288719399) (lf 981894682143948854) (lf 3288719399) (lf 3288719399)) (node (lf 129756332376260) (lf 7674566187574735667212) (lf 129756332376260) (lf 129756332376260)) (lf 3318163)) (node (node (lf 12147925139) (lf 774704908015599640) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 1035937872303800392) (lf 101716973625493) (lf 101716973625493)) (node (lf 120410617757850) (lf 8781388851895389683734) (lf 120410617757850) (lf 120410617757850)) (lf 3522871)) (node (node (lf 846764701413179532) (lf 1053936881274535980) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12684992669) (lf 1117018060370149476) (lf 12684992669) (lf 12684992669)) (node (lf 7584145481) (lf 7305676355290286866468) (lf 7584145481) (lf 7584145481)) (lf 10470088715))) (node (node (node (lf 13221601413) (lf 1026919677798285323) (lf 13221601413) (lf 13221601413)) (node (lf 12416508069) (lf 1053962171115716652) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821735768159698950) (lf 7231916385199915925512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023651)) (node (node (lf 1695919) (lf 8456421387) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 119858982273078) (lf 12819226791) (lf 12819226791)) (node (lf 16040730831) (lf 855785093665898508) (lf 16040730831) (lf 16040730831)) (lf 3162383)) (node (node (lf 84023517438318590189256710) (lf 8412526029114077249560) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802102669479) (lf 8855473093253559795784) (lf 135802102669479) (lf 135802102669479)) (node (lf 6913040483) (lf 7231979443291280621590) (lf 6913040483) (lf 6913040483)) (lf 3162443)) (node (node (lf 4362346521) (lf 1116992773615976502) (lf 4362346521) (lf 4362346521)) (node (lf 175926223028272) (lf 7231754255613330292744) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407411962027) (lf 1071957877524906022) (lf 131407411962027) (lf 131407411962027)) (lf 119856968171531))) (node (node (node (lf 79791760533807327459983364) (lf 1080963975187660854) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994466657705893576714) (lf 981890283963154484) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 4899528713) (lf 8781505937789120135176) (lf 4899528713) (lf 4899528713)) (lf 7986798647)) (node (node (lf 10805715081) (lf 14630838398) (lf 10805715081) (lf 10805715081)) (node (lf 16174686383) (lf 8486403099391829803072) (lf 16174686383) (lf 16174686383)) (node (lf 132505178546321) (lf 8191029990041315360788) (lf 132505178546321) (lf 132505178546321)) (lf 3424537)) (node (node (lf 88520954929301) (lf 8486403077401597247512) (lf 88520954929301) (lf 88520954929301)) (node (lf 136902151184567) (lf 1080989262411497558) (lf 136902151184567) (lf 136902151184567)) (node (lf 6778806309) (lf 7305649331493499338784) (lf 6778806309) (lf 6778806309)) (lf 3359083)) (node (node (lf 6644097059) (lf 1080973872201597000) (lf 6644097059) (lf 6644097059)) (node (lf 141300197630113) (lf 828744803935240200) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906676909) (lf 7453376411968333201450) (lf 15906676909) (lf 15906676909)) (lf 105563586388032))))) (node (node (node (node (node (lf 90117) (lf 14631010315) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 126454307012694) (lf 11476983971) (lf 11476983971)) (node (lf 9445602264933327044768) (lf 7674521149379438624776) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69826572574823) (lf 936849889374634032) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10268844169) (lf 100064618856502) (lf 10268844169) (lf 10268844169)) (node (lf 11745452195) (lf 981894682009731124) (lf 11745452195) (lf 11745452195)) (node (lf 114912455614661) (lf 8781532959386884407304) (lf 114912455614661) (lf 114912455614661)) (lf 136356019617974)) (node (node (lf 14027202705) (lf 1053967664244621323) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607917) (lf 119859653034048) (lf 132504104607917) (lf 132504104607917)) (node (lf 1522263958621798418) (lf 7453205263087864905748) (lf 1522263958621798418) (lf 1522263958621798418)) (lf 3277083)) (node (node (lf 12416393367) (lf 119856968679448) (lf 12416393367) (lf 12416393367)) (node (lf 106115288703129) (lf 1117019159478976598) (lf 106115288703129) (lf 106115288703129)) (node (lf 129757741858980) (lf 7305658338692754096160) (lf 129757741858980) (lf 129757741858980)) (lf 3285391))) (node (node (node (lf 1597573) (lf 810742494416699403) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 1080990364876013670) (lf 125905692565667) (lf 125905692565667)) (node (lf 8338874188302428700867) (lf 8781370829800298774536) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8855513644349823500462) (lf 999913478834339920) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1206988890464952330) (lf 109956934729739) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 130303739125901) (lf 8486529193584326639668) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772246211) (lf 8781325796003048243212) (lf 15772246211) (lf 15772246211)) (lf 17249018097)) (node (node (lf 7748434236364146507923) (lf 1117021358502264843) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466531) (lf 1026926276613275712) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248573974) (lf 6493974572352735019030) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3211569)) (node (node (lf 14698111123) (lf 8855491081263790243864) (lf 14698111123) (lf 14698111123)) (node (lf 103366039781530) (lf 1117021365079048298) (lf 103366039781530) (lf 103366039781530)) (node (lf 135805189808295) (lf 1071957877122252832) (lf 135805189808295) (lf 135805189808295)) (lf 3539321))) (node (node (node (lf 4630585349) (lf 819754097288069172) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 8412580083304722071596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613957) (lf 7674593206973476683784) (lf 1613957) (lf 1613957)) (lf 1153054011731837136)) (node (node (lf 647179) (lf 14630436875) (lf 647179) (lf 647179)) (node (lf 7449468971) (lf 900819989488533558) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 7305658327697637818380) (lf 5436465223) (lf 5436465223)) (lf 3547567)) (node (node (lf 10268876933) (lf 1026906487148806168) (lf 10268876933) (lf 10268876933)) (node (lf 846777897163456660) (lf 1026940575230492744) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14967062734) (lf 7453250300183650320406) (lf 14967062734) (lf 14967062734)) (lf 3408193)) (node (node (lf 2080595991) (lf 1026919681556774964) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956063) (lf 9150666053121420951658) (lf 69823350956063) (lf 69823350956063)) (node (lf 8121098313) (lf 7674638258362913259556) (lf 8121098313) (lf 8121098313)) (lf 85772108652568))) (node (node (node (lf 1105927) (lf 98965107228724) (lf 1105927) (lf 1105927)) (node (lf 12416589989) (lf 9150611975841031946284) (lf 12416589989) (lf 12416589989)) (node (lf 927851487757353094) (lf 855785093397463048) (lf 927851487757353094) (lf 927851487757353094)) (lf 1728691)) (node (node (lf 3288473613) (lf 126458468032614) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446959) (lf 1026920779055136822) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040714439) (lf 1071957875780075532) (lf 16040714439) (lf 16040714439)) (lf 3326223)) (node (node (lf 819738705199775878) (lf 7379517368183718068248) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 7010591510958326464662) (lf 1053952272424058952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504023779) (lf 8781532967083465801750) (lf 15504023779) (lf 15504023779)) (lf 3342673)) (node (node (lf 106113677893777) (lf 1026926278626541632) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691421881) (lf 5534689829625983565832) (lf 106115691421881) (lf 106115691421881)) (node (lf 1071986469458493610) (lf 7674737338654227218470) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 1080947482513244184)))) (node (node (node (node (lf 286727) (lf 126454307283046) (lf 286727) (lf 286727)) (node (lf 15235113123) (lf 10470015062) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 7305604282303086018568) (lf 5033746499) (lf 5033746499)) (node (lf 69826438324271) (lf 8781541988576371720240) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1138699) (lf 119859653435456) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 9150485879449511854132) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 8781541966586139164680) (lf 14027399365) (lf 14027399365)) (lf 16712130745)) (node (node (lf 1812111379) (lf 1117018060974129252) (lf 1812111379) (lf 1812111379)) (node (lf 16174686353) (lf 1080969471202082880) (lf 16174686353) (lf 16174686353)) (node (lf 14698569923) (lf 855785094202769428) (lf 14698569923) (lf 14698569923)) (lf 3162407)) (node (node (lf 10268876937) (lf 83571340132376) (lf 10268876937) (lf 10268876937)) (node (lf 12953526425) (lf 1117024657037197398) (lf 12953526425) (lf 12953526425)) (node (lf 1892455) (lf 828755800662294560) (lf 1892455) (lf 1892455)) (lf 3482023))) (node (node (node (lf 1597575) (lf 900814492534374444) (lf 1597575) (lf 1597575)) (node (lf 12148056197) (lf 128653330464874) (lf 12148056197) (lf 12148056197)) (node (lf 13490495683) (lf 7010501413119470108680) (lf 13490495683) (lf 13490495683)) (node (lf 1974385) (lf 7674737355146901635140) (lf 1974385) (lf 1974385))) (node (node (lf 11611021453) (lf 1026930675263766600) (lf 11611021453) (lf 11611021453)) (node (lf 6936768500368374268044) (lf 9150620987438333214772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8634058124478159274122) (lf 7010456379322219577356) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3162371)) (node (node (lf 10182836929063844724740) (lf 1117024657037197323) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 169328347856916) (lf 8855491103254022799424) (lf 169328347856916) (lf 169328347856916)) (node (lf 16711753881) (lf 8191075027137100775446) (lf 16711753881) (lf 16711753881)) (lf 3391797)) (node (node (lf 86322065875085) (lf 1080947481909264408) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548461) (lf 136354072608888) (lf 1548461) (lf 1548461)) (node (lf 1108012517094375590) (lf 8781532972581023940640) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359103))) (node (node (node (lf 4630683653) (lf 900818886352863243) (lf 4630683653) (lf 4630683653)) (node (lf 12282355879) (lf 8486403088396713525292) (lf 12282355879) (lf 12282355879)) (node (lf 47833655337027) (lf 828755799051681800) (lf 47833655337027) (lf 47833655337027)) (lf 1153054011731607728)) (node (node (lf 1187975) (lf 125353654517846) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 1116992771199778870) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 7305676342096147333132) (lf 7449731147) (lf 7449731147)) (lf 3227913)) (node (node (lf 12147925125) (lf 1116978479696379928) (lf 12147925125) (lf 12147925125)) (node (lf 11437260579116744491030) (lf 1117012567778066504) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14967062734) (lf 855785094336987158) (lf 14967062734) (lf 14967062734)) (lf 3195205)) (node (node (lf 6375596055) (lf 1116991674104348724) (lf 6375596055) (lf 6375596055)) (node (lf 12953575607) (lf 5903588682303826657288) (lf 12953575607) (lf 12953575607)) (node (lf 61030076604459) (lf 999900283352629284) (lf 61030076604459) (lf 61030076604459)) (lf 864774700399067160))) (node (node (node (lf 581639) (lf 100064618528822) (lf 581639) (lf 581639)) (node (lf 828759099600830600) (lf 7379517383576880857140) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1035941177349128326) (lf 936849886690279432) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121147495)) (node (node (lf 3288604689) (lf 128657491320938) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 8855491097756464660534) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7583965257) (lf 8781541968785162420236) (lf 7583965257) (lf 7583965257)) (lf 3277077)) (node (node (lf 18143619768341) (lf 7379562404179991855128) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651826838) (lf 125358956118102) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15772475619) (lf 7453205266386399789082) (lf 15772475619) (lf 15772475619)) (lf 3490135)) (node (node (lf 105563922071704) (lf 1116998271174115392) (lf 105563922071704) (lf 105563922071704)) (node (lf 106115691323553) (lf 7305577260705321746440) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906726117) (lf 7010555475006696325162) (lf 15906726117) (lf 15906726117)) (lf 94568469331979)))) (node (node (node (node (lf 286739) (lf 131951865421936) (lf 286739) (lf 286739)) (node (lf 29140078338053) (lf 131956026343536) (lf 29140078338053) (lf 29140078338053)) (node (lf 13624713411) (lf 6493974564656153624584) (lf 13624713411) (lf 13624713411)) (node (lf 132507192090831) (lf 999903583229689918) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 614411) (lf 1035933476740448320) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 1035926877187522612) (lf 26941055082509) (lf 26941055082509)) (node (lf 936859236700815496) (lf 8781650052977196253192) (lf 936859236700815496) (lf 936859236700815496)) (lf 2105533)) (node (node (lf 10134659219) (lf 1053968765970890854) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 1053962172457893952) (lf 3557187603) (lf 3557187603)) (node (lf 1613973) (lf 7305793440084505690132) (lf 1613973) (lf 1613973)) (lf 3309863)) (node (node (lf 12416393353) (lf 1080983767537811480) (lf 12416393353) (lf 12416393353)) (node (lf 12819341467) (lf 1053967671760863332) (lf 12819341467) (lf 12819341467)) (node (lf 61029808365639) (lf 7305703374689027883040) (lf 61029808365639) (lf 61029808365639)) (lf 3424627))) (node (node (node (lf 1335443) (lf 119858311290924) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 7379508371979579588652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369543875) (lf 8191093033839028895752) (lf 15369543875) (lf 15369543875)) (node (lf 7583965233) (lf 8781587036667273412678) (lf 7583965233) (lf 7583965233))) (node (node (lf 11611119757) (lf 1053952273028038728) (lf 11611119757) (lf 11611119757)) (node (lf 8707709974640019669132) (lf 8412580088802280210486) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13624713357) (lf 8781343810401557757964) (lf 13624713357) (lf 13624713357)) (lf 3252619)) (node (node (lf 10268876947) (lf 136348502573176) (lf 10268876947) (lf 10268876947)) (node (lf 99517816152213) (lf 1116998269160849472) (lf 99517816152213) (lf 99517816152213)) (node (lf 122060489244874) (lf 828752501456273430) (lf 122060489244874) (lf 122060489244874)) (lf 3359031)) (node (node (lf 846764701413228692) (lf 900814493943660588) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953559197) (lf 9150639028225121796196) (lf 12953559197) (lf 12953559197)) (node (lf 8121016421) (lf 6494019616045590200356) (lf 8121016421) (lf 8121016421)) (lf 3473791))) (node (node (node (lf 13221568645) (lf 119858847449099) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298467) (lf 1035922479141011500) (lf 127005875298467) (lf 127005875298467)) (node (lf 98530627489893313900199942) (lf 8191120055436793167880) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 811059)) (node (node (lf 1695883) (lf 136348502523990) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 1053962171786805302) (lf 11745452199) (lf 11745452199)) (node (lf 14027448523) (lf 7010555458514021908492) (lf 14027448523) (lf 14027448523)) (lf 3178765)) (node (node (lf 47830836387863) (lf 6715425574329711493144) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512784544503480342) (lf 9150611991234194735176) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 663585) (lf 936849887629803542) (lf 663585) (lf 663585)) (lf 3260743)) (node (node (lf 4362346527) (lf 1026920781068402742) (lf 4362346527) (lf 4362346527)) (node (lf 105565935550638) (lf 6493884492663606050824) (lf 105565935550638) (lf 105565935550638)) (node (lf 1630361895557480490) (lf 882806693175001126) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 900803497686532120))) (node (node (node (lf 1630343) (lf 1035927978913873974) (lf 1630343) (lf 1630343)) (node (lf 101166882275464) (lf 8855256909476329340980) (lf 101166882275464) (lf 101166882275464)) (node (lf 40136939708425) (lf 7305766411889671651336) (lf 40136939708425) (lf 40136939708425)) (lf 8523800663)) (node (node (lf 10805715085) (lf 136354072682616) (lf 10805715085) (lf 10805715085)) (node (lf 106114751783085) (lf 900825484362317888) (lf 106114751783085) (lf 106114751783085)) (node (lf 16174948553) (lf 828744804740546580) (lf 16174948553) (lf 16174948553)) (lf 3277079)) (node (node (lf 1261025489527685140) (lf 864774699795087384) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 101717107974297) (lf 136354072559702) (lf 101717107974297) (lf 101717107974297)) (node (lf 15772442787) (lf 8191210137324945391642) (lf 15772442787) (lf 15772442787)) (lf 3391845)) (node (node (lf 2885984291) (lf 1026930676673052744) (lf 2885984291) (lf 2885984291)) (node (lf 106115288670369) (lf 5682272789415183171592) (lf 106115288670369) (lf 106115288670369)) (node (lf 1974509) (lf 909828291207708714) (lf 1974509) (lf 1974509)) (lf 100066028249142)))) (node (node (node (node (lf 1106053) (lf 136349911965816) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 1053967667600113764) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161600707) (lf 7305631303900850290696) (lf 14161600707) (lf 14161600707)) (node (lf 131407411994831) (lf 1071964475802632260) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1663115) (lf 1116998270033264704) (lf 1663115) (lf 1663115)) (node (lf 1351106279510409228) (lf 1053962171652587572) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13893198019) (lf 6272568601973985820684) (lf 13893198019) (lf 13893198019)) (lf 1720444884563640414)) (node (node (lf 10403111059) (lf 1117019160754192486) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 8486529200181396406336) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 7453178242589612261398) (lf 52232641372183) (lf 52232641372183)) (lf 3440941)) (node (node (lf 1270031589404983306) (lf 9150611964845915668504) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12013887643) (lf 1053968771272491110) (lf 12013887643) (lf 12013887643)) (node (lf 131407143526567) (lf 891813892027105312) (lf 131407143526567) (lf 131407143526567)) (lf 3408249))) (node (node (node (lf 1089541) (lf 1116987274648551468) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 8412535047308448284716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15369576645) (lf 7010510420318724866056) (lf 15369576645) (lf 15369576645)) (lf 141303419363505)) (node (node (lf 385041) (lf 109960223506504) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 8412616117599299239990) (lf 4228259887) (lf 4228259887)) (node (lf 114362766885004) (lf 828752500785184780) (lf 114362766885004) (lf 114362766885004)) (lf 3326211)) (node (node (lf 86321931657349) (lf 810733705034629144) (lf 86321931657349) (lf 86321931657349)) (node (lf 846777897163571364) (lf 1053952271081717832) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1826911) (lf 828753600967917590) (lf 1826911) (lf 1826911)) (lf 3244351)) (node (node (lf 2214846491) (lf 1116987276057837612) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 9150639029324633423974) (lf 1564735) (lf 1564735)) (node (lf 8121016393) (lf 7674611236765148987428) (lf 8121016393) (lf 8121016393)) (lf 100064618266635))) (node (node (node (lf 11074183301) (lf 1080962874132037643) (lf 11074183301) (lf 11074183301)) (node (lf 11208532105) (lf 1080983768879988780) (lf 11208532105) (lf 11208532105)) (node (lf 113812943986883) (lf 7305703361494888349704) (lf 113812943986883) (lf 113812943986883)) (lf 2023635)) (node (node (lf 927837190414745734) (lf 125358956118023) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 16040452263) (lf 8486529194683838267446) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 891813890684928012) (lf 13893198023) (lf 13893198023)) (lf 3211535)) (node (node (lf 84023517546408279781031942) (lf 8486313005409049673752) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 9150620998433449492552) (lf 135802102669463) (lf 135802102669463)) (node (lf 7181475939) (lf 7305766419586253045782) (lf 7181475939) (lf 7181475939)) (lf 3195211)) (node (node (lf 4362346513) (lf 100066028142646) (lf 4362346513) (lf 4362346513)) (node (lf 175926223028256) (lf 7305541231908302716936) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407411765419) (lf 7305766428382346068006) (lf 131407411765419) (lf 131407411765419)) (lf 1026904286984699928))) (node (node (node (lf 9740205138888510980100) (lf 1080963973643681803) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745468587) (lf 8412580087702768582708) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 7305793433487435923464) (lf 5436416069) (lf 5436416069)) (lf 7986667575)) (node (node (lf 11879456905) (lf 14630764555) (lf 11879456905) (lf 11879456905)) (node (lf 12953460909) (lf 8633977051981774651456) (lf 12953460909) (lf 12953460909)) (node (lf 1080978823360086160) (lf 6125039689778361270292) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3490073)) (node (node (lf 84122774184073) (lf 8633977029991542095896) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639129) (lf 1117018059967332438) (lf 12416639129) (lf 12416639129)) (node (lf 6778560549) (lf 7674584212968361459744) (lf 6778560549) (lf 6778560549)) (lf 3391851)) (node (node (lf 11208532131) (lf 1117002669220626504) (lf 11208532131) (lf 11208532131)) (node (lf 7121298999747529801888) (lf 7010438362724686807048) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1941677) (lf 7674755355251759988778) (lf 1941677) (lf 1941677)) (lf 109961632866376))))) (node (node (node (node (node (lf 155653) (lf 14631010443) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 128653330301014) (lf 12013854883) (lf 12013854883)) (node (lf 9445602263833815416992) (lf 8191029983444245594120) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 69826572574767) (lf 999900284157935664) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13490069641) (lf 100064014286859) (lf 13490069641) (lf 13490069641)) (node (lf 15772016811) (lf 8412616116499787612212) (lf 15772016811) (lf 15772016811)) (node (lf 13490512069) (lf 7453376393276635529224) (lf 13490512069) (lf 13490512069)) (lf 2039929)) (node (node (lf 7674638256168252833928) (lf 1080989263955099748) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030833297) (lf 1026926274868330560) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794259) (lf 8191075026037589147668) (lf 1794259) (lf 1794259)) (lf 3244321)) (node (node (lf 88520954912905) (lf 1026904284635775000) (lf 88520954912905) (lf 88520954912905)) (node (lf 136902151184565) (lf 126452293746774) (lf 136902151184565) (lf 136902151184565)) (node (lf 125909249589412) (lf 7674593220167616217120) (lf 125909249589412) (lf 125909249589412)) (lf 3375473))) (node (node (node (lf 1138823) (lf 819749693805658123) (lf 1138823) (lf 1138823)) (node (lf 12148121765) (lf 1117019161895043174) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 6272631650169745866760) (lf 1613893) (lf 1613893)) (node (lf 1080995317913600174) (lf 1071978769453793374) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 9731940485) (lf 109960491614280) (lf 9731940485) (lf 9731940485)) (node (lf 97318390243469) (lf 8855464075059188760628) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772377291) (lf 6125012663782550487052) (lf 15772377291) (lf 15772377291)) (lf 17249018049)) (node (node (lf 1220629) (lf 1117021359777448042) (lf 1220629) (lf 1220629)) (node (lf 1466515) (lf 8855473088855513284672) (lf 1466515) (lf 1466515)) (node (lf 2040009) (lf 828750302432985110) (lf 2040009) (lf 2040009)) (lf 3244337)) (node (node (lf 981870491076804746) (lf 9150638986443679940632) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 104465551409306) (lf 128657491214442) (lf 104465551409306) (lf 104465551409306)) (node (lf 1108016365720846534) (lf 8191210140623480274976) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 864790088797028363) (lf 1409392645) (lf 1409392645)) (node (lf 11745419427) (lf 8855301941074556616748) (lf 11745419427) (lf 11745419427)) (node (lf 15369543813) (lf 8191102041038283653128) (lf 15369543813) (lf 15369543813)) (lf 1153054011731837104)) (node (node (lf 647215) (lf 14630871126) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 119858981945398) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 7453232280287582666764) (lf 7449747535) (lf 7449747535)) (lf 3383707)) (node (node (lf 12147957909) (lf 1035913686403563544) (lf 12147957909) (lf 12147957909)) (node (lf 1499191) (lf 1035947774485250120) (lf 1499191) (lf 1499191)) (node (lf 1827034) (lf 8781415873493153955862) (lf 1827034) (lf 1827034)) (lf 3440961)) (node (node (lf 4228112411) (lf 1035926880811532340) (lf 4228112411) (lf 4228112411)) (node (lf 69823216672815) (lf 1117021358905032810) (lf 69823216672815) (lf 69823216672815)) (node (lf 1621361844068073544) (lf 8781442902787499622436) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 774702708119928856))) (node (node (node (lf 73735) (lf 864791193073483830) (lf 73735) (lf 73735)) (node (lf 11879620745) (lf 9150620983040286703660) (lf 11879620745) (lf 11879620745)) (node (lf 8486430125394151096454) (lf 882806691161735176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 135255098540210)) (node (node (lf 2214731785) (lf 126458467762187) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605713) (lf 8855473083357955145782) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040845519) (lf 7453340366678639755276) (lf 16040845519) (lf 16040845519)) (lf 3178773)) (node (node (lf 100065759912070) (lf 981884784525885464) (lf 100065759912070) (lf 100065759912070)) (node (lf 9076653869361651925158) (lf 9150666034429723279432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772459235) (lf 7674737329858134196246) (lf 15772459235) (lf 15772459235)) (lf 3342675)) (node (node (lf 106113677861009) (lf 1035933477881299008) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691421873) (lf 6124985639985762959368) (lf 106115691421873) (lf 106115691421873)) (node (lf 1062978719843958954) (lf 8191246172719034187814) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 1116976279532273688)))) (node (node (node (node (lf 155659) (lf 126454307012619) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 125358956576868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5570650179) (lf 7453178234893030866952) (lf 5570650179) (lf 5570650179)) (node (lf 69826438291535) (lf 882809992917844030) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 106507) (lf 119859652853771) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 900818889976905780) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455598217) (lf 7674755336560062316552) (lf 114912455598217) (lf 114912455598217)) (lf 17249018041)) (node (node (lf 5570207763) (lf 1117018059967332363) (lf 5570207763) (lf 5570207763)) (node (lf 8855301943827497320592) (lf 105561572687936) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698569875) (lf 891813891221798932) (lf 14698569875) (lf 14698569875)) (lf 3211559)) (node (node (lf 12416393365) (lf 1026940572009267224) (lf 12416393365) (lf 12416393365)) (node (lf 16711688377) (lf 131949851967574) (lf 16711688377) (lf 16711688377)) (node (lf 7449927751) (lf 7453250305681208459296) (lf 7449927751) (lf 7449927751)) (lf 3539313))) (node (node (node (lf 1204363) (lf 900814488306286603) (lf 1204363) (lf 1204363)) (node (lf 15369412773) (lf 1117024659453182064) (lf 15369412773) (lf 15369412773)) (node (lf 125907571876035) (lf 7231862342004387381256) (lf 125907571876035) (lf 125907571876035)) (node (lf 7584211025) (lf 8781541999571487998020) (lf 7584211025) (lf 7584211025))) (node (node (lf 95118293049477) (lf 1026930675532202056) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 9150666023434607001652) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027415749) (lf 7305604284502109274124) (lf 14027415749) (lf 14027415749)) (lf 3187075)) (node (node (lf 1243006692703223812) (lf 1117024658312331376) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1387137825643986964) (lf 1053947874377547840) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16644636824) (lf 8781370837496880168982) (lf 16644636824) (lf 16644636824)) (lf 3424565)) (node (node (lf 88521223348365) (lf 1116976278928293912) (lf 88521223348365) (lf 88521223348365)) (node (lf 1548445) (lf 8855473108646722584676) (lf 1548445) (lf 1548445)) (node (lf 1108016365720617126) (lf 7674737335355692335136) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3383707))) (node (node (node (lf 9463472261) (lf 900818890849321012) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 9150485875051465343020) (lf 15503581351) (lf 15503581351)) (node (lf 47834058006599) (lf 7010528434717234380808) (lf 47834058006599) (lf 47834058006599)) (lf 1153054011597390000)) (node (node (lf 1433745) (lf 126452897726550) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 100064014549046) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 7453250294686092181516) (lf 6375989319) (lf 6375989319)) (lf 3260681)) (node (node (lf 6641530511650192507012) (lf 85772108546072) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11437512784544503578662) (lf 119860190232648) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 778321) (lf 882806692101259286) (lf 778321) (lf 778321)) (lf 3162439)) (node (node (lf 6375858207) (lf 98966516514868) (lf 6375858207) (lf 6375858207)) (node (lf 12953575599) (lf 6051162634893771505672) (lf 12953575599) (lf 12953575599)) (node (lf 1630363545429098570) (lf 1071957877390688292) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 900803493189844999))) (node (node (node (lf 1122439) (lf 119858981683211) (lf 1122439) (lf 1122439)) (node (lf 101166882275492) (lf 981884786404933684) (lf 101166882275492) (lf 101166882275492)) (node (lf 1646665) (lf 999900281473581064) (lf 1646665) (lf 1646665)) (lf 8121147479)) (node (node (lf 5436088337) (lf 131956026171504) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 9150639002936354357302) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396716465226540187664) (lf 8191264172823892541452) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3162391)) (node (node (lf 13745439023113) (lf 8412580072309605793816) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 126458467762262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504007363) (lf 7453250302382673575962) (lf 15504007363) (lf 15504007363)) (lf 3318163)) (node (node (lf 105563922071696) (lf 105563586281536) (lf 105563922071696) (lf 105563922071696)) (node (lf 141300197744817) (lf 7453151213295266594824) (lf 141300197744817) (lf 141300197744817)) (node (lf 1941739) (lf 7305703380186586021930) (lf 1941739) (lf 1941739)) (lf 98966515908619)))) (node (node (node (node (lf 548883) (lf 131951865233419) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 136354072854648) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 828750301493461000) (lf 14161584323) (lf 14161584323)) (node (lf 132507192090799) (lf 891820490707484740) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1155211) (lf 1053947874981527616) (lf 1155211) (lf 1155211)) (node (lf 1351106279510458404) (lf 1080962874132316212) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1663051) (lf 5903624713299868942348) (lf 1663051) (lf 1663051)) (lf 1941693)) (node (node (lf 10403094675) (lf 1080990363466727526) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 1080983770222166080) (lf 12282405043) (lf 12282405043)) (node (lf 14094467220) (lf 7674737328758622568468) (lf 14094467220) (lf 14094467220)) (lf 3195179)) (node (node (lf 6789122479188201341064) (lf 1117012564556840984) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685041819) (lf 1080989269525135460) (lf 12685041819) (lf 12685041819)) (node (lf 61029808365607) (lf 7674638256163890004000) (lf 61029808365607) (lf 61029808365607)) (lf 3506547))) (node (node (node (lf 1597587) (lf 1026915279751708683) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 981883686356418604) (lf 1368103) (lf 1368103)) (node (lf 1646789) (lf 8781388844198808289288) (lf 1646789) (lf 1646789)) (node (lf 1657386792661942320) (lf 8781650087062056714310) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 6346382602072256233604) (lf 1080973870792310856) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 864791192469504054) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906513093) (lf 6272613637970259607564) (lf 15906513093) (lf 15906513093)) (lf 3260675)) (node (node (lf 99516339626131) (lf 136347898544139) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447589) (lf 119860189904968) (lf 103916265447589) (lf 103916265447589)) (node (lf 122060489244826) (lf 7010501420816051503126) (lf 122060489244826) (lf 122060489244826)) (lf 3408183)) (node (node (lf 846764701413228684) (lf 119858311430188) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685058221) (lf 9150666049822886068324) (lf 12685058221) (lf 12685058221)) (node (lf 6913040457) (lf 828755800930730020) (lf 6913040457) (lf 6913040457)) (lf 3506559))) (node (node (node (lf 10000375941) (lf 119858848161844) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 1026940573351444524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 8781415865796572561416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 679987)) (node (node (lf 1433735) (lf 136348770959446) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 1080983769551077430) (lf 12819226795) (lf 12819226795)) (node (lf 14027448519) (lf 7305703363693911605260) (lf 14027448519) (lf 14027448519)) (lf 3195149)) (node (node (lf 47832447000599) (lf 7084360455804573614104) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 1026930674659786824) (lf 105015777091751) (lf 105015777091751)) (node (lf 193520355377184) (lf 999900282413105174) (lf 193520355377184) (lf 193520355377184)) (lf 3293511)) (node (node (lf 35736342700049) (lf 1035927980323160118) (lf 35736342700049) (lf 35736342700049)) (node (lf 1581121) (lf 828739306377019400) (lf 1581121) (lf 1581121)) (node (lf 131407546245347) (lf 891813892429758502) (lf 131407546245347) (lf 131407546245347)) (lf 83571944112152))) (node (node (node (lf 1122313) (lf 1035927979182309430) (lf 1122313) (lf 1122313)) (node (lf 101166882259080) (lf 9150404814656219037748) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436416071) (lf 7453340364479616499720) (lf 5436416071) (lf 5436416071)) (lf 8523800631)) (node (node (lf 11879456909) (lf 136354072559627) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849709) (lf 981894682815037504) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027399313) (lf 7305586274501646270484) (lf 14027399313) (lf 14027399313)) (lf 3293463)) (node (node (lf 1261021641035644936) (lf 981894680130682904) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953526455) (lf 14630764630) (lf 12953526455) (lf 12953526455)) (node (lf 8634112179769926238370) (lf 6493992592248802672672) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424613)) (node (node (lf 2886000675) (lf 1035937875927810120) (lf 2886000675) (lf 2886000675)) (node (lf 141300197695665) (lf 5903633718300100444168) (lf 141300197695665) (lf 141300197695665)) (node (lf 16175177901) (lf 936849888971980842) (lf 16175177901) (lf 16175177901)) (lf 105563586355264)))) (node (node (node (node (lf 1138821) (lf 10470088830) (lf 1138821) (lf 1138821)) (node (lf 11611185315) (lf 1080989265364385892) (lf 11611185315) (lf 11611185315)) (node (lf 15235342531) (lf 7453205256490795139080) (lf 15235342531) (lf 15235342531)) (node (lf 131407411994799) (lf 936857586492899398) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1155085) (lf 105562176995392) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 1080983769416859700) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698537163) (lf 6493929530858903093260) (lf 14698537163) (lf 14698537163)) (lf 1720444884563640382)) (node (node (lf 12013723795) (lf 126452897923174) (lf 12013723795) (lf 12013723795)) (node (lf 1499315) (lf 8634103152771341254720) (lf 1499315) (lf 1499315)) (node (lf 12618104422856248672326) (lf 8191048005539336503318) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3457325)) (node (node (lf 10537361555) (lf 1026904286380720152) (lf 10537361555) (lf 10537361555)) (node (lf 104466222563498) (lf 1080990369036763238) (lf 104466222563498) (lf 104466222563498)) (node (lf 127008828350631) (lf 909828290536620064) (lf 127008828350631) (lf 127008828350631)) (lf 3424633))) (node (node (node (lf 872488965) (lf 1116987273641295883) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 9150404810258172526636) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495621) (lf 7231871349203642138632) (lf 13490495621) (lf 13490495621)) (lf 132507191877809)) (node (node (lf 647185) (lf 109959619084299) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 8486403093894271664182) (lf 7449485359) (lf 7449485359)) (node (lf 129756332376204) (lf 7010501415318493364236) (lf 129756332376204) (lf 129756332376204)) (lf 3449251)) (node (node (lf 99516339658901) (lf 900805697582202904) (lf 99516339658901) (lf 99516339658901)) (node (lf 846777897163571348) (lf 1080973869248593992) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6376054863) (lf 7305658333195195957270) (lf 6376054863) (lf 6376054863)) (lf 3277119)) (node (node (lf 2214846487) (lf 900818891990171700) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211743) (lf 9150666050922397696102) (lf 35738356211743) (lf 35738356211743)) (node (lf 8121098341) (lf 828759099465662500) (lf 8121098341) (lf 8121098341)) (lf 136348502523915))) (node (node (node (lf 13221666949) (lf 1116991672695062580) (lf 13221666949) (lf 13221666949)) (node (lf 12416589991) (lf 1117012565899018284) (lf 12416589991) (lf 12416589991)) (node (lf 127007083520195) (lf 7453277314084833198088) (lf 127007083520195) (lf 127007083520195)) (lf 2023603)) (node (node (lf 1187857) (lf 125358956404836) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 8634103147273783115830) (lf 16040583343) (lf 16040583343)) (node (lf 14966972619) (lf 909828289194442764) (lf 14966972619) (lf 14966972619)) (lf 3244303)) (node (node (lf 100615582834835) (lf 8855247886883911794712) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642841255) (lf 1035937873914544200) (lf 105015642841255) (lf 105015642841255)) (node (lf 7181492323) (lf 8191210135125922136086) (lf 7181492323) (lf 7181492323)) (lf 3244363)) (node (node (lf 10625612834976808763408) (lf 900825489059938368) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1441187619047604256) (lf 7453115184498247565320) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 129207851638955) (lf 8191210143922015158310) (lf 129207851638955) (lf 129207851638955)) (lf 1026904287253135384))) (node (node (node (lf 9731907717) (lf 1116992772206690358) (lf 9731907717) (lf 9731907717)) (node (lf 129204361732267) (lf 8486367063997741006900) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535120437257) (lf 7453367386077380771848) (lf 44535120437257) (lf 44535120437257)) (lf 16712130791)) (node (node (lf 14026940553) (lf 14630871166) (lf 14026940553) (lf 14026940553)) (node (lf 11879686289) (lf 8855337980866691924032) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 6272613642368306118676) (lf 1728595) (lf 1728595)) (lf 3522841)) (node (node (lf 10268893333) (lf 8855337958876459368472) (lf 10268893333) (lf 10268893333)) (node (lf 16711622839) (lf 125352782102614) (lf 16711622839) (lf 16711622839)) (node (lf 1603336999258325028) (lf 8191093047033168429088) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3441003)) (node (node (lf 11476967587) (lf 109961632792648) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595545776) (lf 7231799291609604079624) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1957999) (lf 8781559999676346351658) (lf 1957999) (lf 1957999)) (lf 109961632350219))))) (node (node (node (node (node (lf 286725) (lf 125354795655268) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 131951865233494) (lf 15235080355) (lf 15235080355)) (node (lf 4765294659) (lf 828747002958528520) (lf 4765294659) (lf 4765294659)) (node (lf 69826438324327) (lf 1071957878195994672) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 13490135177) (lf 900825487650652224) (lf 13490135177) (lf 13490135177)) (node (lf 15771984035) (lf 8486403092794760036404) (lf 15771984035) (lf 15771984035)) (node (lf 14027399367) (lf 7674737322161552801800) (lf 14027399367) (lf 14027399367)) (lf 25233924214)) (node (node (lf 1204243) (lf 1080989262411497483) (lf 1204243) (lf 1204243)) (node (lf 12953460881) (lf 1035933474257289280) (lf 12953460881) (lf 12953460881)) (node (lf 1728707) (lf 8191093040436098662420) (lf 1728707) (lf 1728707)) (lf 3195173)) (node (node (lf 101715631349909) (lf 1035911484024733720) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416622745) (lf 1080992560946430038) (lf 12416622745) (lf 12416622745)) (node (lf 1062975421309026468) (lf 8191102054232423186464) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3408241))) (node (node (node (lf 1204359) (lf 819749699509993516) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 126454307209318) (lf 11611185285) (lf 11611185285)) (node (lf 1459205866317692932) (lf 6493992579054663139336) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1080995317645164718) (lf 7674737351848366751806) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 95118293082253) (lf 119860190306376) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460010125) (lf 1026919679543509044) (lf 103915460010125) (lf 103915460010125)) (node (lf 129207314800843) (lf 6272586616372495335436) (lf 129207314800843) (lf 129207314800843)) (lf 17248952513)) (node (node (lf 29138736029715) (lf 128651317035019) (lf 29138736029715) (lf 29138736029715)) (node (lf 1482805) (lf 9150620994035402981440) (lf 1482805) (lf 1482805)) (node (lf 1646745) (lf 7010483406417541988374) (lf 1646745) (lf 1646745)) (lf 3309873)) (node (node (lf 88521223397525) (lf 1053925884144992280) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581245) (lf 1117024663613931632) (lf 1581245) (lf 1581245)) (node (lf 1108016365720846502) (lf 7305793446681575456800) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3219847))) (node (node (node (lf 2483134469) (lf 900818886352863239) (lf 2483134469) (lf 2483134469)) (node (lf 12282290339) (lf 900814489246040108) (lf 12282290339) (lf 12282290339)) (node (lf 15369543813) (lf 8781397851398063046664) (lf 15369543813) (lf 15369543813)) (lf 1085498367919390896)) (node (node (lf 81605370723245044590002182) (lf 125353386082390) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 1026920777310191670) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 828755799320117260) (lf 5302214727) (lf 5302214727)) (lf 3178761)) (node (node (lf 10537312389) (lf 1053928084913078296) (lf 10537312389) (lf 10537312389)) (node (lf 30239992635415) (lf 1053962172994764872) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967062734) (lf 7231916392896497319958) (lf 14967062734) (lf 14967062734)) (lf 3522881)) (node (node (lf 6375596059) (lf 1053941279321047092) (lf 6375596059) (lf 6375596059)) (node (lf 11732417495893667069982) (lf 1117024657439916144) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1621361844068057160) (lf 855785095276511268) (lf 1621361844068057160) (lf 1621361844068057160)) (lf 810731504870522904))) (node (node (node (lf 188423) (lf 864791188308672523) (lf 188423) (lf 188423)) (node (lf 12416491657) (lf 9150666019036560490540) (lf 12416491657) (lf 12416491657)) (node (lf 1035937878814244998) (lf 891813890416492552) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2023543)) (node (node (lf 3288473609) (lf 126458468065382) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 9150620988537844842550) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465225) (lf 7305793435686459179020) (lf 5436465225) (lf 5436465225)) (lf 3195157)) (node (node (lf 100065692762246) (lf 8412535036313332006936) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653869361651925142) (lf 1080973870188331080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15369789635) (lf 8191246163922941165590) (lf 15369789635) (lf 15369789635)) (lf 3359063)) (node (node (lf 864779649611399312) (lf 1053947876390813760) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 106115691389089) (lf 828743704423596040) (lf 106115691389089) (lf 106115691389089)) (node (lf 1071985919098699946) (lf 8781559997477323096102) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1116976279800709144)))) (node (node (node (node (lf 286731) (lf 128653330538602) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 126458468204646) (lf 1351717) (lf 1351717)) (node (lf 6644392003) (lf 8191047997842755108872) (lf 6644392003) (lf 6644392003)) (node (lf 69826438291503) (lf 891817192172601406) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 221195) (lf 1026926274868150283) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 119858847727668) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490495625) (lf 8191264170624869285896) (lf 13490495625) (lf 13490495625)) (lf 140754200477880)) (node (node (lf 1812127763) (lf 1117018061242564708) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 1026940574693621824) (lf 1466419) (lf 1466419)) (node (lf 1728709) (lf 936849887495585812) (lf 1728709) (lf 1728709)) (lf 3227943)) (node (node (lf 10805780617) (lf 1035947771264024600) (lf 10805780617) (lf 10805780617)) (node (lf 16711622809) (lf 136347898544214) (lf 16711622809) (lf 16711622809)) (node (lf 7449927719) (lf 8781415878990712094752) (lf 7449927719) (lf 7449927719)) (lf 3359091))) (node (node (node (lf 1335435) (lf 94567328825388) (lf 1335435) (lf 1335435)) (node (lf 15369281669) (lf 131951865348208) (lf 15369281669) (lf 15369281669)) (node (lf 1614019) (lf 7305649318299359805448) (lf 1614019) (lf 1614019)) (node (lf 7584210993) (lf 8781560015069509140550) (lf 7584210993) (lf 7584210993))) (node (node (lf 10537246853) (lf 1035937874518523976) (lf 10537246853) (lf 10537246853)) (node (lf 8707655931444491223180) (lf 1080962875072053300) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15906513099) (lf 7453178237092054122508) (lf 15906513099) (lf 15906513099)) (lf 3195139)) (node (node (lf 1243022085866012676) (lf 131950456062064) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 169328347742228) (lf 9150666030031676768320) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245001371) (lf 6272631657866327261206) (lf 122610245001371) (lf 122610245001371)) (lf 3473717)) (node (node (lf 103914654638221) (lf 819749700650844204) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559221) (lf 9150621013826612281444) (lf 12953559221) (lf 12953559221)) (node (lf 9076870067985174806694) (lf 8191246169420499304480) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408255))) (node (node (node (lf 10000343173) (lf 98965106901044) (lf 10000343173) (lf 10000343173)) (node (lf 15503646887) (lf 900814491930394668) (lf 15503646887) (lf 15503646887)) (node (lf 56630687899719) (lf 7305676339897124077576) (lf 56630687899719) (lf 56630687899719)) (lf 974947)) (node (node (lf 1695889) (lf 126453166162006) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 1026940574022533174) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 7674611223571009454092) (lf 7449731143) (lf 7449731143)) (lf 3293449)) (node (node (lf 1237015) (lf 7379472332187444281368) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578646) (lf 8486529204579442917448) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778273) (lf 891813891356016662) (lf 778273) (lf 778273)) (lf 3211591)) (node (node (lf 1318945) (lf 900819991501799478) (lf 1318945) (lf 1318945)) (node (lf 106115691372719) (lf 6124949611188743929864) (lf 106115691372719) (lf 106115691372719)) (node (lf 1630363545429098538) (lf 8781442903887011250214) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 900803497418096664))) (node (node (node (lf 1237127) (lf 1026920777309929483) (lf 1237127) (lf 1237127)) (node (lf 96768164659336) (lf 8412535051706494795828) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535120453701) (lf 1071957875511640072) (lf 44535120453701) (lf 44535120453701)) (lf 8121147447)) (node (node (lf 5436219409) (lf 131956025982987) (lf 5436219409) (lf 5436219409)) (node (lf 11216124835161333678096) (lf 9150666024534118629430) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14027448521) (lf 8781559983183671934988) (lf 14027448521) (lf 14027448521)) (lf 3211543)) (node (node (lf 18143619768329) (lf 8486367048604578218008) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719541) (lf 128657491050582) (lf 106115288719541) (lf 106115288719541)) (node (lf 15504007331) (lf 7453277323980437848090) (lf 15504007331) (lf 15504007331)) (lf 3490145)) (node (node (lf 105563922038928) (lf 109961632464968) (lf 105563922038928) (lf 105563922038928)) (node (lf 141300197744801) (lf 7674512142180183867400) (lf 141300197744801) (lf 141300197744801)) (node (lf 15906726061) (lf 8781442906086034505770) (lf 15906726061) (lf 15906726061)) (lf 98966516621364)))) (node (node (node (node (lf 548899) (lf 136349911933048) (lf 548899) (lf 548899)) (node (lf 55528894275589) (lf 14631010430) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235326147) (lf 7010483398720960593928) (lf 15235326147) (lf 15235326147)) (node (lf 132507192058063) (lf 936856486981271620) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1269899) (lf 1080969472745799744) (lf 1269899) (lf 1269899)) (node (lf 1351106279510458380) (lf 1026940573888315444) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1486230763019452426) (lf 5682272791614206427148) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 17181802684)) (node (node (lf 12013707411) (lf 1080990363735162982) (lf 12013707411) (lf 12013707411)) (node (lf 1482931) (lf 1117012567241195584) (lf 1482931) (lf 1482931)) (node (lf 52232641470487) (lf 8191246162823429537812) (lf 52232641470487) (lf 52232641470487)) (lf 3375405)) (node (node (lf 1270031589404983306) (lf 119856969007128) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12684976283) (lf 1117018066544164964) (lf 12684976283) (lf 12684976283)) (node (lf 61029808136231) (lf 855785095008075808) (lf 61029808136231) (lf 61029808136231)) (lf 3252619))) (node (node (node (lf 1597603) (lf 1053936877918584843) (lf 1597603) (lf 1597603)) (node (lf 30239724199971) (lf 7379517379178834346028) (lf 30239724199971) (lf 30239724199971)) (node (lf 15369576645) (lf 6272640657369000624136) (lf 15369576645) (lf 15369576645)) (lf 132507192107217)) (node (node (lf 139275) (lf 1117002667811340360) (lf 139275) (lf 139275)) (node (lf 3288719403) (lf 900819986804178998) (lf 3288719403) (lf 3288719403)) (node (lf 14027366541) (lf 7305631306099873546252) (lf 14027366541) (lf 14027366541)) (lf 3293443)) (node (node (lf 10537312403) (lf 136348771008632) (lf 10537312403) (lf 10537312403)) (node (lf 103916265447573) (lf 1026930672914841672) (lf 103916265447573) (lf 103916265447573)) (node (lf 122060489179290) (lf 8191093041535610290198) (lf 122060489179290) (lf 122060489179290)) (lf 3424567)) (node (node (lf 846763051944411276) (lf 1026915283510263852) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 1080989263351119972) (lf 12685058205) (lf 12685058205)) (node (lf 8121098343) (lf 7010528450110397169700) (lf 8121098343) (lf 8121098343)) (lf 3539327))) (node (node (node (lf 11074117765) (lf 1026919680147488820) (lf 11074117765) (lf 11074117765)) (node (lf 11879637157) (lf 1035947772606201900) (lf 11879637157) (lf 11879637157)) (node (lf 98531217821735768226848774) (lf 828759097586614280) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1666396739890462770)) (node (node (lf 1695879) (lf 9060728918) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 1117012566570106934) (lf 16040452267) (lf 16040452267)) (node (lf 14966989007) (lf 8781442889593360089100) (lf 14966989007) (lf 14966989007)) (lf 3244301)) (node (node (lf 84022336846697872777953286) (lf 7379508360984463310872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505339063) (lf 8634112164368642523208) (lf 135802505339063) (lf 135802505339063)) (node (lf 1859683) (lf 1071957876451164182) (lf 1859683) (lf 1859683)) (lf 3342663)) (node (node (lf 2214797329) (lf 1080963976596946998) (lf 2214797329) (lf 2214797329)) (node (lf 35738356162593) (lf 7010393326728413020168) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307900137643) (lf 999900283486847014) (lf 130307900137643) (lf 130307900137643)) (lf 119856969080856))) (node (node (node (lf 9739988966106397196292) (lf 1053942375476805643) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 7379562419573154644020) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 8191210127429340741640) (lf 44535120453641) (lf 44535120453641)) (lf 7986798679)) (node (node (lf 14026940557) (lf 136354072715384) (lf 14026940557) (lf 14026940557)) (node (lf 12953460911) (lf 8412616123096857378880) (lf 12953460911) (lf 12953460911)) (node (lf 16174948497) (lf 7453160227091591118868) (lf 16174948497) (lf 16174948497)) (lf 3408153)) (node (node (lf 1261025489527685128) (lf 8412616101106624823320) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 106115288719513) (lf 1035953265466703958) (lf 106115288719513) (lf 106115288719513)) (node (lf 1876069) (lf 828752502127362080) (lf 1876069) (lf 1876069)) (lf 3309929)) (node (node (lf 3422871587) (lf 1053952274437324872) (lf 3422871587) (lf 3422871587)) (node (lf 141300197695649) (lf 6124994647185017716744) (lf 141300197695649) (lf 141300197695649)) (node (lf 1941733) (lf 999900283755282474) (lf 1941733) (lf 1941733)) (lf 105563585773579)))) (node (node (node (node (lf 1204357) (lf 10470014987) (lf 1204357) (lf 1204357)) (node (lf 12148056227) (lf 1117018062383415396) (lf 12148056227) (lf 12148056227)) (node (lf 14161633475) (lf 7674566185375712411656) (lf 14161633475) (lf 14161633475)) (node (lf 1080995317913796814) (lf 999907981276201030) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 9887652990688889487364) (lf 109956934729735) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292621) (lf 1117012566435889204) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772278987) (lf 828744804203675660) (lf 15772278987) (lf 15772278987)) (lf 1720444884563509310)) (node (node (lf 14161207443) (lf 126453166358630) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 8855464081656258527296) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856248672278) (lf 6051252714582900473878) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3522861)) (node (node (lf 120407060603027) (lf 8855473066865280729112) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466222563482) (lf 1117019166055792742) (lf 104466222563482) (lf 104466222563482)) (node (lf 135805726941383) (lf 936849888300892192) (lf 135805726941383) (lf 135805726941383)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 1116987274916986924) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 7379562415175108132908) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907571875973) (lf 7305658325498614562824) (lf 125907571875973) (lf 125907571875973)) (lf 132507057660081)) (node (node (lf 253963) (lf 109960491941960) (lf 253963) (lf 253963)) (node (lf 3154468903) (lf 8855337975369133785142) (lf 3154468903) (lf 3154468903)) (node (lf 129755929673868) (lf 7305649320498383061004) (lf 129755929673868) (lf 129755929673868)) (lf 3482023)) (node (node (lf 10537345173) (lf 85772108218392) (lf 10537345173) (lf 10537345173)) (node (lf 828761849185206420) (lf 1117002666804428872) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8523604055) (lf 8191102048734865047574) (lf 8523604055) (lf 8523604055)) (lf 3350935)) (node (node (lf 4228128799) (lf 98966516187188) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956087) (lf 1080990362862747750) (lf 69823350956087) (lf 69823350956087)) (node (lf 7584129097) (lf 7010555471708161441828) (lf 7584129097) (lf 7584129097)) (lf 9060728843))) (node (node (node (lf 13221798021) (lf 1116991671687872523) (lf 13221798021) (lf 13221798021)) (node (lf 11879637129) (lf 119858311184428) (lf 11879637129) (lf 11879637129)) (node (lf 127007486189767) (lf 7674638242969750470664) (lf 127007486189767) (lf 127007486189767)) (lf 1859795)) (node (node (lf 1140957193) (lf 125358956118027) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 8855464076158700388406) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 936849886958714892) (lf 16040714443) (lf 16040714443)) (lf 3260687)) (node (node (lf 819738705199775878) (lf 9150395792063801491480) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642841239) (lf 8855491107652069310536) (lf 105015642841239) (lf 105015642841239)) (node (lf 7181459523) (lf 7305793441184017317910) (lf 7181459523) (lf 7181459523)) (lf 3260747)) (node (node (lf 88521223381137) (lf 105563585953856) (lf 88521223381137) (lf 88521223381137)) (node (lf 1441187619047604256) (lf 7674476113383164837896) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1071986469458690250) (lf 7305793449980110340134) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 1035911486239457304))) (node (node (node (lf 10268778629) (lf 1116992771199516683) (lf 10268778629) (lf 10268778629)) (node (lf 11611234467) (lf 8855301945472603127860) (lf 11611234467) (lf 11611234467)) (node (lf 4899512329) (lf 7674728314962298044424) (lf 4899512329) (lf 4899512329)) (lf 16712130743)) (node (node (lf 11879587985) (lf 1035953267681312868) (lf 11879587985) (lf 11879587985)) (node (lf 16174686381) (lf 9150485886046581620800) (lf 16174686381) (lf 16174686381)) (node (lf 5839151171) (lf 828750302298767380) (lf 5839151171) (lf 5839151171)) (lf 3162395)) (node (node (lf 10805780631) (lf 9150485864056349065240) (lf 10805780631) (lf 10805780631)) (node (lf 136901614297241) (lf 1053968763756265558) (lf 136901614297241) (lf 136901614297241)) (node (lf 125909316706469) (lf 8781388857392947822624) (lf 125909316706469) (lf 125909316706469)) (lf 3457387)) (node (node (lf 12013838499) (lf 14631010390) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595545760) (lf 7305586267904576503816) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129856929895) (lf 891813893100847152) (lf 62129856929895) (lf 62129856929895)) (lf 10470088790))))))
set_option maxRecDepth 524288 in
private def p27360 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e60328078847701a411d419b811e066a22ac06b08a9027e046809e88a701ac229445980d6116222bc06b08ad06660478198847f01a411f424180d209020adc06702b50566033815882af019c0ab44978126125a050c08d0141028e04680a28933024c24c46fb8f3e1bea3b4c79f0ed11cde3cf87368df31e7c37c47718f3e1dd238cc7a90e311ac63cb86b08e131e5c38446e98f2e1ba23acc7a51dfd1aae3d286aa8e931e943ac47478e921d1a398c7490e611c7e3a4871e8dfb1d2437e476f8ee21dba3b5c7710ed51db63c5877e8d771eb435d473f8f5a1de2281c73f0a051d8e39f87628ecb1db43bb46af8f4e1aba3a5c7a70e951c1e3d387068caf1e5432b46bb8f1e195a281c7650a05006635d80188d6b1ad400c46b18d620062357c6af00311aae3558018837706ec0854e8d87523a3273fc0991cfd0b4e04c82d294c317dc5304e7580b639d212ac07104a90a2604c828888cb01cc232416580de05920b3c06f02cd02260368088816b025405a416380de058a720c0971c81069604b81a488cf01cc233446980e611a2732c4191cc939760298e5c9c6f01c471b41978bee1a5a0afc06f02f2057a085c08f0216065a78fc57100711b9e36487a70dce04b238ec2990e5e1e2c38e4f1d876a3c6e2fd82ac9e3317ec25c4eeb838a01a41a48eea88d701cc235440387560e821fdc4030d260fea758c53f14a11c4e27984b88dff1e9437f42439d62090a35bc0190d6e1c4a78bc10902d6055a729c0531ca53c5616b86289e272b4456a85b1159d08f6034823c8dbf061428a40c78dbe031a3a8c0e10ea13c460818f0f89ae036a3c1c2f701b51d8617c80da8dd71e0c37546d9818e1d8436c47118e221b1a786c37b06c93b0e76180c69e171d3c3adc7a70eb53c2603280c70db21e94363807b000e3bf2182c30501b53c1e07f81e89d8b031c76281588957026c2554f05838a023c7824ebd86923af2782c10f06923b5a359c0e7099a164435946e38dc6031a781c0c70db21e94363807a9e0301940b781588ec31e943b084ec8d6711e403286b29dff1b640634efd9d6208f23c8c7a90f22195a77dc05b067206340a64ef780ca3bda77cc6cb0e493bde02080769d9b05bc07282b91d7b0194766876d0e2608ec00980071d793b3603286cf0dea3b32761cec304811cf63c1873c9deb0b443144ef381b213ea0b0c06f02c13bc60fe82b08eaf1cfc3ab46db8db6031a777c2d10c853bb677483e09dd7043c0ab4279812209e2768c51309250a9604a80f5054a3b42774c79d0e891ade3b686b68f3b1e7c3ce46e18dc2031a773c76b0ee21ed2772c16b06553b861078ee09d533aa41944ee38ce614fc34f4ee186523b7e39887490f4638fa76ec3290e621d243d186869db710140d6c0f303593b6626c80da8d7303c435c470f8f2e1c3a365c7970d953b5e03380c71d8a056a0c2c04f03091b563d386d48e431c841764ed180ae02d238ac7a70e293b0e761870e9d7f01a476847518376031c05086d90f4a1b4a385c0e305260bb235cc095009a02d2356c70b0e261ab435c86c70eaa3afa36ec6dd018d1ace06386d90dba1ab435986c70ea23afe75f807a9dab1e5c3a84ed38e261db43aa4ed183ea08f2767c40b0a361162766c077000a055a765c09f05d61c8e36a87a70e453b2604d8ec789a6036a760cec1018d1bc63cb86f09d8b1bc4761c7970db93b0636f8e6902ad1c9e35c87269d7f002422a4e71886216020d6c095035a39c2376c7a50dd91c0e3c187029d733ae4385474d8f4a1c2a380c7a70e011c463d2874c82bf044c0af46f38de61e0c3884ebd82ae01dc75dc6ed1d731e943634eb78f4e1b9a731c09b1cc53ad635c87129d671ebc3bdc7a90ef53ac638980c70d721b82390c0c70e421e9436c4e7180aa02d23c4c37d0d1d1afe35f87888e7311042c046c3845a39c2103c6c30e71081610282070cc91eae3348ead0d8b1b143d54eaf81521302756c6690d3d3aae343832b1d531e6c395c7a90e551af63ce86bd0e8a0f623b3c7670d8b1b143cc86869d4f0b7c1ec4ea58cee113c28e4ea3862a0cf2750c12506553a7e351868e9d3b19a43434e9b83fe00e274cc6750d3d3a5e0ec83da9d2b1d04399c7ad0e653a4e06c83d28e5b1cb41ed86bd0e893a463d587ad0e513a3e188832a9d1b0c5c0a2833c8f2705541a746fb8f26195a360c6c10df53a2e35e8737069d3a263d687669d0f0e7c1d0832305113a1674086649d071e7c3964e81806600d42ba4e7f84160b5c1444e7d8cf6055428f42d385a60a2273dc5ed094a12e273cc675077e0d3273bc39f074602640fe82d5051139d61998117029939ce04d84db083212aa738c381075e0cea737c113029939b61d583a29cd7033c0f4446380e6118a0c2c06d01f206140444e698f061bca733c3a9062e0cea100c0d301ae00e20ffc1ff04021992732c07309b6118a731c4dd095529862f985fb14c13986321864d05a2397e27280da9cbb03e4036818f091e022272dc4d709f5396607f830c9caf135c2a34e5589aa01cc241841108c9394e03680fd091a0222728c3b90d2d393e1d986968ee71ea43b94e4d8bf61a5a725c05d0371392634e8e478f3239163d687aa9c8719b43434e418242069271fc66f0d0d38f62838509007138ee3438e398ca20ca271bc20305a6095214ac2e70529) (q (ReplayFast.packedGroup 6 0x163c71a47c98a521f22834c0731c3d1f2606b906920f21f24819865b0f9715243eb8f9b0f811f263e487e901ae03543e583d3077e1524709507980e201bc33f9077863a0da2834c7e90d1641a283ac3bf1d3241ce1ec90718e8e1eda834c07100da0e24820837d0f8e1f2c3e48311077e19d434f87af0f6e1cac3a3832920d20f62837c01b005217dc2fd82329fbf0ee47ef506d875a06840d9506b8e560caa834c20f05be09ba833c7cf03b2221a832c3a90d2d418e1eb834910c9418618e836ca0bf01cc037806d1a9e319c0b78d9aa0bb01c4037831506d13a9603980710d9b158c2d546578cee195c75240098d9a1d4c23b8453001201e282dc2b90f291ab6356823ca0b3197c331820ca0af0eac1cf404d809a03c4044505589c61192829c0cf02fe07ba828c0cf019a18a2827cfbd0169413607981a90169192e210866482f305e40b046478c8e1a44325415b8392056a825c513098141260b0836c9fc30e9c7f0504780de058401680daa08b0e9c34b504386e63faa820c38d206540fe25284bea07b158c2c0503b863604e41a050398bfe15742e6443f877217ec05982b0885b10b421f8038a06f0efc1ed4f318136026479850358cfa40ce352868e9e9f3d3c03d50319d12147a817c0d301a2026c04c86590cfa179a816d02111ed40ae04d80970a6d40a633e868e85370b7c14d50278be21a5a80dc095012e406a2f3c5e50bce17a4313502584520aaa80fc3b1012a0264181901ea047025404b81b69dbf3b7c1954cd385220a346694cbd997a0a3c6df47938cf61e4a810c09b012e3d6280fc5f505613dbe01e84c71edd3a2e74587b0a03b13ec25e501b876607840da4fdd812a025c0da4167805a059a105c3b11fb90826104820b0cc940663498323202f199410583a28d5701a40f886aa821f043c76244c9812613243ac501581c603ac5e550138ce21a72808c4e308d1403e1ed8e3b8e861d14395879d1c7540360288088a01717cc3224f898b8216f45ac4b518b6e16ec2d98b509ed3156c2be46519f1238fa1a9cf6908a50d2e1a5865106a5402606683d2a00f0b3c1e9419b8386066a391c0470e451ba637486d6a00b3b0c36b50038bee1602800c09905aa036a7ffc5ed0bc13b160338ec49ffb017c01c427983e60a4413c4ffb81f2063c0444ff98ada3fde34086649feb033c06686249fe70c041d885fb1fe302ac15847238526027c39182ec9fdf046c0b34fed89c211a27e1c4db1f853fae18a83b706793fa62e78fe787763f9613b839c9fc73a0c3a24fe187960c741ce4fdf816606e27eec2fb08093f6e1c4833c9fb304f419e4fd7844a0cea1c1c14507060cf27eac6a50d2d3f4e300869c91cb0eec771480d901a23947e8c1a11f9f14147e6c5351f9714e426e85489f930b541e94fc78d463cd27e2c5e90d2d3f0e20c84649f831a8c34b4fbf8be219327dec3ad0d2d3eee0d085389f730c5c1d14fb78a0a14527dac38306853ece05981a1036d3ec622085149f5f1a9c18486449f5b0c441df834e9f570c5419f4fa9875e0cf27d3c1a11f4b129429c4fa38882161a7d0c2811cd9174630085d09f3f15942ef4f9d894a14ca7cdc1a10a693e6634a86930c853e5e353830908093e563cd86869f271a9c34b4f8d9f1a0caa7c8c1470a293e3e2b4856700713e363288686860b141429942f585ea0c127c5c6871f133ba41ed4f8782920d027c2c2e7052d3e0e2fd8f8187561a5a38fc71f05313dfe1dd83da9efb0a042f04f7b85020e727bcc1fd05113dde04980911ae53dd63ce877c9ee70bec1fe4f718f3a1a1a6b9c55b0ba5347603487551daa3ad436e800f0479132e04984cb0eb13466208848508c507160e281c31ee107160e28d19039635ca0e2c1c9038a073468e4f71838e07146ae4f6f881611e4388c4550e2201ea787c1011e1d3db602180e708fe01ea7b5c56b0bbd3da638880789ecf17ec25f4f658ad618927b1c66503fe00e42b382329ec307241a481569ebf10447934f2b8bd63caa7aec6b704793d6e05981b49e3f15cc78f45998b32167c3324f598a0a14e27abc5750cc93d56167830c9ea7107420d86649ea310d425c4f4f9d7208f2775c3491dd61bcc11d4f4d832207ba7a5c4d508c90fb61f283ed0d2d3b4e769823e9e930c5419d4f47891202227a2c4111e450fc61f886969e870b44186863b8be618ec34b4f418bda179279fc5650b013cde1e983ad1e6d3cf6320863f0d2d066e087819a9e770d141e94f3987a63cde18e83a29e6b17cc34b4f338c4e1894798c56b0bc93cbe30980da9e5b1394767436186c20d7c3324e5f85ba397a795c5650bc93b4e76984569e5317a42f24f2789c2118a792c59119d13c8e26a84629e430ca4395874307b13c5e29c854a9e0b146c0ad4f01806608ca09ac135043e00e277fc12d0dd61ad277ec1ff04653b3e16e8626855f044c0b142ab855e1a541554ecd89e61932765c5ed0d2d1dae019811d067a08ca32bc76b0cad3b0e36580768dcf00fc37380768f5b17bc15846e98dd204b23d4c10103d11e9e3a383da882f105c20a86648f4b0b741e9479f8e661ca21b5c6d701410d8e1b1865d06d51e5e0468eca8f2b01a477e478f80d23b0a359c2b90d651ab603586ac8f170b14782477f89923b3a3bcc1bd1e2d1dde0de8f008eeb06f4766407b80ca01ea03bc06500ed) (ReplayFast.packedGroup 6 0x1140258bdb096e31ea204c6d500da01cc0378bff021201c461f806307ee2f6c25b8c7b09621ad46428c4f08121e2a35ac0cb003602d4145807100e601b461f829f18b60ae407582ec82573adc36a806d00e601bc5ff8c1b02d604240388c3f024a0354031801b00523f7c2738bdb096e12c463d8c8500961024095878b01261ad41938c4f03e20a246178f3f04651e2e04881f50d5d139e02283f781c202820e4c07300da01bc5ff810908da06447a6908707ee07248468c8683933d34036807300de2ffc1f38c73039201c461f83f318b60ae41a48bed01de139c76b878b011a302c0d48bdaa16b098c856c56317df17cc2c14bed8322032c0f44be9808a1f5e07086e887eb11b43eb908501ae032c27d806d00e607e463383f50322306c0388c3f024a2fa41bd838b17da2fbc645858f1232438483fc44120c7160482dc65f0a292fbe036807303f2319c1fa806f17fe064460d87d701ae032c23684fb06f60e2c0388c3f0c7a316c3d2906318e52fb606b80d500e601c403685a90c7a15241e98c5b191231cc29f83d711392fa61c783f48faf01b40398c8703f2319c1fa81911836154485a43f580da01cc23680cb0a5a1f241fa8c870aa241fc60d43f580e601b429687c90a7601bc5ff812501ae032c27d90851f26306c0b587d70a0a14cc19bc4ad0a2907e623680d7019601cc03681f907ea2fb486e84fb210a42b45f48beb00da01cc8728c1b031a01c461f833717de18e4645858f00e601c42d486450fbe1a9c8734337831a190419b4be988da421406b80cb09f601c4037806d099a11c45f48c3d17fa063487281cb0a36306482d8c590c7a43ac874505b8b220ae40758d1d08b2004400b905aa15b2fb41fa807300da42b286ec3f517da432e039806d1a2a31ec23d8c86a15b436c6334d1588ea4372689c47117f92fb623f8bec97df009c00d818d21592fb623c83f500e62fb42408e2a97db01cc1fa84791c2a344c0c6806f1abe11b406b80cb09f642145f6816f1f26369a5f6c18d004e006c5f687e50d1a0e247de814c97db16ec2e185c10fbe1f8c3ed8be58be240f21fac51307e912d623c8be287eb34540fc84b508f22f921f8c3f507e12f9603684cd00e201bc0318bef17c62f942568bed08161644785877ea1571d6c24b4d1588ea12d6039806d096a144c68a848117d5423e0f8823a896b07e429d90cb0a2612b425a850f0a6612dc847844111ba1704479508f80e601bc67a806d17d61a3429486972156421c84790f382de3402865c06d00e6144c8658be6a1e33a3c4354279857e09e2877c2bf1d7d3af60e48ebc866f0cdc34b50ed83420c741cf50b19b3e11dc6cd41f9a16207e286dc47118c9433e3cd872b1d1d423e0d887c083f3433c23c908e83ef07e40fb86baa11f01b48478bf08ea71d4c76a8e690dba00340ac50c78b22438448c50b18f92431c236807300da42c486d8c66a1cf07644484337804e006c19b50b1a1ce42c2875c5fd00e601c42c685a90fbe07647d78890a1d311c464150e7831a01b486384710a263192872c1871f25438e2b18582a1c316ec2e088fea1bf01b413750dd88e231fa3a8c08f0ea1434e26586c6a18f434c863846d0f92436e0c6852ca1b318e434b50d78d4e41127c9cf4d210e3e4a86ad0871f2607ba869c479219d4346395832ea19f035c03985491a2d16b62e087da8b5316b432c85a89e9b032c7a650cd8322421a863c073218e432e23c8d0ca19335340b78d98a18f01cc28990c588fe11e470a50c388e6385a860cf3d04e542fe2408c66a17b01cc0378d29217705b468050b98cd21a6a85bc4a50bbd42d60368073211e3222859c52f0a8d42c623687c90a5942be2fd80b309813c2e7858496a15b1a5c19bc337075a0532087c1c3021d42ae0138fbd03490f8e06a83e307a542a641d885d042a242a853c3491d81429635385f320894286065816903de33fa374c6e90141420684c8c66a0d301cc036847518cd1f263e4908120d242840aa852510d20df483c50a1a1024292834d08120d2032c3e4816903de428406b806f0a9234aa388c017000e1c42852c5251141428e2a48c20a14314948335081a102425606b85492129427e039806f00da11d45ff509180e601b423a8c1aa0d30e3484885290a4a41a43e7509d87620c0c2024cff80de01b467f509b862e0cf284cc47708fa3852848d0970a4a424284bc67f06f240ca848d091071a41a284ac07300da11d42408c88a0d34204847847520d1424e23b8e1ea12321a4848806f071a423c6aa509182aa2282790c3111e41423e06b85489ecb16ac7b285aca103035c2a4908099ff33cc67f8be700de01b4845c16b17f133fe0378cf300da3052679ccff02de05c46794cff99fe05b4692508382da354a840c7c902d2032c841907f0f921494841908b0d1a01b48408c91211b421434b508b82d201cc03680270036421c8408c89184241f428983371902053423883b320cd42060b4908b071a4202845c07302de36bc23c88a102aa0df443450838a4a1f240b480d7019601bc71184fb210a1a8c34b908721063554844c16f1b41421e06581ef076607a2842c0d7019617cc27d508380da31b2840c07300de359c695847920cd41f6037806d180a41f4610507f871a07ba83ec16b17e141ee6368d5502da34426f4ce351bca16346f44e358b22))) (q (q (ReplayFast.packedGroup 6 0x7e626e90b2839717b42b884a30bbd070e0fd8254825b187c06c862082570a0415640bb853e01de02c80b4809701bc036804b038601dc23680bb08f22fd41fa812c817701dc23c81f9009601bc036812b039e02ec03b812508da035c06581b90812300c84284fb00da01bc0388bf700e61a5c31c85a90b22202a095c06d009601bc03b812b025b427c601412b80da01bc25b8d12817701dc23881c3219a01bc036804b00ee07e423c8bf517fa02ec60184b7095a2f246008045098e102c1fb86d30e92125a05dd09f00970a9c0fc8077038602ec025816b08da01b468a83f506d5012e025807708da04ac29640bb8096070c03b81f9025a02ec236816d0a5a1a34038806d0f92146c22088c70b7e23442f98f9306fa1a5c608886b07c60d2460b40bb809601dc05d812b82561f22096c04b08da14b42a787c88177012c3f2804b088216b2050c6c50d35012e03b81f903860a9c025839308ea06440b4810900da018c22085290142072c1f48c8d183e024c205812d017603ac62f82631862164402481f11eb904b62058093021201b411b8c5f04c630c402486ab0dca04b211bc1bd0816131c0498063046d0fa60b48191088214a405081cb021201b403184b717ba2f2c04984c708160fa40de8bd301d608de15c90ab0899072e038806d188612dc5e740a1821201c4036804501421f5c60840a1813a11b406b80cb00da018c11b8c1f09f6112c2648c13202a02840e590a2899301cc038863d0b52431a225c2b9058e304c31e8c228143018c022808d021202842264237808a023408481bd01c208dc1fb43e980da01c425b8bcf00e6132431e8f3d0b2216a41d6880a8727012c25682a7038606440b481f9021201dc038806d00c612cc1f483930996310c60f81bd01c2139c11bc6d70daa1bc42268159018a112c11b44cb854e070c0c8840921210e4e153807700da0e4a1f4c06d011a0e4e23a8bde80970a9c0e1819102d207e4084807700e201b403184cb0c7e195c0258393037a12c42388c3d18b22f6415c80eb09ce1b54226404b80ee0a9c31f86570996070c0c8816903f20424038806d00c6012c1f484c708e230f460c8c5918e20ae40de80eb214d0fa603686e6809701dc153863f0cae132c0e1819102d207e4084807100da018c1f48c1d188231f462e81bd080e012c07582b9089a1c043c58c510732066c60643e987d21ba434986950196006c1d5904e8dd31a5425f43e980ee070c153863f0cae132c0c884c708da421406a807100da11c461e8c1918b21a5c2c881bd01d60ae41f48f3b0f1d195e32b809300da12c4373c47118f9195e046806d08e22f62226c6ef089a1b6a31fc2a721951136226815889970a9c0e180772196132431e807100e616a431f838f05fe098c1c3858900da11c487090a91859132623680d7019613ea24cc0d501960e2c186439380da0dae2388c18838707e409281c319fe05a4036807708da01bc1b58bf908ee0e4c841436b80da070c0fc816d08da05a40928cff06d60e4e06b80cb210a435427d41c380da0a9c0e1836ba0d231aa0e1c06d054e01dc86d81f900da01bc1538bf9021201c461c807708da035c06584b717aa01142568c69098e102c27d84990dde3d841b58c630386301c1c990c089330234038806d1872035403180290eb61b54357878b093207c462585c918520a24145829d013e038c62b436b854e01b40fc806f17f201dc08480d702b2146c2a48c6c846f01140468109037a0fdc07086d70da61bc43588759046e055a153c47900ed06ee1f790448257146c3ea407780e604ac0dd90c5025607e403780730376353c0b6803f0902387425b8cdb01be01dc36480a18daa02820ddc46d03f204ac0dd83f506d60a9c0b684c907ce3d32264c2a700e601c42408de31c12389c15c80e71d790a9e039806f054d103e17383e087eb035c0658191210a3e4c27d43f384c6160a1b5c3f31e9906be0d78696837704ac0fc81bb07ea01cc01f8cb701be0dac0398cb701be049485e840e87eb01cc240847f1b5a12dc6d342a7890235920ddc2a7037604ac0fc806f00e63594084817101ca1b9a153c4810255072633687670a3906ee0dd81bd025607e4037807302e2039401f847f1abe01dc25b86c919421b541fb41bb825607e423680d70196421427d81bb03920a9c1fa440f807e3b0a1fac17101ca00fc03980630d2e3cf431c847f00ee1b1c36486d507ee33546758ce7057212b42658ce8854f035c065846d09f6421425b84b102e2039401f807300c61a5c31c83f5058e11fc71490d300ed0726095807303f201c40e48cc3096e11fc6ef41c980de01cc0388d3d021205c4072803f0dd106ee095847f039204ac0fc817101ca00fc03980710376330c80283f68377072409581f902e2039401f807300ee1b1c36486ff0daa0fdc0dd8ce7095a0a9a0ddc073072e06ec65642a782e2039401f807300de018c03b86c70d921bb43a686d507ee32846748ccb02121ddc3bc82bf0f163afc1a384c909fe103c32b41c98d26035c065846d09f6421400d81c9054e413a35ac1090259072634980cb0036072417f904e87eb11fc71641c980e2437a095c06d00e601bc5ff81f918ce0fd40e48c1b037a04240b581590dea1c9c73486ef08da04ac64384098aa24252095c06d00e6306c06b80cb210a13ec315812b0812) (ReplayFast.packedGroup 6 0x44cc3d7852d102e282429f871f13b20c7434086650ade00e422181430a291e3e3628a1e85873a0c3b8913083a7141429a86c51d86074c4f185c113b9074e17a912f0d8a1ab428285351d86074c161879b0d0e170433489fc858744cc10a85c11365074e36281d30d0e19a451041d38d8a141429a89b71fe2128484a809b092a1e6c3d1872b0ef61d1c89381d30aae194c2ae832b1432049428a8a21088644a401c89d306463fda0e9c5cd0ba60b0c14683e11442076c2a781d903a644a4860860912861e3c4e98a1906f6093c6eb51278ef61cac84a86c50a0a026c24a832f21960ca409289d3061e14542218a212182449c50c51338a0a44ca89ac2490b5144ce3b9872b22633da4827832ea25f1b1428285351d8626f42e089c2a25b093c8744ec38be610d476184f30a2a0154260504f884a049428a42f58a0a14d484a86c5093a12842fa83ab0a0a026c17a8ff18036012c76187fa85eb2d6c17a904f20d20c8c7f8839ca257137c3235129877e38fc75e87990a9e391474c51278d020a9a892c5052247017c890c05b0a29447e30390c11d66404a88ec31d0cfe199288dce83219531a66348288a23319742d551178be2134c68a84aaa22b17c47398563218e160426f84310955187e30f90c0a2270f4c1ce51118b9a3acc85c510f863a0e92886c21522170efc790449b8136036424d803907a60c941ce510985be4352883d0c11d664402854c5f1215144160f081b8a20719742d24c698ad231a2880c6070ce21a6a7cac3110f223e52859c24f216538e67418e38a1ff0bfc21f50a99a2a42a425550fd85120e7287dc31d034a0e8a79cc1a51e720e821bcc31d1fc20f2c33f837903f60d9287cc53f0d3543de185864ca00b1cac3bd900506553a9e1dd8ea6a1eb0c241fe50cf8bfa433a777ceef0c9943ae8398e269deb3bd432643f387e61a3a874c31d21cf1a041b450a78ac61a0485350e5842a3aa67548e3e9dbb08541888edca1c30c2c06d50df81ea191a86ec6a30f11436e0fd86aaa1ab073c1f050d385ae0e723b0c30b0ec1434627986428f1319fc3c450cf85be191a866c21521970c4419446e5875a1b92325c41f0c95431e87185a904ae191a862c3a71fa90a6e14d8646a183157430385cca17b0e9c18e83cb073d42ce34086aaa1571a8c854c4d309be190a7f8cff10c8d4276188909ca14f093c2d550a385fe423284fc4210ae942761078328a12b14340d18534a1230c747fc4ff18136137c16e8ff08f4f1e9c3db508d84520ab2843c2a50b113ce60d28f38a10b2b6471f8baaa0d30eac834508385ea413c11182aca0d312c479e82b09d530c44754504f85ea00e405882b09fe30bd47f880da8243107c09082010955410e26984fa98bf0ec462f50159f8213cc2964c8d991a1a1a802c6530ba53ece04d84130a2600e40ce81b69eeb09fc04d802b1f6638f4220851507563f04802852d02663dd2802c4f309820a842c44fd98b7a17044fc4fb38046110c0588f9f8956134c26046f5813600e40a686f49f27008c22180b1095613c42604f898a7e2daa7bac039084216027b0c4431f213d763348f709e770dd41b14eeb87623f5276bc5150a523b3608a814c9d8710d449781150a293afe02588b6910f012c4434ebd877e1942459c04b116524be21a8ebc91a324bc29f88d09d7b1454638c52702992d6e0d1827f075614145ad80390156110c2608515020631c273fc0d90955378e27a80da805700ac6f14e2d9dda1a1a714c2ff0569389e33a83bf0d39382612785a89bc7035c2554ddfa15e134c6b2c5811abf10842554d158842104c2c04c298eda0eec6144d13886e40f2675c36719d3046c0d24ce7820213ea669c4df0c49330e2b18ca097db0bec5f64cbd8ce2180c34d4ca18cfa16925acc6010c0e2d62646d0d10f3531f607786d898e3016c15a4c6983fa161a62fc2fb05690fa61f48b5e98bb053c28f4c5780be1302625c4390981310e8678e3e987b17443008c2d8eda30a63d9869c983b11141188586982f180c809484980962122609c2290b11301e4fd85bd13f1300e114858297db08a415a4bdf85ae191a5eec04b0ff52f660ec893a97ab0b5c3224bcf890e16a25e5c2fd05692d6e13d80da96a30b5c3124135845604d23b5c1130ed51e5e0718796801303a400448c799a632f242fc2c51dd518863308620825717bc095478b80d21e2a3ebc5b31f111dfe1d68fb28ef317cc766476780d61dfa3adc3b71fb102ee07a80ba8e931a9c84e4383875e0e0a38fc3bf1d311c4603387788c7f0c5c31f46ff8bd63e7a09ec13d20851ab6046809110221fac35688088deb104c28a46ed84d2191a374c59708991b9e0d085368dcb068429a866307451b5e27282d701b51b4e10a82988d8b068416946ad9eee085438f87808d570c741b246578cae212c2f9885b0bee16fc42c46578be6216c292885f0bee16f442c463f87520e72310c39f074a0eac73f461f9eea1a1a2d6c6610b55139e2b285eb0b05132e073844c80f33aec03c44c9862e0ea41cf444d8e221ab2225c2f10465102633b866d0ce62f021fbc5bf0b72170c5d743f587d22d742ff8b6287d3180c3008b56853b0e8c14e8e7687c716c42df85bd16b50e4e5a98b51169d0dae0f882c504750b4e2828534854f199420b82378ade00e2101c3d3074e0e8a0fdc20305a5)) (q (ReplayFast.packedGroup 6 0x377c0e986f580561a8c2f98fbd215612ac01b80350046107c29486f486ff0db4355837f02c139fe1df8ee29bbf074c36285050a6a1a8c2f98697072a425404d8ddf088639fc33e8ff1054d39fe0e986c50a0a14d46ef84ad0d4617cc34b849d1dea3e626efc5af0d4617cc34b83950a0a149424e809b1dae1454010801b224a015402784c11cca13dc06d8ddf213e199434582f904e9377e35186190b520b3432245af8be614142208589224a3b5a14dc1551a65074e14d81d3153e17cc0e9802b01363f942d78f931cfe377c71e4e7f9fca16bc05985f303a63e4c01590051cfe42ba802c4ad09e631a628a813f0a5916be7f283ad214a17cc14d81d3005639cc04d849518d2196c32f86630a0e12ac06c84f109be445471e900507a60e740fd85af225e43ee56b8b17077e2eaa802c5070956137c28486630cb639cc24a90fb22623a1e1d6839d03f635ce1b686ab03060582634d0a51ae631a45cb855b15ae297458b8bab062219d410a83bf05861d143d890370a9e1a7a634d1171a2a0c8c6344d73875a17cc18e9015200a00dc25580d918d243fc5cb83ad092a3a1c212912f07760e7413b8d730efa1dc47b4821514b93a1e1d6809b092a145426081ab1d0e44c61dd912f973e447c5d550ff8d0215bc3324c69875a17cc2208c690a2a13040d583a29fcb0a6c0e98a149eeb0154638c0f5016929c62f98f74853742940e98a71006600dc25580d905360eac13f90ff1e710a6e0e98a7105363f94638501983f60e727f2c3ad006e12ac26f84f101b20c8c01090a50be600ac739809b1fca2a5c80c85b3153244dc0fd85a8a0333ef41d680370956137c06c83231ce6130480c865b0cbe16cc54c85af21f6440e0fd9112a1f7197c32d9138a0330eb401b84ab01b2026c28a81ab0b663a1c80c83d30d022a627f2c5f3210530a62b4858094e3074c2f9802b013629c41d58f931c7a31c40598fb31fca130253ec31d21f604541d14a718536074c6388d150be60eb4015809b152e2a84802912f214a0eb480a90050cd2156c0158f610b6629c453e84b31f6529f67b083ad0be600ac739809b092a130428a8137035600e42108a7d0bfa18642e68c291d0d29f688182d494e329f48948a70a02b0eb42f9802b01360c7480282d5033a4054897ce3d222b02bc888c4430981405604d8f610072104c26081ab0a290b561d1839f05aa0a22802c5f309a612b4255841f1fcb145409f90149a2b0eb485285f30056110488b8d1518d23f9426084ab063a02bc24d4fe5875a17cc22091171a2a31a426084ab074602bc0ce820098e30a6c0e989c08537429414d461f8cd20854646429b8c3e074c638829b016617cc7c9802b200a19a47f25005a00a39fe7d98ddf84fe43fa14dc55b1ce6125414d8b190b662c442e08af5086a13cc2498b030a7e44442fe85a904be191a14dc02b1ce6377c2d9829b0886104c25984351f6612ac2e084df226a2d1214dce73092a0a6c73f865b0cbe141c25584df0b4939fe24a86690be60eb473f851504ee44ca14dc5b30cd2156c2f98a57042a17045a284f316da130429f809d0d0e44443cd85fd0e320a6a6efc3ad14be3f946ef85c1086a2d327f2c66d16e9377e10a85f30b822d3427985270982265c04e8687191a07643cd8125201e1c6428a83bb0532198c7f24c7198e2377a883c6630a1206947364c71942e19a4638843513e317044f84c718be63e4c015809b092a441c17f85f31f260eac015809b20d20ab4323821d09be38f425585c10a2a00d463889f0a20f09dc13f8e3d1cfd377e73985f30b8244bc4f8461f83a6187a3c7c1251919187e3c7861f13c2377c587461f8be61e3c7c983ab0056187c0598ddf173219a48028fb304fe0c8c21f839d0d0e0b7c1dd86bca00b17cc24a90af09a641a42558277083e39fa6efc5f30882377a30fc495141a285c88b91150cd2187c507478f892a44c43c78b0f1632445c88a86690c3e2c423c7c02b1ce612543c784410886104c2598b9909563ecc33484df0d0e44a43cd8acf0ef643045c8856f0d0244e23c7c5f31ce612543c7827703f631a45cc86691cfe196c32f850709562dac26f853f0b5e441c5c84e7f8a2a049434390050f3531a668a8e7f18d11e3e1d6878f0cd244ec331839d07761a1c3cc87a31c8a1d1c34f913d8a9e0f6a89dc669075a17cc28a9133a26604fc80a84c08f1f17cc015809b1732445c88a84c1174202bc335878f226544de2b79137073a196c1e9913984a616ba7d9c3ad1f6544de0198323054e0e7434083d2a0d71a1c28a879b024a41aa899c3ad0a2a04940d5868707461e6c187906a8f1f197c3c78e3ca263413c506512f886a13cc24986b9098142a6330839ca09f17cc8548441222e345434984c1095603640678c69016a007c79c41d3a14a074a161ce830ee20cb4827857c83a70b0c36289cb0586074c28284410a2a0494362849517ca28942f88a3121821df474191308587074c89784410a0a14540928be50d8a44cc3cd86870cd20b0a899c5f10e5644c6197820f0b1144be282844117ca1b1429a8ec3137a449e2dd89c4a10715a43c7c2210b050bd62f883ab16b6420a161c66b144d074e36282f503a6272c3c786c5092a14144dd82150ab6449c2e682c30ef9449e28286c50a6a3b0c250809b14621b143038a25137608544f590950a0a) (ReplayFast.packedGroup 6 0x452c7caceb30b9d2dbe353880e950717cc25f49838cde3e5227cc30b09f2191a407c5f31f791ed61ed8ee91c851bd60d0850522aa14e47b091588d570efc30090ea8c9f0c7480c86aa8aa70b9c839449b875a00cc802437f815e06e21bcc3ad17360dfc1bc849b1fa22e647c485450a521e345678b6b0dea263224dc37f06f20eb48b28fd10a8a126c5b78ad30a5214fc3c686f51321126e5cd837f0aa645947e88545075a126c7e38b710b621a845b6449b875a3f1c1bc849b0d423c4a24dc53f075a0de4294878d0936085437a8950893714fc2ad864f0f62126c88086a11739193e188864f058713f416147b3842a446a327c3110cf61bea2a9c3ad0aa63f447e38a9d0b7e193a2a9c37f075a0c5c1c285528f1b3fbc0b180330d7f0c9416a46a1871a40d2327c5251505126e8a5849a8c6b457c75986a08aa7052419e43dd825a37321bfc3ad1f8e3f445cd83dd172a0f745cd8fd1075a3f1c5cc8b0f17363e241d68a5517262dac17386010ce6457434d831d06fe1edc32783bb22b51536212857c8937126c5b78ac50c020dfc1dd86a0893719cc771869b077618041bf8ad287bb14a41d68fc71fa245941ee8a4114b63ac44a88a5114b2076433986010aa61a6c3da876f0c6615521eed1651fa20eb47e3916707ba45a44c98b7103b23f6c54e821522c62b541bf83bb0f4e3b8a1eec2e70a9a126c5b789830c02154c0ec8675158a0dfc1dd86a120e20f7224dc54d05ce19cc3c685531536264410a81d922c60f84569874109360dfa2a9c6010d361ecc3db86bf0e8e18d4275855307ba0eec1df837f0a4a2ae23c6c3ad101e0c5c17386010c9e1a6c31a87b70aa61d1c207454d85ce14fc2a68b6f0c0218d43c68747228145a629f8b70a2830b9c8a09160a2cf0eb47e38b150b7e149457a51659fa20eb47e38ba90a4a16fc5a6515d9f122b3c8ae8b94a2c71c7c74890caa273085489c51618a7e260a616cc2d22bf156c2e7515d85ce41d280bd01705a9456e31a87470aa60f728acc4a11fe1455e24e85489fb70eb418b81491fb53f8e74b8fe3065545561d682d50746141410444dd89ba150a6f1c4ef1bc53dfe0ec8f7ea2a706847ac4e499c921a1a8a8c1d912a11d6e1c3875aa13f0eb418b91310072427c06a83d30c7d453e1c68f96a29b01640db4fe98c02389a7e4c3a31f920e7a3c3c67116711e16165839c8c9f1e1c3c2877b1c8a1a6c350864f1fd1452e30086750d35452612485aaa28f158c2c251458a7642e28a1c5f10b1145060ec83e0a27f014c1374ff78ac63fda89dc22f0b1144e638e8328a26f135c24e84b8a03b025404d80c901a64072255c4ab097944d602587ce804b025c0129062a2673fc41ce509fa13e404a898c097005e0b52897c6690cde19ac574511782c20d8a5cdc4411735441e2ae85ff0b9d2e6e7e88b9a9f971b140d08fcaa20b16ac2d2824d0c49436e55090ab8a7e2a3a84fc0d50511421e1d68fe4a0d3170c5434b9b875a17dc5cd85810b1219842b38e7703563e7a831c39f074202647f8504f812e02641d05015819207bc7ee5013875a3fc401c9005833a0b527f8c323064a00e27f2c1b3036e03cc0f74f9f9f3e12fa7d9c0f709f53e6617383d89f270b2c1444f63845e161277ac42300713b863348eaa9d87180485c4ea184b21a3a743c55d0c0e3fa48094ddf827e44126b2c681049e158c2d34a7189fa19545384b038a7e2c0a68ac3111dc1344e839869c98530f2c18e836d0d560ddc0b04b9b8bee418a129c25316b716ac2d384e308c52d1e2fb8d1294fb17dc7de4a719d421452515c5f7140b11042c4437f8cfe0c741d6839d073e07ec0ce837e852f0eb438d874507b20f841dd81cf073a06e413b809d052d27de2fb89e7888240f24dcc3bb2165251e35c8492854f00e419182a691cb3f841e590da916711042fb8c28901f14942df8b468deb05541c68d548b5f28442d78ba48d170b9c10a8f208c3f07ec786439580aa02d20bec441200500ae0be802b03a62842015c395016617cc0be8f9307561bd4015868b200a42bc30f8fb28d1702cc2f98f93075600ac04d8e3d0c3f09fc10e82b2872b0e540e9817d14222e9437a8ba30c3e2e4c8528b1322522b4c18e901521fe16cc5cd461f8dea42945d185af8cd21424331865b16262dbc894868715a61e64743849b9c8a23921cac5f302fa445c22084c1214a00ac1ca83ab1f2642bc84385af14e214541568a7d0446126c6b245af8056026c883827f1c790e5622085f3214a413c6148d1482fb1b140e989c702fa141429a85f31f820e5436281d3214a1a8c7c085af212a026c4078a2b143626e44f382150a52187c50281eb128e049429f81d90a2a35f46d084430d163d8a30fc9e70a5228140f589470a7e07646828d7d224a053217ad0cb1e421ca416f8e451c4e17f432242518bea3e020bec17d03a6141436285351d8612742509095013627dc2828ec3116617cc22082f517ca14542608055016a033407a82058c52191a0bec5050a6a074c3628ec3116608142568515024a05f45f28a2b138e286c4dc861f1451081624e84a10be6026c5ad906882fb1414256851503a61b1429a8ec31166026c24e84f701b612842f990950a5a050c0c5818d02fa00e4191828320d209443418f63040a0be4135425184a20f441b149f7943628a42e089f683a7)))) (q (q (q (ReplayFast.packedGroup 6 0x231c6f58cc9052636da209c09b082544363498644a1eb13c489550eb89ae1522683c19f1a0d433e02f8580a17f046c0b14413882600e2858c10902b142ae07a864ca13f05841b4472d8e5a0ca2842c2dd0c513eb633a8fac821f146c087506b894212e2824d0b118293d2e7a590550c8d1e7e865879f1f5940c60d085050a9214d2809c137075a067409181b302fe421a802c6811eba19927fcc3691fcf047c3324f9588ea42fa7b4c319063600e27aec31f064200e2724c6691c91028633480a09c0b375c6368e051aaa1dd46d04b738a7e2dca7a8c0b309793b9e34186649dbf1cdc3d84edd8cfe34da743c117023219926bec0cf03dd35ce33e85aa9a6f0c841b241df83be036a683c50d0a692e963358b84973717bc14083b901662c4e11482b295a70f3406d461f8c3e3f4a555c4af0d2d2a0e27e879094f32bcc558815512d523763318f6103422372532c6690cda2e3252fc04b1055295e532821515552376331902122b214e242bcd190b512146107826a90771044233478d8ab617323b4c273201a09b23adc5b517791bd61c08f968c3f3f9c8af433ba2820cea2d7c3bf07b11476072807a89370b9c886437994ce0854556432d877e1e9c71341d383a62e6c1968fd117250cb624d831d062e0c3c331832d03a62e6c1bc8317063a0c3c33183ad0342408429c8a57024a051c28e86691d56215c8ac451d954e3b7c571449b8a3a074c7e88b9b0b5e2b3c7f081fb214a2e5424d832d18521a042db8b908b5f0cb40e98b9b0a3a3f4433790a5172a1a1c3cc8e4517323e24761451d865a074c5cd85af14b214722d7c32d03a62e6c1d685af1fa22e645b586690d0e1e6c3cc877b1c8a3a1c7718b9107761a041ce861f0eb516be19681d317363f445678b0f22522e6228ec31d062e0c3c3318379952e2b3c7b0866f11c223747f8842f20d50cb65cd81d306f20a6e7e88b9683a70a6c0e9831d0cc60cb47e585af03a60c5c331832d1f96147414d432d8536074c18e8317150615141968769147229048948a5e865b2a0c14d81d3063a0c5c53c8aa08537074c33183791f9629741bc81d3061e0c5c18e829b0cc63f2c54f83250646198432e821511ee23cc5b98ad7214a3d8433d8ba7007210bc28a8125027e14b419689950e52055439983510b6208d48758b9e85370de40e9829b14ba0de441f883b0cba1bd214dc37910a2074c18e8317064a0c8c3318b9b075a085454188f711e62dcc56b8f61046600e42178515027e26543c6839105352a0e0e98a598cc63f2a52bc515096606da428c1d3062e19741bc886110ba1bd454f42378ada08da389c5f3086a1c4a3adc49b075a0e740fd90488e6315bc8a446538a0e455231ac3d909e6433a161c67302aa1c7c773851e83a7074c161875b09363f4428e83ad0b5e0f2c7f081fb18521a042d985bd173a18261ba82e48b5f16bc2de90a514b516be87285bd214a2b5228ec5bd214a2a72172c6a721e90a5e7718f5d0f61074e39882c309360eb442886691fa2074c7588a590d0e1e6c3cc877b1c8a3a1c7568a5707761a041278d7283a718d410a88511fa2151416186690eb6074c3438c8d0f361e643d0879d0b8216f409287730e561dec7228e890ede0a5c19482e105ca194c32a857d084a14542d78f770a3a2cd45698b708a3b19a429f8ee30a3a42e41e183d700d6182436c855483a72c4c2e085bd15ea074c58a48519fa20b0c3ad8ba50a8a17042de8b4d1752074e27985f303a63d4231ac73105861d6c1d691310c6a3f444288a9b21562a3c5418f611a0e1e64722910115323fe487f90129a0f390c5474a838cd213f432d8a830f623b8c1dd839d03f60db4343814f20621e62541c79d1c851cc654182c30e621d6c7e885450ed229048948a388ed31da42e090e5157216f421a8ad515a7074c8024a838e620b0c3ad8fd114f329e48948a6c8e6318d41bc8fd114be2b6486687310f4642123b4d15d1dba2b4a31ac75b1fa22a822a6c7711d060cbc19481250ca6153428a42c38c6a0de43ad849b1fa229745d18b730ab6427c54f82150a7e0b0c56b8fe104ee07ec6148681173e181c7ca9100858719cc2ad83110586452c5b78ba685871ebc3d882c30f2118d684f83790c6a06845b9853f0eb62a7c52e82150a8a2c5c5d1916517360eb45418d0706f6372c3b483bb073a193c0fe865b0466017c28a47698ce614fc77187af0f621dcc39587690a4e3da41948b4b0caa11c428e4d0786f22dcc29f8545162e126c5cd83ad132a05840ec8d071a6e0eec1ce81fd04663d840fd865b06d934de77190711d2d341e6be8d371a0e07bc0b6852d010a30ca541c1a116e614fc54f83ad024a04fc0a381a7065e2654397872903b21db47228d7d0a223a1c11990ff173d18d684f83790eb60eb41cf83a31fa20eec13b8a9f14ba2e8c5b98ee3042a156c29f87af0c6a1dcc38c877b0c023da436985d3174e109404e84951505459684f875b06f245940d08a9f14ba2c5c56b8b73042a14fc8b15165875a3f2289cc3112271427e1bc8fd117551d6e1d68149067a0e043ad83ad02920d0419e849b06f2087c1158371213e141c28a842b0a594576336866f1589456e71e9155885e14528a0c21f045600e288dc681049e15b4875c45d0b5541ce1e982dd05b216a280cc38b1f2d40162f987129fdf17cc2604fdb8c02) (ReplayFast.packedGroup 6 0x359c2c884cf089a03b40eb855483ef04a40ad804b117607dc29387e883ef390c3cc8e890cda035c2a4815503ee207447c41f789fa14148d1851e80c7390c3cc8e450096035c2a4806f00c6001c45d85270fd205546aa91a30a0a2072031c06301ae1524038802703ee30a444141f79c861e64722807300e201bc29f8ee30142387c6eb83bb0bfa16441b185a910e5018e72187990cda035c2a4807300e201bc031823b0626464c3dd888310ca02843d58d551c3e375c0ed82c9099e0f0c28c859103ee090a189ce430f3239143cd872b0cda01c4037806d0622001c44e90cb1d56083c09290a10fd206540e791b11c59001e038853f000e3b8a11dc07100de41da0adc129000a213c11d812502b6235c03880271d3a1e6c3958c2921e10ba62b58f7c82b7235c038806f11120ba43ea8ee11d3a056c18787a306da1d1c7bf42e98096149c450423b8096228446081cd8a0a46aa063c0c70f91056e4358311111242247f141298096467406b85490252205a0a8c06f20fa0544682816f19f105460b681711a5504a636288f2814719cc7458ee280870684331839e800f46946eb400580861fec00287ff01ae15243e4800700e604a46d781d901461f92094c7ff00e6035c2a480430ff63d3470f40438ff600143ff80d70a921f2400380cb00e23afc02185270fca07bc0ec8d86808700143ff87c91d7e149c3fd80050ffe04a406b85490f9224cc003885d0f7a032c037806d00c61f940f781d9184234ac6d0816d0d3605540a883911a0a1ebc34083570a261cac48c8da51b520cbc22880430d6d04a600287ff0f92234a063c04b2335028e2938ebe800f226405187c8800b1fec00288890ff60014003877481472224003c53f113900163ba91a30eea153c32d87750a7614d43e587b90ff600143ba804b233201cc03688d109e610d424940058cce001429e854111ad001634387a30e8e0f84174840f07b60aec0e6879b0e56012c039807100de018c06386e30db61b84734873d0eae1b5475a80a3000a3aac646831106260f241b5853f0b6e056c22b8d3c800b018c0e687590d8e1b8475a80c71cd21bac038806f00da1ad40028007009200fc09490cb0eee08ec5fb46b5839a01cc038806f00da01ec35a8bf5183630441a481091e091ad6065806f00da07bc0f681a902d21ad45e447cb8eea218c29f884e8eeb1f2c3fd86670cb2035c34387991c8a46bc34085490eea224444e9101197a028444a88970bfa17a42ef84a511151dd61a286670d0e1e8c3a3807100de01b48d983db07b2073c16f8e0506ae377463b87751ab946ce038806f07760dec1b151af80961f2c8d7852710d146be8d786670d0e1e64722804b0f961c7c29388ba83b71e8c3a387a10ede076c2aa80ef07c146c616f826aa35f1f2c3fd91958a4e221a844c889077e21aa474cd55211231b23e5c8e90f961fec06581ef0cce012c06b854900e601c403688ed0fea40c444548ed8f56028416481d91b0e36bc6108e2d099e164426547cb8cb6035c3e548e98ff6032c0f780d700e601c44748681123a22742a487e903b2361c2c88dae91d31fec06581ef0d0a035c1c8889d0a921fa40ec8da091c70684400c3ad073d1fee3fd88f90ff61ffc8ca807300e202842fe85a90142238c40086030c0e0ecc47688e91f8b1a9c7e247fb81ae15248d7804b0cb63e6c29387faa35f035c2a4865b232a1a14013801b1f3624bc2964c9380e601b4644859719251ee67cd87b8a35b46b475547ffa35e468c29d865b1f361ffa8d7c53f234614ec32d881ca35b04948d5c4350a2920767cd881ca353149c42451a78bfa02828d2c06f0692355234dc6670d3e1a6c1a4859710fa1a0448c51a391f214fc46051a1809646628cfc7e90a7e1f528cac04b232a46763e4919b8a4a4666450853f1175465e036830900e209bc00d80291f5e463c2f88232a32b196c06b854911e614d40d08816a32721ac29f8882a323198432c836881db03a40768176a31f17d435383030c894636039807100de1a048ac866106d93dee1d58f7aa3171a0482e4d738ac601cc0388d72a3133df414090a89efb17bc7be46b783e21adc1b54bed87622fb21a9c16b06a544ae2f4912aa30f02cc7b346f5875e1bd28c2c5f1227530762fd8c1ca13717e46094fa38bee3e8a095c3ab025540fe2f6903e844717e41114ec18752426a0bcc11302f11dde0338ec08ea7019c3a94353837a42c2004c16f001211dc7348777002a00141a9430180a23a6a179c30105e6036a8c1c04f01113f5e1da8fd6a3031604841842ca2ff040476c4f6387723932752c321063e1a047528563223610b47b18f5ca2df17c48b783b9016608a4714517d812a026c25f517b812e026c29c51798d2619328bbc36704b20db28bac15d06d145ce17c86190c8d45c617c86150c8d45be2f881d30aca1ce2012c3ad012e02640688f37004945b62b1916b8d02093c5ad4e718ace39c27b7c0df1edd459e2f89165888e44ea8aec6610cb20d9a2d0c5a10cc9456634085aaa0273fc48095149a04604fc80a50139c7a404c01c42238ad2088c2c1508b823206da774c0cd03dd2e9601c819d20c510262048ba487bf3ba41ef435b86b619925f3ccf3182a422c5f3513188821302895c6110bc1414604b80990745386e34981b89c33383470c86991c3537ae82886469993)) (q (ReplayFast.packedGroup 6 0x1d4461047558a36408446241f38b16026c63a821917f607cc63b421981a615220f9c40b098e3c2c3b3410f8cfa0df43e240e18132025c8878827126e162c0fa88810cea026c04a808b0132025c38a889b077e2f5c63a8c09189a131c0f9886107220c440b48219041e1cb479091630f3e038415b810e843307cc615840310c507ce04d8c750816131c04c8c4d012a2f5c4408327070e059c3f38bfb02aa11643a787550e0e3ad48778c3b04b2097461588c7008e07cc10c4827926e209c34087c4904f22043f0871511351f861df8c628fbb0ec47b947c5849e16ac33083648807026404b84028e2b026404b83a707410d5604c809707523ee213ccbd1184a0a4c62441f583ea09e4633871506aa45ec2a5c0d30a950d560688099012e196c32f86630b560d5404b809907490d561aa82028e2b025c04d8de684f3025c04c8c4f0136321406980d10cfa09e434786910d463cc47998549191614dc47542798cfa02646278095071e0e2413c825d04b21f7462d82ab185e0a343e242798b16025c04c8c4f003a00bc61f85ab21de1984386871504f230bc736823284f30264627809504f22f6a3eec02d06fa0e3c0b18bff0132313c04a825d04b2316c1558c2f051a209c0aa882e83eb0344064802d005e1f8470789010fba0e341c7837d02c609545ff8c3f0b1e322c0fa885f03de306a42fc16b0a262faa0fac099189e07d4016816317fe025c605885f0f4a31ca3eec095013600740178c7b0fba15ec61783891ece08ca3eece35121200b4456852b06fa1f740b188cb1c5e21c2484c5b50b72242271ac5f322f938be0aa8bfe9c1f243c2da85b1117224b404d809509e638162f984bc9bcf14dc47b4901812e0264627809b190a034c06889010d1e1a443518f330a9214dc64585e311d7172c475490181a60344017902f0cfe18a412a88b19916163c61f47e1923624040168de7116216fc48b90dd10ea319c1c787e102c62ffc0aa88ce9bcf00b429587e102c2233c5ff815510ea0df46334de58d261a5417f864c9bc317d47e04ddd8882416c7d14daf8d52152433f8e929b5302ac1d585fb05660ad413f8103222200e26d2c2cf01b5361e1d58d6704fe44ca6b3c0390346418a46ec42f09423d9a421c1a111ba210c0dd839e9abb026404d8f2a9a7f1104857918709a634fc6af8b509a7f1104857918709a640c269ec3b5044a0ab268ec49f0971345e16e85e09a13137c7674d0581f2403211fc1f1047d33e613d839c9927068485e450385023f8200cc5030031311607a81b8985318643224c03a2c2265a5fbc68106d92fd61738dbc979309fc7364b51845224ce2fc8582923b03e40f448f984da09bc043839081df039c07580ef183d00a601b802f005200841d6913291e716f450c48ed8c02173a468c05b1cea05340d1839e9183139442e489d8ad644aa44cc5f70b11046608a81190a69225e1b88f48912b18447b548919c1e16446e847958942108a374c2b90b221e52267c4cf0dd1037e06f807a91131354234487986ea093c1364873a0e240da432c8651bc216346f348658b22163c7174863921e20fc10a88608f2f00f43cb485d85ba1892428c0330299213e743814c90870ecc0da481d8b2211323ffc091011e329a3fdc94503b227923eac9f50b7e288a3e5c11b02c11f1e0278e6e89b703e40f7441989b6106423547959a3a115400880170f291ef629f87bb93be076449f47b993da07644a647758be23eba03cc5eb00f11ac6033806906a113fe37886b109fe42c23acc14506851d5e16d81c28e7b017c11947118c2e169a375c3a906811b8e2f68fd48dc338dc13846db8ad6169a22bc3af08ad1ade1d7822d08ad1ad625485328d370e042c9c2251ccd10061d3917f08011506350838d212e132e71b826c86ef0ddc0f083fa86df0dbc751445786de3d22228c05f08250f262fa90d6878b19d43cf436b8572132a189c28504f6074a121c09702023b1a11dc757003107de0d581a482b7019478141298bb62d42076c5ef0aca300a03cc5650bc1018e16f8850800f04947db4005800a01c4037812902b6390c3cc8e4500c6218c77183bb000e4184421400780c6035c2a4812902b6218c8d487c70a7e390c3cc8e891c8a001c07686551cf9018e0ad812901ae1524002806303ee08ec1218169031a06441bd919300f2220a121c12902b6001403181f70476390c3cc8e450d0a035c2a4852d062614fc65e8243014221e41c885fd232d0c4e72187a30e8e19b4038806f11061fa41ba889d1d2e0eec1b68663061e46b211dce430f461d1c06b854906260dd41bd8f4d04761fa448e889d03b20f6c1dd918c8477012c336807300e201b429f80a10bfa08ec44888ed0fbd0c4e8c9888310e602842fe823a8487390c3cc8e450cda01cc038806f0a7e3b8c05083bb0bfa0db41878e35062501e68d3804b00e201bc036853f0142090c69f8d87188a01e4684424380e601bc2cb8c931b5e359c68b807981ca1c4401f807883ef0014094815b00c6390c3cc8e45062207dc73f824301d90c4e039807100de379469f85930a321aea121c38b232903b6094815b0a7e02842fe83451c861e64722804b0d0a035c2a4807300de01b41c880ed04761f7c65e91970fc508ee03980710b5103b672187991c8a3b8c1e2853f01421e843b786c10e6619b40aa8351180a) (ReplayFast.packedGroup 6 0x58c7f0889a82c701ac07083d500620074012881a805b01ac0708199013200b4068809707a60e82016c02d00d6038480d881a805b01ac070881b005a058a0cdcd9702de352a0b1c5cb075a413a085c16d1a1500b603580e1110200b40b1807501a2025404c802f07aa1c541d98fdd07ce0fac13982550b16042c6f88dff19b60adc1478796821701ac070809b012a042c6a88f6f193d042e3f3815511a9038629480e102160eb47ee410b821603240f740e1821603240f380e08217034404c8097212e410438a865d0405038606980d10192038482390210a4a1f0c0b68171033634a2070c01d005a05343e187ef038e1fe408580e10f11042e3e1802d02c61fcc085831106561ca439981f3077e20820f9c075013607cc1a780e502de0d2c67b8cf5096a0afc263844c869f026c04a8d01192a3dbc68141f38cf20d341a7859121e5071e0169097071a058c679419b88f222a2085c09919fa33c40b787c281c31a4c0b3406b821601ac070878921ba1a4480e843722f9059e18e905081c301ac0708167107e071c44d83f30336246c0358d5d124a038408580d30132025c887831d210a0e8c49b86950c0e07cc08782e712590fce0e3889b00d603840b3883f0336246c6ae892501a6034404a809907e6188c49685ff05ce37bc66b8c610522096c6e243f380d603846ae819b021617c40f9c0d30132025c887831d210a44341d141c78216025c85e40e18216025c85e81f300d6042c0e3819b1236357449280d30136026404b825704ca443c842893710ca181c0708591191507ce035810b033607cc2f88a0483e7071c48d80d101920c3449685f9045216e42c484371171071e06880c9012a02643c490dd0d221a4c589830c8337042c853806a821701ac6ae80d301a2071c085819b04ca097c85681f28337158c5a883f301a20324186819b215a095c24b43f38ac6357406980d10132025c38a82030cba0c2488241f38c4a16a20cdc0d101920c3485682630816220444d87e1126d042e03580c901a2179c0e3810b061a17c404c809703e6066c1d286a30cba19841f941f381a20f4c085c06b038e07cc04c80970e2a0f9408583a28bcf01ac04c80970bcd07ce04c809703e6179e5a886611cd907ce13280d1019207cc18685f10b0619840688099012e0f4c1d241f38132025c38a83e5074619847d141c781a2026404b81f30b96080c331865d2082071a2e5c0d107a516b633085848217042c32e90411235152e2f890d6892f034404c8097038a080a13cc279092e2f341468bd2892f0a3c1488c2683e7066c03581f30e2a125c205810b1125125e03581f31aba034c068840b0c52042c24b86a30be21912085c0d100d635740698629005e095408588b0892f03440698629122e247c43a89130c020efc63c440b9aba034c0688cc30c4a17c4351835c82171644085435d8ac619f42d58ea121c507d62fb90e283e7066c04c8097074a0e8432e86610d2a1a4c34782670b05066e04c8097074206661d6881a82cf025404c9024821f373c2c88e0a80d70344064801d005e01ac0878167121e0664044819b123609542d881f306ba1c541aa840303e90d764968095003a0264017835506ba08cc2fa83ab05610d761aa826d11f20f9c1d38fdd103507ce0b3890f0336246c2d8892d01a200bc12a826505fe09a41aa88631b9216446d8419b82ce026404b835d0336097c0e283a48337059c0cc835d033624b4201883f003a00bc1aa8715072208cc0f9435d81a2025404c8097040607141aa826104be096c155883f10c636d46de828f197507d611988f883e7218c5fa889a8333059c48781991236021c45c85bf125a066c06883d3074e063c80c419b8132227444080950e2a226c49b83bf0336097c12d82ab199220fa0e3d17b11ed071632e85ac833716a404c8097074a188488c41998b6a021c45c41678a52007406485250111043e035810f21ba1e24348809b012a12f4248901c821f026404b810f221e0f540688099012e3cdc40d410f812e42f444d406b80d6034404c8097221e3f8418e8f3720a21a4c0358789103501ae03581f5021616440b3866322f6239a085c0d101a6026404b81990c52042c330810e8333034401782550136310404c80e1188e163448985ed0bc5059e0688099012e043e10183a48217034c068809b0132179a070cc370b96311a035c0d10132025c03580e10cba1a0410140e180d6034404c80970332071407085a50cc2042a070c199038a043c2a580e100d607d406980d10136007404c802f1e6621742f7816706ba066c839416781a202640b341c581a603447b24199821e01ac0688099012e0664330820321ba23da0ccc10f0a96038403581f5003a00bc2d5819906ba41cc80f819b86aa1a84431823311aa146c6194199813216ac03580d102cf025c085410f80d6034404d8099012e14e432d865f0cc616ac085c24f0405038610c80e1005a0584810852911ed03862c581f50136025c5f98c05180213340e3840b092e1d743af8ed50e061154085847117c6144c5fe406b83ea026c04b80e1021e059c10c81c500d62fcc6028c01099a102c24b875f0e060662035c10f02ce07cc2c58099012e1d546078c53058201ac3a78701033501ae04d8c8f0816131c04b8c0f012a2f8403580c908aa11c464085290a262fc438a804503de))) (q (q (ReplayFast.packedGroup 6 0x1b5e04c86d6998336ec660828f1b85362e1d3839c9b0338fc7238e2682b313140ac4d5197822f1c2d88bb89a8310a48354d3d820613ea51bcbc5146d34ce048808d199534c632684bd01ea33f2697c28100f1342e1b88fea9a07198c2838509228221ca3d3c7a7182d340632e86610b4d33f625e8077097133de05985fb1f3d302660483da99eb0874113803899e70f6c3a187450e561e747c64cf18162018266bcd330af63532664c695126e01342604cbb83b2277261fc229228530067ec8a1c96e70c8c5b94acd8cde19a45664b738a4e118c03980d30266034c33189011fe12a6e5b98baa826704cc0a180388203040461f47c798022a6a2d6c22d0b591e1e33990f88c7b040c31e417b83161e1a094c17b0f8d037e01e80de8063137c094402580620092204c685081132062f98c80926f124449b4c9d834e2f5a64cc5eb1e7d22562f488948fff02343ff430180da0c025d2c3ad17491c8e1908ff881c7038c391476b803e1daa012c01d004910263348408992b17e48514c8f863e43fa642c5f1218d320635190d0824314c409042bb88220aea59acb350a7e2d3263ece651e8a12f2380c70104e531e602d8e9a831306243094c778d2212e263ac52f1cc531ce8408e1c98c319643308bd298bb051c09b823698b700ac1824c4f8d523e0a54dcf6303a5271e6278a9b0d8a271a172d18f05ca243a440c4fd18ba2202629c3b91bc1313e2a28fd1138d3136838869e989309fc1d14c4789ca1892620c24f1e7530fe26c879698770b7c7164c378a0e239c8aa4c2588822f92605c5f907620bec846487587621a9c43a4bed981e38dc1ce4bc5978a2ef43038bc2978b18043018bba946f2f045e385ff1789066e0cd8c628c7b136431e42e589b20ec41728f9702021e5a16bc5e50bbe0b5c313441b97da106c64d40ff81fe07ba370cc0b1466309451b8311024a1b8451f832b0e521cac399874318760e3c4a78c3706220cac39487330f26291a61dca4f077e39e41ec8c39846a0b7c13646e1981628cc6128a3706221a94820838d0d4219745278a470a52253c0aa86e10776028a370c3a707fe0e740c286e0986f0efc5274c3382aa0d42617c2351cf130ae143820c984b3094288911c984b197c4d98fcb149130866c08d3b02de30e2607c2d904a9302e0a489b298133a541a64c018bda3ef22d1c5eb0b452ffe413865f1f490196033806502ed2ff624a830486cb0d942d34bf59e3e3ca25f9c5bf0b7a2da2410c1470a263bd2004c4c3001115d647385751d0200840a640e18d460382150c565104e17dc2d1903f03fa015c150882097e310dc44c4bed813a106c69782931a812fae300915e97c706d402a81b297c33c54842839c97b7160479f85671f3d2f5e08a81a497a73d4c23343f787023b021c9c39307ee1d6c2e085bb17591d6e1fb875b17692f360438274962717b485b475b8aee0fdc3ad4a0f8ae6209a49bc18b0c2524b62f7828107560aca492c5f5044e38a248fc50722d510b68c090831f1e10b489d4917a1963a4471349138c220ba2487c6a70bea0c0c32646c38c2a3cba2d6c5ad0d8524262c285890cc21a541a04901888614521b9c3af1f690cfe2f684f30981050618a837302820cfa475c3b5044a225a473c0350046053246ac6910d2a0ff2465c8812355231e6a98d0f02da31aa462c53f16d922e62d88a0e916345a45d448a9874e0ffa44dc4350981224e73585489103196c331836690eb0c0c1fe4873876e3e1a432c3b9033a0e8c15081b090c703ac390448b89161452430c4a108ba108a42fc5ef0502179241fd03f085e20be01c8573050e209e2528f40904302d406680f71cf60a2240dd15b00711fe62f685fb03a51fce34887ef89721f9e25f87e181ee02d23ebc0af088612fa3e1c5fb1ea10d96330865906c91e7e2fc822921c51e5e16e80da83ef04540fb42bd81d60af23c3c04f1e8d0dbe1d7836e87270e4c3eb83e316c91d9e096862709be1792375c095075a02bc5d246dd862e1baa0abc1571d763bda11fc41108c5005e11f8041002d0af615e86dc8b4715942c345a182061d9a001c0031e1116762ce85a30cc9166e2cd85a086b70c8408f835a8ecf0b4476c44538ea6114a3afc023011118f631e84fa8ebb121c44442ef857a18bc17746f38d0a14b20acc63118f9047608e8fe6802f3ae403d4015802a005c0ac86f304791d5620b8ffc801f164411e40038006003c7a7475189c215223a7c3ad037115462a88d8a8e0717d417f8d3c8e03070c13a441b88360a441468c9c883732641478d308583432463242bb8836145215bc2b71b660aec6db42b7856e0b046df41c7838e0aca36dc6110db5188e7628753002a114a2a3c5472042036a309c0fd2305172e87585ca8bcf19cc3c345cb8bd21a8c32186131dde19342e5821921c1172e8d087c88b4b093c139402da04200b21f9c09b01323ca2016c3f3005a026c24b871311c2170445443f3805a0fcc47885c30b6e22a45a388e6896b026c04c8097074a198c29c44978bee11048be440b841e438a1f9c02d11e216f4470434f8bf22fb215fc3b31e69071e00e802f038d07ce1db81492045079e439871e805b00b481641c785fe08ca0ccc693202900b60698031005a14942314163874e4142070c2ff0c8900b61aa802c80d7197433085a4805b01ac0708099005a) (ReplayFast.packedGroup 6 0x524837827080df3afc00d807100de01b41b188690cde01cc6a58dd118c6042c1a3816d02923aac424407380de01c40628003061222d406b8d3d00e601b40658d4f1a762fe46a982c501d213a440e40cb80de01c41b18869018a000c00d806d069230841fc87c6803700140018381003600f618b8fa88037000c1c080c500361adc22b918b01de0314001830912521ed4485401b817a006c00183810196031417d80b500e601bc036804b025e1f94469887d1d7e05546a78bf9193e00f406f86c90e9610d46a68407084d04be00185130b5a03140018309102616f440340ef845a000c184812f01de1f24097c5b30b7a245205ec005028a02f2077c003061208b448240d58d4e3efa062c005000601c4036838104e502f60018373045a0c6a031c1450a5900fe20d816f04f1000e1de800502920ef41d680d50932000c3ef87bf062e1f041a04013875a43b2001c03f0fea076424c80cb03de000c1de87e901ae0014009848b00c6031428280bc807f1fd40ec8499019607bc00187bf077a001400980631c861e843b780c50a3600fc2aa40c580e601b485d8c1a807f1efc3fa81d9093200140318e430f461d1c0018153019607bc01f804b00da130c1f080ef0dd1018e01f80030f7e018c3fa8371032a21aa05ec5430a36054201fc003077a12643fa80cb00e201b40f781d9182205b467d801382920012001c07100de000c24c80cb002607bc690401383b21fd2001c7f503b2000c05e80c50dfa202c02581d10f361e8439586c102e600fc03d86c70d921d3475b8241047a004c0f890cb025d074606a88170f7d000e37e880b0f7e1264031804b019601cc037800303de34a41b58d2304c6347c0f881d11c8638fc76941d19dda1fd2001c7f50f7e035402581d503a2000c16282b9119a1af472146fd90161fd40ec87bf01aa05dc37e87a3102f390c466480b8fea076424c80cb00e601bc2c881ef1a511f6e049808f1a351efe06a849900c61fd4065807300e201bc3ed87bf0fca00140f788d306e2076443e81551a42164469447bf8f7e018a3edc7bf12311f0611685b30fb50ef606a880b0fd2149440b866b000a0ef411685b3100d0ef624c87c10fea01c403681d907791fa603180050712126429646518bee22aa06ac06301aa194475f87bf87120012328c0d500c600143288389102e05248d546b3844a21ca06ac0d500e201cc2d485fd11ae39241dd918d21110ef661d826e81ab01c403985a90bfa390c3cc8e4501aa0eec8c687870fea390c3d086c10cda126406b80cb00e601c403787e90f7e220c0aa83bd03de15240ec81771a4234a469586b31c59035603880730b5217f43fa8e430f461d1c3cc8e890e6619b42c5849900960354037806d1c921fa445783d3110605543c98bfb0696356c32a851f099a0dac1ec48af80c60dc400248a183b2155224cc06306f61262415c3b905591266031804b0a4e12641c788b68933018c29388a10a4e012c434807100da126468a826e8933018c293804b10d21fd416f826309321d0c2d788ba8933149c0258869093220ac39587f11d1d20ae02588ab00961fd4039807100da16cc45785a9117617f448b820f042a09bc17f882a914f0bfc0cd48a1870e212224cc04b0a4e22d424c85bd115512662938063009622d443487f5070e212424c820f0452297c173910b11751266031852709311fc60928ddc8933012c45a807100da16dc1378499115d1f262db88fe8f6b16c448c46518cbe196c03980710b5512663cf84988a570b7c0cdc3b9016617ec15a4063800a018c0a48ec080c7066c3e0852700c5066e0028169019607bc0cd87f501ae01bc0368cff20be05240ec8d250a56234c28d854911d114ae03781d91a4a01b40388c21032a1fc41b1905d0776199c7c540638f921094031889117b906561a4865080c71fd4424852b03363afc025819520ce1ed40318868832b35cc0ca489182920edc28a8663067914ae3e484250336012c2958505114d14ae065852a8f931fd40cd87c91122073c75f87b580de01c41b183bb00961ed44504891832a22446b9c13f17b922460ca91350a2601bc03682c0832b01bc03681948f93012c434819b1d7e1fd4037806d0f92144c44881cf032b06545f391349123018c760884880c719bc343879b0e5601c403683110652018c71647c9809621a406a807100de374c6a6834907a63832295cc6903d9066e83c87f501aa032c038806f00da0f4c44887c9232614ac8cf81ef03b230840cd83491a49224606a83d30fea012c6f8807300e221a445d88ab077e35cc4484df180e601c46f8804b10d222ec45a83bf0d461a3c33e8891912222ba6f8c62b1be2012c2d888ae9be3035c06a807300e219f47b2488b88763262443cb130cbe3e723fac7f5110e00140a481cd111537be14383a29bcf01748a64b7385023e841d08661063a1e947be43838a0a390218dc00506030e2c1c1837306aa198c32e86610636149c2948de722820c045b9807104e616ac18483929bcf0e0c33191549b9f13c427b85469b9317dc83f4dbf9cca1bfa09ac5fd122d009e01a80271a1604d444b4623812e036a229c6230022114a657c08d012632ba6dec3ab07392b363368acc9b7738f428a4db78a1a142c01c4db590be137c7be4db3819e1522085c10b18c51eb61d582810f5936c60d1850d0245)) (q (ReplayFast.packedGroup 6 0xc5612785a504e20b7c10788d682830c540a082371169037e06f85b30b7a186c51180df0b6616f430d8b810f82267c4858b25177e14fc1ba866d1c860a5c3cc83bb1d1222047e58b9c9217037c2d985bd1c862e743d18747123e3a5a3e0c90b0c371a143e0852d01be16f42e087c10d0a093c59e861b06f60d9247fc31d079633ac85e47c181be16f412785270f8223fc1ba8a5f06ca281a569c663091610f47c84a5f86ea1a0412789b70bfa39241dd815d188123fe3e0866901be16f4293824f0d020edc503894913d214fc72187ab06ca1e641dd83711d120db440088ff122a284a1dbc24f0d0226dc2fe83b6936f093c340802d1c12169c32f8797090a14521dbc3b71c911f0629380df0b7a28bc46680df0b7a446c340802d171a26ac5988e430f461d1c74b8ba9077614140e688ff026e1f02494c429097122ee09c803891530f2c454436d863a22ec1b648018d0213f432f866322b20db4224814f0a41173e1909174876f0eec09ec31d10021f2c1b640278d0204f41db8315005a009c1b8824f213d037e06f85cf16f20c744948801176e0eec14b492983422e5248fc3bb0025037e2e787e301bd2466247851486cb1a0429f80a10f5617f41dd8364922b449477e490b8d0a149c1c949058f82145247fce430f421b04336911b049e00b40ec8e2d05be09bc03a808102ee122c0a78bf691af38ec1ec415d9a6e058206fc5cf01be0f2c00985b7119a2e4206fc5cf0b6e235c2e780df06f6234c2e7815d11d326741ef83bb00262e621efc1d907b61d143ce8e4316f9057612785cf063a05741dd88010f962fda0aec3df03b20572469c8d30776004c58740df8b9e16dc06f88d796362ec42db88d70776004c5c848d79d3a1e8c3a38e490df318bc1ec40df81be1a0418e824f06d2053c85983bb11a6093c0ae81d907be2a9c74b900f0e8a083c37c8271116f01d40bb43df9c923a7431783de82bb267414b898481bf42cc1dd85c30d0a22dc85983bb049e1a0418e836902ba1a1435483d10b9e00b488d80870b4a09c43da830d03a6033c2a480df17320a5c5b548d396460a5c58248cd87960dd485948bb8f96415a2e7c5cf1439115e1b884568b9f16dc50c88bb06e2270c2e189f30b6e286445d837513c60dec4a181d90d020c7421a8a0d140214143368e430cca1454716879b0aae15ac09282e70c5e1dec50d8cf3136e173c1dd82771b7922ee85983bb14420a5c50048b78c360a5c59b44579cce08ac47583a9063a00b4340824f06d21dac06282371ea645621b7c31506de115c0898368916b45647a9916a915f1c8c84f414184560502455c53f0141115e20f845691070eac8c4487d89461fca1fbc14907ed21264248c0713e521267e888490b7a2d22435c5fd10d3083c48b48499fa22d0a421c7bf0a2920fe3088fae905f0ee47ad40a382aa028a30dcb5517e62d9a180c61b0c3a036a0a2c14506012086091881d920200e2295cea90cde083c2958e2c9037432c747820f024a201a359c3170d651536207854d0e89205e7b086e89027122c1b4480b85760712403cfdf2212066a3fac24920b10ace1dc82b28fd309c4136805301f703ec04447e58f963f923f1c1491a151f7e32f891e8f9f02d425d4651860e1942001c0031b751b5e00186d68c47000c31147c9800636da3e0c00318f11efe0018d028f6b000c67a4133800604ca3cbc00318b90406001810085cb000c172476180061d823c1c00317e91d560018820846f000c11b46c380061b0a375c0030dd51d360018ec88e97000c3aa4451800611422d0c0030b411bf600187968dd3000c40d46e780063692372c0031b0d1b2600190048d8f000c6b346bd8006210a35bc0031f1d151e00185468d6b000c6d4465180061e0a2d6c00322650bce00182f28487000c121442d800610b2200c003080115560018ba483bf000c0ef44e98006404a209c0030825130e0018ad28933000c7b4448b80063d72213c0031bc5107e0019140882b000c7f842a780060a9a203c00320010fc60018f0e87db000c78843eb8006398206dc00301b500e60018038877b000c71e43738f960d9a1b5c317070e3f5a1a3d0dd156d0d0600180b31fbe42bc8c38243036d0cee2fd8eea856717ec05982b281c317d4070431b800615942528f41050e0c6c6db844519310c6e00184a50aca3d041438fa5032a07441cb84450862359a120c3ab16e508f621781d58886035a0e8c0031f3a12942f48e7b09ee373c36182850bc506560018fa503463e7425285e907322fd42f18e5f09ee029605284bc82af0a04854885e82a7000c41f8443207d010e1d680431f7505463318fba825f04bc1cc8fa4825f17b425288270bc615ac79640ef9f3a197c077411d8a0a3e9a077c4a5104e0e6429b40e9800636dc35a803881bf1b9c7de85d70dc9035e0018fa5034620ba065c665018f000c78f40c580060cea05ec0a70f5901ce2f6904480e309fc0598071082a107c7b3407180060eb45d280390732422a037c0e702ad01b600185ef0f5a0a042d085e28097390c599401b82260582002c11d02c1000e063801b0096000c44880048007000c1c08004809710d475f8003018a0bec036838106ea0fc40258a5f109221a4872865080db3afc0628003061202f403687e30b861f3a036c04b018a000c00d807100da01bc1f583ed19fe) (ReplayFast.packedGroup 6 0xf863ef909122d90f7e1b8822d1f56144c0bd425384a616dc8344253951216ec554417b845a0f82050c1db004e028421d8c99000a102421940a1804e110405085c30b6e009c64c817b04a62d741fa8e4907760f7a129c0270142170c3ef82531fee1454107830f024a3b84646866d168105ee01380a10b8616dc0ed89f5193200b43408563049e35943ef916b04a61b347fa8c8f006a008c23080db00060b4477d817b0b49028601380a10c37110464c40a1804e02840ed8a6508672fc46e4820f0f1d02860508441004d02860ed84330b762d7c5b386071d3a02843cd853b0ef62d241828495218110ce0ed8433004e288c304c5f71b92226409b83ce89c732341078898885b00b42fb8dc9026e10b2219c1db004e158c00287df14ca45ac1298433041e1e3c28a40059aca1a0412786cd09c621740168ea51e1a00122b4c7c90a65111e1178221007100162b186810d9a169c22f800487c300b42c289090ace15a404340058d0221740028bf684a7158c340802d228e111c219825303990f3e738802d0b02197c32c8904878710c45ad41db83b60f0c01342cb85120b2c5ef43c3886e17c42798b4717e232648b38c13079e45bc1e143cf8be213021e1c0b5054a37aa1e0c50f0cc9076e37980270be2076a080c749005a463c487810110e90a5e89b854883b700b473884411b9216042b48132839313dc27880da81ab0c2406a4159819e07b206fce811d0d01963b0826e804f0f841e780651646009c4748a20804f0f8403280270b76149c5aa4065804e0f8414b860901be19ac2dd86870f421e8c360876f0e8e07240ec8e971c5a01941dd83c10786004c7c488df1142056405041c98392261206fc609052e009c1f080df0c560d1433585bb0d0e1e843d186c10ede1d1c30d81d91d2e01941e083c31402202429f88ab03b6228430686d88c37186c4c2460987c20f3c4f183cf11a5140617f812a852f18843048169004e16ec1f08635039314fc33583451c860a5c455879903b60eec1e083c30c1a163474480130392148c46f85010eed18d62938b368c43182401383e1068a05a4500861b8a7e19ac721829711561e640ed83c1078618342c68e890392148c28088090eed182601385bb07c20f3c2938af688af36cc67e402787c2009c5d88b77052e0eec5c8801314310f8601385b307c2289c7e88ba087c30f842e085b3004e115c334880d0c12076474e87a10d821dbc03286210c6a1eac30d80a08c6b14ec29f86c516d918860ec8e9d0f421b04032876f0cd22034501853f052e22ac30dc8a107820f0c0ac8e2c8c13261c14b83bb128a004c4c744578b660f3c0138b070b660f3c013829713ca0eec0098b1087c3149c1f0444985fe0a0421f43e1804e16cc2e08b5d004e16cc2e08b39052e0eec4fa83df80262d121e7c0df076f0e9c1e5860886f70ecc6ef436f8aea213a1b6c6a711aa19121b2c5050cc90b9634a9178839b0ef4364417f832205fc1b4417784fe0ab20a7c3d101b5050621c80b11f3d021e0a588ba80bf354c0b78c6a80a3017c89f404b8c7609ba013c0df004e093c340802d06ea0c2417288790b4a014402580870f8a341437a8232810f0dd418485a510f201441278681005a173c30d8083046e0f3c38880da809701441ba824f0d02446c043836f0f8a08ca013c685004e14b4013804b049e0dec0a0807f06ca04f654085c1152101fe54685c1154d01d68ab8c5a804f012c013852700ea0edc22b89be80eb01fc013c04b004e115c4e64027a2361a04016802715a62a8428281cd0f2e1992025c24f00ea012c440813d160a1704579404b80ea037c340824f0db6012c0a78b0516123a743cd89df0ef626dc2fe80a10f1a14ec5fe8b02829f012c03fc24f0279012e03a868501be1a0412786db165a2c34591804b0f361dec1ef89ec80eb01fc34280750a5904f674e87991d12391433482970f0e14fc1dd817680eb01fc06f80751d3a1e8c3a3813d077618d4724413d827a112474e87a30e8e1e8436083270d02093c3dd83e105be24fc4ff831d06da14145fb8915029e22dc13744499d3a1e647448e450cd2112209ec24f0d0204f2224c24f0f0e14fc0bbc5fd1c1234042248bf7029e148a03ac07f00ea0eec0bb87b907b61d143ce8e43141505de1dd80df02ee18844c581d919e604940e68b748c431a0412786db1c861e6c3d1877b0e8e3a5c4d383df936e156c2fe85cd092a1c4a0bbc3df133901d688d807f049e00b431080750102122c5fb814f10021ee45058e430f421b040bb894c900301fc127802d22361884040848b17ee021406f89b70c2e1864823462180fe037c340824f0db6205c3dc8a0b049e1a043368e431c5a1e6c3cc82df0e563a241378801041e0ca432a830f17ee19940a787cb0a4211243108e08902f446c06f824f005a2b4c4db881716ea10d427985050b32124a40bc681005a19b472187991d1220043328797235501fe340824f005a0dec2e7807f0a4e205c2e087df191e04fc4ee481786f6093c34085cf005a1f7c64789e3027f04fc40b48819602170459143158a0a245203fc0df0c360eec1bd8681049e00b418a818b030201fc1b481c50576122a3e2c033063e427a3e0c4f30c8d186e1bd824f0d0200b478687c51a02138c30c80db0ec2020c2d2414186f6093c34085cf005a0502176c72505d9))))) (q (q (q (ReplayFast.packedGroup 6 0x5ec5008e3f0f32391450d8a21085b18043c342c58ada1174214850b0f2905ee031817b085a10ca0ebc52700c501fe031852700fd05d65db85b3177d01fe03f8063000a1afc0ba843515aa074c3fc83ad034202cc85781b50d7a13d40f7417580c610d4337807f0d0e1e8436087991d121ccc3cd877b0e561d24381817518863aa4538812513063edc2bc8b9482eb01fc337806308da271c4ae8aa5152a16cc2ad8155153a3edc092817302ea075c2a785230a3e19543c98351058a133c22684c70b991d2601680630d7e1c460a487bf23551c0e2bf86be8deb24847bb89068d7f1afc219817b80c610ec0bd46bf80fe1afc4f4807f000a275c4a481d91d7a28ba36cc23706c91afe03f800513ae252435f8a1d08660e04031802d086a284c5038fb70a0a05540a582af0272335c20f823710c11afe36c85b711e5083613f820c891b12341de466d8bf6130425c80b10156127426186e4886701fc03180050cda16dc2de86bf08662d1c4e24433800a2d1c89784328cdb10d433646d9944616cc50e46bf886a28344e1863513a519b650989d7139218d67db81251885185e67c80da891b09fc3fa42ad89b2189203fc06300fe1afc15682ff0e0613cc30b8712855b018c03f86bf005a1a1400285f505fe1b644878de5091a0ab4113821d0c6a19b474084350d063a1c00146d989e6018a35fc06309e645cc03f82ff0e2643d401685f5086a130405580da8cdb149c0a680390856000a31ac4f30f860bfc21f86178c8e43d478a46098c7e0c4c06d448d85fe17d43cf8229182632541568e37121e123413742ad91f238dc156452b877202b4492422d89e608b222fc487084501fe0e9806300fe0fbe2f984f3086a1c4c2608419128d0f3e0d186be876b0c946d8436d861209d413981c305b60b641b6436b8292210a03fc1d300fd094e0578c4a845b10a422e849280ff018c03f802d0be613cc21a871309821ae4249845d1ce614147db814b093202d42cc90de83770f4c18b83a91cce3de41ce412387162f3203fc06309e617cc21a871309821ae4249845f1ce63edc2828055125e152408c40638246018c342839300fe04fe1168a2a824701fc03181bb03a601fc091836b00fe018c0dd81d3027d06ee00283b50bea1c0c11282ff1c6e0ad4137826d070e013209fc5bb0b8201fc0318a19024717cc2208dc9228604e41e740a7877206742aa81b71cda06cc09180a707de414c203407f827e06ec34288490afe06ec031807f027f018c09f81bb150e16cc542916f027e06ec4de413f80c6094c295868507720bfc1e48005005a02cc0cd843f124a087471b807109d200d4217813f215e0e4427b87688a57074c129c253044606ec1b5c06313e616cc4fa42538a56094c335836a8a57094c2d981bb13e5094e00280630376094c2718abc84a7292c55e90e5169d06ee03185c10b7606ec1298aa322de449a0ddc5bb0b861704031852b175a06ec2bfc4410c1114ae03181bb0a5616ec2e0800522de2b6c33786870f361cac2dd85c1000a2b6c17f909d033514ae0e981ba844717d42208c12837706ec031822309c719bc1b5c4411b92049427142238b7600144ea41bb80c617042dd8a18827b08a40cd407f93ea16dc4fc406380c604f4342836b0a59018e0318685027a01fc0dd822310920bfc1dc802d0166066c492821d0db213a2111c02d0bf2088c8b28e7109d106ee03f813d00c61a1401683c91092158c2fc822322ca24cc73885810aaa00e420a81bb0a26219203fc13d0f3e04f403180050d0a21244e783c913ba27cc17f866f00c604f434288490d0e1e6c03f83111d5214ac2bc8a8280ff018c34288490c5604f414589c71096211c2bf807e8a570eac2fa802d1d52310c1078125055a0ad428a827b015612dc323861701b506361dd8d8a827b018c342813d13ee212209ec063000a074c852813d13ba44a44fe413d83a6273a031c9f700c5020e116875880c7018c2e185c1000a2b7c041813d163e06344cc81d90a562a943598c008a5714ac50e418d9c7e1e8c3a3879b0e560dac55290cb1d1e083c0928807143904f603185c30b820ec41458a1d14c202cc35e8b948107018c2e085c303a62872031c6350f3e18d4041822501061a1403186dc810719b42e08635000a2b34343879b0f321cac7228083041e04f46468125031a17f438890b90dea14ec62d4711a1962b8a37acf892171063610e802d044e0ef48aa818c827b00145378a7b00fe39fc09e46d9885e237437a8f66831b0bfc323802d1e4616a412681c8810718d4002866d07560bfc2fa8685055a0ad413d827f0db2063430b808321b210bc25c906b0deb15140154083805a02c41de84150b36036c041826e831b0bfc1d585f5055a09fc15a86470dea141c3888275096e063428a4711896e062c28a46f5805a04cc05884b700051bce7ca8c6b08f2387236cc391009a09d2336c3c90c6b27dc0e990a50b820014310c9d30c17278c8948a208aff0efc6c0857f0f5516be1df8c2c8aff182c71f87a30e8e36042688ebd0b5e07044314409883e1b721efc25b04ce0da20edc56703b50f062bf83c08787033c18641db8862400a050c05700b606e2013c5630785001601381db01420f7c21d8c9902f6001420485b7085a2712204c02707be10ec0bd81db014210b44e443df8142076c01383df04a6) (q (ReplayFast.packedGroup 6 0xa0c2c685a908ba107c1da819d0b5239cc06680b5179e121425d42839ef2444a116c48f0bb1005e43181d3002d04e600383af108e2ed45318ae117722c842a98e26802f00f443183a9062e21940dd83870dba0abc1aa8007071220042c5846d027208b41dd8847073a09dc43a85a908ba021c141848904de0c3406e8a3106ca07ac34c87bd1b1235fc6118d2d0692005a1b2ca2913b228b4518855b1fb508b601e880110c60d541d4831710ca06ec1c386dd0272052c1b28667055e0e24289822d04de1ae42488489097616a42c68cd2845b07ac003878510c21c541ce849504ee12646938d59045a34d243ac58d19a6311c0d2c30503490d9611b836503492196126910290c706ec1c4803d0d520ea4765442b8856021a430d0091ea9213e06c82549093052436e478582063d543c2830c908f2c8457083bf1771210e06c8e9321f90ebe1d78bb48933211c4218499187a2bb40aa8b88908726944218c2d1335211e5c789ad02aa2bc2421c9a5135218044d6480183760e241c3852c88130d5404384088f8b404444486428f7f0c1460147ab80a60222374c0531ca643dc04443338ae60cca2ecc491098106ee1d481ba88af43ac22b415982b2339a2eac4c10b5b410c25f45939eea0c3408184c08667031c19980990f1d163606c885d21a515b66be854883e7163c2c68dda837706ec0f98891037513ee06680cf0c4d0cce09680c70bb217540688332863315b418c434385a20c320ddce8d03750cf613a85ad04e10b2e7ce800682eb05d46a8422d8af611320ddc343067a399c1158225043e00f42928355062e3b041de8139045a1244132864709f606ec16582dd073913ee06386111dcd08b67608e67043e0d540438343067a089411683ee867b0c5c19e8139007a0d0c29286a91cce089410f8355010e3b2c0dd80d90a92069425083048993001c50a449995de0fde0aa8b8a83af10bc0eb434386aa164c1fb84c9007a0c5c0dd8e67019a0d0c17c821f09322fb413944c987ee00f418b8e671d8206ec10f822b0272021c06680d9016a069427d8513094212ea24cc6e90cfa14b21e1c0d907851086217887d0d2d0fde733821f0456126401e8317006a0fdc074854909ca072a1fbc035034b06947e443af977218045d94381946e3892106c45d00d505d60ba85b70b7a2ec2041c801116100f6041803c82f715c4106403d870200f40a4817a866715c43c782010c4d05ee0bd83cb06aa04e43df822b044a087c1c0879d04ae1322106c4a31e8105ee1fb8843070a14943418139075e0d543df821f07020834215817b0666089411587ab06ca108429990eb0f891eae06587aa908704e41d783550f7e087c1c0820d070a40d442182c5142913261fd863f0992224c3bb80e90511210e09c83af06aa1efc10f8381041a0e1422e817b085608ac11b84230946001a264c4c907f5205e34886b9126e123c2604801900216c4403cf89173120064628ba08feb17b43b3410b8216352a3f8c4a31e551f7e2f6901d018d1f1625c84bb0d2217ec38a8eda8f7f0e04733469b8bd219320f9c1f302921a6a1c2c3f707091eae1d78bd7202d132664e84c88f432f5c16a479da17a0f2c3cac7cb06c51d662f684be870b0e14041852c870b0e141d786e28e9305b46a7438581060e1429643e98e920fa224cc4990eb116463ca858f0b2238823cacdd50b1a37623c9ce650dcd1d9e3b385e08f1f17842f1809b018d1dde06681e88e930fd43a443fd84e6303c1fe476f855a16a238acc7109750d0e806808902960d0a373cc730e2a430c635469b885e1b9a0ebc1d7018912be28d8e20870b0d540bd869b070a0ebc18b8e671d8239dc115821f0272144c5eb820d1faa12bc2508533097636cc05a46e986aa0c5c76086e90cc215b42b78759810e0cf23aacabd0b622aea3a4cb5916cd1c5684c846f18c91c468498e228e0738842c88dd8895f12bc87583048dd3144433243e987d22d8a0e3c20f053102562fa8099012a071c1584177806e0bfc3da85f5075605da373c1d706791b961078bf08d8f398c01546b7828e04dc35b46c19bba3e8c0a38137092e1ada35fd0af08261f0a35eca5911c51ad611288a68c6b04dc3da45ad859a09522d5d0cb0af23a3a22ac21f045611522bcc20f0fe115860ec89e883af198c0eb455f8d0a2122004c0e50011020e1d7808282af0eac0ab453d811e32ba27fc5110ea9044608884fe8a47032435a44018e2a1002290c0950dcd133e2fb8bda82a740840a944b5896a1b1a163c2c7099d100e20186e48a3f413c2d644c78a12145222ac19d0dd111364f181d9128505161d5911281070e040418144886717ec0558bca86d7008c058805d1f3d0c66211865b0b5508ee02682b4841b021c20f834283af0c640438901093105ee1c083af0cc6142428380c4824f08a417d827480ff092410640639dbe3f4a003c17b000a01fc2de800700c610cc7e88ace80c7018c03f8007005a10d41b585bd000a274a003c1d702f601fc2de8063089a10d409389591886001c4c6412780c601fc2de85b702f6113421a866f0d0e1e8436087991d12391423684c702aa049c0928c4302e6271c2a78ec3154d049e0aa866f0a2a3edc27e8a971726237c46d851f130614847548c430a7a15842af84550092049c11d44c7952218d45b5444d80c600b4388807f0b7a) (ReplayFast.packedGroup 6 0x166e8b883ad004a10541b891128b3302bc62b45938f2612e2043c0870bbd16363548f628adf128c01c4303857e1a14354856e857f005c016427d89ea3aba016c0070b8200b41728577057e0c0c2af80b30bda0bec62f843f04fa10d48c38341094618d215fc58d0d4e0afc172458d8b8215dc2af80070b7a0a5c54e8a5b0367439456a4131833a04c40d9456f8f8e0b922b4c4ff0111154e0a3837e820b0ef40654085810a041225dc49d097513fe07e8eae8993072c7ff828700710c06180821e827704ec1bf44018766198482885730ae21bac2aa8e4b0ae615c433085ed1b161bac2ee84be820b02a418384f50209087e2f68fff0bbe0c4c10f423d880215520a9c5052042429414b80f79f3a3e9411e81a31cb603dc0a942e5802e0b9426485bd142513262e0857705ca157c14b8006870f0eac140841f09fe1242172c00705ca18442b5891316260e1c279864705be13244e88553142e442c10a89b48aa7436c83a8aa08993132400382e50c2215ac58989e0870f001c2b58b1313e10b962d9802d0992001c2a9856905ca27548948ba085cb13cc2f684a501de350473d84bd19fa10e4066900901ea10541728387222515a626485530b6617045ae91291579154e2d989e489ff05ec27f45218ca6141448080d689ff0c943da441f87560a04095892d02f602c428f8e93083d1216496848501621052198ce2706621c7a27cc281222507560ea81d088030a1c28f423d8a0a08f473d43038d4e0c0c487918f09e213dc30a84c3080113262de85770b82001c852855f052e284a18bc355070a17ec2648355062e0e141d884ef09ea130c30b412385f6048a264cd410cd9131e2fe82e881df129442f81570cbe03ba24cc2811ef636d47f984c2852f12942f68435052e0c12039c6a700e5124614082e90c3a444a246c05b09133c040a644859ef63a9c095445d8ad61b2218dc5e9107d05de6ae831a805f00bc0bb407f8ade01fa1a0c3b9068111565cd8d3e8857194c4104421826e13fa088c067022105060118140832b005c77e407f864601fa097c52918d101c604c807081d340ac07440ef832a04bc077441f81ea1482209c2770da510262f782811efa0c043b343b5882615a21d7c24718550ea632f86b70a290e262638160834b0c741d383cb1fc207ec0d24387850e12d2053c415077a00e428980a686e30a1c2744365894a217a16bc4a516260b5c27d84d919f90d26273800683ff105c0ff433f884e130219cc1c905c908ae7e190550bc5087e24f80da83ff07fc7ab41d78cbe177a062c0c5159619dc57340c58cf219ec5c1404b9932001a00bc0170fc60ea400b8897043e0dc475188eb062e012c3d0822b06aa1f2473b8115018a128429981d71b6643ac3e7404b802e0ea44758897043e0dc40258ea286330a0418c43358dd209ba157c0c901110a0e20d8a66844b10f47db40b59f3e01543f080b50972033c6af41bb8d02093c36d41a58f2a0e7a0c4c6c30bc1052e12b864480cb01941f9413f807212a43c141398b2609d2043c4e505ad019632f917a80970ea41aa814b010e17b4210403d83b227aa00bc03d0272089436e8355010e012c18b801703760e24400813f0e2500f6032803d03760e1c18b835510e6052422a9086827f1a0c3254065809600f4032813f062e0ea45f0884309be139401981a4827f062401e81bb0712005c032861507520c5c88985e90bb60a1c0258e370d2e18ec31c813f097233f4115842f201212d450a4189807a005c2f483a9009644bc34387991c8a1e6c38c8065062e185488985db050e38dc13b85fd0d2e18ec31c813f097212f467e820f045610bc04e9009096a278450b82991c4e26ba09fc26f0d7212f2032c01700ca012c1f7406583760e2401e813f070e0ea418b828300ca0ce410f865308120ed42644065837600f409f80170312012c18b83a906aa1b7403282af04de3dd42898f3d1fdd0abe71b82ae80cb2fb442180648313099c37681890db904fe00b85e903760d5409f8339043e08ac1318647000612b42f18285039104fe00b85e9027d0c665eb83a2827f1b741d483552076052c3c780c7050e177c25180868097005c02586b5009604fc0e9404b802e04fc00381bb07120c5c1d483551002012c11282ff0bea04e436e82b500aa1f0424680870856166c2cc831909422852025c801002e04fc18b83a9007a219419a861922263de436e85f30d2e205c0254335900200f418b813f075221942d4845d000e06ec1c3828306aa0e2419a8339083e0ed450a43359002005c27c86dd029602d40a2c5f309e6226a09fc01706aa06ec44e861112260a1c40084f9028a1b7409f81bb002e18444008849028b098c3e0413f829610ac05a833e827309fc0a24017827e005c01e8863000e06ec1c48a370272051413b833517862ef45da8b2f15de2f1c33885ae866b06ec1c4801702ea00f40dd8389002e218c09c814504ee001c51b833506920d9435983af077e27621d7c671185a28a21b2cae7177619d42d7434997662ebc570855d1fd23acc4764145844a0c5c01e814505e23c7219ac007164e16c45904139800e04e40e98a2c827304e400381d30b622892198c53b0bfa221a157c24522250a0e85f8fc8802f005c0dd803d0712313a00bc1bb002e0cc419a825904560ce44318801070e00f41aa8e77217e))) (q (q (ReplayFast.packedGroup 6 0x83c10a90ad166d018e33a80630699091e6df8cc2803b0074157423b97a2332c23b8cce840b0eac1408f3884031a6c10241ff800a00920efc313013207242f9859922de06920e2c6a3101d041e083847108fe306a0d2c1fd002e08ca0bcc5ed06ca0b5a098c3ab0aca34bc1408c1d02f6147c20a82dd09f104a610a801714e9046627d81ee820f369c23c8c1881ef03fc0dc40f59afa339a041c46908ce033c3af407d8576119a030c0610a5a19fc86e807d0c721b2433b8083081219840e28d0116b6118442e40838f121a4c348867f0262191c28a87e90dae077c01a832121ce1f2c14e82730ed2013472980cf095501f6030852d0cfe049c03e808301ea0134296867f02721a3a041c07d0a5a19fc03080830252013c4738812810703dc026852d0c8e19fc28a808304ca0c743d681fe81ef14b436b80838a5a191c3f4851480fb049c030852d0cfe01f404180f5826e0c7484f40838c8e020c1dc87e501ed020e86e86d704d61ad407f8f5501ea1d3a03ec0610a5a01f433f801b20ed01f603e80610a5a191c33f8131186e240401c848b034a0da43e58fa080fb01842968647010601f431d80f7a3224472041cc61223901f62a2812703d614b433f813100c2191c86e8c371202185c01c826b1dba0b3c1a1830d020601f459a817880c3018486e852c80c30184296867f0496091c09385fb0d1e1a4c07b808304be096c11d40f78a5a19fc07b8147026e144c38a803881ef0d04329844309d1020e127852d0cfe1a3c3498c370106144c28880f721d6041c3da8e75034a046418c41078bf6093c1258275086618f43a685ad00aa0a7c0a685e3034903de61b852d0cfe17ec2608055029a3b5c2458fa10349020e127852d186e119c093867f048e03dc04186f3020e089c3da83bd0006069425b84ad00d9041e12784670de6091c296867f0d1e1a4c1258275086634f43a68107077a143c678410788ce1bcc28a8201096e01b40d2408383d6020a07bc52d0cfe03dc28281a51039020e2a28083166a31b4688817112e901f62a281eb20921ee43de871118d90186296867f024e1a3c3488061009a01f4083813989b6386a03ec061009a14b433f868f0d2201f4083c613209501f6030804d0a5a19fc3478691048e041c00184c100fa16b2083c24f0a5a30dc09381eb00c2013433f868f0d22091c0298e530a1e022401c84bd1b66041c0d284a50272020c22685610b621fea041c0831b4104e660182f680c314b433f868f0d22092c123812700c204e42f2851304ea0c340818eae827319fc3478693049e092c27b861703a6421c1b9865f07321fd2030c24b048e049c33f868f0d2201842f285130271018633f868f0d2630dc09381eb00c21d2c5f38949128616fc49e40618cfe093c233824b048e09d418680f5020636cc03086f30886143c01c8107034a03dc59a8c6d1a2236840b882f79a2233845f48da0858f136431341a586423a12093c2c7010f021c093825b1455049e043873d06ea049c1ba86ec827b0bec09e406180c2000a043c08706ea069412f879c858f0dd43ce41a586ea1cf404381a507960dd41fd876b06ea24741fd41a581020694123846b123106962478002810f1cf41ba80870d02093c2d2813105f609c421e8232810f0dd4043879c82f331b46d08dd71c4a387c07282c6810f19040bc82470e7a0dd41e583a706e6196417b837505f6069485e8f0711521a44184865117ae129c04342f7828e144c09b803905ee0c1c1ba86510036116c8ae84210e9a124a320c73d06ea0f2c1d383730cb646aa235c65b0c8105e61e58178870304b42a28a9b070105e639e837507f605e4235876b834e42f2235ce6b11ce1ea42358ed082f30dd4465837507f6058408f817923551d2e3b581608e7b425c296472385ba191238ad187063a192a37ec419111220ec25c46ed887632640d246eb8be2420c8b381db00711ba62b287668dbb22cc0ed81331b91166e250859a8db70a446f646cd8aca2c4a208c67f0d1e1a4481e90e30ac6093c36687230822111a1b9c31d06e60e7a36bc67f0262191c119873d2241166e285906b21d614ca204c6810b350aee47382ba817b0c747bd8fa107a202b420482fd01791b2612786b4815b15c40ce80c70f6a02b449644058d221a542024087810e0c1235bc1471bce145235acedd222d1ace3e58fcc8403194c4808200866717b41998618844b051c11243339f4a067c1994677849e44b43e58fcd0c8f19fc320c65f0cc622ba31dc7cb1f9d03de28280f68c7319fc127856b063a22ba31acf6109d110f61278681003e020421e909f04e2198c890413b8766078409d4237949e0854546417f8d02198411b817f014118767328c7d097d0d0e27d8342805f00bc01c46199f3a2c4c4138db30dad185e48081948bcb016c119459ba1ce044c84f43af863a0eba0c4c5e90311137e3c785e509be1bf227bc27104ea092c18fc30d1cb23112181cf3d097900a613f802883bf1ed4405874a826300cc18f8247213d04be3208274804b0c0c2cd84f30d0a14b417283030b36009431c880e804b0b9415f80070606166c01284f709e213cc09884ad043e197c0974131875a17b42ef85e30626077c098813b018d17661d685ed222a16a411e45af8bda128c494459b85ca0afc00385a90bda44542cd83028b5317b421784a30971) (ReplayFast.packedGroup 6 0x9ec15840ad815a28920f0c5fb084e094c35f40ad815a1af45cf40ad977a07940f08ae707760f345e08675015a2ebc0fc8bbb1fa61ebc3bd825f04ee23b42ab8b5084bf302c0f2421f884e1f0a0fcc5f905021ba2056c3cd03ca246c0fc85ef05021d9c3308e6d015a28920fccbbd0aee2f040f08ae70cea0f341dd81e50762246c5dd8bc50ab63f4c61687af04ee1dcc3bd878d092a0bec1c98f1b084e083c2be84251e3104fe0d1813e83cb28945cf8b6f03a614147b0833283c30dd402090bd076e0e040d08a2483bf3be47b641bf83be22720bace25095e355a0adc5f5105504ee09d8a870b622a1209dc5bf0b722a8a072c02110a1028631684ec805b2bbc0168ade810f074c020c041063a058c46683b7002e3f8414282870796425c04385ed024e078409d84010aaa177c0ed82c70b5e0e4a043c3750796028446a83fb00820dd418e8163119a0edc7f082850a06056c2ef808707e212f407980e482b70b1c27d80e48143425c002815b014228520adc503060e0c740b180411fc20a141f680e58bda33f2050c04106ea23341db8179010f197c32c853311fd01061ba88cd076e3f8428190bd0796425c1ea8031053e07e405081e5010e0fe40df80e50082139c6e68dc70d3205d2072c08703ca0dd418e8163217a0f2c1574041802e097c27380051462056c6d18c6f008203943ad807b0d9e1d9410f83790b8d087e50f85b114ad056e26886991b2e318c0e0875b0082039403d86cf0eca087c0ad890d125616c4406421f8c0a183c2e241bf868a384c7128dcb1b4206fc16483c70e761b2c387908f1bae097c2738c6d000a1d6c020851c810f079485e831d02c60dd400b8fe1050a0f2c04341e5863a058c00b83cb059e0c740b18fe1076e00c42ee8307043d028614f8fe1050e140c85e83a703ca067422882d707f2028464c81a485af079418e8163002e0f2c167c377024d079685e831d02c60dd400b8fe1050a0f2c167808787f60b5c79d808703ca127c31142d79fc20a1485e8ce90a62129c35981e50c450b3e1ba831d02c642f41e58257055f0d8c67484a70ca10a7e7f085d7208909ae0f180da84cb051c1de4181841e30e200cc18116ca00142af800709ce083c55f866f0d0e1e6c39590cb0031096e22a81d2848f159460e83ab01de0a047be885f0fe2147c20a8d091f4212642488e4108b90606294897d04b62bf4123818116cd091e5b38247157e0efc57e825b8d4a1f1c4fc424787760df4294831d0cfe0d9c31d8b4883033a5c3a08e451dc600520bfc675069a3b7c74c411f86220efc7f14019802e2a2200ac26b023e2bcc00c8b370a9627bc00a811f15e61a9400c8a7d166d005659e8b3f002a16dc59c411f9682005459c811f0c0e2cec00c861b166d047e00a85e700322cdc0bf8917156e060459e8005167e047c1dd8d1305ce291c076837d04520f7208fc17f122e2adc0028b3f0cfe0c7400c8b37048e159488e88a509ce32648bb822f0442105c08f8038848f05fc48b8ab70302001459f867f00322cdc00a812d0f120df4349864f045237320c0c17f122e2adc0c0817f122e0d1a0c0c005167d05fe107801914562cda080c38d020100660c08b3b002a2ce45a086070032291c10a8007167e096c55b89170b622bcc59e83a7071a41041b68309229e197407c8ffb031e00845f687688033060400c8af3000e2cfc1c68015167216c40808b3c8033060459d801516722d0430385e70ab2228c44f817f156e0efc18889171c4e447c10882170f5e1cac3c88e8f021a103400c417f802a2ce4123801502fe2ce212dc0151672001c59f817fa1ba05fa0c0c01516720604123c5b3167d06065a0818115e6091c2f490dd0d462adc1df825b148e085417a425b8a0221ac0704247802a05fc59c4181802a2ce4039817f8b622cf200ac265002a1a84579401584ca091c4528015156e005c12d401583022cf41238b41166e05fc2fe858b1146227c00a826b802e2a0200ace270f6e1d1c3d887370f5e1cac1df891706223a3c7d683d907b6084410b8e791dca06f41a9810905c61bbc00a86ae84cb091c0c08b3d166e16f459f418182fe18440c0826518a627ba132c24716822cdc0bf85fd148e005c540821504ca2adc48b8af3057e1a8459f4265802e091c4528005167e096e1be852900c1091e1f0879f148e309459e8247167e1a845798ab70ac63e8c17380171502083c8858b40848f2adc00b81f51a2a2a020bfc17f04b62cf444a8e65048e32142568be4848f091c59f8b37004a096c59e81bb02fd096e1238b3f04b616f459b425b9aca005c5408ab70622096c3cd872b0652083c0fa425b848e2cfc74e8b40849715ac44a8e651941091e0bf8247166e2d0433e856b002e2a043508ca10b4e2bcc732824f1ed6225455b85ef167a126c523417f82fe06060038b3e82ff2cec00b8a810b1622943508af31682092c59b855b04b62cf4300817f041e085c0c08ab7062219d41df8fe900c630b43d790ef0e561dec3c8870d1d1e1e34206810d0f15060633e837d049e018413885a7030246420bfcb410d422bcc33e80171502229448b8ab70f120df412786931b9a01842d385cf02fe27ba12dc0e104b5092e5a086a115e619f459d80171502158c3cf8d650b4e291c55b823506220efc73c80630e6a2cf4395824b2195096e0e989ee8497)) (q (ReplayFast.packedGroup 6 0x56e0808577002e050c087813512d6078c0ad801906323a7c4bc86590c0e21a45f7415b86220efc30086ab00c6060448b413583c6040400b81430b9241041c686a1212e19744bc89631302005430383110a96006409681350b223fb429f8e24826b08d471b818d00c504060f1801305f204d4350810105b625e209ac981064224f40f187cd0fa2005c0a189810026156c4b58135042e08440ad8019021a258c1be867f05f20ee415083bb06e50a8600b81431302004c4b5815b0032180417c8d1305be0a82086c6011fd20c4433a87af0e561dec3c88e8f0b9a10340868efe82b704d4107898112d60be400981e321ba0bfc07089630bfa0efc33a8c2d04ee056c49e413592d60be44c080170286078c18f801921ba038409a8962864319cc00a431f83c625ac00b81431302180448b896306fa1f4c03042f98b92074c49e42db8b6200620f1c1e312fd058e08e8006814b058c05241e38b92001a042c1e301090b562b983ae83130fcc0c4421d892e1b72062d12f018901fe10e807e85870ce4556409981320dc2157d17d067d0a9681583b4852b0d5430442598146195416140798e3201e413b8294845f0b5c885410f8026110408742098d02093c45a410f8026186c19385f7055e159c087916f1132459c0f28c3f04120a9425f42098fe617dc3f38fbe821f004c10482af0bee16242b1861b025a0fa432c822f063a08a416a810f1c0e001412b80ad18c21c0a087c26304b200140568bd3021d0b5600c82db06ea0b5216dc8e505ab001457f82e714990abe8018012845f0c7433f822f09ce0f0464c422f94560c743c4869320a21a448418327045208bc0e98e7708820ef476b4209802615fc4e74013802600845a1401393e6004c57b855f06122d4a009c0130abe2d4c55d8017150a0c445aa83bf002a028c294897680270f5418e88ad168627cc00981a10d8a14148a983ad0f8e36bc7b084a107460824274425f8d46097a013c67d004e161213fc37d0821048e349831e81e70bec1c583b101e63c6c091839909960afc3cf8fcf1419048e1c582fb07f617ec62f812304fd03ce17d90bd07960dd446a83fb18be03cc0d481e90a4e09fe0588ffb04e902ae1b280ab093a053a125c24b0faa2862125c5b50b722872110c20f042a2fc45cb4129825228f20fec5270a4a07444a5852703a214947e8899483a3149c0fe81d103fe06ec4cc41fd83760014293822116de2b3434387991c8a07fc4c2896703fa25b2110c1bb000a149c172894283fb39fc4ce41e580421b1a0eac0170285074629380070b7a06ec14b898c837710ec02541778a0a14d47db91251d99050e0bb895d0286255c0dd895b13ee16fc4ac41bb8286255c0bb85b912b9050e0bb895d0a4a050c4af417782ee24ea0d2c611049505de0e2895f22de05dc4ac4193a07e14147db81bf1f4905de00385bd0b6625740dd895a8297010415f41438b8616dc2de895712b62d1c4ac413f8b1216042b38446825f1e240a54075802e2a2a017d0cf0b05008e06880d30c51008600b812f063a008c810813f0a0a07447db8693005e17cc62d80750042015416a852f097d04be00b8023027e3edc35386a300ea01540a1804f224a3fbc1c8812e80eb408409f850503a200bc16e85f300ea1fba09fc02f204210bc28281d505ba17cc00b8c5b00ea115a032c033079d008e2f98fbd027e00bc011806502ee44940d2402383ca088409f802f0be641940c9802318ea12740fe869706420c520fec1fd04fd08860f2802f05b613c42a441e58be6419462d41938be600bc09f822104fe14140ed813f045e409c2f9917b082a1bac0d18539074a12743b08723055d04fe0f28065032502962618d8a80cb17cc252806517fe283c2f1813f0c2a1b0c0e480a485b717cc6984193869a00bc2f981d32042064c18582f9039233f20c9c02f0be6074c1a690210ef2191432681c905b609b413786b9097e064c19a412982522b82190c02b013617cc32e83a50ec20da419090eb0c910da62f982af0ec230a20f2c1e5094a0d362f9915720ca00aa13fc2891f262f520f2c5f30d2e0e5c7ac402f805e152417f85f3075640841a681e501620d94017827f1e3644dc0d1842f0f6909fe1a6902103ca02c41b281a30be609fc13d8039039210bc8354365875614e43318c490f910d368ab802fa0560d3484a902b0a66142c0f280b1005d07961d585f3097a0c0c0f281c8869b03bc00b802a82a306843008beb0f1a09dc24a815107450d1e32c817c846317dc1e58231080610c42cd42318bee08c40588c5e86730ce44e443438882012a19cc0050afe009455241bf80aa04540d5814c837715ac0dd81bf17de00944ac41bf800a001c4a989610636255448981bf17b23af2011c037004608ca0e1c3bf1a25052e0e182db02950cce866872b0e86458c2a790368643139484243198d4640a20c5c18b23050c2635287c68143131405042f7841e139a17ac679077e180c689424183420902171c19f0a1a3e9216ec11d03a50a86300819b087e083c13b8beb185a38e43be40e9a12a0a842b28827050e111407442d7841e0d22167c20f05930b9c88542af8ec20ce214fc5611291097e2fc8f80848f2e6c12341f9832207aa056ca25015a04745cf40ad83a602b41d6891b01662e7c0d0850514b223741d1827f0c6902b685280ac83cb) (ReplayFast.packedGroup 6 0x21ea077c041076e24840778839046223ba077c093011a02442e982990aba083c0fa880c81d301b4058879b01d2050401482bf01e6240c04580ef11bd03ce074879b028218ac045801701e6091c4e340f381e603a43cd81410f361cac0af813510ed057e315808b048d04d609a90ca81e700a407480170f3605041d887991c8a19842b28563124e203460b83bb073e11541a7822901e606fc6ee414180520afc3bd8093012217444888455103d03a601482bf0f361dec049809101d21744488877b0122441c40685f7168e0e14205872b0e3204840a0882482430234048829881d300a415f879b0e561c64046809101d221dc4818837002e271c7478579053103a601482bf024220d407488308283432c41140e98f32391401486cd0bfa058c0749145108104860a080170241050601482bf0f361c6404680910532083c0a0879b0e3202440468299041e00a415f872b0116139c4378e8f024a14820a0c4e711bd048601482bf0f361c64046809110b2071c273406d805200141aa88670052001c0468091024220a4036888f0aca056c38d813505310486014800701160484098888e8243009401440b1800a00a2055c007005101b604680912271016638e90ca805300a440f8803069a1fdc02c87eb0242024c04680910a4a1ff401088151f0a1c5c39f85d10b7e2044404856513ee05e202cc0590052200a02cc029103e0164282806d02420eac7c1834d0116023c0468033003e00d419281a3096a3f24055868d195101b60a081211f060eac2fd8fc7069a022c04980910372057c05882f9080614bc1cc88c11b5e37f40c3806d101906e6217859a82830eac0908fc7212a14cc250815f011605043338671101a061e05884150db1057e0148814828314cc84a80291022128409083ab1f8e024c0488c3d0776100c058c0b10bf6149489284430a461752090c0291031016604580ee805300a40458059107a23d4059877f11ba06840a3813705f10166145802903a6047447a4029869a00a400b8fd1028214a4436885311f6016446187d90622028a02cc86d077e23ea02bce111b3a0f5c70040298052074c0908287063a19fc045805709d200d4082405782be00a40e9808b00b2015c2d185290255057e0af8121062600a40e983ad012602340dc81b706fa33742eb82432229057e7e8815f06fa023c049808d1ae207dc66e415f8052074c090828701161774132911c82433f441be831d075a0e8c049808d012237cc66384dd035237dc04880931be6023466384b10241050601481d3023a2232090c5511be901b630185ff124d016e2cb8cac80533f4405983b91f8e01b426e80b31fa20ee47e3806d0ff2023c04680910052329c658882f036e0a0413d80311ce60dac6598cad00e2016c1e9815f1956325c02ec6990a36236202dc08f011a44746548d5f030e35f2014c7c701660234048802907321a346634029805206740598fd107723f1c03684550ff2016c06680d906260a54159843f08a2112c168831f1106050202dc19d01663f441dc8fc700da1fe404581e100b642bc35f859900ba014c0cd892d01ee39cc1c7808d19c21bcc59a405b811606740f083b91f8e01b43e387f9095a134c3a684ff06820c840cd843f0f5a016c1cd8cf71abe0484325911d0cfa1a24380406d88aa1fe40458093011a024425e8ccd0a7a01b413d8399055a087c6728cef1cae33b434c8931117a16fc4884355802e21121a6c34d11ea1a943e38802869b0d5400b83a70d4a1a5c32b833b0ff20d321b2c093011a3c94662435586aa248c40c83b3126a074c649887f0cea0d941e4892a86cb068449a808f01260234048862b0c0230f41dd80b300860e840188cb286ab047440c434d8bee17b43564157850217bc0ab87a50bc50cfe18981c886731adc20a43358c26394c28a42f385e60ad218fc0b3063d0c8608185fb0b590c7e2d690ae81e3397404480f103710ad677882b485f300e420a8bc885eb026c2b7403d807a252a174c0cd1de50aa615481ae85af30d46188631184d038e15c80e2859f119c2348037109d0aee15d8462854316c42da8018842f358c641816f1b5508462de80ac841324e40ec89b083c706740bd80c70bda147c3d285e0831b005c1c8415b9d060b5c865412b86fa005c080c52500c10126024897b0202186c0094101825625ac024897b020201cc00c412b802e04ac0ff897f1302040400c8143031a253c199815a831b040400c81ff12fe1a8c024897b0bd23e020add0dd12c504ae0808019009225ec107801702860854280894e820304044bf812b0b7a004a09ac20f1f4504ae080834312fd040608086a112f201244bd85b1002617ac862410192d604044c08017028604d4009812b0b6225e2095c96b002e050c0808981077e04d4009868b129e056c16f804912f60ba4435812a82b701244bd867505ea070c2638978826b01244bd80ed129e043616784e68203005c0a18963063a01244bd810f0b6225e4031c56b041101260248980804f158c0134049802e050c09a896b020215dc3e887cd021e0efc188815b003218047f486ab00c6245c3d782e703e2083c395894f12663a3c2ab80490219056e0ad81010aee005c0a1810f026a25ac0f186a30be206342fe86070c8a42d44bc418d8be219d418889171c4e070c10787b105be226439b8c2f0669)))) (q (q (q (ReplayFast.packedGroup 6 0x2c1c00b8a93016e02fc05d8b7f1fd22e046298a02817f030c58380b70f5e1edc39587471036280a05dc0c3160e0cc45b640b781762e0405b8b770b7a02b42df8525002902ee5c280b716ee02ec00b8a9314a6085486e8ac901860ccc58340bb816e02fc5bb40b78182032c4c38a53016e005c54980c3160e437405d8ac8819714a406040c394060c2405f8b7701830d0c05640bf83fe02b205dc31101760ca419590cd041e04946ee8b76817707643958743206e2e1205bcb810a4a00542df80b5940615fc5bb40b18d261e22055c3ad0479027e2fb91308013002415e409380120442048c0090e41023e01e81ff0899023622183bc811727dc2208c3f043a15fc1f7852c80df40a434890e280bb4544520405b80ba2eac02d85251699017602d8b4d03fe06ec5cc405b80ba2eac294805a80bb005c55085c3000a001c2dd85c117522b642f48ba11732102c754405b942e016c5d5805d173245bc2e18ba880bb016c2e08baa80b701bc58c805b00ba1a8c5d4406f8d4242945d085b9175101761ea805b1752203c50b405b80b623f4095827f0b722e8202dc4eb1632265c0ec862b16ea11b456c8155142e05943e3868d1aa603d46924059851e0a4c6dc4057801206f408483531d8a1bbc37886d50e0a027c17081dc805b0fdc016404b8d4a082c025805705f601642a082aa80b3063c07c85252019015e819865d212e1a94025818f0fba0bec48e81af055206a4151826d05b2080a025d097206a1a941d882fb0e020ff41228272805317b4252829705c614143eb87df0c3100461f381ea801b11042fb8589200632642bf81db02ee02d2004c029000a0034004879b00523a74442400d80121e6c71f80288013005c0148005001a083c00480ab00960f5420f400d801a02c4004872b0156012c1ea8029011604c41728134801b02c405580090e562e6c0084009802e015c00487190052003402c88390b7a20d202cc04b011a02447c2885b042a241a006c7190019015e38c80ab0aca3e8c1078017001b048439580291046432c0028824801302ac0048017005207fc40485651f46083c395871900ae432c002800c801345bc0048029028207fc01440118052009409a4009802e004400487190096023404888231f0a216c02bc02903fe1fb48b7885880230024055804b07aa005c3f6824110a500360908824801300a43958009041e432c006844100ad00363958009041e0cbc09286530116016428a8fb70a12111c00640098156016400484430b460044252800d8e320234048800c8023110c0558719011a02443ac80551f6e003646f86d310610026045872b00da02ac2f68009006e00d428381cb094615c42178423020a12e42cf84870df90026395802900b20024188805d011602ac008828700720c4400680bf011e024c0928137022a044c197805b035a1ae47ba80b71ad61f6c6068d6f02de01ba05bc0ab005217747d1805680b7022c055828700720454099804b07aa00a4342808f011a14f465485db0bba063465981cd1d0e20341ac841900b63292008c3110156022c05b80c101761ffc08a80c71f460042060c0ab0116023c04980911ada3d0408a80c6817702ac25985a3002302c40088028816f0c44014805d9bba015e0588011804a21ba004c7991c8a1cac055808b065604946ee80090cbe14241de84c90bfa0b540258029004a21bc713891080131cac0258029065604946ee808b00da016405583d50d0a14540048287007201742598057002210ac0c180050319015e025808f012635c48268399033a02ec02b405d811602ac1438039050a1cac19581250a2a023c049808d016e337465485db093e34641cc811b19c6036c66d8cd9193e36cc02e8ce0816f022c055828700721cac02580290656049403683d50d0a0044215853d030617741ad818c8023022c0558287007200a40ce80050052009440440098e56012c19581250a2a10d4045806d00b21e6405583d5011a02440048cc70ffe00441d6819d03c608f41ab80ca802302ac04680930122333424f872b0656049428a808b1a3210d406b84ad012202343ff8ce9193634cc0258cc70e560cac1ea8011196a07b407c819104762f440b6804880230244046872b1dca004428d854319a1004601480b70022030c05f80c10ea6114c2dd8458801302ac2f680290116023c0498091096612dc6b68f411bf641342ab856b018e3634406822b033a046c3358df90d72350c35d8c510a320022036c663061e0cac09286531202105202cc04b0f461d1c39580ab01160a040bd84850156012c01483d5041e0cbc1948125061e3e847bd83bb07b60f640e782df1fbe1eb41c18515096600140ab404b80da4294074802900da012c4838005057d012e074804b002e216c0148005069221ec107822900b220e2025c06d005203543ba80ef000e0014025831b095a395425b880d0eae0d92077c349005103a6014806d01d2001415f80ef028200a202cc08d01220162077c06d0c5600a400282bf0b8616dc406801701e6001c046809109ce083c3cf815f021e03bc416415f805216dc5a3880c81e703cc42c41419c862322079c0290d0a0b0c2e1804b086e212a077c15b0e360a62074c06d0f361dec07480ef214a03ca09ac86f21962162079c029120e052c37a40ef802e1e6c3bd872b0e3203bc2a5885b0b56) (ReplayFast.packedGroup 6 0xabc2fd801f016623dc2128439085215f401c820f033a066c62f882f05be435458b40918f8e007a039cacf00462b5200fc017138201f400f90dd012201cc02d89d112820c441df80a313fd0246294807c80e701cc4f0407d942a0d0c0028090803f007c0398017138227844e88a1300fa2854003804302b61d1407689b51f320efc02d407d803e274403989e1142601f4508805b077e03ac7f4407d803e284c02d80171382274403989e1100a0efc03e8a0d0d1626d41c388b880fb01cc4f08017138203b408689b4803f0c740028a150cfe007c03e836719d202c41cf401f800a284c1dd801f1422016c0398a1513c227fc21680eb8f6e1d1c74b85291281007e1dd807313c2284c02d801f136a0b9c1ec87411c8a3b8c4ff401f87a201cc402831d1f42091c1028e41141a007c01a845d117103a62df8525002501f61be8a1480e701f450a800500e501f684b807380fa024403980d78b86035a039c07300fa02461728a0c80fb01f450a407380fa2854048807301cf138c56a407380e6001a06bc1bb0025024600b89c080fb14a44ff805b0a7e151403e89d102aa0e340b28d5480fb149429f8013002e1a841c6898f089e01f470f407596d6008c5b84043868a0b943054031812201d41dd85b715b60eb41cf83a10c5621c42e1801301ae00c40218ace81af198c1d6820d067101d65598a3b05ce19a403a8d1281230684567408d883e001a03acab30c5e0f643a08e451d5a14ec56785050595018e394872b1c8a1d0c37c869c809703ac0e08090809316e42e180ac805316c4108401981ce077c17740158bf602cc2508429097d004e0148013168a3f444fa401380c6004c2948789002a1a4c0b3812a802b15dc00b834500c609fc087884c8027018c03a86a1002627740098fd115e9004e00b801513fa004c00c81c500c5004e00a8a8d1586018c4fe801321961cac3a1805b0a52012474b83bb0d79004e00a807507aa27f406b80130c5622fc025820f046e066c17e831f00fe0234217863481af27dc03a401581ae03a402481d903ce14fc00a40d7939e3f4455c40bb83b2079a03ac04b01763ef403a40bb80522d7400a8063157a1a9457c83bf1cfe1edc3a38e9701e501d64fa802980ea00a403186a50096393c4fe402980ea02ec02d88bf1602162c02580630a0a27f40598e510772314c2948f6111ba3f3c0248029033e076409683e900721a3415a80ff1b4502ee03a89fd05ba016a03ac0750176018c00b8a6b21ba035a03ac07501f2004c07782a081f302ec03a801700c6008c519845501f102ee05d80750096018c08090c501de28fc00c83bf0c061e9c48b81cf041e1b844d9906d1491040605d807501de03e422a82a1002503e60258063003243144ee8063077e1e9c65d80f38a52012205dc075017603be02580630d4609447e083ad136502ee150810e80eb03bc05d801900ea16c408740ef802e02ec06bc2a1002615fc4de40bb80ea018c86e86a3101e273a03ac0bb00ea004c16d8017068a19c40318529214a29dc86683110e523914399801514f20d442c787868177018c29480490176076419640bb80c601d400985b1003214a402486a3077e012c2fe858f0c8a0b7c1ec87450e6e0d2c0aa801480eb0a2c338806300460064301807505ce070a03ac04b210601d406b89dd0622074c03180230032012c2b28c9909ce00bc10783290e52391465e853b01762bd2074c52900c5035e031804b2082196439c407580c6005c02590c514ed012e031804b00321a547e3404b802e012c34880d6809701d4074807514d6012c03a8a77151a1aac17385fb146503a62f689c680eb01d407486910f8e27f2074c04b0d2203a407780d7156103be02580e90be600642f68afb0c02156c2fd8a3f062219d4866872f0e521db472286bb0b9a452c27e84950a7614cc57a40e980c61a540748fc7003103a62fd80e90ff226ca074c691042a0b2406b87c7139d035e3c4806280971a54852801900c61a8402585f700261b8c2d88b5680eb17dc009404b8b9201d41c2869500c61a841c690a52082006432e866707ea012c2fb80130eaa04ec1508b5d14961ecc0744075a12e018e03a801300c60094002806281ab0eb41ce833f0bb101d61a1806380ea27ec1d680d715fe035400c8b6901de004c0318b4b034209043bf882f16c204940e781510efa1e0474187471d1e0f6c48f8ac080c703bc4fd81d3149a035c57f8b6901aa0064009821505922b0418e8063072503be2bf89fa81d31df43d8861e81af27ec06a801901ae004c5b480e916c2074c2ad87f901660f8c17d8c5f087e089c13b807101de23347ed8ac081df14ec7cd8b4a81af035c5b080e9823a2d2a06bc5c904b503560108b4a81970c8c6f740c3812e067406383ad0bd6161c0f18431050e0e642aa40c18b3208ca05fcb8b0b622dea011c0230d4617c410c8db321d60faa011c5f1004602fc1318a04817f1a8c1a3868e80471a8c01185f10c9a24dc6e440238be21a8c3268023090e076c4fb8f4a8047008c04d85f10d460d7405f838f0c9a12b42f89083002e097c8b383bd001a1452011c5f10d460d7422091850b02191412f802307521fba05fc6a304e604bc13a40bba12a0a92011cd5d004502d605a80bb017e001405640bf8a5202ec00b8577119e0df408040bb970a2b2401280ad0186)) (q (ReplayFast.packedGroup 6 0x10d4031917d00da03bc13e808680db00f400b84350a4e064c2928a14807b10d4031917d0a4a005c01e8f810a4e049c03680b3028a1aa2036c017086a018c8be803d0a4e049c2928f81186e01b4354403d8a4e149401e81d3142901b60f28712807b149400b843500c645f4093802103a600f44e58525086a3edc0928505137628b4292807300da1d0c20789ea80db1494395832f0dca287a031c0170a4a1a442fb85fb0bda17cc031806d0a4e01c403a87c7139501d600b9021024e14140e9808f145a26ec039c2150a9a27aa038c7c7143d01b603185250d221f1c50a40638bda001a02ec01b0711010e026900d01fa027a020c4d5057500c630e84d51f6500be1a18025005e00c402d8042806300bc00b804114de2b8c5638e430f3239143cd872b10e2001c77183bb13a600c403680d515bd016e7e8801e808300bc310802f000e090400f402f803e054c00340278cfe1a3a00fc02f004e007c020807f16290106013801f00e62c3a014c6e70025009e01486a50121007e00b8027003e010402d8a6c8083010400f802900ba005c0118a9680bb005c020801f152e2a7442a802904fe2a6402e809c8083005c00f804114da00a486e80731539016e0a1805b077e007c54790db04b1010603181690081018e00f802703a9010602d801f002e050c86d80ba803f007c013c5290051007e020801f00e201e40ec805b00520c4433a83bf01323024051820f046a2dac29280268083007c03889f700c5007e03c81d90082016c0148215013201fc00f80e915a9007e2bb8327003e00a41ea878906fa14940cc806080e3010403c807103b2016c10a8075013215dc014807f011a23c4095407580e201ce074802880e301e40ec80410516016c014807106220efc81b80a30e82391405b8c1700e901c6038802900e62b44292809d8b72004a046c5771e2501fe01481c5003d018e0388ace808301fc020405d8a4a00a2020c07903b2007c02083b900c6016c014852500260174107808d01330c441df872c80bb007c02083b900b601e41ea8099158a047c092805c813300a42928013003e01e40ec80410772018c02d853f03ce02365678de10b7e2b5203fc02907aa007c02083b9202a018c095405d816603dc0cd404180c6016c1ea805d1d62079c51c88330081018e03c857700e2016c0318a3906220efc0518a5080f3016c03c801f00fe17240e9407f932201fc30d898c80ff01e44a882150052007c1d68fc713260b242d88965131e19fc18e837d049e15ac45740798052007c629899308aa03a44c64071805e00a429488e1008304ac014402f8afe007a014c05b003e00bc014804100e245bc03c8b0f22522b3a03cc029004a01c6002802880c7115400f402f8052001c0148017005e018c5ca8a9d00e2296c00281b280e3018c478801f017a018c0178b95004a00a2031c029005e010400285bd161e2b3c02d866f077e018c52a8f991ee21d12031c029000a0104046802f002e0104014820f0b7a2c3c02d80290cd200142de8acf152e0efc03190ca805f0104014802f00e22c52017c029005e01e40028ad480f300a4038c5c31116004a017c05b068a00a42f58565005e007c00b8041077e01c454e815b0e8a1ec41ed8e27039e17f437f83ad1d52083c2d180c3096606d2038c3bf005219bc00f8455002e16dc038822f146a2a647cc81c303ea1d0c2fe820f00f101c6014801f08aa005c1738a3502b61ec43178e26808301c40208029003e0ecc03f814b172216dc7e28b9480ff001c01440718052001c01488cd057e010418d8b95002e2a5c567805b0cd2170c00986870f361e643958e890052074421a8b6b100e29c473e40418052007c00b804122de01c454e40418082035c01440418052007c8b7807f0082039a03fc01f027a074a038c0170b6e27dc54c402980b6007c0148ba70be62dbc47b916f172e01c42248a5d002e2a7c10a807f063a03541e881c90b52445427480990ae622740c480ad015216d40a2801280ff2a7c06d8b1680e3007c02d8029174e45bc5cb81d316de2c5c04888f7013a004c2da80ad002e14ac03f82ff153e066c21f820f00e202c484880db95ae43ec18891630a9e1cb2058c0a719ed02760e984f3215e1f0c214801703c900a60148b970882007c0148b9711ee0ea40149003172d021e1d6831d029e0e7414280da805300a4042c5bf002500a601480910d22007c042872b0e3218ac47b843504fa03bc05880eb14ba021c04e80af0d5223dc00f84c301560a540bd8413153d021e00f88f7012203ac52e869101de09f425f86a9010e176c2618ad70c7e433454f40eb816642bc2d087ac8163007c0488691005210d4077827d0c5623dc0758a5d0162220a075c029003e0244348843501de09f4042872b0c560a2c07586a9010e0a5456b8a9f0442432a077c4ef1a3903ae0488691003e10d413e862b11ee02c626186a880530244348801f075a02143bd805b0c562e8c0e9855b0c0223b405980290b7e173413b8013092a0ac415987c3230e0bc412b84830edd021605885bf002600a400f88f703a615ac0758085060103ae048862b0d5102c600b8a9f00521d0c02d801f077202cc2fd80b105620acc16f82fb04c6083c58b910b07b226e456b40b18bf6007c05985bf002600a43a1805b04ee0a0413d807f1746156c476877d0ee2) (ReplayFast.packedGroup 6 0x740268165025606c486e827f053e02743fd40d1802a05a426d40c9819e036426b80c881973d7c03e403983b200f401c862b02d23ec422085f700ca00542fb8441027e15fc515817d022e044c0f589db0cb20f7c03d40c78a520012061c37d000900560638441000a429429286a101860052064c74d00fd031e002838d0192031c20290c4818f0014820865b0a4a14a418380c723061452063c0052082196c28a800501960f9484b80c7071a1a840618525070a14a435280e5067a065c24640cb800a032406390410cb2196c350838d212e030c29283850a521a941ff86950a2a1604072848d0679032600280c30a523c1c002852901861ddc820865b0d420e3484b85250dbe1c02063c33b0009023e0478091190d031604f8095014e31ea061c309000902fe72d8fed0051029600f8c670137007c04d40a3952a29fc55780ad14e5009e0028bbf164a02d429f80ad0ce62b9433f80270d260dcc1dd8c4d1d2d02864d0853f0169026e04f8e1c810f02440478c668073025c01c407d9cca01fa039c511006d01b605187491a19019673280310971007e04c80a718d5004e00980a118cd001600f800480a301940284059862219d4604403f9c2e31ac0528e1c803f1fe400f40398136021a00fc0650072026c06480d101a6151c00f403980da074c01f803900fa007c04384e503ad00fe1d6831307460e843308d16807301b40e98059075a032c0398be30aaa105401c83a3007e36cc203407380da074c13580bc80b301640398086817b0eb48a48065007a021c06586b700e613a2036c06d0179007e032801e80db3d8c351806c817b000c059858d06f614b205dc0bb1b5a026460f40bb814e027c60d40b79aa605ac6cf402184f2026401040b180e20a9a057c44d010a0a7a056c53f077e0962055c4ad0a1e43ac01b40a992ce018c4b4407f807a00da015c07f0055004e2378012814f11d400940a588e6004a051c4770025028623e8012813f1204009409988f2004a04ac47b002502462388012811f11fc009408d89d6004a045c44f0025007e29b801e810f14e400f4081893a007a03fc4a5003d01f6253801e80e712a400f40718346007a032c1a1003d0166285801e8047008c04540498b26004a010c0730042332c1468cd48043016436d40058006004c002807100ca27dc024400580fa00140108003002616fc032407b820e004a03cc1e51c0901d60c58514801b16d400640739b7232fc1478dc080db01cc00b806c80e70084224807c80db01b4038c02100f901b611185f5077202540598021101e1514015918706060ad4012402d8d8a007a002c005005901960028a2c80c716d400940518a6a007a01fcd07003d00f6282801e80773edc00f4025885e009201bc533003d00be169801e805b0a6c50f40258886029a00cc05104de143c0ca40158496004a008c01f0022008458540118006004c00885bf160900462bf89de800b0014017400d8026000e2928002800f19ec6194003801a001c00181490021000e21a87f904fa45f401e85150ca6197c28480150006006405981d301de02ac26484c30f4900668be8f9f01560a1c26f4015886a145433186530ff209f41d6852704a602bc1bf84ef1f3e06dc31181ef050a0292008c435000e1fe48be800d026e051c00882650072005405981d3094616bc063845e802b001c21a87f922fa00340088147026e12fc17a84cf03a607843fc83ad06260acc22582b08023051c21a87f904fa45f41d6803d006e00447cf80ef01560a1c06584c303c500461d680b30356032c0e94007801a285421a800d007a00940038c99141900360108527086a3edc0068b471fa2018c0089125002e1222008c297000e10d47db85271fa20a5c031803d03fa00345a38071074e019400b814d00aa0054036808104de093431281fb04ea00ec1ea8165204211b401f889303d2004421380dd141200b420d80190a7e29a2016c3d5005a055409482b705ae01ec36786d10e4e1d8c0398dc301423712039c2eb0c66330201fc03f143e01cc68f8d7f1aea18bc016403f807e26ea039c3790af6085c3178d471b2205bc62c4071800e063404781eb143e36642bd8d7680db018c7e8800d168e0a5c21a8fb70a4e408401e8f75002a19440c686a9011e07ac6cc8d770af6001c03840639fa2003416284351f6e149c81085fb00c60ec418b866d09ea13bc03984c311a2317a00ccc051ad2358400c8d48802b13bc25d400d801a005405982dc802b00340a282dd001a10d485780150b19003601e8683052e005c21a8fb70a4e408461b80e500fe003484d85fb01be08b43da8c5f031a0cf2006c4350a4e0a5c01e868300fe051400b8fb703fa031409281650a0a003418a85750cca0c3c7e7839b00da073c4498f07060a125403a80251d56270a03ac0ad017e01e40aa8075050501b601e86830a0a149c21a8fb7052e005c00685750cca3f3c1cd836f01020c5403f8145025a07f40b28007015a28dc05f807900da05546518d39052226ea006c4350a4e01fc00b8fb7013e0034277854880ff005c7db81bf1f9d01e657785b115c101d60aa81730dee1cac3bd8e8f2072271a039c505086a3edc29384b10a72005c0df401581660ec42fd843522fa13bc7db8015044a04dc179803880db31546c7816f1a8900f6002803c80c71aa47c0403d807a))) (q (q (ReplayFast.packedGroup 6 0x17f4000800b01d2038405b400b80460354076807c80030c44301860f0ce20efc01b80670002002c05c86b1078a1cdc10d87450e120bb41ec40378c060efc188860d0c1e19c401b858f1cf100de10387370f6e1d1434f83db00960f62002c131000900d677d800480630984002402d84d20012014c25d0009009e1338004804b014c00240138926004a00fc0a70132324200dc0c30009004e062808e800b031c0098005049e43a40028013049e007c0888693003609c42d2802506c20d7c2b587cb0539009600280f902ba0d8a00fc46b0009006e0018013018e001400b801d023a0182009c0c7003e008c01280030026023400d875d01ea0ba4163844100ba43ac0ba80270afe0424301806e804f366c6d0851b1a49004e0018025003e008c016802700be2efc0ec808b0bee1bf42208d9b0026037c68286c0804f000c012801f004600a404580268053009429f8003003e008c014402d8006009400f8023133e26ac045853f005317dc37e84411c3e36cc01d818b017d009600f8011004a262c0118b8d000a0d140018038804b02d40088023000600940ec8029006204b45c386071b4600b406f4031800a03e42738c99063a0f02014c08d0c06006c07a82e9058e368a012c003016a008c04e8988803f000c00f8005002e00bc04b8060803f001400b821900c1001606381650009004e01480f500f500160018025000a047c34889e6800b031c01280050452008c0188037003e004c1748034803f0094002822900460b3c234804504e5004e00f801b0026026c082403780620094002822900460334067870108d202140524031800a010c0124005804a001401b803f2106162419e80c700621fa201fc5f7004900de5f88024806b0214380403184aa03343d54025802e031c01a8143006e00944c2896701ba14fc0184025802e031c01a8143000600dc01280a900c603440508030806b031c0018037004a0104080803508d2012401f8513030a00a201fc01b0006031c0808469007e04bc03680570232019472e80951c31019683d810b0d3231ba02bc00308d2031c079811b0402196c1858515084a1eac00f81048093031c06f800301ea03cc4074041818e010402489371ca600ea024c025018e000c02080830036015c04a804880af000c05340499a9e38546cd851302d63432020c00317ce144c1608041012a006a020c00317ce144c16080250eba021a01bc003008200dc012805703b20194024806315c50196001804100c62df202bc0030082031c031899c809305a404581551a9e349408084688083010401280c71341010601b802515d202d40ec816902aa3494513802d807e00b201bc011006e031c06c403780e600940aa8057000600f404580371a9d0096001802480630c441df916320ea06040bf402581ee032c3488129203a010401880b30c3a028c0248025215d012607b80cb0d22010401880c702524074174806502660ab2018c0c701ee032c34986910252005c02482e9006203d404280a30aa608cc13a893701e215a2024c0c701ee032c34986910252445406080890122012402280e701f60b3442b40c181ee032c3489115018e1a4c09480cd1d5e144c0788123012303dc0658691002e09cc13a82490181021608180e6808303dc06586910252045c00d812b002e031c0208135010a04540484135818e04ac08980919b3602ac0488d98822f023406380df0226029c04f8d9b182a013430e4065825203dc0658691203a03d47ef87970a26019408b41059c2a1eac6334035820a00d201bce651fda00da013c027133d028e07b8730811f023c63f80991c55005600a80a2804f005401340af802a02ba05ec015017904ce00a8386826300540fc406f802a1fea002c06f000904be00a8ee8825700540ac412986320012093c0150411048e00a8122824b005480340f5802a03d2090c1a50009046600a8118823f40a4002411d84fe001208dce9f0009045e6508004822b00542264113802a0a7a070c0e1000904463c48004821f172c002410d802a1ef2084c0150f71041e00a87ba820b00548044101802a35f207fc0151f9103f6640800481f700547a140f98cfe001207bc67d000903ce351800481df005458e4011802a0042075c01513c503a600a8b1e81cf005418640df802a07aa06ec01512d9036e00a897081b300544b940d7802a29fa06ac0151655034600a896e81971a3c00240b7802a290a03ec015148901ce00a8ab480bf00545984057802a2ca2029c68d0009011e02382930e1a1c3c3838725043602143854045802a0f0a01fc0150ad900d600a81ee8037001429280050a5200d401d805f007e387401a8d0f0036007c02680530f56397407d8cdf01ba36cc6cf8e03008a388c01784cd01421f2c04580571aa5017e0028015006a19f418c805f0d1e11040658e1d003e013472e8139015e367a02fc03b006b001401a8513007e399433e8c770d1d00fe732801b1fda1efc71140359c3a02442898e16803701f40018035118e006c7328513007d006e00a801b1b3e00d403e88c702d207ac6be851100e6069c78b4035802a006c6cf807d18d6000c0b48161006a35f4231809a803701f4635816902e2017c00d8d0e80fb0014292816901a2035405b8d0f0a26385c8c180cf0a92024403e8e1c81ab001400a81690f96006c0688d9f0a4a) (ReplayFast.packedGroup 5 0x5c002803d0a26001c76681bf009e448c005801300f60034875801500fd003602d8017018e001c766804f0a26002c06480128017000c00b805b018e239c7328f2700fd001e00180c70a26002c6648001018e000c00b805b000e0aec289800b0d2a40f4002807b015e000402d80c70006005c00388e7024207942a4807e800f144c00586950756000c063805b019e460c1ca800709a612fa005c025000203dc01e800b064a3a1c2b58e4d202d002e01286970006005c063805b01ca144c0028035029a013c02a800b0576004c03d800d05d234f47c185ed024e0a24010400d804a1a5c00080f7007a094431b85e900d6405a005c05b0002031c0018017029a013c47380071e461364035801b01fd001e00185130016004a000c0c700060004006802d000d003601e8334800f000c02d8007001a01ba003c0010006009c026800708d200140088d7b1b2a36b465c8031001d00460008003004e01340038469000a029c65b8d791b2618cc01880e31b05003e6c282b903e2011c007400d813a018c08980230229001e0018001007a033c0638006801300f405585148003000c000807f083200bc038805b000a009400b800d00120044256807b018e00d40df80159f062aac0158127072e34f40104011807a0cda004c0c7000201fc20c80050176016c084810d00110036000808100fd000602d80050a92138406484e5000602ec0638107021201bc04580011c66027c645400580b60012005ce650ea201fa004c01f1c62027c64440078f5601d2000c0030036000430180070012018c56f40098002006c30180070c0e186c57540078046006c0008607000e018c56e4007803617f4079858b0bd2001a000c0170016000430185fd01ae03f400580010c06035c30389c70bd203cc1a2858b0bfa001e08786430c8a001c0148de90d320022005c001002e031c0a183450c06005400080170006181c4e383bf068a162c2fe80f30bd219143e28029001304940f94001801a0002003c4d51f86119420e85de8003001c000860701de02f407540078002180c303802301aa002439487330622031c06d80110b1e001a004c2f72195000630386030002008c063800b2196002410784e7015a268a005ce830071002601190cb041e139c5c34001862219c401b859500763eb401c86fb000241d428b853b09fa01445004001800217f433886030c1a00dc01c8e832196084c0348595047200ec7d683110df613f474782df0012079c29d805100162872004c1bd1dca024c0044039877e1d143d8803880770efc10387370f6e1d1401cd13d0e3d00de1df831100b2153c0bf400b81e6402a000c6070c06)) (q (ReplayFast.packedGroup 2 0x3400089f70016002402d80c70006001405780ba801b00f40038515000203dc4fb80251f0624040638003002e016c61b800b047e034c0678045082a1eac2ce80188017002400580010006048402d80c7002e30dc03c400b8012001c02d803d004a3e0c28a85f3215601da004c009000f016c01280c70006) (ReplayFast.packedGroup 1 0xc70006001400e8001007a001c28a80f7018e005c02d8c3712020a9c019841500360594058842a800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27360 : (runProg 6 (evenMask 217) (s27360,get4 s27360 0) p27360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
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
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h52 h64 h79 h84 h93 h102 h106 h107 h108 h112 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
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
  have u45 := (R u62 (R u48 (R u46 Z2351 46) 48) 62)
  have u14 := (R u62 (R u48 (R u46 Z2364 46) 48) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27360 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4090 u14 14) u45 45),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z847 65),(R (R Z5023 u14 14) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1656,Z6758,Z1656,Z1656⟩,⟨Z2827,(R Z7691 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u84 Z183 84),Z4364,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1058 93),(R Z5354 u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u52 Z1837 52),Z6860,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z369 71),Z4676,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1222,(R Z5597 u127 127),Z1222,Z1222⟩,⟨(R u57 Z2099 57),Z7075,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3443⟩,⟨⟨(R u108 Z581 108),(R Z4848 u127 127),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u84 Z1431 84),(R Z5808 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7413 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4120 u14 14) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z894 84),(R (R Z5046 u14 14) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1704 65),Z6790,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2873 u127 127),(R Z7753 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4478 u107 107),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1108,(R (R Z5396 u45 45) u127 127),Z1108,Z1108⟩,⟨(R u102 Z1902 102),Z6910,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u65 Z431 65),Z4711,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5641,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2213 u44 44),Z7189,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3545⟩,⟨⟨(R u93 Z635 93),(R Z4897 u127 127),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5831 u45 45) u127 127),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2657,(R Z7450 u28 28),Z2657,Z2657⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4251 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),(R Z5239 u45 45),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6812,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,Z2924⟩,⟨⟨(R u7 Z309 7),(R (R Z4590 u45 45) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),Z5452,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6954,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,Z3337⟩,⟨⟨Z480,(R (R Z4743 u14 14) u45 45),Z480,Z480⟩,⟨(R Z1339 u122 122),(R (R Z5679 u107 107) u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u48 Z2409 48),Z7227,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3614⟩,⟨⟨(R u7 Z714 7),(R (R Z4944 u14 14) u45 45),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1562,(R Z5868 u127 127),Z1562,Z1562⟩,⟨(R u52 Z2680 52),Z7515,(R u52 Z2680 52),(R u52 Z2680 52)⟩,(R Z3974 u14 14)⟩⟩,⟨⟨⟨Z87,Z4308,Z87,Z87⟩,⟨(R u84 Z1004 84),Z5300,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1803,Z6838,Z1803,Z1803⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z336 7),(R Z4628 u45 45),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1184,Z5497,Z1184,Z1184⟩,⟨(R u71 Z2021 71),(R Z6998 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3388⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z4798 u127 127),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨Z1386,Z5703,Z1386,Z1386⟩,⟨(R u57 Z2525 57),Z7269,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3689⟩,⟨⟨Z796,(R (R Z4983 u14 14) u45 45),Z796,Z796⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6728,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2767 u125 125),Z7612,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4099 u14 14),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R Z5027 u14 14) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1666 1),Z6770,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2839,Z7713,Z2839,Z2839⟩⟩,⟨⟨Z189,(R Z4434 u107 107),Z189,Z189⟩,⟨Z1072,Z5360,Z1072,Z1072⟩,⟨(R u108 Z1853 108),Z6866,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z3104⟩,⟨⟨(R u1 Z389 1),Z4684,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1226 84),(R Z5621 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7104,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3491⟩,⟨⟨Z586,(R Z4873 u107 107),Z586,Z586⟩,⟨(R u84 Z1435 84),(R Z5812 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2612 u116 116) u122 122),Z7422,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4203,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z903 84),(R Z5052 u14 14),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1739 102),(R Z6796 u28 28),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2877 u127 127),Z7797,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4484 u45 45),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1121,Z5409,Z1121,Z1121⟩,⟨Z1914,(R Z6922 u28 28),Z1914,Z1914⟩,(R (R Z3315 u112 112) u127 127)⟩,⟨⟨Z454,Z4722,Z454,Z454⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5646 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z7195,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3563⟩,⟨⟨Z680,Z4901,Z680,Z680⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5836 u45 45) u127 127),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2662 u116 116),Z7465,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4266,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z947 84),(R Z5250 u45 45),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1765,Z6818,Z1765,Z1765⟩,Z2928⟩,⟨⟨(R u71 Z318 71),(R Z4599 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R Z5476 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),Z6973,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3352⟩,⟨⟨(R u106 Z485 106),(R Z4748 u14 14),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1358,(R Z5684 u45 45),Z1358,Z1358⟩,⟨(R (R (R (R Z2452 u79 79) u107 107) u112 112) u127 127),Z7245,(R (R (R (R Z2452 u79 79) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u79 79) u107 107) u112 112) u127 127)⟩,Z3620⟩,⟨⟨(R u7 Z722 7),(R Z4949 u14 14),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1579 u29 29),Z6714,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2719,(R Z7524 u28 28),Z2719,Z2719⟩,Z3990⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4322,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1013 84),(R Z5312 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1816 u107 107),(R Z6842 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z341 7),(R Z4634 u45 45),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1202,(R Z5502 u127 127),Z1202,Z1202⟩,⟨(R u48 Z2038 48),Z7016,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3415⟩,⟨⟨Z546,Z4808,Z546,Z546⟩,⟨Z1391,(R Z5707 u127 127),Z1391,Z1391⟩,⟨(R u121 Z2542 121),Z7291,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3719⟩,⟨⟨(R (R Z806 u79 79) u112 112),(R Z4988 u14 14),(R (R Z806 u79 79) u112 112),(R (R Z806 u79 79) u112 112)⟩,⟨Z1639,Z6740,Z1639,Z1639⟩,⟨(R u126 Z2800 126),Z7631,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4107 u14 14),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z873,(R (R Z5032 u14 14) u45 45),Z873,Z873⟩,⟨(R u65 Z1689 65),Z6780,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2852,(R Z7735 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4450,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5384 u107 107),Z1082,Z1082⟩,⟨(R u108 Z1862 108),Z6875,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u1 Z402 1),(R Z4691 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1239 57),(R Z5627 u45 45),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z7134 u28 28),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3503⟩,⟨⟨(R u108 Z591 108),(R Z4879 u45 45),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1443,(R Z5823 u45 45),Z1443,Z1443⟩,⟨(R u52 Z2623 52),Z7436,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4223 u45 45),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z909,(R (R Z5056 u14 14) u127 127),Z909,Z909⟩,⟨(R u102 Z1744 102),Z6801,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2888,Z7824,Z2888,Z2888⟩⟩,⟨⟨(R u102 Z292 102),Z4496,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1126,Z5431,Z1126,Z1126⟩,⟨(R u102 Z1954 102),Z6929,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3321⟩,⟨⟨Z467,(R Z4727 u127 127),Z467,Z467⟩,⟨Z1316,(R Z5651 u127 127),Z1316,Z1316⟩,⟨Z2339,Z7204,Z2339,Z2339⟩,Z3570⟩,⟨⟨(R Z700 u110 110),(R Z4924 u14 14),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1541 126),(R Z5856 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u52 Z2667 52),(R Z7491 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4282 u45 45),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z954,(R (R Z5277 u45 45) u107 107),Z954,Z954⟩,⟨Z1779,Z6823,Z1779,Z1779⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z325 71),(R Z4610 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R Z5483 u45 45),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),Z6979,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3359⟩,⟨⟨Z497,(R Z4776 u45 45),Z497,Z497⟩,⟨(R Z1365 u28 28),Z5695,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u48 Z2463 48),(R Z7251 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3645⟩,⟨⟨Z764,(R (R Z4958 u14 14) u45 45),Z764,Z764⟩,⟨(R u93 Z1590 93),Z6719,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7588 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4003⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4348,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5322,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u52 Z1821 52),Z6848,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z361 71),(R Z4640 u45 45),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1209 84),(R Z5508 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u102 Z2059 102),Z7041,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3425⟩,⟨⟨Z557,Z4835,Z557,Z557⟩,⟨(R u84 Z1422 84),(R (R Z5793 u45 45) u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2550 121),(R Z7356 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3763⟩,⟨⟨(R u1 Z814 1),(R (R Z4994 u14 14) u45 45),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1643,Z6745,Z1643,Z1643⟩,⟨(R u126 Z2809 126),(R Z7645 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4062 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4115 u14 14),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z885 u20 20),(R Z5042 u14 14),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1698 65),Z6785,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2858,(R Z7745 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4462,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5392 u45 45),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1897 u45 45),Z6903,(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z3231⟩,⟨⟨(R u65 Z422 65),Z4702,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R (R Z5631 u45 45) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2204,Z7179,Z2204,Z2204⟩,Z3528⟩,⟨⟨(R (R (R Z623 u14 14) u29 29) u45 45),Z4891,(R (R (R Z623 u14 14) u29 29) u45 45),(R (R (R Z623 u14 14) u29 29) u45 45)⟩,⟨(R u93 Z1487 93),(R (R Z5827 u45 45) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2651,(R Z7445 u28 28),Z2651,Z2651⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4243,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z932,(R Z5214 u45 45),Z932,Z932⟩,⟨(R u102 Z1751 102),(R Z6808 u28 28),(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2912⟩,⟨⟨(R u7 Z303 7),Z4508,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1135 7),(R Z5446 u45 45),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6941,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,Z3326⟩,⟨⟨(R u106 Z476 106),(R Z4734 u14 14),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1328,(R Z5675 u107 107),Z1328,Z1328⟩,⟨(R (R Z2346 u110 110) u125 125),Z7214,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3579⟩,⟨⟨(R Z704 u110 110),(R Z4933 u14 14),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1546 126),(R Z5862 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u52 Z2672 52),Z7505,(R u52 Z2672 52),(R u52 Z2672 52)⟩,(R Z3899 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4291,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z998 84),(R Z5288 u45 45),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1791,Z6831,Z1791,Z1791⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z332 71),(R (R Z4619 u107 107) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R (R Z5487 u45 45) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2013 71),(R Z6992 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3382⟩,⟨⟨Z515,Z4793,Z515,Z515⟩,⟨Z1376,Z5699,Z1376,Z1376⟩,⟨(R u57 Z2509 57),Z7257,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3661⟩,⟨⟨(R u48 Z777 48),(R Z4964 u14 14),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6723,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2758,(R Z7596 u28 28),Z2758,Z2758⟩,(R Z4019 u45 45)⟩⟩,⟨⟨⟨Z163,Z4358,Z163,Z163⟩,⟨(R Z1044 u29 29),(R Z5344 u45 45),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u52 Z1828 52),Z6855,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z365 71),(R (R Z4646 u45 45) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1215 84),Z5593,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2075,Z7050,Z2075,Z2075⟩,Z3434⟩,⟨⟨Z573,Z4844,Z573,Z573⟩,⟨Z1427,(R Z5804 u107 107),Z1427,Z1427⟩,⟨(R u52 Z2564 52),Z7404,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3801⟩,⟨⟨(R u1 Z827 1),(R Z4999 u14 14),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1652,(R Z6754 u28 28),Z1652,Z1652⟩,⟨(R u126 Z2816 126),Z7667,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4072 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4091 u14 14) u45 45),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R Z5024 u14 14) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1657,Z6759,Z1657,Z1657⟩,⟨Z2830,(R Z7692 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u84 Z184 84),(R Z4366 u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u93 Z1060 93),(R Z5355 u45 45),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1845,Z6862,Z1845,Z1845⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u71 Z370 71),Z4679,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1223,(R (R Z5617 u45 45) u107 107),Z1223,Z1223⟩,⟨(R (R Z2105 u42 42) u45 45),Z7076,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,Z3446⟩,⟨⟨(R u108 Z582 108),(R (R Z4868 u45 45) u107 107),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1432,(R Z5809 u107 107),Z1432,Z1432⟩,⟨(R (R Z2608 u116 116) u122 122),Z7416,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4191,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R Z5048 u14 14),Z897,Z897⟩,⟨Z1706,Z6792,Z1706,Z1706⟩,⟨Z2874,(R Z7760 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z4479 u107 107),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1112,Z5403,Z1112,Z1112⟩,⟨(R u102 Z1903 102),Z6916,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u126 Z3301 126)⟩,⟨⟨Z436,Z4715,Z436,Z436⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5642 u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2214 u44 44),Z7191,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3546⟩,⟨⟨(R u93 Z644 93),Z4898,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5833 u45 45),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2659,(R Z7452 u28 28),Z2659,Z2659⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4254,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,Z5241,Z943,Z943⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6813,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R Z2925 u116 116)⟩,⟨⟨(R u7 Z310 7),(R (R Z4591 u45 45) u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1145 7),(R Z5453 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),Z6964,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3339⟩,⟨⟨(R u106 Z481 106),(R Z4745 u14 14),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R Z1340 u122 122),(R Z5681 u45 45),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R (R Z2449 u79 79) u107 107) u112 112),Z7232,(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R (R Z2449 u79 79) u107 107) u112 112)⟩,Z3615⟩,⟨⟨(R u7 Z716 7),(R Z4946 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1563,Z5869,Z1563,Z1563⟩,⟨(R u52 Z2683 52),Z7517,(R u52 Z2683 52),(R u52 Z2683 52)⟩,(R Z3976 u14 14)⟩⟩,⟨⟨⟨Z88,(R Z4310 u127 127),Z88,Z88⟩,⟨(R u84 Z1007 84),Z5301,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1813 u107 107),(R Z6839 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z337 7),(R Z4630 u45 45),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1191,(R Z5498 u127 127),Z1191,Z1191⟩,⟨(R u71 Z2022 71),(R Z7000 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3390⟩,⟨⟨(R Z543 u107 107),Z4801,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1388,(R Z5704 u127 127),Z1388,Z1388⟩,⟨(R u121 Z2535 121),Z7271,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3696⟩,⟨⟨Z798,(R Z4985 u14 14),Z798,Z798⟩,⟨Z1633,Z6731,Z1633,Z1633⟩,⟨(R Z2769 u125 125),Z7613,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4102 u14 14),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5028 u14 14) u107 107) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),Z6772,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2840,Z7717,Z2840,Z2840⟩⟩,⟨⟨Z194,(R Z4438 u45 45),Z194,Z194⟩,⟨Z1076,Z5361,Z1076,Z1076⟩,⟨(R u108 Z1855 108),Z6868,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u1 Z392 1),Z4686,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1227 84),(R Z5622 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2126 121),(R Z7128 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3498⟩,⟨⟨(R u108 Z587 108),(R (R Z4875 u107 107) u127 127),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u84 Z1437 84),(R Z5814 u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2613,(R Z7424 u28 28),Z2613,Z2613⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4206,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z904 84),(R (R Z5053 u14 14) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u106 Z1740 106),Z6797,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2878,Z7798,Z2878,Z2878⟩⟩,⟨⟨(R u102 Z289 102),Z4490,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1123,Z5410,Z1123,Z1123⟩,⟨Z1923,Z6923,Z1923,Z1923⟩,Z3317⟩,⟨⟨(R Z461 u14 14),Z4723,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5647,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2288 108),Z7199,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3564⟩,⟨⟨Z683,(R Z4902 u127 127),Z683,Z683⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5837 u45 45) u127 127),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2663 u116 116),Z7467,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4267,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z948 84),Z5253,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1767,(R Z6819 u28 28),Z1767,Z1767⟩,(R Z2929 u116 116)⟩,⟨⟨(R u71 Z319 71),(R Z4600 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R Z5479 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),Z6975,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3353⟩,⟨⟨(R u106 Z486 106),(R Z4749 u14 14),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1362 u28 28),(R Z5685 u45 45),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),(R Z7248 u28 28),(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,Z3633⟩,⟨⟨(R u7 Z723 7),(R Z4950 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1580 93),Z6716,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2735,(R Z7528 u28 28),Z2735,Z2735⟩,Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4334 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1017 84),Z5315,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1817 u107 107),(R Z6843 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z342 7),(R Z4636 u45 45),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1203 u20 20),Z5503,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u48 Z2047 48),Z7021,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3417⟩,⟨⟨Z547,Z4826,Z547,Z547⟩,⟨Z1392,(R (R Z5790 u45 45) u107 107),Z1392,Z1392⟩,⟨(R u121 Z2544 121),Z7301,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3722⟩,⟨⟨(R (R Z807 u79 79) u112 112),(R Z4989 u14 14),(R (R Z807 u79 79) u112 112),(R (R Z807 u79 79) u112 112)⟩,⟨Z1640,Z6741,Z1640,Z1640⟩,⟨(R u126 Z2803 126),Z7634,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4055 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4110 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z881,(R (R Z5033 u14 14) u45 45),Z881,Z881⟩,⟨(R u65 Z1692 65),Z6782,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2854,(R Z7738 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4452,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z5385 u107 107),Z1088,Z1088⟩,⟨(R Z1867 u116 116),Z6882,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u65 Z415 65),Z4696,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),(R Z5628 u45 45),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z7145,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3505⟩,⟨⟨(R u108 Z592 108),(R Z4880 u45 45),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u93 Z1476 93),(R Z5824 u45 45),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2625,Z7437,Z2625,Z2625⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4224 u45 45),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z915,Z5196,Z915,Z915⟩,⟨(R u106 Z1746 106),Z6803,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u52 Z2897 52),Z7826,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u102 Z293 102),Z4498,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1127,Z5437,Z1127,Z1127⟩,⟨(R u102 Z1957 102),Z6931,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3322⟩,⟨⟨(R u106 Z470 106),(R Z4730 u127 127),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1322,(R Z5652 u127 127),Z1322,Z1322⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7205 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3572⟩,⟨⟨(R Z701 u110 110),(R Z4925 u14 14),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1542 126),Z5858,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u52 Z2668 52),Z7501,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4283 u45 45),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z958,(R Z5280 u107 107),Z958,Z958⟩,⟨Z1787,Z6826,Z1787,Z1787⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z326 71),(R Z4614 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R Z5484 u45 45),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2007 71),Z6983,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3372⟩,⟨⟨Z500,Z4784,Z500,Z500⟩,⟨(R Z1366 u28 28),Z5696,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u48 (R u46 Z2469 46) 48),(R Z7252 u28 28),(R u48 (R u46 Z2469 46) 48),(R u48 (R u46 Z2469 46) 48)⟩,Z3647⟩,⟨⟨(R u48 Z768 48),(R Z4960 u14 14),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R (R Z1604 u79 79) u127 127),Z6720,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7589 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4350,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5324,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1822,Z6849,Z1822,Z1822⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z362 71),(R Z4642 u45 45),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1210,(R Z5589 u107 107),Z1210,Z1210⟩,⟨(R u102 Z2068 102),(R Z7043 u28 28),(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3427⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4837 u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1423,(R (R Z5794 u45 45) u107 107),Z1423,Z1423⟩,⟨(R u121 Z2551 121),Z7367,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3776⟩,⟨⟨(R u1 Z817 1),(R Z4996 u14 14),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1649,Z6748,Z1649,Z1649⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7646 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,(R Z4064 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4116 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z887 u20 20),(R Z5043 u14 14),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1700 65),Z6786,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2863,(R Z7747 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4464,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5393 u45 45),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z1898 102),Z6905,(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4704,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),Z5638,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,Z7182,Z2207,Z2207⟩,Z3530⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4892,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u93 Z1490 93),(R Z5828 u45 45),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2652,(R Z7446 u28 28),Z2652,Z2652⟩,Z3859⟩⟩,⟨⟨⟨Z35,Z4246,Z35,Z35⟩,⟨(R Z938 u20 20),Z5216,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u106 Z1752 106),Z6809,(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2913⟩,⟨⟨(R u7 Z305 7),(R Z4510 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),Z5448,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6949 u28 28),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,Z3327⟩,⟨⟨Z477,(R Z4735 u14 14),Z477,Z477⟩,⟨(R Z1336 u122 122),(R Z5676 u107 107),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2401,(R Z7217 u28 28),Z2401,Z2401⟩,Z3609⟩,⟨⟨(R u7 Z707 7),(R Z4935 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,Z5864,Z1553,Z1553⟩,⟨(R u52 Z2674 52),Z7507,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4303,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z999 84),(R Z5289 u45 45),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1792,Z6832,Z1792,Z1792⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4625 u45 45),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1174 71),Z5494,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),(R Z6994 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3384⟩,⟨⟨Z519,Z4794,Z519,Z519⟩,⟨Z1377,Z5700,Z1377,Z1377⟩,⟨(R u57 Z2512 57),Z7258,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3663⟩,⟨⟨(R u48 Z778 48),(R (R Z4965 u14 14) u127 127),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6724,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2761,Z7598,Z2761,Z2761⟩,Z4026⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4359,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1051 93),Z5346,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u52 Z1830 52),Z6856,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z366 71),(R (R Z4647 u45 45) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1219 84),Z5594,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2081 u112 112),Z7069,(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3437⟩,⟨⟨Z574,Z4845,Z574,Z574⟩,⟨(R u84 Z1428 84),(R Z5805 u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u52 Z2576 52),Z7406,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3803⟩,⟨⟨(R u65 Z840 65),(R Z5000 u14 14),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1653,Z6755,Z1653,Z1653⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7673,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,(R Z4074 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4092 u14 14) u45 45),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R (R Z5025 u14 14) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1658,Z6761,Z1658,Z1658⟩,⟨Z2834,(R Z7694 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u84 Z186 84),(R Z4367 u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u93 Z1064 93),Z5357,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u108 Z1846 108),Z6863,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z3071⟩,⟨⟨Z386,Z4682,Z386,Z386⟩,⟨Z1224,(R Z5619 u107 107),Z1224,Z1224⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7079,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3471⟩,⟨⟨Z583,(R Z4870 u107 107),Z583,Z583⟩,⟨Z1433,(R (R Z5810 u107 107) u127 127),Z1433,Z1433⟩,⟨(R (R Z2610 u116 116) u122 122),Z7418,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4195,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z901 84),(R Z5049 u14 14),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1712,Z6794,Z1712,Z1712⟩,⟨(R Z2875 u127 127),(R Z7767 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4480 u107 107),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1114,Z5405,Z1114,Z1114⟩,⟨(R u102 Z1905 102),Z6919,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u126 Z3303 126)⟩,⟨⟨Z440,Z4716,Z440,Z440⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5644,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z7192 u28 28),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3547⟩,⟨⟨(R Z647 u79 79),Z4899,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5834 u45 45) u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2660 u116 116),Z7458,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4263,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z944 84),Z5244,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u102 Z1757 102),Z6815,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R Z2926 u116 116)⟩,⟨⟨(R u7 Z316 7),(R (R Z4592 u45 45) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R (R Z5473 u45 45) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),Z6965,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3341⟩,⟨⟨(R u106 Z482 106),(R Z4746 u14 14),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1341,(R Z5682 u45 45),Z1341,Z1341⟩,⟨(R (R (R (R Z2450 u79 79) u107 107) u112 112) u127 127),Z7237,(R (R (R (R Z2450 u79 79) u107 107) u112 112) u127 127),(R (R (R (R Z2450 u79 79) u107 107) u112 112) u127 127)⟩,Z3616⟩,⟨⟨(R u7 Z719 7),(R Z4947 u14 14),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1571,(R Z5871 u127 127),Z1571,Z1571⟩,⟨(R u52 (R Z2691 u20 20) 52),Z7521,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4318,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1008 84),Z5305,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1814,(R Z6840 u28 28),Z1814,Z1814⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z339 7),(R Z4631 u45 45),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1196,Z5500,Z1196,Z1196⟩,⟨(R u71 Z2023 71),Z7003,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3412⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R Z4805 u45 45),(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨Z1389,Z5705,Z1389,Z1389⟩,⟨(R u121 Z2538 121),Z7273,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3706⟩,⟨⟨Z801,(R Z4986 u14 14),Z801,Z801⟩,⟨Z1634,Z6735,Z1634,Z1634⟩,⟨(R Z2770 u125 125),Z7615,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4103 u14 14),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R (R Z5030 u14 14) u45 45),Z859,Z859⟩,⟨(R u1 Z1677 1),Z6773,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2842,(R Z7733 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4439 u45 45),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z5362 u127 127),Z1077,Z1077⟩,⟨Z1857,Z6869,Z1857,Z1857⟩,(R u108 Z3116 108)⟩,⟨⟨(R u1 Z396 1),Z4687,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1232,(R (R Z5624 u107 107) u127 127),Z1232,Z1232⟩,⟨(R u121 Z2128 121),(R Z7130 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3500⟩,⟨⟨(R u108 Z588 108),(R Z4877 u45 45),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u84 Z1438 84),(R (R Z5815 u107 107) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u52 Z2619 52),Z7428,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4207,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z905 84),(R Z5054 u14 14),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1741,Z6798,Z1741,Z1741⟩,⟨(R u52 Z2884 52),Z7802,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z290,Z4492,Z290,Z290⟩,⟨Z1124,Z5415,Z1124,Z1124⟩,⟨(R u102 Z1951 102),Z6925,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3318⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4724,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5649 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R u108 (R Z2293 u107 107) 108) u112 112),Z7201,(R (R u108 (R Z2293 u107 107) 108) u112 112),(R (R u108 (R Z2293 u107 107) 108) u112 112)⟩,Z3566⟩,⟨⟨Z689,(R Z4903 u127 127),Z689,Z689⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5854,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2664 u116 116),Z7469,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4268,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z950 84),Z5256,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1770,Z6820,Z1770,Z1770⟩,(R Z2930 u116 116)⟩,⟨⟨(R u71 Z321 71),(R Z4602 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R (R Z5480 u107 107) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),Z6976,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3355⟩,⟨⟨Z487,(R (R Z4750 u14 14) u127 127),Z487,Z487⟩,⟨(R Z1363 u28 28),(R (R Z5686 u45 45) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u48 (R u46 Z2456 46) 48),(R Z7249 u28 28),(R u48 (R u46 Z2456 46) 48),(R u48 (R u46 Z2456 46) 48)⟩,Z3642⟩,⟨⟨(R u7 Z725 7),(R (R Z4951 u14 14) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1581 93),Z6717,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7530 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4001⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4339 u45 45),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5319 u45 45),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1818,(R Z6845 u28 28),Z1818,Z1818⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z343 7),(R Z4638 u45 45),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1205 u20 20),Z5504,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2053 u38 38),Z7024,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3422⟩,⟨⟨Z548,Z4832,Z548,Z548⟩,⟨Z1393,(R (R Z5791 u45 45) u107 107),Z1393,Z1393⟩,⟨(R u121 Z2547 121),Z7337,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩,⟨⟨(R (R Z808 u79 79) u112 112),(R (R Z4990 u14 14) u127 127),(R (R Z808 u79 79) u112 112),(R (R Z808 u79 79) u112 112)⟩,⟨Z1641,Z6742,Z1641,Z1641⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7636,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,(R Z4059 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4111 u14 14),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,(R (R Z5034 u14 14) u45 45),Z882,Z882⟩,⟨(R u65 Z1694 65),(R Z6783 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2855,(R Z7741 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4454,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5387 u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1871,Z6886,Z1871,Z1871⟩,(R u126 Z3208 126)⟩,⟨⟨(R u65 Z418 65),Z4698,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),(R Z5629 u45 45),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7153,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3519⟩,⟨⟨Z593,(R Z4881 u45 45),Z593,Z593⟩,⟨(R u93 Z1479 93),(R Z5825 u45 45),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2626,Z7439,Z2626,Z2626⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4231,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R Z5200 u45 45),Z917,Z917⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6805,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7831,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z294,Z4502,Z294,Z294⟩,⟨Z1128,(R Z5442 u127 127),Z1128,Z1128⟩,⟨(R u102 Z1962 102),Z6934,(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z3323⟩,⟨⟨Z472,(R Z4731 u127 127),Z472,Z472⟩,⟨Z1325,(R (R Z5672 u45 45) u107 107),Z1325,Z1325⟩,⟨(R (R Z2344 u110 110) u125 125),Z7206,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3574⟩,⟨⟨(R Z702 u110 110),(R (R Z4929 u14 14) u45 45),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1544 126),Z5860,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u52 Z2669 52),(R Z7502 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4284 u45 45),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R Z5286 u45 45),Z969,Z969⟩,⟨Z1788,Z6828,Z1788,Z1788⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z328 71),(R Z4616 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R Z5485 u45 45),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2010 71),Z6985,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3373⟩,⟨⟨Z503,Z4786,Z503,Z503⟩,⟨Z1372,(R Z5697 u127 127),Z1372,Z1372⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),(R Z7254 u28 28),(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,Z3649⟩,⟨⟨Z775,(R Z4961 u14 14),Z775,Z775⟩,⟨Z1606,(R Z6721 u28 28),Z1606,Z1606⟩,⟨Z2746,(R Z7590 u28 28),Z2746,Z2746⟩,(R Z4014 u107 107)⟩⟩,⟨⟨⟨Z141,Z4352,Z141,Z141⟩,⟨(R (R u84 Z1022 84) u116 116),Z5325,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u52 Z1824 52),Z6850,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z363 71),(R Z4643 u45 45),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1212,(R Z5590 u45 45),Z1212,Z1212⟩,⟨(R u102 Z2069 102),Z7046,(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3428⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4841 u45 45),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u84 Z1425 84),(R (R (R Z5795 u45 45) u107 107) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2556,Z7400,Z2556,Z2556⟩,Z3778⟩,⟨⟨(R u1 Z823 1),(R Z4997 u14 14),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1650,Z6749,Z1650,Z1650⟩,⟨(R u126 Z2813 126),(R Z7647 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4070 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4118 u14 14) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z891 84),(R Z5044 u14 14),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1701 65),Z6787,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2864,(R Z7749 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z247,(R Z4466 u127 127),Z247,Z247⟩,⟨Z1103,(R Z5394 u45 45),Z1103,Z1103⟩,⟨(R u102 Z1899 102),Z6906,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z4706 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5639,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2210 u44 44),Z7185,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3531⟩,⟨⟨(R u93 Z631 93),(R Z4893 u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5829 u45 45),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2655,(R Z7447 u28 28),Z2655,Z2655⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4247,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),Z5220,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z1753 106),Z6810,(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2914⟩,⟨⟨(R u7 Z306 7),(R Z4511 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z5449,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6950,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,Z3333⟩,⟨⟨Z478,(R Z4739 u14 14),Z478,Z478⟩,⟨(R Z1337 u122 122),(R Z5677 u107 107),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u48 Z2406 48),Z7220,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3610⟩,⟨⟨(R u7 Z710 7),(R Z4940 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1559,Z5866,Z1559,Z1559⟩,⟨(R u52 Z2677 52),(R Z7512 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3967⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4306,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1001 84),(R Z5290 u45 45),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1794,Z6833,Z1794,Z1794⟩,(R u121 Z2957 121)⟩,⟨⟨Z334,(R Z4626 u45 45),Z334,Z334⟩,⟨(R u71 Z1175 71),Z5495,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2018 71),(R Z6995 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3385⟩,⟨⟨Z522,Z4796,Z522,Z522⟩,⟨Z1378,(R Z5701 u127 127),Z1378,Z1378⟩,⟨(R u57 Z2518 57),Z7262,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3665⟩,⟨⟨(R Z779 u14 14),(R Z4979 u14 14),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6725,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2764,Z7602,Z2764,Z2764⟩,Z4028⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4362,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1053,Z5347,Z1053,Z1053⟩,⟨Z1831,Z6857,Z1831,Z1831⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z4648 u45 45) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1220 84),Z5595,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2083,Z7070,Z2083,Z2083⟩,Z3439⟩,⟨⟨(R u108 Z576 108),Z4846,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u84 Z1429 84),(R (R Z5806 u107 107) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7408,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3805⟩,⟨⟨(R u65 Z843 65),(R (R Z5001 u14 14) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1654,Z6756,Z1654,Z1654⟩,⟨Z2825,Z7677,Z2825,Z2825⟩,(R Z4075 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4098 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R (R Z5026 u14 14) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1663 1),(R Z6769 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2836,(R Z7696 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u84 Z187 84),Z4422,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u93 Z1067 93),Z5358,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u108 Z1849 108),Z6864,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z387,Z4683,Z387,Z387⟩,⟨(R u84 Z1225 84),(R Z5620 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7092,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3489⟩,⟨⟨Z584,(R Z4871 u107 107),Z584,Z584⟩,⟨(R u84 Z1434 84),(R Z5811 u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2611 u122 122),Z7420,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4196,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z902 84),(R (R Z5050 u14 14) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6795,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R Z2876 u127 127),Z7777,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z287,(R Z4482 u45 45),Z287,Z287⟩,⟨Z1119,(R Z5407 u127 127),Z1119,Z1119⟩,⟨Z1911,Z6920,Z1911,Z1911⟩,(R u126 Z3305 126)⟩,⟨⟨Z443,(R Z4719 u127 127),Z443,Z443⟩,⟨Z1288,Z5645,Z1288,Z1288⟩,⟨(R u108 (R u106 Z2283 106) 108),Z7193,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3550⟩,⟨⟨Z679,(R Z4900 u127 127),Z679,Z679⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5835 u45 45),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2661 u116 116),Z7461,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4265,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z945 84),(R Z5249 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u106 Z1758 106),Z6817,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R Z2927 u116 116)⟩,⟨⟨(R u7 Z317 7),(R Z4598 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R Z5475 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),(R Z6972 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3351⟩,⟨⟨(R u106 Z484 106),(R Z4747 u14 14),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1355,(R Z5683 u45 45),Z1355,Z1355⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),Z7240,(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,Z3619⟩,⟨⟨(R u7 Z720 7),(R Z4948 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1574 u29 29),(R Z5872 u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u52 (R Z2692 u20 20) 52),(R Z7522 u28 28),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4319,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1010 84),Z5310,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1815 u107 107),(R Z6841 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3018⟩,⟨⟨(R u7 Z340 7),(R Z4632 u45 45),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,Z5501,Z1197,Z1197⟩,⟨(R u48 Z2035 48),Z7009,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3413⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4807,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1390,(R Z5706 u127 127),Z1390,Z1390⟩,⟨(R u121 Z2541 121),Z7275,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3716⟩,⟨⟨(R Z805 u79 79),(R Z4987 u14 14),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1638,(R Z6738 u28 28),Z1638,Z1638⟩,⟨(R Z2771 u125 125),Z7622,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4106 u14 14),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R Z5031 u14 14) u45 45),Z864,Z864⟩,⟨(R u1 Z1678 1),Z6776,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2843,(R Z7734 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4447,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R (R Z5382 u45 45) u107 107),Z1079,Z1079⟩,⟨(R u108 Z1859 108),Z6871,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u1 Z398 1),Z4688,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R Z5626 u45 45),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z7132 u28 28),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3501⟩,⟨⟨(R u108 Z590 108),(R Z4878 u45 45),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u84 Z1440 84),(R (R Z5816 u107 107) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u52 Z2620 52),Z7433,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4220 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z906 84),(R (R Z5055 u14 14) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z6799,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u52 Z2885 52),Z7822,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u102 Z291 102),Z4494,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1125,(R Z5416 u127 127),Z1125,Z1125⟩,⟨(R u102 Z1953 102),Z6926,(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z3319⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4726 u127 127),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5650,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2336,Z7203,Z2336,Z2336⟩,Z3568⟩,⟨⟨Z692,(R Z4922 u14 14),Z692,Z692⟩,⟨(R u126 Z1539 126),Z5855,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2665,Z7471,Z2665,Z2665⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4278 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z952 84),(R Z5257 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1773,Z6822,Z1773,Z1773⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z322 71),(R Z4604 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z5482 u45 45),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),Z6977,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3357⟩,⟨⟨Z493,Z4772,Z493,Z493⟩,⟨(R Z1364 u28 28),Z5693,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u48 (R u46 Z2458 46) 48),(R Z7250 u28 28),(R u48 (R u46 Z2458 46) 48),(R u48 (R u46 Z2458 46) 48)⟩,Z3644⟩,⟨⟨Z758,(R Z4954 u14 14),Z758,Z758⟩,⟨Z1584,Z6718,Z1584,Z1584⟩,⟨(R (R Z2741 u54 54) u61 61),Z7587,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4002⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4347,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5321,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1819,(R Z6847 u28 28),Z1819,Z1819⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z344 7),(R Z4639 u45 45),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1207 u20 20),Z5506,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u102 Z2057 102),Z7026,(R u102 Z2057 102),(R u102 Z2057 102)⟩,Z3424⟩,⟨⟨Z551,Z4833,Z551,Z551⟩,⟨Z1421,(R (R Z5792 u45 45) u107 107),Z1421,Z1421⟩,⟨(R u121 Z2548 121),Z7347,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3762⟩,⟨⟨(R (R Z809 u79 79) u112 112),(R (R Z4993 u14 14) u107 107),(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨Z1642,Z6743,Z1642,Z1642⟩,⟨(R u126 Z2807 126),Z7642,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4060 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4114 u14 14),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,(R (R (R Z5035 u14 14) u45 45) u127 127),Z884,Z884⟩,⟨(R u65 Z1695 65),Z6784,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2857,(R Z7743 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4458,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5391 u45 45),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1893 u38 38) u45 45),Z6901,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z421 65),Z4700,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5630 u45 45),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2202,Z7155,Z2202,Z2202⟩,Z3527⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z4882 u45 45) u127 127),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u93 Z1481 93),(R Z5826 u45 45),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2632,(R Z7444 u28 28),Z2632,Z2632⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4239,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,Z5210,Z928,Z928⟩,⟨(R u102 Z1750 102),Z6806,(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2907⟩,⟨⟨(R u7 Z302 7),Z4506,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),(R Z5445 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1963 102),Z6939,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3325⟩,⟨⟨(R u106 Z473 106),(R Z4732 u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1326,(R Z5674 u107 107),Z1326,Z1326⟩,⟨(R (R Z2345 u110 110) u125 125),Z7212,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3575⟩,⟨⟨(R Z703 u110 110),(R Z4931 u14 14),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1545 126),(R Z5861 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u52 Z2671 52),Z7503,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4290,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),(R Z5287 u45 45),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1790,(R Z6829 u28 28),Z1790,Z1790⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z329 71),(R (R Z4618 u107 107) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R Z5486 u45 45),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2012 71),Z6991,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3375⟩,⟨⟨Z514,Z4787,Z514,Z514⟩,⟨Z1374,Z5698,Z1374,Z1374⟩,⟨Z2507,(R Z7256 u28 28),Z2507,Z2507⟩,Z3651⟩,⟨⟨(R u48 Z776 48),(R Z4963 u14 14),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1614,Z6722,Z1614,Z1614⟩,⟨Z2755,(R Z7594 u28 28),Z2755,Z2755⟩,(R Z4018 u45 45)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4355,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1023,Z5340,Z1023,Z1023⟩,⟨Z1825,Z6853,Z1825,Z1825⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z364 71),(R Z4644 u45 45),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1213 84),Z5592,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u102 Z2072 102),Z7047,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3433⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4843,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1426,(R Z5802 u107 107),Z1426,Z1426⟩,⟨Z2560,(R Z7401 u28 28),Z2560,Z2560⟩,Z3799⟩,⟨⟨(R u1 Z825 1),(R Z4998 u14 14),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1651,Z6751,Z1651,Z1651⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7649 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,(R Z4071 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4119 u14 14) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z892 84),(R Z5045 u14 14),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1703 65),Z6788,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2872 u127 127),(R Z7751 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4477 u107 107),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1105,(R Z5395 u45 45),Z1105,Z1105⟩,⟨(R u102 Z1900 102),(R Z6907 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4708 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),Z5640,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2212 u44 44),Z7188,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3534⟩,⟨⟨Z632,Z4895,Z632,Z632⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5830 u45 45),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2656,(R Z7448 u28 28),Z2656,Z2656⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4248,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z941 u20 20),Z5235,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1754,Z6811,Z1754,Z1754⟩,Z2920⟩,⟨⟨(R u7 Z308 7),(R Z4512 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),Z5451,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6952,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z3335⟩,⟨⟨(R u106 Z479 106),(R (R Z4742 u14 14) u107 107),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R Z1338 u122 122),(R Z5678 u107 107),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u48 Z2407 48),Z7224,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3613⟩,⟨⟨(R u7 Z713 7),(R (R Z4943 u14 14) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1560,(R Z5867 u127 127),Z1560,Z1560⟩,⟨(R u52 Z2678 52),Z7513,(R u52 Z2678 52),(R u52 Z2678 52)⟩,(R Z3971 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4307,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1002 84),(R (R Z5291 u45 45) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1797,Z6834,Z1797,Z1797⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z335 7),(R Z4627 u45 45),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,Z5496,Z1182,Z1182⟩,⟨(R u71 Z2019 71),(R Z6996 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3386⟩,⟨⟨(R Z540 u79 79),Z4797,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1379,Z5702,Z1379,Z1379⟩,⟨(R u57 Z2524 57),Z7265,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3666⟩,⟨⟨Z795,(R (R Z4982 u14 14) u107 107),Z795,Z795⟩,⟨(R (R Z1631 u28 28) u64 64),Z6726,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2766 u125 125),Z7605,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4030⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4363,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1054 93),Z5349,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u52 Z1834 52),Z6858,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z368 71),Z4674,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1221 84),Z5596,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2097 57),(R Z7072 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3441⟩,⟨⟨(R u108 Z579 108),Z4847,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1430,(R Z5807 u107 107),Z1430,Z1430⟩,⟨Z2596,Z7410,Z2596,Z2596⟩,Z3806⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5021 u14 14) u45 45) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1655,Z6757,Z1655,Z1655⟩,⟨Z2826,(R Z7690 u28 28),Z2826,Z2826⟩,(R (R Z4086 u14 14) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27360 ok27360)
