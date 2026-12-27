import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s28947 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195219) (lf 57349) (lf 57349)) (node (lf 3422871587) (lf 1035953265466703896) (lf 3422871587) (lf 3422871587)) (node (lf 106115288670369) (lf 8486484176279750525014) (lf 106115288670369) (lf 106115288670369)) (node (lf 1621361844068073572) (lf 909808493958610964) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 614411) (lf 9060384792) (lf 614411) (lf 614411)) (node (lf 10994736874783047434250) (lf 9150566931048665137180) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15906463941) (lf 1103472078591655956) (lf 15906463941) (lf 15906463941)) (node (lf 7584211025) (lf 101166210482214) (lf 7584211025) (lf 7584211025))) (node (node (lf 10134659219) (lf 1080963973643681803) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607919) (lf 8412580087702768582708) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976533143) (lf 828747002958528520) (lf 122609976533143) (lf 122609976533143)) (lf 2007277)) (node (node (lf 10537361555) (lf 1144050653250650123) (lf 10537361555) (lf 10537361555)) (node (lf 136902151184567) (lf 9150611981338590085174) (lf 136902151184567) (lf 136902151184567)) (node (lf 9371950412022486253726) (lf 675616915288408076) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3424537))) (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 10773348923200854310916) (lf 8043555121041219354652) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161633475) (lf 8634103167064992415834) (lf 14161633475) (lf 14161633475)) (node (lf 16175177963) (lf 101165136740374) (lf 16175177963) (lf 16175177963))) (node (node (lf 11610988677) (lf 810733698323546123) (lf 11610988677) (lf 11610988677)) (node (lf 1351106279510458380) (lf 8412526040109193527340) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 1103489671851704356) (lf 7449731147) (lf 7449731147)) (node (lf 1666396739890462770) (lf 891820490707484740) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46732801155093) (lf 125351037141003) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691405347) (lf 8855401024664405458996) (lf 3691405347) (lf 3691405347)) (node (lf 8120901657) (lf 6494019600652427411464) (lf 8120901657) (lf 8120901657)) (lf 1153061708850118846)) (node (node (lf 88521223397525) (lf 864785690750451736) (lf 88521223397525) (lf 88521223397525)) (node (lf 103366039781530) (lf 8043744292016778559552) (lf 103366039781530) (lf 103366039781530)) (node (lf 15772459235) (lf 7453250294686092181516) (lf 15772459235) (lf 15772459235)) (lf 3309861))) (node (node (node (lf 4630618117) (lf 3539307) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 7084369465202851627036) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 8855491123045232099428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 69826438324271) (lf 101165405175834) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1302663) (lf 810742500255236140) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 1026915279752036396) (lf 3288719403) (lf 3288719403)) (node (lf 5839151123) (lf 134703329247300) (lf 5839151123) (lf 5839151123)) (node (lf 8523817079) (lf 7969885260326791331908) (lf 8523817079) (lf 8523817079))) (node (node (lf 47832447049751) (lf 1026940570868416602) (lf 47832447049751) (lf 47832447049751)) (node (lf 99517816152213) (lf 9371981916323250487348) (lf 99517816152213) (lf 99517816152213)) (node (lf 122060489179290) (lf 882780299124572168) (lf 122060489179290) (lf 122060489179290)) (lf 3293443)) (node (node (lf 4228112411) (lf 1053941275965161496) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956079) (lf 9150639008433912496192) (lf 69823350956079) (lf 69823350956079)) (node (lf 1099008066820014244) (lf 7305604288900155785236) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3211569))) (node (node (node (lf 188423) (lf 3506553) (lf 188423) (lf 188423)) (node (lf 12416589991) (lf 963856087936303132) (lf 12416589991) (lf 12416589991)) (node (lf 729169) (lf 1103475376321282056) (lf 729169) (lf 729169)) (node (lf 140203907735759) (lf 828755800930730020) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5436088337) (lf 98965375320116) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 9371972904725949218860) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 630578719991365640) (lf 1761367) (lf 1761367)) (lf 17114783927)) (node (node (lf 18143619768329) (lf 1080989262411497479) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091751) (lf 1116992771199762486) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967070935) (lf 6124985642184786214924) (lf 14967070935) (lf 14967070935)) (lf 3162383)) (node (node (lf 35736342732825) (lf 125351037141016) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325151) (lf 1035953265466703956) (lf 17114325151) (lf 17114325151)) (node (lf 135805189808295) (lf 765693305882492948) (lf 135805189808295) (lf 135805189808295)) (lf 3375425)))) (node (node (node (node (lf 286727) (lf 3473749) (lf 286727) (lf 286727)) (node (lf 12013838499) (lf 1144039658134208536) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595480224) (lf 8486529212276024311894) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1630363545429098538) (lf 6493974572352735019030) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1663115) (lf 125351036649479) (lf 1663115) (lf 1663115)) (node (lf 15772000427) (lf 9150611967044938924060) (lf 15772000427) (lf 15772000427)) (node (lf 15839346884) (lf 1103489670777962516) (lf 15839346884) (lf 15839346884)) (node (lf 132507192107185) (lf 891803991053746214) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10403111059) (lf 105558753935371) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 9150449850652492824628) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076770979996205891734) (lf 6493974564656153624584) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2089087)) (node (node (lf 14698143899) (lf 864776894657298456) (lf 14698143899) (lf 14698143899)) (node (lf 16711622837) (lf 8855491097756464660534) (lf 16711622837) (lf 16711622837)) (node (lf 17248755873) (lf 7453178237092054122508) (lf 17248755873) (lf 17248755873)) (lf 3195163))) (node (node (node (lf 1204363) (lf 3342691) (lf 1204363) (lf 1204363)) (node (lf 12148056227) (lf 9150359765465805717532) (lf 12148056227) (lf 12148056227)) (node (lf 5704818755) (lf 8855473103149164445786) (lf 5704818755) (lf 5704818755)) (node (lf 16175177957) (lf 7305793441184017317910) (lf 16175177957) (lf 16175177957))) (node (node (lf 385041) (lf 85770967351324) (lf 385041) (lf 385041)) (node (lf 97318390292621) (lf 8043600165833586163756) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 1103512761596231716) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 108863999836230) (lf 2007219) (lf 2007219))) (node (node (lf 99516339626117) (lf 128651921014868) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 8634058110177997701172) (lf 12148170899) (lf 12148170899)) (node (lf 6376087635) (lf 882806691161735176) (lf 6376087635) (lf 6376087635)) (lf 17249067249)) (node (node (lf 88521223348365) (lf 1026915279751708696) (lf 88521223348365) (lf 88521223348365)) (node (lf 1548461) (lf 8412697187890150195264) (lf 1548461) (lf 1548461)) (node (lf 15504007363) (lf 891813890684928012) (lf 15504007363) (lf 15504007363)) (lf 3260711))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 8412535038512355262492) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 581701) (lf 9372063007504822370404) (lf 581701) (lf 581701)) (node (lf 110621361578709332567834670) (lf 891797393983979546) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1695903) (lf 981879282806915079) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 1116987273641623596) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 134705074077790) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 999906875724660804) (lf 8523800679) (lf 8523800679))) (node (node (lf 100615985488019) (lf 1080983764853276679) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424759956) (lf 9150666023434607001652) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 696349) (lf 891787498379329544) (lf 696349) (lf 696349)) (lf 3514795)) (node (node (lf 6375858207) (lf 100061195714584) (lf 6375858207) (lf 6375858207)) (node (lf 11732696719070564040734) (lf 1026938369496236116) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7449927719) (lf 7231844334202947633172) (lf 7449927719) (lf 7449927719)) (lf 3391797))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 11879620745) (lf 1053928081825890332) (lf 11879620745) (lf 11879620745)) (node (lf 1663051) (lf 1103490769484300296) (lf 1663051) (lf 1663051)) (node (lf 131407411994799) (lf 855774094523088932) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805715085) (lf 1026919677798285323) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 9372062976718496792620) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 7010429355525432049672) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2039929)) (node (node (lf 48930482233365) (lf 1144039658134208523) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015642841239) (lf 8486466144289054965814) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967038159) (lf 7010429357724455305228) (lf 14967038159) (lf 14967038159)) (lf 3293455)) (node (node (lf 106113677910173) (lf 136347495596056) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 1144039658134208596) (lf 1581121) (lf 1581121)) (node (lf 1108012517094375590) (lf 855785094202769428) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506497)))) (node (node (node (node (lf 548883) (lf 3408215) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 1117024657037197336) (lf 15235080355) (lf 15235080355)) (node (lf 5033746499) (lf 8855473100950141190230) (lf 5033746499) (lf 5033746499)) (node (lf 130307900137643) (lf 6493992586751244533782) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 9887652990688889487364) (lf 128649974185995) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8633859947400709554314) (lf 9150620974244193681436) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15839297676) (lf 134702523662358) (lf 15839297676) (lf 15839297676)) (node (lf 1153054011731837104) (lf 7305703380186586021930) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14161240211) (lf 1080969473014235200) (lf 14161240211) (lf 14161240211)) (node (lf 16174817457) (lf 1035926877187506228) (lf 16174817457) (lf 16174817457)) (node (lf 66526426882133) (lf 720650712538939400) (lf 66526426882133) (lf 66526426882133)) (lf 1720444884563509310)) (node (node (lf 18143888236565) (lf 1026906483658555416) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819341467) (lf 963875879145603136) (lf 12819341467) (lf 12819341467)) (node (lf 17181687968) (lf 7305631306099873546252) (lf 17181687968) (lf 17181687968)) (lf 3440925))) (node (node (node (lf 1597587) (lf 3457381) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 7896017197248293535772) (lf 11611185285) (lf 11611185285)) (node (lf 125357547602052) (lf 9150639022727563657306) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906676909) (lf 972859988790345750) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187979) (lf 1026906483658555399) (lf 1187979) (lf 1187979)) (node (lf 97318390243469) (lf 864785692092792876) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 134701315129382) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 118759604551760) (lf 1859795) (lf 1859795))) (node (node (lf 810733704834072708) (lf 131950724382804) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466531) (lf 8486529193584326639668) (lf 1466531) (lf 1466531)) (node (lf 52232909840411) (lf 972878683709308936) (lf 52232909840411) (lf 52232909840411)) (lf 2105593)) (node (node (lf 846764701413228684) (lf 1144008871808172056) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953559197) (lf 8486529200181396406336) (lf 12953559197) (lf 12953559197)) (node (lf 8634112179769926238370) (lf 891789697402585100) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3506547) (lf 10000375941) (lf 10000375941)) (node (lf 12282355879) (lf 9150404801462079504412) (lf 12282355879) (lf 12282355879)) (node (lf 729159) (lf 9372026979807314968678) (lf 729159) (lf 729159)) (node (lf 110621361574202983892762670) (lf 972878685319921696) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1140957193) (lf 1080958476085461003) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 9371909854331165917228) (lf 7449468967) (lf 7449468967)) (node (lf 981902380672499858) (lf 134703462613062) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986798647) (lf 999907975236288582) (lf 7986798647) (lf 7986798647))) (node (node (lf 819742003734659206) (lf 1117012563415990362) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 30239992635415) (lf 8412580088802280210486) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825364451407) (lf 909801896888844296) (lf 69825364451407) (lf 69825364451407)) (lf 3211529)) (node (node (lf 14966595743) (lf 1116992771199516696) (lf 14966595743) (lf 14966595743)) (node (lf 17114341567) (lf 1117010363385823316) (lf 17114341567) (lf 17114341567)) (node (lf 61029808136231) (lf 8781370836397368541204) (lf 61029808136231) (lf 61029808136231)) (lf 3522869))) (node (node (node (lf 1677860873) (lf 3441023) (lf 1677860873) (lf 1677860873)) (node (lf 101166882275492) (lf 8043744272225569259548) (lf 101166882275492) (lf 101166882275492)) (node (lf 14698537163) (lf 1103463281961631756) (lf 14698537163) (lf 14698537163)) (node (lf 140203773452463) (lf 8191246171619522560036) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11879587985) (lf 1053941278180196404) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446929) (lf 8412535051706494795828) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311441748119) (lf 666607517010395144) (lf 119311441748119) (lf 119311441748119)) (lf 1153058410315284696)) (node (node (lf 10330573015638421454856) (lf 1117019160485757030) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9076653869361651925142) (lf 8486484158687564480566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114587295) (lf 666609716033650700) (lf 17114587295) (lf 17114587295)) (lf 3227925)) (node (node (lf 10805813393) (lf 1035945568885194776) (lf 10805813393) (lf 10805813393)) (node (lf 1441187619047604256) (lf 1144040757645852756) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 843877) (lf 972878684514615316) (lf 843877) (lf 843877)) (lf 3227975)))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 6715389547731715719196) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 9150639020528540401750) (lf 15235326147) (lf 15235326147)) (node (lf 1071986469458690250) (lf 6494019608349008805910) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10537279629) (lf 139647037456408) (lf 10537279629) (lf 10537279629)) (node (lf 24741897609229) (lf 6715425585324827770924) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 1103473179177041956) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 891809488611885104) (lf 974899) (lf 974899))) (node (node (lf 29139004465171) (lf 117656804573268) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 1144013269855010868) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 828753600028393480) (lf 66526426882073) (lf 66526426882073)) (lf 140204310388927)) (node (node (lf 2214830101) (lf 1116978477548142616) (lf 2214830101) (lf 2214830101)) (node (lf 12819194011) (lf 1053947873035190336) (lf 12819194011) (lf 12819194011)) (node (lf 7181475939) (lf 8781388846397831544844) (lf 7181475939) (lf 7181475939)) (lf 3277089))) (node (node (node (lf 1409359877) (lf 3359083) (lf 1409359877) (lf 1409359877)) (node (lf 15369281669) (lf 8633886960198017777692) (lf 15369281669) (lf 15369281669)) (node (lf 127008023044291) (lf 9372063002007264231514) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826572574827) (lf 7305631313796454940698) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695889) (lf 1035913683047514123) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486540) (lf 8855301941074556616748) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 1103489672657010736) (lf 5839167571) (lf 5839167571)) (node (lf 2040053) (lf 909831583702794302) (lf 2040053) (lf 2040053))) (node (node (lf 47830433718291) (lf 1035945568885194763) (lf 47830433718291) (lf 47830433718291)) (node (lf 169328347856916) (lf 9371972909123995729972) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245001371) (lf 7305766411889671651336) (lf 122610245001371) (lf 122610245001371)) (lf 2105537)) (node (node (lf 2214846491) (lf 963869282075574296) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 9371972915721065496640) (lf 1564735) (lf 1564735)) (node (lf 1099008066820260036) (lf 7305586274501646270484) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3440941))) (node (node (node (lf 13221666949) (lf 3408249) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 8043645193033766928412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 663621) (lf 9372063014101892137072) (lf 663621) (lf 663621)) (node (lf 132507192090799) (lf 882793493264105504) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214731785) (lf 864790093561856052) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 9371927868729675431980) (lf 12819243183) (lf 12819243183)) (node (lf 5973385285) (lf 6051162634893771505672) (lf 5973385285) (lf 5973385285)) (lf 16712130775)) (node (node (lf 7896026205551422750854) (lf 1144034161448697946) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512784544503578646) (lf 1026920777310175286) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913288357382577635358) (lf 5534689831825006821388) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3195149)) (node (node (lf 12819095703) (lf 1080969471201902616) (lf 12819095703) (lf 12819095703)) (node (lf 12819292335) (lf 1053962166686400596) (lf 12819292335) (lf 12819292335)) (node (lf 127008828350631) (lf 828753600833699860) (lf 127008828350631) (lf 127008828350631)) (lf 3522871))) (node (node (node (lf 1138699) (lf 9059893259) (lf 1138699) (lf 1138699)) (node (lf 101166882259080) (lf 9371909845535072895004) (lf 101166882259080) (lf 101166882259080)) (node (lf 15772377291) (lf 1103478675124649996) (lf 15772377291) (lf 15772377291)) (node (lf 9372026984762365821102) (lf 855785095410728998) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1812111379) (lf 864791188308672523) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 9150404814656219037748) (lf 11879702701) (lf 11879702701)) (node (lf 119311441649815) (lf 828744803935240200) (lf 119311441649815) (lf 119311441649815)) (lf 1153058410180837560)) (node (node (lf 10404368998033136959498) (lf 1117021358502264843) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115288719541) (lf 9371927874227233570870) (lf 106115288719541) (lf 106115288719541)) (node (lf 140202699612367) (lf 5682272791614206427148) (lf 140202699612367) (lf 140202699612367)) (lf 3277079)) (node (node (lf 1335331) (lf 1053962166686400536) (lf 1335331) (lf 1335331)) (node (lf 106115691389089) (lf 1117024657037197396) (lf 106115691389089) (lf 106115691389089)) (node (lf 8121098341) (lf 8191210134026410508308) (lf 8121098341) (lf 8121098341)) (lf 3244369))))) (node (node (node (node (node (lf 155653) (lf 3227987) (lf 155653) (lf 155653)) (node (lf 6644097059) (lf 1053967664244621336) (lf 6644097059) (lf 6644097059)) (node (lf 7121298999747529801888) (lf 8855419057754612645974) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1925227) (lf 972858889278717972) (lf 1925227) (lf 1925227))) (node (node (lf 1155211) (lf 5637341195) (lf 1155211) (lf 1155211)) (node (lf 11745468587) (lf 8486529180390187106332) (lf 11745468587) (lf 11745468587)) (node (lf 13624713357) (lf 1103473178103300116) (lf 13624713357) (lf 13624713357)) (node (lf 7584210993) (lf 972878685722574886) (lf 7584210993) (lf 7584210993))) (node (node (lf 10403094675) (lf 1116992771199516683) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 8486367063997741006900) (lf 12953460909) (lf 12953460909)) (node (lf 135804653068439) (lf 7231817306008113594376) (lf 135804653068439) (lf 135804653068439)) (lf 2007229)) (node (node (lf 120407060603027) (lf 774704900767711256) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622839) (lf 9371972910223507357750) (lf 16711622839) (lf 16711622839)) (node (lf 17248805081) (lf 6272586616372495335436) (lf 17248805081) (lf 17248805081)) (lf 3490073))) (node (node (node (lf 1204359) (lf 3342687) (lf 1204359) (lf 1204359)) (node (lf 10773348927598900822020) (lf 8412490002516081475612) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15235375299) (lf 8855464095949909688410) (lf 15235375299) (lf 15235375299)) (node (lf 15906726117) (lf 972878684648833046) (lf 15906726117) (lf 15906726117))) (node (node (lf 11611119757) (lf 819740897712504843) (lf 11611119757) (lf 11611119757)) (node (lf 1351104630041640972) (lf 8633886968994110799916) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 1103490771363348516) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 909834889216999492) (lf 2023669) (lf 2023669))) (node (node (lf 46732801187861) (lf 125353654517844) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282405043) (lf 9150548929844295155764) (lf 12282405043) (lf 12282405043)) (node (lf 16711885015) (lf 7305676339897124077576) (lf 16711885015) (lf 16711885015)) (lf 1153061708849987774)) (node (node (lf 88521223397517) (lf 94563637493784) (lf 88521223397517) (lf 88521223397517)) (node (lf 104465551409306) (lf 8412679173491640680512) (lf 104465551409306) (lf 104465551409306)) (node (lf 15369789635) (lf 828759097855049740) (lf 15369789635) (lf 15369789635)) (lf 3162407))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 56628540137507) (lf 819740899725983772) (lf 56628540137507) (lf 56628540137507)) (node (lf 1035945575865442438) (lf 9150639028225121796196) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 69826438291535) (lf 972878684917268506) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433735) (lf 864785690750451723) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 1035922479140995116) (lf 3288719399) (lf 3288719399)) (node (lf 6107586627) (lf 134703463465030) (lf 6107586627) (lf 6107586627)) (node (lf 8121147495) (lf 8191246189211708604484) (lf 8121147495) (lf 8121147495))) (node (node (lf 84022336846697872777953286) (lf 1026940568519524363) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447573) (lf 8855491096656953032756) (lf 103916265447573) (lf 103916265447573)) (node (lf 120410617757850) (lf 7969876220142187741192) (lf 120410617757850) (lf 120410617757850)) (lf 3318163)) (node (node (lf 6375596059) (lf 1080962874132037656) (lf 6375596059) (lf 6375596059)) (node (lf 69823350956063) (lf 9150666030031676768320) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892455) (lf 693635711844433940) (lf 1892455) (lf 1892455)) (lf 3244337))) (node (node (node (lf 319495) (lf 3539321) (lf 319495) (lf 319495)) (node (lf 11879637129) (lf 981870486714220572) (lf 11879637129) (lf 11879637129)) (node (lf 5973352457) (lf 1103478674856214536) (lf 5973352457) (lf 5973352457)) (node (lf 140203907735727) (lf 7010528450110397169700) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5436219409) (lf 981883680853491723) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 9150620983040286703660) (lf 12819226791) (lf 12819226791)) (node (lf 52232775720983) (lf 5534689829625983565832) (lf 52232775720983) (lf 52232775720983)) (lf 16577781975)) (node (node (lf 48930482233367) (lf 1080989262411497483) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091735) (lf 1144014369366638646) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967070927) (lf 6272559594774731063308) (lf 14967070927) (lf 14967070927)) (lf 3211535)) (node (node (lf 35736342700049) (lf 126450682986520) (lf 35736342700049) (lf 35736342700049)) (node (lf 140200551833775) (lf 1053967664244621396) (lf 140200551833775) (lf 140200551833775)) (node (lf 1108016365720846534) (lf 828759098391920660) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3408193)))) (node (node (node (node (lf 155659) (lf 3490133) (lf 155659) (lf 155659)) (node (lf 15235063971) (lf 1080990361923141656) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933327044768) (lf 8855464093750886432854) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1630363545428901930) (lf 828750302432985110) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1155085) (lf 125351036649483) (lf 1155085) (lf 1155085)) (node (lf 11745452195) (lf 9371972895929856196636) (lf 11745452195) (lf 11745452195)) (node (lf 13557596300) (lf 1103472078725873686) (lf 13557596300) (lf 13557596300)) (node (lf 141303419363505) (lf 999890383050244134) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013723795) (lf 105562445086784) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607917) (lf 963869282075836468) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798001593970114710) (lf 828750301493461000) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 69826438225983)) (node (node (lf 14698111123) (lf 85767544340504) (lf 14698111123) (lf 14698111123)) (node (lf 16711688377) (lf 9150639002936354357302) (lf 16711688377) (lf 16711688377)) (node (lf 17181688024) (lf 693631313797922828) (lf 17181688024) (lf 17181688024)) (lf 3277083))) (node (node (node (lf 1335435) (lf 3375461) (lf 1335435) (lf 1335435)) (node (lf 15369281699) (lf 6715425576528734748700) (lf 15369281699) (lf 15369281699)) (node (lf 6778691653) (lf 9150621008329054142554) (lf 6778691653) (lf 6778691653)) (node (lf 1974509) (lf 882787995705966614) (lf 1974509) (lf 1974509))) (node (node (lf 647179) (lf 85767544340491) (lf 647179) (lf 647179)) (node (lf 130304007577771) (lf 8412535047308448284716) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972619) (lf 1103478676869480486) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 999907981276201030) (lf 2023651) (lf 2023651))) (node (node (lf 85771907383428) (lf 128649974677515) (lf 85771907383428) (lf 85771907383428)) (node (lf 1499315) (lf 8855419039062914973748) (lf 1499315) (lf 1499315)) (node (lf 6376087627) (lf 891813890416492552) (lf 6376087627) (lf 6376087627)) (lf 2105599)) (node (node (lf 103914654638229) (lf 1035922479140667416) (lf 103914654638229) (lf 103914654638229)) (node (lf 1548445) (lf 8634058116775067467840) (lf 1548445) (lf 1548445)) (node (lf 15504007331) (lf 101164465651724) (lf 15504007331) (lf 15504007331)) (lf 3309863))) (node (node (node (lf 10000343173) (lf 3359091) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 8486322014807327686684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4765294601) (lf 8855491124144743727206) (lf 4765294601) (lf 4765294601)) (node (lf 110620845065368920025317422) (lf 828753601639006240) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695919) (lf 981879282806915083) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 1144008871808499756) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 134706147819630) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 909835981749305414) (lf 8523800663) (lf 8523800663))) (node (node (lf 118208171532435) (lf 1080983766396960858) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857884217955877012) (lf 9372026952319524274228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826911) (lf 7969885227341442498568) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 10805829787) (lf 981884780365135896) (lf 10805829787) (lf 10805829787)) (node (lf 12953575607) (lf 1035945568885194836) (lf 12953575607) (lf 12953575607)) (node (lf 6912794663) (lf 7305631310497920057364) (lf 6912794663) (lf 6912794663)) (lf 3424565))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 12416491657) (lf 1080949679992766492) (lf 12416491657) (lf 12416491657)) (node (lf 12175256455500754599946) (lf 1103492968507588616) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140203773485263) (lf 7305793448880598712356) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11879456909) (lf 1035926879402246196) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622125) (lf 7084369478396991160372) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038939215151126) (lf 7231790284410349322248) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 206716307161176)) (node (node (lf 48930482233353) (lf 1053968763756265483) (lf 48930482233353) (lf 48930482233353)) (node (lf 135802505322647) (lf 8855401025763917086774) (lf 135802505322647) (lf 135802505322647)) (node (lf 17114587351) (lf 7231790286609372577804) (lf 17114587351) (lf 17114587351)) (lf 3326223)) (node (node (lf 10805829789) (lf 139646433132568) (lf 10805829789) (lf 10805829789)) (node (lf 35738356162593) (lf 1053968763756265556) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720617126) (lf 882806691967041556) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3522881)))) (node (node (node (node (lf 548899) (lf 3424599) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 1144046255204073496) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 9150621006130030886998) (lf 13356277955) (lf 13356277955)) (node (lf 131407411962059) (lf 738672807629848598) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 9887652997285959254020) (lf 131948911722503) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1417261) (lf 9150638988642703196188) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1103472079396962336) (lf 1695823) (lf 1695823)) (node (lf 140753663541424) (lf 891806190077001770) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 7748434236364146507923) (lf 1116998268757737483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686353) (lf 1053941275965423668) (lf 16174686353) (lf 16174686353)) (node (lf 48934106603545) (lf 6272631650169745866760) (lf 48934106603545) (lf 48934106603545)) (lf 14093884494345342271550)) (node (node (lf 18143888236557) (lf 1035913683047514136) (lf 18143888236557) (lf 18143888236557)) (node (lf 12684976283) (lf 981890277923520576) (lf 12684976283) (lf 12684976283)) (node (lf 17181638816) (lf 720652911562194956) (lf 17181638816) (lf 17181638816)) (lf 3178785))) (node (node (node (lf 1597603) (lf 3539301) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 8043591149838238384156) (lf 15369347237) (lf 15369347237)) (node (lf 1630279) (lf 9371999951612480929882) (lf 1630279) (lf 1630279)) (node (lf 1941677) (lf 999881586957221910) (lf 1941677) (lf 1941677))) (node (node (lf 1187975) (lf 1026906486007955484) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 7896071249239915102252) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845519) (lf 1103512761730449446) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 122058139484240) (lf 1859763) (lf 1859763))) (node (node (lf 98966516703364) (lf 136348502523988) (lf 98966516703364) (lf 98966516703364)) (node (lf 1466515) (lf 8634103146174271488052) (lf 1466515) (lf 1466515)) (node (lf 12765570287405265141786) (lf 999900281473581064) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 17249018049)) (node (node (lf 846763051944411276) (lf 819754091852234776) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058221) (lf 8634103152771341254720) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 6493929535256949604372) (lf 1876069) (lf 1876069)) (lf 3244331))) (node (node (node (lf 11074117765) (lf 3539315) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 9371765730346996776988) (lf 15503581351) (lf 15503581351)) (node (lf 5973270537) (lf 9372063008604333998182) (lf 5973270537) (lf 5973270537)) (node (lf 132507192090855) (lf 1071957877122252832) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2214731789) (lf 1116987273641295883) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 8634058105779951190060) (lf 7449600047) (lf 7449600047)) (node (lf 5973385299) (lf 1103512763877933126) (lf 5973385299) (lf 5973385299)) (node (lf 7986667575) (lf 8191327255104513048646) (lf 7986667575) (lf 7986667575))) (node (node (lf 963857191810515078) (lf 1117012562409111563) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638307581975) (lf 9150449851752004452406) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364418639) (lf 972852292208951304) (lf 69825364418639) (lf 69825364418639)) (lf 3227913)) (node (node (lf 10671579287) (lf 105558753935384) (lf 10671579287) (lf 10671579287)) (node (lf 106115691372719) (lf 1144031961552699476) (lf 106115691372719) (lf 106115691372719)) (node (lf 108203214782563297027211302) (lf 6272631656766815633428) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359031))) (node (node (node (lf 9739988966106397196292) (lf 3473791) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768164659336) (lf 8412679153700431380508) (lf 96768164659336) (lf 96768164659336)) (node (lf 15772278987) (lf 1103472078054785036) (lf 15772278987) (lf 15772278987)) (node (lf 9372026984762366017742) (lf 999889283538616356) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 792721505079361672) (lf 1080962874132037643) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11215908654132681342992) (lf 8486322028001467220020) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610110881991) (lf 8191020976244990836744) (lf 122610110881991) (lf 122610110881991)) (lf 1153058410315284664)) (node (node (lf 10330573015638421438472) (lf 1117019159478976523) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 9076626847213796245654) (lf 8634058111277509328950) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245099727) (lf 7969660049559096819724) (lf 122610245099727) (lf 122610245099727)) (lf 3162391)) (node (node (lf 12953329821) (lf 1080981565829988376) (lf 12953329821) (lf 12953329821)) (node (lf 175926222913568) (lf 1080992560946430036) (lf 175926222913568) (lf 175926222913568)) (node (lf 8121098343) (lf 999900282278887444) (lf 8121098343) (lf 8121098343)) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 1204357) (lf 1204357)) (node (lf 29140078338083) (lf 7084324429206577840156) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624729795) (lf 9150666042126304673878) (lf 13624729795) (lf 13624729795)) (node (lf 1071986469458690218) (lf 792716003158392854) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 11611021453) (lf 774704906874748956) (lf 11611021453) (lf 11611021453)) (node (lf 26941055082509) (lf 810742496564248620) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 1103475378200330276) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 882809992917844030) (lf 811091) (lf 811091))) (node (node (lf 29139004497941) (lf 117657073008724) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 8412679166894570913844) (lf 3691421747) (lf 3691421747)) (node (lf 8120901717) (lf 7231871349203642138632) (lf 8120901717) (lf 8120901717)) (lf 140204310257855)) (node (node (lf 2214830093) (lf 1144000075715018776) (lf 2214830093) (lf 2214830093)) (node (lf 104466222563498) (lf 1080969471202066496) (lf 104466222563498) (lf 104466222563498)) (node (lf 7181492323) (lf 828753600296828940) (lf 7181492323) (lf 7181492323)) (lf 3326241))) (node (node (node (lf 2483101701) (lf 3391851) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 8855247889082935050268) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023109831) (lf 8855473108646722584676) (lf 127008023109831) (lf 127008023109831)) (node (lf 69826572574823) (lf 720660608143589402) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1302667) (lf 1053928083772227612) (lf 1302667) (lf 1302667)) (node (lf 8707709974640019669132) (lf 9150449846254446313516) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 134701986218032) (lf 6107603027) (lf 6107603027)) (node (lf 2007269) (lf 972881979022901310) (lf 2007269) (lf 2007269))) (node (node (lf 30238650343447) (lf 1080981567373705302) (lf 30238650343447) (lf 30238650343447)) (node (lf 1387137825643986964) (lf 8634112153373526245428) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 120410684874907) (lf 855758701360300040) (lf 120410684874907) (lf 120410684874907)) (lf 3195139)) (node (node (lf 2214846487) (lf 981883680853491736) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211759) (lf 8855473088855513284672) (lf 35738356211759) (lf 35738356211759)) (node (lf 1099008066820260004) (lf 675621313334919188) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3457325))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 11879637157) (lf 8412580074508629049372) (lf 11879637157) (lf 11879637157)) (node (lf 5436383241) (lf 1103458883646619656) (lf 5436383241) (lf 5436383241)) (node (lf 140203907735783) (lf 891800692518862880) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3288473609) (lf 864790088797028363) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 8486529189186280128556) (lf 16040468655) (lf 16040468655)) (node (lf 5973385237) (lf 6272523563778688778248) (lf 5973385237) (lf 5973385237)) (lf 16712130743)) (node (node (lf 18143619768341) (lf 1035953267681312868) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512780695877238806) (lf 1035927976699134006) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913288357382577569822) (lf 5682263784414951669772) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3244301)) (node (node (lf 14966579351) (lf 1116998268757737496) (lf 14966579351) (lf 14966579351)) (node (lf 12819292319) (lf 1080983764853276756) (lf 12819292319) (lf 12819292319)) (node (lf 135805726941383) (lf 747678907372978196) (lf 135805726941383) (lf 135805726941383)) (lf 3277119))) (node (node (node (lf 106507) (lf 126452897726475) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 8412697168098940895260) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 1103489670241091596) (lf 129207314800843) (lf 129207314800843)) (node (lf 9372026984762097385646) (lf 882806693175001126) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5570207763) (lf 100064618512438) (lf 5570207763) (lf 5570207763)) (node (lf 132503030849709) (lf 9371765743541136310324) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976631495) (lf 7231799291609604079624) (lf 122609976631495) (lf 122609976631495)) (lf 2105589)) (node (node (lf 87421711769747) (lf 1117024657037197323) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416639157) (lf 8486529194683838267446) (lf 12416639157) (lf 12416639157)) (node (lf 140202699612319) (lf 6051207673089068548108) (lf 140202699612319) (lf 140202699612319)) (lf 3293463)) (node (node (lf 2617548835) (lf 1080983764853276696) (lf 2617548835) (lf 2617548835)) (node (lf 106115691323553) (lf 1144046255204073556) (lf 106115691323553) (lf 106115691323553)) (node (lf 925797) (lf 8781505944386189901844) (lf 925797) (lf 925797)) (lf 3260753))))) (node (node (node (node (node (lf 286725) (lf 3375445) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 1080989262411497496) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595545776) (lf 9150566962934502342742) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61030076604459) (lf 999880487445594132) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1269899) (lf 117656804573208) (lf 1269899) (lf 1269899)) (node (lf 11611234467) (lf 8634103132980131954716) (lf 11611234467) (lf 11611234467)) (node (lf 15906463885) (lf 1103478675661520916) (lf 15906463885) (lf 15906463885)) (node (lf 62129856716849) (lf 999900283486847014) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013707411) (lf 1116992772475125814) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 8633941016587685855284) (lf 11879686289) (lf 11879686289)) (node (lf 135804116066455) (lf 7305604282303086018568) (lf 135804116066455) (lf 135804116066455)) (lf 1941693)) (node (node (lf 14698127515) (lf 810733698323546136) (lf 14698127515) (lf 14698127515)) (node (lf 12953526453) (lf 8855473083357955145782) (lf 12953526453) (lf 12953526453)) (node (lf 14967054497) (lf 7231817308207136849932) (lf 14967054497) (lf 14967054497)) (lf 3522841))) (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 8486276978811053899804) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8338874188302428700867) (lf 9150612001129799385178) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941739) (lf 1071957876451164182) (lf 1941739) (lf 1941739))) (node (node (lf 6346382602072256233604) (lf 819740903416971292) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351106279510409228) (lf 9150395803058917769260) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731143) (lf 134701180911652) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 107764488208452) (lf 2007267) (lf 2007267))) (node (node (lf 83418980732527781374738436) (lf 126452897726548) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482931) (lf 8412697181293080428596) (lf 1482931) (lf 1482931)) (node (lf 16644776150) (lf 7305703361494888349704) (lf 16644776150) (lf 16644776150)) (lf 1153061708313116862)) (node (node (lf 103914654638235) (lf 963864884028997656) (lf 103914654638235) (lf 103914654638235)) (node (lf 1581245) (lf 8486466149786613104704) (lf 1581245) (lf 1581245)) (node (lf 15369789603) (lf 7010555458514021908492) (lf 15369789603) (lf 15369789603)) (lf 3211559))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 7896026204447548293148) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486466157489704943750) (lf 9150666049822886068324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826438291503) (lf 855768596964950042) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695879) (lf 94567060373548) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 1053936877918912556) (lf 4228259887) (lf 4228259887)) (node (lf 102157552558725185994768402) (lf 16443179088) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147479) (lf 909834882237677636) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517438318590189256710) (lf 1035947770123173978) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 9150639001836842729524) (lf 101716973625493) (lf 101716973625493)) (node (lf 745557) (lf 8191237149027105013768) (lf 745557) (lf 745557)) (lf 3350935)) (node (node (lf 4228112407) (lf 1116991671687872536) (lf 4228112407) (lf 4228112407)) (node (lf 69823216672815) (lf 9372062987713613070400) (lf 69823216672815) (lf 69823216672815)) (node (lf 6913024039) (lf 6493974571253223391252) (lf 6913024039) (lf 6913024039)) (lf 3309873))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 12416508041) (lf 1026906483659014172) (lf 12416508041) (lf 12416508041)) (node (lf 663561) (lf 134702523547656) (lf 663561) (lf 663561)) (node (lf 140203773485287) (lf 828759099465662500) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 82209907429036952849055752) (lf 1026919677798285319) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16040452263) (lf 9150638997438796218412) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470487) (lf 6493920521460625080328) (lf 52232641470487) (lf 52232641470487)) (lf 16577781943)) (node (node (lf 48929945346057) (lf 1117018059967332363) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107859607) (lf 8043744286519220420662) (lf 101717107859607) (lf 101717107859607)) (node (lf 17114587355) (lf 6493920523659648335884) (lf 17114587355) (lf 17114587355)) (lf 3244303)) (node (node (lf 10625473221738958618640) (lf 128649974677528) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 140200551833759) (lf 1080989262411497556) (lf 140200551833759) (lf 140200551833759)) (node (lf 1108016365720846502) (lf 7010555462912068419604) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440961)))) (node (node (node (node (lf 286731) (lf 3539285) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 1080992560946429976) (lf 11476983971) (lf 11476983971)) (node (lf 9445602263833815416992) (lf 9150611998930776129622) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1630361895557480490) (lf 720658409120333846) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 80999653353768227677749252) (lf 126452897726488) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15772016811) (lf 8634112140179386712092) (lf 15772016811) (lf 15772016811)) (node (lf 15839346828) (lf 1103473178237517846) (lf 15839346828) (lf 15839346828)) (node (lf 140753663541484) (lf 828759099868315690) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161207443) (lf 1026926274868150283) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833297) (lf 981883680853753908) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 7231844327605877866504) (lf 1777753) (lf 1777753)) (lf 1720444884563640414)) (node (node (lf 8043492070650799079562) (lf 963856087935844376) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1116998273120780468) (lf 9150666024534118629430) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14899937440) (lf 8191048000041778364428) (lf 14899937440) (lf 14899937440)) (lf 3293467))) (node (node (node (lf 1597579) (lf 3391845) (lf 1597579) (lf 1597579)) (node (lf 125905692565667) (lf 7084360458003596869660) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543875) (lf 9371981937213971415130) (lf 15369543875) (lf 15369543875)) (node (lf 16175177901) (lf 891795194960723990) (lf 16175177901) (lf 16175177901))) (node (node (lf 647215) (lf 981870486713761799) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 9150404810258172526636) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 134702523793446) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 1071965575314260038) (lf 2023635) (lf 2023635))) (node (node (lf 98966516703378) (lf 131950455947348) (lf 98966516703378) (lf 98966516703378)) (node (lf 12282388643) (lf 9150566944242804670516) (lf 12282388643) (lf 12282388643)) (node (lf 6107586635) (lf 909828288926007304) (lf 6107586635) (lf 6107586635)) (lf 17249067201)) (node (node (lf 103914654638221) (lf 1080958476085461016) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559221) (lf 8855419045659984740416) (lf 12953559221) (lf 12953559221)) (node (lf 15772442819) (lf 972878683977744396) (lf 15772442819) (lf 15772442819)) (lf 3326247))) (node (node (node (lf 11074084997) (lf 3391859) (lf 11074084997) (lf 11074084997)) (node (lf 12282290339) (lf 8633895967397272535068) (lf 12282290339) (lf 12282290339)) (node (lf 663623) (lf 9150639029324633423974) (lf 663623) (lf 663623)) (node (lf 110621361578709332567638062) (lf 891813892027105312) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7600842271574581133446) (lf 1026915279751708683) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 8043744281021662281772) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 1103490773510832196) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 8191264204709729747014) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782145171) (lf 1080983764853276683) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424645268) (lf 9372062981116543303732) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232909938767) (lf 8191246156226359771144) (lf 52232909938767) (lf 52232909938767)) (lf 3383707)) (node (node (lf 10805829783) (lf 1026920777309929496) (lf 10805829783) (lf 10805829783)) (node (lf 12953575599) (lf 1053959967663112276) (lf 12953575599) (lf 12953575599)) (node (lf 61029808365607) (lf 720657309608706068) (lf 61029808365607) (lf 61029808365607)) (lf 3473717))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 12416589961) (lf 1116978477548601372) (lf 12416589961) (lf 12416589961)) (node (lf 12175328519692063694858) (lf 134699301863432) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 140203773485231) (lf 882795692287361060) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805715081) (lf 1035926877187244043) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605713) (lf 819754093865517108) (lf 35737416605713) (lf 35737416605713)) (node (lf 103367511405016791359471638) (lf 7305577260705321746440) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 136905775325369)) (node (node (lf 10330573015638421454868) (lf 1080990361923141639) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 7010591510958326464662) (lf 9150548930943806783542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967038111) (lf 7305577262904345001996) (lf 14967038111) (lf 14967038111)) (lf 3490065)) (node (node (lf 12953329823) (lf 981902372551442456) (lf 12953329823) (lf 12953329823)) (node (lf 175926223028272) (lf 1080990361923141716) (lf 175926223028272) (lf 175926223028272)) (node (lf 7584145509) (lf 891813891221798932) (lf 7584145509) (lf 7584145509)) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 1144050653250650136) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 9371981935014948159574) (lf 13624713411) (lf 13624713411)) (node (lf 131407411962027) (lf 828753600967917590) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 9731940485) (lf 136348502523928) (lf 9731940485) (lf 9731940485)) (node (lf 26941055131685) (lf 9371999917527620468764) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 1103473178908606496) (lf 5436465227) (lf 5436465227)) (node (lf 140753663525040) (lf 7305766433879904206896) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1220629) (lf 1144019866924613639) (lf 1220629) (lf 1220629)) (node (lf 132504104607889) (lf 1080962874132299828) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120901719) (lf 6493992579054663139336) (lf 8120901719) (lf 8120901719)) (lf 141304358887615)) (node (node (lf 15944730714125) (lf 1053928081825431576) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819259563) (lf 1026926274868314176) (lf 12819259563) (lf 12819259563)) (node (lf 1859683) (lf 828752500785184780) (lf 1859683) (lf 1859683)) (lf 3211553))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 8412526031313100505116) (lf 12148056197) (lf 12148056197)) (node (lf 6912925767) (lf 9150666044325327929434) (lf 6912925767) (lf 6912925767)) (node (lf 1957999) (lf 1071939182068891670) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 1026906483658555403) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486564) (lf 8043645201829859950636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1513271052884099088) (lf 1103478677137915946) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1728691) (lf 882809985938522174) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 136347495596043) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 8855464075059188760628) (lf 1482805) (lf 1482805)) (node (lf 122610245066955) (lf 1071957875511640072) (lf 122610245066955) (lf 122610245066955)) (lf 2105585)) (node (node (lf 846764701413179532) (lf 864790088797028376) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12685058205) (lf 8855464081656258527296) (lf 12685058205) (lf 12685058205)) (node (lf 6778560549) (lf 828744804740546580) (lf 6778560549) (lf 6778560549)) (lf 3375405))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 864776895999770652) (lf 15503646887) (lf 15503646887)) (node (lf 581641) (lf 9150666053121420951658) (lf 581641) (lf 581641)) (node (lf 140203907735787) (lf 855771895499833376) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3288473613) (lf 1144008871808172043) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 8855419034664868462636) (lf 11879702699) (lf 11879702699)) (node (lf 5704933445) (lf 134706147213392) (lf 5704933445) (lf 5704933445)) (node (lf 17114800375) (lf 8781650087062056714310) (lf 17114800375) (lf 17114800375))) (node (node (lf 963870385950048390) (lf 1117012563684425818) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11437260579116744491030) (lf 963870381587464246) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825364418591) (lf 999873890375827464) (lf 69825364418591) (lf 69825364418591)) (lf 3293449)) (node (node (lf 12819095707) (lf 963875879145439256) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372703) (lf 1026940568519524436) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407143526599) (lf 6493992585651732906004) (lf 131407143526599) (lf 131407143526599)) (lf 3408183))) (node (node (node (lf 9731907717) (lf 3506559) (lf 9731907717) (lf 9731907717)) (node (lf 101166211170440) (lf 8486466129995403804700) (lf 101166211170440) (lf 101166211170440)) (node (lf 14698504387) (lf 1103473177566429196) (lf 14698504387) (lf 14698504387)) (node (lf 9372026984762366017710) (lf 828755801064947750) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1204243) (lf 1116991671687872523) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 8633895980591412068404) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610110881943) (lf 8781316786604770230280) (lf 122610110881943) (lf 122610110881943)) (lf 9445854497302812229816)) (node (node (lf 10404098780955983101962) (lf 1117019160754192486) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653869361651826838) (lf 8855419040162426601526) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202699612375) (lf 8191020978444014092300) (lf 140202699612375) (lf 140202699612375)) (lf 3211543)) (node (node (lf 12953329809) (lf 1117010363385823256) (lf 12953329809) (lf 12953329809)) (node (lf 106115691421873) (lf 1117021358502264916) (lf 106115691421873) (lf 106115691421873)) (node (lf 925799) (lf 1071957876316946452) (lf 925799) (lf 925799)) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3244383) (lf 1335429) (lf 1335429)) (node (lf 29140078338053) (lf 774704903452196892) (lf 29140078338053) (lf 29140078338053)) (node (lf 14161600707) (lf 9372026971011221946454) (lf 14161600707) (lf 14161600707)) (node (lf 1071986469458493610) (lf 855785094336987158) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 95118293049477) (lf 774704900767711243) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068262641749675245580) (lf 7896017206044386557996) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5302214727) (lf 1103478676735262756) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 891817192172601406) (lf 811059) (lf 811059))) (node (node (lf 46731190542357) (lf 125351037140999) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187619) (lf 8486466143189543338036) (lf 3557187619) (lf 3557187619)) (node (lf 5973385241) (lf 7305658325498614562824) (lf 5973385241) (lf 5973385241)) (lf 140203773386943)) (node (node (lf 1946329101) (lf 810742494416699416) (lf 1946329101) (lf 1946329101)) (node (lf 104466222563482) (lf 1116998268757901376) (lf 104466222563482) (lf 104466222563482)) (node (lf 106993846205060452603936802) (lf 828755799320117260) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3195173))) (node (node (node (lf 1409392645) (lf 3441003) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 9150395794262824747036) (lf 125905692565637) (lf 125905692565637)) (node (lf 963883583311200390) (lf 9150621013826612281444) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 69826572574767) (lf 828753601236353050) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1433739) (lf 1080949679992307723) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488437388) (lf 963864884029325356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 1103500667773452336) (lf 6107619411) (lf 6107619411)) (node (lf 2007221) (lf 1071961172301447230) (lf 2007221) (lf 2007221))) (node (node (lf 47830836387863) (lf 1080981567642140758) (lf 47830836387863) (lf 47830836387863)) (node (lf 169328347742228) (lf 8855473082258443518004) (lf 169328347742228) (lf 169328347742228)) (node (lf 122060489244874) (lf 7305793433487435923464) (lf 122060489244874) (lf 122060489244874)) (lf 3227907)) (node (node (lf 6375612447) (lf 1026919677798285336) (lf 6375612447) (lf 6375612447)) (node (lf 35738356211743) (lf 9150620994035402981440) (lf 35738356211743) (lf 35738356211743)) (node (lf 1099004218327990436) (lf 7969669061156398088212) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3522861))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 12416508069) (lf 8486367050803601473564) (lf 12416508069) (lf 12416508069)) (node (lf 729157) (lf 1103472077786349576) (lf 729157) (lf 729157)) (node (lf 132507192058063) (lf 8191246169420499304480) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5435957257) (lf 98965106884660) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 8855464070661142249516) (lf 11745452199) (lf 11745452199)) (node (lf 5704818709) (lf 6493884492663606050824) (lf 5704818709) (lf 5704818709)) (lf 17114783975)) (node (node (lf 13745439023113) (lf 1035953265466703883) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503480342) (lf 1053942375477051446) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12913288357382309134366) (lf 5903624713299868942348) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3260685)) (node (node (lf 14966841503) (lf 117653516222488) (lf 14966841503) (lf 14966841503)) (node (lf 17114325175) (lf 1117012562409111636) (lf 17114325175) (lf 17114325175)) (node (lf 135805726941351) (lf 6494019607249497178132) (lf 135805726941351) (lf 135805726941351)) (lf 3326271))) (node (node (node (lf 221195) (lf 85763786211339) (lf 221195) (lf 221195)) (node (lf 10994466657705893576714) (lf 8486484144393913319452) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 129207314768067) (lf 1103490769752735756) (lf 129207314768067) (lf 129207314768067)) (node (lf 9372022478413690945710) (lf 891813892429758502) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1812127763) (lf 1026920777309929483) (lf 1812127763) (lf 1812127763)) (node (lf 12953460911) (lf 864790090139303988) (lf 12953460911) (lf 12953460911)) (node (lf 118211661586583) (lf 7305586267904576503816) (lf 118211661586583) (lf 118211661586583)) (lf 2105581)) (node (node (lf 10671595675) (lf 1144046255204073483) (lf 10671595675) (lf 10671595675)) (node (lf 136901614297269) (lf 8634103147273783115830) (lf 136901614297269) (lf 136901614297269)) (node (lf 140202699579599) (lf 6272568601973985820684) (lf 140202699579599) (lf 140202699579599)) (lf 3326231)) (node (node (lf 2885984291) (lf 1117012562409111576) (lf 2885984291) (lf 2885984291)) (node (lf 141300197744817) (lf 1144050653250650196) (lf 141300197744817) (lf 141300197744817)) (node (lf 991333) (lf 882786896194338836) (lf 991333) (lf 991333)) (lf 3293521))))) (node (node (node (node (node (lf 548869) (lf 3391829) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 1117018059967332376) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595545760) (lf 9371927891819419615318) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1630363545429098570) (lf 1071938082557263892) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1400971) (lf 119855827861528) (lf 1400971) (lf 1400971)) (node (lf 129204227498147) (lf 8855464061865049227292) (lf 129204227498147) (lf 129204227498147)) (node (lf 15906414733) (lf 134702523645972) (lf 15906414733) (lf 15906414733)) (node (lf 7583965233) (lf 1071957877524906022) (lf 7583965233) (lf 7583965233))) (node (node (lf 14161191059) (lf 105562176651328) (lf 14161191059) (lf 14161191059)) (node (lf 16174686381) (lf 8855301945472603127860) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061571270) (lf 693629114774667272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140753864851644)) (node (node (lf 10671579283) (lf 819740897712504856) (lf 10671579283) (lf 10671579283)) (node (lf 136902151184565) (lf 9150620988537844842550) (lf 136902151184565) (lf 136902151184565)) (node (lf 17248805025) (lf 7305604284502109274124) (lf 17248805025) (lf 17248805025)) (lf 3162395))) (node (node (node (lf 1597575) (lf 3195235) (lf 1597575) (lf 1597575)) (node (lf 11611185315) (lf 8633850931400998748188) (lf 11611185315) (lf 11611185315)) (node (lf 1613893) (lf 9371972930014716657754) (lf 1613893) (lf 1613893)) (node (lf 15906726061) (lf 855766397941694486) (lf 15906726061) (lf 15906726061))) (node (node (lf 139271) (lf 864776894657298443) (lf 139271) (lf 139271)) (node (lf 97318390292645) (lf 819749695819005996) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 1103500666968145956) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 999906881764573252) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626131) (lf 126450682986507) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170915) (lf 8486484157588052852788) (lf 12148170915) (lf 12148170915)) (node (lf 1794139) (lf 855785093397463048) (lf 1794139) (lf 1794139)) (lf 17249067257)) (node (node (lf 86322065875085) (lf 981879282806915096) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548469) (lf 9150548936441364922432) (lf 1548469) (lf 1548469)) (node (lf 15772475619) (lf 792710505600253964) (lf 15772475619) (lf 15772475619)) (lf 3227943))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 8043600157037493141532) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436399685) (lf 9372026978707803340900) (lf 5436399685) (lf 5436399685)) (node (lf 110621361578709332567834702) (lf 882790194729222170) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1433759) (lf 94563637493771) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 1080958476085788716) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 134704671424600) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 972885277557784644) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279781031942) (lf 1035947767908483083) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857885867424759972) (lf 9371999930721760002100) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 745501) (lf 7453376393276635529224) (lf 745501) (lf 745501)) (lf 3449251)) (node (node (lf 6375596055) (lf 1144013269854748696) (lf 6375596055) (lf 6375596055)) (node (lf 69823216672799) (lf 981902372551442516) (lf 69823216672799) (lf 69823216672799)) (node (lf 7449927751) (lf 828750302298767380) (lf 7449927751) (lf 7449927751)) (lf 3375413))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (node (lf 12416589989) (lf 1035913683047972892) (lf 12416589989) (lf 12416589989)) (node (lf 729097) (lf 1103489669972656136) (lf 729097) (lf 729097)) (node (lf 131407411994831) (lf 7010555471708161441828) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 9731940489) (lf 1026919680147488820) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 9150666019036560490540) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 828743704423596040) (lf 52232641372183) (lf 52232641372183)) (lf 16577650871)) (node (node (lf 18143619751945) (lf 1117018061242564708) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669463) (lf 8412679167994082541622) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967070879) (lf 828743704692031500) (lf 14967070879) (lf 14967070879)) (lf 3260687)) (node (node (lf 10625612834976808763408) (lf 131948912214040) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 9371810785588483047582) (lf 1117018059967332436) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1071983720075411622) (lf 792714903646765076) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3473729)))) (node (node (node (node (lf 286739) (lf 3359063) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 1117021358502264856) (lf 12013854883) (lf 12013854883)) (node (lf 5033730115) (lf 9371972927815693402198) (lf 5033730115) (lf 5033730115)) (node (lf 131407546245291) (lf 6272631657866327261206) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 9887580933094851559428) (lf 126450682494987) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15771984035) (lf 8855473069064303984668) (lf 15771984035) (lf 15771984035)) (node (lf 129755929673868) (lf 1103478675795738646) (lf 129755929673868) (lf 129755929673868)) (node (lf 1153054011731837104) (lf 7010555475006696325162) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12013756563) (lf 1035933474257109003) (lf 12013756563) (lf 12013756563)) (node (lf 12953460881) (lf 1026919677798547508) (lf 12953460881) (lf 12953460881)) (node (lf 5973401685) (lf 7305631303900850290696) (lf 5973401685) (lf 5973401685)) (lf 1720444884563640382)) (node (node (lf 1286173) (lf 981870486713761816) (lf 1286173) (lf 1286173)) (node (lf 12819341483) (lf 9372062982216054931510) (lf 12819341483) (lf 12819341483)) (node (lf 140752388292768) (lf 7231844329804901122060) (lf 140752388292768) (lf 140752388292768)) (lf 3326235))) (node (node (node (lf 1335443) (lf 3424613) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 810733700471226396) (lf 12148121765) (lf 12148121765)) (node (lf 15369543813) (lf 8855491117547673960538) (lf 15369543813) (lf 15369543813)) (node (lf 1941733) (lf 8191246163922941165590) (lf 1941733) (lf 1941733))) (node (node (lf 81605370723245044590002182) (lf 981870486713761803) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460059277) (lf 9371765739143089799212) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972615) (lf 1103490771497566246) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 111063023091786) (lf 2023603) (lf 2023603))) (node (node (lf 98966046916740) (lf 131948912214027) (lf 98966046916740) (lf 98966046916740)) (node (lf 12282388627) (lf 9371927873127721943092) (lf 12282388627) (lf 12282388627)) (node (lf 6107521051) (lf 101164197216264) (lf 6107521051) (lf 6107521051)) (lf 17249018097)) (node (node (lf 846764701413228692) (lf 1116987273641295896) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953559213) (lf 9150566950839874437184) (lf 12953559213) (lf 12953559213)) (node (lf 15772442787) (lf 855760900383555596) (lf 15772442787) (lf 15772442787)) (lf 3162411))) (node (node (node (lf 13221568645) (lf 3424627) (lf 13221568645) (lf 13221568645)) (node (lf 15503515811) (lf 8855256896282189807644) (lf 15503515811) (lf 15503515811)) (node (lf 5436399625) (lf 9150666050922397696102) (lf 5436399625) (lf 5436399625)) (node (lf 110621361578709332299202606) (lf 101165807829024) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1187857) (lf 1035922479140667403) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 9150548925446248644652) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 134703328395332) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 972886377069412422) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782210711) (lf 1080983766665396314) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 864791189650931766) (lf 1499191) (lf 1499191)) (node (lf 69825364451415) (lf 8781541966586139164680) (lf 69825364451415) (lf 69825364451415)) (lf 3178761)) (node (node (lf 12819112095) (lf 1080963973643681816) (lf 12819112095) (lf 12819112095)) (node (lf 12953575583) (lf 1080981565829988436) (lf 12953575583) (lf 12953575583)) (node (lf 56631493189671) (lf 7969714097152671875092) (lf 56631493189671) (lf 56631493189671)) (lf 3506485))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 828759099600830600) (lf 1144000075715477532) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99740291233317385788735498) (lf 1103512759717183496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773452495) (lf 891802891542118436) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879456905) (lf 1053941277911760948) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 7896026217641687826484) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441748167) (lf 7453151213295266594824) (lf 119311441748167) (lf 119311441748167)) (lf 141303956054201)) (node (node (lf 10330573011789929414664) (lf 1080990361923141643) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651925158) (lf 8412697182392592056374) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114587343) (lf 7453151215494289850380) (lf 17114587343) (lf 17114587343)) (lf 3195157)) (node (node (lf 106113677893777) (lf 1026938369496236056) (lf 106113677893777) (lf 106113677893777)) (node (lf 175926223028256) (lf 1117019159478976596) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121016421) (lf 101165002522644) (lf 8121016421) (lf 8121016421)) (lf 3211591)))) (node (node (node (node (lf 1106053) (lf 3539287) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 6641602571436743295004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 8855491115348650704982) (lf 14161584323) (lf 14161584323)) (node (lf 131407411765419) (lf 747680006884605974) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 95118293082253) (lf 136347495104523) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 9150666010240467468316) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 134702523744288) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 855780691592855600) (lf 974931) (lf 974931))) (node (node (lf 46730922074131) (lf 117653516222471) (lf 46730922074131) (lf 46730922074131)) (node (lf 8855301943827497320592) (lf 1116991671688134708) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5973401625) (lf 738665111048454152) (lf 5973401625) (lf 5973401625)) (lf 140204310388959)) (node (node (lf 18143888187405) (lf 1080949679992307736) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819259547) (lf 1035933474257272896) (lf 12819259547) (lf 12819259547)) (node (lf 6913040483) (lf 7010501415318493364236) (lf 6913040483) (lf 6913040483)) (lf 3244321))) (node (node (node (lf 1089541) (lf 3178857) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 8486313007608072929308) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821735768159698950) (lf 9372026973210245202010) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856929895) (lf 7231844337501482516506) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433745) (lf 1035913685262712860) (lf 1433745) (lf 1433745)) (node (lf 8707655931444491223180) (lf 8412580083304722071596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 1103500667370799146) (lf 1728595) (lf 1728595)) (node (lf 1108019663920054450) (lf 891817185193279550) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 30238247673875) (lf 1035945568885194759) (lf 30238247673875) (lf 30238247673875)) (node (lf 169328347856932) (lf 9150611980239078457396) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245066907) (lf 7231979435594699227144) (lf 122610245066907) (lf 122610245066907)) (lf 17248952513)) (node (node (lf 1302559) (lf 98961684070424) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 9150611986836148224064) (lf 12684992669) (lf 12684992669)) (node (lf 1603336999258325028) (lf 7010438369321756573716) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391789))) (node (node (node (lf 11074183301) (lf 3375481) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 7896071240443822080028) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973352517) (lf 9372063010803357253738) (lf 5973352517) (lf 5973352517)) (node (lf 132507192090831) (lf 7305793446681575456800) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5435957261) (lf 819754097556504628) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 9150566939844758159404) (lf 11879702695) (lf 11879702695)) (node (lf 5704933397) (lf 5460866824533992112136) (lf 5704933397) (lf 5704933397)) (node (lf 16712130791) (lf 999910174259544138) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870386419851398) (lf 1144034161180262490) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11437512784544503578662) (lf 981884780365381686) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913148743045081579550) (lf 8191327221019652587528) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3178765)) (node (node (lf 14966579355) (lf 1026926274868150296) (lf 14966579355) (lf 14966579355)) (node (lf 140200686117047) (lf 1035947767908483156) (lf 140200686117047) (lf 140200686117047)) (node (lf 131407143526567) (lf 738671708118220820) (lf 131407143526567) (lf 131407143526567)) (lf 3424567))) (node (node (node (lf 79174032212100) (lf 3539327) (lf 79174032212100) (lf 79174032212100)) (node (lf 101166882275464) (lf 8855401011470265925660) (lf 101166882275464) (lf 101166882275464)) (node (lf 15772246211) (lf 1103475376589717516) (lf 15772246211) (lf 15772246211)) (node (lf 8855513644349823500462) (lf 828759099599880230) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1543675923) (lf 1144013269854748683) (lf 1543675923) (lf 1543675923)) (node (lf 11216124835161333678096) (lf 8855256909476329340980) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 135804250415303) (lf 6493929528659879837704) (lf 135804250415303) (lf 135804250415303)) (lf 1121531563521802424)) (node (node (lf 85232590831888008332066826) (lf 1144040757645852683) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653868811560468630) (lf 9150566945342316298294) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245099679) (lf 8781316788803793485836) (lf 122610245099679) (lf 122610245099679)) (lf 3227927)) (node (node (lf 864779649745649808) (lf 1026940568519524376) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691389105) (lf 1144042956669141076) (lf 106115691389105) (lf 106115691389105)) (node (lf 991335) (lf 855765298430066708) (lf 991335) (lf 991335)) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 7895981168451274506268) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235342531) (lf 8486529214475047567450) (lf 15235342531) (lf 15235342531)) (node (lf 1062978719843958954) (lf 891813891356016662) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10537246853) (lf 810733703893778460) (lf 10537246853) (lf 10537246853)) (node (lf 1351106279510458404) (lf 8043591158634331406380) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989323) (lf 134702523777060) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 104465953325118) (lf 679987) (lf 679987))) (node (node (lf 46730922074117) (lf 125353386082388) (lf 46730922074117) (lf 46730922074117)) (node (lf 3557187603) (lf 8634040095779488186420) (lf 3557187603) (lf 3557187603)) (node (lf 66526426865689) (lf 747672310303211528) (lf 66526426865689) (lf 66526426865689)) (lf 1153061708850118878)) (node (node (lf 10477894764999764770828) (lf 819749693805658136) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 104466222497946) (lf 1144019866924777536) (lf 104466222497946) (lf 104466222497946)) (node (lf 15504023779) (lf 7010528436916257636364) (lf 15504023779) (lf 15504023779)) (lf 3227941))) (node (node (node (lf 2483134469) (lf 3457387) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 9371756723147742019612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035941177349128326) (lf 9371981942711529554020) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826438324327) (lf 882806692369694746) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695883) (lf 1116978477548142603) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 981879282807242796) (lf 1433647) (lf 1433647)) (node (lf 5839151171) (lf 134702926594110) (lf 5839151171) (lf 5839151171)) (node (lf 2023543) (lf 891820483728162884) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 1026940568519524359) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973740181) (lf 9150620987438333214772) (lf 101716973740181) (lf 101716973740181)) (node (lf 122060489244826) (lf 7453367386077380771848) (lf 122060489244826) (lf 122060489244826)) (lf 3260675)) (node (node (lf 2080595991) (lf 1035926877187244056) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956087) (lf 8855491103254022799424) (lf 69823350956087) (lf 69823350956087)) (node (lf 9003074083391570215076) (lf 7231817312605183361044) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178801))) (node (node (node (lf 73735) (lf 3473785) (lf 73735) (lf 73735)) (node (lf 11208532105) (lf 8633941003393546321948) (lf 11208532105) (lf 11208532105)) (node (lf 565257) (lf 1103473177297993736) (lf 565257) (lf 565257)) (node (lf 132507192058031) (lf 999887084515360800) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288604689) (lf 98961684070411) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 9150611975841031946284) (lf 12819226795) (lf 12819226795)) (node (lf 12544182333624451366932) (lf 7305541231908302716936) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 17114783959)) (node (node (lf 48929945346069) (lf 1053967664244621323) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107957911) (lf 1080963973643927606) (lf 101717107957911) (lf 101717107957911)) (node (lf 105785658223678075989245982) (lf 6051198665889813790732) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3293453)) (node (node (lf 1318945) (lf 119852807913496) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 1144034160575987796) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 828755799856988180) (lf 131407143297191) (lf 131407143297191)) (lf 3350935))) (node (node (node (lf 352267) (lf 98965375057944) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 8855419025868775440412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 134699570298892) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 909828290939273254) (lf 1974385) (lf 1974385))) (node (node (lf 5570224147) (lf 1035927976698888203) (lf 5570224147) (lf 5570224147)) (node (lf 16174686383) (lf 7896071253637961613364) (lf 16174686383) (lf 16174686383)) (node (lf 135804653068487) (lf 675614716265152520) (lf 135804653068487) (lf 135804653068487)) (lf 2105533)) (node (node (lf 120407194837147) (lf 1144050653854679160) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526455) (lf 8855464076158700388406) (lf 12953526455) (lf 12953526455)) (node (lf 140202699579551) (lf 6493929530858903093260) (lf 140202699579551) (lf 140202699579551)) (lf 3408153)) (node (node (lf 2886000675) (lf 1144034160575987736) (lf 2886000675) (lf 2886000675)) (node (lf 106115557171361) (lf 8412697199984778100822) (lf 106115557171361) (lf 106115557171361)) (node (lf 991345) (lf 891794095449096212) (lf 991345) (lf 991345)) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p28947 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f5e42e87d68f0321743c047f590ba20ba3dbc8690f6d131642a84c48e7b215439e479f90aa1e7a3b8c8550ee11d8643287608fdb21943fa47eb8fda1faa3e8c7ed0fa11ef63f687bc8f0b1fb43c240e5904a039240ac8251029202e412880a9063212441f4829909220c2400c86d10011f7e43688388b3b1f7c2ce48278fbe211a411c7df10451ffe3ef87fe9043208442247a190421e8240fc843103d1e6642187988edb219c3b6473f90ce1cfa39dc8670e751e76433879c8d43214c350480390a21a82400c84b0d411676414859c8edb209c2ce44c59006131239fc801098903963b680e4802b1cfc00a473d8e7a005239dc73b00293d3e0318f4e9f7306e47dc4f87839e3e1a794c0871e513c8e0438f229e3f1ae478f46f98d721be277dc6b91df53bf635c8efc8b771aec2dd434b8d7a0d2a12cc06b04b10a460438290887f01b421f415180d205420abc06902ad05660348158814b020c052415580d205520a9c06902a516e635d85b88b831aec2e045bd8d7616f22dfc6bb0b7d0d2635e8348869b1af41a643478d7a0d1a379c6b90de51bde35c86f68deb1ae437a4ee1810a3b820c6c085031911060368440888701b4221443d80da10f2378c6d70de13c2635e8f089e0f106c7834fc3809e3be276dc06b1db53f0639587069f7f18bc3834fbd820204ba7ddc1cd1eb701a47ad4fb980fa03e40c881749f6f16b401a4fb585463ece3e687bb90921eea7bbc0db1eed3ec639a86949f5f01a40e681509f5b0ecc7d5c63305693d8e08583a28f633d8c3d84fa98c661222222c06d08891eae26385428f1b1ca4392440b8f1a1eaa201c40b0dfe100a3fbc7df0fed3e9e3ab878790ca1e1a7d2c07b01aa0a6c01f808c8e8300543a087aa9f4707340664f85882610c23b3cf850501091e0318246815f1d9c0574fa185fa03327cfc2ff01993e762c285089f371fb43f583f28fdf1e243f74f9981063d86044848c849309240574f4f85923d3a7acc30d01993d460578f61028911fe044847e909b01ac16b80cc80070d4c00147b3909a11fa3a9c7530f65213601380cc8f8b03ac34a476b8ed602ba1e4c70b07911d863b080ae8ef73d44123475590d22134350403b80be00ec039400587d60bda001c05f000620843d58245001e00147ac400380be1d543bd800284931f1412447db90861f6a7aec015015e3d7439d4f9785b619f27cac06903b613d40a94f8982023e223c6c8210f191d8e3b180ae9ebf02bc7af81749f270b6c3464f919f1e0fca13ec07f04f93dd63bb87968563020c07582b11ee93e3e42d87e48e8b1d143ff4f8d9f1a046c0908a689f1b279409189948e8320843a0485b90ba216a3b4c769015d3e2e40a882510e9201e43488069e97056c19c4f479e8e0cda435c86d10d63d2a7b6c0e71ed93e2603481d906c605427c3c3f901da07da7c2c0af1eba1ec23d7c8650f5d1e9e42a87a69f071e5c3a9c8550ea53dde0318f769f0301840578f61028d3dfe20a84909efb01ec14d80909ef71ec47b182f49ef3012c77c4f77807201ca3acc8670eb11efe3df82f49eeb014c0524f7390ce1ec23e2c7c50f4d3dc60f9840c9ed3018c7b44f6f81aa0a6c17a4f6d810601240524f6b8092012c0d94745815e1d143b547658eca02ba3f8c8550fe13da60ff82469ecf10442738436800701cc00181429ecb1d647b1c8670f811dde42a87769ec31ddc3e2c8550ec91d0e3a187c48ee721943b9478b90861e2a3d1c8650f451e2643387889ebf1e247aec8670ec51e4e3c981e49eb704040a847798ef2210c3d44f59828601cc3b988650e9d1dbe3ca88670edd3c160448f049eaf1d0c3d54f5583e616427a9c86f107721a441d4f518f5602bc3a187689e9f07fc12247bf815e1efc43287608fb3152c2c8474b8e52196c39042118e961f62107c20f04221ada793c3b11e4d1d363a6886a9e9b02642484f4b8d821c427a4c6eb06723d1e42c87c990d21f227a1c6bd1e851d363a688570dd53d161da87069e870c8c1a44f418d721cbc37946f18d721cbc3784f3f8d821baa79ec6cd0e211f4e3f087cb90da1f4a3a3c7cb07de1d1c3f24f3b90d621b43e34f3986360ce279bc13f06b1213e42786a08f07044408786b68e931d243c14f358d721bc2799c1f30b253cc63a387d706b1203e436880e9e5f0e741cf833105210c5642e87ca86030c5418080cc9e5b00bc01885b09e5702640f881b09e53085417082909e4f07bc04c81b09e4b04fc27542f185e2078c1f94f2385ba0a42790c62508f2122278fc7270de53c7636683bf06ad3c6e1ce83a1010e081c16f829089f7140427d81129e330224254841b08fd3c5e35e8385075a0d1a78acf151aa611346a546f98e621be278ac46108a23522789c2f50f4621943df4f1187520e82787c3af0e0d3c36036843f0dc610f2785c8430ef13c261d38325068d082e04383a08413082410586b69e0f01b4254843c9e0b12ac23f4f038d1a1a5416d8f018966033277fc10709a13bf639986f89df71b5c37b4ef981da01de03380769037219440d4ef7820204aa77ac6bd046e1702779c7390e0d3bc631986a71ddf0edc3834eed87621c1a416c86910593bae35386330e0d3ba63878ee790ae3b96436886a9dc71b1428c86ea9dc304440c64edf8d8e1baa76ec6eb0d320cda76dc20d05ba096276cc2ef053d) (ReplayFast.packedGroup 6 0xeac116897320ff1ae43978ff0a0fb18843835063883610fa825c7f5107940ce3978706a04f0cec7e9c69d0b6d251e3148694927321043de8ed8924f1f4419b488f83be163a116c927045a25ac2a28947111e3d6428889389eb311e47f1488f87e225dc44788591e7d08b6116895d0bf225bc315902b10821ef403d807f0e6a1a5417483071eb1223e7e9888f0e6a20ec813822d12ba21ec1d587070d4e418a45cc3250741223e4b7822d0bf22572116c88f10b21edc41d905b0d7608b438383ab10f7412c45c422d87e225dc040807f0e721cd4487896f20b225ac83d88cf10f601e403e807b00fe08b414488b91fc2151c819507b80f601fc81e505b87e225dc040807f0c52188c82d896ea0f31b9c28550778dce0dc283ac73720e70c4434750718e72162a837c0f10b160744781506d8e6a1c1a835c7350b2541a618d83bf06b136861158034911f3684493851f111d419e1d68706a0cb1f7c3da5063907640ac4b59061830a417e23c8542a0bb0a24788505b92d6416631c860aa0af168430c505583e6101a829c4790a79410e23a853ca077169401a50238e0a1bfc3464da187e23cfc4bb4d798e6e0c4420648ff8d763efa116c5a101461bfc37e82890c3e0aec6c18477047a08b40c080348a6714cc19c48198b4a168c01a45338d321baa1f8c72b11fe251c2b2881907e214cc47f89470aca35e46d0853f0e3e1c943519038903323fc4a38565207514ce299881910621eec03d807f0e0a409c4b7902312d6188c313895d119e0a8c150821f05d20bbc476890f070a0f4420250238a662064418902711fe251c2b2860307e13d6615088ce85f70bec7ac4da18a66206441890229b1b0ea43834d798a66206441886ad20461c7a299c87b00f214cc82190530d5a1c7c33186611af2251c2a3904d117135e6821853320a61ab438f86610cc61c8c43d807d010201ec03f84cd098e133c22289391b4216440e790211b1a361c27381531af13686356871f0cc2198c391853b03aa0e642c890211b41414e4938545128e412c45c853320a3061429f504f8cc61984826d0470b21412e2a48926a093198c0664f8f9f1e0fba823c1f103d60332822c1df0b21410e29983f111fe40ec4a3503d85de0a8281dc4790a8240f429e453380fa02042a585650ad6251c49c84bd0a650fc681d83f10d5a14f47e9c94711ff151449343f192d625bc040807f0e461c7c1dc86350c1620f4420885b0fd616442c583d103be143448783f107ba0bbc47f88cf1dbe18cc1d48fd312e540ee4b5903b0e461c7c256904185ce19da81dc6ad0d461afc36f86d5127225cc49385450a22251c375853f10b220ec81d503f8f7a0a8a81ec6ad0e461a9c3129038a077020403f860b205618d44ae87250c5e40e61c88706a06f0ee41f750358512186a819c479128d40c6144839aa05f081c148502d8c4a18bc4b5895d2057020403f9024a0530c0c202471b8e360e72811c08100fe18d432a9022a04f020403f86290c4225744b590258b321832811c60b12d51fce03187f30fe23d5c3b2800d048d408604180e90199407e209843c9eff3dfc23f4da781ba034406d8da6a03b1dcc3ab501b8b4e186280cc633091d405e0e2835302853f8e26385610a793f863118fe284ff0a540fe827e9f6f028c0d84ed78cf63f8433c4ecd8b5e3eda765cecd0932128c7654ecd9dae125c76650158baa176c35b46898d120c5a809c2d9062d40462b5858aa01f073c0fb500d883e107435b4f5f80fe0b2c7af500b876a0d1a3b3c07f05961d9a804c6610e3d401e1918346a00b12bc222500380d2076406650018dbe1cac2b587229fff0b6c18b868b8c561a2c3834ffd8c4a187a7fdc7d307d93fe62d085b89feb0f9c1d58ff49f4701a47d14ff78a4e05e20bac0fd02e93fd619583a09fe70f3c0664ff18c561c1a780c1dd1e013fbe2d3861e8caf195c0664fed904e1eb27f5c153006210f27f4c1e5011e1d643ca4fe7883210c27edc4b31fb53f9616185c90d06192a780c2e71e013f8e2d0861e9fc3169c2f44fdf8c42187a7c1cf8303c93f76257843c9fb71c747e8483f907e01ca7ecc4310c5e12327ebc3370f921f8c1f64015828a3c2c00a4fd58a8616027e9c6b90e0d3dd627181e51eea0512789c2c30b921a0c78982468f271d843c94fd185ce19ea7e7c127045200d27e6c4f502ad3f2e2098444856f0adc0fb4fc98b0a3cd27e3c71d0b013f16104823e9ef712c4209843e9ecf1af435c838c9eb720043e3486d8c4a3ec2434c6270569219e0ec8f5a90cb12c406642b7875606ca159c2b70e0a0aca13fc2c11ef609fa42ec1ad01492156312870690a71c7417383e690a300bc0858349047d213e31382b890971fac1f744198832105c35b471585ce1c541f348498e561b7c2b5871e908f1f2c3e34845868a210e02b812e907f1d441bac759011d0db61b686af06e920e61a781ff1e9e1e947b982808ef7018c3bd424980c60922002c2c5000920d624f8f6684170214105407380be01ca0bac07d02e909160318244812301ec048409380f6024a13fc07f04fd05de03e817682f301f40bc408d80f6023221bc065086d092e031824a828f01840a3414580c205120a1c061028511ae040846a88db0204236408f80f6023a140c07f050111be040846e905f2174427482590ba20d2409c85d1025)) (q (ReplayFast.packedGroup 6 0x45163f5887692df0edc4b75143875606140d751418f920ce289fc3ab036944f60b081671b7544ee89a8430a2730e9c3834885911a10d4442513780d601a41918372a26b01b403591338b3e17a278fc6d51e3d44c6161877aa25f0a44195912d87520e72895c1d3225313e40a9512783f644961688246809301240738076a24712c421f50098e524022890c6670b4e178a88fc6e10e414476052911b87561c1a5b5c53102f10f260e482d3079129de03081c70ed1253e07481a3014924f621186b6927702cc058841500b200d2498c2d705520834148492d9276400442486c707ba1b0c2b58931149e3e24496493192761b1c80083dd0a922d7a496c2e70e5624f42a28547126224b45f68a6b129719bc826493d85ce1cac614894b17b6253c3378549209a29fa49dc72b0d861b1436386bf16d624ec49e8c112236300c2b287230e3e0f8c3378bcf0a9229da88dc6c5223529de8268a76a23715145e751199efe123288bc15306ed25ce1d28972a22b07d42c8511388d2181a887d10f222226440908a64a223046c09189e0a21f26f451a811d161d44361d28706a217196c884c6dd0e3d409e37386b69e1f1ce478746f58db60e0c37a48098856202426f869b0d3e16dc86983389013202440688290fa2409a883c4c70a7a40b42855105839e4232881c6071ea61c32880c38b21c543fe23c848ea1fb167c2dc50fb8dfa11cc24650f990561f7c30350f78c6e166c30350f5877e0fba7f7c089010e3fba879cd191cf6112c73e50f19cea39fc3028e86a1df1b5c8714927924e20ca876c22f06992016402880f09d53f660448083005a00647ec848a8e971b743a54d9d85363672875d065053d43a604480850a81439e36b86f2a1cb10447ae50e38e661bca862c523218943863148706a1bf0c4434a50dd8c6a1c3a86dc6530d1d436611b85baa1af147c86ac1211e913e663158f98a1a720a43e650d18636046c19c50cf810602140d950cb8762020c04290ca9ccf193c41087689b4b0a6414a8da49b2f365c14b8e66a19b022404285650a81432e0f981b09e6f1b4c79b50c98d8e4322798cf3110e143261ac86eb0422218a833c6bd20cd1eae04480850f55431e35e8f44a18b1b6437a4d8b832e06446c550c3905e21c2109c213042a1ada860c6b7042a0e8285fc13308fd42f6364870ea17703c485cc1cf019942de2408706a16b03c4859c1d1019942c66f7845b1bd5250625884428e2710041fc8e948d27013403b441fa10a073c0fb8941083e1a4c36f90868d27073c20f8f89071a0c941da83e7017a030c17182d905be0e840d08181069608d41148237006a1c4c34990af8e6a18ac34750ada1322fd2349c693215717dc2fe85ff18751a4e34990a6a153428c5fe50a7985615145f747138dc616a42f246938bea17c462244ff8a8a30d220fc38d064a0ed435e81cf0772152c2b0856b0b0a161c1f38707017a030c16c82df0d260e840d0818106963ebc10c8235045208dc01a84c9083e142435586bf0dc6189438984ff214b2fbc2fa8bf889ff13fc29085f713c51c4e389851b0bee1bac852886b90d6215a852cc3f0bf63142389d0990e2630f42fd8c4e8e271c4c851c54518711c4e2cd87130c7e1c44415886f1076181c2348425084e16dc84dc545184913fe37588571dca1c445f885f117d1107e26484ff083e1ada7ffc72b0b1525060e781f710a625047c4c4c720a125060e782e707ce1b7c4298715210a0e3419281f7076a0ee40ef89410416426c827909d096219bc7ff834b1f12049c0d081291ef2142c1d084c91db600d41398285062d3ffe11b8ffea13723ec48388811266148484b4941839e0ed435e87150e0e0b9c1f3909b0cc2196c3148941213942862cc85b6a137073c17383e70dbe0ed435e87150e0e214c7ff86310c4608dc18b909b069642740d08f790cde0e8476d8272928315144a285f112813ffe0e782e707ce1b7c1da86bd0e2a1c1c42986250c663ffc84d909d095a19bc85083a11e363b6c1a58f7904e542861da86bd0342068c1a5848b213f016c7f3509da11a033404283a0a13701a4035806d018a142c33b86b10bd142662a28c30a12f3e3c76f50858db2421234cc4b10e3d0d760748d7086ab0d5434c835c84ff181413f50958a6211aa849c5df04b14246209848a82eb06fc0ba50858a46421283dc03f20f5423e31785b8a11b021c16f80cc9ea30ccc01a475380c23d4213ec75304f9422e0ff827ca113016c01a50878e561c7a842c7311e69420e2d486e50d6d420605c80b70e3a19e2184c309075e18cc3d8c09b05710bce16082f30f6209f283dc29b01223d967b282f4a0c713cc82dc4af088540b625490629dfb0c8c1da834886fb1b6c1be86f48e2718fc2cd87051dca1f7c38989778c120ee413d839a92e70f2c195839a92df028c0da496b87163bf24aec22f068d243e39987068267131c29f412d8266006c096487b8c721c3a116c22d10f50fc61c383b9080d08b611689730d720eac1f888ed8e621c1a467c2df07cd0fc6840896f07560fc44bb807b00fe1bf4476895d0c62416c31188cf108220c44b587bd10e618e415083f112ee08b44b982e905de243c1c584050de60ee435f870e91db18cc467902d0dfa42044b783ab045a25cc03d807f10821ef415182a120f6087c174890f11da07cc1c3840ca103) (ReplayFast.packedGroup 6 0x1d3c3b987870ec205142a68177110e061472447af80e601b403584651d123a6475b82c301b63aaa039c06d00d201ca200c2ef07e509f6200827d0f5d10062008d049a3b117c8c84d05818602cc66fc62b1ce11f6e13385ba8f5f01b48bc8401018202cc0fb858922351e560d6870684fb01b471483fe800704f4001806d08ca396a039c4651c59000e3ed8003027a256c034806d1c5a06ec06c803900e5000e09e895b02ce0364059806d00d601a400b818f032e06443ed8e891c5a36c472481bb014a0a4c00182b1055239bc749803b03f60b2413e400380d201b4716806b1d123a643ca8f7700061d3c75b87af0732422c74947db88ca04f23cac06d05860b3c1648e9507323a42307c5390919160e0dd80d900e50ffe22f8ccc827b01b4033895b1a5604f41ff8d4b0c1e343c6a4806700da01a467e81bb01ee056c0a287770f2e1df44118c69018202cc011801701c207943ca818f032e064466f8d05014a063431985270e0e160c6a684990aad1c4e0cb87128e7701fc0ff873a8e27034c04746898c5616ea307c06d00ce0ffc7b48d4a87ff01b403384611a9104f6033806d1a9204f42308d4a827b019c0368d4912b601a467e80f71a5631a472f813f02b604f468785890b0a35341ff87070c661264035806d00ce347406180b31f06183c16182cf05a2349438986891a9d183e7dc806b00da019c68e80c300ba009405787650f161f6c3d38f4f1a460a44308860f1a8e353c5b583c91a0a0e6469c4fb9818601b4033802500fe02046918d470c220a427c1c0c3016601b403380e31a4a18ac200831687ff030405983fe9ed3019c036858918d203040598d1b1cb23e0a72fc06700da138469580c101663da41ff8e5e9f071c1c1ffc3ff075607da7b4c06700da3524270895b1a1e03843ca8e5f80ce01b463485250e623da468d479580ce01b40348cfd037603dc0358d1d1cbe07943cb87950eee1e2480b8d3907223ee46824e5f80da019c0cb8cdf0166005c0c783a9014934f60cb8fe892e345d44b84d1b80da019c68d897192e234f268dc06722e9256e7c18e5f00da019c4ad917f1a55256e7c18e5f00da019c4ad8d1b1a79461e37e84909a3701b4033897188b235224adce5f1f06019c4ad844919d5256e68d8e5f1cda25c42a58023002e04bc1a285cb071214948c385bd12b6464e036806b0dc617a28bac44d22e9346e7c18e5f00da01ac0338d1d0892346a7c1c45f232501ce0b08f8300e5464e22a8e5f00da46462328ebea31f18a487e518b8aae208c3be5189869e092272fd1611cda25c42a580270046005c72f9189231611540338cf0a31b1154671518b889a46223a2c74509694626036806722ee458473689710a96009c01180171cbf39642188e5f025e1bbc1a285250b76461e03680690d621aac28551858c760efc85e480d901a1f4419e518399ce37b42278deea2c3019c8c1916108aa34ba8b0d183089e45828c1c06700da4606695917d88ca3aa28b8c6c50dd545b622f84671d8139b673684551d8539c6319831692e339c422a8970a29b07fc3bd4f699cb21c1a4b8c9711d8639c27a2c2c91ed13b0e03691789d5707140014e7192e239b603680671e2939ae31687069caf45f46a54e3988a2117469e4e29804e005c35d843092e338a44b88e571c71397e72c91709cbb0614195839c9caf019c22684491a82355472c858322e138e6714897100da019c01380171a9235342c184591ce234f2714c9711c52112c22d842700da01a401180171c723b447168585025e04ac72d8345031e03640b081bb22da39ba717c4551d5138a64b88e2f0b0601b401380171c5239c48ac8ea49c5325c471785850b06395c7a280d900da01a40118017229a04bc09586bd068a063c3838e591cbe113c7148e5d1cd5397e06c80691c5639b472ec1bb22d9396601380170c5e10c272bc06d004e005c7388e57089e3962717c06d004e005c7178e5d089e397c7648e719ce210c272fc5891cbd39760368027002e3b0c72e84310b1239c631791709c5f3d1403680690046005c06c84551d5638bc0dd812f02560d140c78e7122db3e0c01d4f4580da01a40138023002e45b4218812f02561aec3178f450b12160c72f81611c5e113c7194e5f9cbe113c72e516d80da01a48c0844f1d8638a42c2916ca3033b24715858502c239628bfc4491a5145f62248d42a2f721643e48f38a2f311942338ece92e325c4036806722ef33b42328dfea2bf1514443497188aa019c4b84201840608044004971a2be33c24adc95b12e145d62248d40a2e7167c2dd495b8bee17f44ad51718046005c09790c7025545be39b910c8bd71f2419e45e78bd61aac2f34e399d5236462258ea49b0f361c71c81951b21361e0cb81911b0d45b60b08e56a2d71b04386516988f218628b3c63301461242898c1fb22614596315868c882310442355163a2b234aa8b0c06d00ce1134695515f80da019c2268cec900b1b4c25c880509bd4576036806900ce113467e515b8c5216e28acc44f08b63a828abc6db0702438a8aac6310e0d3f5e18d8fd6a2a73d6c19b515187720dda698c6d50e4e3cd267ccd3102c633e28a7c15b19f14536011801702560ed409748eb91d605840b38db491d7371c0ae8e0a828f092c3bc8146916f23ac7a288b6a29733fc0ad8cf0a2930efc79e914787da))) (q (q (ReplayFast.packedGroup 6 0x1aa4383520d8e6a022444f8a2d23931a540f6830091b30eac0c28e9323920e7446c915e91cf152423880b308d2239c39a858b22da14340ef920d23c30eac0c291e0a41b28fc8dd8a2aa4170eac0c2853f0d4e41b2473c8e72413166439a916d240f077c7cdc68d0d2a18d41748f9aa0cb1664850842709221a3434a808b0c6a0ba430390650549481641587df0c0e18d434648e78656475c51a88e707560614749839d05be0f6c148909d003a480e04c812f0365480639791f8a3fb0e948b791150d5207b418080cd11320f348fe51ff83be0fca8fec2e1073547ee28d8ede9f3f0c4c7cf51f98db60e0c37951f78daa1c7a8fad1f1159143e631a90f8a2c30e948b04f9b9f36181a8f9c2e9215d47c610f91ef86360cda749c3ab1d2524f6210893ca3db1cbc34651eb874a40ca8f4c21f0679479e2cd863f0c0d479637982610d1d437686e868ca3c7077c8b651e18a7e1a9c38351c9830a4434353853ea1770e9419583cb07393a463728e58861b12b434640b388e20ea4044830d1d2206240c291c901650c361868ef18e6e42ea186c0890752475c23a8285061a3bc439a916d1dd614fc8efc18903ed4776869833aa3b72bc42f78af2a3b30c1c8e651a3877e468a7cdcf9b1081475e267818b0a7d45861e89160a3ab0f743708722a3a71b8c2f151d1895a19f28e7c84b10ed473611982b49cdf39bc39151cb96ae0efc5ef4f47897612e45ff47b186363d1a059c3a90e6a45b46c686a907361ec405981f68f630bec3d882e70d21472639b830b0d291ec617d87b10199470e05a91c2a38f1b7c35b513b875e44ea2f5c5eb0dd5471606483e6a387063405c803108fd47061bf836ca37f0ebc48751bd8e4e405a8ddc3bf212d46e6018801f025d46de31f8c1e818b009c06248ed8d7223b28dac4c9006946ce17483f29f233e4437551b18e6a162a8d7c6cd077e1c3a062c0c508fd46b6211847ea35721d438651a98e5644228d3c423082a16e28d2c37103a604240c651a38e8e3ce26a3c3d11a8d4686286858aa33f12b433c4ed58a9e3b525f5cbeb17e5467613b82a704e9466e36b85e29dab10d476a4beb8c762faa8ccc3150679465e31c863f17d9465609181211335464e31c863f1679464618386908bd717ac42c517f806a0ccc8bdc4cb0d6d45e6265814d20f145d60918121131140ce35c9032a2db1cd42c851618e521c8c3518706a2bf0b7c8264d478e5a351a487c6b9121d3bc60c2853f0e6a3bc28aec63717e121ae43586eaa2770c0c15e5135a2f63b7a895d0590c72449641888730e1d08f6217823d0b7d0c36059809b061a00d2885c82f107942ee1858f76a12718ec85e508b8b22072c0fb50578396033281fc42f09210c36186849100b60af2815c2330b75351e39287230dba351a80bc6d50e453f3e17086789eeb08d47e74f5f837a3dd26d2c1c11ebd1d9e0e0876690a3040442847af81a61eba6cbcda51b2d157624c855c9a4b1b1469248858c4e22127bec03f1ef91cee031873a9fd311548b64b6b83862daa7dcc0d7011d3e0e16c90ba9eef18ac34a400581be001241ac065106904f60eb813c90f303ac43c4713807a1c4a7b4c1cd02a53d3e084912a9e530b948494f23877e3cf2429c1dd10a538a61928e289e2b188c82b4ec38e624312755c72922153a6630a8f289d2b06142a04e93830a3a4629f86b507413a2625982e1019939c625784f3203d39be357839a9cdb087c1514e6ba0b225a272fd02b043e40fc4204e5986560dba479c62b11e618bc2fd88e891c7238c2a288de9c930e2c78f4e2d90821ef41504e29874e0e6a6d8c01b006210c242ec0e910b9353e35985e89a97168431185ba883f0fe420f4d49864a0e9c1ce4d47895a0b8430b86769a7b15d40994d398e561c8a692c511097213b2691c6cf0d8a1b2c6294d1f93be151c4c54d1b8bf617d42ff8c3c92b7256c78a4d0587420a9c78d495b88aa45e2492c6e70a020dca122c1fb059e091245bc5ab0069226639b8690912b0f9c1d283a0841b0834791488d8c4a16b423b8618910f0edc39a8e6a8ceb081412c46738ce6032c33a488585120ad243cc2a90efb01540524073803e10f2035c5d12249000e034800300ce01cc8ae8cfe8007000c22a806a8ec31a9c351850a80d7346c3b08e6d22c2000c4ad877d10f2057403548818a7e11fa035ce2900ce009c00b84311cb22204035859f226a464c376852491031624688406b80d6019c44085cb1a3d22064928121023a22da43cd1611cda22043768003004e005c43c4881804e005c44a8431110a44d44404885912a39b429286e3110317dc446477d92b6056c73691610006009c00b877d0dda21e6291913b11091df64ad815b037639b407b8003004e005c44a84310a4a220427081450efa208c4438879094615142ab48878d7e1b0c89a888c90f339b44ad815b112a14944408027002e10c4286800300da01ac37588571dca21e444c870d0c6a179c2e3888c90f301a436f856b226a441c8af474d8e9a1c323d7c03d1a791d8622680028e9f1e94123454d8332079213ec1bb01a634f209ec5390319030626886b680e71154001405d838e139c0a24003827a01b48be80031d8604f2001c95b027a000c13e80c1016601b4035805d00e6057407b88790f5e0fe40fb8585031e11947448e991da20b0c06d8f77038e) (ReplayFast.packedGroup 6 0x4282512c0df2261287e2a38b0c943718fc8f38f532179253e39b90de92530f9c1cd491f86560e8a483c21f11f70efc7eb48dd8a8a2eba42ec54914b50c362a48a88816718ac05940c59fa60cda059c8dd0e6a02cc8b6830d018a022423f8f7f003e03a442e911d129e029435483a122be0e7246ec3071f6122ee02d8430916718fc364870c913f0954748485f955e2b4409f89b0908303a40524829823a271a3c6c6a30d4a178a305cf9323a102ce31580b289af0f4473743818a3a20221a8c27b12e50816195897307961b6c1c0820d06dd02ce23a847123ae081439491610f1a198c1a884d7113602cc35d870710821ca4044860b120e22ca305c72923aa182c0448003104a405c4628695077208641748fd6904b14942c5460b811223ec45940b3840a1ca444d84d706a21e3433184710166022430589291165182e394878d0c6a475475584690c16405c81983910a7e12dc412831b113e217c5f0859b1051227e5608ac30b3220a63688edc904b11a4553885f16b1182e234860b1052209244dc18907c214fc35687229053217c5f0882917cd217e2cc821f0c0e412c83248298b36181c41e885b23423b7a412cac1159217bc561460b96c22d642f78b5a89af0d44102878d0cc6475c23884750112237426b8b0f14be231226bc7291d562c4446e85ef162e247c80b4351840a1ca48f08eab23ae11d4059808910520d442a488bb151a17dc26b8a928ba7152451c44d79e3e182c46243518e521aec38388410f1a18d48f0916123aa3aac234835109ae152452b8a5d148212e4369859b1f19135e39486bb0e0e21043c6863523c2475475591d708ea022423485490ba6135c80b8f1f072214fc35885bb0c17099c34a44d7904a0c6c3058a910b361b4426b460ba3f6216443187c910761fac8f7860b22da0a548ff482594a217dc52545d39136289450c8a1f0b361b4418d84b910021f1c8f7821911890d4639486bb0e0e21043c6863523c2475475584690a9228dc5158a310b361b4425c84350a1e181c41e8813104a20bc27683510ba5210636f8d3d07221c8a414c2050e5247848ea8eab016615244208a39144e2a145468a4d043e165c8f787cd10521eec2db8427152921063c686350e5247848b091d508e211a442f8eab113e1664303883d0fea210450d8a5d1482087c368831b2142135441748418b32181c42087eb107a1fd47558729204628a48b69017206f077c81b5023843e4192514ca250bde28a244fca831492166c368831b09af181c41e8315105e135c19c485f88d228d42cc8607107a216c44f8eab0e5202248b6858b0a1a217c51e90171f061a527c6c31b1dbb442c3034a6986361b44400478d8e521e3438f86ad0d4640e429f491f87c222ce06688a986261a5242fcedf23b508168eb80b31166217c48f86bb220a45bc5378a55040a29b439a858b22da14340ef920a840b22a423884750112231439786bb23da1a547c982b10cfa12442cf86d7085e00d410282090bd2131c80f491f90be22cc05984690e6a478450e8a69145e299410f920490bf063c845885e918b17042dd842f2075217e459847101660224234873522da217c35c903322de3e3476e88c5123e43e45cc4f8da066077c0c79023236647f488890f91f1a468c8ef50f9843e43e2888d111234647e45ac51fd83be268c08d91a323f22a9a8d9cbf715962fa44f5821f0236434c832502396262c64587859923f2408c57686350c0e3d4c8d7485f8e6a162c286916d011211a442f8edd118a247c10f9211125247f45cc491fa2da1cd448f91fd172923168b68735118a47f45584edda2da1cd446e91fd15f9217e0ef885f1dba46cc9058bf4a367077c903920b17ce087c2cc9065105620cc3ef87eb0c0e18d48d98690a40f481c5604edd9626481c587485f96322fdc5658be917fa087c832883310521f4442f8edca1f3166483290f92045477e8fc8b5ca3930c4420250d3a1a60cf2459c0b311664414845c6bb22de1cd42c5916d2392477c84585249f273e4c34a51eba28e46ba7cbcf970d2944161d591d708e20614749853f0d621ad478d839d0b7e0b7c241842f052206c490180252209422e39a908b0d2a14fc35686b10fb61bca8efd1df0265472607886949f371b941b94da18db23cd252fc2391b4122ce2a480b311661cd48f092091f364724907821f24222a4c8f58a5ea4231cd423492058b324812904c7350b1614342349211241228e4513821f1f1a2022909c0c703ed481e2cc9206a42345b40ef87350b16143451a8a890a463c1c4c8910f14e612e49088339063647e452452118f9e1d24405817309be109c2258d1ca41f28a48f58a1aa39328f48f58a2c9f373e6c1d591e120661cdc5db4f9b94b647ac5444a959eee1244174808b054923662cc831b0d9a47bc3e687c71052200426a90a09167152405988d911661cd42c591e10a1a2a545138a850d82087c3758859105a1f2419e833709ba3f4a3d8c7b11dbd22ce46c854908e202cc0448f9b0e6a45b48f088b30b321cd404484692392087c902d20520c9472639a889b2392286a459d16d0e6a296c45991fca41b0c4c0664f9b8a9211a439a858b22da14340ef91e1241a16647cd520d9516482e36086eb10c61fac1f988e785d21a5246cc54911b2482c51c48d98a9211c404488e70e6a45b490683ab11b2)) (q (ReplayFast.packedGroup 6 0xf3c4a5c3ab2412061452f8f2b004a033423885631d2920968d983ab030a422c46781eb248d108621088250a8a4aa401386a30dba49f4211cbef0bda2fe2013c933255a15e439591b3075648245578b170d7a4924013927d254e1adc5fc83df0846252c2f68bee904b15e441286a30dba4a142f68c2a904b15e45ee8c05097230c42cc8951255a1cac8d983ab241245842d88b2d0d7a4a0c9248027254e1adc41283df0846152c2b791cb235a0824952834b084e045493944218af246cc1d592090d721b54924802700060eac39586b90daa4a9c1ef84210d6d49ce5ee8c0516ee49cc4fe52af8b323d6a956c3ab07c205f41ce48258e56209293ac3df0cc61c82557cbd115922fd48b085991eb62d822d8cb7724ea2aba210c17d0d7215e41d592090846252c2d8801d08621082827c72b209e1c7a955c1a30919252e0be83ab0b56472c04f894b0ade411c8d681b500b24a924a5c72b12961c7a954c4bb097a2f42211c41908464a92953ce990e41108695291fb08fd009e0be872b07561ab4268802708321084952916f87be45bc1cd52a58e56122c0d180990b2215bc06645798e560eac90481850aca0e7452f889b07be00947958579019915ce1d58185098e4a6c2b98a5f07421b9c35e821289b3136426d91dd843e477485052a38dc61adc45bc5a9116d4a7e4378871105a204c94f90a0a54318e417792630e19489e2d59226a2a3203c77284bd0a9e13ac388813522a1480e0c2839c8ae715cc94d4f8b8d9604fc79187ff9f1613aa3cdc7ff0f3521ae360886aa3930dfc1e5882a8aef0dfc2bb509d8c56253a2bbc737239115ce8d983ab030a3e241ce8a5f0aee15cc1ec801d004a480c84e529b8756061494d8f88924f249c8504f5b843e0c6c7ad4f27875648240c28f1b14be0e841068f26a53f1124274529d87ba1b8441552198636486294dc577119d4a66114823500694a5e1f382e705c6179a907c31b0d9a20ba793c3ab030a0e8410a839d079e3e242b98f27241d4a563158490a5271edc3f151ff864a46cc1d591fea107132484151ff92e60f2c1bc820d10561b9c8ff52918e6e49ea947c21f23e20c6c36692610f8e20042a584b720a14a36315928b8e52196c34652898fda1d5a943c1a709154a1693e8c34a50704a411a834aa50317e44f3527f862642ba14fcfd316c23f5c8f783b90f9a0e7c3dd827b053d49f6394927b8c56446a7f8c7291fe149e618d859923d712e47ad4f53877e18e48f54e5986723d4c2754a89815e207c2ab438182420e02415c32b1512396219dc5990972200441587c72142137419d51b3875600bc8d952638b3221bc41687b71076428415292630c0d49de10f831b097a3d6e3698f5b23dd49d6369831b1eb51ece04487b2a4e704fc402527196ba47c4562526f8636048419c526da4ce30a2935c31b0da620ba934c38721c5499e1c590eea4cb109c2db52638116109c234848a96cf1b2c3668b66a4c33c8c79d91eea4bf1b2c3668aeea433087c90c5125a24a496a92ec033005e134292dc5990c1149661779148a067087c81982a2a183430452f508b830a0eac1928d492412233c84581cf0a82495e24281b0a4ab308c2a28be4a4a70e2c20352518f921dfa2bcc57908e21502927c01d005e04ba432c06d10c94936090821f1011492e1c48f1ea493297c1d0802f006613441095239864a0e1c91c5247835e06c4922c051025d3ba677486eaa48704340aa52418dba1c828e3c4c9238d48fe11b85bca47b132435b523b834e0d2a91ccf1b068d22ce5fd88b317d948de2a583b9237948d602a81b2a0cb2f6c55f8b930c724192919c639235d1bde1c186f6919f0e84467839ca4630bb417580aea45f18e4366870ca45b0f9c797522b898e437a914c27b0c11489e12785e8a44b081c8cc52238b3e16f2910c31b06b1487e3149172a43b013c139521b847217022bac5751f1148667da8336a07f18bc04f903ea42f0c6c3638356a42b02ec8454021810a00848ed52119ea20e6a907c025042e0a2c066520b887a179a904c0850056297a903c9bb0a8a26da902c9fd0a8a27a28ffd0bb079605f40a9836ca3fb060478d51fb895612b476e51f78b3618dc30451ed8bd2178c1298678a3cf073c0d751df8bfe2d0a8edc39d073e021c7a851d1810a021c1cf51cb87563d4401a91b38302297a8b0c3ab1fa606041d58fd322c205f40a94f5186623d428d1cc5505de2b928d0c2ef07d9466616a8290a2df0b84390516186560f743708a8906ed3a661cd8e990d6d1dbe092876f03c9457e39683d10e45451e3608f48a23b097437949778b3618fc4bb90bca22f07bc20451118dca09542cf85e4a217451c38751058a9e45aa87cc3b92071437e2f485e521a712c421e508b818e0774797506596ae0bbc8e591eaa0971aec317911aa07746bc1df9146a0731b6c19583ab07360e74106817d0302445a819d1990f71408e3dd87e707d93f4e19583dd07393e3619583dd07353d4e3e488109dbb1c9c8fb4d478bfe17f462044d7874a351c39684d695a730bc5d58ad318422dcc75fc2ef043e3f5a748c1510a152b464318ede818b109c0624ac3823607848d14aaf95ae47c45bb4a9596ee2ebc1df8c38951308341cd4a5f87420e7416f829094bb118422e84511d7d2946359839a949b169411585ba94531b8c35b4a27a1a6) (ReplayFast.packedGroup 6 0x159c044847502b248b40618f51071a491c01b809f0b0a36b47588e231c863ee47d3817496e72b245fa8b61173a2b4c5fe8599251d2b1e5848b17168a2d245918af9169a166431c84b90d962b1a56ccf27156a2b4c84c8ab515a616642d8c545180a12e42d84ad397a22b245fa8b6117ba12f49574ab5965a151458b4933803204bc86748e78e621abc81c88e688431cc42b584212001239e39883ab06662ad44998bc50d521cc493d832b064a2b1456c88e70a8a2eac6198b73077e2b4a56cc32b064a1ad45828b1f168e2bd456c84b920a2152c7c589c0958b2e645f98bf7158a2c4c5ae82ef120d2f16354873124f61ad479390f90a8a30ba56cc545165124ce39883ab066624cc55ac1f323960e5c92949338d521cc493d832b064a0c64499901111ce15142cc8fc920462b345548ab515aa2b6425c8bc4a047087c81150118d521cc493d832b064a0c6435a8f270a8a40442fd8ad4a0233f2410f901124f217ec6015011939610ac09091dc9f9317ec5954f278aca4142499c6a90e6249ec195832511ce24ca5e2d26b0c7221c48d74ac7a18646ba499c9330bf62b1a499d27d0b322abc2fd8932955f17ec58a4933979e49dc5af48e78e620eac47686af0d6a06148288543090a3f240d8483387a24002404c72b202115ce2b08f88840b081484285728f7b048440445738f7a15cc4198f270a8a2b5c596924d13f920ce49987391e4e07cc1d592091eaa15a44bf89510c560c045e286910812026478047bd8ae61af494889511e4e1af494890728ae72abc2b9882b21322abc415857320fe1cd431590c7178a1514045873515ae2cb410f842b214220cc3de88e7054941fe557882b143715142b98a1aa0e7151450dc5fb1869237646e854518722a545bb8c350d9a286a415c57317fa20ac5ce50658d9a0efc50d482b97ea16645ee893315920eac90485fb17f21cd4315927b218e1a8c58b8bc5043e0264024904f16c217c47c9868d17de419432e882b07b60332832c69504ce32942328c5ca09f087c36691f124c20c6c3e885290d412ad62a28ab4a073148c79a5025a0ca2f7a716c3891d852abe1d592090e5615ac2ba90010dbe47542108aaf21320eac904856b0dbe1cac80091d508422abc2ba8e2d0a8a2b5c5968b77043e0c6c811c42b124d38b6395856b2002475421085750d7a15142fd9284955f24cc82789518bf62fe2210c5231d86163c10ac1f1083d08162108205042a07cc557895122da25fc2c084b3179b1ce4315907292ff0eac0be921492a3085455790ad042a2abc854895125522f342a7897f0a8a0d46365859917f22c5c31c870d10de21c441d926b24b60d445b0497f8a9e47fc2a28bf913d22d8431c813f10952546557873903e60eac5ee8ad7180a30d4365863912a22cb410f833b06362ddc4b983cb04f6102492d82e921d525465578bdd180a12e439c91ff13fa2ddc09f916110971b2c3ff870c842b08545fa8bc10a8a30c443a91a315ca0eac0c2839d14be0e841dc828b04f6252c0f581b10116408c15042158756482442582150e6a18ac8638875178a1cd431590c7013225444bf8bcd8a8a2f424bfc9510d961514045873507562b24499897f162d2546045873507562b5c4a88c05165a1b2c4bfc97f02fa068c781916c92ff087c1ce83a1077209ec15187b51dca437243ac62b0e6a0eac0c28875004a297a10ac84b12fe08542a2893987562ebc56b8c05186a0bbc3658639179a2cb410f92630e1e0ee41cd827b1272496a5e6cc050d962b5c5d791b30756286c1dc8a95073a0e6c0be820d02a60dec1b64a1b8c720bbc885421590960eac0c2839d14be0e841dc827b041a0b7c10a894b0192159c1ed867920a23a54356846914364094418887316da1c3c31c85e5189d2db636586cd16d925fe1d58bd115922e745fc86cb05de0fc45ee92a90a9e4a8410c821f162e0d1c4f4837b1f162d82425c97f17fa212c39a862b10ea428a5e2c62b091a02cc459c4ab1efd21d61d5818523c20e741d08f2b0ac6159c846484b95d22f1462c82ef21460fc61d58185073a0e8413d82df1296159c0f58e95036211a40458e2d204908161d5907f0e62212c0f98205155e22cc81c8c2f0a8a2f345ae89e50d96153c25e813f09d6204440a87c910ea49c479e83f1162540e6619854517ed22ce1d5907f0b3240e484585450bf62f3c5af89e70d96153c25e813f09d6204440a875510ea0c6c4598b150dae49a2845c3ab20fe17ec2f8926ca07348e42a2903890970eac83f884b0a8a422c87cc5fb17e5422e2a283ab20fe49242fd8b9b158e2f3c365854f097a43e494f8219043e422c58a50f9979e1b2c791871121f22d7a924c3ab20fe40e62fd8bfa90970eac476882520fe212c617c5fb185d212e93983ab11da2094398907f0d72166494185fb175a2b5460186cb097210ac95386db207249241dc884b0b22152c388886f253e201c958811509bd212e0ef81a1256242844258832a563086410f834b16554a9e1d5907f18062b545d6873116ea0efc7ad8b2b13f63e2c2a585910756077c0f583ef119e1f8c0d0882d069608642db52a5877e473c8d75283875641fc93ec5fb17b549ce1d588ed104a41fc91cc5fb186d20961d58185104a0e741ec83db1295472e0f983ab2472491a8b0c54b1ea9422e1c48346955f0eac0c2839d079a)))) (q (q (q (ReplayFast.packedGroup 6 0x482a0e9c1d302a52dce02d85b8808301047dc4b09864a0d22574c1d3021205423eec4150069193632688270fb92b9607b814495a7127c7654acf86e60dbc0ec81528e8f1d1c19b4ac79a462c22562c14f06e52af6173867c82f705ec0d781cd02252ad63669068908f47bc423906882ff05fc29f4aaf8dca20ac35b4a1b86e627f608686b693db11342328d2a92731b9c8bd49338b761acc2d185a506962376093803491670c9c194803490570cb44154875816e02e433e482b865e00d2412c6c11dd11d36360874c90131b9c265832f0d6d200e3eb88708ecf041408386b68def0cbc1b746f58b42189c81545b183fe1d9a26cc4cf0a7d10863138289076e028c11982ba87e31c6435b437d879a3fca14fc6271e1d0816102851d0a1e2752102cb910a2e274a012c09f004a1434013c7391e65009604f850d0756009c195920909b2081439a862b0b26162c0f881eb09a6068c52f80251e0508162fe829f013e009c10286e70a1a10841958a1b0a1a1bda14fc09f004e0814373850d08420cac37b882a840b027c286802709b20a7c2d890ad040a14442fc8c16853f027c14f809f004e143421084d906560df41f889390a8a2b221f8c50d0de90df6013809f0b621434210837d06560fc426c85451271136619584d886fb0a7c1be43f1973a2fe440182ef07e224e2401cbfd162e2e745fc8bd1043e1b2c2a792a089b30eac0c283a114be1364145894a8b63027c28686f5004d0df6286842106fa0cac3d9882b0b620df483947b39826147460245b1865606146a484d907b2252a1bec73106f910861d5832b24121cac7c683dd223e0b845e24027813e14341d580270e6a18ac93d85930b161aa40f588750842233c0d184d391661232210c73524f61aa443a81eb03e21a8c31583ab24ea15bc3d992ab159d009e013809f0a3614842fd89e682b3146c0ac4351805224ca14fc351053e17e45e743518a22147c2fc89f2853f146494041598a422772061c5151721009e04f8027053e1084572859901862ba455d8ae7154a2ab41df831b0d9a21ec437875509a62b22061c0c30ae605641a88174818714342d88803018516c65728599156a16c45b948038756061426c88cf0d6a41442c3880289b30eac90a81eb0b19030e286858b12fe13644fe80c30a8a2dca26ccae5075606144678319158e13645b944218842027c398850d1b422372210c731013e14346d0829f004e027c398850d0af210841d588ed104a1514287851d13d91086398850d084215e63578f3488432b141d588ed104a40945578599204612f428b8f5b13910a7e04f829f08421434404857888430a7c04f842111bb40e455e851713450a7e013809f11ba0a7c395850d1012162c2b2854513f92b3e1ce8a5f1f4e0e8214fc3ab162e2e745fc8b61043e0bbc7eb829f077206148008ad291bb027c2868d30804f027c0138acf1c5a2374845c5fb15cd23760138325013e2b3c716882b0ae642640138325013e2b3c716882b0ae6237283fc6e30bc92b3e2868acea09f05f42c050398a3a143c4d250238bf62f3a609cbd10a2e27a2602c50f13e92b3e19283ab180a164c2c686fd12fe233c0c28581019612ac567923b0919301619283ab03d6304c467834b030a068c56780cb0b02162c37e9118959f0f9c8178e28804f027c2868809004d15e65648acf0a2626ba013c09f064a15e42868d3113fa4aa42a28bf90bda009c36e8bee93fb2f74602851313f9112e225816e983b1b043628c1ca02317bc2fc8b3c9f9306142a14fa7804a4232609c3ab178307ac0d088ce96471a143a246f58e621bd2584c6c918252b965c58bc118ae0efc57240c396122d245528b2315f22cb40618b4c8c1b11a43064f25816e02d41f34e43890e06ca572cae5168a2e2c62a8ebf178136b60f585909af32c2410f8aba978b2f14395858b0b2615bc8234c3388261102618c5990c0d30be13b869304e130662f88c4e97e71b2c8a84939927230e21f0c54f07c12f16012829097570e146bc4b6d8a8a2c4a56cc1df0fb12a5616c83e691cf1cd435e927a90cb3aac32d874b0ade42bc1ef920c907b1514595409f8bfa027a419d299068d14b61df83ec8a5712ec25c8ba087c312f479242058bf22fca04fc2050d52027c39a927a867715ac755409f840a239c1958325013e15cc19d883307c215cc83943e197ea2c5c5b08bf917ba2ff42cc86cd0c720f84296852922050f8631c920f107a21c4303852b245d0cee04f857306560c940ac817506760d462a28baf15ae2ddc61a8a951d7d0cee195832506661abc35a83ab0ad6212480083df07c20e5c795893302a2219428541758a8a2cb20accac917ea2c5c5b08bf9173a2f7410f859905de413c7eb8bfd0772400204fc32b064a1aa418c86b50756027c0f987390e0e05640ba835115b242648548b6d0a8a2b5c602821f06752b661d5818524ae150a1a8cf27213216642a28ad7180a2ddc10f91ea82eb07cc195832506321ad45e88ac917ea2d8410f85990da605d45fe880317ba4aa42a7835090070c9419983ab030a491a0bacf2717ba4aa48a941598e722c5c5a28b2315f2166425c86d3100620547aa89c50a963c9204fc32b064a0c6435a8ad9158e2dcc04f85b10b322b9460c8c31171631545e08c570187153c92c409f86560c9419986b50756063c0c290510a86) (ReplayFast.packedGroup 6 0x4aae02a92aaa5d311342328c68a5cf1b5c905c65324153c4678881d5073546564c98a67024228da414d195105228fa972c6b30c2a22527c5c4b91f153b3e22c8ece9f7b01647de4ed19aaa115476852e39b4207da970c25504ed4b7e04480871fbd4b760448087010a0e8c35a8542a05718bc81552db846e487a96cc01900564b626c7cd8f1e454b66183823ea5af119422f8dfc9bab0a6414b8dd4a5ab0e941054eef8c663bba6f4c15d1bd14b4e25e8a689a3b115468e518da31a36e2872c49d21c9361e195820a9a2b021c042832b1e211e866c387a099bb18bc2dd4cdb8c5e4b4a66cccdb1a2a336414a8cdc9a2b0a5c14c8d14a5a7167c36b85e9223a45ca968c62f22e54b3e38291da9a9f1abc6a750298e6247e2690c72723f1344e1d790289173021c04283a5073d20d60438085074e22e23f7c8350fde2daa66dccdb1a260a6c69052cd8c561232965c7310de5231631788c4a59340b424652c787520aa416c83a103aa0332962c0350316476a961c4710ac614f2960c08701123f8295fc3b3045e0ad208cc31f02320ce295ec47309113f462568fd0a57703b434952b98ac2162a95bc9b31392048c4c352b58df61c0434a5011a0222cc42f98b34a5671aec35e85fd0bee2cc2958c0f7038e051285ac84d0bc93e4e0f9858e923707ec48cc2c3048d141e2cb8a6880d31bec380868d1f2601a435186a71e060334258850689b7246426d850d00d21bec380858b1f26164c85a85690ada408448d50b580d21bec380858b1f26164c34a856921694abe0278f84a5571aec7c2495181921bec3808f0289b74aac26d86bb0d722542955c6bb09b617f42ff8be492a325445f34f618a1a1aec7b0851f20d64aac50085f314093d86286906b1ec128f6536812114794aae7b085f90bde4aaa211c42317cd4aae28f8a0a9ec31aec7b092a98be617e45f04f618d7614265f285ef17d901b63548703041501a635186a700d201b4284491b8e023d8248cc6b91232136c5e8491989b6143435d8bc9123624642fc8bcf20d71bec380906aa0df41a4346506b9f6241bc835498d9372263409189dca54f1b941bb52a18d7a44e294fc4f31e0d4a4612a928f8cca169c36e85e48427084c1485285846618c42dd4ff39fe600d2834c4b320d14a0e3328edca50311e474a527d8dbe15fc39152798c521a3293bc38d04e149d625984ab2035348e0eb8d2280cb017c030806519f949ce38281b08fff1b2c3ff87108edf03dc0dd876ea4e318e4304413d8c4e0a241cf839b0d66043c09e861e9efb1e943ac8f7ca3d718bc2e0500786f6401a8a2c653203538de3719227241a00d26e5c6730cee12cc3914dc986fe47aa409c7d710260d6434f84ec9b1f451487a4d859b0a06540c88d8e9b0b36140cb8e368f431e846b64dbf9b7e064c6e447a19b96064c6e0475f8f421d7a711c2e70cf133e667c816b02c2388a936c0fd028949ae07e81769b670ec40d84d838a4e063267bc1db02ad33966d98cf719c90bce03f807d1b0507f60fe829505e51cee164873aa4d318ac3129080a4c717ec54752598e62164a0e9c10903a5495e025812ea4a7055c0aa80b5249b006c03b52498952106c222523d80261dea8d1c623234548ee25386508e9f0184031835a8e771cec3a752398e0a1a5239ec7770e7a12fc572522f8aca14fa916c10102a948ae0ec8156a28304848a0521b80b608fa90ac3a70695483e11b859f068e1c142dd520d8b5210e42f4490f8c4a243a905c5a70bc947761d691dca4130eb411b91dca3ff11f429e51eb84aa09c21bcc3791e8547761bc9006a3a7016c3ee48478d9a211a798c6cd1e623cf28e5c3ab073a1aa41cf8087223618943198f2ea367185c7e74db382ce05846d951a38b42186a8bdc5a70e81458635a839ca2a744dc1bb471b8d5e1ab40c2905107561c6a8a8c185229f0eac1ce5137877221aa88fc1231e71135e31584d6a2071b9c1bd9136a1ff056c1f750f98d661aac1b950359d961acc1bb5031875240c23a0c627206909160fd8741048943660ad90d895a7152c5695019814640625d5c3ad17553d5639c8f54847b18cc11e4885875222127bec0d51ef943ae31290fea02f1c9c80b4b09874e2c2286ec1011ed143660dd8ae4a0731cac81c50178daa1c7c1739016a18f012c03b495d87662572861c6dd0ce21c82856c629251542a61d98706a1470ca41a450a18ae2164284cc72105c245bc1cf810f031936363198d8ca0e7046c7a450498cc24122834c2db216940e62b285909f2f3e5c346502b8b3e4362813c0b7017219e2812c0c7019219e2811c6290d763682769c0850112150a72bcfe91cad355e76984551aad0dc61b8825d06ed3fce41589389faf10ec32e91d29f7318a4217921a80430eac0428087017602f47fa80209f4f167c7c6c6e504aa437a67bc16702b633da7adc36d04b616ec35986ab06e11d463c48750958f1b0456345dd8bba1ada799c3b103e606d2774c54b0b1d3b2e37285e89d1f06d40d8810310853a3602c812e9cc700d40c091da9cc31b9c91e487590ea1a42061c51b018538b62b0813291d723ac685914f19cd36861d5906c9b3f1b8c8bd4d9d9d1a36747304d979b2e3a3c6cf829b1cc51f7604487dc9a4707741ce4c059056301260bc6ad2455304e2f3907f1e0d13660c184d8980b131c8134bc5a0fe)) (q (ReplayFast.packedGroup 6 0x8c98681b7019a033c0e08d6906c2358403181091ab601f4086810b007603d40188c710e321c7435b8d7503860fe424bcd6f093e11be057878b16d50fe63098880871f1c641b58894836f019c0e08d69071e359c1b181b6871f006c1fc84a91ada35c405c838e87f304246ad807d0076124c1b08d6100c602bc3c580b901ea006c6b78b6b1aea12bc6b68d71071f113c03b8cd6838304246ad80f50aba125c3c581c1096612b42eb41c1892e1e2c2ae80670212356c0e083b906c2358403e810d021600ec017930d18e20e3c2e190151ada14146b1836507f2180c30b8d751ade128c298846e8a0b070401d80f5006207fc8a68f4502f212743d285271ade3dcc23f860305010fe61b286150c2e1adc2a185b0871f125c3c5855d00ce04246ad81c106c23584086810b01ea00c41fc838f0a5e35bc2828ff71e0914be0848d5b0382125c3c580f50a5e05e22d8c7170a0616021c7c55d00ce04246ad83611ac200c4085810d07f2125c3c580f51aea0e3c6ad88810a0b018c30186170b62358a1fccc7107f235d4251849f1ada35bc222c445261e14121fcc5dd07f235b22eec5010889125e2ae80670212356c0e083611ac2018c03e810d021600ec63880af0bba35d46b88497092a35b46b78501202a49222eec4991ae115760338d770212356c0e083611ac2018c03e803b0ea21fbc0578765103e1fc42ee84e10aba35b42e8923d086d157627081091ab607042808d750e1615746b845dd8212356c03e803b03820d846b080630fde1da441089391aea1724385803b2476180c2ee49398fde00c48028d6d19ee0d846b085d10212356c03e803b038246223f7c10b0212129c25284a11aea35b46b784fb24911d466bb83611ac2018c08485c30ea21b8c36e85dd25ea180c2e18d771ab607041dc807d007600c400d80230ed202bc410878b0ca21c2c6ba87ef259e49d23f7c1c101ea4c347fb85808bbb04246ad81c107720d846b0810b007600bc2ee47518b8635dc0848d5b03820ee41b08d61021a042c01d802f18e21adc2d385dd86ca358c97a914c86cb44b4148436186ca0434085802f18e209649888d6d059717642f086b680cf03746b8403ba626019c01d8c71059635bc2ee83611aed1776018802f1e52177c309832f0fdd0d862ee803a859700ec3a88361065e019c01d803118e20b4c1658d771ac6177c30a87ef927211123a8c46900ce00ec15f802f04b23ca4312901a80cf00ec0338d770bbb0b1c98245d79aea0e3e5b58d6e859311346b64067a62a00a415f8023261a033401d8031003600bc6388f5100ce02b412c86770cfa0c4c1ee92fd1ac902b62eb85dc80cf00c4014802300363d4401d82bf01ea00bc986810d099e04442658d5908fe356c6b780670b86177c6b680a90fde3f1c6ba40a9a25a08341d1406784b219f41ee912f123d00ee05482bf01ea00c400d8023005200bc9868d6105a20b3c16182c91aee35a46b28d631ae24c5c7c180cd00ce357466b8f5107320e3c6ad80ad0522341417d8d5f210219dc6ba9091021a133c6ac847f02c235bc01d875116d542466389015212102b66b082c91ac60b3c6b48399006200a4011801b1ea24c5c1688d77005e4c346388615015a35d423684cb22fe140c089446d8e3a4c042678580815b35841648d6305a235dc30b8d6f0c060b3c6b483991ab602b407a853116d61e3c3fb846ca62f35841688d77262b12c4989cd6d262311346b8530f895a184c85f5091889e35b26b5c1471aba12c484885c3087e104c6b550918586037c0dd81fb048e1ea47ab881f212235d424c8a77229a02046b18d6f0c2e3c1c78c84e10a4e155a848ce711ad5106e987841b21214c3e257843d09e635cc2308d70a61b3e8c66b8d71016a01dc0278d6b88b235aa985c43d260f007c03b40dd81ba0384983530981be036c983cd5d028e335a981c2c726050d861b08d68a60b35941308d66a6071a0c17b4fa388ca35c2222c4b10889092e0788fa2838b09946b341479f8635ac22c8d70801b0714030835300161d947c087a7001e092a005c00b001a051a4fec10b13f94c060ee871d0c2e3f52978d2f11abd00460088013028a1de412352ff828a003c123406780ce03bc0665089883242220edc1db02a519ae335835ca5fb0b146b452fb9aca09b46b352f98b96091a335c44f088e335c7e18d6a86cb0d946b3436186c2359a237c0630ed61dec3fb801308dd19261ca870901720e3c16f82a71a0a0c5c301866b0cfe19246bb514d80fe453297bc5391e314bd624d8d70a5e71a0c2e481f900fe01f46b183991ab507e616180630ef61da43df81f903fe20841498d630c960e3c1cc8603072a297a978c26b1acd4bbe2328cd69fdb192c7f68246a57f07640ab84f508a235ca1fcc4971ae106de0db92bf1aba3ebc08481571ab6070c0e08d751ad20fe420f856b1e494afe0dc8ae91ab53e763408d709e233e742854e51868e3d0c02b812a9c1718b418392be931f15144c744f789ee13bc35b46758cea09e2685ce511a1605947054e119dbe2e0a6bfc3a91e2135ee6bd8299052a35fa6bdcd7b052e3842976c82913d5141628286b6933b26749768a1d0242285a976c11b023a2a6a4cec9a31306048c4ce50098ade4022975c4f902ba3242098c05902614b6696c82ba996732cc2e485cb19a532ce65985c7195d) (ReplayFast.packedGroup 6 0x37c3df41fd86b2138c79e41f98636450442c8ee2838b189c144861e838311e47fe41b9814a02dc7908290836f18c4119917282ef0b9c85c4147825a23aa005c0df0015044607b8353048903d61d8840881bb18bc47640af8932035c29881770f1e1e2c3fb875d08d6001c04740ab875a0de2035c6730cf612b430f406789ce3812006c3252429001600281b680170b1c3b24005a5f635c40e2800b261a00146ac844d1ada44a403340058592051c6ae81bb0586018c3439309001a11846b9806b0ed21d0c0028d691ace4bcc1358d771ad6357a035c495093235bc94f8d7480cf11846b9400d810235bc03e8d5b00fe358c05582c326123c1c81684e10b8600341cc8d68807716842df400ba62601ac6ac8061038231c40dc800b1ac203746ad81bf007601f4033876910421d8c3c485df1aee17842ec85c301ea00c400d8023005200bc9868f9d1ea245fc16584cf02f2193c32580af0c063c6438485810bad037608781110595002e0fe8cd700d63564018800b038e35d4257843d09e607e2005c0310052008c00d806b1ab2002c1a98d69007606e42e181c104920d3c9868d67049635941fb8f511ae203741f38061229a358c1cc8d5b022601f4265877b0ed207ec4108d5f0c9210f2125c1b9049617542ed84b10062006c0118029005e31c48bf843c84974c240e0806b1ab2002c1a98d6925e635da124c2d905be35946b19309229907f6005806b1ab207f40e281b9038201ac6ac81471aba06ec6b880dd0b8631c46b3826d04d635946af913125e601f46bb8d5b0bb617543c141fd9ad20d4c0e2c1c51ac1070620d8d71093235d20dcc031087e002c1a7806b1ab200ec07a8031003600bc06580b9092612bc25482591aea35bc6b88d61038e020406e83531ad2359c0dc8753088201dc20f8cd702c235720dcc03109c21102005c00b1ae202e400d807725dd002e6b8800b083635d2005c0dd006210fc2e1843d099613840358d59007603d463881c709323e0403e800b1ab6358408782ca815f12bc2548d750a6235ba035c03b01ea00c46388109021604346ad807d015e06e40358d7705b60b946b28d612612018c0fe81c11ada17746ba8445092d0706057806b1aee0b946b082e11ac607fc01d92f9015e01ac6bb82e51ac2018c0848d5b05c2358c0ff82db1aca4c240dc80cb00fa00ec07a80310f4a1e9c7b987890eca0a040bc849d0c0607020fec0af00d635dc1728d6105c2358c0ff82db1aca4c241738d69019604246ad810d021600ec63885c3202a35b4282840b048d01ae057806b1aca042416c82d51ec50706293847f1add01ae0e08d6d00d6358405780cb0062094c21f41c180d635840e08cd700be04246ad80af05c635a416e8d63261206e405b807d007603d498684a50ed236943a1818f03fa0fa41f581f71ab907f69849302838302bc0358d6105c60b746b18d69028e35741f5930903fa097c6af406ba61206e40848d5b00fa07046ba84a700d6335c2e4930922624bc2035c1b900c604246ad807d00761d943f887691eae4c341258d6d0ba201ac1248013069e10dc2708156849702bc065930d1fd613e40fcc4671ae5070697a8063261206e40848d5b00fa00ec3b4874303f235a40e08cd7028e35743418004838306e40848d5b00fa00ec05780cb00624c340e08d6d0ba20924229834f1f9a35ca0fcd30925e506e60848d5b037235740a381b79f46335a057c1091ab600c40db838f1ada02bc0e18d750383140421e40af8052008c98681b7019a02bc6ae835d05ee35dc1258d650d0a126c06781c11ad20d846b081091ab601f41b581f8815f0bdc6bb92f5015d0dae17b8d7706c217246b040af8212356c0dc83611ac20bdc6bb85c906c2358403181091ab601f401d802900464c340db80cd019e1da441080af0f160dac6b782f71aee03d401881790a4e11fc3018f9d0c950e3e1b58d6f05ee35dc0148023261a06dc06680cf038235a41b08d6100c604246ad807d021a00ec07a80310ba212943358d5d037202bc3b4855d0fe61dec3c588211aea22040098603086e19442a7817886d70bdc6bb802900464c340db80cd019e07046b483611ac2018c0848d5b00fa00ec07a84a106d635b42e8866b1aba06e4057855d0f162dac6ba436b836e00c421e836b0e120bdc6bb84a10052008c98681b7019a033c1b08d6100c604246ad807d021600ec27084fb1aea070c29880af103e157a1b5c2f71aee12840148023261a06dc06680cf06c2358403181091ab601f4085803b01ea0dac6b6838f09f611bc6ba438f85ee35dc25084690052008c98681b7019a033c1b08d610212356c086803b01ea14bc7ea8d7486d70bdc6bb83611ac217442d842f7a61a07046b483611ac20424086810b007631c41fc87170c060bdc35b861525ca20e46b142f787f206dc3a8867b0cfe31c49868109021604340e08d690e2e1c646b78029004603340678d5b007603d41b5838f07ce0fa41808d6505ee1f043c48b6b1aea140c236475198e24c34084810b021a07046b487170e3235bc2e190150b6235b238cc6130c2e0e3c35b471787f206dc0e08d69021a042c6388abd202a4c4a2d8c02900464c340db80cd019e07046b483611ac204246ad803b01ea12742978d750aba06e43358d5c8abb01f4124834f257d14be031807d08df070c23743f98052))) (q (q (ReplayFast.packedGroup 6 0x1bfc91c482990524bb4537811b163126164db8549130926664f485491331315e2a28a80986f17f45d443f98a8a0fe2616c5471725089e113823100690dae1b589df024626ea610c5fd151530660ef8ee8982f151c5ee453387de1f8c3f287c910b614ca5b8ca330a8a28ba5b5c549163128f65b58a3d023a046c58b4b6b93d2266409189c4968f2fa42a48a8a8d3315f434c494fa3a23cba09ec3a9027921461d891168b6718a44a7449d8d62214204fc5b3013d104624e84108a071a9428144458dc611125a2c62b09112d0e371920c967712b48d94ac78e122b1a00cc02d00311c6639587189667188c7fc4b298c424512179c07b05e52c7e1ef909892670ed44994b138756398a50dc32f1435226e06a907a90a3133460b43e18d960f823d9c5752535008600d885080330064010415982b21eca2bdc57b11352c1631891d895eb1ce488a4abda3162b92551cf07091919d633a8276947306fc93643fd85864be21fac3f507fa1c1a4e0c1631ebd023606a8f65011907260e4870b1ccd25668b18ea88a071aac359850286af1f5c1ab495787723cda38bc37f0e2d07be1d8830f03de1032478c6bb21c1205636b917304ba44ca16ecb29168a0b748428b1e85bb0b74478895716522d1439882dd0a9620548fc92671e6a2bd4582850d16263e2c4e04815902a2dac5a1495796522d1440a8b430dae2daa478c959168d223e259867885bb0b743988b29168900962d980248db709548e042dd902a23c416e850d16261ae42a48a392236412c319809f1665174e36b859f22e6447486f42dd85ba2c147c9895685bb27042e98b47102a2d0c44782dd168a3cd436d86d715ea2cec31d92a485bb2d0c36082dd0bf22ccc0db8aa305de2af47c84b6d8dae3cd2478d1df168923be35d91548ba72db45948b451626405c47788f10ba52db640a8b430e322dae2fa8b3a96cb41141f74b29902a477a49cd00102ee212240ac815168a24e439a858b16261ba44ab85250a8a15cc59445d3a09a174a55ec51f16252966172827692af28e42a48b1292731cd4315868d102a2d142a58635127214344ab89598aca2db459449578e9a2d1a49cc62b0e6a23bc4788938902b1cd458986b90a9249ec51c44e98d9612e427488152355251607584d292731fc42c9492d8c620ebc18191cc924b0b8c76d839a91d710c402a848c912b2254627863f18a9225631c863b189921166298c590c6e315a41cce531c4a058469a461f8c3e1864170867a8fe71ce483341598a2a05623f8d06f0d291fbe02c84308d0b1a146bd8d7c8fa704fc1ad47c1827e14123c5c3ab030a297a3c4c6db25951e0e7258e1502c23462171c2e304b11cee0ea83e683ff07fc39d47658fa60d5a3b1c62522351c5e38b915e8077188c01d475d83821ac482f42579d9a3f7a00bc257002e0ec40da86bb0e021af4361849084af000c3ae801724d2176a079c30f0819005e0ee871d0ec612cc42983ab030a06040da858101e6005c881812e81e71c743b184b3075606d40c080f31fb62af439a907d0c421af4746849081e71d7493481dd0e3a1d8c0c28853096616041d581b50732060419580f30b4e194c30f849100b21f7412b8217108a1d923b4c1bb03c91d96373832b0e3a0b9c25989251dad03ce38e876307561d7425981b50302388c83686bd24ae0c4c0794763875606c23aec71d03ba0b9c2598f01211a02146d98ff489eb13d467b47518236048452a47438e5e4642367c5970d9e1a820dcc5a1038218bc01d90eb040e014c15681b88e331b742b7866f8cde1c7a38bc72d080e10148348720881712ac20546c380b246e42184685811635ec707829b1c3119ae04582971b39198e806843c8cb30074017812a8caf02dc9094651805e00cc46284308c9f04a409388b68c9301647f346158dae1cc435c80491ef2012c84286f304ca0e2409691b924ae437c08281030b3e3f9c2f0d273092117768ca85dd023a048c4df45dd93c6046c58845db8e7244322ebc63924b5174636e87228b63127c84a455f836201440d7455d81024392297c10723690636081818c8a0b046c0b692511e71140e806844089f71cd483e44cb8d7a22cc35b44a58c42189c18b44979a36125c2fe85f71875125e68d8497188905fe2b3817e894318948b444978b66346c60c44958b5e0702249c62705120ea415d447f8c5641b2237cc27236e308211dc129047511b68f78f3b235d11ae329917a883f196432b438f883e0e3c42486c50d8e2d9435f872b07ba1c8220fc38f083d10de12a85e6883f1b0420f843688a71d2443044458b5210e42f1441f8d821b1c5bc86c3222230b21c7c6c50d861b1c36086bf071e255c6038b79185a256420f84450d76167c90f918f00b60954115920d1fe5111636084378bfa309a20fc6c10bfe30da125c6330495106e1d9822f200d102e20a847e847708ec00643f98a9229621fbc70522310e3e36286c30d8e3f642ff892d0cb6198c394866116e22514600856b20022f5c1f2838f01990fae35b92a7021a054a1c7c5490b2207c453e437986f204740908a3a86f329ac08d8b1486d70dac531811b16190dae08e812114650d8604484ab21650d7637e870508090d4e7108def02ba34ba19bc3a5080d0bde39c83b120a90b7659d85f316850b5667c8d0a853b0a74164cfb3066d092e35e90a88493) (ReplayFast.packedGroup 6 0x4d42ae8d2487a73f641e9915512ee302c5da92550dc2159469c83b907aa28124bbd1370be630241e98977183e17cc90649778be62ec437085651a720ee450083d5a0723b8c0ef8f8e87a744dc1e98c0b18763f6492a8a050a323b8c42c880707aa2cd419183b51ab2008c1bd8833022a13345f284b909be109c23a92870a850f566238be51dc6215c77288591076201c28c84b92282048418c84df075625dc2138f2118810f4e7ec85f3181230fc90183b10e7207cc1bf8407081a0f4c1ea830f019a2f847aa85630a8a307a901c5f32406307c906c54517c1480e2f98bb117c214448f091daa26f44dc2ff925521731cac85c51378bfe09546238c0b0dca281428c8ee310ae480c611849d20a239742a59136a407311c1958bf2a3ff151459251e78a8a309c0c283ab1cba3cac1ed83d9019a11c46b151e187723972010c37b0041477e1ea8152a3bb04d495351db9e7e218c3f5882523b31a0c1f6489f87960dfc44f40219e1208d420d83a70d7a0cac7ec86e504aa0dcc0108833116e403476540ab864602ac8ec810106e5476687591dc9e2f0e1458483251e2e08a411a91bf0d7a28a432785a7239928a62978a28a3a7132488b40f383ea03ca8e6c325074a3c5c1c282351e362c248e0c103025546fe192838512b946de39c87628edf056c3b751b58c6a0864236423b830a0eac1928f630476077446751b3837a129c32091ab83c615145445195876e3eda8c8c54b22d9462e18191898e7207cc07a51218cce19a4066501b8cce4484254901a8a0b07842824dcb9b961c828bfc2f9060a03328b4c0b705ca01dc1395163839a055a8afc0b9019207da2bec57d019919be36f857d0cdd45561d883d6a29b0f8c7074e598da639628a2c27504e203bc03b4a5985b62962894c1d523cd447632c834a917322e47d0c30f1f41135e2b284d6a23318ac7efd1b10fe2164a432ceab0ae221923e0c1e10f813d163948fde8007000c7a24d6f800635ba744c0031d1137a60018de89bab000c6ea4e25800638926b0c0031ac1089e00182269acb000c6b24939800624e23f8c0030fe13e7e0018f9e84af000c12b436180060d82328c0030ca114be001852ea09b000c82648b7800622da88bc0032545193e001864e8997000c265441f8006107a844c0032111445600191d282ef000c0bb510980064b1a557c003155d441e00192c49033000c40c5103800645fa4a8c00312a13e860018fa09c6f000c71b50ed80064842835c00320d53d860018f60a093000c8245069800641a2589c003162524ce00189328fbb000c3ee4c05800630121bec00306f9219600188649167000c459482b800620aa875c00325313d460018f50a1cb000c8ed48c580062312846c00321193e0e0018f8285f7000c17d502180064082823c003208d3c060018f008603000c1804f0380063c0a066c003019900d60018034a1c30eac44384fb013d3f7e2b2858b1d5647547ef50c3874e1af423f50b98aca4752859c6331f813ffe2b585231ffd42a62d691c6a0ab159482a50998d6a252a84ac56520a542466c687630049421e29291b086c70d8c91543d78dc20f5a38bc633237d0f5e00183d70e2d35c61c283ad060608bc6b847438c5a1d0a6b8cd7104f23de4206439f87520e7a840c00320be062c82984790c420e6412b861d1e0241ee04a848c94a30a2452881c4a0df1ad47e44fdb9fb60e6482f4fdb8c4a11e40e0861d0b4e3f6a836d0530d62419e23c81c10732150282bc0031baa47fc01a46138aca1ac4355853d0c263fda82ace9523c218447494ecd80063b32822c5651ffd40162738a889ff319948bd4ff78aca421a11dc23b1f8d20ce00188328cdb0f7c33687209fe7025c42744d7a2be1a8c35683a50a7a135c7e04fdf8a4a1b7c0998ae9220d3f3633291089f8f000c7499051050a37527d9c62f09213ec60e581a103ed2376001812911b93e8e39a868c9f3b04040a949fd93fa054a3f9c6250fe53dc639c83b11ee1396609f831b1cb13e4e10c8d4a9cbb0eac72e4f8b86361b341df91af10de21c495287c90fae3d2c1ac4f81846e352a7bac735128d3d9639592409ec70c949014f5f89421ac48294f578a323cfa7a2c6b51baa3cee14783a09e5f016491a439f8c4e0a2482e839f0d521acc19581dd0e0e1c543a04f2983c63e4406d81729dfb13d491591bc804700c40118d591eea401a6c9c1b50e0a12420c9cd93032a064c6e64d93800a06446c94ee78e021bec3464ecf9f523db26a3cd47188617ec62a4e89810a415a733c6fb0e0610326cac2951b29398e2248ece9b1301ec0408d889cc30ea41cd4e538c5a3ec2712ce611fe5386625e8b929c1f1cac8614de98d6e375626784cd006935f607883fb062d35ee2c981d10b1535de0e284ad0e8135d62a48bf88b5f189c2d782870c3535ce6f48d26909f0ea4144884e9ae30ecc87641138316133c0894d6f810e3a226b6cedf1dce46ba6b5c13f146111ee23d8d629ad30de44cb81231385359e6ea80049acb3d444674d638ac615026b0c72120d21c8a422c8951089357e39a8d5d8d2a12340758d0a9ab70a248d14d5986f63bf269ad1cf2125346e35786b30bc9342e246877d09111d963b283ee9a0b0c1c37f894699f31b7c2098699087d31c637f858b0b26152c6384b6b96d628fa66bc307128d31c60ef8d8e93d3)) (q (ReplayFast.packedGroup 6 0x27ec4f989e71426153c28884e897632ec41f18d251ca52ec66928e2d10c20f8c01085f70a3e048460e8c5118223d5c25c85eb17622162716cd251c59394e2fb8bec9c5b17dc711c3e31415372639c8eec9ab3375429e4d2590c20f8c01083eb8d761b942cf8255222244cc258832b07d530de11b900698530dec11b8f0898430c0c7b848618bfe21825d8c219100e3082430c02107c62ec42fb88609843137c21391ea90c32fb443085490ae62a3a430c86117d93016195908897631b9c35d8fd90b3e09548889133168610ec4048ad91772188c5d88678977308e4115803497630b6c911813522d12b667ec89fda2e6293411c80348cb7210c74685bc86cf041c746414986ce05244fe43eb8dca409471183ea87c7008439a8cd70042408c1f1865a903311542268cf08cb718a452687351fb229e47bb8d5f1f72182c18984ad0cb6352c20f826702920cec7ad43e38dca463c2cf8255085a437c90f86290e6a1a5415883db231e016c373859f07c61aec7ec8c051efe357a32dcfd9006a2064216915a808f3f642e0842d118900867ec80470e6a0084370900907ca196a542c31d161d0f9637083e50ae21c8a432ca790c5621946af4a378a8a2ea24c9c9910a92278242ec85d1729253e2a48992928b152451b40218bee00822bbc50d0659008601085770bfa25140238c3f17c2146c79f88571dca1b0439a8a791eee18d4174870d15b23e424a2c5f7176122c6292832c8c171cd453c862b0c16357a432c63522251b1679688088cbf152453a465d9f122c92026c735009915de0238533874a0f2c2bb450197aa151c53243f38bee30fa1f1c65d0876178a180c7370c6a197432f8825060203341dc885087b71884329868c86df0a1415a433b87b20f6c066431f83a63522138c62b1abd084e20990d2818738840b08d2e812b123429e80951ba902ae31588eb1689013631589451eed008637280471fb209540618b4300420dfc18880ab1de209c4970804d10560dcc10992bb1cce3f12010c36f063e011c061802104aa3f6419d8c090d823cfc42b8ee507c618d432e870f07720cac22992a7029e3e7a1f1ca79008d0dbe2868047065b3f64196431f808e3f6418f850d065b1cd488c431f808e3f64432804714f20c7c02380c306de18d43a6854b065a30dc2a285fd17290cb632f865d0e6a38b42c88f7706263a2218fc32d07c6011c0618f3f10c61fac37282551a36179c18f83f30772478c1f743f38dca095406180471a36179c18f92a709f246c21f1c0c304aa179c21d80470e6a3f641f180c312ee09542f38d1b0dca011c5398121236213e41bb83b923c614ca196c0470e6a030c31a832d1e7e1d34431854b0fd60fcc7bb44538e6a3dda1f9c2e923c60fca196c65d0e6a3f6419683e38ada196a196c65f0cba1cd47ec8a730a924134610431f8a9614048a942138d6213f4765413580b64872061c047065a030c0108c290426145409a42138bfa2c0209ac04707c6030c0108c2922e2215c4078c09150a1b0439a8255026a42bc174859103be3e4209ac6c11852011c372920b0c6a197c41283b9026a0cac18f92a703a6253c1d187030425030e023832d08a6030c023832d08a60f8c1b78255150a1b145dc8635116235625dccf3f10ae203c7728bb90d821b944129105077230dc09a853d0a7e3c1c0e99034950b09542a5874d0c6a179c2578d588d8b3cfc42b8bb90dca1b1468d85e50bce2fcc3588f070a7a30da362c0470e6a3f6432e865f2099114e3748159008e0f8c19682551a4a114c36286350bce356425788b1a2be45b2362c0470e9a152c374908688a725dc6108a850236078429983b90d8a45c422988b09a4b011c39a8d250cba4592692c0471fb2356431a865f208e34948c8874c9a4b011c1f18d590c6a3f6432f904714e6011c39a86e90a4a3494774874c9ab309543728d1b0bca179c35286629a4b3f642fe91e698830c1c7294bab8c6a29e63158fa28e972f4c2a48a788cb73e7c7bb432d84aa1b941bf83111de23724970804d065a4aec5d5823e87c709547ec865b1d561d2c1f283e30bce12bc93f80cc985317f458d4c1f8bfa2c3a604c5fd16712ee62fe8ba2950b17f46074a738bfa2fa24bbc5fd141122c608d907303c205b418c91dc86df17f45dc432d805e0cb41b791df06e50bd63e182f4913f152451d48618a8a30a22aec54917d9011e2fe80468807077c8e7870e87ab136492343d386560f2c8d290ba808f17fc1e185ff008e2f942a285731845011e02383d307872a1c2a48be4808f17cc02383d3150617cc2a48be083eb07d41bf830f0805011e02392910dca453412a872b06560f748ea83770ae2074c0a983a3005e44ba19bc3cb066d011e44f804707850c7e195831f06ed0f0e1e98a730a922f2218fc1d32259011e1e98047063e296c2a38ba8863f0f4c023802107822c3c1e9804700420f0412a86e5063d04d637284b70d621ad47658377086604d427643c18a92151453d404784aa1b941e98021008e2c3c5ca831f93c2443c5328be903c21464771914723b6218418c83b90e920ddc09a816c808f152452d804714690c762a48a34808f12e428886c5066a45c4887885910ae21842f58f49100e20ec40787490d3a0c6418f831d0a92137c4588a8b1322109c02391db1e523c841dc83c107862a141bb86390c0e) (ReplayFast.packedGroup 6 0xcb61f1810d0766239c19643b380420ecc3168e0b045e0c1c76d82bd009209ca196c10d0dd23f6439a860b065a29e47bb866106263e7c2b8916d127214921f1c3e30526043401085fd0bfe17dc116868918762e145f68c4b12da1aec318851b0a922a3c1db8dc91f822eec3208c508d1331041f1c10d0bfe17dc1f1850d0a360cb45f643e38bee17f4086868916624acc1f18b110c5236844a246898bee17fc08680210d122e145f686c706363d240908a0a8d1317dc2fe810d00421cd434483ab11e22f845bd86c706363d240908a008d131a242fb810d0dd2299c2a3860b1e8a2f5a344c5f70bfa043401088e906361b1c7a487b10dd6048c10c885915062a34344883b0b2a2192474c549149523962b283971a71227e68e89708d8327b47178d2e83f31b04387410d821a06dc0fc48098d761a3e31785da83f3043481581f90d1e17fc58a802116be043496882190f6214844f347378d7618bc7e0468f8d1e043411b87368d1f07e408680210bfe1a3c086859f1fb218bc404917317720eac0c083331e351a3e44f851b0d1d22c609680048d1f1a3c10c92d08ef31aec3178dc88e6f4b44086468f8f6219762a48a4e83f304340db81f88aef1f1c3e58f1c83f315dc086921f046e043490f865d215a0864811862900421a3c39a868d0c6a07e2347cb190f622d8a32ec10d25b615dc39a810d215a408c90f82190c52008434686350cba152452987b1147d197631481f98e9a152c0598d5e821b04340fc85fd0bfe19745f286e90a8a308c24ec525208907e608680210dd219746a385fd0bfe1a3c6238c0b17ca2dfc4b18961093a0a4c0fc8bb50c830efc6b6864110d507e65bf87391ae22cd40fc8a04893b008432e85fd0bfe311c5bf8be5021a1a3c39b8bb5077e21ac2a485450a962a1c6118e9320a2083424e473780421ba432e85fd0bfe2dfc5f2810d1816149450281f9166a009c8e6468f8bfa145428d8bc88cbb043437488b08aeb1cac125410d821a17fc2fe865d17ca15242a28a870aea308a32ed28d0219190632082488a2317f42ff8c4684933b7c43187eb1ada129c8dd852d037a0922274c6c70636435a1f2cf39156a056c8dd432f8c6a0c7639a868e821b043453985fd0a920f92086c31d021a138401086e91fb217f478b84e907720cbc8618d470bfe2ed44b1896117ca144450244e99fb23c5c2fe84e100421ba427490c31a8e17fc5da896312c22f9450283bf0a2335b48dd91b310d513a61d38b590a9215145248f6316dd0436010810d14e6302428d8977024217f489a8b8287cb15145458573184d0436086831d8bfa0c02086c10d0b8613a42fe8f3f10c61fac1dc882510d6129c270831d07ca307c16e88e911ca2c0432083ef037a46aa274c5ff0bfa0ee4412863509d22f3459a44e9804217f479f88570f960ee4435854b104a18d47ec832f242e09042f3843b15ea0df21f2c3b900420f9460f886b0a9215142a5865d14690f961f2832e86d31524524410d89c2170c01085fd06023cfc08688571dca0c7460f89bd05ba2bc447488e5160235b48dd91b31e450c7601086c1065e0c6c7a4836907ca46ec1df815b21910c06290851b13c1043601085fd0bfe1b041808b3516fe2f940868a0486030c441808c1f23120c72180c021065e0c6c39b83110d823f647a4910f01ea07a41808bcc87cb3cfc42b87cb1dca21643e484e106361ec419c8369235e3c8c55a8f1d038e2b943bc912686d33cfc42c87c9172a447c52d8573146d0cbe5ac8549149215cc0a4c54516dd043618d90d4808f168c404402182921b8401086bb1fb2011c2d086231a962ccc5268369065e1adc08684e886d31aec602404782920f740a486e1008e144401083e506d21cac3908dcb05c20cac48f837183a60dc2430c3b711dd0da6010814907ca144402383dd0e561b8469c87211b960b6c1289169003604d40ed8368905702e418b45199a0a2c121f2c72b07ca1b847ec90090a312026216908e8b8310cc8474511829200843708255008e10cc010859f211d13260298057036910ce2cf91330826437a1b4c5bd0b821acc37e86e106ee09446e54047804210cc0a486e10d763f64288872b200215ac67c9179008e08ac5dc908909920da483c4047a2f2011a28ccf9f128d011e31780468a23144431780208a2300842e085b90d66168c7ec8bb902921b840a684e987ba0dc2219c0210d76167c4048255168618bc56c43eb8ad616421f1c5ff129d05261f1802110c213a421983eb1a9608dc2888b1516322c2c2f9851902922c42288c5ff0866147c01083eb1a9608dc1f184e910c22d2c4a781498042352c11c8b330c46168435d8fd90dca09548888511226618d4209882515b220ac1dc8149254d0fae2ff8021185200841f1886109d20fac4a744338bfe10ca288cb330c46168435d86e504aa44cc50d841315b110ce01085111a9608dc1f184e90866253e2fb8b3c8a230f8c692894f0a22279a4a7cd25004213a471685f3137e0dec19182372016253a274c5ff09d114462f989e289d321841f180210d763f6460e8bb10b42188c6a58a4d043208e4274851117f62f3c28c8f5710ae0cac72986e504aa37a45f98bda8a23048428f85ea89d317dc5d88e23086700845998d4b0472188c52685a110c20f8c35d8fd90dca095488891330c6a10cc209882b1bd2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb6c18b482b94b219ec415867486af1b34387835710e1247e5fd915d17ed14462888c1a90cf306c2ff85fd16fe35b45da47f39da211942268d4c8d8b29747318ec7089a3b0231bc6531f450fe61fc8a548a1314245fc427984f22f3413a452f8a5e0ca405a80f300ea0c945848569a382233a27fc4ff1c5114be2b48731064a2c24784823512ba1af409581031e3641f419280f316123c2411a85690256040c467895d018e1cc4616852e8ad30c945848f09046a03cc2b4812b0206233c1ce8d23039e16322b4c32516123c2411a822912ba20d407986bd025614940818f1b119e367c27d80c70a5f103433a44ff8bfe17f45024445a0c61642206c0c7016a0c5a1d6cae910ce0e72186c30d17cd0dce2d68372870b347c2a4898e86e711dc7fe434d8c6e247a1a3cc250a8a2f9a129c52f1c6e1b8c6cf825308890cb6548854917dd09de27f8bf881e709dc1d6838501e60ca6349807700960d3213bc277070a0bdc39c894504ee0e147b882f705b20d1c86583ad01e603342b48f54864f350422e43239ae6387213bc277241209dc1a386e7070a0c8c1938373075a1af412a8b1f0fe61b12193c3ad1a3909de6e5822f1b961ce41c28347075a20d4196840d03da350c13b83490d6a1abc19483271e221ce41c28347075a43ac21c8d2884ef0cb441a8dcb00ae0eb41c28739081a07b46a18347045214bc69486e304ed0cb6196838516110cb66e58d7507f608a419683469aeb015c09581031a9109de13b8f108bb3422c56f434188ee3f8213bc6bd04f2015c1a08229070e176413b4d439f76428c0a84d419aea10c222ecd4308ce11742308d409b5b395c7f48e389b3f169c1c3475f8dc6169c27b85e8870f367c8e98034865b1fcc39c832d0ac216421a3c3ad070e0e141a3875e928b07746d64387928a38bc3af8733070e07cc2c890ef20c61b023afc5251c5d089601f829b1f4a1d7c1124e2f804e25126a1cd4308b2117c6a9432d864a0eb452f832d031938b609f86849b13362468c4e29942217ec5034e239e0e122a70ccf07113d383e21884150919382e74181651c29171e2e385c90b963ab22e3ce7d0b8e3a1a6e5c3851e1136463ee8ffc928b1fcc4a24d899cfa113c740406b80d6186a18fc363063d350e76384651a8535f62ef8940868f438c35780f30d260d1a6bac41312b535c6018801f025535a635e8835064a37a268ec3231a390a9e15392249a5309dc17184049a4b097486f4cf999f2119422c8d289837306c2fd8c0d184a153c6244c1b983630d42a78c5881e71ce4079495992b234946c88d2e9abf07ec7be891898af416c4a08edc982f48ac67b8d3894db29b42a48c5694db305c5364d479aea2a5a692d159088e34a268ec3470692015c77b4d0580b21fbc018812a97eb2a4c2a48bf499f334bc22f8ea4985b1b5c1c486f294d72f6c2a38a6a96e3411c2af4a1f96e2152450f4a55985a2952280c3c10a01294e5b1854914a5335e2a48a4485cb0b9439042bb810e020c15d4c518c5a021c04192d9057129a625d8a688e6f0e9c39b4c0b9626302c01a43bd8a3614545854141877a05041ac4c4b9f3e1a4261fc0b1017a0c5a614c3df1c1d296e39a8cd68a5714ac52d4c278aca46a21b7c033060e089c31683a906dd01360268f02983f260c60ec5491345142e80a850a98233c140594751a2ea1d444e94c0b830244a46b24c098d5a34e2602c2e908a515fe499915f07d50de66b4837913cd15f62bf857c97e710ac26f4bbb977613b25e6c2d704b1208e41185450ab52eee22584de86cb0d941d1417b82aa055c085817a976306642004977a19a25da0c3c029030d0fae39583ea970b43a47e34023876a008a0e1c02b0385231602388c491cb1abc4724a51875229425bdc2d91af91a6636f8698817f02e405f4b4380fa36220fec6cb03f91cf607f873c8223018c088424580c6091258fc3231ca12c46041910890271b4c409466b818e2c7a328c2e90cd5070e00e8650815f070c0574b05a5ba441a4a8cfd91ec102fe05f895095eb47448764929875224a2212c1e121e9093e21286ad0bd1085e1278216925335fc49448e58d6a23949174ad9a08e06ba547c62b1f323f7a546c5a9238d1eae3d584c7222d053619186e506f609541b986bd029a420c8754a8b9e32102c2854a7394c2151c5e34a6794ce15242a28a4694cf2d5c2a38a428c930c9435e8fe70c9208d40064a579722152452b4a198a92286252dce19172124e60c29143248e00bc0828a5e911f093c49c425384a640944478e90928b1ce44a24a378dfa1bfc15a49ed830a233a4bbc56512e31c6439591a90ce241324b6c13f1569253e0ab922b039a101a4a2c24b239924e61428216926740048208848923f18e461f48e9941227341df89d68e2b075438a48e7830200d2459c545163121960c488650a821ad469148658312150a0c3c3a90062006c87690e50506061c066473b816615020a4c14916b11a265f4851f1411044e19981128c831a2411a82290c811a261da900b069a04a44594641876a237445983488c1727242a489868393129c0e443e3864a0e9c78483e30e763c6a1f1c325074e3c24817839a865b031c148832c87670c9c88e432d879e38a2086c10d065a0f8c3748497046e0ecc2aecfd90c5e47ac2178932876717fc19685f7021a2a3c2ff85f70ab9) (ReplayFast.packedGroup 6 0x8d41148835004635a42d486488047008c02883890f11014601183891e3e00b2011c3e30d7a20d41d3832500a2106c61b9007045208d40d48e25020e008c76682148353430c1d38051200e08d4114837b1e8630dc20d8325106a0f8c35e8107004619041b881a9042b00943c58346835318943b18ecd111a11dc30f84b30a4a43ec0d4858c820f0e9c028900706f63d0c20d8325020e20d478d81031ae220ca083c05107c60e9c803823506f63d0c09591c1020e417c5364051874e1af40168ff1046e014434c802d064a0e9c35e8387042a0d2409483ea870f0e9c35e834a846f014401683a70d7a0d2c079857e80a300b41d386bd21660c94028802d255a1a641f18387074e00943958be70a8a309438d916f1295014601683a70d7a42cc016872b01e60f8c1c38325074e20d439b83ad1ae21964339823714be15940c591c121d60164028848b207211a423881df0cae07dc078867705221c9421c83b9065a0fbc3f1883b17ea43dc6a3473787c600b4584831f14da003411a8229106a19246ea856520851a6639b802c87d71b7c395893307d63f9c34c8f79113d214e1f18a6c88df11bc1394845a0261c923d5c81109d91d7e80b86768e4712b438f46738cb2063232acd851b7e0012172d13d22950b8e12c82e305c91926006811321d5085639590010ad608542c84613839e1c8a304cce51b8a34240ae8e088b57056c67d459b9a96043220ccd671ba5030620c80c08abb157496f4257806a11f412b43718dc24a747e983dd21520dc21f1c02107c515a653585490a8a29fa1dac3b50a92151c55f455d8d623b4a212c65514f10f8e1c3810c876b28742a28a2087671594309909520ce30221c3c6bd005a0e9c1a5c6251f810d162d686dd0cca40342f142cb8e36061400186b684a70974947423b82c60fba0c6ca5f046e0632016d0c3005908de06382910595069e3108fa2805b0e1c0168237001a0c941d38253071203cc1a5810d04762f0c62c8b8d142231543398845189e46bc2cd886f1076069c9148344834f46bc43b87eb10de20ec1df8c5515ce1824952827b07da07841d08295052e2a5c0d38d98847700b411d82370ab908ee12983890696043411d83870bea314a11dc3b5005a08dc0068325074e0d2c1298389070e08ec02c810d23820e741d083b904f60f8c849886f10ee20ec3f591f71716283c2128a9284770e1c19283a7005a08dc1d98925074e00b411b83b3001a0c941a580f30d7a48fc77a86b10d5618c486091c1009608ea1f1c10d06590ed60798253069604341c483870bea2ef21c3d02b00590d2e7c0802c868b08bc19280f312520be47d643438a9618d47af433f8b56223a11dc273233208ec1cd417f82fe0332193c39b07ce0b2e1cd81d5074108ee7929012805b094c1c4849704a60e24016826b04ca08ec165800d0092012c03b80b1204e193c2f38c131f0a122a165c3b500920b2c0da834b219e07ac0f891211a350b2e02486bd00963de419f812700ee1d7c2c986fd1e9a070c1f1423b84a600b4135800d01e6094c016804b067e0d0c03b80b50ad100b611d802d04a60e24324800d0dc608d4193402d84a60e2416586bd0252049c19f83450476070c3f7802d064f1494193423b8f5608bc00682cb01e6094c3d5838702520cfc11783890d7a20d411d864f111e28a42928dad1e3240623d5c2cb11521eac1da90cf01e6043412983890d7a0c940068229046a3c6c3c58c0b0302474c0ac809f068d1eae16588a904a60e2419f812702521af422e810d0a1a149404f87ab068d1a161df8c4889ef1a140ae8cd8870f0c9441a85a7045e22143a08289060a35fc89042cb84a60e2443382cb001a08bc12e823504520c941d388350d7a0c9c292875f070e3c6c45b8ae9022629b2165c253064a19646828d71068a03cc1c486bd08ba227c27b8525087613bc16585a704e6117429283a7064a24ec1ce839b0206214c8cc493b88ba227c2798f2505b20f9c0ea8317217e2c442454867821a24ec433825307121af4192800d046a09747c2875f12b524ee08688a98b4e094c1c486bd064a13da433c6bd021a169c1298d0507120cfc27bc45d113e13dc292475f8ebe1492429c6331fb2124405080349073283c5088639142920ae4a0868c8ccf107c625452f9e0e2d12288c04f00ed11be02788a900ed094e1d3825287c724ec246434d8fba1232194c5450a9229c2129d0c304a50b5622f84651d69094e12983251e1208a4584852f075a03cc5e0823712ba1af416a8f1b07c61e2c0be80b701960ca424b8ec30e62110c2c0909108de19cc4f789f7140628145048a01069a3b52237c67308de20e216ac3250a5e20d4320895d05aa223221ccb5313b62aec7168ba685ab094c079882a84a714bc079825308720c947848b0912ba483c9168bc10a2204341f180b702b21494349809f05aa281a288c52f106a19044468f09064a483c29788350c822c2421c825301e61af4288841d2029144652a81590c6a14943338f2510a61a4c6ab88670a21199e292839d034205f433385810b192966813894488731cc461642538a5e1af441a83251e122c243208235024e474a016c02d0872094a52ac185099a11f42a1498f81964712415c67b065220aa48fc91f232e2faa237c46f0a8a2f845f4863b17c919ee05b80b90cf5093e2d4824e928b)) (q (ReplayFast.packedGroup 6 0x8cc462432d8dea028c318848d207e0cb425481f100ee1aec1db8fbf0b12256a196c3b70c621aec7bf87070b0e2e120e2c421038901ae035832c842b0a14147802480d7085485383b900d62ef48a88e5d0d6a2e1c79383bf18a5085685382150e6a31042b58406842b01ac5de8c4f042a2b8c17783ed0fc23b941e68c5317de1514615856b0ae63134563887a879b1cac203867d214d08561d582150e563bac5f78f270c81085662990a7075601ac5de856b030a15cc44a8fb7158e100a035c06b1de2103a035c32d00d6462c207406b989e103c10a8b8707720f341e88c530d9a01ac61e8533189a21ec437883b0b3209ec938859525091666496840e8a6718c4144866480d70f441e6840f0a66189c144806b0d4a3c3c2074533989e0f446298215170e1b341dc840f075e313444a859910f64494437827b105a20ec618846906063eac10c85b7084e3ea212bc18b04ad103e207832c89ef0e9447f440f881e1ce420344198d76199a10ac2150dce00344ba8026842b08541e5837f0e72344a10ac3410429103e5f7856b0c81101e82580251879101688785fd14790f667f7912087af103c2d89289011d0f4e31b8b36863b188418e43c989ee0e9e1ec841886c30d8422a844d1a210d8672d84651a1d005e7808083002d0d0619583cb25aa00341bf834105ee009c3738fe307a50d0639c8973074a0cac96a83d70a662cec308837f051a0f2c3018407080a0c3c1b0837f07960d3c8868ccb1992331465f868105a6129c1e4870b0c990c261cc8db2847b077484641c58b4208f435d83a9067e0a243a081c506822bd47a88fd120ba0c246bf83ad1dc20e9a39ec59f0dae3492129c42104a50f761ee83f08e47169c594871f9e0e466a1d1cf510745043e35b8209021e445237bc1b50362040c92b46e589f20552204cd2d1a6614c468040538e6a0eac478840900b6014c94a46dba2461a32204c207001a08fa0d4d1bf0811053631281a9029919f639590548ad70eac23c906125022194358856a8cd30eac7e043f187521aec19f85a11ab60a2411e837315ea3d44173905d1afe0df477083f086bb087c0068af8866f073c0e891bc85ab27b42c0426f85aa34ec22c8d3684a319f4331420f9b9a34440ae8e0c83eb110c22080b9260d056682d89410e3d009e0fa80270ef204b2013d15706fe14940ac8df10042455c2928027147907d61e5873906fe0cdc1bf81ed03ea1b9412a86db0dee054a0fac1ed0cd207d48ab837f04de01dc00d815306da094413180cd06ba083a137c1ed0cd2455c1378311092d09be39c837f1a2607d41ae872306da09bc0a98737805e006c11f472384a20334107c20f20ea125a38dcdef1bd6111c6f6469986f220a431d85dc8cfb12bc2c846558ebe3b720c9c6550f42111c0c98e3b0326362c6e1467b8d721c9c77746738e7223fa334d1570a49199e3118dc88ccb1684035465980a62102327c59f008e3e32250c5a10941140e2818c330b7119262dc85bb00b63892307c6e50c1d16b6310841f0d190f660028d670536377211bc32b20620f7482e83d90b5a08dc1828ff28b5b16b40c08ecd044e027424946418a8a30aa31bcb490bda2cfa1eec32b07ba40c230fc33b030d0dbe1b780348c1f3e6c0808ace8aff464c16e4287850e12ea2bac0c7019219f2239ced3258603320d6c1eb03e2189437f81ad091a022423986668ad7189424686191ffa02646b7450b83020e8225dc4d9068912ce31292bc88ef0d84391443982063a321eac1dd03aa0f5220dc1f3014636cc319860e8813028c31981f307623a3c89d4003830a41442af800287e70ccc92343eba42e0ee412743e3876604321a1d1af06863c8a1bec289064d0a0e14180cc867f11e40e28a510d620cfa184c289206235dc184837c875b0a248bd8669064d07f677287cb03f90e9e2d38aae8713188486d4387961e3ce45ac437b8bfa0fca1b8c72b21410dbe015836e86d7003493b40b180c21cf204ac0b101290d260068fc483930b4c0e44111808604421a2d0e920ad0cfe840831f9fb641b2165c18f06d5094e144813d1cdd093e3328f6482ff432c961817e846f189c14487411afe44840354235858e2c8a117c2e7081108a62cb8a68842f1f746ac4215874a4722107c4b320e106a623c81c4831b1b8c881414d88f2128433d8d0a82533ce453341278c4218da083c1c71579014680a889e805b497410740238046298425e8a62804712ec25c8a70801b008c41a83a7064a00341bd86e504aa3e6c7a1900702020534567400d805a492c0168325106a008c35e8051151a041c4298127045e0cfc46e800c824f1af40118325005a01445468835020e214c093800d0c9e237410b828b0ad61c64395904c824f20d43208325074e008c875825323f9041e01680511a7a00b402886bd064a131c0118ae90dba21242b5850a81830bbc3044051804600b436e8325074e20d435e8051020e193c09492ad018245441658de907be08a419f894a81831af4011802d0dba0c940288835020e193c35b81270182134449e90190d7a0c9401186dd127a00cc1d38345250e297a083c02d093a0c941d380510cb2008c35e802d0dba35c477f86b70b4e15d40c64051804600b436e8325074e20d435e8b09001a0c7c114822f04a6097478d805110a606048759089201a24f41274051801a) (ReplayFast.packedGroup 6 0xb6c85a40279d0200a40138e4b008a3f0c024848a804f01046cd802700be012468c4027811e3a0407080451cfe127c0de808102a63764013805d03321e4a02ec0411b3603e473d80550106023c74080e1008a39fc24f81bd004e32b402e8e15020a03f474382c7059a39dc73a810910f219fc0c784b50f360792082c0411b3601246c440fd88263dec86986e30baa13f47a886b680bb023c74080e1037a054c6ec8027020a39dc02e867f02123a1c07e87770f2e153207ec1531bb203dc07c8e7b011e009c07e4109857e01046cd80f91cf60e5465682d3059a39e473a82a9090e0fd418b405d82a6376407b80f91cf601046cd808f1d0203840228e7f093e06f401384b50ff21ff43fd877710421e6486c814300ba07940f384e1069e39f40c783e90776407c61988791cf212c44c785c31d0e43c43848646820b054c6ec80f701f239ec0478e8101c2011473f849f037a020401382351d0e18dc25a87f90eee03f686c805d09c2084c73e40f988b23a02047c08f1d06119c68c8041056d023e742808f0c4d01060a980411bb1023e279812a808b3a040478e7b08b6346415b808f1cf619f40e980f9020a13e470a84f31d0a12a427081531bb201140ca8e3d1d02126407e4045820a054c6ec808f1cf6011408480f8820b023c3738e7a81f303e46cd8e811d06120c22b8e7a8083065c02040f982a637640ce804081a3034441f408d85360b1c341808c80833a0406b81531bb200f40138041107e3462020c1051d02054c6ec803d004e39ec020875b0ee2115c74180f909ba049207cc1531bb203dc07c8e151c7a3d3c2238e7c821313cc742810906ea1dd2084c1531bb2009c27084f925623852047c209011e4a7c74184611d01023e1ca8e850212144404741099e0e138481684a9082a022424084831d02366c06b849901fa38540f48109009e27f421840fd80f6054c6ec8027072a03dc0e3875315ca0afc3ba8e890eb21c4c725408f9a323c1c27081531bb200e40138e3d09063a040f48d9b01ae38540ca80fd011d064639790e682570e540958511039904ae7408e7b02560aac0648395261504ae0958e7b1d0206442c4845b1a32149487381f4832339ec0a98dd909ba3a0472581531bb239ec01381911d0a06f422d8d190f5e0ade0248d9a832312bc0c88feb1c290aae22d8d1883233a0472580e102a6376473d80450ede063c0cb81911b3638f4155845b1d9e3462155c4af24924bdc29c928f0b0104ae73d82ab1d01015e096812b00ae3c22155c4571d0508260828d8882a7054c0e641e99d0234642318d8909f23a0a0e6cd1908ca3a020a9c1cd02a5074e06b8e80839b0e54863864d1a3103f680e8a3881a70c6c2bb8f38815f3b3c24540279d02009c024802988ca3462013ccad08b239ec0138e15005202ec06481cd1a32382c0ae8dd900b202bc209901f0fde3c3421f84ef0b3e132c3b38e8c815f366c0698e4b0052072c71e81d11d0a07340138e151a3205746ec80fd039e39e41eb80bb0412018406b807b195a02bc0e9818f035607a46d2868b081a467473a41d39a9204b20e6c45902a739ec082c3950a2100a60138e1501a6392c01481cc815f3a1c2e38681039100a622c8e7b07ae009c0a98e151b36034c7258395195a199468c815d1bb20164014810503ee3ec40c781ab0b0a38f474280fd015e39fc20a90e4820b32b41ca80d31c96116473d83d7004e054c70a86651a3205746ec802905ee199a014c2d907f60f9c00681f71f620eac7468fc1005e041425280290741054e70a8395195a43e400681530dc2286c3328e8d0c8234620a9c0d31c960db470a8153039b3a0c705815f1a323de46ec4153872a034c72583fb03ee0eac656800d05b219942c48d190e0e05742528dd91f623a347fa802f00530aac8cc40278b6e034c72581cd02a600a40ab81d321ba0e540068027056d16de30884f90c610f5e1ca8c2e8413126c24c8e8720d23a12069c395041234640698e1502b6431c6ec40d381a6082468c83d701a604241048d191d0605a42db8dd887af0e547a786651cfa112473d40d3841234641ca860f1bb205a4741924d1f2a3a146ec83950cca39ec0228e3d032201246cd80d307ae39fc73d86e50dcf3c1c33e46e589f219f62248e7c8ccb013c8a28269185d183e1048d190bc304042dbc00d24ad08260ef806f02ce05ac3c18dd91d0604042db820909f21b940a9860f01923f2c332420980de077c0b38dd90f0608242f08667801a04b22f0c00d0202077c74692450bc1082603781df02d63a0c2db81671bb21e0c0e984f115d2040403786670dce02146568f090412422487945b7865616da333c1011d1a199673d864d88b63a022dbc06f03be05ac74181671bb21e0c08086e50b6d19060ae8dd88c6f1a1c74043959d020e54318c4611d050e5674080b9195a189c23284591a3239ec07780e701da104c80f8e711cee366c725843f09f213bc7428687037a38540308631058a0b1c1608e791d0e39d41ca90148c633a0424c807b019e1d12313ce810c23113473e45b7a1e6003474645b18da20efc31d910a850f0034587409d8c4e0edc15e8869013a0a1a1a2d1d7037216840e0828f085e0d122ccc2190b3514ce17788fa881f011c5dc88c4880f3e7c4f444038dae1b8c29243cd875223ba196c3b7065a3edc042896f0206))) (q (q (ReplayFast.packedGroup 6 0x7160e282e78d721cc46c641c58e621ae44d185492122260a070c62b188203842f889aa81c3310484289a50dae4a2c4d886cb08a629e41748635220248044d0805d133d02b60e280e101590b4e8bd91b511090b362ca8cdc808b167c02242c1827e36f2070c72d01c102463298090857f1b1c91042b98ad6043215bc4170861084e044831e8217042c10941bf837e49aa158c10516910ab66d88d90842f43a410b41418da60502155c7b7234609ec76c42a78b3223ea129c3ab0416239c52f41ad8e62412a0ced2c1033710841f840e1875e0f4412940cf87520df2056c32d07b9024636b872f25ce18848f240518dae188c80d80e0808b1b5c21985bc8083010410f82ef054a01140ce833c808b1f243f1819b0801010610f87b90f760c543f38bb1067900de02085650e563f340868045006e00340568a3d09ae00dc8668041184e159439585d10e3219c491781d520720334076853d11ca024400690b907220e3464390b700a1019e6ff80671b7502b6263803709390246006812d008b25dc02040379a420104822872b0aca3aac6138fcd219a1c6433882a7019a0aac81c86dd008a408407688e51ffe1ae433186671dfa003491391d7019e1c246c6840f0522227c3f98fe7213e00dc09a80ad0122307c0bcc3a70273443c2fd83788123149c1e4899d000a02443ab87870fda206c0d6853b055a071c2ac813909ce05e46e042ad9b76119467141ad95a606b42ad8411038e36e2155c0f120710a9e395857a810f021c9318a82810f17c42fa8a86808340e486685650e56021c15381f1034248bc2a086ad008211dc02242a78cce021a125c9af154a04845644235901a137a043d0b90e56021c11a824b0aca34e435684d7245e072c0c281f6849708d480085651a721ab429e9249237a003426b80ed071a1b0211ac2350aca073c15380b70172033c0f880ed01d2475c0a8824b07661952125c24b1fee1ab49178399109215947fb86ad0a7a492403284d7001a0e3429383e3028628f403d8def1bbe378c6da8df31bda37d424d82c1038e4012153c1cf09ae43342b282a702ee12b474a81f6854f073c1ef82ac846b135c86685650e5603c41538235039e3e0c16c82ab055b3fdc356847285570ea42b2872b095a3bac29e423581e215943958d390e4a1ab416d853d095a08d2153c9451089092e1d98676847f1d445164235a19a15947448177181248ba0f2c1e51559089e0448c1081f303e44e18227047e08d44de423f849608fc4df80f90bea270a125c24b136e15142918731257226ea142c3ab11d9092e07c89c3044f17fc4e240f98496089c07c89c484af194c391424b809a26f211fc0470c5e45cc398873d21cd08d611389c50e621ae48488984844f481c04485f901f9084e1af81548413177421a898c83cf056c67e41ad9c02119467740b396e616ea026c0b303ce40e41b8916d1f3206b431487350099079e8118209243e06b431487350426079c52d8fb90149084e10480b30e6a45b40d68629243e12342558f96841302cc8b681ad0c52082404484d2841318a439a82b10d2902ce39a862904261a540788209035a0a9c2c2800d0a32408c05942138c521cd48d88f990fe102ce0598d0a84131cd493c85b31eea03c431486bb0412073c97142099eea16cc078921f035a08242ba902303ed082631485bb0d561cd47cc8d60835b1cd44a38307042603c435d85a10e6a2154960915b1f7249e40d6842d0b5a026c0e781cb0411084e2d08735258245b47ba830722b63ee493c8313085a16b4780902303ae026c104c617074507a606480b5018e07447448880814303ac13940898e6a021e04380a10111062638386a90735028631584790aba1d7424a861d04ae062483d841e813718ac6ae4089813618ac04380a1011209c2050c185014236820f3c0eb10e907961ae8b80811318ac04392a1016614e4050870708e202242b3840681431c0c35483a0810f028423c862b010e0e4c29c87070d7a02ca043c62b014211e4238808703ca159c7cf845283cb14fc05986a722710286315848d013618ac050911b1a1618ac050870701d627a2050c62b091a1a9c7e4809b0c561f14685409b8c560ea40f280a110ca1cd418381e7057a0ad404d8d6f0d21079e050862b07521cd438388f1049607940f382ad0919079e18386a90752314431582b91cc2026c7808690814307941d4862b0a7211c40f481e701421c1a0f3c3a90d520c1c691912d0742423404d81e681430c1c0f48475011218ac11383a9057a28dc0508285006907a60f2847101120ea41998d2305f6114a0f2d0e903ca475c874853d099a4b34050836e83cf0ea431582b9057a4a54142911483cb0cfc00680b283a7061431c85d7186209ec234906f074105ee916924302f507360068af6832f0ec418482b8832b44848bd4153801a2bba0a1ca3d116104ae22c8cea824b047408d8aec8213012437b4105962a20f407ec10d076604347ac8b21020a45c442b8ee501fa128431a8b4b22d615ac2a58344820b146c58a40fd8bfa2cd207cc0f9240226ca07cc62b14f21ae443f80f9138e3f043308407066e0dc207cd08513721b4c22982e914f218d402e8311136903862cf85b9203e2052019c033003e08fa047d01107a5020e527863b149501761df910a808b411c020c5651fee0b9c69c4029816e) (ReplayFast.packedGroup 6 0x2a22058c0170161091600b8244875f005c7ae43a9802e48c21cac01722610dfe00b8a768683005c3a9433f802e1daa193c0170ef50c2e00b87be815b02b4663429f8daa1c24151829e85e7099c7a042c9924e117c22c8d16854740247cc8453067a3e7a150c1e114e10a7e0ce800d0bf62cac5ed85691ffe19ec6018ad50a1e087c3de89fa853b39240ce42998a922f5214bcbd50a9229ea11cc425021908b61648ed883a73fec90b41b594661524586419d833a30e400689ff165e2f7c274802116f106764ff9085180e00345978bdf024212e40ce902916f20c6c369819f827e49bc8a087cf0efe20444058bba833b27fc290851718724214603419b8e624242085c4f1248503f607e8299053632d207ecc9b052e327206ecd9d0ca20a6473240ad89b6321a04bc0970dda0c2204bcf670215020634f87fe80ff0b5c76d832680fb031c1e7817d239501ee03d89db00fa4274508407d80fa19fc27f407d80f620244ed407ba40a01ec01b8a1480f7266403d8a07011228442b989f50d9601f42b58a0e80fb0eac0e9883110e648cc03e887a80f7022403d899880fb47844e8407b94221c24196856b135e283c41c857305de27d47a986cb13a2478488540798e0a121c93984390369005e00b8021002e17fc03c807b00f20134480407980f221bc42c87e3002e020476f850d00fa3c8c2a590f503be163203ec017033e01f411685ef012e01fc212896880ff02040cf83e9033a067c056807f084a2352056c19f084a0d0203fc01700fe166a04bc01700fa08b42f7819f001a258c08286f51a96234403fc21901b901f600b80790faa067c03e897d001a4a3c082824107d501f60cf862108d64a2c46a8341012e01344b4407b802e17f447e4079833e01e403d807f00fa248402680ac80ff01ec00b854501fa01fc2fe894281fb01ec2a2832d00fe1524457407f85e6067a03dc0fd03360a74150807b01021edc03f903d045608e42a2819f00f20a7c4a684791baa15247e488bc853f15148118549011222ba14ec0fd0f6e020403d807f118e40f4026892e81fb1edc03d807f053e0a7414f87b70102005c03d807f054239b481e800d11c6022407e42a18a8a232c0cf85490ad6227214fc7b7010201ec03f8921119a151481e89430112258a14ec8c71cda0dfa0cfc10d002d066e2cd801681bb01ec03f83a88103005c04085fd01ba0e940cf819b12c5067e2ff80168337005c35d8ef30c46043206ed09d0103005c010829f11f2005c03d807f0102230c04b890d05f61ee42cc82a28103005c086807900fa066c486407d8bfa005e19f801701ba020418588c6802f005c03e85491105025e03d807f243101f61508017012e01f403d807f03c2046c14e9033033e1e4418a90d1072a480402688fc872b40a448042a1801a005c2a488de802f020400b88a32052025a00bc081001a228400b88a701ba227403d807f05420e541d4cfb523dd0e5617788bd043e013445a42a18102037444e800d114222ac03d807f05421ee418a926f10f90cfe0408017067d0dfe00688de8683003447b433f914e152448442f380f20cfa141c71f0c3103761d480970c6623b204bc935012e020606e83b305061ed43ef80dd010201fc01b8981011225ec82c856b12f10a0e06e828311a6005c489807b00fe40f44bd804d12ca39b41ca428381ba0ea4141834112a50a0e0518079030a3cac8ca8b4305e607ac2388282868303741d7430385de16c214ec07b00fe0a7214fc00d11b5037635c87311dde005c1d588ed0e621ae4040807b00fe037431588552122257c4668921121a258c2a2903d12861ed401b87df1cd50a7681e92930801005e39c80170d720a7c1818341118e1514848829c86831ae47774303802e0c0c14f87170617152444e4303802e0a7c38b88c6853f03cc03d807f053e237c44183031156046c819880912410c0e079829f11be1ce41d888ed0c4a23fc495834112410a7e07986b90a920a7c4798dc911410a7e2a48739053e21f41d888ed0c4a23fc448834111150a7e2a4829300f601fc09090330a8a0a7440488b4853b03cc1d881f311da1de44a186251271065e08e80f8802f005c45f85491269025e2a488be802f0c0c00b8979053e1a9c49a854512a6106c829401786060a741dc81f30e72020403f83d10796260448186cd225625ec316830b032e025c2c8801711310c0e469830312f20a7403d807f001a23d41e487b50f8e0a841748f7106fe225c481926f12690f261a08965009a25ec040807f0fbe41641e88980868301ec03f8e5e8607234c03d807f08322594006834111ea4864481429d872a462418188d30792260417b918905d2020403d807f06fe0c44481897b06360a74150821f0f6a25943ef841920b225e21e4c0370767254c1d7c54512690e5600688f4813b0edc04e84c909750e4609682e5880a0df2073cf7900ee039c0d8420f85ca083a1c6c72d061e21421becc870e0d0dd68b18cf70b1d042e921810b0d6d049695b812514860484515436f92b630cc22e436d8586226a1afc00d16150ca61948a7286bb14249548422868b17e4035433d8e5615c4309837085b34124066872105b21a4202bc1030342015a19bc2e508ca11642d58cea81c7369c07180d519c10c7e0c083730ec63b343128af50e2a186a184c00d07190bee18a859923dd)) (q (ReplayFast.packedGroup 6 0x467c7f18b7681771bec35c80910ba224142be40ad815a053c06480bb00a61aa437d8255254e3e0c0ee8590815b014c35286a3015a02f4014c0cb005102b602986a50d461c0c35e80ad01e209540fb8351019a02fe21d85e8815b1bec2c9859100a6095435286a309e617a203fc12d06f9014e02980698d761ae424b40539fb202b40298f9f017e0c7c3b04053815a014c077807f0df61ae413680691986009c2e5806b0b5a0432056c0c700a603bc03f86bb0e061bec35c87010d7a09b405682590bc2052c0a882e484b31bec380856d0ec201dc00f86da815b1a8c3548ac480a70c4403f86b900a63f64035807b015a086413a8f6704b2317c16b82fd1f3e0c7e2588ee685fb1a8c35480c9029e0ddc6468f8302c2325216bc455195d0966188807f0d72014c7ec806b00f602b410c82751ece0c4c2e585c904b2053c7cf82d700d21194668406989f201a216bcc69096231ba12cc6b900a601ac2e485cb00fe0c441898fd900f602b410c82751ece1a8c354837704b2334c780876084b31bec380868d00fe1aa435183110d72014c7ec806b00f602b410c82751ece0ddc18984b1067502b618386a30d5202b47b3826718ba32642e585c9194632a42588f9f029e322c1bb8161039e324a056c4e10d761c0c37d87010d7a09d463280270e6e172c4218cc3015a4bac1be405380fe0c4418986b9060e1aec38186fb0e021af47738fd900420434184841f04ea1cdc421837d080a014c8948188849b1aec35c8bb717020174624412f98ca1194662407f84c20c4413182d70d761aa438186fb0d721c0435e8c651fb2093412c801d005e04bc1be840502a232440ae807b012201fa0a8c70302a22ba40648ad8849b0984183826318ca0c4c17e824d063e13e4198c45519850c7e35c802100f63f6435487030df61c0435e9077192205740b0837d192e04b40e781a10b5a297a17ecfd920d50aee3818701057630fa171c12105b70efc18d83390f921f8c1f78549049d0a0e2d38282849f0efc3ea87e310de3c7479b814107da3c8c8d782d101be154c1e54239827e48cc4018ab4845f46140f741d3903245da0c0c09117ce05d40c0910103fd06060488be7210a06045ac89e1001a2c3c5e481d30a2e04fc2828a6483a700340488be713c22d645878bc9006e2f5425e851706360d843e38f39022a1f840ba8c1701222f9c39386b91dde2b0400689e122360eac93d8be50802077c03c8109066d06060488d2117cd03d61988f3a810b02140c08ecd07561aec31185bf063e10b4147839916250246117809104721cac0868ff910c242aa048c239045e024401b810d0bfe17f416d8c228123043411782db0a8a0084086823901ea003404885fd16b22b045f28b0f05de1ba411c835d251e093c12083b903a50b6e35d86230cd109de8268591095a1e54246422f8bfa00dc280804d006e17fc2b4417584ee08bc16d8037001a1b540ba42db84ee08bc01b800d05b617f48ff42db801a1b5436e822f04ee013415880370a8a17cc593427784ee1cac351876305b608bc28d86e1006e0b6c1718a670b321ec2171c6a304ee1cac3b1822f05b600dc2fe83c085b71b5413b872b006e1a8c3b18a6c84ef1b5436e822f006e043413b806b0be2426a13bc04d006e1b5413b86d50dba17d4035422f8daa1b74117804d214a08bc02686dd0bee17fc5f6422f8e5600dc36a86a3045e0b6c7778a6c85b71b5436e822f00d600dc5ee86e116c21b7c5e8800d162e2f9c2cb92d30f8e47d2117c0370bfa1a8c086834b07561402016c02d05c503766ce80dd1b2a368a07ac0f50e5a13da07ac2fd03e60dc417e81f30e5a08bc1e887250ade03d2117c72d03e60ec411790cb1eaa15bc38e838d019908be16d822e85fb00dc2fe850081eb22e407a42c98c0e0b7215cc1cf1529085e8eb8216840b33d4674870b19e507be8d78f23094e0efc18d87eb0fa208441f683ef23de3c7406f81bd072905fe15c89f102fe2e940068b1d20522da416487c70f923b943f1820505e505fe15c838b179605fc610865e82ff0ae40068bcb07161ccc2a48a750a8a0ec40f981ef1ee20bdc60082fd121e05fc1ea909885730ae403542f3926e300401b8c151e460efc87a91af094e0fb406f81bd058e0eca164d26f17950ae65e585450a92300415c8a74840b15145e541ff812208148148b9c812302445cd81ff0bea2e5a0ffc1ff173a081604885ff173507fe0488b9b03fe17ec5ca41ff83fe1cc484282c883ff02445cd81b715622d3c0068afd0636170c5cc82f3173e1b3431c90851722274c102813f07ae1c34425886f10e21a6c25f84c10f9220ec3eb927123de0d6c10e81fe87af0bcc5cf90851722242c2a5854f1726475c20743d38d6a233a179c1b7001a2bf436b8d31210a14344e98b4f17220f4c01b87510a56079a164c05121cd02460268b95012217c45cb409181222e74093810c8123064436b8091001a2e6457e9201169e0c6c0268b951882114c55882f304da087c16443d38e4e274c5c8800d15fa0c6c55880370a5608141b087c723e2412c5ca43cf84ca01121b0c6d3027e1f2c4078f37246e13aa0f3c31b1e7239643e3854b0f96255c69c4017841e0d84232844d03ce33b200ac0170029092600b82488797005c3c943c9802e28920e4c0170391002e00b800a8223005c08843b3802e) (ReplayFast.packedGroup 6 0x7f410e821b05a2071c047c011002901a603e83bf021a180c0348edf1ada21ac8dd88570d060b1c0de84a701be1f2c03f864a80d317f400683bf0d8e143404780ad00d21a0c17781f914462a8443b8f390fd606641f740ad8bfa0f0a047c2e9001a01f408685fd0dd2023c61d82d30561023e1a7810d05d23f6400683bf0e121b1c37480690d0607e443b87eb07de077c44282190b1a47bc1cf813d011e075c792819480ff209c410833f06fe018c1aa407d8b860efc08686c70dd2003403e805d0a5a18d43f287d70b92485c0d3808e80fb0ba400685f30bfa1ba44368a8705620c6c1df86c700fa172406981990ec901f61df85f30d8e42f4885887705d21fac1f781e110da281203dc00d15e101a63e387c91dca1f8c8ec870e80a7037c0de830a809f17d42ff806a805301f403f802900d21aec35286a30d72125c13285e48053013c056807f00d200a435d87030df61ae438086bd04d6012408482bd147a01ec0a18c81190a0a6c13280bb08de1762027c0ad00fe01a401487030d721c0435e80ed04d63de403b8049003a013c15e80bb0496014c17082910c2e123a05dc70100521c0c15e86bb0d7232046428c89000a16d414d8ade815b01fc05681df017602f4048806900de1aec35e80210bfa02fc5f48a0916722e0c09081730f0a2b4205ec63500fe03bc4128069015a09ac0768f7900ee012400d804f04ca00847d785ff0bee02f407e8ca108b2329207ec02901fa32e46478c85195610a408840fd858a03f444d8c7481fb07ec48c87a70f863dbc63d84dd000903be05d807f017f143401090711ecd02ee03480ad01da18d4380854b03a202ec3a6810d07b2254205dc0910d7602ec2fe8688817700a4381870100fe01a4056826b01da07446b782b501221aec05d8cbd194e32dc14a85fd15c102ee2c280ad817602b42a580910c6a1aec05f874d0bfe04342fe837b0ca6311a05fc51509b502ee05d807e817b1aec2ff810d0bfa17dc5f2865317c102ee03480290e061af4024826b021201ec64280051902099464185ff06d902b637d859080ff01a435d8cc508b2113466092af198501a6034807d80524ad2034c069005209cc35d807f00fa319c63688bb08261134634407d80fa01fe23280ad00fe333a056c465025e1aec0348cb1015a1c0420992ab11764b2463f8ca50b86357a056c029015901ee35e812c80d301a4014807b015b318c2328cba80f702b403d86830d0e33542ef812e80f702b435d807f08aa11946688ccf1f0a177c955805b19aa31fc03d8ca4815b1aec636868700fe11346338c6925563e142ef8c5b00b631bc62e807b858e226a036c5ed0689014e01480fd18f231cc14a8c76805300a405e807b00a601b4258901f00fe319a03dc26d198a00a4036805304da12c480f807a80a702f40568c6919a209a405d8052815b02f422680ad18d901b605e806d04c60984632406d817e00a435d86fb0d721c04036882b092d01b605f806d0d761ae424b8cb3060e01ac2fe8ada817f1a9435185e50f1a1c0435280291e0e186405e826304b631bc62e8aa3021a02f40148f0718d61aec35c92ab1262319c63085b50c0a310a05ec0bf00521c0478380bd154502fe232812e80db00a435d86a50d461af4149806d006609a445d825b21be110405f83ff18d102fe224845518cd01b6077806d015b09b4662406d81de01b405680bf18da04be22a8cd081df01b405680bb25d202fe0148701017d02ee0148701017602fe78380bda556122205dc26d089a330a056c0290d761c0463f845918f62a8c2468c7d082a113c218804f18b501b604580290e0201b4551805280ff117c03ec45918d9014e35d870119a211642328ccd00a631a2036c45501161aec3808449089a333c63680539b62070c027834c805301f4014830f04c23f64029807f18ca02b442686fb00d902b621d833080fb014c35286a3017e00a4354870300fa082c7d0407d80521bec0f6856d0b2101b603e806c80ff00a4187826d218e01b40248f3280f71164660406d8d761c0c37d86b90e021af41c84029815a3d9c02980290df601b41ed810c80db014c0568029060e0c4c7ec82ff0d4a3f5c380928b00f6327c33f85c309c20ba435d86b90d7a07940368b37176e18040a78c49106e32fc36687730f46400c7c1824d224e324464b90d901a501b635c86bd00da35e203dc029060e1aec35e8269006622ec67c406d80da02ec35c807f00f502ee35c8ac917fa241c5b0407f8d761c0c37d87010d7a0484215837d0d863302036c6b90d7a2be45a686cd17560172014c06d00a630fc2068029062e03bc0568f67025d00a635286a3005101b605680530d761c0c37d86b90e021af405d806d017a073c0ea81d90612325c64884ff02b6465403f40bd85f245fc33783e6817702ec02986a50d461aa437d826104ce41fc2f482bb087645fc93e9031204902ee17c830500a61bec05d85d11fb215f205dc053015a0c1417c80bb197e1aa438186fb0e0202f41ce81890552052c0a78053015a1c0c35483ad0261053e35d86b90d0a2eda0a5c6b9173a0efc5fe41318d761c0c37d86b90e021af42158cc11b62052c0988a3d06f9052e35480ad0d461c0435387b3091a2ba454540bd8d52052a05dc6a9017602f40a5d031021902f635c86a90e062e345b08b8f075a2e2c31c8ccb0a8a)))) (q (q (q (ReplayFast.packedGroup 6 0x44403d80ef0602044404886e9011e218c3f588571dca027403e852d23763c8c0ef854b001a2a84177916d056101f60778301022201f204ec0ef0602044403e80ef00860c040888091011e218c3f588571dca043429691af23763c8c174863503be152c2d7809d0046151414341118122023c42b87cb10b21f240868335017603dc08c8293026204445ac83e503fd04c604788630fd6215c3e58ee5139a222447489d71e4608bc90b852d0586092208cc09101ee0cd404788590f9202ec0c788630fd6215c7728119139a222447489a913ae3c8c1f68825212e06f417682eb0253129c1e541198122023c43187eb10ae1f2c42c87c9021a04440ff8b59156a43d40ad8f388223024404788590f9249bc2b5814881ef02445c18a0909d22fa2079d143004503be0148739221a189408640bba21e0e1c79c8368811f3cfc7084085805237240f9807880e71514011403b8b42188c05992c1008e29345828dd50425008e01d80bb005202140398ba90076066c0114085805200ec4b580230a4614340798733010a0a74848904b164a2dbc5ea8bff13ee2d9c18d8f470242067a039c00d00e600ec0478b25017706b4011408f8176008c07b802480e7044409e8085023200ec047867f009a01cc49f8bd502420b6c8428bfe811f00ec398813d011e03bc098408f828600ec3988111027a04a408c83bf0296048493780d30f9202b403187e30a460b6c1f682ef011d052e01d873117aa2f6c87382ef1ea642140288bd882870214094811902862f6c5eb830316ad050e09e803b00461cc40a1904b0261050e01d87310222048409e811924de034c3e387c9015a018c77287e30a460b6c8d782f30c76023a09ec13d00761cc4094821f023204441c08bdb0a6647e45ab413d805200ec011813d0de21434870413d8252087c08883810be22f5a098c08516dd04be18d83bf0e8d04a608c80bb010a2aa446481110076421455f82e31599046601d81190076067414f808516de00ec0ce829f02221b545ea8fff024214745ff8f4703cd046608c819c822300ec0118111033a0a7c393904b13ed046639380ee822302ec01181110c06009408880bb134e02144fb89cb009a41944fd411193f203de01d80230c4a0a1205ec0df076502ee173803a810b40a401dc029017a02ec08680850076308c2fe80ba807703dc05d803b0bfe2eb201dc0bb007602140108b74810b17fc05d403b817600ec048819c80770d3c05d86230b4202cc011832d001a03dc0c783bf022225245958ad505f60a9c3f2887105da0fbc8d78f2303be06f431a84a707523c543cc83ab0232086401d8085090606c208cc8470f62058c3b44111877e02ec3638023065a00342f98111054e2a7c59391a100ba4b443f1863504320aaa088c0bb00460cb400682ef153e0bec4388683235d03de05d810d005246dc01140efa096008a05dc029017630d405ec62b1b42008a05dc955004617ec612832d0c5e02ec81f80bd085a3d445268252817b02ec01185fb184a40fc19680bd0d66168c2d28252817b17ec8478c24817717ec61285a100460cb456b862f017a255405d85bf0966086407b8baf1e9a03f45bb853301dd03f61d5832b06760e6c8a7828d02fa033207bc023075617ec3398c24817700a42fd8c25085a10bc2d08023065a2b5c05e895501763e4c07e804f001a08ac596818d1f4e2ddc29980f681fb17ec6a58c2481ef1ce45d740ef801a2cb205ec19d0e5602ee01480232122412c61240ad877e1f1c3e48ee50fc63c8c60c83ee8047008c1c2407396de01345ba4023801a287c0118a6d0bfa1484039800d05960e3c2f582190b360a62039c023001a28cc540838f0a421bac42c880700e602ec53185eb1e92086434f84df08564b4453d407394fa008c2fb8a80804701cc0118a7d015a29ec02685f514fd02b603980230be229f2011c0230e622db2039c549001a04b405e811b004602b40ff81e1210a2f1c28b8df11b9e0e0c8b182c116ad008e291807301de02f405d850d01ee0784456802314c640a4523831b05b63ce40ce83610f8d03de05683f881df02b41508ba080e7148c19480ad001a148c09680bd017601cc286838301de1dfc0b6813f14cd03be05d87c9025101ce6e3915f01de339c7e18ef900e61c6a077c06f2162407c8c140bd801a06d2056c0ad017a008453640bf8052363205ed157015902ee08d812114c502b605d80ad14d902ee014868f0bfa0a5a056c96b001a04b4291850d0e6602b405d8809017a298c5ab89df059604fc1c583a5129e36d205eca67070a048425c926f0f9e0f044058bf2817725ac2918328815b003450f408f97fe013460140438bfa010c42e407d801a2c02021c0430bfa02445a34069801a2ce2021c34f021a1ba4021862100d20ba403e808f04820c7431a846d04320daa047c31b05d20efc197835680fb04342fe807d001a010c03482e916621cd41c440698d8e017431a81a6808717f4006807d077e043436380692292017429687e30fca1f843e4885b0fae3b9476f80ad0c7a023c15f81c70085023e51a854706862c92021c3bf0d8e0c6c47d8f39242e0afc3a781fd03f6057c02180f7011d02b62fe800d00d214b43f2885b1dbe1f5c3f187c90fc21b1c02e8635229201f41df810d0dd22a1c4b08c3b056245ec18d8ac311f6046490b82bf15ba) (ReplayFast.packedGroup 6 0x1514011809d0077044437f803a813b168402692d1015d01ee048807b000e01342ff8bfa80f7001c03d880903fd01ee003804d013a01ea057c56b029901ee010801100f608643d880ae813b001c026809d004202be2ff8b5e813b143400882fb077e1f9443883ef1e46077c2a5858c800f004404885fd015e2b045f4891d01de2e540108b59021a010c18d83bf031e027479f850d016e2f9417791a10be6452400387e4816f31c40cd40af80fa17f4057851f132502be00885fd001a443c89a854900422922008c00d0bfa02bc0088a84810f08cc04340118042043431185a101660044057800d143e3d6425081b90c6a0ef403d874d0456152c10b4011815e024400840af801a024c2ff810481271cd40a440858762076202ec53d0045004e31283ab1b0e3d3495e80fc802300345b5400f8226008a003c6c710b63cfc3eb8315077e04343018f1d06b2071c271800f07de1f8c3f087e90f6e3b940fc84a70022147c0af8165026e3ce40038013040214a4262881d0aad001e25382d1064e091c3d287a90f5a3dcc3ac879d103e209c14085570c963f942a385290bf21a0441780e50b3a001c04982231db1004625382d109c6071c05b400f90b63cfc36383bf0fae0d6427181c70e9e3c74086860302c6021402e80df058602bc0088551001e24643d287a91e1605142fe80ff0eda20ba007c16309c6071c0078203028a270441787750a921cfa042c85b1e7e1b1c1df87d706b2058c27181c71e3a043430182d1094e021429687e1016f02dc2ab881d0eee1e9c97f40b7894e0b4427181c70a5220bc1008fed0bf20044123859d0f5902be1d985470795021625382d101be01fc7f2407592d61c140f98085021201d2001c347061a15cc00180371891000e60680af176e1b2c00183b9077e39745c04003875606144b380b70a963a4c82886b5073a0b7c066847b208e000a066ce9508d23a4c13d8185001a310c39d912b188902de4b383ab030a02bc5db800d166e1c4443788770f9220ec3f583ef03be06bc08a8f3906722e0434e83191cba0e8413d80b7067611ec6b1860d188502de1d581851e5502be1d8873903b200340d481f3076224e41a340a587423cac11e4087804201ea03ccea71d4614c471f40758e62164429180290e62021c67c889f001a1bb494f8fdd095e10748dc812b00ea03e4814820700f220a409280a504de0efc1c58750814b07741cb8fd4810f3e5401881ac80f30c941d58fc92372413c0d74075841e0cdc23284591a1900a617380370daa1cc403a80b700f202943be8029010e1232014c0a500ea00a401b86d50e6219b420540a580f201d4698852305ce00dc39880a5092212247b68e18814b1b54043c7050cd501e603a8d31005216140068079010e1c14084889f1852418a043c0791a62148c24484911e0e012444f40799a6200a42c2800d00f101d66988fd9005216142b78571006e00340668075010e01e603c828481331fbc74685a102a1021e04c848b1b263d348dc86251e0901d678f8d31001a02940968fd9005215c42b780cd0b0a148c17380370daa1cc48fc82a31dfa01d43128135009209b4135808703860a4410d40879e3e003436a80371a62148c014856f0b0a0294151873123f23bf47ec8571019a01d4312813504ca012409680af1e0e470c8d681930bd2021a09ac12d026a04e409540758b0a01d409a8e19091104d60968e71026901d602480751c1e1242052cd310052161429180370e6218bc0528e711e3e47e477e8159009209ac6a584d282b300340968135802e0e12052c62f1a6200a41738fb321fa3db4831889e80530b9c3988edd202e00a40528fd90c5e47ac7d9859104161962052c0291a62148c39885911f860134006904b0c5e10b409685d30a06074c050c379006717d42ee40298daa0a8c78f8d21202e3b7436a8d391a62148c1738037001a1cc401986c31fb2164419e8b7b1f86028412e8d7d0052070c0e98719250625c4148899d204205e2050c13504e60adc0f340339a623b7436a8d390a46003439880330b2207c41d58351046225c40248c57113d00ce6988edd0a460b9c36a800d0e6208dc7b6889f02b2434c2ef801f0066028405242379a62148c7118f1f0daa34e4398889f1f0e1642118c17723f6122a117c04907561bda10dc1790769084e68185311a7d016e02d8db10c660d32095d2d7025633c20d6cfdd113d033e0e289a8811f028c1448493109e08dc1b9823105f23d44067402d93aa00b4398800d15fe023c5d181ff0702087c52b81891565023e52b81ad005b295c0478ba6805300a4016420b805209da087c029021d081e014825083fb00a432441ed805237220f3c02906910796014909083b300a442a41d7805243820eac029110d07460148762838300a41fa41b58052198a0cfc02908fd067601485da833700a427d419580523f020c6c029220506260148eee82fb00a43ca4173805236820a8c0290ecd053e0148e98829700a48604149805249ea0a1c029216d04f60148706826300a435b41198da61f4a088c0290b424b047df81c10726081c6ea905e80f7166c2fe807a813b0c6c1df885910ae218c3e48ee50f961fac0f791af1e460afc29683ef0c8619147a581c705da0f2a047c1ff00fb01f40864073a28601ca03ec56b00e501ee04880ef0602044403480ef0602)) (q (ReplayFast.packedGroup 6 0x30c7588def1f7a256427c8f9d019246e421e40f7801a03dc08081751bde012c92b80e7825a040c1d580e68203000c080852300061e249294101801a03dc7278eb102c605a47108def0202495a07bc0030f12000c07687311d86458c86380770a2238846f7801f1d4a057c75884491d5204e4220408b80ea000c0208029001a2c640878b6301ee07fc4f585170f81010603a8003021e03dc0ff8041009a01c404589c913c2038410f846d026e23ea045c075009a043c07b84e103fe2b0c08d8b59011617c45ad408b8006095c5ae808b18822a9a045c04d01162d62038c075001a1b2c0ff8aed01f20efc09f81e10a2e020487a85530aaa1f943f087810fae204c772817106b20d5421a8070808301d400680f70d9607fc087810d00822bb407c83bf027e078428b808121ea34d42a985550fca1f843c087d71dca05c41ac835500e346bc038832105a20c9a020c0750006043c006810d03fe1cc407b84e10222272409489e30dae1bcc095804120ca278402889e48257000c4d181b7038a2782094c07500061cc40ff85b105de02fc4d1411180ea043c006810d01ee07fc0f08ac30a2e046c08881290bea2d6a094c003001a04b401484e10252000c03a81ff0bf62d640db8051154e2d7417786391b8a29646e8412980ea000c39886d71e6a13848af8585006217ec66d8b588063407c783843d003e107477c803100b9044603a8003001a04b439884e11b8e37c48b1915f0b0a36d46f984e71bda04e4221410d80ea07fc0868b14821f40a400140f78006151c39880f723f201d4001802917a607fc5aa89dd15860d7a07bc0030a461cc407b858a821b279c5618b5e820b0e0c001407580ea000a07ac07d18664602021c02f0e6e09e2018cf07087a004c018804281ab1ac40a7401381aa03d4082845f0026341a082cec50a62391a07ac46508b2084a06ac0d508ca11646a240d59aaa117c76440cd80fa45f2062c0ef229d02be6198e9b08b63a7a04ec0031e6a1b5c1b7409189721b2c400408f82521232043c54b002101e603c845b081101f622a844d1a5d01ae0828020809f03bc01040438396360a01bccf108ce380a01accf108aa37fa00cce211d6205940b18d2f1ef2393a009cd510a623552001c037002600d42a2800280271bf402786250085000e057804f0756023c043800d013a05cc03e81ed03fe0064001821f0a660244195806b07720e6c13d8ed9045a1ee434e87f5004a4994009406b809e023c001821f05de0fb43f1882d0f92009406280128033033403581ed03fe05cc03e800d013a02bc043804f011e00642cf9173043208ac2998091065607f432740cd82e617d403e403581de00d2052c54501dd00d60578035003307b400c40358756043405280f501aa043c35a80cd073a0e8401a82df16e1043e0948132814b013c1d580a50d621acc355814a814b04341d5810f01ae04cc35a80a50739043e08683ab027a013c088802112fe161c2af812b0742043c7a8412b87563cac087908d21c90446086804f07561ad41d08f1b14be0a2c10a9047000606c424185be821b043409540e5a2c2008206ac0e3022204ca027c3ab01ca013a057c3ab0329013e02780ef0a8a075419680030bf601f2027c179035200640ea832d00060eac31980a31e5600340d980d5237212442468f2f1d1a359403680af167612a4027417983d64652095c12b01ad05660ac8eae81af03bc01140d581aa151403e40d58312028c1db80ef036646542c3802106ce459a05bc10b0041021606b80d51bcd01d61c5800d010a3dc417b8075038102164b5852324ce0e2c0068085025a02860508deb186637b42268dee814311646f74085a13a021400680b724ce0282040c0811e6102ee05d805c810b07b40bc8739035202140214179801a01d20bace2102b6393a0acceb30a6239020a8c81310e105360068b02828b149439881398a4a100c37941378c6a47ca09ac52709a1008e2a080228267150c011412b88e2008a094c4790045044e29a8022822311f4011410f88ea008a086c563004504162b3802281fb14dc01140f78ac2008a077c1850045038e2668022819b133c01140bb898e008a057cd150c3d023601f808c81530fec15c409585d2038a044c18117d101b61d580cc802b018400a404f886e01b201dc3bf0fc6093c1f740378176022405780370bf6000a01bc0bb006e013431780af009e167c8b98095211e011c52680b301de3e3401d819d042e159c2b1929723da4b74357840f031602a41d18fcf178902be03e8549015d02562cf862f036e423c8b98047149a03bc7838aa31fba02543be40ef8ac2131c09986e3021e14f2045c21f144e47a421387cd252a1eec0458c05054903ae0cf8f990c56109401b872902ea402419e83f705b203ac22940e58c660652066c3330a15001e0c180228007001c001406b800e01aa05dc00714d902de0038a3c815f001c54b409d800e2c5a048c00716c1023e0038ac8810f001c5fe407d800e2fe2021c007004a412c00140218a7e008a008c4d90045001e00380870bfa004403e8992802300442fe8043004203da021c011001a17f4021851f1e7e21643e4807d004202ea03ec07d0087010c0038c41000e17f449180ef0122023c086404381de17f4021802116b101ee06f82c70251001e0868091000e188c2d080b300f6) (ReplayFast.packedGroup 6 0x3d2015cea10a2234aa00ec02f00560074766828f0c35058e07280fd0205033e072922680eb01d411f4003819e000a0a6c075029900a6014800282c30a14001415f80ea403a04bc075012d05762e9800282b306440014153838a000a070c0e10005053e03a88e8829701d4206414580ea263a09ecf41000504de03a8750825701d48af41298e86000a08fc0750cad046e03a8f24822f01d494b41138de2000a088c6f90005042e291800282073cd400140fd8e62000a07bc6ed0005039e36c800281cb1b5c00140e380ea290206dc075176500b603a802c81a301d40ff40cd80ea2442065c0751459030e03a8bb4817301d41f340b780ea07da052c07513ad027603a8988811b01d44ec408580ea2c0a03ec075160d01de03a8b0080db01d45df406780ea2baa02fc07516a10166379800280a301d455b403f80ea2ae201bc075122900d63778002800b000c8428035003209946ed826b1bae07ec0288de705860124002808505363c4c703803712360ff42e189411bfd00de01f829b0f4a1e9c3ce87c3044217ec7b74035800601d401480511bce00641c18cf100be036c01b803508be37f461984131ce2407c2e190d31c0a263c7038df70d060722028c01904da00dc0018075003242141368cf100a200d422f8f071bfa104c80f88eb019602e466f4051806a000c678801900b2379c06d86ed08be3c1c6fe8e01186610cc0db85df00a209741068e071bae3784341827e80b3006402c859f0c5e1f6a02cc01904da000c678803508be37f48428c32808b000c13583ce8083000c1308267008900860c78040803f022c532401b8116290a008c08b1315001e0068003210a000c00c8383000e03e402e851d0e6200441d5817b003638c492c858b03e20084701815d1aa601dc288801f1fba1b12010d0c70139006e001806d00320e0c0038011075605ec46b805d077203e400d8109041e46e49278b13014a157a00dc00300320e0c008806d000e0eac0bd815300ba0ee407c85850036019c010854f00f9008608b811f0b0a0064719815d1aaa3f0c95d82651d9239cc74584290489006e2c283ab11ae46e40d0924f16260e7400d80590d6a1acc32d802115e2153c2158ec880cf3814033854f1e0e035a008c00300ea01b400c838302a62bac00380f9025a0044515812500e207846e6858522be00c4033406d800601d400c806d01f2001c1df838300ba01ac016813f0a3a0ee4038808d0a9616142a48e0d145a0eac0848cff08be059c402408d80ea04fc719854f0a9228b41d5807d81de0392038c0030e6213d48b1859080db01d4001801901f2001c1df838300ba01ac016813f0a3a1cc41ba8e3080d74214001405d80ea07fc1df8aec802301d407c812d00961474701811d024a0efc11f400780064214001801901f20e0c38480110a3a01ac03e854500da02a471380b7000e023402e85851caa05840ad8d3b24ae37da02ec0030e62164402e80711e0e3ada046c0030e621ad407e808c816f000c3848019070601ac07c80110a3a01f42a2806d0152389c0c787311c8a06fc3c787f7016e1ad4061808d8b2207c404640c381c6044c7ee8eb908223ada05bc0030e1200641c1806b01f2004428e807d0a8a01b40548e270dda497c01081330a9616142348f070e22395475b886f02c2056c2248807107634ec6fb8eb509be09b408486152372026434d89e90afe0b22054c00307062ba427a80b680db000c03a873100da0eac0778591004207ac1e9406b8006006407c80110a3a0e0c096806b1d76380c1b180c31c6101ae0018075003204b400880f907061c2403583631e4a263c807820f04da0124135826500ee144400f843d0152030c6fe84491bfd030e07c811d1ad60492054cdbb1c3636047098e171c5604740fd842b044901ae0018019025a03e4008851d070637dc08e8125146204fc713808115d2055c085854f00d5023600180711d6e0064376818f036a12c475e808d1a76057422f8df71d6a1b0c0d588fe811b006413680490d263a5c6d7808d1cd101c622484551d6a3f0c69d406d80ea0eac4c78f2503ba161411e807100da0e5c923407d800600641c187310e123aec2c58d7b0af201c603a898f07560b52025c08b145d00460018075003203e41c18aed161604fc47087310e1201c428b8a2f0102152c2a7859100223da40f88e27131e05dc0548e351c3642bc3418b1480670a0c001401980323ac401984511d5100ce0018033009634bc76181f4809700642338eb08067000c77d801980ea000c00c800d009637bc019807d22be3b0c02b844304123aa203ec07d00063a94224845f1d5234bc0249187218a388a03ec033009637bc7e18d2f007201f205dc48702f901f67e18d2f031e00642c280d11b56120c0d181108067000c006873100ae00cc2c890631d5208bc03e405780063b0c0a2403380063b0c398804b1bde003402b8379027200ca02bc0031d86012c6f78019001a0644104916d20c63aa2025c003001a46e402586d72595012e025800d20c640b402b84410172431c697845f01763a9421c815880af46e421f404b9d52003403e844900963a940738e8c803303dc697810d00323c1c06640198186393c08180f706a600642c2805702230564011410d9d86000a081c0031d86030c727916302031e2400140c3801a03dc697816b02ce))) (q (q (ReplayFast.packedGroup 6 0x4068851300150006000851d0002143479c87c90fc61f1c3e5831b0052007407e806b004e040c00a80e50d5e3cdc08c8bf1077203142e292d2803b2ad41df823a8003000479c87cf0e921f1c3e5831b066a00a40358015027e3cdc55a850502da0ee453781df0756007425e80ef07e6031200ecf390f9e1d2409f816d03c60c6c3e387cb1e6e0eec0a081190da6203c3e882010d42396427684a30b9e0c9a00acf390f921f8c3e387cb1dca2f4c5e78917156a034c3668f23235e0efc1789093002a04ec2a8852905a2080419340019e721f3c40587c70f960c6c014854501fa01ac00084df0d2e12e43a780150e96079401f40159e721f243f187c70f963b9455a80d31e4646bc1df813b094e0b441f680bd07dd00060358f390f8e3b943e8831b0052109c26a8015006a10ac00e805101a61b348d782410d4218d400085950bca05fa028c06b01fa00a43a5803fa096303a00ec7cf0e921f1c407813f0da6112c276401581fa3ce43e787490f8e203c056810301ca1aac35f8015027e13b422a816e802b01ac0bf908f0a0e303a004c63514f20004087863b16be0004087863b0c7e2e242e18549010603f40e84001801a0024000863b0c6a29e403e400980d6000400680f9077e18ec5d58b21027e145c21a80fd0102204c2a587e516c900062f88009000218d431d80c30c7e069c06d400b80d600b2004c0010c7618fc026806d0c6a188c00487c7003a1f2c2d08f15019a0c6c8d380b3011a002c01680e70319002e2e4811880133e4c8f740018c7e18ec2e187090002002418d87c7062a1f2c0288f1c801301348f782191a962834937891e8003000418d86430c76191436486350012018c2e68243007e2ad40288315105e47bc79c821d0016452402984e5038e03fc00a84c3020d014e8a4854b096e2b0c9378a650a52013a005c0010c6a1b24322863b0c860024028831523de087403185cd048600fc55a831b105e03fc25b8f3905d20bb40058d8f0a96071c27285290682013c56190af150d002e0dd8f4b0162002a028c6c90c8a190c00080630b9a090c01f8ab5077e1f9443883ef07da3c8c17681bd0636014479c87c71002139429483b280a3056c0cc83ca807f0efc18d87d504221f5c3e4875510ee1f948f78f3901f63c8c1f783ed043a06f417683a9075e207c25f84c30aad00261df831b1e3a1f543eb87c90fca0fb417490af140a49bc5f240018c7e18ec31a80010012030c09480508013013403686f5007d000618d863b0c8a1b241df805300c2000400480a70e9e211c3eb82210fca1e7c17a83ec80a718ec1df831b0c86191436480530b923c72029c2110fae21dc3f2871107de014c1f64045863621bc43888770f921f5c3f5833921fe2ad200cc045003101060208018808f02a400c4039812e006201ac0f7003100c61368018802709ac00c40058032011c0b1803501ca00340828013025600a40858585025a00c406780571f8636c400285a703b218942f185e90c6a090401c808f091a105409a81310632074c092802306ae20a202ac44d08ca33b201cc03900aa0abc1564005803204140b18013023e00a403c80e5008e015c7ec8db11f8604ac08585850062033c038803500b2114c8f6800500aa22da002c00d000a016c90d4059803203940b18013008e04ac0858585006200a408f826101e2179c2f480b71dae1ac42d481e90155001600c8029020a00342298679017e0194096829100b2008c1d38005231a217c232820480f3073c05c4059825a365c4ce8dfb1bf237940028db7094e1a0416381c7012a0c2a02bc01901ca058c009812b0216161401880cf023e227c1328f8701da17a46a78e890b4e0d92009c05922ce006402c81eb02c6042c0728029020a0eac0098f07113e045c13285e70bd2353c06a4013875601640b1858501ae01e402b8ef9002501e602c81a30915016600c8163006a0744023800d0d8601e402c816080f300640d28047033e058c01a81430216161400c803501ae0064082854503ca03445f28089050e2f245f189e104722d6202cc7051c85015e7b58012808f00640b180350216010e317803d808e057201cc0e901761df2017c0fd017d00ae0979261108e11b447d81bd00c201ea00cc1010031009e0458a6e8033009c0ac804d0032003409e80e724a6055c0aa8043018e0c1c33a40278222042c07e801902ae03240aa805901ca031c91580b5004e19d40c3814a804f0434929801880432d6c0908af28033015c015810d005200640fa8443028a02bc6934019801a00640178029105200ac0868027007a01e407c82091a563a7401c811b02be39342c18123004101e60068019025a00a40a383230236057a01ec027005e00ac00c810d0052003470f8e1d0412046c0af8146804f003400c802f0bba00ac03c80270b960064014803d1c3d01e6024800d1db6097c13180dd0566267201ec0491d3a36a408d803d02be39340ad827c805f003400c812d021a0282015c00d003204b408680290142008e4148125077e04dc03a819701a10066015802f00ae0444015801900462562037c0fd0311008e07e84448033044400c85850056043403781a312b23c1c03c802280df00ac0868e2312b100ae086805703ea012400683ab0dee07c400c84590055015e02b8110805701bc226802a805f044408680fd0272) (ReplayFast.packedGroup 6 0x1ac5e440038006004418d800101d6001c0878a09014a053c004846d207646bc1ab821905d221bc43b82410f921fac1398f3907de012408a910f03be44fa005c011000e000c00580d1001e0222005c0030022000407580070026002c0358c0e8017000c0088013001e002a009c6d1063612e409f843522821eaa008c10f000e17c45ac80010e6a15240a48a48801f00247c54003801e04b4017806b01f2043c00080eb0e6a000c53c8a8f08a6026c31a807100623c1c00b81d303be20a49528124801f024c0004003800203e4068851d000e01dc0eb8002800f013400040038a92032a000c0010052000c00389eb01fa1524825899a800f003c07e80070006000400680f90026043c00a82190022188c00c89c90a9205844c340198a6630740154011803200ac0c78010803327242a4904b130d005608780010006001c00780131a9600543058011802215244c190651329005607e904a8027000c07e83cc801f00044f3806b13e612e40148a130d96224c00680f9000e000c08789cf06360b6c091802b007608641668754800f000406880030a9203f4825809c8007001c014800101fa003c00181e51411003e07e81e50149000e000800d01f2001c007800301fa0794000810f1399000e07e83bf005e000c75f81d113524194501400f800e00a4000800d01f2284c007810f139d003e502808d13ce063c1df800f022a004c1db896f0146077c00281b307de282c07782290fc1004e502808d135a087c015400f877e3ce406987c70f923b943e587e3235e3c8c55a83ed07de002425382c7038e037c1e4807f11b2192a003c001000e152400840078002003407c8029013a266c4cb8991021e261c1df8ebf02a50006006810f000e00040908029022a003c5fd882900d6005407e8013003217ec044401981ca040c00280d1036e167c00c8041159600e4060401380020484014811517e21f5c1088b63063603f43f28bd301a2058400984bd0d9e412c044401381e640dc00940158002001c0908029001e2fec00d80e50029006e0008029001e20a4003812116c601ac5e983ab063604545fd8119048200740bd80fd0036081c0848016803b1abc35985fb0bea02242e08bf08037001400ac5f517e1004e1d580c501de1ad40d984850265003e003800102420344007801316be00544b6806b179d005600080070242034402291af00122fb400281ef102e0de408a87d70fca0fbc0b4806b179e0f840794013801e001c000812101a2004c0ad801b008a46bc55a87d70fca4762009c001000e0484068800f00d603f41f78d350fca1f843eb8ee5002600143ec87111e7a1b2c5aa401382420344010896d02fd003e0038001024203441df801a800f004c014800101fa001c087802303ca412c57840078052003c5a5802700520d3c00980010046001c08a8014801f00a4009834f0002008c0038115001e0efc2fa814d002b00140394013802600a4000811500d6007400a802d027e00941bc8b4b0102153c079402580d6007400a8029000200944598829022a03ca012c013005a04fc035801d002a0d3c00081150102153c01285f501e6012c2ee811d00ea00cc2fd910e8067045400c81b700821824177899c805b01ac00e801500260d3c000811516422c2c2fa802d0a8a0092016c17f005a17ec58d8019036e010430482ef1539007628e8517161500560358013000a00a400a801d004f17d45a0401d8052004c0358005002a03f4000801d0d3207442bf401d800a077c2fa92a5029900565a58b3d1642002421a813f02a242f2009c029000201ac009810f15322bdc57d8067024a2bb417785450039004e00080fd0312043c0924001805e0002007c1cd077e01f2003c05d1631000600780070002003458a8b3501fa15240f28a3a801f001c006810f000200a42fd806900ee2bc455086cd077e4194177910b05ba16c431a8b3100d618940194007801a000401480fd000e2c642a4904b147d001e000800f021e005403580fd000e004c16e80370a3a009a009cb330c46352c01e80130a060dbc02a803523720262013c037007e1524013403f877e15242a2906511822a7450b840f027e021c04040078002001a01bcaed20ca2a6a013d04b14550056000800f01fa01ac2fa80430109003e00080fd001a2c542a4904b14750006087800f000201ac01680d10a2600542a480e3075603f40ec88ff013e017a00ac0d10a9201bc071400f805e009c0358001002a043c007851319ad003e19a812d1432152452288a50a8a12e401280371492003c2074037843e10ac11a402581fa011c1ba4015821e005401b803f05de009c2a2802f00d6000419a801d81fa0eac07781d1004a412c5be8b670c72442c1dc801d018900fe01780fd0002043c0e8802520962aaa01bc0270002043c01b806f0cb900de2a48a4f01fa0744012904b16fd009e000810f0035007635a86af0666013c0818585248d006e00d80fd02c218bc0f28b58802b00a400080fd021e294c0f2904b17050006014831b0002034400a803700d600b409f86d30972144c8a0877f0faa20440b6816f1e6e046427584ed037a036416784a310460cfa00ac00101a200543e3926e802b1b3400080d106361f2c407801500d600b4048813f1e6e046425c914109d60f1c1e2820109da1dfc2a985cf02da05bc06c8326802b)) (q (ReplayFast.packedGroup 2 0x1c00080930002000c00580111506044c002916d00d6114c0048031221e003a008c00b0a92007a005c001001603f4315800300d6114c41580310bba003e09681d280170014089812700d6114c8b68031025a002444f8db103b6005c070829304e2105411340099ce214ba001c5f1000e000c005851d0a2e) (ReplayFast.packedGroup 0 0x1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28947 : (runProg 6 (evenMask 217) (s28947,get4 s28947 0) p28947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h52 h64 h76 h84 h93 h102 h104 h106 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u100 := (R u36 Z1818 36)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28947 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3699,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z825 1),(R Z4889 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1649,Z5791,Z1649,Z1649⟩,⟨(R u52 (R Z2688 u20 20) 52),(R Z7158 u104 104),(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4010 u76 76) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1049 u29 29),Z5034,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u102 Z1956 102),Z6114,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u52 Z2884 52),(R (R Z7592 u28 28) u104 104),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u65 Z415 65),Z4359,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1217,Z5346,Z1217,Z1217⟩,⟨Z2233,(R Z6769 u28 28),Z2233,Z2233⟩,(R u126 Z3204 126)⟩,⟨⟨(R u93 Z631 93),Z4731,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1427,Z5497,Z1427,Z1427⟩,⟨Z2453,(R Z6912 u104 104),Z2453,Z2453⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z887 u20 20),Z4929,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1703 65),Z5824,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2800 126),(R (R Z7252 u28 28) u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u102 Z292 102),Z4059,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5202,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z6370,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7741 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z456,(R Z4567 u106 106),Z456,Z456⟩,⟨(R u57 Z1250 57),Z5387,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u36 Z2262 36),Z6818,(R u36 Z2262 36),(R u36 Z2262 36)⟩,(R Z3259 u125 125)⟩,⟨⟨Z679,(R Z4771 u76 76),Z679,Z679⟩,⟨(R (R u93 Z1498 93) u125 125),Z5617,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u121 Z2538 121),Z6976,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3809,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,Z4953,Z917,Z917⟩,⟨(R Z1815 u100 100),Z5857,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2840,(R (R Z7357 u28 28) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z327 71),Z4192,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z5271 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2099 57),(R Z6538 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3019 57),Z7799,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z512,Z4626,Z512,Z512⟩,⟨Z1322,Z5411,Z1322,Z1322⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6858 u104 104),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3325⟩,⟨⟨(R u7 Z719 7),(R Z4795 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1562,Z5648,Z1562,Z1562⟩,⟨(R Z2612 u116 116),Z7061,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3863,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5012 u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z5982,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨Z2859,(R Z7502 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z343 7),(R Z4276 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z5302,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2189,(R Z6726 u104 104),Z2189,Z2189⟩,(R u121 Z3057 121)⟩,⟨⟨Z551,Z4681,Z551,Z551⟩,⟨Z1372,(R Z5471 u106 106),Z1372,Z1372⟩,⟨(R u112 Z2428 112),Z6888,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3382⟩,⟨⟨Z770,(R (R Z4862 u76 76) u106 106),Z770,Z770⟩,⟨(R u93 Z1595 93),(R Z5774 u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2659,(R Z7113 u104 104),Z2659,Z2659⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3712,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z845 65),(R Z4893 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1656,Z5802,Z1656,Z1656⟩,⟨(R (R Z2741 u54 54) u61 61),Z7191,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4025 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1058 93),Z5045,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z6138,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨Z2908,(R Z7613 u104 104),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z424 65),(R Z4431 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,Z5350,Z1222,Z1222⟩,⟨Z2239,Z6782,Z2239,Z2239⟩,Z3211⟩,⟨⟨(R u93 Z641 93),(R Z4738 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1435 84),Z5503,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u112 Z2499 112),Z6926,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3774,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z892 84),Z4935,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1714 36),Z5829,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u126 Z2809 126),Z7265,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4082 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1105,Z5214,Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z6398,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),(R (R Z7749 u28 28) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z483,(R Z4574 u106 106),Z483,Z483⟩,⟨(R u121 Z1271 121),Z5393,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2296 46),(R Z6840 u28 28),(R u46 Z2296 46),(R u46 Z2296 46)⟩,(R u126 Z3292 126)⟩,⟨⟨Z689,(R Z4778 u76 76),Z689,Z689⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5626,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u121 Z2547 121),(R Z6994 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u20 20),Z4960,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5862,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨Z2847,(R Z7378 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u71 Z331 71),Z4221,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R Z5275 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),(R Z6558 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3029 57),(R Z7809 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z531,Z4637,Z531,Z531⟩,⟨Z1337,Z5415,Z1337,Z1337⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6864 u104 104),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3337⟩,⟨⟨(R u7 Z725 7),(R (R Z4803 u76 76) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1579 u29 29),(R Z5755 u106 106),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u52 Z2620 52),Z7074,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5017 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1871,Z6002,Z1871,Z1871⟩,⟨Z2864,(R Z7534 u104 104),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z362 71),Z4291,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z5312,Z1182,Z1182⟩,⟨Z2210,Z6739,Z2210,Z2210⟩,Z3071⟩,⟨⟨Z559,Z4691,Z559,Z559⟩,⟨Z1379,Z5476,Z1379,Z1379⟩,⟨(R u112 Z2432 112),Z6892,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3388⟩,⟨⟨Z787,(R (R Z4866 u76 76) u106 106),Z787,Z787⟩,⟨Z1606,(R Z5778 u106 106),Z1606,Z1606⟩,⟨(R Z2663 u116 116),(R Z7128 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R Z4901 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1672 1),Z5808,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2755,Z7204,Z2755,Z2755⟩⟩,⟨⟨(R Z270 u38 38),(R Z4035 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1072,Z5049,Z1072,Z1072⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z6194 u28 28),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R Z2928 u104 104),Z7636,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u65 Z431 65),Z4460,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1226 84),(R Z5377 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2245,(R Z6788 u104 104),Z2245,Z2245⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z653,(R Z4745 u76 76),Z653,Z653⟩,⟨(R u93 Z1476 93),(R Z5608 u106 106),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u112 (R (R Z2504 u104 104) u110 110) 112),Z6939,(R u112 (R (R Z2504 u104 104) u110 110) 112),(R u112 (R (R Z2504 u104 104) u110 110) 112)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),Z4943,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5833,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u126 Z2816 126),(R Z7283 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4097,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1114,(R Z5237 u106 106),Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R Z6430 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R (R Z7759 u28 28) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4580 u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5403,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2310,(R Z6844 u28 28),Z2310,Z2310⟩,(R u126 (R u112 Z3302 112) 126)⟩,⟨⟨(R Z702 u110 110),(R Z4783 u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1542 126),Z5638,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2556,(R Z7017 u104 104),Z2556,Z2556⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z948 84),Z4964,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5867,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨Z2851,(R Z7449 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z335 7),Z4243,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z5284,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2131 u106 106),(R Z6634 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3033 57),(R Z7824 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4642,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1355,Z5437,Z1355,Z1355⟩,⟨Z2415,(R Z6869 u104 104),Z2415,Z2415⟩,Z3352⟩,⟨⟨(R u71 Z740 71),(R Z4811 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1583 93),(R Z5759 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2632,Z7081,Z2632,Z2632⟩,Z3570⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3883,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5021,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1899 102),Z6030,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2869,Z7549,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z368 71),Z4300,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1202,Z5321,Z1202,Z1202⟩,⟨Z2219,(R Z6743 u104 104),Z2219,Z2219⟩,(R Z3118 u116 116)⟩,⟨⟨(R Z571 u28 28),Z4702,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1390,Z5483,Z1390,Z1390⟩,⟨(R u112 Z2437 112),(R Z6896 u104 104),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3415⟩,⟨⟨(R u112 Z799 112),(R Z4871 u76 76),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5782 u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u52 (R u36 Z2669 36) 52),(R Z7133 u28 28),(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,Z4922,Z864,Z864⟩,⟨(R u65 Z1695 65),Z5812,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2766 u125 125),Z7227,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4046 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1082,Z5193,Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z6350,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),(R Z7713 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z446,(R Z4554 u106 106),Z446,Z446⟩,⟨Z1235,(R Z5381 u106 106),Z1235,Z1235⟩,⟨Z2252,(R Z6808 u28 28),Z2252,Z2252⟩,Z3255⟩,⟨⟨(R u46 Z665 46),(R Z4749 u76 76),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u93 Z1487 93),(R Z5613 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u57 Z2512 57),Z6958,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3801,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z906 84),Z4948,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1805,Z5837,Z1805,Z1805⟩,⟨Z2827,Z7300,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z322 71),Z4103,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1126,Z5244,Z1126,Z1126⟩,⟨(R u57 Z2086 57),Z6502,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7782 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z497,Z4603,Z497,Z497⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5407,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2336,Z6849,Z2336,Z2336⟩,(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨(R u7 Z707 7),(R Z4790 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,Z5642,Z1553,Z1553⟩,⟨(R Z2607 u116 116),Z7046,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,Z4983,Z969,Z969⟩,⟨(R u52 (R u36 Z1830 36) 52),Z5872,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2855,(R Z7463 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z339 7),Z4262,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),Z5291,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z2147 46),Z6717,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u121 Z3047 121)⟩,⟨⟨Z545,Z4648,Z545,Z545⟩,⟨(R Z1364 u28 28),(R Z5467 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2424 u48 48),Z6884,(R Z2424 u48 48),(R Z2424 u48 48)⟩,Z3373⟩,⟨⟨(R u71 Z748 71),(R Z4835 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1590 93),(R Z5764 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2655,(R Z7097 u28 28),Z2655,Z2655⟩,Z3579⟩⟩,⟨⟨⟨Z194,(R Z3895 u76 76),Z194,Z194⟩,⟨(R (R u84 Z1022 84) u116 116),Z5028,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u102 Z1905 102),Z6058,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2875,(R Z7588 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z392 1),Z4319,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1209 84),Z5325,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2224,(R Z6754 u28 28),Z2224,Z2224⟩,(R Z3123 u116 116)⟩,⟨⟨(R Z625 u29 29),Z4715,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1421,Z5487,Z1421,Z1421⟩,⟨Z2441,Z6901,Z2441,Z2441⟩,Z3427⟩,⟨⟨Z811,(R Z4879 u76 76),Z811,Z811⟩,⟨Z1638,(R Z5786 u106 106),Z1638,Z1638⟩,⟨(R u52 Z2677 52),Z7142,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3701,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z827 1),(R Z4890 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1653,Z5793,Z1653,Z1653⟩,⟨Z2719,(R Z7163 u104 104),Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4011 u76 76) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1051 93),Z5042,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u102 Z1957 102),Z6118,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u52 Z2885 52),(R Z7593 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u65 Z418 65),Z4363,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1219 84),Z5347,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2234,Z6771,Z2234,Z2234⟩,(R u126 Z3206 126)⟩,⟨⟨Z632,(R Z4734 u76 76),Z632,Z632⟩,⟨(R u84 Z1429 84),Z5498,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u112 Z2486 112),Z6920,(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3757,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z888 u20 20),Z4931,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1704 65),Z5825,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2803 126),(R Z7253 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u102 Z293 102),Z4063,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5204,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6374,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),(R Z7742 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z459,(R Z4568 u106 106),Z459,Z459⟩,⟨(R u121 Z1265 121),Z5388,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u112 Z2274 112),Z6822,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3260 u125 125)⟩,⟨⟨Z680,(R (R Z4774 u76 76) u106 106),Z680,Z680⟩,⟨(R (R u93 Z1499 93) u125 125),Z5619,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 Z2541 121),(R Z6982 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,(R Z4956 u106 106),Z932,Z932⟩,⟨(R Z1816 u100 100),Z5858,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2842,(R Z7358 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z328 71),Z4203,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R Z5272 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2100 57),(R Z6542 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3020 57),Z7800,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z514,Z4627,Z514,Z514⟩,⟨Z1326,Z5412,Z1326,Z1326⟩,⟨(R (R Z2346 u110 110) u125 125),Z6859,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3326⟩,⟨⟨(R u7 Z720 7),(R Z4796 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1563,Z5650,Z1563,Z1563⟩,⟨Z2613,(R Z7063 u104 104),Z2613,Z2613⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3864,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5013 u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u36 Z1836 36),Z5986,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2860,Z7503,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z344 7),Z4283,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),Z5305,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2196,Z6731,Z2196,Z2196⟩,(R u121 Z3058 121)⟩,⟨⟨Z553,Z4683,Z553,Z553⟩,⟨Z1373,(R Z5472 u106 106),Z1373,Z1373⟩,⟨(R u112 Z2429 112),Z6889,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3384⟩,⟨⟨Z775,(R (R Z4863 u76 76) u106 106),Z775,Z775⟩,⟨Z1597,(R Z5775 u106 106),Z1597,Z1597⟩,⟨(R Z2660 u116 116),(R Z7118 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3713,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R Z4895 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1657,Z5804,Z1657,Z1657⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7192 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z247,(R Z4027 u76 76),Z247,Z247⟩,⟨(R u93 Z1060 93),Z5046,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z6178,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨Z2913,(R Z7624 u104 104),Z2913,Z2913⟩⟩,⟨⟨(R u65 Z427 65),(R Z4432 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1223,(R Z5373 u106 106),Z1223,Z1223⟩,⟨Z2241,(R Z6783 u28 28),Z2241,Z2241⟩,Z3231⟩,⟨⟨(R u93 Z644 93),(R (R Z4741 u76 76) u106 106),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 Z1438 84),Z5504,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u112 (R (R Z2501 u104 104) u110 110) 112),(R Z6927 u104 104),(R u112 (R (R Z2501 u104 104) u110 110) 112),(R u112 (R (R Z2501 u104 104) u110 110) 112)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3775,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z894 84),Z4937,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z1726 36),Z5830,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7267 u104 104),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4083 u106 106),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1106,Z5216,Z1106,Z1106⟩,⟨(R u71 Z2018 71),Z6406,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R Z7751 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4575 u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5394,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u46 Z2297 46),(R Z6841 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,(R u126 (R u112 Z3293 112) 126)⟩,⟨⟨Z690,(R Z4779 u76 76),Z690,Z690⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5628,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u121 Z2548 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,Z4961,Z943,Z943⟩,⟨(R u36 Z1822 36),Z5863,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2848,(R Z7413 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z332 71),Z4223,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R Z5276 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),(R Z6566 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3030 57),(R Z7818 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z532,Z4638,Z532,Z532⟩,⟨Z1339,Z5416,Z1339,Z1339⟩,⟨Z2401,Z6865,Z2401,Z2401⟩,Z3339⟩,⟨⟨(R u71 Z733 71),(R Z4805 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1580 93),(R Z5756 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u52 Z2623 52),Z7075,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3880,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5018 u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1893 u38 38),Z6006,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2865,Z7539,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z363 71),Z4294,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1184,Z5314,Z1184,Z1184⟩,⟨Z2212,Z6740,Z2212,Z2212⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z564,Z4695,Z564,Z564⟩,⟨Z1386,Z5478,Z1386,Z1386⟩,⟨(R u112 Z2433 112),Z6893,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3390⟩,⟨⟨(R u112 Z788 112),(R (R Z4867 u76 76) u106 106),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1614,(R Z5779 u106 106),Z1614,Z1614⟩,⟨(R Z2664 u116 116),(R Z7129 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z4902 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z5809,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2757,(R Z7210 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R Z272 u38 38),(R Z4037 u76 76),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1076,Z5052,Z1076,Z1076⟩,⟨Z1977,Z6294,Z1977,Z1977⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7668 u104 104),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z436,Z4463,Z436,Z436⟩,⟨(R u84 Z1227 84),(R Z5378 u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2246,Z6794,Z2246,Z2246⟩,(R Z3237 u61 61)⟩,⟨⟨Z654,(R Z4746 u76 76),Z654,Z654⟩,⟨(R u93 Z1481 93),(R Z5609 u106 106),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u112 (R (R Z2506 u104 104) u110 110) 112),(R Z6941 u104 104),(R u112 (R (R Z2506 u104 104) u110 110) 112),(R u112 (R (R Z2506 u104 104) u110 110) 112)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3783,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),Z4944,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1765,Z5834,Z1765,Z1765⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7284 u104 104),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4098,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1123,Z5238,Z1123,Z1123⟩,⟨(R u71 Z2023 71),Z6446,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R (R Z7760 u28 28) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z4582 u106 106),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5404,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2321 u61 61),(R Z6845 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z703 u110 110),(R Z4784 u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1544 126),Z5639,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2560,Z7042,Z2560,Z2560⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z950 84),Z4965,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u36 Z1827 36),Z5868,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2852,(R Z7452 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z336 7),Z4247,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z5288,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z2137 46),Z6650,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u57 Z3034 57),Z7827,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z541 u76 76),Z4643,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1358,Z5441,Z1358,Z1358⟩,⟨Z2418,(R Z6874 u104 104),Z2418,Z2418⟩,Z3353⟩,⟨⟨(R u71 Z742 71),(R (R Z4828 u76 76) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1584,(R Z5760 u106 106),Z1584,Z1584⟩,⟨Z2639,Z7083,Z2639,Z2639⟩,Z3572⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3884,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5023,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z1900 102),Z6046,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2872,(R Z7558 u104 104),Z2872,Z2872⟩⟩,⟨⟨(R Z386 u104 104),Z4303,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1203 u20 20),Z5322,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2220,Z6745,Z2220,Z2220⟩,(R Z3119 u116 116)⟩,⟨⟨(R Z572 u28 28),Z4703,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1391,Z5484,Z1391,Z1391⟩,⟨Z2438,Z6897,Z2438,Z2438⟩,Z3422⟩,⟨⟨(R u112 Z800 112),(R Z4873 u76 76),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5783 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2671 52),(R Z7134 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z869,Z4924,Z869,Z869⟩,⟨(R u65 Z1698 65),Z5814,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2767 u125 125),(R Z7243 u104 104),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u102 Z289 102),Z4054,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1088,(R Z5198 u106 106),Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z6354,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),(R Z7733 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z452,(R Z4556 u106 106),Z452,Z452⟩,⟨(R u57 Z1239 57),Z5384,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2256 36),Z6810,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3256⟩,⟨⟨(R u46 Z667 46),(R Z4750 u76 76),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5614 u106 106),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u57 Z2518 57),(R Z6961 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3803,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z907,Z4949,Z907,Z907⟩,⟨Z1808,Z5854,Z1808,Z1808⟩,⟨Z2830,(R Z7302 u104 104),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z324 71),Z4106,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1127,Z5245,Z1127,Z1127⟩,⟨(R u57 Z2089 57),(R Z6514 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7787 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z499,Z4610,Z499,Z499⟩,⟨(R (R Z1312 u28 28) u58 58),Z5408,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2339,(R Z6851 u104 104),Z2339,Z2339⟩,Z3319⟩,⟨⟨(R u7 Z710 7),(R Z4791 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1558,Z5644,Z1558,Z1558⟩,⟨(R Z2608 u116 116),(R Z7048 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z997 84),Z4985,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u36 Z1831 36),Z5954,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2856,(R Z7469 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z340 7),Z4263,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),Z5298,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z2149 46),Z6719,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u121 Z3048 121)⟩,⟨⟨Z547,Z4674,Z547,Z547⟩,⟨(R Z1365 u28 28),(R Z5468 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2425 u48 48),Z6885,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3375⟩,⟨⟨(R u71 Z749 71),(R Z4836 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1591 93),(R Z5765 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2656,(R Z7102 u104 104),Z2656,Z2656⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3955,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,Z5030,Z1023,Z1023⟩,⟨Z1911,Z6070,Z1911,Z1911⟩,⟨Z2876,(R Z7589 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u1 Z396 1),(R Z4330 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1212,Z5326,Z1212,Z1212⟩,⟨Z2226,Z6756,Z2226,Z2226⟩,(R u126 Z3200 126)⟩,⟨⟨Z626,Z4723,Z626,Z626⟩,⟨(R u84 Z1422 84),Z5494,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2443,Z6903,Z2443,Z2443⟩,Z3428⟩,⟨⟨(R u1 Z814 1),(R Z4880 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1640,(R Z5787 u106 106),Z1640,Z1640⟩,⟨(R u52 (R u36 Z2678 36) 52),Z7144,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3707,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z4891 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1654,Z5794,Z1654,Z1654⟩,⟨Z2735,(R Z7164 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4014 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1054 93),Z5043,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u102 Z1960 102),Z6126,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2888,(R Z7594 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z421 65),Z4364,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1220 84),Z5348,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2235,Z6772,Z2235,Z2235⟩,(R u126 Z3208 126)⟩,⟨⟨(R u93 Z635 93),(R Z4735 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1431 84),Z5500,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u112 Z2487 112),Z6924,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z889,Z4932,Z889,Z889⟩,⟨Z1706,Z5826,Z1706,Z1706⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7256 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z294,Z4064,Z294,Z294⟩,⟨(R (R Z1102 u30 30) u54 54),Z5206,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z6382 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2951 121),(R (R Z7743 u28 28) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z462,(R Z4570 u106 106),Z462,Z462⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5391,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z6832,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,(R Z3261 u125 125)⟩,⟨⟨Z681,(R Z4775 u76 76),Z681,Z681⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5620,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u121 Z2542 121),Z6983,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z938 u20 20),Z4957,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1817,Z5860,Z1817,Z1817⟩,⟨Z2843,(R Z7365 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z329 71),(R Z4214 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R Z5273 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2105,(R (R Z6550 u28 28) u104 104),Z2105,Z2105⟩,⟨(R u57 Z3021 57),(R Z7803 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z515,Z4630,Z515,Z515⟩,⟨Z1328,Z5413,Z1328,Z1328⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6860,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3328⟩,⟨⟨(R u7 Z722 7),(R Z4797 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1571,Z5652,Z1571,Z1571⟩,⟨(R u52 Z2617 52),Z7071,(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5015 u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z5990 u28 28),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨Z2862,(R Z7512 u28 28),Z2862,Z2862⟩⟩,⟨⟨Z360,Z4289,Z360,Z360⟩,⟨(R u71 Z1174 71),Z5308,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2202,Z6737,Z2202,Z2202⟩,(R u121 Z3059 121)⟩,⟨⟨Z555,Z4687,Z555,Z555⟩,⟨Z1375,Z5473,Z1375,Z1375⟩,⟨(R u112 Z2430 112),Z6890,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3385⟩,⟨⟨(R Z780 u48 48),(R (R Z4864 u76 76) u106 106),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1598,(R Z5776 u106 106),Z1598,Z1598⟩,⟨(R Z2661 u116 116),Z7119,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3715,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R Z4898 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1658,Z5805,Z1658,Z1658⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7197 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z268,(R Z4030 u76 76),Z268,Z268⟩,⟨(R u93 Z1064 93),Z5047,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z6182,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7633 u28 28),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4447,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1224,(R Z5374 u106 106),Z1224,Z1224⟩,⟨Z2242,Z6785,Z2242,Z2242⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z647,(R Z4742 u76 76),Z647,Z647⟩,⟨(R Z1443 u76 76),Z5506,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u112 (R (R Z2502 u104 104) u110 110) 112),Z6929,(R u112 (R (R Z2502 u104 104) u110 110) 112),(R u112 (R (R Z2502 u104 104) u110 110) 112)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3776,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,Z4939,Z897,Z897⟩,⟨(R u102 Z1744 102),Z5831,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u126 Z2813 126),(R Z7273 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4089,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,Z5220,Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R Z6410 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),(R Z7753 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z4578 u106 106),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R u121 Z1276 121),Z5395,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2300 46),(R Z6842 u28 28),(R u46 Z2300 46),(R u46 Z2300 46)⟩,(R u126 Z3294 126)⟩,⟨⟨Z692,(R Z4781 u76 76),Z692,Z692⟩,⟨(R u126 Z1539 126),Z5629,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2550 121),(R Z6997 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z945 84),Z4962,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5864,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨Z2849,(R Z7446 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z333 71),Z4231,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),Z5277,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z6602,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3031 57),Z7820,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z535,Z4639,Z535,Z535⟩,⟨Z1340,Z5417,Z1340,Z1340⟩,⟨Z2412,Z6866,Z2412,Z2412⟩,Z3341⟩,⟨⟨(R u71 Z736 71),(R Z4807 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1581 93),(R Z5757 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2626,(R Z7077 u104 104),Z2626,Z2626⟩,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1013 84),(R Z5019 u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1895 u38 38),(R Z6010 u104 104),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2866,(R Z7541 u104 104),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z365 71),Z4295,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1196,(R Z5317 u106 106),Z1196,Z1196⟩,⟨Z2213,Z6741,Z2213,Z2213⟩,Z3107⟩,⟨⟨(R Z569 u28 28),Z4697,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1388,Z5479,Z1388,Z1388⟩,⟨(R u112 Z2434 112),Z6894,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3397⟩,⟨⟨(R u112 Z794 112),(R Z4868 u76 76),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5780 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2667 52),(R Z7130 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z4903 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),Z5810,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2758,(R Z7217 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u102 Z286 102),(R Z4042 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1077,Z5053,Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z6298,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2930 u104 104) u116 116),Z7698,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z440,Z4465,Z440,Z440⟩,⟨Z1228,(R Z5379 u106 106),Z1228,Z1228⟩,⟨(R u36 Z2250 36),Z6795,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3246⟩,⟨⟨Z657,(R Z4747 u76 76),Z657,Z657⟩,⟨(R u93 Z1484 93),(R Z5611 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2507,(R Z6949 u28 28),Z2507,Z2507⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z904 84),Z4946,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z1773 36),Z5835,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2825,(R Z7286 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),Z4099,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1124,Z5239,Z1124,Z1124⟩,⟨(R (R Z2054 u38 38) u48 48),Z6450,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u121 Z2963 121),(R Z7771 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,(R Z4583 u106 106),Z493,Z493⟩,⟨Z1288,Z5405,Z1288,Z1288⟩,⟨Z2332,(R Z6847 u28 28),Z2332,Z2332⟩,(R u126 (R u112 Z3304 112) 126)⟩,⟨⟨(R Z704 u110 110),(R Z4786 u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1545 126),Z5640,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u52 Z2576 52),(R Z7043 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),(R Z4981 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5869,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨Z2853,(R Z7456 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u7 Z337 7),Z4251,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z5289,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 Z2141 46),(R Z6686 u104 104),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z3045 121),Z7831,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z543 u76 76),Z4644,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1362 u28 28),(R Z5464 u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2420,(R Z6875 u104 104),Z2420,Z2420⟩,Z3357⟩,⟨⟨(R u71 Z745 71),(R Z4829 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1585,(R Z5762 u106 106),Z1585,Z1585⟩,⟨Z2651,Z7084,Z2651,Z2651⟩,Z3574⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3885,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5024,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u102 Z1902 102),Z6050,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2873,(R Z7568 u28 28),Z2873,Z2873⟩⟩,⟨⟨Z387,Z4307,Z387,Z387⟩,⟨(R Z1205 u20 20),Z5323,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2222,Z6747,Z2222,Z2222⟩,Z3120⟩,⟨⟨(R Z620 u29 29),Z4704,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1392,Z5485,Z1392,Z1392⟩,⟨Z2439,Z6898,Z2439,Z2439⟩,Z3424⟩,⟨⟨(R u112 Z804 112),(R Z4874 u76 76),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1634,(R Z5784 u106 106),Z1634,Z1634⟩,⟨(R u52 (R u36 Z2672 36) 52),(R Z7136 u28 28),(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3753,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z881,(R Z4927 u106 106),Z881,Z881⟩,⟨(R u65 Z1700 65),Z5815,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2769 u125 125),(R Z7248 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z290,Z4055,Z290,Z290⟩,⟨(R Z1097 u30 30),Z5199,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1990 7),Z6358,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),(R Z7734 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z453,(R Z4565 u106 106),Z453,Z453⟩,⟨(R u57 Z1244 57),Z5385,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u36 Z2257 36),Z6811,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3257⟩,⟨⟨(R u46 Z670 46),(R Z4768 u76 76),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5615 u106 106),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2530,(R Z6972 u28 28),Z2530,Z2530⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3805,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z909,Z4950,Z909,Z909⟩,⟨(R Z1813 u100 100),Z5855,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2834,(R Z7322 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z325 71),Z4111,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1128,(R Z5268 u106 106),Z1128,Z1128⟩,⟨(R u57 Z2095 57),Z6518,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7790 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z500,Z4612,Z500,Z500⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5409,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6856,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3321⟩,⟨⟨(R u7 Z714 7),(R Z4793 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1559,Z5645,Z1559,Z1559⟩,⟨(R Z2610 u116 116),Z7049,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3534⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨(R u84 Z998 84),Z4986,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z5974,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨Z2857,Z7471,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z341 7),(R Z4274 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),Z5300,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z2154 46),Z6720,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u121 Z3055 121)⟩,⟨⟨Z548,Z4675,Z548,Z548⟩,⟨(R Z1366 u28 28),(R Z5469 u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2426 u48 48),Z6886,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3376⟩,⟨⟨(R u71 Z751 71),(R (R Z4859 u76 76) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1592 93),(R Z5766 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2657,Z7107,Z2657,Z2657⟩,Z3612⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3975 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1044 u29 29),Z5031,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1914,Z6074,Z1914,Z1914⟩,⟨Z2877,(R Z7590 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u1 Z398 1),Z4347,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1213 84),(R Z5342 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2230,Z6757,Z2230,Z2230⟩,(R u126 Z3201 126)⟩,⟨⟨(R u93 Z628 93),Z4727,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1424,Z5495,Z1424,Z1424⟩,⟨Z2444,Z6905,Z2444,Z2444⟩,Z3430⟩,⟨⟨(R u1 Z817 1),(R Z4881 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1641,(R Z5788 u106 106),Z1641,Z1641⟩,⟨(R u52 (R u36 Z2680 36) 52),(R Z7147 u104 104),(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z4892 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1655,Z5795,Z1655,Z1655⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7166 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4018 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1056,Z5044,Z1056,Z1056⟩,⟨(R u102 Z1969 102),(R Z6130 u28 28),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u52 Z2897 52),(R Z7596 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4430 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1221 84),Z5349,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2236,(R Z6774 u104 104),Z2236,Z2236⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R u93 Z637 93),(R Z4736 u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1433,Z5501,Z1433,Z1433⟩,⟨(R u112 Z2490 112),Z6925,(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3767,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z891 84),Z4933,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1712,Z5827,Z1712,Z1712⟩,⟨(R u126 Z2807 126),(R Z7260 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z303 7),Z4071,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1103,(R Z5212 u106 106),Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z6386,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2952 121),(R Z7745 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z472,(R Z4571 u106 106),Z472,Z472⟩,⟨(R u121 Z1270 121),Z5392,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2295,(R Z6839 u28 28),Z2295,Z2295⟩,(R u126 Z3291 126)⟩,⟨⟨Z683,(R Z4776 u76 76),Z683,Z683⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5623,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u121 Z2544 121),(R Z6987 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z940 u20 20),Z4958,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z1819 36),Z5861,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2846,(R Z7372 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u71 Z330 71),(R Z4215 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R Z5274 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),(R Z6554 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3022 57),(R Z7808 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z519,Z4631,Z519,Z519⟩,⟨Z1336,Z5414,Z1336,Z1336⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6863,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3333⟩,⟨⟨(R u7 Z723 7),(R Z4798 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1572,(R Z5753 u106 106),Z1572,Z1572⟩,⟨(R u52 Z2619 52),(R Z7072 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5016 u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5998,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨Z2863,Z7513,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z361 71),Z4290,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z5310,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,(R Z6738 u28 28),Z2207,Z2207⟩,(R u121 Z3060 121)⟩,⟨⟨Z557,Z4688,Z557,Z557⟩,⟨Z1377,Z5475,Z1377,Z1377⟩,⟨(R u112 Z2431 112),(R Z6891 u28 28),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3386⟩,⟨⟨(R Z783 u48 48),(R (R Z4865 u76 76) u106 106),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1604,(R Z5777 u106 106),Z1604,Z1604⟩,⟨(R Z2662 u116 116),(R Z7123 u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R Z4899 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1666 1),Z5806,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2749,Z7203,Z2749,Z2749⟩⟩,⟨⟨(R Z269 u38 38),(R Z4031 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u93 Z1067 93),Z5048,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6190,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R Z2926 u116 116),Z7634,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4451,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1225 84),(R Z5376 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u36 Z2244 36),Z6786,(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z652,(R Z4743 u76 76),Z652,Z652⟩,⟨(R u93 Z1475 93),Z5508,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6938,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3778,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),(R Z4942 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1757 102),Z5832,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7275,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4091,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1110,Z5221,Z1110,Z1110⟩,⟨(R u71 Z2021 71),Z6422,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),(R (R Z7754 u28 28) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4579 u106 106),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u121 Z1277 121),Z5396,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2304 46),(R (R Z6843 u28 28) u104 104),(R u46 Z2304 46),(R u46 Z2304 46)⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z701 u110 110),(R Z4782 u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1541 126),Z5630,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2551 121),(R Z7004 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3837,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z947 84),Z4963,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u36 Z1825 36),Z5866,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2850,(R (R Z7448 u28 28) u104 104),Z2850,Z2850⟩⟩,⟨⟨Z334,Z4235,Z334,Z334⟩,⟨(R u7 Z1146 7),Z5283,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),(R Z6610 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3032 57),(R Z7823 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z538,Z4640,Z538,Z538⟩,⟨Z1341,(R Z5433 u106 106),Z1341,Z1341⟩,⟨Z2413,Z6868,Z2413,Z2413⟩,Z3351⟩,⟨⟨(R u71 Z739 71),(R Z4810 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1582 93),(R Z5758 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2629,Z7078,Z2629,Z2629⟩,Z3569⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨(R u84 Z1017 84),(R Z5020 u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1897,Z6026,Z1897,Z1897⟩,⟨Z2868,(R Z7547 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z366 71),Z4298,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,Z5318,Z1197,Z1197⟩,⟨Z2217,Z6742,Z2217,Z2217⟩,Z3116⟩,⟨⟨(R Z570 u28 28),Z4699,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1389,Z5482,Z1389,Z1389⟩,⟨(R u112 Z2435 112),Z6895,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3413⟩,⟨⟨Z798,(R Z4870 u76 76),Z798,Z798⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5781 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2668 52),(R (R Z7132 u28 28) u104 104),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,Z4921,Z859,Z859⟩,⟨(R u65 Z1694 65),Z5811,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2761,(R Z7222 u104 104),Z2761,Z2761⟩⟩,⟨⟨Z287,(R Z4043 u76 76),Z287,Z287⟩,⟨Z1079,Z5054,Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R Z6310 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),(R Z7700 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z444,(R Z4553 u106 106),Z444,Z444⟩,⟨Z1232,(R Z5380 u106 106),Z1232,Z1232⟩,⟨(R u36 Z2251 36),(R Z6801 u104 104),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3254⟩,⟨⟨Z663,(R Z4748 u76 76),Z663,Z663⟩,⟨(R u93 Z1485 93),(R Z5612 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u57 Z2509 57),Z6950,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3471⟩⟩,⟨⟨⟨Z35,Z3793,Z35,Z35⟩,⟨(R u84 Z905 84),Z4947,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1791,Z5836,Z1791,Z1791⟩,⟨Z2826,Z7299,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z321 71),Z4102,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1125,Z5241,Z1125,Z1125⟩,⟨Z2083,Z6478,Z2083,Z2083⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7777 u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z496,Z4601,Z496,Z496⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5406,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2334,Z6848,Z2334,Z2334⟩,(R u126 Z3305 126)⟩,⟨⟨Z705,(R (R Z4789 u76 76) u106 106),Z705,Z705⟩,⟨(R u126 Z1546 126),Z5641,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7044,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,Z4982,Z958,Z958⟩,⟨(R u36 Z1829 36),Z5871,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2854,Z7461,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z338 7),Z4256,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),Z5290,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u46 Z2143 46),Z6713,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z3046 121),(R Z7834 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z544 u76 76),Z4646,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1363 u28 28),(R Z5465 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2423 u48 48),Z6878,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3372⟩,⟨⟨(R u71 Z746 71),(R Z4832 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1586,(R Z5763 u106 106),Z1586,Z1586⟩,⟨Z2652,(R Z7090 u104 104),Z2652,Z2652⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3886,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5026,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u102 Z1903 102),Z6054,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2874,(R Z7578 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z389 1),Z4311,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1207 u20 20),Z5324,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2223,Z6753,Z2223,Z2223⟩,(R Z3121 u116 116)⟩,⟨⟨Z621,Z4707,Z621,Z621⟩,⟨Z1393,Z5486,Z1393,Z1393⟩,⟨Z2440,Z6900,Z2440,Z2440⟩,Z3425⟩,⟨⟨(R Z805 u76 76),(R Z4877 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1637,(R Z5785 u106 106),Z1637,Z1637⟩,⟨(R u52 (R u36 Z2674 36) 52),(R Z7140 u104 104),(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z4928,Z882,Z882⟩,⟨(R u65 Z1701 65),Z5823,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2770 u125 125),(R Z7250 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u102 Z291 102),Z4058,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5200,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z6362 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),(R (R Z7736 u28 28) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z455,(R Z4566 u106 106),Z455,Z455⟩,⟨(R u57 Z1245 57),Z5386,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2258,(R Z6813 u104 104),Z2258,Z2258⟩,(R Z3258 u125 125)⟩,⟨⟨(R Z673 u30 30),(R Z4769 u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5616 u106 106),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u121 Z2535 121),Z6973,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3806,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z915,Z4951,Z915,Z915⟩,⟨(R Z1814 u100 100),Z5856,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2836,(R Z7354 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z326 71),Z4115,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,(R Z5269 u106 106),Z1129,Z1129⟩,⟨(R u57 Z2097 57),(R Z6534 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3018,(R Z7798 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z503,Z4625,Z503,Z503⟩,⟨Z1317,Z5410,Z1317,Z1317⟩,⟨(R (R Z2344 u110 110) u125 125),Z6857,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3323⟩,⟨⟨(R u7 Z716 7),(R Z4794 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1560,Z5647,Z1560,Z1560⟩,⟨Z2611,Z7060,Z2611,Z2611⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),Z4987,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5978,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2858,(R Z7480 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z342 7),(R Z4275 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z5301,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2160 u58 58),Z6724,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u121 Z3056 121)⟩,⟨⟨Z550,Z4679,Z550,Z550⟩,⟨Z1370,(R Z5470 u106 106),Z1370,Z1370⟩,⟨Z2427,Z6887,Z2427,Z2427⟩,Z3378⟩,⟨⟨Z758,(R (R Z4860 u76 76) u106 106),Z758,Z758⟩,⟨(R u93 Z1594 93),(R Z5767 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2658,(R Z7108 u28 28),Z2658,Z2658⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3988 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,Z5033,Z1046,Z1046⟩,⟨Z1923,(R Z6082 u104 104),Z1923,Z1923⟩,⟨Z2878,(R Z7591 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z402 1),Z4351,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1215 84),Z5343,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2232,(R Z6759 u104 104),Z2232,Z2232⟩,(R u126 Z3203 126)⟩,⟨⟨Z629,Z4730,Z629,Z629⟩,⟨(R u84 Z1425 84),Z5496,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2446,Z6906,Z2446,Z2446⟩,Z3433⟩,⟨⟨(R u1 Z823 1),(R Z4882 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1644,Z5790,Z1644,Z1644⟩,⟨(R u52 (R u36 Z2683 36) 52),(R Z7153 u104 104),(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28947 ok28947)
