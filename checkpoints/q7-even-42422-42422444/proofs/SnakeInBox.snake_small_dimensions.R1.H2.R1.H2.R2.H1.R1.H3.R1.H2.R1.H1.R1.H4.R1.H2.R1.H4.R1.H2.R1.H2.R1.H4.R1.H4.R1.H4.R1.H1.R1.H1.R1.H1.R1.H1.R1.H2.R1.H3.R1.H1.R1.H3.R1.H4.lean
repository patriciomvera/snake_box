import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s9098 : Store4 := (node (node (node (node (node (lf 29139004497941) (lf 105559156588584) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823350956087) (lf 123151745499222) (lf 69823350956087) (lf 69823350956087)) (lf 2039929) (lf 4832165912)) (node (node (lf 51129505521685) (lf 136347495727144) (lf 51129505521685) (lf 51129505521685)) (node (lf 12765696389844770185242) (lf 84664811470860) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3383707) (lf 126450683035672)) (node (node (lf 26941055082509) (lf 8456421428) (lf 26941055082509) (lf 26941055082509)) (node (lf 1949927) (lf 12348686356) (lf 1949927) (lf 1949927)) (lf 3408193) (lf 819740900128636956)) (node (node (lf 11437512784544503578646) (lf 105559827742784) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 892973) (lf 3391869) (lf 1035913683048103964))) (node (node (node (lf 153933305790484) (lf 6040387624) (lf 153933305790484) (lf 153933305790484)) (node (lf 175926223028256) (lf 8456536150) (lf 175926223028256) (lf 175926223028256)) (lf 1007707) (lf 123151745187864)) (node (node (lf 10478164982626875768844) (lf 94564711465004) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 6510321741) (lf 2416181260) (lf 6510321741) (lf 6510321741)) (lf 3391773) (lf 774704900767809564)) (node (node (lf 11068532859376786243596) (lf 837769592289312822) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 827465) (lf 84666959003674) (lf 827465) (lf 827465)) (lf 3522881) (lf 8265006121918684200988)) (node (node (lf 12886417590) (lf 1008911878103760960) (lf 12886417590) (lf 12886417590)) (lf 1941677) (lf 3539325) (lf 1008900880973791272))) (node (node (node (lf 50031738724379) (lf 8456306728) (lf 50031738724379) (lf 50031738724379)) (node (lf 5436416071) (lf 8456536154) (lf 5436416071) (lf 5436416071)) (lf 1711434936395595868) (lf 105561572507672)) (node (node (lf 53328528777241) (lf 94566456524844) (lf 53328528777241) (lf 53328528777241)) (node (lf 69825498701915) (lf 84664811470868) (lf 69825498701915) (lf 69825498701915)) (lf 3440941) (lf 85768618180636)) (node (node (lf 4362477613) (lf 864793389076840506) (lf 4362477613) (lf 4362477613)) (node (lf 991273) (lf 6308888608) (lf 991273) (lf 991273)) (lf 3490139) (lf 1035913683047874588)) (node (node (lf 12953559227) (lf 6711623752) (lf 12953559227) (lf 12953559227)) (lf 7449747505) (lf 3441023) (lf 123151745187880))) (node (node (node (lf 18143888236565) (lf 136347495645224) (lf 18143888236565) (lf 18143888236565)) (node (lf 5436448841) (lf 3221389324) (lf 5436448841) (lf 5436448841)) (lf 17249018081) (lf 123151745466392)) (node (node (lf 55528357437477) (lf 123151745351732) (lf 55528357437477) (lf 55528357437477)) (node (lf 1585320401457348688) (lf 2416181268) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424565) (lf 864776894657495068)) (node (node (lf 3959873587) (lf 102261293006906) (lf 3959873587) (lf 3959873587)) (node (lf 15973843114) (lf 6308888644) (lf 15973843114) (lf 15973843114)) (lf 3514795) (lf 1008892084881113116)) (node (node (lf 12953559197) (lf 8456536136) (lf 12953559197) (lf 12953559197)) (lf 958517) (lf 85767678558232) (lf 102260621656104)))) (node (node (node (node (lf 47832447000599) (lf 105561572507688) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823216705591) (lf 6711623766) (lf 69823216705591) (lf 69823216705591)) (lf 17249018041) (lf 6711214104)) (node (node (lf 51129505521677) (lf 8456536104) (lf 51129505521677) (lf 51129505521677)) (node (lf 6510321755) (lf 101165404733452) (lf 6510321755) (lf 6510321755)) (lf 3408153) (lf 123153758814232)) (node (node (lf 59926672416805) (lf 6711623732) (lf 59926672416805) (lf 59926672416805)) (node (lf 1892518) (lf 12348686358) (lf 1892518) (lf 1892518)) (lf 3440961) (lf 837755298638151708)) (node (node (lf 105015777091751) (lf 918839883811356736) (lf 105015777091751) (lf 105015777091751)) (lf 7315693613) (lf 3416479) (lf 85770363502620))) (node (node (node (lf 153933775577110) (lf 123151745351720) (lf 153933775577110) (lf 153933775577110)) (node (lf 175926222913568) (lf 123152013983834) (lf 175926222913568) (lf 175926222913568)) (lf 1007675) (lf 6711312408)) (node (node (lf 1286298) (lf 1008900880974135340) (lf 1286298) (lf 1286298)) (node (lf 6510321693) (lf 12348293132) (lf 6510321693) (lf 6510321693)) (lf 3440925) (lf 85765396955164)) (node (node (lf 129754989961386) (lf 100062269603894) (lf 129754989961386) (lf 129754989961386)) (node (lf 827433) (lf 84667093221402) (lf 827433) (lf 827433)) (lf 3547567) (lf 864776898818342940)) (node (node (lf 104466222637226) (lf 105561572802624) (lf 104466222637226) (lf 104466222637226)) (lf 15906480301) (lf 3359103) (lf 94564711235624))) (node (node (node (lf 1278107) (lf 123151745466408) (lf 1278107) (lf 1278107)) (node (lf 5436416069) (lf 123153758847072) (lf 5436416069) (lf 5436416069)) (lf 17181802684) (lf 6711476248)) (node (node (lf 53330676293661) (lf 100061598367796) (lf 53330676293661) (lf 53330676293661)) (node (lf 69825498701911) (lf 101165404733460) (lf 69825498701911) (lf 69825498701911)) (lf 3457325) (lf 774704901304713244)) (node (node (lf 4362477609) (lf 1008908577555415098) (lf 4362477609) (lf 4362477609)) (node (lf 598057) (lf 6308626468) (lf 598057) (lf 598057)) (lf 3408225) (lf 918820091930968092)) (node (node (lf 12685107373) (lf 8456454216) (lf 12685107373) (lf 12685107373)) (lf 663601) (lf 3506559) (lf 6711312424))) (node (node (node (lf 18143888236557) (lf 8456454184) (lf 18143888236557) (lf 18143888236557)) (node (lf 6510223437) (lf 12348194828) (lf 6510223437) (lf 6510223437)) (lf 17249018049) (lf 8456421400)) (node (node (lf 55528894308389) (lf 6711476276) (lf 55528894308389) (lf 55528894308389)) (node (lf 1585320401457348640) (lf 12348293140) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3506485) (lf 85767947190300)) (node (node (lf 1387172460461703204) (lf 102263037837370) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1941613) (lf 6308888646) (lf 1941613) (lf 1941613)) (lf 3482023) (lf 85770363387932)) (node (node (lf 12684992669) (lf 1008918473160212556) (lf 12684992669) (lf 12684992669)) (lf 8523800663) (lf 85770362912792) (lf 1008908577555300392)))) (node (node (node (node (lf 18143619768341) (lf 112155286896680) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691405495) (lf 123152013983830) (lf 106115691405495) (lf 106115691405495)) (lf 17181909176) (lf 94561490010136)) (node (node (lf 51129237020685) (lf 1008900880973856812) (lf 51129237020685) (lf 51129237020685)) (node (lf 6241869901) (lf 84666958954508) (lf 6241869901) (lf 6241869901)) (lf 3424537) (lf 126450683117592)) (node (node (lf 59926672416781) (lf 123152013983796) (lf 59926672416781) (lf 59926672416781)) (node (lf 843849) (lf 84664811520026) (lf 843849) (lf 843849)) (lf 3473729) (lf 864776896133988380)) (node (node (lf 12752191671) (lf 105559156768832) (lf 12752191671) (lf 12752191671)) (lf 7315497005) (lf 3441021) (lf 94562832187432))) (node (node (node (lf 153933775577108) (lf 6711476264) (lf 153933775577108) (lf 153933775577108)) (node (lf 1153027620231151800) (lf 126450683117658) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1007725) (lf 105558888153112)) (node (node (lf 1540253) (lf 94564711612460) (lf 1540253) (lf 1540253)) (node (lf 6241755165) (lf 4563664908) (lf 6241755165) (lf 6241755165)) (lf 3490077) (lf 85766739132444)) (node (node (lf 15839232173) (lf 100061598629942) (lf 15839232173) (lf 15839232173)) (node (lf 6778593321) (lf 12348686368) (lf 6778593321) (lf 6778593321)) (lf 3359067) (lf 1008892084880998428)) (node (node (lf 104466222637210) (lf 112156897542216) (lf 104466222637210) (lf 104466222637210)) (lf 1957999) (lf 3383707) (lf 4832264232))) (node (node (node (lf 1523867) (lf 8456421416) (lf 1523867) (lf 1523867)) (node (lf 1671371) (lf 7852507216) (lf 1671371) (lf 1671371)) (lf 14093884496544902529118) (lf 112156897542168)) (node (node (lf 53330676293657) (lf 102260621656116) (lf 53330676293657) (lf 53330676293657)) (node (lf 69825364451415) (lf 84666958954516) (lf 69825364451415) (lf 69825364451415)) (lf 3522861) (lf 774704903854850076)) (node (node (lf 3691421747) (lf 102261292859450) (lf 3691421747) (lf 3691421747)) (node (lf 16040681643) (lf 12348801104) (lf 16040681643) (lf 16040681643)) (lf 3440993) (lf 8265060165114212745244)) (node (node (lf 12685107357) (lf 123152013983816) (lf 12685107357) (lf 12685107357)) (lf 1007667) (lf 3539327) (lf 100060390408232))) (node (node (node (lf 15944730714125) (lf 123152013983784) (lf 15944730714125) (lf 15944730714125)) (node (lf 6510223433) (lf 4697784332) (lf 6510223433) (lf 6510223433)) (lf 3449251) (lf 123151745499160)) (node (node (lf 55528894341157) (lf 112156897542196) (lf 55528894341157) (lf 55528894341157)) (node (lf 12986944728738600452128) (lf 4563664916) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3522869) (lf 1008892084880834588)) (node (node (lf 1387172460461703188) (lf 1008908577824047162) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 893029) (lf 3449251) (lf 1008892084881145884)) (node (node (lf 1564735) (lf 112156897656908) (lf 1564735) (lf 1564735)) (lf 8523800631) (lf 94560953106456) (lf 105557948629032)))) (node (node (node (node (lf 1261025489527685140) (lf 5771952168) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 175926223028272) (lf 123153758814294) (lf 175926223028272) (lf 175926223028272)) (lf 1040507) (lf 94564711235608)) (node (node (lf 10478164982626875818004) (lf 819749696221659180) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 6241869853) (lf 84667093172236) (lf 6241869853) (lf 6241869853)) (lf 3490073) (lf 8456536088)) (node (node (lf 59926403915789) (lf 8456536116) (lf 59926403915789) (lf 59926403915789)) (node (lf 991333) (lf 101165404782618) (lf 991333) (lf 991333)) (lf 3506497) (lf 864776896402423836)) (node (node (lf 136902151184567) (lf 1008911876090445888) (lf 136902151184567) (lf 136902151184567)) (lf 1941709) (lf 3506557) (lf 94564040146984))) (node (node (node (lf 1269787) (lf 136347495497768) (lf 1269787) (lf 1269787)) (node (lf 4899528773) (lf 136347495727194) (lf 4899528773) (lf 4899528773)) (lf 893021) (lf 105559156588568)) (node (node (lf 35736342732825) (lf 1008900881242652716) (lf 35736342732825) (lf 35736342732825)) (node (lf 53332690034775) (lf 4697882636) (lf 53332690034775) (lf 53332690034775)) (lf 3522845) (lf 85767947091996)) (node (node (lf 35737416605737) (lf 1008906378532306998) (lf 35737416605737) (lf 35737416605737)) (node (lf 991305) (lf 6308790304) (lf 991305) (lf 991305)) (lf 3391835) (lf 85768618442780)) (node (node (lf 103366643761306) (lf 6711590984) (lf 103366643761306) (lf 103366643761306)) (lf 8523735143) (lf 3408255) (lf 6040223784))) (node (node (node (lf 1286173) (lf 6711623720) (lf 1286173) (lf 1286173)) (node (lf 1933517) (lf 2416082956) (lf 1933517) (lf 1933517)) (lf 14093884496544902398014) (lf 6040502296)) (node (node (lf 29140078370853) (lf 105559156588596) (lf 29140078370853) (lf 29140078370853)) (node (lf 1843297) (lf 84667093172244) (lf 1843297) (lf 1843297)) (lf 3391797) (lf 774704904525938716)) (node (node (lf 3959857203) (lf 102263037804602) (lf 3959857203) (lf 3959857203)) (node (lf 15973843146) (lf 6308806724) (lf 15973843146) (lf 15973843146)) (lf 3490145) (lf 85767947468828)) (node (node (lf 12953559213) (lf 136347495727176) (lf 12953559213) (lf 12953559213)) (lf 958565) (lf 85765396856856) (lf 102259413696552))) (node (node (node (lf 18143888187405) (lf 123153758814248) (lf 18143888187405) (lf 18143888187405)) (node (lf 2040033) (lf 5368872972) (lf 2040033) (lf 2040033)) (lf 3514795) (lf 6711623704)) (node (node (lf 12550774955) (lf 6040502324) (lf 12550774955) (lf 12550774955)) (node (lf 1585320401323032608) (lf 4697882644) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3424567) (lf 85768618278940)) (node (node (lf 1387172460461588500) (lf 918839882200711232) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 893005) (lf 3375485) (lf 1008892086894460956)) (node (node (lf 69823350956091) (lf 1008918473428697164) (lf 69823350956091) (lf 69823350956091)) (lf 7986798679) (lf 3489988632) (lf 105558888153128)))))
set_option maxRecDepth 524288 in
private def p9098 : Prog := (q (q (ReplayFast.packedGroup 6 0x3e4093417d830e062c01b818282e303e40b84081810207d20b9c0b302e607a205fc031015602fa0bac0b500e505b60308072822f020c030408982da05d408b402b811200aa039c207019609ba037c0f701f208ea01fc073007e01ba050c0b3014105ae0b581b7051105ae0db821c827f05e40cc40f381e6073204cc099013609b2090c10702120a4207fc02f03b1023607c81f2810b02cc07d808d024100ee09f817d00760612032c08500c9029e07b80dd014d03be083816a814f03fc07780b3010d029605280a6827f00f409f40a7837a029c13441bd814a06f2053c0a3014d037e06f830c81e303ec0784045821e01120eac0df01ba098a0c4c0e101ba07aa04cc099031103ce04e809903a9006e0ef801b01e5021e0838086812f039c04b419581be0652134c0ab04f508761778290815b082c0598210814b02a405280ad03b9029e05380a503a9062604e827e82ef06240bb41bd843a074a086c0f902190196033806482ef05dc0de4225860e0c12008c0b50021087605181d4836f06dc10e40818102084210ec2250515040608080c68397073c0d5c2fd032501860018060800f00c4003411d81be037413640eb81520812067c02f0002047203dc05304190136083810904e500e603d80eb009900760e580388033087400e801f00320a82063c0cf018e06aa067c0cf0356032c1074225850a0a4a0dfc26d015a073a0a6c001037e053208ac03100020ba4006c1150019048e000802f0245065606e819481fb020c07e41e981f60c0a09cc033044903c605981e880b3000c02c40e981e2022a02cc08300b20182050c0fb00fe0bb40ba81388023029c00880a0800f000c003402b80fe045a00ac02d005601d400a407781d201da003c001000e045417d404b807e012a122c0f905bd08be06f80dd04f9049e093830081e70a64079829e838b071414d422581560b2a085c07f02150536019814c844302ac110412380ae048a10ec2970561007615482c5003a0ae20e8c2a703a107a604181208393072405580a704cd00e60f88245007208920e5c1e9043a08ba085c10b05bd071613481c5039509a600f81ca83bf077c00e80190559077e152801f059107460e8829c80370ad400d82bc83a30afc00d82b683970aac00c82a2838b0074163419181c20374114418d819207420bcc18d006a00cc0bc418d831a00c40e2417b82f609a40c88031039505ee0bd81df005e068a0bdc035006605ea0b4c0af02d10ace07382f084b7039c159406181f6018408b408982ea0222036c07500d90596008815a80d701cc0354143820e050a05dc0f7017504360b28045821a0114023830a82cb052c0b2814105ca0c2404541bf85ce0ba2091c123011105ae0598158809f00dc02741438212042c12d408980fe0222027c04f028605aa0cdc0af0335057e05281be814302840af42eb81f602d4175813885eb0bd409c430f8296050415742f98146056c057803505f104fe01c817e8247050c02e4115826e048a050c13f0141021e0a5816f0229013e0278086861b026c0548158860300dc180430b8282022a097c033025e00a2170c0b305c10c26020805e804f00c4013412f81f204ac09782e5022203d402e41b7816206da183c0a9014609f20f4c03d007607a2182c27f014a0a2a0e4c1c70146072210ec03704390a1605a8284860702cc08a4189806600bc0c4430180aa016a110c03302b9012e039804a80df004c03741bf81f602d4090417382e602e20dbc0b3050501de03b82f08227046408941b3806600a20bbc03502ed033e06480ce8357033c068c27701a20832067c0d3019e08820a6c0a7029906a60d481ab036600ec0db41ab806e00e40df41a9835206c401e81aa85ef0bdc05f42cb811602fc0ab8146855f014404542a7854e0b2c00e82ae854f007c00c82a6823b047417440bb81ba02ea082c06702090bfe029808a82eb05240ba40d580f600b2060c0d501810aee039806c856701d408941058236041205dc2f701750a6e15d82b300360a6a17ec0550002017217dc05500b90a5e15c801b052d05c6085814a80c301840b8404781f204dc0a5804700bd0be60a7815301750bae17580a085ef055c0b340d981ce03620a1c2e50285023603e808c85eb02ec0b9c15702e50bc608d811285c701ec074811282d3028c05d4163807e0b8a035c03f00d5058606e814a82bb04440a4808882b3059c0ab80b88243041c09040fd820e03f202ec0f900b9017e07c805e80b703e402d4115820e0452050c109014104960ae81248297058c0b0412982c604a20a4c14b029104f60a5813c826b052c09a412f829604ba0abc15902ad05460ac8150825b0564096411182d204420b3c167022105860b0811082cb0594088416b81f205aa0adc10905e1045e08381168267056c09942f380ee0b72178c0a3015e0282177c0af05250bb603f808685d705bc0a7c163029d0ba607c805700b9045e07d80b3022d05ae02b805a8243045c0b5812102bf057c08842e1815600c405d414d8022009a09bc163026d02f608880bd029a058207ec0fd022d05b601a8088829b058c0a94139820e045a08ec139011204740a1412782220b8409c411f823e049a09fc16d0299018608e813f00c10b9e09582e582ba04e2171c07300dd0b860ae816485bf0444043816102c6050216ec0eb0225) (ReplayFast.packedGroup 6 0x3fa002c0150092001400981c5012e008c079402b815e02d400c4007800e015200fc007027d0076003817a8037001c0bc40178206031a006c00700d1002e003800a800b031c04f8003000a00bc16a4005800a0b02000c0c7000e027c00c801b001a091c0d3823104d60a240f180330156000400f801701ea04ec02e401b8086000c0038049043e085410180350212028c05780bb0445006614980cb043d005e0ab81690005004600d802503a1002605a80b103b1001e0638011013e000c00980770212002400b8189000e00ec015801c800f006400381b08057028c015402f805e066c0d1402f816a02c40cc402d830a00840ec8123050d00ae01182f6800b0b0c00282cc8053024401e4027812600f2012c08f0079008e04e803c803f00cc00f810d025d007e0878045036604ac09682e5028e017c020808a801f05fc01e400b807a034c0ff4003807a002c0078003002301e4016400f81a60802005c00f0016090a007c00b019607ba005c03d0192002a006c0cd0079002e0058003001a08b402b8121042e003c0088039045d0046029800d045a03e416f810b00fa01ac12c400f800600341168039044900360058051042e00dc0b582d28017027c0054007819200f2001c03d000604040064003813e015c011800f0006001c12881c700220992007c023000e007c0dd800f0469007e0038023004a070c02b81d7003e0282012c02500ae00cc013802b0505009e0fc803d00a6027409c4025806602ac07c80dd00ae050c02580cb03f1008e0108003000e061413381dd00ae01fc067819c800f001c00481ae803f014c0d74007800e00fc11680cb03cd001e02b8003000e008411b8033055e051c0ab803d004a05f2003c1070006001c0e480ab003e0a2a003c10701c203e40a581530282000c01782af04ce001c0c7400380160414001400f847e004402b400d81920a3a001c0030017040410c800981a600f2003c0250079000e04f80070006015a003c23f049a0a040eb819705fa00c4000800c8007016c00381bb046605f401882e100060554092800a800f016c0598107000e002400081c100b2070c03881af001e0acc052400f81f2046c01180df036a0bcc0e940098086032c0cf4007809a001c0e0800300120bea003c0b301f6041c0558031000e0b8417a815300fa04a409b802700520ba4007804704920aec113405b80420774127819d00020bf400180098276047c004404b80fe057201ec04b007900be02d8031005e099a02dc18f0066067202bc27301a6086a02ac02102fa05dc01881b88077007401d80310351009604e80be80470384093401781ee0232008c0b3020e004406f8011013602cc14a4011802e039c05580b301f6004401180f701ba009404340238022005c07380ab004602740b9802581da036406080d68023009402a815305c2069407b80dd0022068202ac0250156041c0a7805502ca0a32012c0ab014e031401140178156005c0128056802f005c030804b00b5018605580b3020e027405c815300aa08f40b881150329015e131825f03aa03dc04e80ee80ab03dc0b0404d8086034c021804b8196008a021c183019200f2008c109002101060558041008604ba01ec07300de082c0c081ed009a07dc02b80f9009600f402a81fd023601e4108811703ea019c178806101b6079404282dd01d50186025805503fa01e401e806105660812030c211009601540fe8079007a046c039806f041607b402681f701f202a4072808501e2019c0fa4055830201bc105804d03ee01cc01a802b042101360c0803d013e07b403281f500aa01cc07c804b007a01341058211015a018404081fd0236096c06f820480cb01cc01e806503fa01b403e821100ea02241054075807a01b4108807d03da012c03a807301f2046408980db04b608140af820880db00f403281fd009601b4104800f00e601bc17c820a8097012c07c81ec809701bc105805b03fa06b4019821100e600ac0fb80ad01f602ac026807b01b6038402581e480f7044405e8087029203a2037c09f0079016e0f68211035a00f404f8181041601cc00082e100b6054c0fa813700ca0ba40fb405b807a060404f8007041500f6080820e804b00cc015402381a200941258023020a0982012c279004a008c130803d020209dc037804d00b60954038807b027a0acc08e81bf022101ee0e5823a80b708ec01e81cf04f203f40b78137035500f60808277007a027c13a403d84f200f412a80830476015413c816d032500f605b802304c2040413b811b04b604741368099015201bc0268158804700f40114049813e031a011c23b04f20124087819100b6008c12a405b84f201ac0b1827100fa003c1758072809309d4037804d00b601ec0b3804902a2035401981cf00da09c4007815b00e50356037804d0296050417f820c80f709d4051827080b709d40378279009a095403f8221039e03541148051014201ca011c07f01aa008c0e7404980fa013411d807b048900f6080809f04ed00960ba82708047033c0c9402183e2034c11c401f8042038c01e8051009203e4011805f003e00941874023827a04dc088814100460aba010c03d01c603e4098813502660b940a2805f00b60abc07a802102210616129825d019a07ea0bfc0c5031a07820bec18b019605fa085c053021500ee01d817c824f)) (q (ReplayFast.packedGroup 2 0x84c03f804f05c608aa00dc01b05b2009416d401b804e00a416b40078006005400f801d0036008c003401d816e00ac058802f0016095c120814d03b5006e1688027059d001e05180b70036001c00e80f902e603bc07680db01ad007e04b8094800b018c0024017802e0012006c00d0009006e005801f0036) (q (ReplayFast.packedGroup 1 0x1400d82bb00120002005c0150026004400740078006001c0248017003600ac017802d0015005e0248007003200840c280170056006a00bc0170016) (ReplayFast.packedGroup 0 0x2a004c0018049000e004400580c3001a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9098 : (runProg 5 (evenMask 217) (s9098,get4 s9098 0) p9098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h52 h56 h64 h68 h76 h84 h90 h100 h106 h107 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u71 := Z301
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u66 := (R (R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84) u100 100)
  have u72 := (R (R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84) u100 100)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u80 := (R u72 (R u71 (R u68 Z365 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u104 := (R u72 (R u71 (R u68 Z367 68) 71) 72)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u75 := (R (R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79) u107 107)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have u105 := (R (R (R u106 (R (R Z2187 u74 74) u98 98) 106) u110 110) u122 122)
  have u108 := (R (R (R u106 (R (R Z2188 u74 74) u98 98) 106) u110 110) u122 122)
  have u44 := (R u108 Z2242 108)
  have u123 := (R u121 (R u105 Z2956 105) 121)
  have u113 := (R u121 (R u105 Z2961 105) 121)
  have u89 := (R u121 (R u105 Z2963 105) 121)
  have u41 := (R u105 Z2083 105)
  have u109 := (R u121 (R u106 (R u105 Z2115 105) 106) 121)
  have u111 := (R (R (R (R (R Z2453 u79 79) u103 103) u107 107) u109 109) u127 127)
  have u114 := (R (R (R (R (R Z2610 u82 82) u98 98) u113 113) u116 116) u122 122)
  have good : Claims4 f s9098 := ⟨⟨⟨⟨⟨Z452,(R (R Z5119 u84 84) u109 109),Z452,Z452⟩,⟨Z1560,(R (R Z5789 u107 107) u109 109),Z1560,Z1560⟩,Z3071,(R (R (R Z4756 u76 76) u84 84) u100 100)⟩,⟨⟨Z665,(R (R Z5181 u84 84) u114 114),Z665,Z665⟩,⟨(R Z2318 u41 41),(R (R Z6918 u70 70) u82 82),(R Z2318 u41 41),(R Z2318 u41 41)⟩,Z3341,(R (R Z4878 u76 76) u109 109)⟩,⟨⟨Z1088,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1088,Z1088⟩,⟨(R (R (R (R Z2660 u99 99) u113 113) u116 116) u123 123),(R (R (R Z7132 u28 28) u74 74) u104 104),(R (R (R (R Z2660 u99 99) u113 113) u116 116) u123 123),(R (R (R (R Z2660 u99 99) u113 113) u116 116) u123 123)⟩,Z3615,(R Z4958 u109 109)⟩,⟨⟨(R Z1364 u28 28),(R (R Z5592 u100 100) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u62 (R u56 Z2787 56) 62),Z3874,(R Z5042 u114 114)⟩⟩,⟨⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z5130 u84 84) u100 100) u109 109),(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5806 u107 107) u114 114) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4792 u76 76) u90 90)⟩,⟨⟨(R Z678 u30 30),(R (R Z5252 u100 100) u114 114),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u62 Z2362 62),(R (R (R Z6932 u70 70) u80 80) u82 82),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3452,(R Z4904 u84 84)⟩,⟨⟨(R Z1102 u30 30),(R Z5423 u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u56 (R u52 Z2678 52) 56),(R (R Z7299 u80 80) u98 98),(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,Z3619,Z4984⟩,⟨⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5637 u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u126 (R u117 Z2807 117) 126),Z3879,(R Z5066 u84 84)⟩⟩,⟨⟨⟨Z609,(R (R (R Z5137 u84 84) u100 100) u127 127),Z609,Z609⟩,⟨(R u52 Z1824 52),(R (R (R Z5827 u109 109) u114 114) u127 127),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z4837 u76 76) u127 127)⟩,⟨⟨Z771,(R (R Z5302 u114 114) u127 127),Z771,Z771⟩,⟨Z2404,(R (R Z7054 u74 74) u82 82),Z2404,Z2404⟩,Z3530,(R (R Z4915 u84 84) u114 114)⟩,⟨⟨(R u56 Z1197 56),(R Z5513 u109 109),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 (R u52 Z2684 52) 56),(R (R (R Z7480 u80 80) u104 104) u111 111),(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,Z3739,(R Z4997 u100 100)⟩,⟨⟨(R u126 Z1530 126),(R (R (R Z5681 u100 100) u109 109) u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u56 Z2888 56),Z3883,(R (R Z5081 u84 84) u90 90)⟩⟩,⟨⟨⟨Z653,(R (R Z5170 u84 84) u109 109),Z653,Z653⟩,⟨(R u56 Z2042 56),(R (R (R Z6890 u70 70) u74 74) u88 88),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u126 Z3302 126),(R (R Z4869 u76 76) u107 107)⟩,⟨⟨Z877,(R (R Z5356 u90 90) u100 100),Z877,Z877⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R (R Z7068 u74 74) u80 80) u82 82),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3566,(R Z4939 u90 90)⟩,⟨⟨(R u57 Z1248 57),(R (R Z5560 u109 109) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u117 (R Z2767 u113 113) 117) u125 125),(R (R (R Z7809 u98 98) u104 104) u111 111),(R (R u117 (R Z2767 u113 113) 117) u125 125),(R (R u117 (R Z2767 u113 113) 117) u125 125)⟩,Z3763,(R Z5022 u107 107)⟩,⟨⟨(R u126 Z1542 126),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4742 u76 76) u107 107),(R (R Z5107 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨Z503,(R (R Z5126 u84 84) u127 127),Z503,Z503⟩,⟨Z1566,(R (R (R Z5790 u107 107) u109 109) u114 114),Z1566,Z1566⟩,(R u108 Z3116 108),(R (R (R Z4762 u76 76) u84 84) u114 114)⟩,⟨⟨Z667,(R (R (R Z5182 u84 84) u114 114) u127 127),Z667,Z667⟩,⟨(R u62 Z2351 62),(R (R Z6922 u28 28) u70 70),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3433,(R (R Z4888 u76 76) u127 127)⟩,⟨⟨Z1089,(R (R (R Z5391 u90 90) u109 109) u114 114),Z1089,Z1089⟩,⟨(R (R (R (R Z2663 u99 99) u113 113) u116 116) u123 123),(R (R (R Z7252 u28 28) u75 75) u104 104),(R (R (R (R Z2663 u99 99) u113 113) u116 116) u123 123),(R (R (R (R Z2663 u99 99) u113 113) u116 116) u123 123)⟩,Z3616,(R Z4971 u109 109)⟩,⟨⟨Z1372,(R Z5602 u114 114),Z1372,Z1372⟩,(R u62 Z2790 62),Z3875,(R (R Z5046 u114 114) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),(R (R Z5131 u84 84) u100 100),(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z571 u4 4) u28 28) u44 44)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5817 u109 109) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u62 (R u57 Z3131 57) 62),(R (R (R Z4793 u76 76) u90 90) u114 114)⟩,⟨⟨(R (R (R (R Z700 u70 70) u74 74) u80 80) u110 110),(R Z5278 u107 107),(R (R (R (R Z700 u70 70) u74 74) u80 80) u110 110),(R (R (R (R Z700 u70 70) u74 74) u80 80) u110 110)⟩,⟨(R u62 Z2364 62),(R (R (R Z6936 u28 28) u70 70) u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3454,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R (R Z1126 u70 70) u88 88),(R (R Z5448 u100 100) u114 114),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨(R u56 (R u52 Z2679 52) 56),(R (R Z7300 u80 80) u99 99),(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,Z3620,(R Z4990 u127 127)⟩,⟨⟨(R (R Z1495 u89 89) u125 125),(R (R Z5642 u114 114) u127 127),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R u126 Z2818 126),Z3880,(R (R Z5067 u84 84) u114 114)⟩⟩,⟨⟨⟨(R (R (R (R Z647 u69 69) u73 73) u79 79) u109 109),(R (R Z5158 u84 84) u107 107),(R (R (R (R Z647 u69 69) u73 73) u79 79) u109 109),(R (R (R (R Z647 u69 69) u73 73) u79 79) u109 109)⟩,⟨(R u52 Z1830 52),(R (R Z5842 u114 114) u127 127),(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R (R Z4843 u76 76) u100 100) u114 114)⟩,⟨⟨Z774,(R (R Z5319 u90 90) u109 109),Z774,Z774⟩,⟨Z2407,(R (R Z7058 u28 28) u74 74),Z2407,Z2407⟩,Z3531,(R Z4921 u90 90)⟩,⟨⟨(R u56 Z1200 56),(R Z5525 u100 100),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u56 (R u52 Z2685 52) 56),(R (R (R Z7519 u82 82) u88 88) u111 111),(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩,Z3759,(R Z5004 u109 109)⟩,⟨⟨(R u126 Z1535 126),(R (R (R Z5686 u100 100) u109 109) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u56 (R u52 Z2897 52) 56),Z3885,(R (R (R Z5082 u84 84) u90 90) u114 114)⟩⟩,⟨⟨⟨Z654,(R (R (R Z5171 u84 84) u109 109) u127 127),Z654,Z654⟩,⟨(R u56 Z2044 56),(R (R (R Z6891 u28 28) u70 70) u74 74),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u126 Z3303 126),(R (R (R Z4875 u76 76) u107 107) u127 127)⟩,⟨⟨Z879,(R (R (R Z5357 u90 90) u100 100) u114 114),Z879,Z879⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R (R Z7072 u28 28) u74 74) u80 80),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3569,(R (R Z4944 u90 90) u109 109)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R (R Z5565 u109 109) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2772,(R (R (R Z7824 u99 99) u104 104) u111 111),Z2772,Z2772⟩,Z3830,(R (R Z5028 u107 107) u127 127)⟩,⟨⟨(R u126 Z1546 126),(R Z5725 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z3030 57),(R (R Z4750 u76 76) u127 127),(R Z5108 u84 84)⟩⟩⟩,⟨⟨⟨⟨Z547,(R (R Z5127 u84 84) u100 100),Z547,Z547⟩,⟨Z1580,(R (R Z5796 u107 107) u114 114),Z1580,Z1580⟩,(R (R (R Z3119 u116 116) u122 122) u123 123),(R (R Z4768 u76 76) u90 90)⟩,⟨⟨Z670,(R Z5201 u90 90),Z670,Z670⟩,⟨(R u62 Z2356 62),(R (R Z6924 u70 70) u98 98),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3434,(R (R Z4889 u76 76) u114 114)⟩,⟨⟨Z1092,(R (R Z5397 u90 90) u114 114),Z1092,Z1092⟩,⟨(R u56 (R u52 Z2672 52) 56),(R (R Z7293 u80 80) u82 82),(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,Z3617,(R Z4982 u107 107)⟩,⟨⟨(R (R (R Z1390 u75 75) u89 89) u123 123),(R (R Z5617 u107 107) u109 109),(R (R (R Z1390 u75 75) u89 89) u123 123),(R (R (R Z1390 u75 75) u89 89) u123 123)⟩,(R u62 Z2792 62),Z3876,(R (R Z5061 u84 84) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z5132 u84 84) u100 100) u114 114),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R Z1655 u80 80),(R (R Z5823 u109 109) u114 114),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u62 Z3181 62),(R (R Z4829 u76 76) u107 107)⟩,⟨⟨(R (R (R (R Z704 u70 70) u74 74) u80 80) u110 110),(R (R Z5286 u109 109) u114 114),(R (R (R (R Z704 u70 70) u74 74) u80 80) u110 110),(R (R (R (R Z704 u70 70) u74 74) u80 80) u110 110)⟩,⟨(R u62 Z2368 62),(R (R (R Z6938 u70 70) u80 80) u98 98),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3456,(R (R Z4909 u84 84) u100 100)⟩,⟨⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R Z5473 u107 107) u109 109),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨(R u52 Z2682 52),(R (R (R Z7448 u28 28) u80 80) u104 104),(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z3733,(R Z4995 u100 100)⟩,⟨⟨(R (R Z1496 u89 89) u125 125),(R (R Z5657 u100 100) u114 114),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,Z2825,Z3881,(R (R (R Z5076 u84 84) u90 90) u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z651 u69 69) u73 73) u79 79) u109 109),(R (R (R Z5164 u84 84) u107 107) u127 127),(R (R (R (R Z651 u69 69) u73 73) u79 79) u109 109),(R (R (R (R Z651 u69 69) u73 73) u79 79) u109 109)⟩,⟨(R (R (R (R Z1919 u69 69) u97 97) u103 103) u109 109),(R (R Z6677 u104 104) u111 111),(R (R (R (R Z1919 u69 69) u97 97) u103 103) u109 109),(R (R (R (R Z1919 u69 69) u97 97) u103 103) u109 109)⟩,(R Z3232 u64 64),(R (R Z4853 u76 76) u114 114)⟩,⟨⟨Z777,(R (R Z5332 u90 90) u109 109),Z777,Z777⟩,⟨Z2413,(R (R Z7060 u74 74) u98 98),Z2413,Z2413⟩,Z3534,(R Z4929 u109 109)⟩,⟨⟨(R u57 Z1239 57),(R (R Z5526 u100 100) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u117 Z2761 117),(R (R (R Z7760 u28 28) u104 104) u111 111),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3760,Z5005⟩,⟨⟨(R u126 Z1536 126),(R (R Z5687 u100 100) u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u57 Z2944 57),Z3886,(R (R Z5090 u84 84) u100 100)⟩⟩,⟨⟨⟨Z657,(R (R Z5172 u84 84) u114 114),Z657,Z657⟩,⟨(R u56 Z2047 56),(R (R (R Z6894 u70 70) u74 74) u99 99),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3333,(R (R Z4876 u76 76) u109 109)⟩,⟨⟨Z882,(R (R Z5367 u90 90) u114 114),Z882,Z882⟩,⟨(R Z2478 u64 64),(R (R (R Z7074 u74 74) u80 80) u98 98),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3570,(R Z4945 u90 90)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R Z5566 u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u62 (R u56 Z2783 56) 62),Z3861,(R Z5029 u109 109)⟩,⟨⟨Z1553,(R (R Z5726 u109 109) u114 114),Z1553,Z1553⟩,(R u57 Z3031 57),(R (R Z4751 u76 76) u84 84),(R (R Z5115 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z5129 u84 84) u100 100) u107 107),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5801 u107 107) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4778 u76 76) u114 114)⟩,⟨⟨(R Z675 u30 30),(R Z5214 u109 109),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u62 Z2358 62),(R (R Z6925 u70 70) u99 99),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3437,(R (R (R Z4893 u76 76) u114 114) u127 127)⟩,⟨⟨Z1095,(R (R (R Z5407 u90 90) u114 114) u127 127),Z1095,Z1095⟩,⟨(R u56 (R u52 Z2677 52) 56),(R (R Z7297 u28 28) u80 80),(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,Z3618,(R Z4983 u109 109)⟩,⟨⟨Z1427,(R Z5625 u109 109),Z1427,Z1427⟩,(R u126 (R u117 Z2806 117) 126),Z3878,(R (R Z5065 u84 84) u109 109)⟩⟩,⟨⟨⟨Z599,(R (R Z5136 u84 84) u100 100),Z599,Z599⟩,⟨(R u52 Z1821 52),(R (R Z5826 u109 109) u114 114),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u62 Z3191 62),(R (R Z4830 u76 76) u109 109)⟩,⟨⟨Z770,(R Z5292 u114 114),Z770,Z770⟩,⟨Z2402,(R (R (R Z6939 u70 70) u80 80) u99 99),Z2402,Z2402⟩,Z3458,(R (R Z4913 u84 84) u109 109)⟩,⟨⟨Z1193,(R Z5481 u109 109),Z1193,Z1193⟩,⟨(R u56 (R u52 Z2683 52) 56),(R (R (R Z7465 u80 80) u98 98) u111 111),(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,Z3735,(R (R Z4996 u100 100) u114 114)⟩,⟨⟨(R (R Z1498 u89 89) u125 125),(R (R (R Z5674 u100 100) u107 107) u114 114),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R u56 Z2830 56),Z3882,(R (R (R Z5080 u84 84) u90 90) u109 109)⟩⟩,⟨⟨⟨Z652,(R (R (R Z5166 u84 84) u109 109) u114 114),Z652,Z652⟩,⟨(R (R (R (R Z1976 u70 70) u98 98) u104 104) u110 110),(R (R (R Z6887 u70 70) u74 74) u82 82),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u110 110),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u110 110)⟩,(R Z3234 u64 64),(R (R (R Z4868 u76 76) u107 107) u109 109)⟩,⟨⟨Z875,(R (R Z5344 u90 90) u109 109),Z875,Z875⟩,⟨Z2454,(R (R Z7061 u74 74) u99 99),Z2454,Z2454⟩,Z3564,(R Z4931 u114 114)⟩,⟨⟨(R u57 Z1242 57),(R (R Z5558 u107 107) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u117 (R Z2766 u113 113) 117) u125 125),(R (R (R Z7800 u98 98) u99 99) u111 111),(R (R u117 (R Z2766 u113 113) 117) u125 125),(R (R u117 (R Z2766 u113 113) 117) u125 125)⟩,Z3762,(R (R Z5021 u107 107) u109 109)⟩,⟨⟨(R u126 Z1541 126),(R (R Z5696 u100 100) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4735 u76 76) u90 90),(R (R Z5103 u84 84) u100 100)⟩⟩,⟨⟨⟨Z663,(R (R Z5177 u84 84) u127 127),Z663,Z663⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R (R Z6896 u70 70) u74 74) u104 104),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3337,(R (R (R Z4877 u76 76) u109 109) u114 114)⟩,⟨⟨(R u117 Z1058 117),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R (R Z7075 u74 74) u80 80) u99 99),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3575,(R (R Z4946 u90 90) u114 114)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),(R Z5587 u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u62 (R u56 Z2786 56) 62),Z3873,(R Z5041 u127 127)⟩,⟨⟨Z1557,(R Z5732 u114 114),Z1557,Z1557⟩,(R u57 Z3032 57),(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R Z5118 u84 84) u107 107)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9098 ok9098)
