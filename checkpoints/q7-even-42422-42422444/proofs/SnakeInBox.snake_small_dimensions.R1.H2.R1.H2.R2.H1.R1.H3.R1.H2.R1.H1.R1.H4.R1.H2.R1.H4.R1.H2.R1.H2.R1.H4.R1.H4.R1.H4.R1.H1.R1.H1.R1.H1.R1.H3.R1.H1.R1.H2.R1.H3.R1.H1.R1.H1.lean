import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s45102 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424633) (lf 999895880608120864) (lf 90117)) (node (lf 127005338427555) (lf 85769020932124) (lf 127005338427555) (lf 127005338427555)) (node (lf 99739700883462732043010058) (lf 9371810780636921724982) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324303) (lf 1130525563669954602) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9740205138888510980100) (lf 9060286504) (lf 7453376426261984362564) (lf 9740205138888510980100)) (node (lf 11879702699) (lf 9372062967922403770396) (lf 11879702699) (lf 11879702699)) (node (lf 1531270608053633044) (lf 9150539929242110165056) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114783975) (lf 828743704423596040) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812111379) (lf 112160655638556) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 94562832302124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 1130480481410842632) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178773) (lf 8781532959386884407304) (lf 3178773) (lf 3178773))) (node (node (lf 86322065875085) (lf 16643981384) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 918839882200645684) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 1103489670912180246) (lf 15504023779) (lf 15504023779)) (node (lf 3244363) (lf 828753600833699860) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204357) (lf 112159246352395) (lf 7453376408669798318116) (lf 1204357)) (node (lf 58827026571307) (lf 954848888547131420) (lf 58827026571307) (lf 58827026571307)) (node (lf 14832738507) (lf 105557948629050) (lf 14832738507) (lf 14832738507)) (node (lf 202317723713584) (lf 134704671424600) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1400971) (lf 9060286516) (lf 1400971) (lf 1400971)) (node (lf 62126769446957) (lf 119852807651368) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775721031) (lf 1117004865827602504) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056429) (lf 7453160220494521352200) (lf 2056429) (lf 2056429))) (node (node (lf 10182981046450943836164) (lf 11543199788) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11584834533905444192282) (lf 8486367059599694495788) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101305045) (lf 1130511267736879112) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 7010429357724455305228) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293661) (lf 139652339056726) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505183301) (lf 136347495497780) (lf 55530505183301) (lf 55530505183301)) (node (lf 65427854647335) (lf 1130512368456482842) (lf 65427854647335) (lf 65427854647335)) (node (lf 3178841) (lf 8781532965983954173972) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1409359877) (lf 1138760) (lf 7969876236634862157862) (lf 1409359877)) (node (lf 3288703019) (lf 1035913683047874588) (lf 3288703019) (lf 3288703019)) (node (lf 6375989319) (lf 139646433034298) (lf 6375989319) (lf 6375989319)) (node (lf 2056437) (lf 1103492972668338246) (lf 2056437) (lf 2056437))) (node (node (lf 7527046286980976582794) (lf 9060565050) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1080969475564880044) (lf 981890277923356712) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 135804653068487) (lf 9150548943038434689100) (lf 135804653068487) (lf 135804653068487)) (node (lf 1148555359906676926) (lf 828752500516749320) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 118209782145171) (lf 14362001460) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823350956087) (lf 8855419034664868462636) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913288357932668993614) (lf 1130496974353940492) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3260715) (lf 891789696731185164) (lf 3260715) (lf 3260715))) (node (node (lf 12013854883) (lf 819740897712603164) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276964839556) (lf 1144030862041055284) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9076870067985174806694) (lf 138004682096672) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473761) (lf 7305658333195195957270) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221666949) (lf 864776894657298439) (lf 7453376415266868084784) (lf 13221666949)) (node (lf 792728653582860428) (lf 9371900838335818137628) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 123152416636986) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 630578716770140168) (lf 2007253) (lf 2007253))) (node (node (lf 783713206245867654) (lf 119853881704455) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 34638307581975) (lf 94562832252972) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 9371981935014948159574) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 828759097586614280) (lf 3211529) (lf 3211529))) (node (node (lf 120407060603027) (lf 15033172026) (lf 120407060603027) (lf 120407060603027)) (node (lf 1144019871287656622) (lf 100062672109620) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1843297) (lf 1130500273425743892) (lf 1843297) (lf 1843297)) (node (lf 3309887) (lf 8191327223218675843084) (lf 3309887) (lf 3309887))) (node (node (lf 94569074278532) (lf 8043555121041219354652) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035945575395639430) (lf 1144040757645852724) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177933) (lf 1130507971215212582) (lf 16175177933) (lf 16175177933)) (node (lf 3506539) (lf 882790193923620890) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 155655) (lf 3187075) (lf 972885277557686304) (lf 155655)) (node (lf 1035923583015338118) (lf 819740897981153308) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410282221763) (lf 8265096208204882935862) (lf 120410282221763) (lf 120410282221763)) (node (lf 110621361578709332299202606) (lf 1103489672657010736) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 79174032212100) (lf 123154362794024) (lf 7969903274725300846660) (lf 79174032212100)) (node (lf 11745452199) (lf 963864884028997672) (lf 11745452199) (lf 11745452199)) (node (lf 121510330785989) (lf 8855419045659984740416) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781943) (lf 7453151213295266594824) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 131951865233436) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 1008900880973905964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558295504352788506) (lf 1130485978969063432) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211543) (lf 7969903241739952013320) (lf 3211543) (lf 3211543))) (node (node (lf 120956816408724) (lf 139651667968076) (lf 120956816408724) (lf 120956816408724)) (node (lf 14161584323) (lf 1035933474257109044) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 1130514567211335702) (lf 15504007331) (lf 15504007331)) (node (lf 3375437) (lf 8191102047635353419796) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1204359) (lf 10470088732) (lf 7969759143044550311974) (lf 1204359)) (node (lf 58827831861283) (lf 1080949679992553500) (lf 58827831861283) (lf 58827831861283)) (node (lf 121509793849485) (lf 1008911876090232890) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194289) (lf 1130511271360757822) (lf 16175194289) (lf 16175194289))) (node (node (lf 42334217805837) (lf 100059450884107) (lf 42334217805837) (lf 42334217805837)) (node (lf 91880723694654925561987088) (lf 139646432870440) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641372183) (lf 117654858416200) (lf 52232641372183) (lf 52232641372183)) (node (lf 137455329968348) (lf 828747002958528520) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 954848892909928580) (lf 117659287601196) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 483357) (lf 1008900880974020652) (lf 483357) (lf 483357)) (node (lf 14832803997) (lf 1103500665089097736) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 7969660049559096819724) (lf 3195173) (lf 3195173))) (node (node (lf 1297089473536073744) (lf 139652607492186) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 97926090784102505085681668) (lf 981896874993221684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911075) (lf 137999715434528) (lf 16040911075) (lf 16040911075)) (node (lf 3391835) (lf 8781541973183208931348) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483134469) (lf 14630838362) (lf 7969786166841337839658) (lf 2483134469)) (node (lf 3288703013) (lf 1144000075715379228) (lf 3288703013) (lf 3288703013)) (node (lf 15101173905) (lf 1144026463994478650) (lf 15101173905) (lf 15101173905)) (node (lf 2023651) (lf 1103503967784779846) (lf 2023651) (lf 2023651))) (node (node (lf 385035) (lf 105562176553024) (lf 385035) (lf 385035)) (node (lf 1080969475564863632) (lf 7114129448) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9076798002144061571270) (lf 9372062994310682837068) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3219847) (lf 6272640657369000624136) (lf 3219847) (lf 3219847))) (node (node (lf 963870386419851398) (lf 15435874356) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11732417495893935570990) (lf 9371981911925203976236) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 123710025195679) (lf 1130511268005314572) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211569) (lf 7305658327697637818380) (lf 3211569) (lf 3211569))) (node (node (lf 8338730055520019054755) (lf 954848888546983964) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151028807) (lf 1008926169741606964) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712081637) (lf 138001058660388) (lf 16712081637) (lf 16712081637)) (node (lf 3391845) (lf 7969786155846221561878) (lf 3391845) (lf 3391845)))) (node (node (node (lf 73735) (lf 1026906486007955484) (lf 972885284000301124) (lf 73735)) (node (lf 1062946280693858444) (lf 981870487788011548) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916691) (lf 1080990361923141690) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 828739306377019400) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473613) (lf 1117015861950873696) (lf 3288473613) (lf 3288473613)) (node (lf 11437512780695877238806) (lf 981879282806980652) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769417) (lf 8855473103149164445786) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 8191147077034557440008) (lf 3178765) (lf 3178765))) (node (node (lf 981870491076804746) (lf 16107044922) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1144019320927797406) (lf 4832313396) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 193520556818464) (lf 1130512368053829652) (lf 193520556818464) (lf 193520556818464)) (node (lf 3195205) (lf 7969669061156398088212) (lf 3195205) (lf 3195205))) (node (node (lf 1026915284114751620) (lf 8855211860285916020764) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 864791188308705334) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906480301) (lf 1130514568285077542) (lf 15906480301) (lf 15906480301)) (node (lf 3375473) (lf 7969885237237047148570) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 828753601907441700) (lf 286731)) (node (lf 26940786663461) (lf 8043600157037493141532) (lf 26940786663461) (lf 26940786663461)) (node (lf 981896882577490058) (lf 8855419040162426601526) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 140203907735727) (lf 1130514568956166192) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9664798852) (lf 136348502523944) (lf 8191264204709729747014) (lf 9664798852)) (node (lf 16040452263) (lf 1116987273641295912) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 1035933474525855808) (lf 119311307415701) (lf 119311307415701)) (node (lf 206716307161176) (lf 5682272789415183171592) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013723795) (lf 426024) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 1080958476085575724) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029675162) (lf 1103473177297993736) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326231) (lf 5534689831825006821388) (lf 3326231) (lf 3326231))) (node (node (lf 10671579287) (lf 14227947604) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 112155286896692) (lf 15235342531) (lf 15235342531)) (node (lf 195719848296484) (lf 1130493676758532122) (lf 195719848296484) (lf 195719848296484)) (node (lf 3490125) (lf 7305703368091958116372) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335435) (lf 425991) (lf 882806693175001126) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 8043645193033766928412) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758931085) (lf 1116998268757737530) (lf 13758931085) (lf 13758931085)) (node (lf 16175177905) (lf 1130525565012131902) (lf 16175177905) (lf 16175177905))) (node (node (lf 95118293082253) (lf 105557411708935) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751783085) (lf 105557411708968) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311441748167) (lf 1144034160575987784) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720444884563640382) (lf 747672307484590088) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 116558702747780) (lf 136350985551916) (lf 116558702747780) (lf 116558702747780)) (node (lf 434221) (lf 8265096202707324796972) (lf 434221) (lf 434221)) (node (lf 69825498701915) (lf 1130534357481406472) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 7231799293808627335180) (lf 3227943) (lf 3227943))) (node (node (lf 2886000675) (lf 139653278580836) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 1080976068271767604) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911047) (lf 16845832224) (lf 16040911047) (lf 16040911047)) (node (lf 3162463) (lf 101165136347158) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9463472261) (lf 15436144742) (lf 7305793452179133595690) (lf 9463472261)) (node (lf 97318390292645) (lf 918820093004709916) (lf 97318390292645) (lf 97318390292645)) (node (lf 15034056848) (lf 117654858416186) (lf 15034056848) (lf 15034056848)) (node (lf 2056403) (lf 1130522267282505802) (lf 2056403) (lf 2056403))) (node (node (lf 1187975) (lf 1008922873824018516) (lf 1187975) (lf 1187975)) (node (lf 3959840803) (lf 125351439925288) (lf 3959840803) (lf 3959840803)) (node (lf 9076798002144061472918) (lf 9150593983432754987092) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3285391) (lf 7305658325498614562824) (lf 3285391) (lf 3285391))) (node (node (lf 50029725442067) (lf 17046683700) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691372719) (lf 9372062976718496792620) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202699612375) (lf 1130525561656688652) (lf 140202699612375) (lf 140202699612375)) (node (lf 3391797) (lf 7969786150348663422988) (lf 3391797) (lf 3391797))) (node (node (lf 55528357437477) (lf 1080949679992406044) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821732469624815622) (lf 1144034160575987764) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16644964580) (lf 1130512369127571492) (lf 16644964580) (lf 16644964580)) (node (lf 3359079) (lf 7305793441184017317910) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1122439) (lf 94560953106439) (lf 999907981276201030) (lf 1122439)) (node (lf 4228259887) (lf 8855446047466539712540) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 136347495776314) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 8190984947447971807240) (lf 8523800631) (lf 8523800631))) (node (node (lf 9731940489) (lf 1144040757645852683) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091751) (lf 94565113954348) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930391) (lf 1144034160576118874) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293453) (lf 972878683709308936) (lf 3293453) (lf 3293453))) (node (node (lf 18143888236557) (lf 139650862661696) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 123151745237044) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321433) (lf 1130488178931875862) (lf 15101321433) (lf 15101321433)) (node (lf 3260743) (lf 7969687075554907602964) (lf 3260743) (lf 3260743))) (node (node (lf 30239724216359) (lf 864776894657495068) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 1008906378532044854) (lf 1663051) (lf 1663051)) (node (lf 62129856929871) (lf 1130534359494672422) (lf 62129856929871) (lf 62129856929871)) (node (lf 3482023) (lf 101166210138144) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548899) (lf 3539327) (lf 7231916400593078714404) (lf 548899)) (node (lf 1333091880732508196) (lf 8855256896282189807644) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 182524098199620) (lf 8855473083357955145782) (lf 182524098199620) (lf 182524098199620)) (node (lf 1144046262788341934) (lf 138001461477438) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 352267) (lf 963864887317676076) (lf 8191327257303536304202) (lf 352267)) (node (lf 26941189365801) (lf 4832264232) (lf 26941189365801) (lf 26941189365801)) (node (lf 9002984002601856041108) (lf 1080969471202246720) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16711884985) (lf 6493929528659879837704) (lf 16711884985) (lf 16711884985))) (node (node (lf 1220629) (lf 868392) (lf 1220629) (lf 1220629)) (node (lf 4228341803) (lf 7822284272944942678060) (lf 4228341803) (lf 4228341803)) (node (lf 15101305051) (lf 134702523547656) (lf 15101305051) (lf 15101305051)) (node (lf 3277083) (lf 6124985642184786214924) (lf 3277083) (lf 3277083))) (node (node (lf 14966579351) (lf 119861129461846) (lf 14966579351) (lf 14966579351)) (node (lf 42336097181763) (lf 123151745351732) (lf 42336097181763) (lf 42336097181763)) (node (lf 15369543845) (lf 138001058578458) (lf 15369543845) (lf 15369543845)) (node (lf 3473749) (lf 7305793440084505690132) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597603) (lf 475147) (lf 999900283486847014) (lf 1597603)) (node (lf 94569476931722) (lf 954848888547246108) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854107422429315212) (lf 119852807815226) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 1103500669115629636) (lf 811091) (lf 811091))) (node (node (lf 112711552966797) (lf 119856096297018) (lf 112711552966797) (lf 112711552966797)) (node (lf 132504104607917) (lf 126450682773544) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441649815) (lf 1144037459110920264) (lf 119311441649815) (lf 119311441649815)) (node (lf 140203773386943) (lf 972852292208558088) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10256777044238822162438) (lf 12885426228) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35738356244535) (lf 9371909854331165917228) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451407) (lf 1130488178260787212) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408169) (lf 7305604284502109274124) (lf 3408169) (lf 3408169))) (node (node (lf 11476967587) (lf 17046683754) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276964839618) (lf 1008922871206674484) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15503777959) (lf 138001997414432) (lf 15503777959) (lf 15503777959)) (node (lf 3342687) (lf 7231862349700968775702) (lf 3342687) (lf 3342687)))) (node (node (node (lf 10000375941) (lf 85770966990876) (lf 972878686393663536) (lf 10000375941)) (node (lf 97318390243469) (lf 8043735265026314502172) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1080983764853276730) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 1130534363252768862) (lf 1728691) (lf 1728691))) (node (node (lf 1433739) (lf 1035945568885194763) (lf 1433739) (lf 1433739)) (node (lf 3557072917) (lf 139646433312808) (lf 3557072917) (lf 3557072917)) (node (lf 48934106603593) (lf 981902373625217110) (lf 48934106603593) (lf 48934106603593)) (node (lf 3482023) (lf 6494019600652427411464) (lf 3482023) (lf 3482023))) (node (node (lf 10404368996933625331722) (lf 13690830906) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 140200686117023) (lf 954863182198259764) (lf 140200686117023) (lf 140200686117023)) (node (lf 1008928926708973726) (lf 137998641659924) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3391803) (lf 7969876222341210996748) (lf 3391803) (lf 3391803))) (node (node (lf 88255274378863047984037892) (lf 774704902646890524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117661100425350) (lf 1144037459110920244) (lf 117661100425350) (lf 117661100425350)) (node (lf 1630363545428901930) (lf 1130496976098770982) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3359083) (lf 7969885235038023893014) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1122313) (lf 3489988615) (lf 1071975470918910040) (lf 1122313)) (node (lf 7449468971) (lf 1080949679992946716) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 963875879145504832) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114800375) (lf 666607513789169672) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187977) (lf 94568469331996) (lf 1187977) (lf 1187977)) (node (lf 135802102669479) (lf 819749694074175532) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354006221012) (lf 1080987063388291168) (lf 136354006221012) (lf 136354006221012)) (node (lf 3244303) (lf 7305793433487435923464) (lf 3244303) (lf 3244303))) (node (node (lf 18143888187405) (lf 14630469704) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953567408) (lf 131948912001076) (lf 12953567408) (lf 12953567408)) (node (lf 6913040483) (lf 1130496975025029142) (lf 6913040483) (lf 6913040483)) (node (lf 3457353) (lf 972858889278324756) (lf 3457353) (lf 3457353))) (node (node (lf 88859811084653856798556166) (lf 963856087936040988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829040083011) (lf 1144014369366425654) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129856897071) (lf 1130511270018580522) (lf 62129856897071) (lf 62129856897071)) (node (lf 3424627) (lf 999890383049900064) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 108863999754272) (lf 155653)) (node (lf 127005875298467) (lf 1080949679992504348) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 954863182198407222) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324271) (lf 1130534359763107882) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 79791760605864921497911300) (lf 9328721960) (lf 7969885260326791331908) (lf 79791760605864921497911300)) (node (lf 11879702695) (lf 94561490010152) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522401300) (lf 8265105220901695832128) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 17114783959) (lf 7010429355525432049672) (lf 17114783959) (lf 17114783959))) (node (node (lf 1812127763) (lf 116558702215196) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 918828887084318764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275530) (lf 1103463281693196296) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195157) (lf 7453376393276635529224) (lf 3195157) (lf 3195157))) (node (node (lf 121506572230805) (lf 17046683720) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033746499) (lf 954868679756480564) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 1130511268676403222) (lf 15369789635) (lf 15369789635)) (node (lf 3260747) (lf 7231871355800711905300) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335429) (lf 117656804573195) (lf 7969885242734605287460) (lf 1335429)) (node (lf 58827831877675) (lf 981870486714007580) (lf 58827831877675) (lf 58827831877675)) (node (lf 15906480331) (lf 918839882200645690) (lf 15906480331) (lf 15906480331)) (node (lf 202317723713584) (lf 138003206307928) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1663115) (lf 112155286732807) (lf 1663115) (lf 1663115)) (node (lf 35737416572945) (lf 123151745187880) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232775720983) (lf 1008922871206674504) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056413) (lf 7969669054559328321544) (lf 2056413) (lf 2056413))) (node (node (lf 117108525670547) (lf 105564659515436) (lf 117108525670547) (lf 117108525670547)) (node (lf 532539) (lf 864785693569187884) (lf 532539) (lf 532539)) (node (lf 15101305037) (lf 1103490769484300296) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 7231790286609372577804) (lf 3244321) (lf 3244321))) (node (node (lf 1297071879269613584) (lf 123159932829786) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 55531042054213) (lf 139646433034292) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012121219142) (lf 1130514567479771162) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3227993) (lf 7453376399873705295892) (lf 3227993) (lf 3227993)))) (node (node (node (lf 2483101701) (lf 13691314252) (lf 8191237165519779430438) (lf 2483101701)) (node (lf 26941055131661) (lf 85769021095964) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 981896874993221690) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 1130514570432561222) (lf 2007251) (lf 2007251))) (node (node (lf 7527046286980775231620) (lf 9329000506) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1080961229026328720) (lf 105560230330408) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122609976533143) (lf 8855419052257054507084) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162371) (lf 7231862342004387381256) (lf 3162371) (lf 3162371))) (node (node (lf 819742003734659206) (lf 14630469684) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956079) (lf 9150566939844758159404) (lf 69823350956079) (lf 69823350956079)) (node (lf 12913288357382577635406) (lf 1130500272888872972) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3309867) (lf 999876089398689804) (lf 3309867) (lf 3309867))) (node (node (lf 15235080355) (lf 85765799608348) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 117654858416180) (lf 1630279) (lf 1630279)) (node (lf 16175128805) (lf 1130494776941264932) (lf 16175128805) (lf 16175128805)) (node (lf 3490145) (lf 7969741119849947774998) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221798021) (lf 954848891969896476) (lf 7969885249331675054128) (lf 13221798021)) (node (lf 1062946280693907620) (lf 8855401011470265925660) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430150867) (lf 1117015860944044090) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 6051162634893771505672) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 119856096428122) (lf 1187857) (lf 1187857)) (node (lf 65425170161703) (lf 918828887084269612) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287332425) (lf 1117010363385987158) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227913) (lf 7231916385199915925512) (lf 3227913) (lf 3227913))) (node (node (lf 711654513434574986) (lf 15301640250) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1144019871287656606) (lf 1080963973643681844) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 53332690018337) (lf 1130507970007253012) (lf 53332690018337) (lf 53332690018337)) (node (lf 3350935) (lf 8781623033578455236620) (lf 3350935) (lf 3350935))) (node (node (lf 125355869642914) (lf 8264916049926136627228) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166964805) (lf 136347495776308) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177901) (lf 1130511269750145062) (lf 16175177901) (lf 16175177901)) (node (lf 3162479) (lf 891797393312579610) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 286727) (lf 3219847) (lf 999906875724562464) (lf 286727)) (node (lf 1035927981061849222) (lf 819740898920677404) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981896882577490058) (lf 9150539923744552026166) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 110621361574202983892762670) (lf 1130511270421233712) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 79174032212100) (lf 126452897726504) (lf 8191327254005001420868) (lf 79174032212100)) (node (lf 12819226795) (lf 981879282806915112) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 9150566950839874437184) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 7969660047360073564168) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 136349911810076) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1026915279751823404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 1130488177992351752) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227927) (lf 8191264170624869285896) (lf 3227927) (lf 3227927))) (node (node (lf 120956816408716) (lf 117661971955796) (lf 120956816408716) (lf 120956816408716)) (node (lf 15235326147) (lf 105560230330420) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 1130525562327777302) (lf 1876069) (lf 1876069)) (node (lf 3391821) (lf 7231889370199221420052) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335431) (lf 10470121500) (lf 828759099599880230) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 1116978477548388380) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871693) (lf 1035933474257109050) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194289) (lf 1130512370872401982) (lf 16175194289) (lf 16175194289))) (node (node (lf 80999653353768227677749252) (lf 100064886734902) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494582086001678942224) (lf 100059450884136) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 65426780905495) (lf 1117010363385823304) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 7231817306008113594376) (lf 2089087) (lf 2089087))) (node (node (lf 116558702747794) (lf 119858310889516) (lf 116558702747794) (lf 116558702747794)) (node (lf 532533) (lf 1116987273641525292) (lf 532533) (lf 532533)) (node (lf 14832738461) (lf 1130522262853320712) (lf 14832738461) (lf 14832738461)) (node (lf 3227941) (lf 8191020978444014092300) (lf 3227941) (lf 3227941))) (node (node (lf 1335331) (lf 15033253984) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 1008918473160097844) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007367) (lf 137999849668640) (lf 15504007367) (lf 15504007367)) (node (lf 3440987) (lf 8191264177221939052564) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630618117) (lf 15033491552) (lf 882806693443436586) (lf 4630618117)) (node (lf 26941055082509) (lf 7822338307344378200092) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174915729) (lf 1008922871206674490) (lf 16174915729) (lf 16174915729)) (node (lf 2023635) (lf 1130525565549002822) (lf 2023635) (lf 2023635))) (node (node (lf 647215) (lf 1144019866924613643) (lf 647215) (lf 647215)) (node (lf 3691421747) (lf 1035947767908483112) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 8265105231896812109908) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227907) (lf 6494001586253917896712) (lf 3227907) (lf 3227907))) (node (node (lf 7896026205551422750854) (lf 868404) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11732696719620923932718) (lf 1116987273641803820) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 140202833862871) (lf 1103490769752735756) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244337) (lf 7969759128750899150860) (lf 3244337) (lf 3244337))) (node (node (lf 1351717) (lf 981870486713860124) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 1035947767908483124) (lf 56630687899719) (lf 56630687899719)) (node (lf 16108011748) (lf 1130507971080994852) (lf 16108011748) (lf 16108011748)) (node (lf 3424613) (lf 882806692101259286) (lf 3424613) (lf 3424613)))) (node (node (node (lf 188423) (lf 1035913685531148316) (lf 999906881764573252) (lf 188423)) (node (lf 1433647) (lf 8855419025868775440412) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 1117019159478976570) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 7231754255613330292744) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731785) (lf 1117019160485757030) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091763) (lf 1008900880973856812) (lf 105015777091763) (lf 105015777091763)) (node (lf 12691792317210438565960) (lf 9371981937213971415130) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3195149) (lf 855785093397463048) (lf 3195149) (lf 3195149))) (node (node (lf 981871590588432522) (lf 16643981370) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1581121) (lf 112155286782004) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315872) (lf 1130514567077117972) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162439) (lf 8191029990041315360788) (lf 3162439) (lf 3162439))) (node (node (lf 125355869642884) (lf 9371720694350722990108) (lf 125355869642884) (lf 125355869642884)) (node (lf 1477229061188665412) (lf 918834384642457654) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1957999) (lf 1103500667102363686) (lf 1957999) (lf 1957999)) (node (lf 3408241) (lf 747687700647411744) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548875) (lf 3408255) (lf 7969741127546529169444) (lf 548875)) (node (lf 22542605918217) (lf 8264961085922410414108) (lf 22542605918217) (lf 22542605918217)) (node (lf 119860392116362) (lf 9371927874227233570870) (lf 119860392116362) (lf 119860392116362)) (node (lf 139654084813030) (lf 1130522265537675312) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 1138699) (lf 94567328546860) (lf 8781560015069509140550) (lf 1138699)) (node (lf 16040583343) (lf 1144008871808172072) (lf 16040583343) (lf 16040583343)) (node (lf 121510330671253) (lf 8855473088855513284672) (lf 121510330671253) (lf 121510330671253)) (node (lf 25233924214) (lf 675614713043927048) (lf 25233924214) (lf 25233924214))) (node (node (lf 14161207443) (lf 475176) (lf 14161207443) (lf 14161207443)) (node (lf 16644513974) (lf 1116987273641410604) (lf 16644513974) (lf 16644513974)) (node (lf 9224371956933029609626) (lf 1130494775062216712) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162395) (lf 5682263784414951669772) (lf 3162395) (lf 3162395))) (node (node (lf 12819095707) (lf 131955623329876) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 116553870278708) (lf 14161633475) (lf 14161633475)) (node (lf 15369789637) (lf 1130494776270176282) (lf 15369789637) (lf 15369789637)) (node (lf 3375445) (lf 7969786154746709934100) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597579) (lf 1105972) (lf 891813892429758502) (lf 1597579)) (node (lf 783720904639398026) (lf 864776897476165660) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14832738445) (lf 1144019866924613690) (lf 14832738445) (lf 14832738445)) (node (lf 1974449) (lf 1130534361105285182) (lf 1974449) (lf 1974449))) (node (node (lf 112710479126669) (lf 105557411708939) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030849709) (lf 4832313384) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881991) (lf 123152416637000) (lf 122610110881991) (lf 122610110881991)) (node (lf 1720444884563509310) (lf 101164196823048) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1237015) (lf 139649520484396) (lf 1237015) (lf 1237015)) (node (lf 434205) (lf 9150539918246993887276) (lf 434205) (lf 434205)) (node (lf 69825498701911) (lf 1103463281961631756) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260711) (lf 7969669056758351577100) (lf 3260711) (lf 3260711))) (node (node (lf 3422871587) (lf 15435907174) (lf 3422871587) (lf 3422871587)) (node (lf 125908377247941) (lf 1117004865827602484) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 138001460477984) (lf 16040911015) (lf 16040911015)) (node (lf 3211615) (lf 882787994900365334) (lf 3211615) (lf 3211615)))) (node (node (node (lf 10000343173) (lf 16107233392) (lf 7969876238833885413418) (lf 10000343173)) (node (lf 97318390292621) (lf 8855355975473992138780) (lf 97318390292621) (lf 97318390292621)) (node (lf 16107798672) (lf 1144031961552699450) (lf 16107798672) (lf 16107798672)) (node (lf 2056371) (lf 1130525565817438282) (lf 2056371) (lf 2056371))) (node (node (lf 1302673) (lf 1117009264881107028) (lf 1302673) (lf 1302673)) (node (lf 12282388643) (lf 126450951569448) (lf 12282388643) (lf 12282388643)) (node (lf 9076798001593970114710) (lf 9371954912317672259668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293443) (lf 7969741112153366380552) (lf 3293443) (lf 3293443))) (node (node (lf 50031738724379) (lf 12214288438) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372703) (lf 100059450884148) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245099679) (lf 1130534357749841932) (lf 122610245099679) (lf 122610245099679)) (node (lf 3359031) (lf 891813890684928012) (lf 3359031) (lf 3359031))) (node (node (lf 55528894308389) (lf 774704901304713244) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768226848774) (lf 123152416636980) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076604459) (lf 1130514568150859812) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408231) (lf 7453367393773962166294) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1237127) (lf 94567060045864) (lf 1071965575314260038) (lf 1237127)) (node (lf 7449485359) (lf 1035913683316555804) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 139646433312826) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 8781280757807751200776) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 136348770959466) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 1080958476085526572) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930389) (lf 9372026973210245202010) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326221) (lf 999900281473581064) (lf 3326221) (lf 3326221))) (node (node (lf 2214830107) (lf 13690830920) (lf 2214830107) (lf 2214830107)) (node (lf 106115691389105) (lf 125351036928052) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305049) (lf 137998775877654) (lf 15101305049) (lf 15101305049)) (node (lf 3293511) (lf 8191048004439824875540) (lf 3293511) (lf 3293511))) (node (node (lf 56628540153895) (lf 85766739230748) (lf 56628540153895) (lf 56628540153895)) (node (lf 50033081294923) (lf 1035927976698921014) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856929839) (lf 1130500274902138922) (lf 62129856929839) (lf 62129856929839)) (node (lf 3506545) (lf 882796790993436704) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105931) (lf 7969786163542802956324) (lf 77978150488493595035746308)) (node (lf 1333088032240467976) (lf 864776894657544220) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 182524098199564) (lf 9371981917422762115126) (lf 182524098199564) (lf 182524098199564)) (node (lf 139654017630382) (lf 134703329247300) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 614411) (lf 981879282806915079) (lf 8781623067663315697738) (lf 614411)) (node (lf 35737416622121) (lf 112155286732840) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002017000365523092) (lf 1116998268758081600) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521802424) (lf 828744803935240200) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 46732801187861) (lf 16643981352) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341787) (lf 7896071249239915102252) (lf 4228341787) (lf 4228341787)) (node (lf 14832853205) (lf 138001058430984) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 6272559594774731063308) (lf 3293467) (lf 3293467))) (node (node (lf 14966841503) (lf 123159664394326) (lf 14966841503) (lf 14966841503)) (node (lf 46734143692867) (lf 126450682888244) (lf 46734143692867) (lf 46734143692867)) (node (lf 9003074083391570215076) (lf 1130507970409906202) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490133) (lf 7453367392674450538516) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7158066364012550996100) (lf 1138746) (lf 1071957877524906022) (lf 7158066364012550996100)) (node (lf 95668988559498) (lf 963856087936204828) (lf 95668988559498) (lf 95668988559498)) (node (lf 5302214727) (lf 123151745351738) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 1130522266879852612) (lf 811059) (lf 811059))) (node (node (lf 6346382602072256233604) (lf 126452897726522) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132503030833297) (lf 7114014760) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631495) (lf 136347495776328) (lf 122609976631495) (lf 122609976631495)) (node (lf 1148555360443678942) (lf 999873890375434248) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1252047979033059334) (lf 589876) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 35738356244527) (lf 8265123224305089069100) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913153249393756520526) (lf 137998104789004) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3162411) (lf 8781343810401557757964) (lf 3162411) (lf 3162411))) (node (node (lf 12013838499) (lf 139654620758136) (lf 12013838499) (lf 12013838499)) (node (lf 954875284410613892) (lf 116555346772020) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407143526599) (lf 138002265882656) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375457) (lf 7969732112650693017622) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074117765) (lf 774704907143184412) (lf 7305793455477668479024) (lf 11074117765)) (node (lf 130304007577765) (lf 8486457122796149047324) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 1117012562409111610) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 5460866824533992112136) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302663) (lf 1117010364392734806) (lf 1302663) (lf 1302663)) (node (lf 1387137825643986964) (lf 819749693805723692) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882133) (lf 9150566962934502342742) (lf 66526426882133) (lf 66526426882133)) (node (lf 3514795) (lf 7305676339897124077576) (lf 3514795) (lf 3514795))) (node (node (lf 10404369013426366930954) (lf 14227767354) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 140200551833775) (lf 981884780365135924) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144037465621479582) (lf 1130493676355878932) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162431) (lf 7453376395475658784780) (lf 3162431) (lf 3162431))) (node (node (lf 88255274414894044026257412) (lf 7527046286976412385308) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 126457193447558) (lf 125351439925300) (lf 126457193447558) (lf 126457193447558)) (node (lf 1630361895557480490) (lf 1130500274633703462) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391851) (lf 8781623039076013375510) (lf 3391851) (lf 3391851)))) (node (node (node (lf 40134925950981) (lf 3489988619) (lf 7305793463174249873470) (lf 40134925950981)) (node (lf 4228243495) (lf 1116978477548781596) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522516036) (lf 1008911876090298432) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130791) (lf 6051198663690790535176) (lf 16712130791) (lf 16712130791))) (node (node (lf 1450129) (lf 10469408796) (lf 1450129) (lf 1450129)) (node (lf 100617327796375) (lf 7084369473998944649260) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354476007638) (lf 1117015860944126048) (lf 136354476007638) (lf 136354476007638)) (node (lf 3260687) (lf 7453367386077380771848) (lf 3260687) (lf 3260687))) (node (node (lf 2214830101) (lf 15033172040) (lf 2214830101) (lf 2214830101)) (node (lf 12953518256) (lf 136347495383092) (lf 12953518256) (lf 12953518256)) (node (lf 7181475939) (lf 1130500273559961622) (lf 7181475939) (lf 7181475939)) (node (lf 3490121) (lf 999880487445200916) (lf 3490121) (lf 3490121))) (node (node (lf 88859811120682653817520134) (lf 981870486713958428) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829979623499) (lf 8043645207327418089526) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574799) (lf 1130512369530224682) (lf 69826572574799) (lf 69826572574799)) (node (lf 3252619) (lf 891806189405683744) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 891817184522125344) (lf 286725)) (node (lf 127005875364007) (lf 1116978477548339228) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385855918090) (lf 1008906378532159542) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438291535) (lf 138001058758704) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9740205152083120300038) (lf 116557292929064) (lf 8191246189211708604484) (lf 9740205152083120300038)) (node (lf 12819243183) (lf 94561892663336) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530437) (lf 9150548936441364922432) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783927) (lf 7231790284410349322248) (lf 17114783927) (lf 17114783927))) (node (node (lf 5570224147) (lf 119857237147676) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651925142) (lf 954857684640153644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275482) (lf 1130484879457419272) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227925) (lf 7969885227341442498568) (lf 3227925) (lf 3227925))) (node (node (lf 121506572181645) (lf 116561923440716) (lf 121506572181645) (lf 121506572181645)) (node (lf 13356277955) (lf 981890277923356724) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 1103490770423824406) (lf 15369789603) (lf 15369789603)) (node (lf 3293515) (lf 7305658332095684329492) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597573) (lf 123154362793995) (lf 8781623046772594769956) (lf 1597573)) (node (lf 32438747488291) (lf 1008892084880883740) (lf 32438747488291) (lf 32438747488291)) (node (lf 13758980237) (lf 954868679756480570) (lf 13758980237) (lf 13758980237)) (node (lf 24696987696) (lf 138003608961118) (lf 24696987696) (lf 24696987696))) (node (node (lf 1155085) (lf 126450682724363) (lf 1155085) (lf 1155085)) (node (lf 62126769446953) (lf 7113965608) (lf 62126769446953) (lf 62126769446953)) (node (lf 48934106488855) (lf 116555346772040) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007261) (lf 8191029983444245594120) (lf 2007261) (lf 2007261))) (node (node (lf 117108525670533) (lf 11543314476) (lf 117108525670533) (lf 117108525670533)) (node (lf 483381) (lf 9150449846254446313516) (lf 483381) (lf 483381)) (node (lf 15101304989) (lf 1130512367248523272) (lf 15101304989) (lf 15101304989)) (node (lf 3277089) (lf 7305577262904345001996) (lf 3277089) (lf 3277089))) (node (node (lf 1297089471455658000) (lf 14630600794) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 55530236715013) (lf 954875276826345524) (lf 55530236715013) (lf 55530236715013)) (node (lf 13208400242012121219110) (lf 1130525562596212762) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3277145) (lf 7969885233938512265236) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630585349) (lf 14228185172) (lf 7969885243834116915238) (lf 4630585349)) (node (lf 3020251173) (lf 1080949679992668188) (lf 3020251173) (lf 3020251173)) (node (lf 7449862223) (lf 112157300195386) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 1103500669249847366) (lf 2007219) (lf 2007219))) (node (node (lf 385041) (lf 139647037456442) (lf 385041) (lf 385041)) (node (lf 8855301943827497320592) (lf 1080969471201902632) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135804653068439) (lf 9150593979034708475980) (lf 135804653068439) (lf 135804653068439)) (node (lf 3187075) (lf 7305649318299359805448) (lf 3187075) (lf 3187075))) (node (node (lf 963857191810515078) (lf 15033172020) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638576148527) (lf 9150593961442522431532) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025195735) (lf 138001058463756) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326251) (lf 7969732107153134878732) (lf 3326251) (lf 3326251))) (node (node (lf 12013887651) (lf 85766739132444) (lf 12013887651) (lf 12013887651)) (node (lf 47833655337027) (lf 1117010363385823284) (lf 47833655337027) (lf 47833655337027)) (node (lf 16711999717) (lf 1130496975964553252) (lf 16711999717) (lf 16711999717)) (node (lf 3514795) (lf 7231916392896497319958) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 981870489734168604) (lf 8191327243009885143088) (lf 7231862348606289805445)) (node (lf 1062946280693907596) (lf 9150548916650155622428) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698586323) (lf 1144037459110920250) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 6124949611188743929864) (lf 8523817079) (lf 8523817079))) (node (node (lf 1140957193) (lf 1144034161180262490) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 954857684640104492) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769429) (lf 9150593986731289870426) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260681) (lf 7305703361494888349704) (lf 3260681) (lf 3260681))) (node (node (lf 8043492070650799079562) (lf 15435874362) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1144019871287591070) (lf 1144014369366392884) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 193520556818520) (lf 1103489670777962516) (lf 193520556818520) (lf 193520556818520)) (node (lf 3547567) (lf 7231799298206673846292) (lf 3547567) (lf 3547567))) (node (node (lf 1026915284114751620) (lf 8486276978811053899804) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 139646433312820) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676941) (lf 1103490771497566246) (lf 15906676941) (lf 15906676941)) (node (lf 3285391) (lf 828753601236353050) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548871) (lf 3416479) (lf 909835981346619424) (lf 548871)) (node (lf 1035927981531652230) (lf 7527091322972686172188) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112163810721930) (lf 8486466144289054965814) (lf 112163810721930) (lf 112163810721930)) (node (lf 140203907735783) (lf 1103490772168654896) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9195012228) (lf 126450682626059) (lf 8781623064364780814404) (lf 9195012228)) (node (lf 16040452267) (lf 1035922479140667432) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237829) (lf 9371927879724791709760) (lf 121510599237829) (lf 121510599237829)) (node (lf 9372063017957162926262) (lf 8191020976244990836744) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14161191059) (lf 139648446742556) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 1035922479140782124) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 137997836353544) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 8191327221019652587528) (lf 3277079) (lf 3277079))) (node (node (lf 990878240020267148) (lf 123159530176596) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624729795) (lf 1116998268757737524) (lf 13624729795) (lf 13624729795)) (node (lf 195719848542276) (lf 1130534358420930582) (lf 195719848542276) (lf 195719848542276)) (node (lf 3440973) (lf 7969759133148945661972) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597575) (lf 1105960) (lf 7969786164642314584102) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 1144000075715264540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832738501) (lf 105560230330426) (lf 14832738501) (lf 14832738501)) (node (lf 1974509) (lf 1130514569895690302) (lf 1974509) (lf 1974509))) (node (node (lf 81000833945388945089052676) (lf 864791188308672523) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494649641645491191824) (lf 981884780365135912) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 103367511432038939215151174) (lf 119853881704520) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826438225983) (lf 7305604282303086018568) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 116558232961156) (lf 123156845821996) (lf 116558232961156) (lf 116558232961156)) (node (lf 532525) (lf 8265060173910305767468) (lf 532525) (lf 532525)) (node (lf 1826911) (lf 1103503963624030216) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 8781316788803793485836) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 136354475212896) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 1035940071326974004) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007335) (lf 138000118136864) (lf 15504007335) (lf 15504007335)) (node (lf 3473755) (lf 8191327227616722354196) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630683653) (lf 15033524320) (lf 891813892698193962) (lf 4630683653)) (node (lf 3288702989) (lf 8043699236229295472668) (lf 3288702989) (lf 3288702989)) (node (lf 16175079569) (lf 1117009263874179130) (lf 16175079569) (lf 16175079569)) (node (lf 2023603) (lf 1103512763877933126) (lf 2023603) (lf 2023603))) (node (node (lf 9961593105863934033926) (lf 116553870278663) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 3959857203) (lf 119853881704488) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 963886875604074580) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3252619) (lf 828753600028393480) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 16107044916) (lf 1269787) (lf 1269787)) (node (lf 11732696719620923899950) (lf 1144008871808679980) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 123710025162911) (lf 1130512367516958732) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260721) (lf 7231916387398939181068) (lf 3260721) (lf 3260721))) (node (node (lf 55528088969251) (lf 1008892084880736284) (lf 55528088969251) (lf 55528088969251)) (node (lf 98530627489893313900199942) (lf 119853881704500) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16644882660) (lf 1130511269615927332) (lf 16644882660) (lf 16644882660)) (node (lf 3457381) (lf 972878684648833046) (lf 3457381) (lf 3457381)))) (node (node (node (lf 319495) (lf 85769020735495) (lf 1071964475802632260) (lf 319495)) (node (lf 3288719403) (lf 9150566931048665137180) (lf 3288719403) (lf 3288719403)) (node (lf 14430134467) (lf 1144040757645852730) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 7305541231908302716936) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473609) (lf 1117019160754192486) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957927) (lf 1026915279751774252) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509781) (lf 1080983764853407834) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244301) (lf 882806691161735176) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 17046683706) (lf 1286173) (lf 1286173)) (node (lf 4362592305) (lf 116553870164020) (lf 4362592305) (lf 4362592305)) (node (lf 193520556769312) (lf 1130525562193559572) (lf 193520556769312) (lf 193520556769312)) (node (lf 3211591) (lf 828747003763834900) (lf 3211591) (lf 3211591))) (node (node (lf 1368103) (lf 819740897712701468) (lf 1368103) (lf 1368103)) (node (lf 1477229061188665352) (lf 954863182198292534) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 62129856929895) (lf 1130522264866586662) (lf 62129856929895) (lf 62129856929895)) (node (lf 3441009) (lf 855774093314916384) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 286739) (lf 3441023) (lf 7969759141945038684196) (lf 286739)) (node (lf 26940786663433) (lf 8486322014807327686684) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 9150593966940080570422) (lf 1679437) (lf 1679437)) (node (lf 131957436235950) (lf 1130525564072607792) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 106507) (lf 94567328596012) (lf 8191327255104513048646) (lf 106507)) (node (lf 8781505959783715651750) (lf 100059182432296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002018649834406084) (lf 9150620994035402981440) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 206716307161176) (lf 6051207670890045292552) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161240211) (lf 589864) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 1144008871808286764) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224362949183415074970) (lf 1130496974085505032) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195163) (lf 666609712812425228) (lf 3195163) (lf 3195163))) (node (node (lf 14966579355) (lf 136353669906516) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 117653516124212) (lf 15235375299) (lf 15235375299)) (node (lf 15369789605) (lf 1130496975293464602) (lf 15369789605) (lf 15369789605)) (node (lf 3391829) (lf 7305766418486741418004) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335443) (lf 1138740) (lf 909828290939273254) (lf 1335443)) (node (lf 783720904639398026) (lf 9371810766343270563868) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15906480269) (lf 116553870278714) (lf 15906480269) (lf 15906480269)) (node (lf 974947) (lf 1103490773510832196) (lf 974947) (lf 974947))) (node (node (lf 95118293049477) (lf 9060286522) (lf 95118293049477) (lf 95118293049477)) (node (lf 132504104607919) (lf 116553870164008) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610110881943) (lf 1080987063388209224) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884026638398) (lf 882780298318970888) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1252030384766599174) (lf 12214255668) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 368669) (lf 8043744281021662281772) (lf 368669) (lf 368669)) (node (lf 69825498701903) (lf 1130484879725854732) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309863) (lf 828747003226963980) (lf 3309863) (lf 3309863))) (node (node (lf 6644097059) (lf 139653412798566) (lf 6644097059) (lf 6644097059)) (node (lf 117111747289221) (lf 1144026463994478644) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 138001863180320) (lf 16577781959) (lf 16577781959)) (node (lf 3277151) (lf 891795194289324054) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11074084997) (lf 16644104312) (lf 882806693846089776) (lf 11074084997)) (node (lf 95119232770189) (lf 9150503880653881835548) (lf 95119232770189) (lf 95119232770189)) (node (lf 131956429389968) (lf 1035947767908483130) (lf 131956429389968) (lf 131956429389968)) (node (lf 1859795) (lf 1130534361910591562) (lf 1859795) (lf 1859795))) (node (node (lf 1433745) (lf 981902375571374166) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 1144040757645852712) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 1117009263874359380) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 8191102041038283653128) (lf 3318163) (lf 3318163))) (node (node (lf 50031738707987) (lf 12885426234) (lf 50031738707987) (lf 50031738707987)) (node (lf 140200686117047) (lf 100060390408244) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202699579551) (lf 1130485979774369812) (lf 140202699579551) (lf 140202699579551)) (node (lf 3408183) (lf 972878683977744396) (lf 3408183) (lf 3408183))) (node (node (lf 55528894341157) (lf 6715389547731715719196) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 1080987063388209204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098570) (lf 1130525563267301412) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424615) (lf 7969876227838769135638) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1368199) (lf 94560953106443) (lf 972888582535184458) (lf 1368199)) (node (lf 3154468903) (lf 8855473069064303984668) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 1144046255204073530) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 5534689829625983565832) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187981) (lf 1144050654123114616) (lf 1187981) (lf 1187981)) (node (lf 135802505339063) (lf 1116987273641361452) (lf 135802505339063) (lf 135802505339063)) (node (lf 1117015867454570708) (lf 9372063002007264231514) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3162383) (lf 1071957875511640072) (lf 3162383) (lf 3162383))) (node (node (lf 15944730714125) (lf 14227767368) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624272048) (lf 126450682773556) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709958095064) (lf 1130493676490096662) (lf 123709958095064) (lf 123709958095064)) (node (lf 3342663) (lf 101165002129428) (lf 3342663) (lf 3342663))) (node (node (lf 30239724199971) (lf 918820090991247388) (lf 30239724199971) (lf 30239724199971)) (node (lf 58829174317131) (lf 100062672142390) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826572574823) (lf 138001058709546) (lf 69826572574823) (lf 69826572574823)) (node (lf 3359091) (lf 891803990382395424) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1106053) (lf 85771235328007) (lf 882806693040783396) (lf 1106053)) (node (lf 1400875) (lf 85766739279900) (lf 1400875) (lf 1400875)) (node (lf 182524098150412) (lf 1144014369366818870) (lf 182524098150412) (lf 182524098150412)) (node (lf 1974385) (lf 138001998348358) (lf 1974385) (lf 1974385))) (node (node (lf 1155211) (lf 981879286095626284) (lf 1155211) (lf 1155211)) (node (lf 35737416605737) (lf 116553870114856) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834291348) (lf 1144019866924957760) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2089211) (lf 7231799291609604079624) (lf 2089211) (lf 2089211))) (node (node (lf 46732801122309) (lf 17046683688) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959775259) (lf 8043645201829859950636) (lf 3959775259) (lf 3959775259)) (node (lf 14832853197) (lf 1130507969201946632) (lf 14832853197) (lf 14832853197)) (node (lf 3326235) (lf 6493920523659648335884) (lf 3326235) (lf 3326235))) (node (node (lf 999903581552459926) (lf 14362165334) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55530236715075) (lf 7114129460) (lf 55530236715075) (lf 55530236715075)) (node (lf 1892455) (lf 1130511268944838682) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 7969876226739257507860) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1089541) (lf 1105992) (lf 7305793449980110340134) (lf 1089541)) (node (lf 1417261) (lf 981870486714122268) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 131948912115770) (lf 6375989323) (lf 6375989323)) (node (lf 1666396739890462770) (lf 1130525565414785092) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7526974222789667537028) (lf 126450682773515) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 132504104607889) (lf 131948912001064) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976631447) (lf 1144050653250650184) (lf 122609976631447) (lf 122609976631447)) (node (lf 1148555360443678910) (lf 6125057697579801018376) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10256777044238822162438) (lf 13690830900) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 69823350956091) (lf 8486484153190006341676) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357932669026390) (lf 1130493675819008012) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3195179) (lf 101164465258508) (lf 3195179) (lf 3195179))) (node (node (lf 15235063971) (lf 774704900767809564) (lf 15235063971) (lf 15235063971)) (node (lf 1026932878448541828) (lf 1080980466318344244) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805726941383) (lf 138003205521440) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408225) (lf 828753600967917590) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221601413) (lf 85771235524636) (lf 7969876242132420296752) (lf 13221601413)) (node (lf 130304007577741) (lf 8855392004271011168284) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 1144034160575987770) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 5534653800828964536328) (lf 2040053) (lf 2040053))) (node (node (lf 1433735) (lf 1035947770123173978) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 94561892728876) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 9371927891819419615318) (lf 53332287348809) (lf 53332287348809)) (node (lf 3383707) (lf 7969759126551875895304) (lf 3383707) (lf 3383707))) (node (node (lf 10404369013426299748362) (lf 14362001466) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 140200551833759) (lf 1008906378532012084) (lf 140200551833759) (lf 140200551833759)) (node (lf 1144037465621446814) (lf 1130494775867523092) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3244351) (lf 7969885229540465754124) (lf 3244351) (lf 3244351))) (node (node (lf 125905692565667) (lf 7822194192156302082076) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035945575395639430) (lf 126450951569460) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13355938164155175485482) (lf 134702523793446) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3441003) (lf 738675003700281370) (lf 3441003) (lf 3441003)))) (node (node (node (lf 40134926016521) (lf 100059182333963) (lf 8191237178713918963774) (lf 40134926016521)) (node (lf 7449468967) (lf 1144000075715657756) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522515988) (lf 1116998268757803072) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130775) (lf 6124985639985762959368) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 10469457948) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 9371765739143089799212) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354476007636) (lf 9372063005305799114848) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293455) (lf 7969876220142187741192) (lf 3293455) (lf 3293455))) (node (node (lf 2214830093) (lf 868424) (lf 2214830093) (lf 2214830093)) (node (lf 1597507) (lf 139646432919604) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 138001058545686) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 7969732111551181389844) (lf 3162443) (lf 3162443))) (node (node (lf 88859811120685952419553286) (lf 1008892084880834588) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979639883) (lf 8486367065097252634678) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324327) (lf 1130514568553513002) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375481) (lf 882802288551657504) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 891820483057057824) (lf 548869)) (node (lf 819750800901554310) (lf 1144000075715215388) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 1116992771199664182) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110620845065368920025317422) (lf 1130507971886301232) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 79174032212100) (lf 117656804573224) (lf 8781541999571487998020) (lf 79174032212100)) (node (lf 16040468655) (lf 94562832187432) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530389) (lf 981890278997311552) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781975) (lf 7305577260705321746440) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 126454307012636) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 981879282807029804) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224209946) (lf 1103464381204840456) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162391) (lf 8191246156226359771144) (lf 3162391) (lf 3162391))) (node (node (lf 86321998758028) (lf 136353133035596) (lf 86321998758028) (lf 86321998758028)) (node (lf 13624713411) (lf 1008911876090232884) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 1130512368188047382) (lf 15504007363) (lf 15504007363)) (node (lf 3342667) (lf 7969741118750436147220) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1138823) (lf 10469212167) (lf 828755801064947750) (lf 1138823)) (node (lf 58827831894059) (lf 85769020981276) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 981890277923356730) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974511) (lf 138004682702958) (lf 1974511) (lf 1974511))) (node (node (lf 24740152582149) (lf 100059450884103) (lf 24740152582149) (lf 24740152582149)) (node (lf 62125695639569) (lf 131948911951912) (lf 62125695639569) (lf 62125695639569)) (node (lf 47834326425623) (lf 1008923970718318664) (lf 47834326425623) (lf 47834326425623)) (node (lf 1941725) (lf 693629111553441800) (lf 1941725) (lf 1941725))) (node (node (lf 85771907383428) (lf 116559775957036) (lf 85771907383428) (lf 85771907383428)) (node (lf 483373) (lf 9371810775139363586092) (lf 483373) (lf 483373)) (node (lf 14832804045) (lf 1130514566271811592) (lf 14832804045) (lf 14832804045)) (node (lf 3293473) (lf 7453151215494289850380) (lf 3293473) (lf 3293473))) (node (node (lf 10625756967207516209168) (lf 136354072559706) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 55531042086981) (lf 963882476215304244) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400238163494748198) (lf 1130534358689366042) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359067) (lf 8191246162823429537812) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409392645) (lf 14362402902) (lf 8191327237512327004198) (lf 1409392645)) (node (lf 24741897609229) (lf 1116978477548503068) (lf 24741897609229) (lf 24741897609229)) (node (lf 16175079629) (lf 1117004865827602490) (lf 16175079629) (lf 16175079629)) (node (lf 2056439) (lf 1130522267014070342) (lf 2056439) (lf 2056439))) (node (node (lf 647185) (lf 139647305891898) (lf 647185) (lf 647185)) (node (lf 1080969475564880016) (lf 1144019866924613672) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 135804116066455) (lf 1117004865827848268) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195139) (lf 7969732104954111623176) (lf 3195139) (lf 3195139))) (node (node (lf 963870385950048390) (lf 15301640244) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 69823216705591) (lf 9150620983040286703660) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862875) (lf 1130507969470382092) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178801) (lf 828753600296828940) (lf 3178801) (lf 3178801))) (node (node (lf 15235113123) (lf 918820090991149084) (lf 15235113123) (lf 15235113123)) (node (lf 47834058006599) (lf 1144031961552699444) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712081639) (lf 1130500274499485732) (lf 16712081639) (lf 16712081639)) (node (lf 3375461) (lf 7305703369191469744150) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1105927) (lf 981870490002604060) (lf 891820490707484740) (lf 1105927)) (node (lf 1062944631225090188) (lf 8486484144393913319452) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916739) (lf 126450951569466) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 6493884492663606050824) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731789) (lf 1144034161448697946) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 963864884029063212) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426865737) (lf 1035947768177016922) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293449) (lf 7969786148149640167432) (lf 3293449) (lf 3293449))) (node (node (lf 981871590655615114) (lf 868410) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 9371810785588483047582) (lf 105557411708980) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1585320401457315872) (lf 1103490770289606676) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178821) (lf 7305586274501646270484) (lf 3178821) (lf 3178821))) (node (node (lf 125355399856260) (lf 774704904928591900) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166964745) (lf 1144050653250650164) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676909) (lf 1130512369261789222) (lf 15906676909) (lf 15906676909)) (node (lf 3309935) (lf 7305793443383040573466) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 155659) (lf 3359103) (lf 972886377069330464) (lf 155659)) (node (lf 8486322024707295297670) (lf 7822239228152575868956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119860459298954) (lf 981884781439172662) (lf 119860459298954) (lf 119860459298954)) (node (lf 132507192058031) (lf 1130512369932877872) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9664798854) (lf 9329000488) (lf 7969903275824812474438) (lf 9664798854)) (node (lf 12819226791) (lf 94565113888808) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237781) (lf 9150593972437638709312) (lf 121510599237781) (lf 121510599237781)) (node (lf 2039929) (lf 8781316786604770230280) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 11543085096) (lf 10403111059) (lf 10403111059)) (node (lf 12886417590) (lf 94565114003500) (lf 12886417590) (lf 12886417590)) (node (lf 9224371956933029675210) (lf 1130493675550572552) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293463) (lf 8781623031379431981064) (lf 3293463) (lf 3293463))) (node (node (lf 120956816359564) (lf 126458065109076) (lf 120956816359564) (lf 120956816359564)) (node (lf 14161600707) (lf 1144019866924613684) (lf 14161600707) (lf 14161600707)) (node (lf 195719848542244) (lf 137999044313114) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457357) (lf 7231916391796985692180) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1204363) (lf 327691) (lf 855785095410728998) (lf 1204363)) (node (lf 90068884532267570048622602) (lf 864776895194464284) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15906480325) (lf 1080969471201902650) (lf 15906480325) (lf 15906480325)) (node (lf 16175177905) (lf 1130522266477199422) (lf 16175177905) (lf 16175177905))) (node (node (lf 81000834017446539126980612) (lf 963870384875814966) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91882494649641645491159056) (lf 1144014369366392872) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 103367511432038939215151126) (lf 1117012562409111624) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884563640414) (lf 7969687068957837836296) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 954848892909928580) (lf 125355869110316) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 532509) (lf 9150503889449974857772) (lf 532509) (lf 532509)) (node (lf 53332690034775) (lf 1130525561388253192) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 828744804203675660) (lf 3211559) (lf 3211559))) (node (node (lf 2885984291) (lf 139653010145376) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 112157300195380) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577847527) (lf 138000520839200) (lf 16577847527) (lf 16577847527)) (node (lf 3490139) (lf 7231817313704694988822) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630814725) (lf 15301927012) (lf 972878685991010346) (lf 4630814725)) (node (lf 3020201997) (lf 8486421093999130017820) (lf 3020201997) (lf 3020201997)) (node (lf 16107962572) (lf 1144030862041055290) (lf 16107962572) (lf 16107962572)) (node (lf 2056419) (lf 1130534361642156102) (lf 2056419) (lf 2056419))) (node (node (lf 1187979) (lf 963886877550231636) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 1144034160575987752) (lf 3959873587) (lf 3959873587)) (node (lf 9076770979996205891734) (lf 1008922871877861460) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260675) (lf 7231871349203642138632) (lf 3260675) (lf 3260675))) (node (node (lf 32437539397651) (lf 16643981364) (lf 32437539397651) (lf 32437539397651)) (node (lf 11732696719070832541742) (lf 9150666019036560490540) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 140202833862815) (lf 1130514566540247052) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309873) (lf 7305703363693911605260) (lf 3309873) (lf 3309873))) (node (node (lf 29140078370853) (lf 85769020833820) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 1117012562409111604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16644964582) (lf 1103490771363348516) (lf 16644964582) (lf 16644964582)) (node (lf 3506533) (lf 999900282413105174) (lf 3506533) (lf 3506533)))) (node (node (node (lf 581639) (lf 85771235967004) (lf 909835988728627270) (lf 581639)) (node (lf 3288719399) (lf 9371927859933582409756) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 131948912394298) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 7969624018563054534664) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288604689) (lf 1144040758250029158) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957911) (lf 1035922479140732972) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762043093) (lf 1117012562409242714) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260685) (lf 891813890416492552) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236565) (lf 119859653066816) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592289) (lf 119852807700532) (lf 4362592289) (lf 4362592289)) (node (lf 15101321437) (lf 1130534358286712852) (lf 15101321437) (lf 15101321437)) (node (lf 3227975) (lf 7305604288900155785236) (lf 3227975) (lf 3227975))) (node (node (lf 30239321546787) (lf 85765799706652) (lf 30239321546787) (lf 30239321546787)) (node (lf 1477229061188648968) (lf 981884780365168694) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 69826572574827) (lf 1130525563401519142) (lf 69826572574827) (lf 69826572574827)) (node (lf 3457393) (lf 891802890870751264) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 548883) (lf 3506559) (lf 828759099465662500) (lf 548883)) (node (lf 26940786647049) (lf 819740901202378780) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 1035927976967716918) (lf 42336231399437) (lf 42336231399437)) (node (lf 139654084812974) (lf 1130534360165761072) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 221195) (lf 94567060275244) (lf 8781623065464292442182) (lf 221195)) (node (lf 1450033) (lf 3892740136) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 9371981922920320254016) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 25233924184) (lf 6124994647185017716744) (lf 25233924184) (lf 25233924184))) (node (node (lf 7748434236364146507923) (lf 15301640232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 7527136367765052981292) (lf 16644571321) (lf 16644571321)) (node (lf 9224371956382669815962) (lf 1130500272620437512) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244315) (lf 6051198665889813790732) (lf 3244315) (lf 3244315))) (node (node (lf 12819095703) (lf 139652204838996) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 119852807815220) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1130500273828397082) (lf 15906676933) (lf 15906676933)) (node (lf 3424597) (lf 7969849205141493235732) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597587) (lf 12214919222) (lf 972878685722574886) (lf 1597587)) (node (lf 95669055742090) (lf 918820090991411228) (lf 95669055742090) (lf 95669055742090)) (node (lf 121509793800333) (lf 117653516124218) (lf 121509793800333) (lf 121509793800333)) (node (lf 974931) (lf 1130512371275055172) (lf 974931) (lf 974931))) (node (node (lf 112710479093893) (lf 119855827861562) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751766673) (lf 119852807700520) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804250415303) (lf 1117015860944044104) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310388927) (lf 891787497707929608) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1252047976952643590) (lf 475188) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1564735) (lf 9150548925446248644652) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 1130485979237498892) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326247) (lf 7231817308207136849932) (lf 3326247) (lf 3326247))) (node (node (lf 11208532131) (lf 16643981418) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 981901273039798324) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 134703462531104) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 972859988789952534) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 17046757502) (lf 891813893100847152) (lf 13221568645)) (node (lf 130303739125925) (lf 7896161312436369653788) (lf 130303739125925) (lf 130303739125925)) (node (lf 16107962512) (lf 119853881704506) (lf 16107962512) (lf 16107962512)) (node (lf 1859763) (lf 1130534362850115672) (lf 1859763) (lf 1859763))) (node (node (lf 1302667) (lf 1035945571099918422) (lf 1302667) (lf 1302667)) (node (lf 100067571941522) (lf 131948912394280) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332287348821) (lf 9372062998708729348180) (lf 53332287348821) (lf 53332287348821)) (node (lf 3449251) (lf 8781397851398063046664) (lf 3449251) (lf 3449251))) (node (node (lf 10404224881745549475850) (lf 589882) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 140200686117039) (lf 918834384642424884) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144037465621479638) (lf 1130488178797658132) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3522871) (lf 7305793435686459179020) (lf 3522871) (lf 3522871))) (node (node (lf 88253503491431971867082756) (lf 774704901707366428) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023044291) (lf 1117015860944044084) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098538) (lf 1130534359360454692) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457383) (lf 8191237156723686408214) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1630343) (lf 94567328481320) (lf 999917876880851032) (lf 1630343)) (node (lf 4228243499) (lf 9371981903129110954012) (lf 4228243499) (lf 4228243499)) (node (lf 46734814781461) (lf 954868679756546112) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 5682263782215928414216) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456905) (lf 10469310492) (lf 11879456905) (lf 11879456905)) (node (lf 101717107859607) (lf 1144008871808237612) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866687700) (lf 9150621011627589025888) (lf 123159866687700) (lf 123159866687700)) (node (lf 3211535) (lf 7969849198544423469064) (lf 3211535) (lf 3211535))) (node (node (lf 1946378253) (lf 14362001480) (lf 1946378253) (lf 1946378253)) (node (lf 12953567416) (lf 7114014772) (lf 12953567416) (lf 12953567416)) (node (lf 1859683) (lf 1130494776001740822) (lf 1859683) (lf 1859683)) (node (lf 3424585) (lf 891794094777696276) (lf 3424585) (lf 3424585))) (node (node (lf 88858040197222780681601030) (lf 954848888547082268) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 50032947060803) (lf 1080963973643714614) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856897103) (lf 1130507971483648042) (lf 62129856897103) (lf 62129856897103)) (node (lf 3391859) (lf 972868784883023904) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138821) (lf 85770966892555) (lf 972878685588357156) (lf 1138821)) (node (lf 32438747504683) (lf 918820090991296540) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980293) (lf 9372026953419035902006) (lf 13758980293) (lf 13758980293)) (node (lf 24696987758) (lf 138002266783818) (lf 24696987758) (lf 24696987758))) (node (node (lf 1269899) (lf 9328607284) (lf 1269899) (lf 1269899)) (node (lf 62125695672361) (lf 117653515960360) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761367) (lf 9372026958916594040896) (lf 1761367) (lf 1761367)) (node (lf 2056411) (lf 7305586267904576503816) (lf 2056411) (lf 2056411))) (node (node (lf 10182836931262867980292) (lf 11543150636) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638576050203) (lf 8265006130714777223212) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853149) (lf 1103489669972656136) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 828743704692031500) (lf 3178785) (lf 3178785))) (node (node (lf 53328528777233) (lf 136353804124246) (lf 53328528777233) (lf 53328528777233)) (node (lf 46734412161093) (lf 131948912115764) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 1103490770692259866) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 8191237155624174780436) (lf 3424599) (lf 3424599)))) (node (node (node (lf 872488965) (lf 589835) (lf 7453367402570055188518) (lf 872488965)) (node (lf 26941055131685) (lf 1008892084880998428) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 136347495497786) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 1130534361507938372) (lf 2023669) (lf 2023669))) (node (node (lf 7527046280383705464964) (lf 7114014727) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 139646432919592) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 118211661586583) (lf 8855392030659290234956) (lf 118211661586583) (lf 118211661586583)) (node (lf 1148555360443547838) (lf 6272631650169745866760) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 100615985488019) (lf 14227767348) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356211759) (lf 981879283881033772) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913288357932669026382) (lf 1130494775330652172) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3244331) (lf 882782497342226444) (lf 3244331) (lf 3244331))) (node (node (lf 11476983971) (lf 85765396955164) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276495052932) (lf 1117009263874179124) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143297191) (lf 138003608223776) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440993) (lf 7231871356900223533078) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074183301) (lf 85771235573788) (lf 8191237171017337569328) (lf 11074183301)) (node (lf 130303739076749) (lf 9150539909450900865052) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933395) (lf 1035951066443415610) (lf 5704933395) (lf 5704933395)) (node (lf 2007269) (lf 5682227753418909384712) (lf 2007269) (lf 2007269))) (node (node (lf 1433759) (lf 1035947770391609434) (lf 1433759) (lf 1433759)) (node (lf 34638307680295) (lf 864785690750517292) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769431) (lf 9150593984532266614870) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 8191120055436793167880) (lf 3178761) (lf 3178761))) (node (node (lf 120407194837147) (lf 14630469690) (lf 120407194837147) (lf 120407194837147)) (node (lf 864796144030826654) (lf 1035927976698888244) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1144036915530088606) (lf 1130496974890811412) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3277119) (lf 8781559983183671934988) (lf 3277119) (lf 3277119))) (node (node (lf 125905692565637) (lf 7895981168451274506268) (lf 125905692565637) (lf 125905692565637)) (node (lf 126458200121478) (lf 1117019159478976564) (lf 126458200121478) (lf 126458200121478)) (node (lf 16175177957) (lf 138001058676774) (lf 16175177957) (lf 16175177957)) (node (lf 3457387) (lf 101165404782618) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9740061023700435124228) (lf 9328607272) (lf 7969885257028256448574) (lf 9740061023700435124228)) (node (lf 7449600047) (lf 9372026939125384740892) (lf 7449600047) (lf 7449600047)) (node (lf 12544182333624451366932) (lf 8265096213702441074752) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130743) (lf 6493920521460625080328) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 10469572636) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 864785690750566444) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 1144050653250650218) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 8191237149027105013768) (lf 3326223) (lf 3326223))) (node (node (lf 1946329101) (lf 16107044936) (lf 1946329101) (lf 1946329101)) (node (lf 4765294659) (lf 105557948629044) (lf 4765294659) (lf 4765294659)) (node (lf 6913024035) (lf 1130507970141470742) (lf 6913024035) (lf 6913024035)) (node (lf 3195211) (lf 8191093040436098662420) (lf 3195211) (lf 3195211))) (node (node (lf 88859811120685952352403462) (lf 1035913683047710748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 864791191127326774) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076833871) (lf 1130522265135022122) (lf 61030076833871) (lf 61030076833871)) (node (lf 3408249) (lf 891809487940616224) (lf 3408249) (lf 3408249)))))))
set_option maxRecDepth 524288 in
private def p45102 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x354c02d80bb02da45cc1b0836b1b8245c48bbc21501de01b40d1871f0e461b1436686f50e5a1b8c06681f9010a01fc2ce83c9008a393c8648e3ea2e7035443a8e0304520a1470b823f1bae090c6a9828f1be206c413580df05ba0bcc8b98d8ca2eb01b40fb872d0d8a1b7c0769165000601fa8b9c05b03c200d489f8da7020645948b8c0871a6145960368215026a07dc8aac70d0fca1cca88ec13500fe2276383887790121b7a36bc72106c7202c381422990ee389c1b98e1706c608a436b869d03c6375c1088df1223a0bc41b4487786c61a7488e836486c722741b18876a23b08a436b828f050a37c470b821103c6375a44ec69f113a194432380d30336065c0c98e591b1a369c08191551caa43d488e5157882a100288ece4f09a612a459a4b3990221fd243bc69f0d3a1944323819b032e064c72c8d8d1b4e140472a90f510ee393a4efc3731c4d21de26984a9167121d6050916490e3109420746b58daa1cd21b1c6a30d3e194432380d301ae066c0cb81931cb2369c6e085370a02454c72a90f5081e134c4ef8425031508a634f869d0ca2191c5498a8b06c608a40cd81931cb2369c29b85011512395487a84d284532a3c542887722ca380c11382290dae44742bd887110e621d434f8a8b0d3a2a4c19b915706c20d9416e80d5051e0a146f88e1703ee1cc436686f90d6a033407480ed1aa634c48b7c051010d1ad68a783fd0d6a17548b6c81322d320343ed51579c4e0dac5478a8510ee4594701822710e221d434f8a8b0d3a0dcc6e08e1701de45748a783fd22ae396472a855b0892103a1b1ca8510ee21cc34f8a8b0d46065c8af8da702a626f40c58189020e0d8c8b4837b22d70bcc0a15169832e0a1407980e0a2cf1cd406686d50df90d8e34e836306c1457e34f915ea2cb0a2c11b41e383c6008c0f55163813e457a8b0c1b103ed2a461b18d8c8daf1b5c5a38a90a2bf043c0b5515d8552456e066874722b3202437a51578d3e1a7407782a90e8e1d3436286d10dea1c94066914f1cb2156c2b081a702da454c0b38da6a2ab369c6e09153229e025c351869f0a0227840ac818b03121c6402c80bf0da210543c18401070210c471f515382da05bc0b88d6f1aa6454602c80baa29f1a7c220843d229b393c87a8e54968f1a7406d80dd06d12a465a386d722921a7419b914d051e0a146f88e17229e2a448558a92a29f08545a88d30a29b1b5c8a4869d06c22d44698890f1c4e0dcc70b8215042e37c48a5d1451bad2d465a88086a2931a7406980d506d1451e03a828f228b06dc1034b478d3a1b5c1b085c5168e00740118b51041634c46f88e2706e6385c89bc215121d2d1e34e86d706c22d1c713837303c2385c01581b7121e02346f882151a612d1e34e83611bae389c1b98e17121e085c5a347ef892204b236bd1370dae1a6471346d98db21fba89bc9310dae135419b8b4f226d450e06a80f722730dec1b24b518d42193c320805500ae166a5a7c66522461ac25a3d0c71a611b5e89c8b470dae2d2a5a3c5c5124a395c350864f0c82450c727807721920f6c2cd87d9804a1b7601c81e08daf44e472b869d16562d4436e8b4f0b862d1c336857d0fb2205436b87d50b46450e1f383e31a6238fc59bc057218d1f6634e8b51066e1ac236ec69f22722d0c34e8b51066e1944323861f0fd21b743ec880f0d6a1ac429685370c6a2cdc2ea84cd0a02065c0a0913f1b4d4506078808aa27f1a7c89ec09f02d544e619b9138a27743242675139a15644de34e8932a1571994855513585e2389a1b1c2f31c4d0d861b180df06c144ce149861aa263183435e512f89d24412896c66109de1a6a895c1c10386196a885c52b221544a63cd86950db71b6c4035123a246203a893c6670d21449633286b28ea320343a851238dba1ff434a51218ce60f2c256511f8cfe1974186869aa23b2c2c1928aeca237199434a5119837600ea88bc6710d6544564088752a22715943ca880d0f79444628e86a88ff31fe431e479790061e5a887c69d0cf21af23d3c8110f4d44363d388110ff91e76408879c857b0de415ac2bd056a0382885c0b3031508ce1458232a2130a2411a51078d5e187c40788110fd1441634891038aca440640088030f7d43fe26c90fd88b611ea87dc021006e0eea87cc4c30976045a87bc38d081543d6051838d082543ce0838126a1e30aac877c72d21db20243a3475b90121d6a875c69d0d5143a603b83db0d0e0f62873c7e50e19439603b83db037b16ac2da865a837706ec0de865aa1c701dc1ed50e180ee0f6286fc0a30825437634c84fc8ad314c42b447b190121ec286dc5e90d51436632e86790d35435e34e8c72a1ab01c4869c0f701154346038808a89a30a1c30c440b8146102a265c4d10c96132a867c56f0d51433622b80d30ab5432e69385011a5d430e05183872185432603b838507b5431e03890c581f20222861c41f081543063288643217f14ac35450bd851a08da85dc3fb0bb142e6349858f216f1ffc3e4c80d0f9142d63288643216717a4858c5230d5142be1fd8508a15b043408a8188a1571a4c35887fd2153204440750a7822a0592852c4e90d2d428e2338469007542862f885f30199427e0df8289041d427629784610a05320e26e909c98f331e426f84e118f531e663c84e9190532166428c8f09ba31f284ec3cb07d5) (q (ReplayFast.packedGroup 6 0x46ac00681d504f202640cb819b01a6463c6d78d7b1c2a11148db8d17237701448dc518180d646028dcc075010d46de035804301d646d603f9159819a456436f518f844e0a3c04e91ab001a07540d78193032e066c350826300ea08fc114918ea36712a409e51ad9afa389403584450199463e04e869f1afa01ac8d788711c3d2a36147807504530bc410341d5851e01d410382f11be90036350828f013a46ac13182270d3e008c01a803922f207548d680d3033602fc05d8413082a05b400681970451003601a91790356008c350828f2356098c03a809904f22a34035800d2362365c70a8e110206111428085d3080a463c0ac47198fca1c628d8c217047e46bc0438d26a35f09e404c869f087e174c59f822d0e7a1b2437b80cd01de363c2808dbe801b371c6c88da91baa374c08180ef001946b614780750d3a0da41788ad1010e37246e6ce05042e346a546c6a1051e46ac131869d11360da417882fd1af9226e01a917900721a7c0cd8197082635ec6ba8d711b12362c11f85d30a022cfa114c2291af10756350828f013a46ac1318075044e226c1788203151a07545488df495a31a74069913883ab2a3401c8023013a1a843278641154a03d405f843101160f6c564859b157207545684ab99b9a343c1f28dd095231a741118abf0bfa2ae2546c69d151e2a4c2fe8a8c913700d48bc803900461a84147809d2356098c34f869d06c245241b4836b017e02ec0cd8197082a05b42098a911af635e46b98d8b1aea35c46c48273013203bc2228501047e226c8ae4a918d42098c03582291522469613c80991c22374c6dd8e53047e03bc222915c9523174c5478327157508a66d68df31b2a38046fe80ef04e6025c081800d888a140400642278d4208a4113809d1522277c14791a504c646ae0df823aa34b277c8b88e26a34706bc04c8431084a38fc72a804f0702006a8cdc36b034545c634e837305e20d824efca911bae089c8cd8df113be084c8d149df9be2089c04e919b0d3a45c470b8285234a277c1b291a986e6469e8b280e093bf08a411382531c0609d404c806d0d3a066c72c914f019a1be4366873122c20b744ef51a5844e37048cd80eb234734c48c9c05121a1277e4ef8360a2e32a446eb8df1035a089c04e8229047a1a8414b8263051608ec01a91791b4e025c8b8913501de37028b8c28b044e027411d802b2336453c070819b1cb144d6137806d0d3a03348ae86f906d61b341b0873105ba07da548c227233608a411e869d04aa096402d8e031c2e02641368a9101b6066c0cb8e591b1a37048a7806b01de033437c86cd0e6244d46f8917122ba45848bec36b05ba0d828b8c21522e12a46113822904b21a745489175851e0da41b282f106f52a46113822904b2385c8be8d3101da09547018df1036201b48c9917502da46146d3805b2336027405e826d013208f434e8a9106c20dac15487470d8a10c421286c30e7638fc72a822b008a0e040a7801a90ef21dc3965193844e08a412c8e1700b6466c89a8df1042a464a89ac075051e06dc89a8206a2eb45d46e0517d844e016c03891a2a2eb45f406e9175234a34c28bac22704520954701917d051e37c40d882591c2e09b404c869d15220d841b591769523089c11482591c2e085412a8e03036209b416e917515214696113805b2347466c043519f90121cb28bec2270452096470b82551c06016c8cd869d06ca0dec8be9193a1a234c2113c22701ae468a113cd53045246746e080e7050a0254351919f1c06464c8d180db0336065c0c98e591b1a369c0c58171020601ac8a7869d22fe033413a8df1040e0b7409a87070e121b14364871f0e2a06940ac81570a62089c53e51a384524674142869d2345464e114919d050a1a748c991a393be0d928c9cd530452370401a91791b4e05c48cf8e030d42099c0db8df104ea01b401c80e7012a1a7c0cd8197082639646c68e55229e040c2809192a343202c38a519f9aa608a48ce8dc101ce0a1404a823d0d3e1a74128823b1bae00d401c804922f2369c0b880ab0dd21b14389919f06ca066c0cb84131cb2363472a81030a0205628cfc22913be4676350826504d202841459196a33708a4350869d019e034c06a8365056e03d4132919984d2465e0dc823aa32b20243b5519382b2464606687838e2a1b4640586f6801b056438a87190d921b4437b8783019a003420042298452389a8c7c7190fca1e0a8c6c71f034945fe081806b22fd462e077918aa2871a748a1486f8d46027404f818b10de088c42f518b834646260669187a2b21c7a8c2c69f2307027c0b35153a2a605c404e8d52a2e71a741b08369050a0dea8b2c6530c8e01cc03a8307168d08a643a8e030d3a08a4013802900e2034406d80dd227e34c41b28da706e637048a9917d1c2d08a634e91730452385c1b9836501a60afa114c8751c0608a411f8dd70486354c02d809d04da45cc34f8dc122f634c48be816d0176034c8a4816705ba0bcc1788da71b1a37c408181b122c945f603480ef04da02648be819b032e064c72c8d8d1b4e453c8c0c103019a45fe37a86f70df21b1436486cd0e3e1c5438581a502b214bc09b517d84da026434e836906ca0bc41b58df1036245da8bdc05b228145e60c9913ea2e708a443a8e0301321a7406a80d904d60a3c1428df11c2e06c411f82431bae) (ReplayFast.packedGroup 6 0xaba569c00b00da089c139800d0d3e1a743278647248a3244686821524ae36ec87a85c11b72110c2cf888d15a62b5492c85ef1b5a2a448ad525780da09cc04d843f019a1bd437c86c50d9a1d1c39892571b5a4966050828b046e08ec11e81ab2269495e03682730d3a174c8b091ed15b20b742fa836106d60aba92ac69f081e48c420a9253807e02b2928c1b10b3e07fa927c06d22c207f42cf8dfaa49b1fec398524b81da03a468052498422085468752478496090c6e2524580e24314351802100a201540299179233a34ec0c58da91ab2363c0ba824b042226f24e7c69d00e6065c179836122920da41b580d90516273c07780e9192245bc69d49cfa2be470403986a3139e36546d681430042041c0438d5f031234540b7821511ed48e6391922d8ff61b8a4e7c9cf22be01cc34f8143004200dc04384131a16368c10a85d31231273e8af80730d461a7c0a18021006e041c0438413031248b436286df0e3e48e46828d6b042a174c55d8acd02a6273a91cc86d1a1a05bc0d1522d80da09cc34e86f50e5a033421f844323c208548f685ff0c0a2b628f0c69f1a4e43d4692486d80da0854916400b844e09cc006869d1c0a024c0058073032e0bcc1b0836906d603641458dd90286457c6c98dab247e1a8c34f869d006e041c2098d5d031237a40b785d310da29a406685010dea37bc362855b0e3e15840d3400b801a024c702800a8127024c04b80991b2637640c991e09c0b038c0768d1300e248e2005c00b001a35dc0358227247e09cc06686f50df21b14366871f0e1638146ec92451b550236038805301194916919806b0d3e1a7409a813705ba127c1b0836b035215842ab8def095214bc2998de719e243d4921c5d31bd13816050828b046e08ec8ce8023005606e46e182171c09002e0068d77044e48fc139800b1bb20284145823704764674011802b006a06e46d591791b86364c04b91b71c0b4504689400b801a35dc919806b044e48fc139869d013208746d580ef019a1bd4362871f24860b741b0914906d638140058d3f047a08fc04e8dc300b602ec0b681a2a48701ac04c923f2355490636691d2a47f1a7c21f8443247b37a487a8de6a47701ac06691d1027948e607680e91a2645bc69f523381fa040c91952378d3e1a7424f84a90abe37ba91ac0ed01d221c46805233a2f2364a918c69f014643d420784251a99324607780ed1a192b1e34e8c91158e17d464e522f847e34f2916c04100fd48ae6f4859f1c8546be8d780aea453202c375515ba2b60aaa913c8711a7d489616e9160a4471a7c6c98da30b3e43d46d05221a1521f1a90fcd4d23b6354290ec58f167318f459c87c6a43703d490cc05b0175485e8b78d40a42b08f404d806d0d3a1bdc37c86c90d9a1c543bf873103fa07e416e8015003245241b48159080203640b68415015203046a0521390161cf28e7d1cf0e61484603691eca41f17bc675520d9bd2349c8f680ed21e1482e0b880cd015a482637a88090dd1481e074824b0555481604e80510175480e34e8c6d0bde319a900c07323ff02248fec6a300a2014c0c651fb887e110c72151c58e5a1cd436286d50dbe1dcc8e251f98d9a47de37c80cca3eb033437a86f90d8a1b3436f876f238b471404151f38ff61dba8f8c06d00de379a8f7c1ab047547b60d881f8a3d7383c8f4c59f07060f52438c09d0d3e21c28f3c69d0ca6191c183837b06c147961c191e389520f528edc69f0d3a476a8f0d13f0516477e01a823aa3bb0a2c11d51db8986157a8ecc69f087e110c8ebce1121ea383a8eac5d307061404203515f813e457a702c099048603a40054229a1ea392a006c00d233a21d411382291c0a37d28e9c70b026946b607e810322f23652702c227001a08a4147869d013238141bd836106ca0b7417e819b032646b28e6cda121ea368a8e5c10323552b5e56b82231579472603f80030269471e02a90d0a363471c0664d5b810e014c02a8d5aa35f1bac8d2c80b0e913816113800d04523812562c053010d226e05180e08453467443a828f00ea1a8c34f869d05e20d848a48369040e0dac06b819b0326008c01c81ab036e062c2098229113636bc6cb8d431b8e37cc70a8e1102e2140412389e0913701ac44d8ac5235e08fc1218d3c958b01ac6e991b12349226e351818b0d3e35046e28d951b5a37f4700824b02e214044f04229832e035c43a889b1af100361478075001a06dc114800d051e089c34e8ad12392066c0cb819306f60d8416e8ac4a373474406651aba3960332649c7fb0e152b1e34e8c9f193217f46494ac5813a46ac70291b923992b0e34e8ac3158e17bc56251b980b646e28d6c2731afa36c46cc806b020603bc09a91ad23a31c2c8e7c7fb0df147368e08d7d1a3601ac13980ed1b3246b408191cb8df6439c09a51c9851e2b4404e807501c1471e37e82ad0e9f1b543a751c5800e0f3a005c2730d3e0aa48ae8747001601ac03786c51af2361c39d90f5045a470e2e98d88a383025c04c8d94a31f016c0f0400d851e027403a869d001a0da41788ad101c137362fe8aee83ab2024383400d801a1a84147809d2356098c03a822701a6066c0cb819303aa026413c91c1231e081c178916f1b9947066e38d751b2236a46ea80ef088a46f48c051bf80b2021a8dec09d02da05bc05d80591ab5463e113828f013a))) (q (ReplayFast.packedGroup 6 0x4240c7528f813e1a8c34f802100be016c5b0528d864a2c3a945c6a104d2099c944c28104754a1e03480eb034604d46498722926716cc1488932a50b0964941c63305854a063a1927f8f6e1bc290cc633058d46266c8917381e6096415f511794022f761928a2697b70274079825924312f4e0df82890475252e4b3832512951b4e3a1801b0f6e1b4a5e1d15f0d3a065430b8d8b0d5a36325d7c283040d2e76010805116c3063c0b44ad3a312069a552c7e50df5059e4b3875312ce059c34e8347250126ce06980db15892696143880e90333634407c62b0c2d1b6e36d879a8f530c4c1bb416782ce259a3acc6a301be034c3ac82be8ecb1a741b9836082cf059c3a9c32516c10b9e332869282cf0c8c3a981671c3245cc0c98d9882cf0b9c552869d02ce0dcc3b28369051e0a4c3ab81f30f5245e401a802103ce0c4c2e289b28f532b4c6cb476582ce064c0cb819b1b4a2694189416785ce49e46cd87651c0e059c407831282cf027c34f816b0f52059a407c133032a269471847a98d4600d401081090eb207823b2c29706f11d6612c818e8eaf002c6ed42e786460b9c3a9c32517150c8640687a885cf0c94941928517c60b9c34f8bcd0ce21a8c3ab876510321acc29685370a622f0c5e984f10ae90b9e167875310221f1c34f8bcd0ce22a9435082e705ca04cc0f98bdd0b8a2f6c5ce880f222e204c40687590f520c841938329043a14145788a0104ce18e405c858d07422eba407c69f179a191c328927e8ea71a7c5e686710c8e19443a9880f05ce1acc099927f8a5a14dc2988bc324fe2f4a942c671059e1a8419286930ffe20343ac8321064e0ca410e8af11402099c13180f301720ae422952838d3a4a061928be4934b14b434f86470d3a19444dc89a50a6214dc4d5899d24ff13c4266527da2021a52400c803100149ee37e80cca4f3366c8af8d7ea4ef457c6cc4795901a1e52552cabb064a2a92938c4131c5943b611d8df6983b0dac60e927121ad1cee39d90ed05512d3634e8b0f169a0cf45915275983a30b2939c3731b31307634e8c1d06720d1c64e4c1d8d3a307419e8bfea4e30d045fa526f84621cfc39e87fb10161cc43a4916123da0d042ce926d855e1874309526ba46238b2934ce2d087e38ca932c09f24c9499e0c98368a4cb08e411b803501be44fa8afc19122bd46ce04f869f2365498604f869f007e01046a38d63236704240c08168a35b10c405f51438d3a44e614991378c4e185a865c811101e4492381c70310161b820f5c1eb226d0a8e6ca85d31b4507ae14b82a3001a07ac8b28ddf042208546e48d1b1636034c8a14b1b80aa022a549d0cb1a150a8e151869d052607ac14b913895171a74544c5b30c350a8e14981eb10ea0a5c34f86470d3a19440c981970336186c8e0837b23ce16fc1b084d305ba2c6c70e8e2505462a4c545853715110a8e220829b054635f46cc84a9020648ea58dc69f0d3a2c9c58e8b1b0a6e3892702c26d04de3762320c06b1c0237ec8d691b283d70a5c0f5800b0bd60cdc89b926124ca38141788d93011a344c10b8dc300be078401a86409c0b07ac14b800b226e4984149926310ea470434f869d06c20da41b5819b0c36185c30e85b31aee37647028def00d609b48d8923d888210f491e526585261a8c34e818924ca01d4178914906d2081c06b80230176243c47c52658d4606246d58d931aba05bc47c52638d3a065c1798368a4c30a5c00582930d3a064c8bc8369006a008417890c71a2607848b5c2171b8545460849178a26f2a141928a82a1e30c944eb492b81a6035c8a8490f921e24ac69a816f1a7124ae0bc81711aad243e6ac8d8f02ea34ea0f5c1eb218e00848bc890f0422248434f892b00aa47f46c8815311f107ae92d88750d4632440f5802122f244dc87882152492343402d805f03163404682817911f124c6039819722d507ae43a925b0526324489b90f1249207ac49889338d3a186a498c69d0b86185a320c6a30c821a7c34e8651126624ac49090ab02a624c447c8699031204b40f58599092944de89b8d14a1e30a4c137806d0d3a186c30b859d0c3a43c48f6525fa292021a92ec32515e1496e14b8ad2a4af01b437d8733019a18140ff5247845a1b4606686d10e7948be404873aa26b0c9457b4b49a48e48bc6a04ad38d9a1b1248ec055218d24662af855b0dab15c426746cd80e203e404746c980a24502362cad3044e002c36286c9087e110c8f046c9844e002c56986c501de01b4139800d1232345404c80cd15221bdc37e86c90daa1cf43bf87e7226a1b341218d01013a2472366c06d044e09cc04c80cd0df21b3439886f70d921cf40d8869f0d3a193c323822d0ba6349c8f090f50b3e17045a481ff0bde0b748d8836b06c12476924809904e6016c48e829f10e2349c2e986070b3a167c692807701ea02fc1ed841506fa100a48ec1b10132247289ac1b1013209cc11e919d123b08b42e988711a4d2466050828b046e08ec11e919d04aa00d40d5924922f244d404b8d0a905f066c07046c5842a1a7441786c5123a180448c5245a46200fc03f4ad98d3e37f487a8dfa8d8b0854077806d04e61a7406686f50df21b1436686df0e6201fc48e8919000a17f40fc4a9180da09cc06686f90d9a1cc437a86c50e8e1a740d891ed22c244d42ce82dd15220d8456c836b0bea) (q (ReplayFast.packedGroup 6 0x47bc6c485d3115947be06f80db01ae01a434f90f50826361c01c837d070e083c6c1859d155b0f941e74a8b8b3a08221fcd15f032a362c97181931afe03246bb92ab1af209dc6b980eb00d2026406686fb0fca1d7c1fc8d7b06e20d3435688ad83da36321fcd15f032a362c97181931afe03246bb92ab1af209dc6b980eb00d2026406686fd0f6e1f9c37d87e50ebe037c06d869d07f235d40db82090b3a206406980df0d5a18241a6861d0eb30dac16343f9a2be06546c592e3032635fc0648d77255635e413b8d7301d601a404c80cd0df61f943af894b01a6037c06b869f0d42072c0f68d8d0d5a174c1a68d8906d6103c20982bf006e099c05c816883db037c54540c9929606540c9915f01be035c034869f0ca6191c34e81ed061603245568d731afe362c075827b25c622b49738759019a34dc37a86f70df200fc404880b0ff61ba436387311786084c6ba92a71af206c41fc81ff02d216740b6861b0156363411186ad17f12f0e06f80d722c207dc8f78d78915b457c0c98aad1afe09ec6b980eb0192194c32381ed0616252c03483791af608541b888ad17852ab603c8aad25a24be60758c911b5d4b4655680c922be064c329864703da0c2c4a5819501be01a496882150426381c70a8daf1b8e4b6c3f2870d0e4a4bb497988b2a5a30324968827b22394bde06f80d722c207dc8f1d1ef1b59447603491c90f6e1cd40fb8015000a4472556c0c9032a037c06b806923c64b4413d92f7155a47243db873522c207dc8f78e00a39301a4373870f23914bde8f192d104f6032406f806901d6039469d91b3257235646d680ff22c2455409a4aada3c64b4413d80c901be01a434e8aad0fca1bec39981f703fa00442ce80cd0c364bae222914e955b478c96880c922be064c329864703da0c2c34e8aad25da4bac55751cfa39e07f2975c0df0d3a4baa556d1e30192457c0c986530c8e07b4185869f15594b46064915f0326194c32381ed0616065406b80690d3e1a749308db31c6203ac03f86df0dc61b9440487fb0fca1c1c39192ed026a04ec60980fd0a664b4297ac6291b814bce34f869d18260cf45f751e381be034c8f19218a5e336ec87a8db8a5db1c9438680d700d21a7c09a813b01fa14bc968c16902da06928f1c213250a03240ca80df01ae01a434e836b23c609ec97692f11b8a375493292b904760ae469e81ab0c2e02549688dd70d5a0d32978c195254e380431992a701a6037c34e82c30c2e09647018d41088a1ab404a80cd069a1bec3f2875ea5df36b49538da8a50b034c06f80eb01ca36a49428d3aa5db09ec064894b032a037c034869d25b61f9438687250ebe0d344598dbf25d71ab4970c80f1b8122ce06b80690d3e22ca8f1c0c9129606540c980df01ae01a434f8db31b9603ac9538df725b61f943868725116704d40d180fd25c103264a581950326037c06b80690d3e1a7445982e1019236cc7188215042607c40f980eb1c0e372c9538df7013218cc30b8e33088a174c0668e2d0df243d420987fb1c560df43b791e2a30f03348c381a8a5d3034c06f92189167252c0c9915f00d21a746b98d7f01d609ec9748379233608541b88bc311660d1c4654bc3a2be35cc0c98d7f06e206546c592e301be1a74066915d0dea08f440492650e8e35e415782230c3a2f0c61952e9a2be1d6469b803f032a362c97181931afe09ec6b980eb00d2037c97380cd0dee202c36386f510121c7c36f86e91296034c06b869f00fe07bc1fc816902da068c055836b047a0afa1fcd15f1ae6035c34f803701fa0424209801b1aaa36241fc817901591d668af81951b164b8c0c98d7f04f635cc075806901be4b9c06686f510121c7c36f91b31aaa010403f82131aea1d645ed52e7813202546bc92e5a57234da971c69f087a11046c490f51b0d03260c980df01ae01a434f82e124c236cc075807f0dbe1b84404880b0dea1c1c37592df019209bc13a8e071bee499495c823b047a351c01a80ab25c305b40b452df832636cc07581951c6201a434f92df1ac603fc09b84a91c5643d4716809b087a033296fc1931b6603ac0ca8e3101ae01a434f91b30212351c0b4809502da033421e844124aa38b28cdce0705c235ea3acc16d22be35d46b9919b0eb14b7606980df0d42099c6d4919b057d4b6e13a81b101321a7437d8733019a07fc2ce85ff0c36453c72c52d98d3a0a1493352d78206026418f82e102ae4a7496acc930e2d465e60e8c2c8e871edc3a14dc79b8e37cc0509196a5a736cc1b98316a5a31a743ae87610ff61edc39886fd03fe03342ce8445229e0a1c30d52cba596369a953c1b9254d4b3e2098dd2a59b01cc0cc84b502894b2e18f8e02a593104c70852c783720992962c2811bb14b0e0838930a5830de418b47758ec61dd295fc26b01e64ae46ec827704f237846f892bd86e64aee31482c6a57302741298236a56f1a7491f89a51be1482690480cca56b016c12a81b903c14ace37b80cc8f070c7c066878302ad4ac60758daaa55f040407f8d9322be35da956cdf3063e381a955c0a117a54aa60b6817117b63512953c0a104a208e2952d23903452a360db8a8ca5470c7c0ab52a180d203940558081253f48b4376529d820604d294dc31f04554a66230852f0a094a5e34e8193050a0d9294ac45d08f54a4e04c822a954b2a940665291a27e) (ReplayFast.packedGroup 6 0x46262ce861a94fb03ac06980df00d2084c15f82c7047a462453e827d0c522ae28c4c09701be035c0d58005047635048b9c171015529f637d8097019a1ccc06f869f0d3a07fc2ce861b157217fc92b8cf118e6054c53e4ab99c064a9c6eb43f980d24a7438687e50e821ccc37d809701d6034c06f869d036209d406681ff0b3a0afc30d823d045a08ac96d85ff063e066c719433f81d6034c06f8069067e025c94e87070e1a20243f286df0df61ccc3a083f9042a084c19d92b9057e0b1c8b9823d1b8a06c413a8629045a03340ff85ff1bad0cee06f869d1b8e06c413a80cd03fe47642ce861b1c2d08861b580c90d46062c110833f012e1a8c064818b00d20cfc94e870710121b7c38687e50e660fe410982150e161fec38b810302da037c19d815902ae140436e8dc71c2a08740cd92ac8dbb037c95c91731baa37140cd92d71b950fe607580df00d21a7488e807f04de09d413e80050086371c0fd92b90b3a186c701433f81d6032406f833f223a09bc13a8d972572365219fc0c901be085410983f8867705b407580c900d21a7c34e833b0fca1c34392929d027606946d1849f0ac243d42ab8da10952369219dc0eb0dca0cfc19d43f9a312365a19fc7330d4603240c588710086001406f8dd307f2085419f43f981d6037c034869d223a07ec13d827d0b3a38b430d89de86771a8c064818b0312037c034807900fe020410a82130676374c19fd1731c210cee02c80d70d3e43d42078413084e2ae405c86dc84431a8c064818b02da03ac09980691b26025c081929d0e1a1c2c3f287fb0df61c5c0ab8159044221c46f44221812e194c32385011bde066c1858de1183a0cec1fe80cc8193037c06b869f0ca6191c8af8193032a03241fc833f04420c2c9588de11bde36ac97f92df1bb2499411d823d006a00e40b4841302da37a404d91d306e24bcc6ed92ed25721f9469f86ef0155474e97f92b103464a1c39292af0fca357437791b3015634fa110d2ab260e474c8f78220a3a7026404a809b1a8222ce4388dfc84434aac19f83f9032601a41108df71b5a03ac93080cd0df222cc3fd800323a5498695580df0d3a09fc1388e031ab3203c6f948b387f24aac6d680eb032637dc983833f01a6037c06b80690d3e1bd437c88090ff61ba438f870b026a22cc07e836b06e205a46f9816d057e356411e80aa84434a3c19f83f9032601a4110800324c204d413b91b884434a3c983833f07f2064c06f80db01ae01a434f822102d200d401b80fd082604d438687e50df61dc4066827704f208247168e330b3a16fc8f28e2aa51f01e40758c9101ca4a3c6d7422180f2088497c819304424b740b69307067e0fe44a58069019a1bd437c86fb1ab220243fd87e526121c7c385875f0486088c09d8daf1c0e0694299834ea5bb09dc1368e06844305b4983819301be01a434e8221251e3564066827704f2203c7194d59867e0fe4034869f0d3a1bd437c86fb10121fec3f2871f0e1604d409d80ff1ab24bb445981a50a660c8c62e4d599a7646cc6ac528f9296037c34e80eb1a7621c497e8dba844305b4955894b00d202940729309047a088412380cd0dea202438f92dd036e4a3c0f0530981ca4c1c19f83f90326036c03480ab0dda1bac3fd880b0e161bdc09d80cd093e12a413b82791c5638cc2df83dea60f4aac19f83f9032a064c06980df01ae01a434f8e311b7e3804075809904ee4c1c06686f50df220243fd86e90e3e1c2c459813506d60dc407e800301fe38540b48d6d057e05b48d9823d01563542983d2ab032a380404c80df01ae1a7c34e93051ca643d42098e4b006e0e1c22181691c7a39640b6804507ca21c430b8d510c564a841218e14a60b037c34e843b087e392c72c93038b7e186a19fc33f032a0b740648def255638044a580df01b6035c34f8207007207b42098e59115b174c729433f8192064c06f80d700d21a7c45692b11bc236ac91e92ff25be3764932823b047a00d401c81b902d2104c6e1816d1bd2026c19f880b0dd602ac69f92b91bb60dc4138821722b90cfe37b8721019a0cfc0d152df819248f41fc81931bc24ac44a580df00d21a7404c8277019a1be43fd876f25be37a42e98df10c3616748f285b11bcd4bfe01f80411a7e46cc6ae52df819248f41fc80d700d21a7c87a84131bce0df41c384a9079a0f946f1523d8d3e48f2456c8ad23df11140f6914e915b4aac1fc8193115a1dac3b7877110121fec3f286e90df21c348f78df725be09e40f68e32a3df22b43b787fb0df24aac03492ff1b5a03ac8f7809b03da0334980c27f1c054bfe456876f0ff61be44a580df00d201e434e809904ee03340758c911b5e47bc97ec5d325c14bee1b882aea5cf035c03480790d3e374c87a84131ba20df41c384a915720f32968d2ab228a3712456c8ad23df4aac16e83f9032a064c8af80df01b6035c034869f0c8e1a743288207041a00d401c8169082605b46dd8e2d1bfa03ac04c8277019a1bd4404871f0b72068c72184d306820ce42548c52915b4aac16e83f91296037c06d8069115a174c106859d0b7247946fd514581be036c8a248ad85ba22b41fc514b85ba037c06d914a915b037c06d8069041a16748f281ed0b72393a1fcc0c9129606540c9915f00d235dc6b98d7f1b164aac07592e31af2026413b80cd0df21fec3b783f905ba)))) (q (q (ReplayFast.packedGroup 6 0x1b8c38587310df61d342fb807f042a07c40f78d971c2a025c08180cd003610f41be92c88bef03ac0348001000600fc09b85f7042a07c470a80cd095210f49188e108bef127c06f80db00d217dc6e38e1504ea47b4254859d07be383a2fbc03f000a000401e80eb01be01a434e826f235a0abc06681f902da18742fb861722ed0cfe19d81fb01d601a40d1816d067e1c1c38688090fca1b7c3a386fb0e66304403f803d0002001401f804522fe46b606980df01ae1a7413782a9055e03340fc823d0c3a17dc05d86171aa545fe06980d71a864abc7054c1181d60324034821503e2365c04b80cd23b2450c70b433f81d606a434e833b03360324034869f067e08546cb8e15020604dc297853313510cfe07581a302da06a46e4833b0336032406980d700d245fc0818171182204dc3a5833f0ff635446ea86e300b602f403f8045086238f28bfcd911b4a0cfc09b80fd01fe355c02f81269b930cec07580c901be035c03482131a8a1b7c37188090ff61c1c391874b0352068c6088d9704de0aa411e823f046e3652608c16d0336040c0b78171026e0cfc70a8d511ada09bc154823d12550cfe34f869d0a5e14cc567433b83f60b740cd80eb0192036c03487651b32389404b81030676372402181ad1a8a1b7c40486c30e0e006c09b837d093e12a41ec8e1c867703246cc809701d6035c03492a7255237d40d1917f04ea1c9406687e5087a110437792551c3d07ee0cd80eb0192037c0348a7d0676252c0fd8d971b224a9c6ca92db0fca1c946cc81a306e605b419f433b94fa03ac034809702064a7494387070e1a05b40b888090fca0cfc36f86fb0e66351419d8373182135160348213008601fa608cd4517b637221a2c22101d603240348345235a29f46088d9b1c0e040c94e92870e0e05b40b8880924a6351c36f808117b6010c6e54c11868a46b453e822101d6037c06b806904f644741098c11046e4ac4081929d250e1c2c0b681710ff60cfc3ae837906920c7c6a08bdb1b894ac606480df01a64a0c6cb4c11a35a0d14075827b223a084c53e81330ca6191c18582210192037c351869f0c9e1a74608894b1b2e364495382591b2a062c19f82b90c2e369c15185d321ea488c2e08c1b0bde3062608c0eb04f6447410980df00d21a7c34e809702064a74943870d0e1605b43f287fb067e1bec3ae8379057203341a48617063e054c55c8c0f0be230428d6c345026603240ce822101d6037c0348d931bc2040c94e91ad250e1c2c69f816d02de1fec6ae875d12564ac46ec92b784ee0fe618f8348868b04cc064819d04420fe46c98de102e60d12958c23d00d24ae412a8ddb1b8609c410b8043055201fc947d22d0e950d168d68d3f0192364c11080eb01be035c03481a30dba1c941a2831f0fca37643a6823b046e4ae40dc823d1bb6370c10b82a8a35b03246c98097044203ac06f80d700d205c40d186dd0e4a0c7c3f28dd90dde08dc11e803f01551b76081809724c2055a1fcc0c901d6037c06d80690d460b846cd90ed012e040c1fc816d0312062c36e81a300b20de4391872525721fec3f28df70d961b8c38586fb04ea04dc066849f235a020400d83c706fa4ac28d6c0d301ae010c0228dcb1c5209648d643f985c24a3a110c69d06d6088416e836107f20b8436e928fa1da4a3a958c3d91c554a3e92980c91b36040c04b8133033a03ac06b80690d3e1a7495880810dbe20243618707003604dc1be849f0826155c7168561251d4ac606980d7007a00fc0228d47255e38a2947c0c91b36025c075806901021b7c37188090ff61b0c391801b034a0e049588e28a1db037c06b81ab036243b2929c1330192067434f869d24a638a41f283e91c5638bc25985710aad494e0648d9b0206025c099819d01d6034c034928f026e1c1c40486e90e3e4ac40d2856108a2105421892531a8d4ac606980d702de05c46b18d4700b24abe21880bca51f036c34f869d093e155c2b88e2f094a4abc71546dd81921a7416e836105c2366c0818133033a03ac06d80690d3e05b494781a50e461fec371870b0dba04dc24f85570ae238bc25283e91c5638a4957c38507b14a3e35180c903161a7416e836105c2366c0818133033a034c034869f0ac2155c24f81370e0e202436f86dd255e38bc2598e2b07ca4a3a957c56101a60fa4947c451086238a236ec6a30192062c0b6869d05ba0d841708d9b0266067429680eb00d202040428043042a1b748cd52618d3e1a7438b87150ff6202c3858721026e45ce0d2849f0ac2155a1fcc36b0d3a088416e83611bc20ce41a0896c84430dac07580c901a6037c0348221067e364c04b929d0e0e1c3440487e50dd21b7c37d83f9019a49846e1804300fe085c6ed8ddf057e4afc11e91731a7d498607580d301ae01a4930807f007a00fc69f8bdb0176376c12a8e04a4c303246c9809706d603ac06980df0536376c5ed82bf1a7e08f48e9c03f22e50fe691e8def033637841b892b71bb50cfe06480d301be29f419f92191b2d07ee07580c901be01a434e8213035a44748e4827d0f6e369c39a81fa867f29f419f80eb00d2025c94e87070e1a20243f286df0df61ccc1fc8d43067600fc109807e94fb03ac10a826f22390fe6034929d0e1a1f94399870710121b7c374833f01d6037c34e83f914fa447403f827d000a010c55c81fb83f6) (q (ReplayFast.packedGroup 6 0x84c2a1803525ee127c16e8146a3a711143788069012e033437c87fb0ede2aac8bb86fb0fca1ed437a88090dd2002c0cb80df01ae4a14356927f0a0237f411b92b9047a474c6a75285812e037c06b8df7046e4ae411e91d31a8d49fe069853f0ac249163198456a4671ab428091e3863631728bbc0df01ae01a434f83f1082600e41be8387047637e46ec90ef15b12aae22286f100d2025c06686fb0fca1d7c37c87fb0e621dbc37a88090dd2002c0cb80d70d3e2aac87a840f082610541be838710e245dc91991e31a9a05c492a5233812e378c69f804502e202b28f1c09700d2167c8f683cf00f60f949058d48a2ef01a46d58db91b6a43be2cf8aac95571a7c19f90ef155638b2877c6ad063e0dbc1a5433f8d3e0cfc6d950a18ba6315a378c00b032e088406480df0d3e03ac07680e51b1e36cc6df8dc11b5e34ec95c88711b5a0cfe6dd831f0ba6140462b400b8442002c06480df01ae01a46b88d771b16025c37892e3067e35e411d8039037235d410990a11b1a09f48778bc301da03949728d7aa1df036c2ce859f07b6361a850c00b019235c41108d8b01ae037c19f8d79047635dc0dc8d7504264b8c378809700d21a7430d86170b3a43bc5e1826f21412f0e8b381f8867f002c1108d8b25c635dc37880c91ae2025c06f80690d3a09d419f8d8d0c36185c2ce8bc303f21cd43db86fd019a43be07690a18c5635ea5e1c2151b9235ea19fc00b1aee09d41108d8b25c603246b8869f067e3624555c5011033174c18e8c56867f03246b8809701ae01a434f90f50826361c1be83870b3e360c1f283cf0ede1fec37c80cd01d635ca110c00b0192194c323869d033606641858d7f1ae235dc1108215042635ec6ba92a71af20c7c6e48d8d067e07cc5fc85fd17e90cfe00581991aee088410a8d7b1b9203246b8819b1afe084c6ba92a71af20c7c378809704f635cc07580690d3a2aac19f881918d92aae6c6869f0c9e191c1188c670e7a170440590f50dee362421f80cc903306640058d77044208546bd8dc91b1a03246b8819b1afe084c6ba92a71af20c7c19f85ef0c6631a23a6c69d101d0cfe34f864f0c8e36342e085d321ea3622110c00b033235dc0cd8d7f1ae6194c323830b01be1a741108371183a07ec6bd88190de203246b8809704f603ac034833f0e6a1edc37e86e7019a0ff422192451b110cfe13d869d03ee0ce41a08abe8443002c0cc8d770de203246b88097033635fc13d8d7301d6194c323830b01be01a434f869d044207e42ce874d0c3635ec6c6859f1b0e43d46c4843f019a1bd437b880910161ba439e833f1af20c7c2e982308e9b1bc40648d71012e35cc0758d7f00d20a5c1bc9275182236342ff8ac68de3037c06b81ab036208ec6bc422180d2002c0cc819b1afe03246b88d771ae603ac110809704f6194c323830b01be1a7439a872d0f6e202437e87470de2466c1bc82af24ea187485086171b191bc60cc800b1ae603ac0648d71012e35dc0cd8d7f04f601a439a87b70dfa033439887fb0eba1cfc37880df0d3a0cfc6bc81b1063e0d2c118860110310cfe06481991ae2025c6b980eb01be035c11b92b9047a474c69b4221812e09ec06f80d70d3e1a745e187350e5a1cc43db88090ff61bf43a3875d019a0d2418f8d79047608dc01c823d08260aa46c48d7b087e2062005c0df00d2194c3238133001608843a68aab066e09ec170830b21de45dc8f180e5067e4bdc69d873125721fec6d6875d07f1478e170827b21de44728d6c69f087e110c978433fa2ee0cdc1bc833ea2ff08f411b4aaf81be1a7430d86170b3a187455781fca2ef03246c750ef8192363c109821505c209ec06f80690d3a025c6d7928525de06c418f8bf906921d743af87fb0fca1cc492b81ff23123702555c00b155636ca6e4c69d01be203a6dec5d31bed2b1e13e806901da033437a86f910121fec3a38731055e07e430e85ed0b3a2b1a608c26f01be1a7430d86170b3a18740fc8aafa1de0aba555c0df00162fec6df874d0442032434e8d8f155e2aac608826f04ea09f46d78dad1b8221d415c8616982303246c7809701be035c034869d1b620dcc6d780ed1822370430d86170b3a1874157874b0ff61cc40fc91ed23c530466d7844524b22a446d64aaf8192363c081809701a6037c10a82131b6236bc977876506e630423a6c00b01921d345fd8aaf1b1d2fee0cd8db2955f040c04b874d06d6088400580d301be1a746df8aaf042a084c5fd83611b6236bc9778c1185ba0b1c942827525ea111491d84a31b7a1a649694bfba5d2381a557c00b0e9a0dac5558db28fef20343fb863c9557088400580df0d3a0d8416e8aab04de09f49708dae955701a497b87350f6e1c3c94e474d86d6088400580c9067e363a2fbd27f0e690d1634e8aaf067a2aaa19fc09705c209ec06980df00d24a7438687e50e661d0497b8215042636bc97782bf03620c7c19dc23d045508860058daa83f71a7c34e92f306720d0462e40938d3e1a745fd8c8d068e309a005c221068a07ec005809305ba1d946ef4093801608841a281fb033637bc91e9233012603246c980eb01be01a434e929d250e1c340b887e51a7e1bec95c80cd1bb209e44078df080170d1411081fb0266376c8f39143001507ee0cd80eb0192035c034869f03f60cec6e4833f0e461c943fd87e50d96) (ReplayFast.packedGroup 6 0x1a749814c9d84ee0c7c00b801902ba0ffc1184c998192002c95591c10dc637cc13b8069019a1bec3f2875f0df21fec38580c90dc6365c00592ab1be60c7c06f80db01ae01a435081ed1c2e36bc64c8e15033235ec08181350dba0b740b6816f02e235846a1914504c624aa64cd2ab1be609dc18f869f0d3a1ab462e834f0a020b7470884130072081a371c00b03da1b8a617c06923e91b8e371800b001a36cc64c800b255600348bb86e301924704034869d1b8246b406686f91b1e36b41bc87fb063e30cc616876f0ba630ba64cc00b0dc600341b68db2985f46b406b80690d3e17f46dd90f5082636e41be8387079e0f946da4ad7a1ea394a561c00b255637dc06491c101ae01a434f8043035e006c116837d1563174c93846e380164aac06f80d70d3e1a7435086e30c2e00341bc917715ae2ac45618371054a38cc6fb8e19185e00e40db841304c638b42e98a8e985f002c0648d9b2556470406f80db00d2082410385b905ba0bdc7158d7f0886472a561c6e300161a7406f8617001a0de456b8ab1255645dc06486a1185e2b0c6d38e0324fe098c0db800b255603249658da701be036c03482071c4e0b7417b83491b1a1d7408192409587032400592ab2382037c06d80d700d21a7c561915d042e326410392d124ea00e40db85d3259d3266064800b255647040348ac3019a1bec3f2875f05ba0d34644c5ef129530be064800b255647040348d9b1c662b0c06691bd22b92b0e34e85f10bf63272558c69d01be185c150829f15622b0c7194ab1853e0a84558829f05421a7406f86170192002c9558ac325952b5e005869d01be1b8c30b800d06f24aac064869f239a2b5c64f8c89185e32641118e031b2a37dc356815502a60d1c7008199250e35e256bd2ab06e20a7456b8df6a39b002c955869d01be1b8c30b800d22ee0de406480690d461a848f78371239a366c0528171031609944f451efa3821a748d88c9f185e326430092cb1c6547361b88e33239a10fc221926aa39b0dc40648d9b00164aac8e0806922b603348dec2170df2372c8e687fb228a35fc38582dd25391b8e064800b2556470406f80db00d21a8430e91ef23a600341bc91770dc608f41318265036e21c410482070b720b7469e80cd23621be41b887fb1b362d34385929c9a7b47ec727843b1ca92d3671881991afd1b8e30e80c900164aac8e080690d461b8c9648d3d0332029401f818b237a090c5a68d9b1afe494c0b892a0969b1a741b8927f169a46c459386011b4d46f635180c9014a062c0cc800b255601a434e8d951bee35e40b8837102061b74943834714691b8e0348043042e01fc37187fb0e960aac97d823f1bed34f600592ab0192034c03492c903324aa46ba8dcb1b2234f48de8dc5063e1b72954c00b01be036c95452c981be036c9548dd4a57f1bd406652b190e238b293fc371063e2bfa8f7c00b23de14b430e80c900164aac8e080df01b601a48e9800d033a45dc06686fb0fca1d7c93f8217239a0dc48d8823d2552375c6c88dc50d5a0c7c1a552a9836e08242e181e2a39b47346e5527f819a1bd440487472556453c97d81b7040e0bdc70c51d383da002a8e6ce1905ee45128bbd2dd04e237da8a7c0cd22b61bd4404874725f637dc11f8dca958f47046ca81b117852ab634f843d08824732465c5b11c1d002e34e80df226e002a110c69f087a110471690f51c55002e005819704421bc6378827d04fe3782378cdf104f638ca110c6f10016065c11080c901be035c03488cb1be2369c6e08e331cb2453c04b80cd0dea202436f8aad1c0608ec0dc8d451bad2ab60648da7012e01a48a780cd0dee202c39e871501a6035c34f831f036208ac11e915302ae056c00185011caa103c20a920b155721c46a948cb8de2002c0cb822101921a7c4658def1c6236945558e01063e2ab421f8443045308a47294aad955638040d880c91b4a025c06b80690d3e033437b86f910161fec39e876f0462174c72990f50826392c1be83870b3e2ab471e4aab8192369404b80df01b6035c034869f047600e40d581b9082637547298213087e2f0c2ce859f07b6392a465c6f10016065c034869f0d3a11148e983791556232c04b80cd0df21fec3b79177158e36ac6f08de91bb61ab493f528586e23232563c0df250a2b1c10a82131b8d4a160cb837901be035c34f869d035606b4876823b1b8e1ab46d68dfd24ff0dc42808c8c958f11140348097019a1bec3f287b50df21fec39886f510121d1c0cb8379178607dc2cf82dd250a1ab493f8ac71b7614040fd52858b3a111406f80db01ae38b47158df71c0e140411d8237007208f41f082ab093e17d42a1527f8d5a2b1c1b8927f03f52b1e04b84450d3e1a746468ac724ff140470848cb8016065c1bc84450192037c06b869d1b26366c6c78d971b2a1ab410a83710476232c0d58ac69557002c0cb91d306f2111406480991556364c6cd8d8f1b2e06c410a8371158d474e22286f10192035c034869f23a6252c6c9927f2382365415180cd0ba643d420986f9244636841be83870ff636743b78aaca4ff032406f80db01ae01a411d92b9254e00e40d58d391b2202541098bc30b3a167c1ed8da0a3a71114378800b032e037c06d80d700d2025c06686f90df61fec3f2876f0e621ed4555917723a636ac6d98dbb1b5a4bbc35685010476))) (q (ReplayFast.packedGroup 6 0x32c0a881531586454c6a983fd07e608f412c8c45045e375c8d1873f24831fec36551bd95b210fc7014d699ada066c00592ab23a635a48c0d1cd25bd35a66b6819923a6054c0b6814f03da032400592ab2382034c06b80690d3e033437b880b0e2a1cf43bf917d067643d40b98dc117f636ec64e85d3080608bc20a80a9047a030469d433b82da36e40b781711ad235345ed892b067637428bec0c900164aac8e08069019a1be43fd870b029e037c06d8dfb1af24a7416e85b9041935b60a781ed0192002c95591c100d21a7437191d5237a0674920822704f2033437a86f910121fec38f870b1ada46046c5917d1b7d46066b6800b2556053c37180c9237a0674920822704f207b48ea91c10d3e140496490f51b7646046c452c9829e032400592ab238236e48c08d869adb032400592ab238207b40a791d500d21b8c8de819d2482089c13c80cd0dee202c39e869f02da054c9648d6d1c954b260a9816d0192002c95591c103da053c8ea80690dc646f40ce9241044e09e406686f90ff61dbc37b880b0e7a1a7c28092cf21ea36ec6c4816f02e235ac6a78bdb125608f496452cf8a0236e472192af82e248c2920c1ed001603240ce9171029e037c64f8e1ca37b002c0f6814f23aa4aac37180c9238201a434f81970eb20c7c13b80cd237a1bdc40587150e7a37240ab8015045608c411e92411c96396487a88aca483032400592ab238201a406686fb0fca1d7c0a781ed01a6037c2808ac30d5a4abc1a551d581be1a7c3a692eb1c964c1456b51bd82da002c955814f0dc6065c3ac8277063e03248e080690d3e033437b880b0e7a37248de8e4b1cb235b66df90f502de05c47298d6d1aa2174c495823d045d46f63ac831f0a022b0c8a6c6ad1b071a744b64ac38d3e45323acc69f1c5638c487a85011c591b8e56c85011c01053e064800b255647040348dc9237a053c6d38d95248209e4066414f8eb2372400592ab0d3e053c3718c571586066c6fb8e3325a6174c7164ac38d3e053c3718c570d3a31748ea8dc903da03240ce82270bde18cc62c46e3829e47543ac80690dc62b0c0cd8bfb0dba35fa561d1d5237a3724064800b25564704034819d044e2b0c066827925b6040c6bc4ac39b061b8e8ea91bd1b920544561819b25b64b3a0a7c14f23aa1d648de8dc90192002c95591c100d24b5c37180cd25c20f0c34f86470d3a1944269819d25a2089a371d1d50eb207b4064800b2556470437b880b0e2a056408186e31afd4b5e0a791d50eb246f46e480c900164aac8e0806902aa4b5c06692db25c3066c96fcdf704f238ca96dc00b2556032406b80690d3e067411382791af2380425485011a9237f438684130fca0df41c38771079a0f946fc52d78eb21a7c34e86f50df220243fd871f0e16360c296819b22e72fec5a691731a91360e37c87fb0e161bd4404871f23aa07b400580c900d21a740ce91711b62360c8bec1a322fa4a726c1d1d5237a002c06f80db01ae1a7c6c585011b12104c54583871b0547563ac91bd1b92032400592ab238201a40998197169a37dc7198279019a1bdc405877f25a6475471652d38192002c95591c1237a01a43ac8dc91c6637dc13c80cd01be036c06b869f08262a2c1c38e28829f054c0a78ac3033637245618227032e0f0c00592ab0d3e191c34e865109a64b3c968c2791af238042548cd90c063372967cac3032e07b40059171237a032495591c100d2033437c87fb0e1635f46a484a91c492b0e0b68759237a37240f680c900164aac8e080691bee38cc6d9827902de05c40668d631a8e1bdc5ed892b1016372c11e86c70e7a2b0a964c0c900164aac8e0822b045e06bc6eb8dd50ba64b9a920d1bd1b92002c06480df01b6035c34f92a908262a2c1c38d9ca3f7124427e4dc5882a103a19dc1af0675352603481368eb3032400592ab238246f40348dc9239a033437c87fb0e161bd4404871f0d3e1a746a492a90eb2380c6fe8dad23f637148fa92331c0137161c186f710161dfc36386f510121d9c36f91bd03da032400592ab2382034c06b806902da05bc5ed8d5f1b8a01640219241017a37e420a83e508020eac0418151039a006a3accdc91a924aa4064800b255647048de8069239a033437b880b0e7a0c7c3ac822b047a4b223accdc91a924aa418f80c900164aac8e091bd00d2473406686fb0fca1d7c0f680d301be036c0d592ab239a081c16e86330eb20d22964c1ed01a6037c94152af86d60afa954c00b25560324950c94b0546369a935c5d3080d490606980d7255d47d6064800b2556365403491f4a3f7002c9558dad0192365403486a31a82062c0b891ef1c0247d60cc8d79253a1b7419c81a2a3df1a7c34e86ad0a0229ba8e6c277260135268de8dc90192002c95591c101be036c06b80690d3e103c209841f10e210546a48e031bf209fc54580cc9a9346f4064800b2556470406f80db00d209dc0668a8b1b3a352401f920b1b692a2e37c87fb0ede0df401c806907ca2a2c1e751cb85ba081a8decdc90786002c95580c900d2110c2208d3d1b4e380c1138e5910e238cc0cc8d53063e37046c681710db937266e481eca28b104c6fe4e2797f636fa64cd1711c491b8e8b88d7c83db002c3718c991c0e07b40064c9980161b8c64c91d903da385a50ec171143938662e98231045e005419a8156993f) (q (ReplayFast.packedGroup 6 0x25c34f869d0a02451406c826b050e0a44149828d0a7237dc3ac8e2d1c0e103c20f841301da0df495792b18b3a47d631386128a7345141468291050e09ac06c8501004e025c34f91f521ea103c438841f08260df406492a90c4e01a434e86130b3a4abc6f38e0f042a14e2957c069088247e492952a981da03946a1525380d21dbc39883cf07ca378c70581b1042a07e2064c501012e01a419f8df315b237646fc80e5007e110410a80c8a3eb0a34148828704d601a46fe8e111bd203b410a86270a7306c434e86130b3a07e45e187310a721fec63a873f0eba08ac150834a81930f9406480cca3a70f9461751a3842a2f0a8c7c69f0146104c016880e8dd7028411d802b0dd545c67088dfd066e1a8407a8dbb06f2452e6a782651b6b090c93f480f8d3e028c8a5840e8dd71a840508237047603840dc8db4844b0f340aac49f0289009e0a98155044a203c01380dd05261bac71840279b16002c34e80271c620da41b282dd06d64a1c6df4027863e1bac700802b004e08ea407c153012e01a4407914504d60a1c149828d0da637dc1108e0701ca00fc12192090155454e01680e0a28b1a7489b4dc9847e07aa407c5010d3e0c7c407802b004e00b406e823b2289089603982250dd638c414992631c491bae005869d0d420c7c6e48e00844b01cc407822522861d62112c073101e14040aa8153012e01a434f844122a6450c3698e2d01ca00fc051840f082610541be80ad0dda1bac3fd880b0d961bdc00d82250199454e039800b0d3e1a740a78dfd1bee028c20782930c2e452e22580e0901f002c34e86a1063e203c3718dc981420a3411b823b0372185c070862b1b6b03d41344d5981420a3411d80390d3e104a407c31f0882140404b80690d3e1a740a78dfd1b5a0cfc051840f01d600fc20a920b04d609c46ac414f8d3a0a3489b40c98df248b4041400b8d3a037c064814f01da03940058d971a7221c440792a89afb16e41ef4d698d3a185c64f862b1c1d310e72c84a91b1924ae32886470786134c34f869d1bee35e47008e0309521ab466e48b390e23542369ce311a8e1404958433f9c02350428088b283db18ac6f9400b829e03b4075800b1b5e07b48b88db083db053c07580e51a7621c46dd800b255636b48e98dc10ba61a7c6d981ed063e0e0462b8db507ee10c462241ed829e03ac0728d3b10e236ec00592ab1b5a474c6e085d301da36bc06280c9238236cc19f831f1b7e06646b9810303da36a40db8259231d07b60348043035e1b4c118414f8016032406f869f029e07b46d090f5193e4aa236ecd8d1c66040c1ecc31f02b907b6495814f0192002c95591c101be01a434f869d07b2066c0cc91c31b9207b46b490f5188635f438a880b0dee03349309269063e317462b86dd0c0237026bec15902b6040c18f8d7e9887037c005814f0336470c06492ab238201a48de91f5019907b66e483d90332066c495814f0192002c95591c100d21a7c34e8d7d03da0cec87a926124d2040c18f8c5d18ae057430087171b822b0c3fd817107ea1b2c3858d53253a310c8d1914a867736e49578d3c83db05b46be8dc901be002c0a783d90336470c0cc892b03da032495591c101a601a434f80cd0dea1bdc404880b0dbe1c5439e877f22a60cec87a91d50206057418f8db31c5a494c9358007010147566bf8d8922fb3274935433b9c560c7c19d4d7d9b92037c005814f07b2066c8e18199255646f48be43d980164aac1ec8dc901be053c8e1822704f207b48b88df487b3372400581ed029e475449580c92556470403480cd25a245c40cb82270192002c95591c100d2033437b880b0efe24ac34f92d725b643d41ec8017020649ac6c443d9a5b64b5c34f90f50192002c95591c100d2033437c87fb0e161bdc405877f125635f46a4849f07b249ac70f43d981b60df41ec52db829e387296bc00b255637d2968c6f710161dfc39e87152382034c34f92d102b6056400b92d7063e38ac71990f524d638b296bc6fb0fca1ed437b880b0efe37dc56c8e011c06100435684150a7e4b4e2b08450a5a3034c06b869f02da4b448a992d31c5636cc87a816f02e238b46b18d470ba60164202841501794b4e34f869d063e0cec62e8c5721ea22b635688aca2a737047199153063e08f40ae801504554b4634f869d1bee380470186ad13511bfe37f80cca5930c7c2e98335045d45ce6c585011b1135b672c8501158524ae0a7800b01be1a7c6b6819b033224ac8e19173254635a487a8c9f24d20c7c93086dd259149866c6843f1b111b7603486dc9ad306640cd814f0192002c95591c100d236e46c38d6902064982951d2ab1bf6327c8de51c3a38609dc13c8e2b193e38ca8e1d2ab1bee37ec64f91cca2e724ac6b681990336053c064800b2556470406f80690d3e033437b880b0e2a1cf46b490f5193e47d48b98157002a040c11891c31b1945ce6b6892b23ea1be43fd870b0dea202438f819b0a5a1a7c34e8155063e45ca8fac6f90ff61c2c37a88090e3e066c00592ab1bee47d46d64d699b0e37ec7158103254524ae6b681991ad2372449592c9a35a3702495c00b2556053c8de80cb02a2054c0b681ed0192470406980db00d205bc0b892c9087e48c46c48d6b1a9e390c5ed892b1ba608f402181af04561cfc3fd86cb0e16006c6a4837d259f127c1ec52c982e2) (ReplayFast.packedGroup 6 0x8c218ec0c91bde009c72c843f012e01a413f80cd0df61f943af831d1c2a08541a5861d07ee03542298415063645c421f80cd0dee202c3bf85ef0bea100c00c8bc287ef002c375434b84fe033437a88090e8e0db4157431d81421bdc40586c70dea202437480c9012e01a414092b9046e08ec6a8823d035600fc6c180ab07ee054400d40c9804e002c29c80c9063a0d2c63a80e50da60a3c629800c98eb03240138539063a0d2c320827901464bac04b80690d3e033437a88090dd231d40068e07067e1b4a63ac539063a1046005834f8506314a1a5c097063e31d414192a901461a7c63a8413070e0df401c828304ee087487a92eb00d21a7435080cd08221be437d86fd0d5a1fec3f287b70ede1d7c3f3834f069621c41328b151b8a182467c82a11c1d371616e80750b3a082a67cc0690c120f3c15083e51c1531d663a80e5229a2aaa63ac277043a1a7c87a92eb001601a434e86a1019a1bec3f2875f1c661044356834b10e2430c8c7826518ea2c541508e0b18820f947074411a5d609dc03480cd0dea20243748e1701461a7c555833f848637146c1431d819214e4013831d067e104407286d3050a4aa2208c0270a72032418e833f0c82028c34f8413070e0df413590f525d6025c03480cd0df21fec3b78411050a498c957859f24a51046013864100d21d646f090ef1c510cfe051869f08260e1c1be826b0c8e43d432785c1043a4bac04b80690d3a0cdc18f8295067e0334072923115561ab4636859f244d0cfe13586470c9e170434e833f0d5a31b463985ed0c6631d219fc6fb0fca1d7c37c87fb0ede191c32785c125d601a46f88e4f1c7e0cfc1f2853707990c7629c800b063a314c954431d8192009c208864104f2191c34f853921ea193c2e092eb012e01a406686f90ff6474c9318cf90c821a74937859f063a31b2937cde124a71d5c6ef4cf984f2028c005869f0a62430c8c7840f082600b41be80e124a611242fe85f519f1498e3208e2b1bce4b8470751d39c6614e28a9c2dd06d1314e051869f18a5104601386470d3e14e487a864f0b82032404b800b0d3a0c7c20886ad18da31cc2f6918f18e9104620880e5155510466f881b104ee1a7c87a80a325d601a406686f50dee202440586df0e7a08ac7198e171516090c1c38d53084e1042719c69f0146002c629c0fb18a3454c209433f8d3a31b41a781f3157d032634f853921ea009c97580970016191c34e8651067e190406492ab0dc637dc147836906ca4b8c16e82fd06d635e42698dad020612a4943923b02a631443018c528193009c19f86410a72028c97580970d3e0324719826b05160a0420987591bc2381c1c3859f01da08548e98e289c67032429c869f118f028c93748c58bde17d4901815314e519061138e3281930cfc34f853921ea009c975809700d2380c6ec8df704fa032497191f90c8103260138e031bb209f419f8df70a72028c34f828508260e1c06446418e16002c34e836905ba19046bc92631be90cfe29c80a3004e4bac04b80690d3e1a84462826b081e104c20a8039004a0df41c388c725560a0c3718df91be601141f280ed067e033405286f504ca20243748767015e0eac5a4858b03c9231e29c88c504d60374463828125ca4aa643892a8a5cb009c323869f0a7243d432785c10146104c1c38037081e4bac04b800b00d21a7432880cd0dea1bec40487e50dbe1d7c54586ad063631cc1a78c6d05ba17b463a844718ca14bc629814309a52a2e0348df11c9e385c71f8215008a0f9404148c7804e231c70148c58a72028c01392eb012e01a434f92e3118a01d495586e3239a03348618df91516104a971c0a30016038c072833f047600ac07048c5804e0cdc378869f0a72028c975809700d2033437a88090dd22314463926f847600e42094d83807e02ba463c6ad004e191c34f853921ea193c2e0869d0dc637642cf831b18d9231605180970d3e380c11b823b047a00e40dc84111bae10542128043015e354a29cc501004e4bac04b8e550a7223146fe8d831c5a0a3c14288c725c545c61b6834a9b07009c2808e550d5a23146fe831f1b05435e24f8148918b14e413580270a023954975809700d20a2c1408e2d1c221ab407680cd0df61f943af88c506960dc46dd48c58a721404145831b1c5914e601385011caa4bac04b800b00d21a7486b8dfd04f22314716836905ba231c06686f70df21bec40587fb0fca1cf438587310ebe49bc29c48c781d636ea462cdfd0d3a0c7c35688c7118a038407d9170a5bf395432786470d3a4b7a86bc0270a023954975809721ae03b40728e112572353a971cde91c224b8610a8a90a5bf17049158c6ca4df0bf494e91728a7309e4005869d1bd249bc716836906ca0b7429c526f9bd206c413c8097063e1ab4115832d0695435e03480a117a608ec6f4802b007206ac0dc827d1ba6084c5e1859d07b648aa29cc06922c2085470f83731c21009e04b800b00d21a7c013853921ae028c87a8d590826392c70083871c7a01141f288711aa20394407826b050e0a4470a8def048606c410a822b010648b439f480f81461a7c209802d0d3a203c30b50d78a72009c04b80690d3a394c8a2826b050e0a44149828d1c2a37bc7188e0101da06c410a92db07fa49bc86b52db80d21a749588bc2a5af184c30e824122b54b461b98e248a73))))) (q (q (q (ReplayFast.packedGroup 6 0x363417088aa8b430fdc13b809700d2033437c87fb0ede1bdc405873d0e2a0c7c013800b0d3e1a742d087db0abe156c24f8de3134a0f326f1c3e70ae239424d2c73d0e2a025c00b801902ae204e19a822a8fb70c7c13b80971c3116862d087db126639523edc3f704ee025c03480cd0df21fec3b786f710161cf438a802700161a7c34e8c9d235e0a442af8de30ab516864d283f704ee025c03480cd0df21fec39886f710161cf418f80270a5a1a749318de91c2206c410a823123da15f42ea85a10fb6203440986af157d498e1fb8277012e01a406686f90ff61dbc37b880b0e7a1c5410e8337004e002c34f869d193a22ec2af8295093e4ac41ea51af87ee09dc04b8069019a1be43fd876f0dee202c39e8715004e327445d49a58d3a46bc4d28e54a35f0fdc13b809700d2033437c87fb0ede1bdc405873d0e2a009c005869f0d3a327445d855f0ab60a1c6f1c49f079a15c464cc3e71cad22ee00580690d3e1a742af855b093e0f341ea83e70b3a186c2b88e5687ef009c04b869f07ee0fc405190f5081e104c20a8039070e22ec5178bd31ab208ec11c8281047a32645618de71c1e38dc10a8045246246bc9374c998d3e43d42218e3f15562a2c022929f015d28be051869f08260e1c00583f1066e05343518ad91bf2110c1f28e0310e2203c6a0818b050e36b41bc81711be60dc451748bb8d3e1a74005855f093e028c209838706fa00b401c90f5066e01a445d8bd31ab208ec3788281019a1bd437c88090ff61b7c3b78a8b19324aa46f34c9980d20f341ea83e50b3e378a45dc69f0016028c209837d07e201a456c88bb0ede1fec37c80cd04d6203c8e643f7804e002c0f68c9907ee110c69e843f237a01dc8ed80a117a6498491f82e11b7629f4708828123a50fde64c827f004e025c00580690d3e1a7406686f90ff61dbc38583f7255637f486b8dfb23b64b446bc50d7a5560e0c45dc00b00d21a7c34e855f0ab6127c1e683e711750fde64c802722e2498c86b802704fe025c03480cd0df21fec38583f725c7002c034869f0d3a379c8ed8d7725a3157c08192c9893e04da1fbc0a104fe01a406686f90ff61c2c37a88090e8e0cdc005869f0d3a0fdc06e855f093e4aa48ed92af042a4b2411c823d06da0aa2964c6f90ff61cc40348039035607e495cc59d07b54abe034919b027635ea954c0a10df21fec39886f510121d1c13f800b00d2383c10a926f047a08e401a81ab03ee0b7417081431b0d49be13f82a906e236e286bc0a104fe025c03480cd0df21fec398876f00160f0c9378de92456384410a81f903fa06ac00c82dd05c208ec1ea8d8901ba435a937c09700d2033437c87fb0ede002c34f869d070646242af855b093e0f341f38ded8ae237b28c4c38300d2033437c87fb0ede002c34f869d2311498e050800b244f0a0411d802b23a703ec070517184fe025c03480cd0df21fec3b7800b0d3e1a746fe8dd923a637ec8ed91711af1474e00580690d3e1a741c191898b3e30be61783d49933009c0f683370016194c3238e031caa02845e98df1193234f41fe91db0616363460e810305c237045fa8153250d326670180a117a637c419b86f1012e002c034869f0d3a033437c87fb0ede326472791db1b1a45c62af810305c2453624f923a9933002c34f869d070632641f38e571c6715c42ad4c99801601a434f869d079a30be24f855e95731be43fd87311c0602845e98df1066e1bc4005806915720a0410981ad047607dc015803505ba0b840a18d8c83db025c034869d19324aac1488c9f0c2e37ec7198c2f0ede1fec37c80cd04e207b264cc00b0da6371464c8e3323b633e46ec8df31af243be10a8e3d85c24472719cdff029e37ea6ffc43b11653716138827b1bb5326600586d3012e01a434e80cd0df21fec3b78731185e37146fd8c991bab0a348c44dc58d3e1a742af849f012e476c67c8dd9063a35e267cc28d0dd532660348de71bf6383c050828d047608540d581f8985f1a7c34e800b0abe127c2ad806911660e0c1ea83cd0b3a0f9c30d828d117715c46ff48b3829e37f2369c69d13490c7608180c985c248ea013c69f004e032418e90f51c9630bc45984111c6214e672c86d304f2110c04b8069036214e42cf8dc5178510464598097063e1042459c0e51165104672c82790d3e43d47258443014601a406686f510121ba42088e1510e20cfc6a844118d3e43d467c8e591c96110c13c8069019a1be43fd876f0e62104472c82791c96110c00580690c9e191c6f785c10362167c0ff88bb07a60b74170849f0292362a617c0270192396434f831d21ea392c22180a3012e38045e98def04fa167c61780c91c020c7407692e305023852617c0a317a637bc67c869f21ea392c64c8c2f1b8b085470a4cf98d3e43d472583e5218638f264cc00b0502314a18ec0c9063a03ac6df4c758b3e319a1a5c28125710c7601380c91cb2394c21f831d1c620d2c369cdef193200321a5c027019239641a58e01012e14e49708e148a73002c34e828525a20d921a5c097001601a434e80a117a60a2c6f7823b06d209f40d581b905ba3754109916703ed0c7601380c91cb210fc04b806904fe033437b880b0e2a1cf418e92ab1c02174c18f92c9046200540ab431d804e032472c843f012e01a413f80cd0dee202c39e8def063a38042e9831f0362) (q (ReplayFast.packedGroup 6 0x1b148ba86c5004e4aac3a681510d3e38ac70390f5188a45dc93491a68d8b009c005814d0d4603ec460809d1076062c0a9882a804f1d3434f80270d3a002c2ad85610abe127c95485eb23a24b943ed8571139e43d48ed91e70eae1b148d691d924c2040c53e8d4905ba1c1c1b0880906d62a4638f81a88d8b17ac04b8069019a1bd437c88090ff61b7c38f870b0d8a0a2c9738215152201fc6bc8003026d4b9e6bd81031a911b1600580790d3a0d941b586c5035236ba4e7c6470ca2379c70784cf139e3872972d1d10e9a1a7c013869d0016157c0a686a30ca6191c14280fb06ca0da41b99165060e0384261809d1b7235340c581711055474695485eb0e9a054434f8e2b23a243d493452a982a2190495492d1a2861902954c02702a21a7c34e800b0abe156c369874d0ac2127c04b8de11c56381c6d990f523b633e47028e2d1afe37dc8d383fd020606c46a487070e1a20243f2871f0e8206940a98230a3a31bc48d3c74d004e1a7c34e800b0abe127c0a8809700d238ac8ed8d7f020637b606691d1026d1d36013869f0d3a002c2af849f0ab6054404b80690e9a37b44998641001a110c70391a704e60f9c8c7c0cd0dea1be440487fb0dbe1dbc0408007079937b63a68151004e025c0348ded0c82110c64f87db1c7537b634f80270d3a002c2ad8151227237b421d92a907ce378c8d38293231e185a954c74d227237b421d8151029a1a8c350914505260a347038e2d1bee21c46a38265031636cc0b8824313b144e634e826b226d37b6013869f0d3a002c2ad81511bda0f9c89c91a78ae238ba6f6c74d004e1a7c34e800b0abe127c04b8069019a1bd437c88090ff61b7c3b783cd06fa001c1c18e0b0106384410a8de88e9b0f0c34f80270d3a002c2ad855f02a2025c03486470ca237b41a782830e9a190469e91f904f2033495491a71c594aa61c1828300ea127c00580690df21fec3b783d50b3a0824018925581f6230291cc4ed077547e6955869f0d3a156c2af86470ca237dc8d3c57106d20bf4267474d85061d326f6c151004e025c00580690da619042218ded193e38ee8fc876e9c330a146294c9f88860f0c34f869d0016157c24f855b00d2327c1be83831c1648ac6f183d29c171a7c86f4ded8d3a09ac13c827d0de20d946ec8373014203ec8d34c9f88861a7c34e800b0abe127c2ad8069079a0f541f3859f1bd931a630e869d18e617d49018c688fb709cc13e8dda82a3009c00586530c8e0cdc0a880e301d603b40728daf0b420c7c69d809d0fb623049188dbb1b7236ac8ed86d3061635cc6e08c1d85c223162e98bf48fb7054407580e51a7602740768daf0b420c7c071800b118221c43ed48c180ea0a0c07047db8786193c32386d30b8236ec6e08dab0ba631d22d0cdad069634ea1fbc7150e7a1f6a0a8c02700161a7c34e86a107ee087418f85a107e2028c87a840f0ab6054446088c5069e383c9188e19255202941218ac30c02099458a48c58d3e009c87a869d0016156c10e814d0d461a8446286d31c1e48c4052824304ca36e40c5817113ad2316051869f081e43d41f8814d0d46193c323869d1586170491880a5088e0cec0c58a29118a28b2460c151004e16841fb831f08860a844604a1d8522203a150c0a30d3e104c1c3869d0016156c207831f043a0cdc35086d310e215c4223826506f228745558c3d16020a846104aab87ce0f9471d4a1d8d4605340c58e0b1a8636bc1f28a1c9183028c34f8413070e103c0a686a31c7e109455583e51b82062c50e41518d3e009c34e800b0b42156c2af849f0146104c1c3837d081e105487a83f704ee025c03480cd0dea1be440487fb0dd21dbc38588c11c6e01140a892e3069e383c9188243015d05462d080a30d3e009c209838721ea1a74005855b06fa157c24f83f704ee025c03480cd0dea202437c87fb0ede230471b80450dee202c36386e90362006c0a89254918301a41e683e707ca15c471d45a187ee0c7c0138097001601a434f869d0b42157c2ad849f0ac226944608e4300ee476c6c48103026e1c1c386870b10121f943fd871f0e821c5c0ab8c1d1b7606a40b883711a9e384404e828323a531161488c9e983b362413b83370ca6191c34e8de9061606c4170823117f2447430082151caa1b4c70848c1804e0fdc2d089a50d3e1a74005855b0ac20c7c13b8097087e0fcc1fe8c451182230c60e8e1924c61c1c3868447089220243f28dc118de038438f8741050606a411782a11c2d38661489238983b002c19b86530c8e30743698d3d1c3237c48ed82e106162fd260ec3370016194c32392a923b60c2c60e837918594aa619b8e0f1b720de4937c371185948e634e84470c2d269634f869d0016156c2b08069078610ec69e8de3228a36ec14382911c2237a410a8371010a48e40d445a187ee09dc0138097001601a434f869d019a1bdc37c880b0ff61c5439e870b0b4226943ed8e4323b64b446c449a58b420fdc13b809700d2033437c87fb0e16009c931893313492a261488a88a4c71a7c34e800b0abe127c0348e1923eb040c09b49a58d3e009c34e800b0abe127c1fb8277012e01a406686f90ff61c2c18f92e303620c7470c89a5235f47d4728c0690b3a2f0c10a88ca934b0a1c4d24e199c9e476c6c6431d812e0c724d2c3370016194c323874d1c9e01dc8ed91d30616) (ReplayFast.packedGroup 6 0x158406a88e388ae1874304859d07bd055617e8e07012e01a44098e1704fe033437c87fb0ede1bdc405877f004e002c34f869d11c64aac6f981550c060f9c2088e331c25238e70b8c9f11c5204e34e8a8905fa381c0138097001601a46e28ddb019a1bdc40587150e7a33e46f992ad102533c634f91d699d308549294cdd893e12e418e8d8c99b3025c03480cd0dee202c3bf8715004e00f40038003000a00fc20081591932354c20a816d047a030a64ec2371bed326604b8069019a1be43fd8731004e08548ae81f705ba07ea55cc00b0d3e1a742af84c3093e4aba4e7c00b19f1239e9078ce691c70f0c323864f0b821a7c34e8e071bb6385c70a88df8d5a167c6754155812e01a417e92dd019a1be43fd876f0dee202c38a821d004e002c34f92ad116e057407e801702060f340aa8d7a9177025c03480cd0df21fec39886f710161c5437a88090e8e1b7c013869d1bb237dc10a91a90106167400180050c2605740fb861d06720aba3edce15095235ea3a6c69f0d3a33cc67685fd19d1180e70383d91c2d14e637887db13bd0d3e70282751bb50bf6013800b0d3e1a7414b874d00ea0a0c17e834f254635a429c864101f60384473860111c514e6013800b0c050d3e14183c318a61b4c69e42fd8e9a0a0c9558075052e009c0a6800b0d461a7c34e834f0a720d941b4836b05ba0bf46b48227117603ec62980e1013a238c0c585d310ce36ec0b88d4e9177002c6d68d7901f6040c0709287013a05c46a04539869e1d3414192ab00ea0a5c0138097001601a46b491c3019a1be43fd870b1176327430185389177190407d8c5319e20382301c69f193114e634f869d1c0637dc35680fb11ce03821ecc69f0d3a0c7c3568c5c869f1d3414192ab004e025c005869f0d3a0f0c1a7833706d20b7417e86d3044e180c08183d90a72157c8fc849f04f248ea1ecc3c30c8e194429684d307b1180e1a7874d00161a74141836905fa4aac013809700d235e462982791b1203345ed91e70ded0f6604b869f0d3a040c2548cd919ba180c91d434f8e9a0a0c9558027012e002c034869f0d3a1b4c8c080cd0dee1be440587fb0efe1dbc55c89cf07b210442ad834f11be378c1c18bdb1175273e04b80690e9a4aac14186d32302033403a802700161a7c64c89ce957337dc3208c5317b638b24e7c0270d3e1a744e78ab899e323747164c9d85064aac03a802700161a7c34e8c0f0abe30e464cc31f1172474a61cc49f00d237ec26191f51af1303e34f8e4b1c02396487a831f2142394a1ecc6f90ff61dbc37b880b0efe1c543a692ab004e025c00580690d3e1a74208855f093e0d3c1e688df002e0f62208c027012e396470084111ca62f6e1c1926a8a7314e470048df8df21fec3b792ab21ae37f23a6c74d050a002c34e836506e64594013869f11be03ec62986d301c237a411380a111c6174c6ec48df8e9a009c3698227050a002c34e836506e6459434f88df1c3a43d407d8e1f01c2028447185d31be9237e3a6828500161a741b2837322ca009c34f864f0c8e0f0c36982270b82167c46f91d295af002c34e828506ca0dcc6d84a91a39e0332456c27522c11d363a680fb004e002c34f86d30c8222b4715807721ea38b446e80e1050220646fb48dd8d3e02846de88e2915b19046f0869f0c9e191c34e83c30b3e170446e88df19ce315467580e10bde0a046748df70566088c59e474d804e002c34f86530c8e1a743a688ad0ab61b4c2b08ad7067643d48ed830b24c207ec548923f05c2304c3008c0e9523498c3838dc110122a4219dc69f0d3a002c2ad8027029a1a8c69e8871218615c40c58e370676391c1f48a3c95af1a7c34e800b0ab6009c0a683c3088634f462990c30ae20a0455592cb187122b634f86d325d63964221843f15ae33c23a6c09700d222b436986f1019a1be43fd876f0e161d3464f92e3115a025c034800b004e1b4c37880cd0df21fec3b7870b0e9a327c37a88090e3e1b7c34f869d0ab615842af849f0ca6191c18e8bdb23b60c2c6b981fb03512f6e6dc81a51a8a05b40b88dd117b635323a6c69f0d3a002c2af849f0ab601a4931857119321d32472c2b9046d22b6013800b0d3e1a7436988ad1bde37c435680fb18ba239447380e1063e4b12456c09700d21b4c37880cd0df61f943da80270d3e1a748d383c321ea3274922831f18ae22b462e524580ee002c9228e0125cf03ec8f15245804e1ab429f856101f64912972c17123dd327604b8069019a1bdc405877f0e7a1c54013869f15722b0c07d831f0362327420088b902b608ac20a80a902da08f40608d52a34f1bc4013800b0d3e193c323869d0b8233c4972859f11ba339c62a8ceb063e1ab42f78e01234e33a2972c6f710161cf438a8027012e4b92658c6ad105633ac1e58cb0a5cb2ae418f88138362204c0ad52a98eda479e405877ea3c7028414080e0a3a3028c2074cf18d3e193c323869d1c96393c2e086ad19d6317467888e50bda0c7c6798dfb234f0a048d351a980d2033437a88090dbe020c0028bc2a34f028411b9175857603824e7c6ad23c520ae35685428eaf37641a58d3e8e9b0f0c1e683d306fa0e0c705922b1ca91b166a3834b1bed05460138097002e0e0c0ae831f1165009e005869d02a2009c07180eb01da03946d98daf1a760a141b2809d2351009e005869d004e))) (q (ReplayFast.packedGroup 6 0x7ec049453f829e0bf421d84411c220a8470a415b829e0bf4013800b0d3e194c323815b25d607b419f8443087e46f40508bd304520cec1bc91ad21ea476c1858e2d08230dc404942298d3e08a219fc69f0c82380c0508bd31be20de46e0821506e22b020f6d1d91c2d056e0a782fd001633e46fb815b15b20fc421e81ed1c01056e5178dfe82ab33e46f9414f85fa009c0aa814f02b6089c0068539067e33a4202c06900f21a7c32786470d3a2adc5678acd0bfa088c2e985ef1596483487a85c0867f0bf40a7815b001a14e41138155004e025c00580690d3e193c323869d1572376410a8acf159a17f42f78acb0b820f0c56c80cd242a456a0add143029f055417e8027012e002c034869f029e4aac8bb80cd0dee202c38a873d0efe14fc301833f02b6190471590f51c5a23742e9926b080a005c00c841502b208b40b6823d0486351c07a80c082b745dc04b869f063e315c45c815d02b60054080810302da08ac11e8243047e48c43a691d507b2174c60791db1c850cfe301853f012e01a40aa82fd029e4aac8bb80cd0dee202c3bf86f510121ba4013869f082219045ed8e2d014621c419f8d468823180c29f809700d2055417e814f255645dc06686f90ff61dbc37b880b0efe1cf438a802700161a7c34e831f18ae317445c815d02b6005c00a810102da08ac11e8243047e1d341ec85fd185e10423a6cd6f1aa6375c02f88ba8c0714fc04b806902aa0bf40a792ab22ee033437d87e50f6a1be43fd870b1bee37d43018dfb0e9a20ae03a8d7c8e9b380c013849f187220ac6074603829e4aac6fb853f02aa0bf48bb80270016180c37ec1fb06f2024a301d2ab012e1a7c34e82dd05ee24ac6bc855f0206453229fc933029f0554013809700d21a7c0a786f1019a1bd437b86f91012202c3fd87470e2a1cf43bf87310e9a14fc3018e2b1bc2190487a82151c5a47b4935859d07021b768648e288c07009c37880970d3e0c7c62b815d002a08ac12192310c06490c6f84603812e009c18f815d01fa1a7c45b869d18ba002c034821522c247b416e8c5502861b7229fc74d012e01a40a786f1019a1bec3f287b50dee202c3bf86f510121b7c0aa82fd004e002c34f853f1c5637846fb807721ea1bac10a8e2d01aa180c8648e29008a0e04041840107d210541ef8e2f08a2127c25985610a7638c2301c0a1019a1bdc405877f0b3a2f0c0d580190472100411e841522b61874229453f8e9a025c034814f0de2033437e87b70fce1bec3f287b50df21fec38582fd004e002c3018df11bce376497180771bde1bac41586ad0a7e035424f856111c5180e3a6809700d2053c37880cd0dea20243a38155004e1a7c34e8215139e028430188e701ba16745458acf18ab1a7c2fe85f518ae0cf41574a8b82aa085404b8069019a1bd440486df1586393c66c90c9010638fc1f483df19ba395a4e7c74d029e055417e80270d3e1a747018ad907e245c460786ad06f24a146d648e78142033437a88090e8e2a445e182dd035607ec11c823d0551180e050860302a91d3604b8069029e1bc406686f90ff61cc437b880b0e7a1c5437a88090dbe05541e1874d11ce0c7c6f08641042a167c8f648e78c8e193c2e082fd004e025c34f869d18ae317445c815d02b6315400a810102da17f41158d6f151608f412180611aa622ee07a80ba8e9b191c0a7864f078617043788155004e025c034869f0d3a1d346f08df70c820854050859f19ce2f0c67581ab0bde22ce11c8819847a456a3a6c027029e191c32783c30b82025c03486f1019a1bec3f287b50df21fec3b7869f0d3a1d346f88c9f196237ba3a6c02705fa053c323864f0786170404b80690de2033437c87fb0e621bd4404874702aa002c10a88b301421bac06a874d0c3a456c157823d03f608e416e81ab03ed1d36323864f07861704013869f0d3a20642cf88e70e99206601382fd0786025c03480cd0dee202c3bf86f510121b7c34f8a8b218639541c1881891670f0c34f869d1c06493c2cf8c55068e33aa301c23b0c0608da0a7c2fd012e1a740a788b325ba22ec6f081b1235d22ee04b8069019a1bdc405873d0e2a055417e80270d3e1a7418f8c5d117205740ad801502da08ac11e8243047e22ec03480cd0df21fec39886f510121d1c34e821522c239441a0926c91670bf400588b319f237da459c14f02aa0bf413889cf15b23764313809700d2033437b880b0efe0bf4013869d0c2e184c06a8e5108a600648ab414f829e0bf496e8155004e025c034869f019a1bdc40587150e7a22cc6f0831f117205740ad801502da08ac11e8243047e22ee69f921b1b8522ce37c87fb0e6201a434e821502a34ac48f6414f82aa009c04b80690d3e1a740a791391bee033445d86f707ca202c6fc87150efe189c86181510c2e22cc06a88198802204e20a84528c0706ac11e8c9882ab0bf4013800b0d3e05543018e17102633c455c88191be52ae614586ea902700346ed8e170d3e193c32386a10786167c2e08ce718aa2b2c1098813043a174c1118e11167a21c413248139be60a2c6e34603a286055617e8027012e01a470388131c2e09fc06686f70df21bec37e880b0ff61f943db87150e7a1dfc38587b50fce05547078cf10c064aac8be8df28c0701dc7038e1704fe009c0058ddb15723854301882b0d5a37cc24f853f0dd6) (q (ReplayFast.packedGroup 6 0x1a74110855f093e232c6ec8d771bd2026409b870d0fca1bec37e80cc91971a7c005814f0546239c04f915f117605ac01480371b8a232c478821507b628ba478c3db1c1d232e34f869d001608842af849f029e0a8c473809f22be461445d816b005204244e7828d01fa3714034859d1196085449591ed013206c439a8e510f6e1c3c37e8d8905c204f237ec6530c8e0c2c0a7894b07fa1bf2465c14f119508860a782a311ce027c005869f02d600a401b82211bce16c41ed4221829e0a8c473809f22be002c8c288bb0d3e05ac0148109139e0a3407e80371b8a088410a892b145e0f6c4788e3d1b1128be71e8d8691e306c404c80690b3a39448f6843d0e6a362c3db82e1239108860a78e111c1e466c6bd8221013648ec478849f07c1273e00589a581c223be35188ee925738f46bc48f19be608840d88e5091cf3714013800b0d3e1a746cb8da31b42364c076821511ce157c2618e3d1ae1239e013800b19f236540d8809b1b2e085407680690d3a36945568e5125ad0a8e00586a30d3e0a8c04f918502d600a408488e705220384477c0f5031d239e151915f029e22ec6e29145051a1d3470888dd9bd243bc6c448bb81d603b46d7474d870610ec04d8dc50d3e027c005816b01fa457c03480cd0dea1bdc37c880910161fec36f86c70e161cc416f874d0ed735dc91b81368e9b1a7c04f800b02d6042407e915f00d206c400d80411ac2355410a82e122c10b7e34f809f001605ac0848df31abe21b46ec42a3804e1a746d18a89029e009c6cb80271b2608548a2828d1b2a06c421d809b04e203b496d4229a5ba45dc6f9414f804e252c005869f0da608a46cd8641013e05ac01b8ab10452053c1408df684531b4c005822925560a0c0ad82a28453009c005869f05be08a405190f505c7104c6d0803702d508a616f86d30de2252c00580690d3e194c323869d05c6027c8af816b02b60c2c014803701fa0a04114855f093e1d9c3b585d31bd2390c6c481b105c21d3409c476b8daa37f23b3c0691b1a380c6f88e4f05c206c438a874d8e1a1f9439992b903fd08a6140869f013e002c0b580fd22be252c034869d081e1b5456c82291bd236240d886ad05c22fe409a82230e1a2bf43f282b30e66307c2f681fe8dab1a7c04f800b02d603f48af894b00d2026c21f85d31bb235e417081350e1a1f9437d80cd01d636b2207c69f013e002c0b580fd22be01a47018e590e2a0264975870d0fca1bec46e80cc85c7009c0058da1117201dc97342df8da61bc4013800b00d21a7c34e874d0abe127c36a83f10146103c2098415007200dc1be8387227e36746d38d93244601141f2844307aa1dac3b687731012202c3db87670d8e1cd41d583a92512009c4a5857b00d247046ca81b123da494400d821305c60b7c22f921c8dab1a7c34e800b0e9a157c24f855b07861b4c37886470ca222ec8af86d491770f0c69e802700d2369c6c98da31172167c1c192a707aa36443b981ad04261edc39a81f88e9b191c369864f078617043788027001601a434f869d0e9a0fc40518413006e0df41c3913f1b3a369c6d2922307ca110c35683cf11e21dbc3fd86f9019a03944388d388e9b191c369864f07861704378894b0016194c34e86511a7a22ec8af815b0616134c140853f0132238c2e9922b1ca63624356874c91c71a7c04f800b02d603f48af8d8d188637c4170923b11bb03ac6e048bb8c8e193c1e185c1004e002c34e8da71b26369445c80fb0d5a167c050828111de03820adc6a30d3e056a45cc027254122de04c923a901f35e49438dac8547009c4a5800b1b4e314c151474d8952338229fc6470c9e0f0c2e08e010b4214fa38ac0691b1a180c6f846dd8ba635e2301c2e102691686701859f1bb114fe34e8e031bb235e435682e1183510162548136854309ec6ec415b813e46140b5802902120384079818e82ab465436f414f804e002c34f8d9b1bee027c8ef816a804f053c07580ed1b5e009c0a780eb15ad009e1508027029e03940aa869f02b6351c32088711c5a174c56682a102aa1904013814f01ca351c4388e2d0ba61a7c03e8cac85fb3784320869f0c9e191c2e08e2b0b3e339a0adc15b0543053c07680eb1b5e053c07280eb0b410556369814f01da002c0aa8e0702b70c7c013869f12bd053e013800b05fa053c065815b0542089c00681ed088648fc55c91bd042a1012150d14302b50886708843d1c29056e0a782fd004e1a7c34e815b044207b4150831f18ae317430083791b820cee1b88c268543053c11092eb0d3e49a43208e3121ea110c19d4221926614fc0ad814f0196002c034869f0d3a0a8430182211bc238c471582150abe130c24f8d7f02063524383870d10121f9436f873300fe47b4022859d0db9180e150853f02b60bf4013800b0d3e194c323831f0c060de40498c2706160dc48ed8db88c07180c34f802702b60c7c29f8def042a2ada301c14f0a7e48f410a815b063e009c34f8ab6854314fc0ad814f004e053400586a30d3e1a7421d8441054238c4716855b1b6621c486185710316351c555817114790a860a7844108760bf4013831f0c060a844d24603843a1a7c3508e5310e209946a88243160d14fe0a782fd001614fc1488d69101e10ec708453f85fa381c0ad814f004e002c32986470a7e383c678843d1c2a476c1bc830b0127) (ReplayFast.packedGroup 6 0x34540adc0f700e6023a0a8c0e7242d024602b8090829f053c13b82751bc1053e1508df6804f1404712400b829e002c0b58151004e056c50e800c82b705ac0a8802702b6002c0b5814f02a208840134151829e002c70c88ba804f05ac051800b0d3e0a8c0b581fb0d3e43d40a7802700d2193c3238d931b42365c10a826f02a2089c2e084430b3e2b1c446925882d7053c0b5800b0d3a0a3c1b482f106ca0b8c1bd815b8016053c147815a85c7053c0b5800b04431a74147836905e2009c6cc416b829e194c323816b0442457c45d82dfa52e4b641b98306844303ac0138d8e82d7053c005869f0ca6191c34e822104d60d941b4836b05ba0b7c04f915f230a05ac183816d006a03f41b9823b069e203a16fc14f00161a741358365004e364c13792731b2d08860a7800b0d3e088404f816b006a477416f81fb029e252c03480790d3a0b8c113840f088610fc91f85ff0be2180456c8215157e088c90642e38d3e088404f800b02d600a48c2814f22a20a4c4d242df8442053c171828b05be026404d8dfc85bf252c0fd814f04420b8c1458293081e089c03480cd0dea202436f82df0ba64b846f442e38d3e027c005816b01fa00d48c2816d22be053c034869d06ca0da411d836b05ba203c04c80cd0dea1be440487fb0e3e1c2c0d181351ae508860fd814f066e009c6cb8da31b26088421f92d0844308540138da30136053c00580690d3a033492c86f9117236543fd82930e6248941b441fb829e009c00586530c8e1a74142836506d20dcc93b8306829f009c005869f03f6366c04f816b006e49c401381fb24f2366c34f809f001605ac07e8029006a053c45d894b013608846f092ab1bee08a42e9864105220b8c112c069044a0332171c43b188a38aa112c0690df21fec38591cb026908860a781fb1c0e009c93c8d9b0d3e027c005816b0212358c45d886d0dbe202438386f504de026c07e80690d3a033409b843d093e157c71841fb829e002c0fd822100ea4aac1148a1d0d3e43d4051802700160b8c34f80a3001608941518027001601a434f869d1b2e35c48e08da701da110c06686f90ff61dbc705837d070e36741f283cd093e12a42af8da4844b009c005806922be365c8e08da701da110c06686f90ff61dbc705803706fa0e1c6ce83e5044908860a78dc50d3e07ec87a83f1004e08846788da11bce03b48af8215145d08860a781fb0d3e028c0058221054705ac01b8412844337140a883f1004e01a46d38d971b26488c22180ed042a382c1c38d9d07ca46a48e2801103f1054634f90f5004e002c034869d1ab2382c01b8387227e36746cb8da11b26365402283e501da085404186df10121cb40a841fb844207ec95588b90d3e027c005816b01fa00dc0a788bb22be252c20791cd054601a434e833f1586390c6c48dfd01320f74066860106f246b41b8897087bb01d403486f90ff61c2c1ee433f844207ec95588b90d3e027c005816b01fa00dc0a788bb22be252c20791cd054601a404d833f019a10fc1fe83791b820dc44b7433f92964aac36e807500d21be43fd870b067e174c6fd83dda59e04da19fc6f90ff61c2c03a80691c9e04dc24f85b907b907ee0a7822105461bc420288bb22be07ec46e8cf083f70884378814f054610148af86530c8e0c2c4a586d5043a07ec0f6843f07fa0cfa0fdd265047a026c34f809f001605ac07e918502da22ec8af8069019a1bd437c88090ff61ba436f870b0e2a180c0fd92ff015634fc03f825522d507ee04d8069019a1be43fd87310dea20243a386e9047a252c10a82ab22ba17b40fd8bc303fa0fec00281ad05c202bc6ba82551a6d180e0348d7b0c06376a36ac69f013e002c0b580fd006e00a48af86d50ecd10160138da71172365c6d18da11b26026c21f821501da0284013894b00d2033437a86f910121fec36f8731080a35c41708a9103ee17b40d588b2880b08540768027080a041c4368d56880b01dc050802700d2351403f8d91007a01140dc803b070a3672151c221029e0a8c95588bb11721a7c04f800b02d604248e683c31a7a01a434e84050dfa37f46b580990082033437a88090dbe02046f1855a8dfb1a7c04f800b02d603f48af91cd129601a434e809b0dba033437c87fb0e164b242af453f86e2068a202c8b90d3e027c005816b01fa457c1e18d3d129601a429f809b019a1be43fd870b0dba10142e98c43026d101603484051c011b7636e8d8c8a7f01a46fe8d891ca602642548dec881f38446f985d31c2d0a8e0a782210de20a8c34f800b0c8e457c1e1869d0ca2246411086f1029e0a8c04f915f11761a7c005816b01fa0f0c69e80690e9a033437c87fb0e161dac110814f0de20a8c8af874d0d3e027c005816b01fa194c323830b11760f0c69e840f0a7e499411e86fc8e9b194432383c309a6193c2e0809b1caa3624729922b0952236237ec2150786191c32785c100d2238c8ae915b0b3e480c19c8a908a7f38448cd8d7b0fb6026c91d440f8546457c45d83c31a7a01a43a6853f081e384404c81b12456468a151c3c30c8e193c2e08d3d004e369c6d18d930b3e026c0138d97042a03b434e91891b4a1ab456a4221804e002c34f82a3044201d41488c451b42027c8c2816b01c204244774221829e0a8c473809f22be002c8c288bb0d3e05ac0148109139e0a3407e8dc500d2)))) (q (q (ReplayFast.packedGroup 6 0x2240058d131a1a3244924806d06e23042202c02b0046002c0448d1687ff0ffc34e80df226d0ffe053822b0016349c1bc82fd9b760bf407880510016434469342fd9bfa3844350914a8457029c6e2809700161a7c34e83790456344c6ec8ddb1b5601c407c831f06e203bc4588c2d184e0ff428080cd1bde1bd42ad88090ac21c7c0d3816f02e235748df8d3e8457029c1bc8dc50d3e1a740b5855b0abe158424f822b05fa0c7c1ff81330ae2002c34f8d0d1a5632441b88c2d184e0fec1fe8c23063a10c46848d211842476c1f18d2487ff029c0b58dc506f21a7c34e855b0ac208ac19dc00b0266345a17ec00b02663452115c06d012e1a8c350826503160cec18f81b107fe0bf42028d3b048603a4587822b07fa1b42202c40524fe24745a44405801634346da8d0087ff0c7c036809700161a7c68b8daf1a8601c407c80e702e2275c5138a23048e0fec1fe920b008e356a19dc0970d3e37cc6a08dad02e203a41b882a3834e28cc518872507fa2a920cec6fb019905ae053837902d604cc35186a104ca062c0ce831f05460bf42808dbf1b6a354217ec69f184e2c1c1b882431a750a8e34f8daf1a8638540b885011445067634f8df31a8236b4700817106e21404518416b80161a7c68a8d171a1a2a4c18f833a826701440389140814f029c06b80df02661b4c950823b0046002c8638d0a8267029c06f80d7001605ac68e8133080a37da099c16b0da649a432086f1014e37848768e2d0016347409980d301b6174c151819d17f645bc036800b1a3a025c6a380e7019a1bdc405873d011608b402a82471b950a8e0698199027907ee02a90d482d705ac00586cd1a4d05ae36986f1014e037c06b86a30ca6191c0fd830b02d64a9c1a5823b03160ffc04b800b0d3e344c6848d311a1a343c680806d05c210fc024817101ce285c90583fb142105ae05386530c8e07ec18586d301a6036c0b5916f0ca6191c185816b0d46062c151831f05fa174c51383d99366243a17ecdf11b82354c6c682e102e22822151cdd91a8235e46d682e102e20c6c50441fb8da604cc1e180a701a6037c06b819905424804151802300a208ec0fd42a381a6036c04541fb8d3e0a8c18f82fd181e0f6451181fb1b810bf62808d6d1b7e35442e98171144d0a8e7018d411b5a4b9470042a180161a8c6988a931a5e34341ec8d150696062c110d2e51a01023e06980db011d04ce04b80a723e21b4c69e86f1044238b46f086411c5643b41c1859f026635fc08182a10ba637dc36292a71b96012400d86c710161bdc3b680cd23ca039c71342a18c8e378436986411c56167c0058d1d0c9e170435182fd18ce054c53989b3031104ce6f086d30c8238ac2cf86470c9e1704351869f02662d346d9850105fa174c6fb86c5069605c40c58a668443191c05386d30c9e170406f80d70ca61a741108de91caa48ac20986d31caa48ac323864f0b821a8c34f869d0332394c35692df19d60c7c0a98dfd14ee0d2c0c54221814e1b4c323864f0b8247c404b80d301be036c06b86a30ca60a8418585ff0c060874953834b046e08ec0c5823d03561b541108de71aee36ac3ab8dc30706040c0b8804901ce006c15180aa8443002c17082211a111b5600586d50442344a36ac221001634946808d0d0b3e05c450a46038c8e193c2e0822102d517fe323864f0b82002c1108d308b43054411d4413861636241708bf3182e306c18f833d0bde37f45fe88e518310f7618f88c482d7002c68a831f02d50a8605386d301b6066415083dc880b0ffc11d40a7814e028491343ff81ee056a1eec6470c9e1704005869f0d3a344c6988d251526237c69742a3a4821bb20adc02b02a3008c043414fa41202ba053d1c100161a840ad86d3254205441518077014e3474716864101ee174c045805300aa01448fe890f04ce372c6a3824713cd04f60058d1d078601dc34f87590116014c02891fd121e29a2053c6530c8e0c2c0a7869f0d3a0c7c0538de91b12395403681b102060b845fc8bf50d5a17f472981ff0abe1cd424f87b70e1e04f2053c31f0ca6191c185814f0d3e05ac07b80a707ba315c36e85d305c237c21eec31f02d603dc053869f0d3a0f742af849f07fe37c46bb83f700d6040c4058709026d0ffe07b807700da0b846c6926107ee202c37b80cd1ae6039c04580511a6d0f76280917305c237ba053c31f0d3e1a7445388ab17de2fd41fe85010dba174c1ff81031be239640d8855f093e0c7409e870d0e161f943fd86cf0e821c5c00d822b02ae00f4053823d02da02ec6a942a382a21b4c95086470016193c2e083dd1a3a38b46f08e2b0c8201c407b859f0ba60a8c17e43dd8c8e1b4c32785c102a24a84329815b06160c7c1ee8de91b12395491582e117e50f760a886d325420c7c329864702b60c2c0b5834f81ee0cfe038808e82d7002c6898d09183a34c20a8c6d32542194c323815b0616053c005869f0d3a34546fb8dfd1bb235e4701807101ee0b8421f816b07860cfc2af849f063a05446d6433f8d3e1a7470086e30d5a304a0b5c64f0c8e37ec2e085a106362fca0adc16b0da6056c95042e382e2351a0fdc1711aa5056e0ad81fa8547319c0a991ff14e50a86323864f0b8203dc110c63316a2172a0fdc00b0d3e193c3238d131a3a349c698831f0ba6315c54991db0b8231d4692416b8016) (q (ReplayFast.packedGroup 6 0x39c024814f227e0fec0ca8c130d5a34ba02ac0892556015449992a0814f1b4c950405581124aac03a800b0d42029c09e8d1d1c5a381c6fb89330c82174c07c808b00a6015402891fd04c62d2448789e6827b029c1bc80892556002c09e82fd1a4d04f604480a706f204f40f6831f02d601d486241ed81f20de495580751be636b41b8916f1b5a1a8c0c585ff1a8105ae351869f0d42014c02891fd00ae243c21c8a23144e0fec50f413da556002c34e8d1715120ffa053c0890016029c0b58d1c814f022400580a702d6349a053c089014e1b4c0b592ab050601d40058d311a2a174c18f88c307ee202c3b691d30332342409e8d250c66002c9558d15063e174c63785b918d104f621f83830c6622fc34e8c7300161a7c63785f507aa129486685711a55029e04492ab238201d4005869f014e34747168df71b6638c407b843d0a021b4c32091810ba6238409e8e2b17b61dfc40586f7019a039c8b78d46814f07b472986d31caa1ab404492ab1bfa36ec0058d270d461a7435080a703f6353c0c582671ba605c412389ea83db022436982a102d703dc14192ab0d4207ec05382672505029e07b91ba811302246c9806d1b46026c0538d9b1b8a365c4a583791b1e0dc407781ed04424a846d380a1087e033437a88090e8e05ac8ae92fb047a17b411c81ab178508860778d9b06e2364c036894b0ca6191c110843b07fa3684208816b05ba0c2c55791da844303bc04d822b0c3a05ac110422b81de01b41b891b1047a08ac6ca8237814242f2115c00b1a1601c412186c91a7107b605380891b36364c6e28d971b1e03bc6d1809b00da369455680cd0dea20243a3800b1a1605ac97d861d04424a8405081ec844301b434e86170c260a342ce8ac682d7002c68580f90422471c6c840898112029c716809702d649a47038db301de3784036826f019a1bdc405873d0c82002c68e807101f208840458df7003e07b2110c26f0016347403881b10ba608b411f82431b9645ec6a341ed81f201c435091c70116008c0288269047105ae7038db301de3784137806d0016347434e816b01f208848e38dcb035a07b421d8e2b0456187411b80d701be186c2ce81f90e5a20243a382ab047a08fc64e41ed8016347407c91c71b9606b411080ef04de01b404b869d178637540f6423781de002c68e869f0d3a156c2af91db0ac2127c6bf8103026e1c1c404871f0e8e0694155816d02e208f49028d46845701b434f869d0c2e184c06f859d0abe476c0fc849f1afe1cd408187b70e1e04da0f6cdf70016347407c80ef04de01b404b80cd03da03bc137806d00163474038822b0443002c68e80710422022c02a8dca83db1be43fd87310dea202438f80ef0016347434f869d0c3a088430b80df0ab6158409982e3034d05ae6d983790016347403880971c6210f428080f902d6028414685a082d7381c077806d04de033437c87fb0e6237dc0f682210c4e05aa115cb1b229d05ae6fb800b1a3a03e434f86a118b233b4111816b16810886137806d0d3a187415286130b3a47b20f6cdf70016347407c869f0d42309c6438223163a05ae8e38262811302240538dc5012e194c323869d06f207b406b80df02d637a47088e551b7601b41b880ef0456394c0cc830b1b1249d41708be918020c7c30085ef1bfa45fc8d8416b83da037c06b80a706f20224329864702d606641858221046e104c12a831b1b5636bc6b98da905c208441a2833a863708f432986470616024c6e280970d3a0c741b880ef24ea0ff41ee83f91aee01ac8d885ef063630ca1fcd2750d3a01b48d8915d0bde084460082e11ae90f766f88dd700da08448ae431d8ca6191c1858ddb23360dbc19d42218ca6191c18583791b8a088418e8dab1b5a37046b982e107b90c76049809706e203bc93a83fd0dba01ac06686fb0fca1d7c18e85d31bb20b8419d431d9be2380c17083f88443103c956919682d7029c044816b0442385c2028e148547174c72c41ed814e0de40448dc5001607b46938de91c2239546dd806d06e208ac72981331c2236ec07780970d461a7c34e8d4f031605c451a8a330ab618042b08ad28457002c69380711caa1a8c34f869d0d5a32346198153146a47f48a0818a83db029c1bc8089045607b411082a3063a002c0998d0c86770c6c5f4431d9b8a002c18e81331a250c7619d8133012e03bc036843f019a1be43fd876f00161a7c34e855f093e0c7468491db23d2349219dc00b026634c2151c52d1b8a025c351869f0d3a062c2ad855f0ac2127c1518dab1b8246b469d806d01d2033418e86f91ae61fec8ed876f23d236e2151c09706e203bc19d8d3f02e22184151433b812e01b415181711aa610fc18e80cd1a6e1be490f87fb0706167c3b783d485471a7c1514221814e0de404482210266002c34f869d1a6234345498d2f06e21ab4646422186f21a8c0c5841301ba035419d86a3031608846e08dbf23de180e562890e86770dc419d84051aa217fe0b8831b14350cee34f8e591aa614040b88a308443002c6988d0d044234ba0f6cdc51bb636bc0f68e17080a385419d806d012e1a7c34e8d4301ce033437c87fb0ede157c24f831d1af6476c8f5441381421a848cc8236880b1a7c34e923287ff002c6988d151a1a174c18f926e8113029c1ff80a1051a08ec0dc81ab0056008c67c80d3080a) (ReplayFast.packedGroup 6 0xd7a3f1c38507791f7e07a8431017d1f6e1c283be8faf02ac940822c85fb026411f81af05f91f5609084d9026d0e261c583890cb51f4603f889d0dc51f36341854b0d75014e02990d08f971cf42b247c5825a1f0e294818a8f7311741cf847a8f6f1a642e74309864a047a180c3010c9a0c22112c07504490bf613682fc829f02540a747b580da2f0a3d7c06d15211e9613e92568f47039c905479f80de47123cdc09925351e4613892fa8f1f026c5ed478b80de49423c3c43d23c91dfe63c8c848efb01dc8e9477b812a360a3bcc00b15251dde02f81e08edf0354568408380d2020a03fc06900fd02060348080810b01a40424157812e055a0fbc06d03ed02be04a80ae845b02641164159812e05620aec09702b90f4603783d0879f01bc1e740ab812a02aa201c09b08050f3603783cc87ab01bc1ea43d380de0f4a0ffc06d03fd07e603681f883fb01b40fe413780d604da09cc06b027104ee035813a8803026c20040ad812a02b2118c0990461101e04d8406845f0264117476b90061fe23b4c8030fa91d9e401879e8ecb200c3bb476390061f2a3b0c80d0f151b2e3fd86ca8ebf1fec3d1472b8ff61caa382c7fb0e091d6640492be8d872024361475790121f8a3a6c8090ef91cf63e287c28e771f143d747358f8a1e6a398c7c50f211cb63e2877a8e531fc43ef47258fe21f5a38ac7f10f1d1c4e3f887788e1b1fc43e6463d902218f2385c8110fa11c1e3b187b88dfb1edc3f346fb8fca1ed237cc7e50f491bde3f287248d8f202c36346f590161da2367c80b0e5118f63fa863c80371b3c00d46cb8d96006a363c6c700351b0e361801a85c703ac03482e28de301b445646e3820604d603581348dbb01d45d746d58cfa44b2369c69d22611b4605091088467028411946c981f2115a061c09d018502fe04e80be840f01d4103440d81461032107c075041d082e03a820a841301d4104420d80ea083211dc0a1047508d605082348473028411c46c18d3a1b0235ec69d0d791aee34e86ba8d7f1a7435f44978cc2125a288c69f0a21144e34f85128a2b1a7c28a450f8d3e143a0a1c073028505260398148829701cc0a540bd813a02f205dc09d0175030604e80c0828f01cc0a3414580e605122cdc65f0b351276330849c8933198424c44958cc2125224dc66109351a6e32e869a8d8b027c8534165813e05920b1c09f02c505a604f81688a2f1a7c28b43df80ee0f7a013c3f1004d190605092888c07002c8f045ff871a43822d0c075213d104e0058d308823002c697440f801634aa202c00b1a4d0ffe0058d2487fb002c69043f98016345a1fbc00b1a290f860058d1287bb002c68743db801634321ecc00b1a110d2e0058d04868b002c680433b8016342a18ec00b1a390c6e14980e085fb1cec11642e3a54a01fa16fc097020205bc0ab42a38862114a115c0ed10d9089e0f285e50d51088613880ef06e20aa20f6d1a50e7905ae03682e1253905462cc83bc814f00a401b83da811701dc1f040898f6e1d82013c0550ca6191c013915f05bd009e02a80a722922d1c142869d06d2009c43a80d72512008c04d819703364a9c1a5823d0116002c0448d08804f252c02a80a70eca059c0138051168e497a013c055014e1d946cc80a70d4601540c580270eca0a1434e836902ce0d8434f8df50ba6277c30b82b907b2288c11189e0819b14cc59a402780aa0a1434e836903361d9401340a780aa03348b281ed01ee029c05081512511029e0f68055019a45940b580a70d46062c07b8ac5121e445a0b5c05522ca1b22053c0550c8e194c0668307032e459414286a30c9e062c05391db0da6170411392a10ba637646d68d411bf605c42cf886b23a5029e05386a300aa062c0f680f7050a1a743238653019a0c1c0cb836522ca1a7c110816b045636fa0b5c6a3031603dc34f816b04571404301886682d71a74700822b02d63542150c7630f0d088602a81ed0c8e194c0668307032e459414280f701c107b6066816682d7185c0b882b910de216a066c055050a1a741b9836501a64862044c00b1a1634345498d0f1a02040c024817101ce02ac0ac86e9010f2024389405580aa0224043816681270254074824b009202aa044c0550016088402a800b03da02240b592ab04520de402a80870136457c0058d1719223424686806b06e20a8468280ff05460654697843d019a1bd437c88090ff61c7c38581a9026a04dc16e852f01250a8e005915f1a1201ac04d869f0d3a46140b681a30e461c943fd87e50e161bec09b80cd093e10f42af8d2e8543002c68a8d170d4246cc680826504860c6457f4221810e34720f6c0871a4d05ae02a915f0ca6191c185808906f20c3a043c22103da01c435180872282034c0b54221821226cc89f413d81fe04d2044c08900aa04f40058d1d03da01d4869413d811201d402a822101ee04f2115c2a31c0108860448283255601d402a800b1a4e34543698d3103f634bc35685d30d3a26e20fdc09f032a474a0b3c00b1a35022602a80890016059c68e41ed80a6027c351869f173905ae0c79184811301548af86530c8e0c2c044816781ee01c409ec09f0d461a7c043916f0042014c5b04089829a059c8af809f00161a7c34e8d131a4e3434684806d04f6026c17086d31a6210fc2e98d1524ca4a9c1a58281047608f46878d01006a))) (q (q (ReplayFast.packedGroup 6 0x5bc4334df7876e017c2cd4df5889203826f9c18b1682042489e4df1872a10326f7c4ed1af137b639485d48f5b1ca43d64de980ea082401880e09bcf1ffc3e4858c9bc718346f0c6810d75376e2318dd98d16196a31dc497093a119c1de42db8c760b6a6ebc3a31bab15ec2c64dd38d0a0d5435f4dd188d6143c67084d29b970e842c642c98a620b2431c86370baa45b435742c98a620b246de4dc789c60e8c64e4dc58316062402c80be9b8715e42c684191b831cc43e74dbf8d16132266ec57b19ba17526dec5310a0536ee2f68db98afa17526dac5e9017209926d9c05d018536c68368ef507ca41ca44fcecd20620f948194895a04e40d42e9903a8ec71d8c3f648939126227c44a44af8f3a12ba369c6810da536be31384569b5b13c46ba4893864e224a6d5d0a90d6136a62f586c09b4b1cd423d4d9d8bbe1aa26cdcf751eda05c478f4d898a323622449c3251125366604e80a104ca09842f38d7a9afb027405082b91af9361e04e809f1b0d227e198889e9b2f14842768c789b23182437e927a9b1f0d1c8554d8d83a2362e2bd858e9b13028c04f85470a25361e292818a90bb1f1442e4d7187f6140a2ecc2230bb1217e051809f0a36361a42ecd7110ba217a6b8c3291ae11f1604e802f003e027c3e281869b0f119428a4d838d4e062a6bfc03f00fd16a62d4865a9afb178c1324d7b803e00c40f34d798a9615d242ec32510b935de23585148ef700fc040929f0ef535d633e869a9ae7036406782c29ae30ccc44f4d6f851206fc104489d913a04d26b6c2831ac535ae02e80be838f07140e3865a9ad30264136927a9ac706dc1044d6188760e0c1ea92a9080d1b0e03681ad0d85357e21f83830b3e0f526aec1031a41356e20690df0a3a33aa6abc09b087a1d626aac0e901de39826a9c19302c5354631984529a9f09446214d4da1961ff26a3d0b70d2534fe0398d3e9a8718846a0c6d910091e5e3cb87dc96372c6c1e64d3f80ee132a69ec501080134e61218d389a77017c0964d3981564a049494d378ba6100a698c285057d21ae026886a9a5f028414580e09a570a3c103470387d211e438180809a4f03fc0818f128e071c0c0904d258d8e1b82690c06b1bd93476031859903cd346e031803a9a2f161c68ac6890cb507b613682a903da4a4a689c26d035e08fc116414b8322043c0a54d0f89660f7a686d1b90275342e0c9828b06bd1cee2b287bd0f7e1e54400847d0c6e1a42164c73b102e1eb439485ef0baa18d435742c1859203541604d098a5602e40c74d0596fa0cc458a4d0196e20cc45844cf98af2163a679c73d102d33c629086a899db148424a4ceb88d61442098c10902c504ae0988021025533a6232849499cf13cc64f4ce1871a438a66ec58d19b31d8c3ee43c18d3e1aa21dcc3b9004a0f02658c0f5017d32b602e8427070e0eea64fc51b08ca125a64ec7950f92163431c847a9933197c3544c8d88ca126a643c68b09a53216231849898f3118c24b4c758f7a1592637c7ff0d2931a6092849a98cf16142c1803a98b3139423e8119031d315e232850e98ab0acc8ba4c538c22038245ec2b906f1229645283251179311638a87ac988706e411a4c398136026460c4c2f8d2220043ee4c1fa5321eac4008694983b11340704c198af6176a60bc45d0a11304e14592668ee701b43b991f30d6a30468fb801103f1303e04d843f0eb1300601081e097f714ac88580e117d302740c54bdb870a4382462c1a3118a02aa5e9c05d01792f0e02f81e6975f48a43b64b9d879e05540414b6182f202aa5a8c65f03cd0d26138837124f602241a44b4d81d2105c02580ae968f03a420b804b029d2d06292818e966b01141f283cf163705540404afd95b2418c1f4905a95b30f941f3905c95af0a141b98a1c95ab014405e4ad3850e2b463158614959f027c2a380e100520592566c191021e058a565c5e908712b1e28586c4958b035430b4ac38d061af2560c0ab118a069207bc0f701212ae60c8814295630b8409a4aaf88d614642a2850e955b0e14555c4c321c12a960b19183022a143a549c5e9152315cc35445bd850e4aea2ddc5bb0b7a196a545c6ab0abd2a2625c88d894e7149c534c6610d5128d629486a894670e441c7865a8f07026413b878294630e241dd4a2f88c61252405c25d1015289e3b587ab0a0521de0d68d4510ee07da50ec0fb2431279e1c284b921c1277e039819701c1273e341854b0d7d26ce94f80ac934b017c879497186e60d7a4b7c1d5231924ce0cb828506e60bcc1af492b850e0afa48cc2870c520b0a318c6310d51243e13c91f691e3178c13348ef850a066c8e948e78bc242fa472c19b0635238e1bf83cc91c3127c0a248df832e01cc18d48dd8b3a438a46cc145006e4382465c1a5015a2316914872091871c1437648bfa136111484c48bb8b2a196a3ead22d0e0a324c3ea80808faf00fc07287d6917303bc0bc804704861f5a459c62d0d5122c607a8185086602f2456c039077922ae32e86a8911b04dc0ea870090df12a409c486d8eb24632435c4790241219e09b92d502b1218625a814890b700ac0f0481185ba48ea407c25f0d51203629386a8901710d405f48098d061aea401c6b905260d9a3fdc599077d1fe63d385028feb0dac18847f188661aa23f3c1030dda1bbc64986f7026a068c16e87e586d6) (ReplayFast.packedGroup 6 0x2064038834b00ea01cc033802d003a365c73a8fad1f123dac7cf92390ff6393c7bd841f1efe03ac6a2881b155e3eac02181ad0dc241dc1c18f7302061b1a73acd970a8a2064038834b005a00742b88f9d1ef2393c1dd843120ee3ca40c38f711cc305c441448db80e23a047468e7511b619fc2788e8b07c6398473b8e8491b739d40388e8d0e7601c474088db07c63a14730884b1cef01c4681834b00ce00b400e85451b2e430c3fd8e4f077639e47448e7b082a10c483b809b0876396c8798e7691b701c4745857100e23a2c1a588da9ceb01c47468e750cfe20f427d8e8a9ceb01c40398e75101a15c47454e6180e201d473e80dd01a209f413d826f1d1e3a0c95e8e7e836b067493d86f70d6a07fc16e831506d606a20d9c1b5036618f2448c63d0ff9203625288468e7701c42b088910cfe3984406873b11b63a2a3b8c77123e6439c8fb800f026d236e06884511ca601c46818fa08e77158439d480d8ac219fc06d807700e6135427484e309ba234c46d84cb20e2156c64f873b8cfe428439d88911cc219fc7c580d100e200a46948ec708a2394c4068d3aa2131a5c42a50f380921e8a877c029003a149c295812e8e77034422b8e610cfe1cec27e86611acb123c459473b81a2224422b86330cfe359439d84e909c6234a39dc07500e23b4c77382110e7543b634b83ef0e5a201a6b2c0d108a2149c6b250d7a19a1aa286ac5d10b9e16042cd50cd81ba034431785d10bce0b0a7cdc0970f4522467cd88910cfe3e2e27e848f1acb19847308e5691233e2c1f38d65112137ae8f3872e91d709ec71e489181a2115c7c583e707ca3e6c33f8075005643344758deb211a2244869c599178542366d7908ca19b01d401585c31786224644890cba196084c10b86332059432e80982150c66406a6f5c3e707ca398406880750b3e37ac86590409f1719fc850867f01a201dc03a904508ae18cc7c590629f9f1a1c7e750cb88a2394c7254fa1901a13f27cdc67f01a23e6c22b84511f42135427484e309ba234c46d90c58a4e31e285ec4251e493e8603a80771f0a18cc7c88f8b842a3e2a7cdce6107ca20643034f8b912235968818696903300b400e86610cbe0efc6b2460781a2114422b86331b5e01d47f18f831f423e3c07682150c0e42f47cd460780ea3e0c2cf827d08860344228841508ae187406e80670056026c1c186070ba63e2c40c8234a17b10844594fe3885a22ca716c8b308ad068620a807700ea019c1f280452066400c82b827d01d601fc36f86e10dce303c914874f20de0abc21281a1015a3d4a3fdc02d003a1fea442ce2b1c591cee448873b1109386670c801307a938a603b8075206618cc7144e278b32389a0f8c095007e02b437686e9245a324c3ac807f03e204d2461c17911853ce679c8fe302ea3d0279cc17902de3ce2853c6650d5d42862748854a13f00b400e85e10bbe0ef284dc48509e942661c18400a0ef036c01490bf02c920ce03a80711da6019c787883304fa3642838c6831f9d3a9e28d86a89cc3036c038869d0d3e156c2084e5f9cbe39840ba8ea69cbf05e40b78e5e918702b44618120a0db1784206506584fa09bc77a86291dc1417600c80051739416e15c837a916b0c9445a4baf975e02b2727c02d003a165c1df4e318bce1aa2717cf8704263df259ac2cb20c922be1bf8b34906f08441098ee6906701dc0388f0f0b3e3c1233fc67f106e38bc4198e311c9d20ce416883300ea01c476980dd003a00ac50e88af1dce079c1088ec6906720b44198213042a037400e802b143a22bc0f3901a9c6338c482d467f906e38c4717867f20ba20ce41988af81a222ba419c833105a01d400e802b03ce213c0e99012a0cb15e467c867516714176727905b9f9e20f6425883d09ba211a7e7c07700e6118c2674e4f90962114271883c9c63036c33e905a9117167c108888a915f172422b48379c5e01d445788d71f9e411c416821520ca18cc718467f8cfe0c3441b85c71c6120de4168e4f106d3f3e457884b09ba20f246bc07700e601c47868ea5094a3c1a457ce2f0d3701cc03b84cb108d19fe717905d00e601dc265807520ee41c47e79039094a1a6c33d867f11ae22bc0f98886a0bb036c34d8d7520b719e42ae501780e23aca7bac1ff22aa04e27b6c029003a04b272cc69f01a2114472991109caf394c3544e55891e1aa2729c0d108ae17842284e518f961aca40bc6af0f971f2c40b41e9803a00ac2f285e903d138be34c8e2e9c9f07cc4284e4b885a1aa2723c0dd01a24aea721c51f0d5138fe17088369c6f03447188e1d08a138ce428883d0796211a718c0d108ad38be0688457003a00ac2e481e700e218cc4168e2d1c563b041088ee09c5b01d40388ecd2056085c8084e2b842a084c80b4e2980ee01c4777821520ad389e00e802b03cd38966e38c749c3f116c89085650f3a1eea6d7c0d11b5d38762f0880c9c3309bc3b94e1784de1ed23cfc79f03f138561bf83e30799384e0d68e1184fa07e224cc025005a00cc01c90a30931383e2dc8d629c0f1a1435e4e0584e603a48fb46078806181c37e87849a730c7c1218e0502ae000c00a8d389c0b1c6c38c87430dde1e6c00280aa9c0714040ae4d3984da34e2700c103027137fe06880cf070e018401d4dfd8a1a43da6fdc27503fd37e603083bc8263060409848678206)) (q (ReplayFast.packedGroup 6 0x34fc03b80731ece07c47d242a39dde3a6c4068ef083e3128c42341b5809e3a0c73f852d0d5215d4729404f83e20a8c0da804f094e0f941f3888b1c722f0a724d09f0d5138e61f283e71116002c718cc0f01ba03443198e6508a5222e445856f21152f0e02784a7036a2f0a6aac1b10f692f0e1f283e71786303e76a8e3897870f9c1f2800b01ba034403a806700561aa4731904115b222cc73e80ed04de114c84484150bd210d421d82351eb23924829473b84ea4842253c04f036a01dc6aa82a303e2129c80780eb1c8a01d4822856f00161cec0158c0f1a8a408c3bb8e311785303e03980771fb2403c0758075208a037406d80d100ce00b436f86e50dee06940d4816d06d62874831826f14fa0dc416e907f06ce200c2a38acf212e3fa46078171211e3d74733c4250815398e068842f213e114a43bc21310ed355602783e9054607c40da84a70ade355400580771cc638d44594e6380163b544594d55809e0fa415181f1036a129c2b7800b0e760374068807708a635548038e351cc62bf4732d0db0585398e03b80731fa203ac71a8075207a0344229800b14fa085416e82e120f6398c1b581a90d521c8c21a922d1afe3d5a731c07700ea40f41378e3501a2114c20a800b01ba036c033802b1006421c3548e7d0bd210d484082351eae10fc8288e49807e3a326aac0d108a60a8c0f881b5009e129c2b7800b1daa10bc35444a78016034403b90951c920fa48428ebb094d34b66a682e6911700b400e84930feb148c1dd404f83e20a8c0da8d2d00ee01d40398071009e3bbc7668e9b1de220342a58dad10ae215433282e709ce1ff442290a91f9e1abc2cf8850809f0a8c0f881b51a5a1cec0278ec901a2114c2b78ee900ee01c43fa888b10e63b0c73683e31cd5222e068845300ee01d4038802d003a00ac76a83bd1d8639b473286330c4e434c2e18e671ce6222c73147f59d920344229861d00ee01d4039807100ce00b400e802b012a35547688e971d620f8c3198627094a039c7678ecb1dae0ef486982730886172475e8d0d04960b743fa91b09aab3b2406884531dfe3552785c6cf0e913bfe7748ed501a2114c84f90ce9aab01dc03886330c4e355477f8ef90b3e3c0277fc07700e20f8c77f8ee49aab01dc03886330c4e355477183e31dc93556052809500ee01cc038806704de355477f8ef91d3a3c0425284431a421dc400b83d49dff01c40528d5500ee00ac1f1804b1d6e3bfc560823d04961ddc7624eff81b601dc0388029003a05b40b8812f1d5a2b1c6764ec981a2114c774856f00e234a44594ec3803a32c468fc5e30d51013e15181f1036a34b477f804f10e701dc0388d291a460f8c68f404f9e16111c20a856f1dd20374068807700e2019c01588731e0a3ae47638efd009e1aa473e85e9086a3c2416182351cde10ec7738ec901ce3afc0a748739e16111c2b78ee91d86433c03880771d8a01d476880dd01a200ac2f48435058608d47368ee51d7e08444394ec381ba034403a807107c63b3c75a8ec3035a1aa473e85e50bd210d477d85cb058639ac04d843b0b3a3b8c0738f0d8422385a785cee9003a00ac0f48b51219d3bfe15181f1036a34b4774842f1daa433a774c0db00ee01cc328869d0c8e1a7c267855e9dbf01c473f83f89d9301d4038826f04da3b2275fc24304963afa76ac02d003a198432f83be9a5b01dc0388f0d1e0e0f8c77f8d2d1d7700b400e842d09260eea696c07100ee3c1c78683e31dfe10446968e7181a2129e45986a9085e114a0dac2a303e201c40da85710ae63bcc75d8071082234b434c84a721ae3ba2253c071082234b406880ef1166114c2538eff0d52105403880751daa09bc03b8f0701ba019c0158e7d0bd210d478582351ce210ec76f8e8f80963a36121814e9b9337241fb4e83805200747414e8980520074534812c9d0719840964e7f80ea01c4016879d9c1612b60138404836b0a8c0f881b507ca3db433084ed09e61484243800b09aa15c442a88470cd21a443fe879d095a1184424850f0d5239f6068862d0846114a0dac2a30e7607c42b881b52016129e2488f6c836b01dc014801d036a1fbc84241b581d6135403a807300ce3db427684f30922211c40d88551fae41ac82183cb078e19a425386910ffa06cc0da827b04de39ee83e8ad720bd39e622985e50ba139d62b8906a9cc3123c72b4e3f8a4e1142444c3e501a201d482084570c66222456c48db81a21142151c73b109507c6038807703e23a1c6b38fa70696034446d85710ade3e941f48f991cc2211c27084d910aa21146738e79054601dc7b78e3f1eed398603880771eee15bc6b3834b005a00746cb8545077639e42188f6f1c7f061c7308f2491b71cec0f8807100ee3a1c03a8f8501a2115c31988891f2107c646d83e503e238be40c80710696181a444c215111107c646d83e507ce39d40f880db00ee01d4039856f0ae23e747c38f691c6638bc64f84970abe192c32a86590b821ae47cb830b1c7d39e606d80d1005205945a082a391660a8a717c0750ff638bc41641f19cea2064038834b00ea01cc0338fad1f123dac7cf85731ef603ac73b8415085e107c0f88fab1ee610ec1c1907709fe143c20084850f021fec9168d451efd39de068802d003a114c1de85c31c6507c608180eb082a107c2188fab1e5610ec0b881f09ceb) (ReplayFast.packedGroup 6 0x233c265852d0a8a19fc3f7c8d109d2234a31dc04702ea04821f6c7050e2d089e016801d0a421fd20f4c17911950686027807100ee01cc74f81a11d6e03fc08c80d103d2114c20a8523044e3c1426c8845093a10c473683eb808e039c461422780e201dc77784d50d3211fc1f641e9809e01c403b81a11a460ffc08c81e90ae622ca0f4c44700e201dc0398e9f003a3c1425184e109b23c1c42a88450ade172431d41b58caa126a0d0c49f00ee01c441e8f0509ee348c1ff8e36809f01dc038804f036a1fbc0d081e91ca60fac68182271d0e01c403b83ff1c5d089e46a80d108a21a6411384fd09f622c6293846309350fae0f480d108ae06843f7804f00ee01d4039807100ce00740b38d191d023bbc7668e9b1dda1104254837f1b5e18cc6d88ee10b3e0f543ba8e611cd222c445941e9834206d4027807700e207a46b28eb70d3223542b98d0307d5398604a826f01d21bfa6b2c1e90342405a0f4c1e90ac206843f781b5009e01dc0388d6502ce34647778eed08820dfc2b985411cc238a47344e618de60344038806700520254073804b0dfe419413d84531dd61054056816d02e2354c754454180e201dc77780731d3612a422080dd0eea1c1c1ea85410b3a167c35588251de935960f481a10fde06d40278d030ae6359403b80711df239e4736804b01ce0ffc4598e610d5139e6038807707fe38a2739ce6d1c5338a43544e6181ba034403b807100ce00ac22984150bd2108c11a8f031db610f413a814f04860b0c7724e2981a210d46b3cec308a535960da85731786359244cc26f1131359602788d50342340c35448d58a5a036c03b807300e200b401486510c8e1a7c1ec8e0b227e134c254877911a9340e0388029003a19840968d029a23350430f489984ea3b62412c6270c31123e039807107b2341c2b9869907d507a60d081b500ea01c476685730d3201c403a8d1107c20faa0d0c1b500ee01d400581e9034240cc7c28de50d32123c1f5c8990d5106860f481b51aca06842b9800b00ee0fac6b386a887d7002c74441a183d2002c0da81a107d601dc1138f7687d707a403b90028343034422b861d08a235941f5804503d206d4027807700ce03ac7308e291b5e18cc03f907303421b7c222827d104a1d62730c0eb01a2115c228807700ce39847398daf0c663ea47c88445042a01fc36f8d570eb23e8c04a90bc9cc3002c7418e2e9cab0b8453e448f8052007424781290a4a13f2717c029003a39540964e198d0e134a6b2cd6507d601140f4804f01ba034403b8067005618b473e845320de400c20a85e9086a10f407582351ea6413413a814f04860b0c82b4d65836a2f0e34c889981a218b473c4819849602ba1f5c7ef03d201dc0da906709aa0fac34c847f8e262154402869688bf09bc3d1422781a2206422b41e9844e0f9402784410fde06d4068807700ea01c403381e9095211fc818845f08ae36bc3198db120aa167c07682151c3207c222fc4a90882117a23fc1b507ca089c23f84471c5e002c40cce830d32359427e447f809e06d43f783e5044e07a4254844101a2115c22fc84709aa158427884ed10aa211434b87ff0f2a11fc22f845d026e181e29d87070e2107a600580d100ea01cc014801d1f9636047b28fbf0c0e115c2b085231f6603ac093816d034a1c8c91686a91a8a07a47dc46078d3201cc6c084471cc213f2113c04f036a1fbc1f286071032089c34c84f9091e3a0c00580d11166114a303c0731eca12a4303422790320f943f7804f01a201d40398fcb2062114c113863320a920661f287ef036a013c24f88990c0f110400580d100ea01cc03388191eca3e0c30384530ae618cc7618f8f1e4602540f84899836a034422884ed1ed91fbe0da801d005a1fbc1de859700e20eec248834b091a22623f7c1b5005200743f7807106962f0a739c07500ee3e14137827b04fa3e447ca8fa91c8f0dcc7234bc3885a2f0a738c1670d512f0e73188999daa1aa2151c3e707c63bb20dac1b5005a00a400e82a30a46149429083bb178604bc44c4e398cd21a5236dc6db08f52f0e014801d025e01dc0388bc31d0e0fa47cc4bc387ce0f8c74242a3836a013c2968d3f01a2114421682a3107a226603b80711d163e941f28f9c854706d406890ef08a106d60da804f0546208e29685748547002c2968d3f01a201dc22b883d0546391445942a38a5a34fc41e80d108ae002c1f28c0f1165089e22080670952208c0f8c0ed042a09bc3ac8d210dbe000c03f41b5809e14b469f807700e601c415181b5009e14b469f80dd01a201dc0398071003a00ac0f8840f1a523b9c7828ea3095222cc2298bc30bd210d444c8235044e39ba5e1c0711a521bae20786a883e3013c0f881b50dd52d2603b888b80e221ce1ff86a88dd701c401686eb0c4e3a0c4598e0b00aa496c1fc46eb8a5a34fc06e80d100ee01cc038801d0056114c37583ff1a463b9474f84a30d5217a421a8899046a089c73646eb81a2114c2968d3f00e212841f186eb10e63b8c03883fd1a7e037400e802b0d5217a421a8899046a39ac113c2271d7d1bae06e80db00e200ac76a8e6321a610c413488990d521bac5a483f8894f350417341f180ee01c41a584a6836b01dc0388e7f036a07c4253ce871a063a2c1f18e711d0907c60da8e7f03e20f941f388191ce23e720f8c04f0a5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f438485412356039c0778e6f1dce219477e837f009a21cc76e863304a60b0a2a0c07500e23b4c137827b04fa3b9c77b8e471e1d0a8e6cb884683eb01c431780751d9a06840fa82a31dda3bc41bf880d0e22439c759881b10d215842b885411de521a603881a100ea3b34068807700ce115c6d790650c6636c4770844301de0672406c0710c5e06840fa82a31de2013c0398e9b01fe04dc24f84a9101a19fc27d41f580e218bc68c816701a221a421688851c5904d6023809501fe1fd407386ed0dd2324c365875903ea04d2442c869082a013c038862f02ce34644328e69008e01cc74d80ff1d6620343fa849f0dda324c09b4869809e0464068802d003a11441dd8d97101b01c4039862f1d36068440688471de212a42b88ef290cb398c068843108a2216e11386a88c5f18bc03e882c8c5f013c31781a107ca0f9c038816701ba034403a885b20d2386c8188d450456407482a92830c66218e12d8a9108ad216e02780410c5e01fc03881670d86389c44246c39cc63b5406886331c96114a317c6c30c5d208625488468d871b7c0ea86e1009e01040d083e7023201d40398067103620847e69037073604f407f907508760e0c36186c69043013c0398ed50dc248a40d0804107ce0344731885b08a2212c20a843110c62084296867f22064422431cfb10fea3cba42dc07102ce2a42410c81b1041216625481369043013c07f86df03aa1b8402081a100ea019c6a4813d078a12a41e386c720721b0e0fa87588c5f1b7c0ea81a107ca0f9c027807320d23f2c07f862f1cea12a46a4462f83420f9403a90310dce1d3c36f919f01ba034403b80710056115c6d7861d0c6636c482a859f04e608541559211047a08d4825439b805a00741ccc41f2186097664f83ba83df092c05541a18342013c03b81ef20060e6c7ff83990c5e097436180d1003a02f403b8db700e20ffc354881f8a4a1142361c62f04ba01dc6db807107fe1fc2317c0771b6e01c41ff80dd01a2007405d80bf0a561aa431782c2873301dc0398fb501fe01d47fa804100ce00b400e8f41012a0394361881f0dda02ac056823d082a216c7f78d45035a1b8436383630732048480384750775207e03b80731f6a03fc03a8ff519262ac456b90048d8701dc06d802902da207a1cdc04f00ee07bc0d080db00520e6c0b686c3103f058c79c46c3809e06840f78077073605b403a8ff504561b9c3a7826f042a03b4068801d017608f419782a8873701dc0398fb501fe01d47fa822b0dbe1b841b1922901da0104033812108ea207c803839f073602b44398f411ff64ad47f786c301362084212900c903f01dc016801d0776105421880ad1e811f9e19581a28d4b08ac13791588c770cf469641ef8342013c075804101b6034403b80290c7611447298457082a219444686a51692149c295851d085a059479c881f10c61f9c1cd81ef0dda1fd43198f4f042a21620f7c0eb008201dc0398067245a01fc11581ef0c663f1a0f7cc9301fe04f40f786ca8fcf037406d807700e63d5c7e88fe70fea03fc3f386ed20f6324c55846a5823201dc039865f0d4a3b546c28e351a96063c07f817911860e8c434488d81a2115c729845100ee01cc0338431084a10cc5a486610cba361471a8e4107d2026c72284f50c66189c24f8e0d1c9a10fc0f8486581a2115c22881a100ee01c41ff804f00ea37944328f49111710cc459486580e601dc03a8fc101fe37940688451082a394c075804100e20ffc0bc87f511861bb4377847519261f5437b8d49208a069424f84f50cfe14bc3548e590a56219231dc1a1009e2234391888b0c7648b4075804100ee01c41ff807500e6233c7e08de501fe1f544689044919f18ec075807700e20ffc08c80d10456351446788d11052234c2928d6691a7037406880771a12111c21882c315f923462b98e28919f01dc00e802b16a2373a445c04f02322d04445882890b7007442d488d8ac2068407581a51117036c0b6802900ee013c0d0863b1e72059428c81791ea6222c7318f5707d22f0c7ae488b80ee352c445463b82de05b403b807107fe036c0688029003a02f429184310c7605944468e351c512236068801d017a1094291807700e20ffc1f4888d0c8639142b8850e911b034400e80bd0a4638a231dc07700e20ffc6cf8e28834301dc03883ff009e01cc6918e9f01fe068431d8f051d6e04dc6498723111a15cc46780e71ce5233e2b9856100e201dc69183ff034a05e4739488d80e201dc0398e9f009e068407f81370e1e1d3c384807100ee3adc068845108ae187444688cf008e013473684311df1233e20a922900e201dc0398e9f01fe01d476880670fea39b42188ef9084a233c7818edb070221ca467c0d1003a02ec11e807500ee01c476888cf04a63b14772821104de03bc15547f582f21fd2467c0d1003a095405d488d80e201dc69183ff11cd21ce04c81b10d8d1fd607380ac8c7718ec27187f500e201dc03984d501b600a4467884710963ab4265854502c91fd631d8475005a007403b807108f23be41dd852b1c9e01dc0388d2310e518ee038807702321fd431d8e6d1a460ffc068801d111a02f405d85e90fe1233e03880771d6e05bc414488d89aa046442288470a5231e231dc07100ee01cc74f80ff119e3ab4446863a919f036c014913c8feb135403b8073193e) (q (ReplayFast.packedGroup 6 0x3cc47d78fd30ad6025421d845f1f890a8e46d843307ca06cc0f7c07300e20f6472b401b803a0344228804f000e01cc03881ef1cba011c04a80751d2e341c00e83d903ea068406e806700561054729801b0a3a108483b8ea11d2210ec3d1856b0476226200dc07100e6341c00d42278a56063a0f7c007003a01c40398d0707b2034422b888b08a107a60bc81ee803b001c0d0804f003a0f940d980410ae61584039807107b2034435488d11cc63ecc79880eb0c5a204c0f441b380e63b546c0401d800e123c0fa401b87b21aa2003c04f0342089c00381f50232034400d801d036504d6293849a8037013c00d881b03420f94113800701fe07d406e807500ce15842b8857308ee03ac09a9043078e150428241358ac2013c00d81a107ca001c26a80ff023211042548859108e0a8c38884f1108a1c1c42a81350a7511de03a806720163fcc22084a90ad607c47fe401d8d3213f42318e3f0935006e113800703ea0684027801b0366437408c80db01a201c4014801d08c6126c29485270a3620a40b280bd1cbd06ce33f84fa8037001c0fa801b0d32215200dc227000e13540d0804f023201dc03a868f0036211c71984f9095212ac290849b0d22192c32a88050ffa170436c90a90bd61abc42b860d1079006e00384d50d2e201438987fd009e04646cb8845103603fc0d0807500e2019c1f7837f009a0e7c23b83a31086213c32f85e508fe215c332801b07c22a4200dd0a90366006c873885915621aca23fc04f0232365c422839f10860e8c42785e50cbe08ae29190ea844f001c26a81f5072e1a6442a90ed000e07d434c84d500ee01cc113884b09f613f48848485100e1cf42b283130a5a321a113c04f000e07d40d081190ac208ac6cb822700161a6476a847f1c92174223fc3b31ced08ae11580eb009e001c0fa869901fe13e424f813719261c8c0d4836b062d08ae00381f50d320e5c26a807700ea00b400e884910aa08ac1df87fb09f216042e186870b8220b442986970bd6201438986d907de188c10a82171fd508ae00381f50d320e5c26a822b08fe0fba115c007009e06840fa8821023201d4281856b10a2365c15185711cee12a420a8ff920023d0c076822a90a307d4003869909aa216c88091089093001c0fa8699072e13540d0804f023200b400e88551c66214424f86670d221ffc40387950e7a216c1519239108a107c55792951091216e26a856d1095208603883da8cff208433f483d8c3e214a419d1230d5d209602381e8901b06b478647ef8ae213fc2ac47578a1a059236dc2f505d6196a363c0ef1a411a960f0859a8d374a4c3a18d688c5f0b74685457f81ce23122b5ce7f01a21a6431990cd08ae17441e2c573193108ae07f822b0dbe075455886e1245201040338029078a02b40b681751c4e3fb46a98fdc8a0b03fc2828c930e4606940d4817906d628747a645418ac203ac00580dd01a2007428185051926439c39186e5034a06a46a2816d06d602f405d8447058e382440790188a0b21645588e7a8a073b5443243c781d603fc115821504de1b7c91681d5233e35241e583c718210f1604a81ad0a0635141e28d248a0703946a282d18dbe075409b41358d2e117436d4007826a013c00381a107ca01041f380ff023201d4033881b0a8215ac31788471b2e152c2a2884510ae212422e847b0f261e9c281850508760e0c09b87090e224684363877507aa19b42bf81b30c7a3fdc16882de8c5f04d40278007034215042b5856f10360f941f3800b00ea019c1e3862f208238c48048ad901d61a92317c1a1026a001c2a0856b07ce0f94607800b1cc6433a2b5c1a107ce0f94607800b2116398c42d4135834204d42a0c52d09521a6a09ac1350cfe215209ac1a1000e0f9c1f28c0f001603442288457026a3f8c444413581a2115c30e804f000e06841f283e701fe01d4319813515b24104846822b04de110c2cf86df03aa1d5c42c8ab11a5a182209ac1a1000e0f9c34b88070e7a0344228841508ae0f94607804f0016046406d807500ce21942168541193e31e42ac8847078a12a41e390471ec204d42b5454180ea1fec865882c87371cf42b6413d907a036c03b8073005a0074265839b0776327c838855a800f013c09e800703410e6e03b807309964314296867f0fde138c27388e8800f12941f180ff023201dc0398071108e132c2968ee90c5e365c2a285411d6a04dc3848711192648a43ba87230736001a2a0c02d003a3b544328e630a8241dc1dd462f909619fc8504541823201c472f81871051001e0398077108e132c1f1811901ba01d40388c851d9e211427184e7109621542a5800710a2167c4128f00800f0344038859d0b8e0f542298007070610543fa8efb084a39aa1cdc07300ee132c1f180db00e200b400e80c7079221447e78687108a133c27184e7034a21540b6816f0b8a2b1c1df8eaa827b013c07f81a1023201c475c813d07920f1c21d8851108e04dc7848fcf0e120e6c42292291dfa0e7c02688430fea1094737413d80e2013c40d8eb900ea3b4c0fa81a1027a0b741708ef700ea01c476980ff01b603440338ad71dce09bc077819d1a421bdc24f84a911ae150422b8daf0aba187435588328a83037406d80d100e215840d481a506d605b40b78367159e3aba09ec81b00e234a403a8ed3081e03fc06e80d100ce) (ReplayFast.packedGroup 6 0x328e66f88a091cf328c4738e3f1329328e6518ca7196d328e6658cd109c2328a653c4db09ce329a66fc32b119132de65b84d919bd2e3e1fd8b8e97cb13a449d4bcd97ca14c45e64e499c82253a723c93b09ba2502722c4fb092939064a284df128138fe26f84e912ed341e2318d069c6f25ec270899a99b30fec66c4e35a1be10e236bc1210dae06926cec65f1b3938ce1d98e31870e1032164c3fb059133662978cd9213938be6a182e69c53118c27784949c4f17d430f4e1b8a6e1aba284c14d0a11384e2f290be990b0e1c20547ab88c632123b3c7670f5502ee02c80ba9acb0cac6b24e118bc222aa642c4ef1909376e6ed8b8c8b131a242c4865a9c1b195432582030b81382685b8690904320846c04e058d0e196a1cac5df0729351e6a38dd49b4336048b68de695e336845784dfb9b4a37526f9c3a31bae36966d287ce97132e241968aee964b0cac5924de78bfa19b43574de583a242e2592c3311649376e1968af4971f2e141968ae8964f2e3c1958331164d2e3e57b832d171d373e22391d09b9b00948684ae59e4a12a479549f795ca0cd44fb4dc3866a27b26dec5330d5d36de38587fc9b6315e433390b89b5f0b2c33a863c9b4f1cf429985649b4711ac6df4da1865a2e2a6a5cd4b171d367e6e68af69b2b19e435d4d938cce1a4a6c2c9dd13ed0e5601c8025072936062be85fd0ba9359e19a8ae293bb0cc44ee4b1986622c626b2c33116451a963258510872b0e541c386a49aa30eec2cd4d4d80b602f26a5c5fd171134fe07a80bc9437327450d4d39874e43f2694c38d0819349622e801c9a47189c35d4d198a4e107c24a846708ca437a686c4e10d21341e34e86830cb52226683888898d3149c1da8c689a0f0cac1928c209193001c4644d03806e437a463c0df118d33661908c7498b3139462c869698630c946184cb99a7644f40c64cb589ca139c65c4cb38cd61a4a655c037004a04b262cc52b0ffe1e5462c401d8afa199c00e4c858cfa13222eec57d0cda177262fc7350f9d30be3d6850896c32edc5b08bba944b199c6178dba902b289440a4c1189ca139c6594c0f89ca139c65a4bdd8322043c0b24a5d866629725e0c7ff0d252d865b08bc0904319943eec8210fb92f0e8b48b778fd6187a5b8c66d0bea1aba5b0cbbd05922ee25a8c11b12192d2622e8dbc96372e145c18b87171a2e3c567c45d1b7a19945674ad988de196a3ddc7a70f752b5601281e6959f4434349476b856e09a22eec76b0bb92b1e6a6869495830f2c2d145dd8afa17f42ee48c3874643fa448c8c311212ae62f78b4e9563077c2cd4a2590020b9a3b5c76b0fb928860358d0c94371ffc88d48a1800e2282500ccd90b1d22e633290b8865f22e419749f196f20ca450149038cf21afa474c109025d239e27184e509ae32aa46dc4e309ae25da46bc32511f9235662f85fd18c9234e4698333064a2892469cb71065227f2468c8c5119f0c941998a20918b27dc1948b6c91870ccc5ee48b986560ccc1928a1a911b19943358b64865f2234197832313dd22465bb8329140122364f8832916cd22265bf832316d1221e272894e910b27cc1948b6890e700b435448698a4a37ca432c2711a710546031815090b7039c56041e981de07a2412c0e71049215e04a8e0490ab0e846e1485381d60692428c26d11710c6e04e831a9033012440c484f80da21ca164c5ef0591212e3308dda909303ec6a8484781f64a0a422c04716c11e6e13b879a8f2303bc3c8478f88761e3a3c5c2790f151e1e03787868f3f07043cf41f5832a07d23abc1950ead1fd602387f49007066c4014843821e2ae2405c0f510151dbe079876e905b025c34f809b1b4643d46d080991b2a4aac6c98d591b4e193c323882c90231a7c0b480372306437c0c98054805b00ac06e823b0052036c89f91c100e601c41ec833b020601dc1ff802d0d3e437c202843b1dbe01d41f0826f0d3a2354208855f093e0154648881106d120f62cf862290670a34070482d8b3e1704452482989662f6a410c8010d25206e0db820690270d5470347fb850608323d1d18f0002004c58d479f85da082a368c1b704151b3e51990e28d8718946a086968d6703b4311467f81ea0302110c23f0441188e82e879e8bef06c46fd456b8aa233aa2a0c325064624e2282c05f025d140e48188ff09ce242a18dc07101e20c6a255c1ad04f607da247c0f115a911fe0dc81e488ef162401d445f8cca20ca1e3c5b121c50a8e0df86d084af166403181e504ae2a44354842d089d07d6286855a83df043c49841b38a4a347a0d0c10705de050a09ec2830411019e367872e809f199c2bc8de70d25007644886928037167c708400781a201d40398071009e068400383d9003600741f3804107ca3f0c7ea85030d863ccc7e480e5042a019c2288daf082a3f6c2cf8e271f7620642fb8e1280cf006c00381a1009e01cc00e83e707ca3f5403883d90a063ccc08c8fb702f22d04414401d80e601c41ec811900ea3a8c74b83e31d3a398c3618e99027a007469f8ea50942389c74a8211110d007603980711a0e0f64867401b80e601c400381a1003a006c74980d108a20f940d9807300e20f640688e2d00e610b47d9401b803a001c0fa81a1009e006c02083e50366236c15181ef082a06cc039807107b201d403386a70a3a41dc21684211f7e))) (q (ReplayFast.packedGroup 6 0x309c15c905b06f2165436d8312909f313c62e8c410f7231221a5d2b500b60dac2ef861d0cbe1aa434f83fd02ce0fdc1a5804d18c2078411e80b9057247441fc8055080a09b4546838107c206246489179055a03f4427874898c30624619c039006a45e4616ce0b00a930a62ef90c11a96309a1c9c3930815309e02d8cb0984b0c1c181819702890f0675283c09813059c4594c038ca21aa2595cc0909d2300a464ce5d1655225e44b832d1191301e1cf841c980b3bc482c8215206d2cfe069855e967b2cfc2fe8b3c87830f0409985df0cbe3aaa58fc69f1d312c6e34f8d9c87830f042ef85538cbe1a321e0cb1f0782154c32f8c06860330141808b1a980f14ac2128c0700b6078401a8c25227a39aa612c1931cd5308692e8b0e980f01544594bff8952357258fc3c100b6154c6584b1d963a2c7a1e0c5df0782166c590864f19312c862958afb81ea11422eccc610a5a2e0c1f885d916420c9c64745d985ce1ffc8b485d9185636e461645d985ce1ffc8b48d8f17fe176457d4c059866326c6d08c948d1b1a7c72145538266177c32f8eab1cbd0a561b086d10d1a0a540708553179b057c2884bcb979a14c42fe8bca96ff2dfc1928c25184230a46138c2d1c9a308a440c00718fa2202601cc03180a139460343c18b860f02715c6891d66196a65ac0ff1a4131866308cb498fb31f47608e2b202138de71f8e369d7b11945c14c3589d230d275dc3070226196a1b2c0d501a60d925f1cb7b04462f8a5c5c36f17153ae62958d9c87830f043ef463b8c76117a759c2d31d6501ce03a80dd00e51f7e02e87de8c772c8431d8b0f961a17f45874b23864a2c22590cb2116453ade02a86a89d6b11ac5c14925924a329a750cb450a622d0a63ecc7d1d413ace16a803a878316641e04eb1800e2202757c29104113ab64ba84e512f507c603681f0903f311c1928bb2878302e42ef865f103e32b41c385290782102a755ce991d530c5c0b3481f903e3a9609985290bbe197c18b8e70903f017405c81330bbe197c1dd8039103e3a941318e5f04763a6414580549d4b0acc10484ad0d51397e05c8d4b8162114240fc0b90162207a2b3d037203e084c778436f85ce117c6968807067a1cf446a836f0acd32d622f8d2d196a0d1c6474cb597fe17f45fe4b8d971a2e2e22f8b8b064a323e61685fd18552e2e6a58b8a98c30b9c69687fd067a0d048548bf51bce2fca46ac8d518c10dbe1b78d2c990314a44594c7d842e08447664c7b8a52428c01d8123092d2e8661f8325174131de72f8cb5132d305663b832b110d302e60a8c0a97db13945f64c7798ee31f464084e3191d31de63b84e709ca31ea72fccbd19ae138c67e49a389ce30da4cdc9430a6e25024ccc999134614dc4cd48db91b6397a751c9a90a5e2682750d02b1c563b82645c2d707111e8e03787a2986301840964b8d98622e32626cc4d18b6311c6318e5d187d30ce6458531191d2e1e085810d0cb52e162958aca9707147c2874b7f970e2dfc5c28b8117062b3e2988e5c86030c946148c27184a2b3c619407380e6036c1b283009d3b038405888689d3711cc2884cb78d260b9c65b4815902a429a74cc5250d513a5e05882b704c93a46238840c999b3a444ca4925924e139c49249919322139c4be498b89ce262a654cccd09ce136c6544ccd994a13846664e9588461aa2749c4d912813a464c084d9133d3a362bd8dca912f001c44b45db843a0fc42ed4e8981aa034c1b34e878af61752660c3fb19813a162f78d4322352b062f68ac096ef1f245bb4de58e6a43f2120c5ed0481307e29484968f5b0ad41bd45078baa1eb428345878bde441a23bc58708ed0eb61d6849a9253137c4944ac78af63792500c665158d12be25787fc8e9b137c60f46e98bde2802122c74d0dd1090612087eb0f9245a46c582451cf93a0e74186968d3709b434d4e83a16e362a3fcc7f90f8d36ae6d587e89d03067437d853a9cff02dc1134c5181463142712c4e31c491cb639687ce940307446c58763048109262948e28848315ec31082410492280473e40cd8a6203324ccc5310a662662590c5fd164139f62bd85d69b8f371c5bb4e7b8afa19d42f68e7983e6169260bcc170f5a175273bc3fb083135962718df295e335945784b1996322e0a58bcb1706622e0273aca33011539ce62f85909bf70e9c6fd4e6f8ab61332735c189031601640964e5f9cbe25d2730ce6112f5307e3348c1e9b7717ac2968d948fbb199c3ee8dba9cd30a3456185590d81396672c85649cc70e5c86a446d88da196a5ddc29f0d852ede2f78e2e8edb0d8c3b64b61974a2edc5dd83fb16c1398626c899a9cbf13744c54c7589c631d272ec39f09c6444c94a4e598e7a1fca72bc70b0fd1394e2f786710d5d393e1cf90fe9c9714b42b2473f8bd61aea365c1af0d961cfc9494c7588ba0e7c725929507f61e545e68c749c9b11741fd84e31c970e7c6edc47b08321c543cc4b4997662f9c5d08bcf17c60fec1cf8b49188b311420c4d158bde187a66fc02300720eea668c65f0b02345258ec5311639332e27284e712f52c965928dda982b30542718c0698ff0b2c33582e498ef31dc63f4cb78cce2f825c9cce508ba3342443c88717422f5c2718bbe910f32dc44384e9172532de5cc84e7177131de2748c76981330242738c04994f26b44c084e31329) (q (ReplayFast.packedGroup 6 0x1aa46b780f70d3e102c256424f8b8600ac0d3805b062e093c29582bb03be431c0b38eb88577177c32f826905760cfc738424f834e0c5c015805b0bbe197c127839503be431c7384351831e062c0848d3a849f069c18b802b047a016c2ef816d0a3e149412781df03ba431c1a882511ada474427e85d8849f177c12745d98c5230548279075206e3d54778907904ea06c42e987d688db0b5489e43d9a3a201521cac2b30bbe099c050865f0b262c9c94586a8849f093c1b2c585164d0d461328b2304750ace2ef826704d2166c159858504750c06345846c852b2ee494a8bc8849f099c13482b3047500ae2e181a7164a0a5401584d5034e177c32f83011d32093c3288cec860300ac0d38b3106010d2e1918adc860322242738b18852b2cbc14a42bf953213a45514295834e00ac26a8351052a305424a84630efe0cac7244295834e00ac1a8805b182a2c940c583b70762027c26a889718f600d489e8191032a43242658e36849f2cdc754402b8056111c32f85df00562c7c12741eb87f207ac1a2424fa3a2197c2ef802b06a2069c74c824f00aa3aac1b291c6849f177c32f8e990c9e166c1ec8b1b1d3100ae58485c3049e0d440d3805b0bbe0c041d9843901460e5468c844b1c6a382c232849b18d2048c868831709f60a540158075057e078444042958bbe197c01d85850b36213c31986270eee0a540dd4301834e2c941a5832d049e069c180836f165a3af21a5c3510e4e093c0d3830108ca125424d84fb024a048c42f88970cbe18ec2968ebd072a00ec2c2884f0bb20d2c587430186020cb4578833117122c5c410430186022c7431d4727834e2c941278397034e2d143938ebd0a5a2e2a393c923065a0c0631d8301067a2d3c59e85310e4d0f661ec8eb69247446c3ff892316762c5e5788b1706622e3a5a2c1a722360e5c1f88b310ffe2cee3b08b3b0ec20c9420c8b80967710646114ad98d0e2b62593c5df18512c6e59b86da88bf028c22f424f849e2c22427c69f1675091e42790491ea2091c80d4b09834e2c9a427c84f047e092c7a5484f9e8a090c80a434b86820cf457c430186962c22127cb3106a2016c0d3884f049e2c6c1804b3b9d662ca2180c5c30bbe197c18083f10872166459b88b30db70fe402a86db07b9093e32f81a706a2093c34f88b2961f2d3c1968b0f18420c946cf42bf81a2037415f4b3186560c8c1968adc909f213c597c3511635213e0d383d906a2197c42780550c612cb62968b8c82c3058474d4b2988d63762463c6a92522062a1b7c39508190d46294852506a2069c60a4351834e147c29485250a56093e2e18b2716fe093c592836f0d5a0d42416c33721550f661b28d30834f016c2ef865f034e149474c818b031e0f648a888bc834f0dac02d85df0c3a197c0d385290d521a7c594823d05722da48ce826503be077402a92ab0476356468190c707e243d446391f104d6104c89e83f90c06110c416924b23612ca62ef852907b1213e1ca90de83d721d40f5824307ed0f6632f86a90c9e00b41ec859a834f016c2ef865f034e213c354869f07b20ae48ce826500aa231c6818cb88eef06e411c43d98316063c619877686a30d441ec484f834e016c2ef884f057207745978264964703542284b21832644f2427c1a70ef234ec0d387790a56147c02d8187227a1ee606984508ef300d4600453999b6330467141a780b6177c32f81a70d52193c2cd802d805a062c0c7809f186604248a8806100aa117e1c3803a87b314e4680435188be14c41a883d9064e2ba22eec5dd1876139c62545dd89ca30d229cd11b0ffe1e541938b31165a2ca43dc8b3a859b102c2c183870b35093e127853919f6318c5a282cd17ad14e63938b4e849f14e488d8b4f0ffa42a4892853117960cc459e41a780b6093c63b88870bbe2da428f852b0b86069c3bc42cd9726331467b8ce504460b342ee477986622c8a0d3c88706a2069a127c05b049e177c5b4851f0a561de434b87ff0f2a213c46ac32722691de666b8b2119f9093e31384fd0bbe016c5b4851f0a56170c3bc8727204a3d8c1278b09064a2baa3bcc7790a7314e41988b49177d1de63bc833711a91de66968779215530a601180391aa1069e0d38bcf064a316a5b6c0ff026d2da615c8268964333fc65e8cc91c9a33d22eec3fb0bb90f06189905a80b70f0432f85df00b614a4354813302ce2c841b983f924b6170c8994b218cbe177c29486a910e201520d3c5390a620c9c626405b8782016c0d3852516412d0e15c8b3384c62cbe1bc8925851608ea46ac63306f12326443833112491de61a88bca8e4f2354192832715d514e65978b4316663a8446443d996da2dbc5b48c7516d50d46192833106972c3c58385311029069e2ef85c306d604cc04e861d02da197c354864f005a059c1ee859b195a01541b983f907b632441a5818906764b0c1ec810306a215840d387210e4e46843a781590ef21b6c11e80b104c60ab44728d6f0a711b6e43a8dc886a3191c32891fb081e44ec473434b995a01548bc8c3321f602e411c8dc880b70f0409985df0cbe016c36d85251d3216640b385c306960c4c69d803503c20ae41fc837924b60d4430d422d8ba608b236dc5990266177c32f85c30db6061435486510c8e13f469d840f006e041c47390e3099d1b6e1e081330cbe30a41a586a30a56) (ReplayFast.packedGroup 6 0x1ab4795855d0ac23c54700c371035107fe03582e119f647dc91d924d002a07fa67dc00f00223dd266ac0990362203470b8f17042a38d263bc26b05060a1478c8f2103620b843bfc1ff22aa3802300cf2d01aa110c222843f1e4a3cac79384b31e5212cc69490f5218a15142a884570b8e31dc300877f197633ec2718cd49d83434472d4ebf84c208fc10b8a869d7b0dc43ac871f24f6022416e82f7256e3c44789888916a203f47564eb982863c423f2c26d047e1f946114eb7802a07e2757c3e70ae23ca2756c16d02c53aae13887589d53026413b91f69d4f09bc13a8f1d25ce3c6a752c6b90ae21572751ca3321c1346e1098f1f05ee3c621c4c3891a353a8603a8d351a66305403f8f17007a06dc022803b07123c8a74fc19902893a6e11f8f1a80e311040388f2a9cf30bdc78f4e7590363c5a738cb8f1cbf0bc478f4d558132355272ec2111c93085478b891d1cb5390e2cf844323e649341e78019003538fe20f8e3080e310ec79380a300e138f620f8f229c6b471c72d4e2f9c7a3c42710cd351a661aa270ac2171e2d366e0cb8149028612d40108f2907ce332e8638e5a994f1ae41b44c6d8b3e0dfc22183d48b5f0c94949425984b21f7a2d4c5af0b5130ae2f390d49837329c7568ccb09d226325b3caff064e0cb45b34bfd9856366a19ccbfd18da0ce460d434197fa0d0419e8bf29c1712ec260912a96a303ac0d14b03864a2c0a493cb51132d23e649388f90236247a5e6c51f17992bfe1958331064a2bfa2a0c54112aa0cac49b4b09961216fc01c808a9b3f02646cf4e09888a1d623bdc0e50ef53816030812e9bdf005c1e64b5196a22542219c0f5086611426ecc4631c0911f622d84db08f91f0e04e809f0f85372629290ea91e3027405088f09b7314b46e94d9f84ee22226c7c5e9217d35c6054841c9abb05c40d24d5989220efa28bc46b0a2d0b5e01c803705ad35462f188aa9a9714a45694c998bce3262558c5e7076e2ac2079c26701e602f2404c551101134ee49f84e712752cb6440837882ab05545964d31884a03d42294b399672163268cd2290fe9340e2188bd29333266475189ae985f1a2418545078a0e0fec85d8639185d141e1fd85069a03438c2694cfd8cea39e267bc5ed0c3d33a605882688e1b0a5c3864a358cc228d2672c4b30bfd336e3308303060e065c75d884b028931be64e8c6e915b008c4564cd7928a0c944b04ccf8a4e0ecc24a45558d06155435f4a1b873e286a45ac1f3116933160348cc499931a8413186da998b01ac0378e9e83af03b413681af008608fc10b82a91e16075a660c06901da09b40ce4c23982a085c6114cbd8cc21a7c7534cb98a62429a656c6690a5e441236bc0ff0dad03c602880f0995319946a347f988ba15ec1d3858d07f61fe2652cdd709ce3822651cd970a4213b4631c061092931862308d70985730ac6308c62993704240868510992f17d43369106985705e46314bfd992e30ac1a38bfc907b110c41e4c95894a2db2647c28d0475322e3e286be98eb31d40ba816f1e7d31d679b81791fc1318e79e816f1e6931860ba8fde96332c643124c1580863052626c0430101312e10a8732987700cc1de4c35807e02aa614c103026d29a62908a6898474a3c1544c218b5a196a60ac21700fd2046408833a982318c4605c0fb08a5300625284ea97d300fc0404bd781a6114a5e4c02117912f2e1928b1083db06bc11f81ec85fb3c7478b82fd1e352f2601b83bc978700e401b8c8a972725144a0853312a12e3e0df8289040d2e363b983cf1717004c00c87b4971311142b246af8bc6098a2fdc5190a8e144229ac5fb0a6a1aba5c2c107028d2e06148820c96ff199c2fe86ae96931a7c28f88aa962f196432684cc8e530e8430f87630b191c362bd870d0e522c5c2c7482d8bde20b41bc82971c5d17565e185d48d67154475a448184de1aca16cc7c90f2a164416c8480968b16e48644b3d808204040b780eb02b2069c0404b3b8f3e022c73a803905f2082a417c4411c2901c607c8071105d2cbe050828901c12cb621d838307992cae0808158964f158c429470380821c0a592c0f90ae2114258fc0f5084a02f4012840a963b03b404148b5859e0b92450c8a1000e22d258ccd410d252c5e73e81cb043a098a0dac5e7036a166a587c1c704752c262df8eae83d3011c0f44af181722e12569c69d1b390c6e0cd831a903303a440c484581ce21120b0c51f02c1248e28d8ce8912f14846f7488980d646aa3b8c06b0ee11cce39986e500fe00140fc4881856e0ac407047538ea62fd2432c06121f604a242fc6790d760a4c481484f95a61b02426ce210d5121062f5861e8faf01841dd47c586b20d5c070477f995215146088ca509d2333a3b5c26904ce0ac411d472781621daa31dc0df0c2d176604f8be888d302740518438872b192c326811681e303c405f42b381d22192127c84d09d221020d3d1a10dc101ce22e848080b72cac605402b8056069c02d824f00e60ecc18b844b0566471c1ca40738b8601ca15dc46508d244f2039c05b034e00ac12782bb062e0acc0ee81df0a52177c32f87c50c7601cc2ec463b834e328c015805b05760acc0ee81a70622093c3e281df0a52177c32f85d9a146126c0468e70857700ac127805b0a520ec415d439582ce14a46ce42bb8bbe197c2cc826704d2)))) (q (q (ReplayFast.packedGroup 6 0x3c9c3d2819d0e32057427f90de8f4b04440878037088a110c7958f2521f243823a0c097062203f43a092130e324acc0ae8443087e13fc79290f51e4d1dfe73c877e8d0f34cc69a801702921a1c6104791806a08223bfc035040d0c463bf826b006a081c3bf87911e5a09fc18847918efe09ac01a8ed48eff00a478c80171d4d0c566ca83148ebb005c0a24711828a3c422c4c2d31c1a16222dbc27d0952167c3bf44d1888610fc7928f2701461df21a6c6ab1e2a0b7407180cf1e3a0a4400b8f1f05e23c8471a8371069a1d742d9922d1ac63b3a171c0fd0006349c75682e28957085458e44a3923a3c5a242cf1505a303ac04042759c7e3c9a116c2790459084e35a85f68387011479141ab81a6037c31982c308ae42cc5eb416b8882084c792401799ca005c78c806d02d63c840cb819303363c547888f131a4e3cac075809703563c9410981c321ce352478f849f15ae2f6c78e8f2304de0854128c0452369070e0b58f2103363cac0c98f1501d606ac79282131e26025c00b8f1900da1b946a28f1703860672109c445087a3cb41288f268387005c78c80df04ea09bc0e141ab82d63c840c98f13012e3c54075819b1e56065c7888d27002e3c6406f8441095221640f88bff21ce3c7413a86e51e3635146a78f1682d7005c78c80d301be09ec0b58f11032206647898f2b1e2a025c07581ab1e3a18cc10982d10e3e06a42b0845685a3005c78c806d1aae1d64793844508823cb47928251871a0f1a109c36b143906ae0b58f111e2a03ac0c88f13012e066479580171e32034c10a8371035606a42b08457002e3c6413d806d0c3a189c3c88f2d1c121d1a0d5c16b1e223c5407581911e26025c0cc8f2b002e3c6413d806d0e3e1bdc3ac8733088216740d58f2482d7005c78c82e104f6034c06f8d351a66084c0b5813b1e263c540ca80eb1caa3cac43b8f1d09463c5c423863310c63ca2109c0171e320b8413d80df0e1e439c04486b505a2084c10a8f171e3a211c3198a1d04a20dac78a8f1b069a03ac04c81b10bee1aac3d2859d09a23cb2168c0171e320b8406f88eb09561bc40768f1703873c6c6a78f1c837f18ac22b41ab887a056e6708f26827f03bc78a40db81da3052047cf2321923c9200bc08f002e396c73c815a802f036c0478f1501d601a40cc8f2b03223c4c0cb8f21002e034c06f807f0dbe1b9c916922f0e9e04fc1038b8f035606dc78d8f1704423aa43cd8f1d088a08f4161862b1e5904fe73c808e81b7023c06f80db01ae34d46998043008a3c5c79181b70412081c34482fb027e0e22047c0171e220b44796808f037e070c78a43119cbe3c820dfcf11002e037c72d8f1501d606fc79483110276439c372808500fe0f9c0218f251c1e3c5a168ced701a6008c8688f151e2206fc1688f2887a73c6c78b8f1d04c208fc54241bf9cb6005c07583d31e5a3b5c0db81bf1e2e3c6c021807f0dbe1b9c0ea874f090a3b44790448583263b14693813687a7396c0758017090a070c1e980010006010c4448f1704e609e478e92a71e350f4e00b81c301d60f4c03f800f11390f4e034801701d6070c3e891b51e2609fc0c98f208623396c24f801701be3ca425184a51e563c940ca8b091e263c5479680eb1c1e070c3e880431e2d056e06f820701a6056a00bc08f002d07062218f2c802f037c72d80171ac6083478b82171a363c7478883d31439005e72d806901a6037c2ce85b30b7216dc7968f250886005c7888197032206647908f131e563c5413f86ad012e03ac45792b324f63c8c90986fd0c1218740e08207171e06ac78d879b047a0a7c1618f1c8383036c06b8d351a66080c68d82fb027e0e2478b40178b663cb42dc8f250886396c18880171e56066c0e043119cb6034c06f8207036e3c5c10b8f1d1e3e0f4c16385c706210f4e72d8f1f042e3c741b981c183823c5200bcf2509523cb42ce82dd02761c443ba83d307aa01f40098017111209fc13c8e711e413b5e06f8ed58b660822168ce5b036e3c5c0218ed51dae3c840cb819303363c547888d271e5603ac25182d100fd3b5e78a81bf1e36396c0db8ed51e2e010c075807f0dce1d3c768c2211da13b5678b82171da33b5478e4ce5811e396a59dc52109351dc6792859d07bd12162218445087e3c947958ce51e4d0f4e25483d283870b745c78f1b04f2026406f8207036e3c5c011820d01a6434472d91b7088616e479241c19cb603ac79080d301be01a469a8d330ee20b7440d8207171e083478b80230072070c0e08f1b0b3a16e42db85b3042e196c7928f2d1e3a110c75488af245a3c8c62683e71e52121431983bb058642d422b47719cb603ac79080df1a6a34cc7688f17042e3c7478f8ed51e5a09fc3b88f250b7208246b78b3b1e36127c70580991e5611145104ed581be18a42d986148ee309fc221877109523cac0ca8f131a4e025c44447718ee2288404c80131e360f542ce8d6e9da3396c07580df036e383c6b18f250b3a16cc7968443115e34747914ecf982a3c5a765cb8f01323c6a764c2dd040d3b162d9849f0072022c79284a9094a3cac794819b1d493b0e07d8f1c9ce339c478d4e3584e2495478e4d698b3a0a2478d809905063c741488f2d00d609ac06a8d691d521d6437e91f30e3e38d4304860b0c3a174c79385b91e4a0f541bf8e3d9c7a114a71ac0df0d56) (q (ReplayFast.packedGroup 6 0x110c0888f190b3e025c1888029005e005c16e88630f5e39748e98f1c822300d409b8111027e04f478e4111829a04dc1ca803508de0a2414782831e363c8478e8111037911be09b8790875715c42ac4395814e3c940458029005e00d400b844308823cb4795829123a6083c07082d501f2045c72d847308de0d3459f4137806a04dc1478e5f040d04de09b813f1e3a0d3c3a08e5a826f167479085ad0b6604dc0538f251e5a110c045814d072a3c4404b831101fa00dc0108029005e00d469a8d332476127c2528f2907563c7436e82d51c560c1485183d38d3213e21d5c59d1e4216cc7968137014e3c9422181bd06934aac78d41bd81163c4404b806b063e0d2478a4137814e3c94796844301163c4404b806b062203f401b801705ba052478e813f171e4acc93d86ff1e36468437e8775063e057427f90df1e4e0e0c2e98e0307aa182c795849f1515029e0458f11037a0f4c78c8f1f05c23c841d58e5b026e029c2ce82dd0622005c25584c50b7725c478e44c5862204fc09b80a70b3a0eac72d82151aaa3c6c0458f11037a0b84790878309570a141458f1d1e3604fc10a8d5487a716e405343ab8042431a09bc021199604dc05381bd01163c442dc8f1905c208547908ad71e3904de06380a70b3a022c788831101fa00dc870849f026e439c39983aa87933c846978f1a855f022c7888029005e005c47780fb1e4223041708f18837b008466581bd1e3a04fc01b90e30b3a438418882af21ce312c1d5c5b91e310abe0458f1101fa127c09c41bd81163c4407e8037037a0a0c1408f191e364384871849f0b3a04e40e1d1550bed06f601780170ef9052614180351d91044616e820a821f1c6c04487430e2e49340d882e10f3607dc14e92b681170c4407e8037021e3c4c04b808b037a3cb41438293051a0a4478e8f211e363c6409f831f00da0abc0888f2511d63cac5eb8f271c0610f48c84111811606f479682911e3216ec1468f1b004203541438f1d0d0e1bc416e80170292022c0de8f2d05223c641468f1b03620c4401080d5050e3c74343806d021e3c4c1498f21063e04fc0888097022603f401a8d351a660f4c0e1815d0e361c643a1819d0f36110411e8f2b03ca131445d41c38042022c06a81bd1e5a0a4478c82871e3a1a1c1468f1b0b7606c418881f921a2396c036813f021e3c4c04b84ff07561b84959843b07923c9c25590c303850eae27f808b037a3cb41438293021e0a347898f211e360c7c01080d51e3a0a4478c868707a606c418890d11cb600dc01a92130dea1e6c118823d03ca437c2c585991e4e3c8c1c183fb07ca01141d54687842a3b022ddc08b037a3cb41488f1900da043c78982931e420a3478d831f050e3c7409f8097062203f401b872f249a46848fb85a982ba10ec2dd42af837a3cb408981111a6a34cc2d441bd8116043c7898097022604441888d351a660abc78e82830d0e1bec1a78e5b0e8e06f479247479e3201b422192b30e8303ac78a46fb81160abc78e82831e32043c78982851e420a0478d831f014e3c942cf89648d0f043c789808b055e3c741428f2105023c6c18f82831e3206c418880fd006e484c8d0823102ba174c2ddc4ff06bf437c79342af855e3c6478f8111022600d417b868704150abe72e813f055e3cac222835e894704fc2cf880d09450d7e036810f1e26025c18891f723e649ec35a801706be3c942cf801b0f5e006416e83d5093e05221afc113022200dc69a8d3321c90abe01b82af08862aac79242af827e0084665806d021e3c4c04b831123ee00dc00b8aab1e4a167c72187af07ce0b744308f2881170abc79687a5011624cc0178029002e0384071877f1e320c4401a835e8117022c792803711b9022e0458f27055e3cb4499802f0052005c07080e30e823c843bf8f19021e3c4c0898311006e167c221874717fd022e1578f2d126600bc014801701c2038c3bf8f19062200d421f808b1e4a167c1afcd550fa1022e01b90e101161aac1578f2d087e00bc014801701c2038c3bf8f1900da043c789809702220c4424f90f91e5614040ce86fb0a85022e00b87411e42022c0a08368811716ec79282af1e5a10fc499802f0052005c07080e30e823c843bf8f19021e3c4c1888037011616741af45bb855e3cb43bf8f190b3e2c72157c2af005e00a400b80e10e823c840898111006e34d469991330c2e16742dd8f25163a2c247934b1d926600bc014801701c2038c3a08f210efe3c640878f13062210ec1af4747812e1ebc5c682dd1b350d7e04b91530f5d0abe499802f0052005c07080e30e823c843bf8f1900da043c789809702260c4401b80350d723cac5ff8f27087a355c93d87470d6a08ec78d8d550de2167416e861506be18741b582b5055e3c72499c7411e421dfc78c8e5d1e3e24cc78e4ad795ae3c7a3c1c03504751d063a08113022234d469985a9006e1d04431810f1e26025c188877f1e3201b40178029002e038458e927b0e8603f401a823b1e3606c43c183350f352ffe86f840d0a3a144258ecb1d1e56110421e8f251e4e2f5e6ad808a963b23ac7928b1d08763c9a58ec6151613112c20648eb8986022a431c029005e005c4314741805200bc00b874110c7038c07047d184763c6a3a0cf2d021e3c4c3bf8f1900da025c18880fd006e00d411d8f1b03620c7c3a082310ba6) (ReplayFast.packedGroup 6 0xa1c2298089011703ec732408988a6148c22b40299e2a396c04480291e3a18ac0458ad71e41022e03b8f2508763c9c06380cb00ea3c6406e80d11a6a34cc17088771e2e0b0c12d8873219e108422a4089805e005c0878088805f00cc0518f2708760f1c79240298052005c03a802f1e31022678a8e5b1e3a00a400b80e101163c640538f2102220d340448c1d0b661862044c2dd1e2a0dc472d8029002e34d4699855d0ab6032424f868b08d63c4c09d912b0e1e022495b87d082233c841b88e5b0052031c065881b1e2e16cc61185a11d35032600b8d351a6603242ae40a79e2a396c04580a71e3103260fa8f2708763c942df8e0b0411029e00b86b90052397c1b4408b8052005c017ca7d1caa0b746538f2080530a441498f191caa3c8200dc037014e3c9400d8f130052110421d81c31e5500a600d8f1301163c4418880fd0052044479581bd005e05740fd8f150d8e3c72017c1bd005e3c640538f2501163c4418880c9027204dc796859f03fe3c84142828b1e3a3c6c72e873b0e6e1dd46af8c6d1e4e430c7914139837a00bc78c81111e56029c792808b1e2203f409f8f1d055e0a1c14081391e5a3c6c387859f042504de0de802f1e32022c788831101fa0a4c1468f211e360b8445b40c9837a00bc78c81111e56006c789808b1e220c4407e850d1e4e026c09b82251e5a0a4c0648f20844b04dc00d8f1302223cac2868f2709fe06f40178f19014e3c940458f110622167c0ff8d611e42174c1458f1a826f06f40888f2b01163c4407e813f1e3a0abc143828102723cb478d870923ce04da0dec02f1e32044479580a71e4a022c7888017093e129479481bd027e218c78e8571055e0a1c14085591e5a3c6c2cf85f71bd604da0dec02f1e32029c79281bd1e420894142828b05263c7478d8f2d013206c42cf8e5d1c2d0896112808b1e2200bc78c83151e3e0b740de8f21014e3c942528f2902223cac00b8349046616ec4068e48846700bc78c801b1e26022c788806b062200d46aa87b51e3606b41198d0b1e2e4a9c11e836b22ba3c721a4c49f002e167c1a44315837a3c840538f2501163c442528f29093e04447958017062a0d267528f2c837b022c788802f1e320c4407e82e1037a05744444315837a00bc78c81111e56006c78980a71e4a0c44014859f044a1ebc72e81fb1e3908960888f2b00363c4c01b8224837b0444795801b1e2600dc0de82258136070e793850d21bd06f60de8f1d01aa00bc78c808b1e2201ac188802123ee49340e18f2d051a3c6c34386f08387029c79283110b3e39740fe41bd805e3c640538f2501163c440358311050e0a047968f1b0b3e02648b385f6805f3c5401781111e560a2478d82911e5a026418882831e3a04fc0458f1100d60a3c79086ff054204dc3ac871f23ee324c07e8021002e0dc40de8d49199506f624f85590ac206a209bc01b1e26029c79284ff0a1a1e3c793402f82223cac431801b1e26029c792808b1e220c4407e8029005e00d400b80e101f2396c09b849f094a3ca42b885590a1a3c9c04d8224826f0444795801b1e26029c792808b1e220c4407e8d210f46026c1f28f271e4614348614111806a044478c8137051e3b240888f19026e0a3c0458f11014e3c94254831101fa218c91d814981320d2209bc1111e3204dc09f8f1d0506218a09bcf21014e3c9407e808b1e2204dc4378c9302223c64254806b062248ec7548f1b0512057209bc1111e32052478e813f05ba022c78880a71e4a12a4296801b1e26045401a820b040e38646b4411181163c4408882e103863c82088c1371e3a029c79281111e5a167c0de808b1e2212a418880fd10c633ec91d41c3826e3c740538f2502223cb42cf81bd0a5a005c16e8f1f06e60c541b341bd814e3c940458f1101fa0a041428f1b1e420b840e1886e822304dc78e82870222057601a80990fa1044609b8f1d050e218c0884137804204dc665413d8b3e39740384137827e022c78880a71e4a12a41888035042a01c42cf8f2d022202646478f1a8223022c7888311014e3c9425480fd1a4101c63b98b8b07a9006e038801b1e5a00a40178017021f0a1c8e940719e3a04fc0458f110622025c03581370dfe1c1c0888f1900e20b8479082dd021e006c7968017194e3cac1b480a71e4a022c78884a9006e1aac2a184ff0a020d7a09bc08b1e22044478c807105c23c8416e8f1d021e006c79680a71e4a005c2208ca71e5501c678e810f02223c640538f2501163c4409b8f21027a01c472d8a7d1e2904f678e81371e4204fc00d8f2d01163c4404b80a71e4a0c4407e80172476127c25484a51e563a947944137821e044478c808b1e2200a4017801701c203e472d8e551e29043e09f801b1e5a044478c808b1e22029c792831101fa00dc149828d1e423c6c170831f021e16a40de401b82223c640458f11012e029c79283110b3e110c00d81371e3a04fc251813d1cb60b842558f20826f006c0538f2502223c642cf808b1e2203f400b8281050a3c6c79081b118ee0c7c17085b7093e12943c58f2b1e521cbc8d087ef02b9006e43180a71e4a110c0888f1901163c4404b806b062249ec35a81371e3a3974251801b1cb6053600291b4826f022c78881111e3204f478f82e11e4204dc00b8970827b029c792844301163c44188809701fa222209bc0a71e4a))) (q (q (ReplayFast.packedGroup 6 0x1c436f9195233e004c09e81f900320f42009c0710dbe3c740178f1904de04dc24f86cd1cb60f9c794813d096a004c79540718036005c0a186cd1cb63c740178f19042a04dc24f800701c60344067801b1a6a34cc34580711e5612f425a8f2907ce032c0418f17008a056c0dd83891e4501c613786cd1cb60854220800701c604f4038402f8036005c73c8142802711048ca800701c61b3472d806907aa004c3ac400781ba3c9c04d80071e4a00bc03b808900ea3c6413786cd1cb6085409f8017037a355404583c8837b022403a8f1904de04fc06e8f2701361b3472d8069005e001c79282150b3a43241288f22811700bc04480751e3209bc3668e5b042a04fc00d80170f5e0b7404540dd800e3c94670859d01ba3c840038f250bfe00bc044813f00ea3c64137849f03fe3c4425f838d1a6a34cc872815b8036005c0a182ef1e3d03760038f25005e01dc04480751e3204fc00b8d2f1e3633842ce8cd4805f001c792802f01ba3cb421f815a81bb005c0038f2500ee00bc796843f1e4e226c30085fe805f06f4795808900ea3c64137813f0d9a396c10a80dd1c5e3c840038f2500ee00bc47241bd811201d478c826f027e1b3472d821501ba38bc79080071e4a01dc00b8445087a3cb47938293113505ae259814d8b620f7a06ec0071e4a006c00b8145098605ac79540078036005c00388e101b904f62cf80a281bb04f421d84411e4e0374795413d811201d478c826f027e04f405140dd8d9a396c0a683e51d5e03720a6c08900ea3c6413786cd1cb6085409f883d0145001e00380a381463cb2003c14d0b3a1b3472d808900ea3c64788826f042a04fc00b883d088604f41f380071aaa127c2548f291e363cac2b884570aba34bc369414d811201d478c826f0d9a396c10a813f00d2028c796859f088622940a687b481bb3c8c20f845080eb01d41448f1b05223cb40448d351a66037479285b91056438c67083911e4e174c0de86d106021e7c78f41bd9e360a5c3668e5b1e2e098410b81fc81bb037413a807505123c6c1488f2d0ba603741478f21011204fc14b8201037a0bf41b88f1484031b3472d82171e2e06f60db8d1c81bb1b3472d8f2307ca06f403a82891e36022414b80dd0da23afc78b40dd8d9a396c03a82891e360a3c79080dd1e2906f603a82911e5a110c1448f1b013209ac044813f0d9a396c2ce820104263c9c71f8f23008a0dfc1f281bd1739084e7968f1b01320a5c3668e5b0ba60e0c0de8ac907ca3c8c68e8f1704c207f611f8a8e837b1674221813f0d9a396c03482171e2e347479183e51c760f3a03ac075011204fc3668e5b00d2005c69a8d3311363c9c04d81fd1e4a06f421d8383042e028c78b8f1f1e5a358c40d82f705da0be4139859d0b5a3c4432d91f723e60f3c1ea878707ce0f9424f8f2b1e523c8c7578699213507f603a801701c200cc2dc90e2837b01d400b8b2f01c23c6c0518f2d0ba6223a045c2e11d71022678e8017011606f40448f18837b0a0c2dc8de8811318cc0458d331a6a07ec0518f2d002e01dc8f18f1b04f202244248415037a06c416182851c423c84211842f1e4e3c8c21f85d30702100c3c08785249a1d0c37e85f704620d1c305408b837a34d46998f25014618cc7968453011207f4045841508861b3472d82811e363884211842f1e4e3c8c2e983e508064aa41e741fd87060dfc71e8f2683f7114c04490da8387107c22941bd837a3c642ce81c30b7a3cb42cf8f2519c218cc42490c90582022456541c38c6606f478c859d03862464796859f1e4a43242e58ce1109202242f28438838706f478c82b10b3a005c0518f2d0b3e3c943be803321c506f62ce82831ada35bc31982c304ce179c2e5415da256082209cc27323ed04de00d875c81bb3c7c06e8f1d050609dc04c80eb05ba01d400b82f71e2204dc5108d9f1a4e027c0fd877d15c904de07d8283002e1344460802f1e59037613b821d013203ac16e807500d2006c00b829701ba085c78f8f171d7a06dc09b81bd010204e4791806302b906f603a801b007a0114791815d88be2d14793843b1e4904de1b8813682730f941f4816b1e4a3ca479585b91a1d04de00d80170dbe1b943ad86f7256e04465a88ead1e25037616e8f1d027e006c00b8e5f1e420dc406e8f1f05ee0be41768f111d420b8c44e40dd9e423c6c04f8f13063e21fa065c0430909032610a813f245a0212047c3e707d2023a051c0cb01f2396c0518f1d0c4e3c7c06e8f19042a09bc09f81110b3a16c479280c91e521a642e881370c460f9479185991e2e06b40fc919f0dbe305209bc01b02d63cac01492cd1e2103262d88f250b3a032c07c8e5b01463c7431380dd1e3208541378f15027e0324042873309021b7c37386f702d6467c3a781371e5607f41b5837105ba200c7904111819603e472d80a31e3a189c78f80dd1e32085448a80c90b9e1a6479440dd81aa16cc106834d0c31032e00b80dd01463c7413780cb1e3e04fc313801b002e0444794869908ae173c2b8859d0b623cac792816b00e2127c25487108223028c78e80cb067e396c78a813f0c4e032404286e50dee044209bc2a9066a068a088c13f002e115c4418eb10ac203841498e011e41032e00b80cb1cba3c6206ecf1901970a442d98de881930fa41f38f231e4a029e1c283c68147189c69a8d3301f6) (ReplayFast.packedGroup 6 0xb5616a8eba87af0d5c73443d18d3e2ca213ac27519990f3e1c2838f09350f363038b6c8107143404142ff80be446217dc0e71ab9083e093812b00c2248a0a3c03700720bec0a1814701be0f5c10742fb85f60bfc51943c9848630d2146c28d18850ed63568d90875f0494091847687370a3c1064395874e1394637438b8e5a320a0d0c4ef03421b521c4c5331ca10dfe2f18a3483df19f42a8856b120607bc6e843678cee0f2c2bc81f30b4d0d7e33a88b4869b183440943498d3a28d20fec5e3057207f45b442818bea0a0218fc0d30ab90c562f08cbc8623080c0e4430781ea2d02182c4f3092d0c0e257869085fb17a451a42f99a861a4a044c08907790bbe292857485c715e467e42e19a221a4216dc4e714350b0608d8482855f14742f28409075e10e2154c57d0bfa1692144c5ef16ee3752140cdab0c3d09d613a84e1131509d64ba84db12ed09be46d8e611319096e293849484a30264923423380c23562118c30d044105761828307051e0572112d027063e40ba110c35506ed06862318c79092a01841de803707160e1c1c284c9099e066449881430342015442542138fda1da467e420189be38e20ffc529031d07f60f181e70bc64b1a0fcc325157907de61e8325173d07c63e2855518a507060b18169032a143a001c43f000506f6483898f023625220dbce5302ef48846ea41738bde39f2063c4eb0f421d7c8ca8723079a031c0d2415b887a158c29d414982021c0a09fc43d1a7904f60c58059031104ee2f18cbc827304240b2413780b234fa088c059017900f608889bb007a24342778333178d00f62938989130626e428d8521007a135424f89a9133226d42308c610ece448201ec49f1372044428d852109aa26bc09b85c5135226644d883a1007904de66c8cf482232434088832918e504464868111026e0fec09c4111921a044409bc52706662ed2088c137022204e628d833317a104de290833317b1044626a8111083604dc31b8691100e05f41cd413782fa05dc2b687bb215d04463c687890e2a20043d387c10d2215b40b98637215d03762a48bcc81a318fc32390da8197130c75a40c98aae066c36940b78f921d4416d858e8147149c708408f874e1632045c355139d022601b8025024d021621291d0810706542ac40778056173a03ac19122c501c62f185e908a500f61fd8c4518c100be2318cce8053179c2cd401b872e0fc4578401989b634e200bc5291c89004e29480b7076a10e2008c6570c920c0a007c4271909001e0778138800b00942064003870234da000c00100323c7413980a28003000400c8f1d0d9a396c10a80051e31000600086cd000e3c9c78a80111e4a004c7888e5b002e3c6400186df03aa467c2ff8ce1093e167475b8d48800f004c78886cd087e10f400740039e2a005c78c80131e221b3472d8019000e3c7400080111e4a038c03f801b00063c8c8648bdb0b3a127c62590e71a91005e014800701aa39d43668e5b00323c74014800701c6035400b8c150dce1d3c0178f1b04421f94790402f805200040088f250b721682002c0191e3a00043668e5b000a3852014c00105ba00a478c80131e22001c3668e5b01f63c5453e8f1c80530b740088f2500263c4400380e30d9a396c0028f1701f63c7460a86df03aa04ec24f882a8023004c78886cd08861104007cf2d00523caa002c1b7000e03541048e0f0b6607047924001801e000478c80051cbe001c3668e5b228e3c5c10b8ec2800b000478c814900263c4400380e30d9a396c03491b50006010c4448f1705ba01d2000c011000e038c3668e5b00323c74017836b00021b9437386f70e9e3c54154833516a10006008800701c61b3472d807f00020012017c011001e00bc002c0191e3a00440098f11000e038c3668e5b00d21d648fb91b503e21b7c9268005093e02140fc83cb0ee100be0098f11000e038c3668e5b0132025c78d8f130c5e447200cc0fb000d004600386cd0032396a007c0071d86003c3668e5b0022085c10a80711e2e06dc78c4011800e038c3668e5b00d2004c7888f21002247dc64987590e3e00f478c82e1005d00f600786cd1cb600f40218f1700eb06dc00380d5040d00f63668e5b00d2001c07180112369006e3668e5b008a00f2008c00f1e42004c788800701aa026400080111e36006c78b81b900e200f436f919f00ea206c78c407585c207da038c00701aa1b3472d8215040e3c6201ec00701c61b3403f8e5a8037003c0098f111e421b3472d821700363c64170887c80373b2c007cf21000e3b0c01e80971e26003c16e80131e221b3472d801b002e3c541b88ead250d00f616e800701c61b3472d80690eb247dc38f8c93005f004c78880070d9a396c00d801701f63c5478e86e306e2044200cc2151d85004e00380fb026e1b3472d8f1d005e3c6410a80131e4a12e425f84c71e52006436f800701c6034406786cd1cb6006c69a8d33010a305403f808f1e2e00f41eb9118803304dc0098f2509723ca478e802f1e3209bc3668e5b042a001c07180710032023c37b859d0e6501c63668e5b1e3a00bc78c80c90e4600663d8813700263c942618f2b09723ca478e802f1e3209bc3668e5b093e001c07180691e2a158c6ab81a91e4e3c7c1b583711e420bcc74486ab0a7a13fc87a40139e3a00bc78c826f0d9a396c10a8137093e)) (q (ReplayFast.packedGroup 6 0x48c3e2499386560c8a3cccded0f311a1e34389928bb7072c1cb85da94331a741bf439589ca0e521e4c0e5079100b6351802c875b119c1d649f18d4227be134864104cd27a603491b4834319f40d049dd8b8630aa201c04108051df60778eaa8eb703b461146738ce61d6a191c323126d176e3be85db15e1268e4ad84db134514562068514937b0e8c1d08984932f139c4cb49bb89ce264a4dcc4e919ad14261cb85088a93034c2a449b5814a10724d8c9a113a60c9c4f749af866627724c7c33515dd046e08d847c909f0ccc4c789d48f4f213c1bc434186662862132c5e304ca128a19cc341067107c60f880d30f4d2636333898c916b22d44de8331137d26a619a8b1491ab2354682490b92160c9c1928ada92172be41988b5286d3242c5b9832715d90af606a80d306d20af225acaff069712d41a58ade876b11141da49a1866a26661948adc931f0cc46e1498d8cd219ac606498b9a9600aa2d4c5190b512626132826292ef2b4c015497187f62e5a4abc515193d24ce2f48a7291d723ac48c492b96c60c945fb491995e60c9c5bc491581ea3532486c63b06d124264e784490f751c5638a8909066a280a485c32506622c2a46dc1071d3d16a632a85470b5123066b788da86bb0d74460435b86b6184470347d187621f42484c3310e29241e5c18acc92072bbc1938b7491ff0cc41928b0c91df303c4c948eb86622f2a161c0df01a60b0a0fcc1f9154d239606a8bd291b7236c10442838506238607d82c28fa316041db87d091bb059c53448db8506098a132cd4d04c9230622580e090671a141ae88329177146435441e5807200940f245498a3e057c6e24235807208d228ac4650a3615240848514916f22dc19283311509145e75a8acd0a2d22de54b8327150522d61948335150922ae330869f08ca196a452c4ad03d51f46330878d0fa115762ae81950a292286046816690fb318c24b45b98cca21f222ac45509da0ef42dc489d927e136c4a0489b9342137c4d7488f87e211ba444c19b01c10b5616a8c2491070d4c070487f8a4221fa440c4ed0b7121fe276857490fb14c488248778a3e33aa24ec0b90a56062a0ffc49d017207fa386c5ef0e19142629585088ff31fe451c487388c2289a437c1c70471218e36985cc8447088c73e48618c1a2022107cc9b041d217e4ab8325127520f644987ba8847151c211846e9067153c35f449d8a52125c24e8467077a01740c7482f9642155489e47ad8ebe0bbc1bc854f06ae1eb2415c31306f5206e6ca885f0c29186632a86590c3120360998b40860f0c1c0704803866628fa269c4d311fd1fe652384db14751fbe3f78333066a2b823f7c9f3066227623c7c2ef0a9e1e3a35ac8a10d690bfe45082fe875f22841d741f1914207c23f2c8a11135043e450810e8fab228459647d1914238aa3e2c8a118cd1f0645088808f7722843e2445f9142117a3dac8a118f51ec64508df48f5f228475947ad91423a7215ec8a105791e9e45087ac8f4b22848f147a3914234ba3d0c8a118a91e7e4508bfa8f3722844724791914223ba3c7c8a123a50ad645082b481c32284070403b914200ea3c6c8a1214508ae2f4822a89a7046c49d41618a8e17ec748851282871544235890306b2374c33c81610d66050c69484d28f1717a4875475f8a321d7a3c4c8a10d02322a31cc639011d18de2f488aa8c6b0e9c64e87bd0fd615946dd861e872b0e9c1ca86350c6e36942c6478783a62cd23c1c23b191e0a2c35e450981722bc40c683f10a111dfe2788d788efb17a405c82668e1b1b6438686208eeb0e9c1fd87f91b7633723b9c52d1bc11dc61db8df709351da628d84f30ebd1d9e2a386ba8ebf151c2ba475d820e05123adc57d15811d462b2861f0e7f14b439f474789be32b23a1c52121d51d0614b8b188e77146c646473789fe0562399c5e714691cbe26d90fc8e5b085c769471b88ca1b1238ac9e906662bca2d0c28b0b411c46294849c8e1f1c9467e470383e631fa37dc3fb104107c60f887c515850ace0b882b2801b003402a46d5882a000a282c52109390be62828e050b3508fe34987ff22d20be411f85d6886f10dc5e941a78902069c03f46b98ae2113a35ac0a110651abe199833121e11ab623584cc8d0f242408d894c8caf061c0c7851f164101fe02080eb00fd193604c826d23ed191671b89808c5f03ac0728f408c4715e46e546199d4617020b4c93b128a138c49f411582d22f7408a80371a01182e277802e8c0f06548c1460184e62e248ae45f7803e30ea2e5c57d19f916fe53084e71491050601b8025025d045e32b86550282045a1c9d0f70726133a0d6c1af035a40a22ddc0e51afd16e62318cec8b6f039c0a745b3932a242c08d894e8b5b039c057427b858e09820aec65702b909de13d8277204d16a66f8850e8b43193432286530cb22c3a2c7c9f1064a0ccc514456b89d22d522a4c1c10a2914f63308e1c855319b4154453b89b2369a01ec529007913463378dbc898f19846ec44c5813233021ebc0df07ad12f621d9098860b148418241bf81f606fa068c52301a110ce2b78432896b08f45b344af81f624aa1d6c527075907ae8ce81ea895703945f444a385721aba242c4a1105d12060b78b2a88ef178c5b4446f8a36315a22ac4631945106e07a8d0284af06e412b44098bc62d0a201c0ff0fa9) (ReplayFast.packedGroup 6 0x27141cf89ca85c30cc44ec89e1073e276a0bfc5c3065e1a3c27383331482271452187f902f61c3c2df417b8f9a18440bd823b094505ee4e7807b889a20f200ec17b068218040bd801d14ba2ef200ec66b0c0205ec00e8bb114ae2e7c348839f0ffe1e543438482803b05ec00e833314060b2c335865f0d261ffc38a87950bce22ec535845d0fee15dc0148a45072e139c23d401d8cd60074199817b0e2a2f545d889c3173d0076335817b065e0dac53c8a711406274434984e5059620143fe83310e2a1c9488a807b14ea07cc2e58a73003a0b942f58a7f08b60cdc5618a6280f7280c5298a710b0200a4522839700f505ee300817b02fe0b842f9833316ae252c1998a9f0cbe179c45d8b5b08ba0fec2f887dd16bd17c62c080290be22d522f9ca1713da2834427865f0bce22ec508845d07f617cc3ee8a148be716040148a0b0be30e5c2738dda82ff05ec300817f05c3283c5ac417f82fe05ec1998b5d116a2d5c27286970ffe1d84381417f82f61a3c5068a1309ca1a5c45a86c30ffe179c14b8761133105ee0bd83330c0205fc33586930ffe1d8452587411b0905fe0bd866b0d261ffc199844f100a1c943ca865f02fe271c52883311cf6276c52785e70b0222ec0148a37149a0e5c4f5417f82f619ac1928331066605fc4eb419f866201ec3f7417f8d261ffc3b0874082f719ac34988050db20cbc1b5894b15420b840cf8b0f02f627f44ff861f1a2a139488285eb0ee6281a0bdc94b065e0dac335869315420b840cf8b0f0d26180419a868f110e2a8c2c0817b072e00a4570839f1acd05ee403873d0ffe1e543b0848302f605fc20e856d1755067e4a588070e7a201436c887910f626fc389833509ca187c312856d0be217cc0cf915c85c32a844a5866b0d26201436c87ff0f2a1d845538aeb13ea27cc1cf82e095d70cd4194868f21aa179c56e4aa79542252c3358693100a1b643ff87950ec20e5c55389f513e60b8627382e121fe345473b85eb13f2281c40489fa954f0e5c3498601066a1ffc3ca865f154e2b8c5c885e709ce22ec4ea4aa78d260cd43ff83290ec21d0456e4aa38d261ffc3b08bad0e822bba550c6010cd61a4c3ff8761174a26bc3a0c5e70e810d061a08b62941f0ccc5074a9f866a2b6a4f0c9af06660cc445d89e0952f24dc19488fa94130ccc1928a08951727b41948b5293cb26fc1948a9693c34a544f049d5974a4a545d442c191760b024e9cb6316ae2d7c4a58b1516b522d642787479b862b6a389c747154501ee34b88050e261ffc3b08a8b07de107403d83330afd1d063a0868f13311c0e2f3868f16c61b0c14b89988c03180419787030d1e22d459a49c38d1e179c86a83970d261ffc3b08ac11515266613480a51cc6107245ac47709460ae40998b8f0ee30c4c63e46018c021dc419289c28ee30ccc300474786662732300c7710e0608f4197836b0cbe0afc551887910f626fc54a86970cd6201c39e856d033e180455384a302762a842dc874715522a7c23186831631180634b88070e7a1b0c30082e08e071c0c3b88b0c8e071dc45758b3516720cbc45a89990d2e1ff488a85c306660de44ea89e5066e1c0a4ccc99913a52ce619889b0966b1dc422749f78db636723adc24b0eb51dc6290865f0d5e179c67888bb059a194432780550ee200a48a490c701e62f4c2028b8f004e09a24d7c9af13ed295e52b8bbc8d5f1abc4d84b2f975613a45c84aeb8fde13a457589e3066227f2575c33506662baa537d29514dd0b0694a82c11541272e4e59295139123963b588e50475265e4cb8982956f166c55ac5df0b9d2ace55a8ab3156e27ae2739294935327ac4d48a2c93d70c9c19489ea860719a41814b2d988e0fec62d41c98392196a13dc0a1013a033c06c827a839307243c64b2b81a615624d3c9a707f6261a362c6c517ba1332594c7bd0fd61d4258ec5e311e12bce1af82e3066e17ac5614a2597de2fac5798a2517e92c562be8b148a0f054c2834b198d3a071c3c14b158bda0fec2ea492d925a2582564c57d15920d7a587ccb31b6e39ea512c3fb144924b626f895c925324a44964b0d81f61142585c35902c52c260548c4695ff08dc43a86bc95f34a5465f4af397da2fc2576c4d5099609d2517ccbb19420fec65740dd81ba0382322c4d5145e1912079c0f304c52b965168c4901522c5245dc69f11750b1606f80d305890a06336828084c32c3c130499f892221921dfc037077d20de24a86a70b35195e32b83788f4f177c2c2859a8e5b1eec3d346458c8a38dc4cf42158e5a20dc763821520351cb6816872d20252b7e0739186921b0a4c48649ad81d606a24cfc9ad09ba267a0b0c51902c12b5e72c862495a7080c66d4acb850e1852564c3371b5233f2560c17d08392af61d18e7311851cfe6e3873f1c49084e109861e90971f143d7884a957336dc3494aab806e058a545c4e90ada4404852463989ea40da16cc63905b12a1630f856d0c4a2e24139918a8a1304642844a838596349253ec1331d99176e2bd8d470bb6362a539c57d0bfa33f252bc4e7173d1c3e6c9857d0bfa1c3c40245538bce154a478c8f10f4233a407046cb98723a1c60c82790d9528e652b8a5b079628e251fc57b167128ee3288a6893770d1c55c497f937625fa519cbe5128928a634785d0944f04cc046818e944314944bb4a1b824a))))) (q (q (q (ReplayFast.packedGroup 6 0xaec09e41c5803a030c08e868f003a00f40e285c321aa113c35386a10b02197c1bd837905d60d4c66890ad1cd644f428583d109f20bba0e2c37b023a197c00e803d0d1207142e1868f21f6160427e8b371862103c32b86891ad6017456283bb14620e1417685c0838b43ec292837b06f239ac1758c3122f2195c02e8a30823b007401e86890b86160432f86af0bce098c13480291b32123c5e9805d023a0ec471987af11564aac0bd8d071ba61d0c595417b8d122b142e090e1098e0fe402a925b0edd047666f88e4822f197c35488bb059a1b6a08ac2d3062101263448875054608e411b886f038a162461784bf0c3100f63478049007a03364c585ce807b1a3c01e80658b9e179c134840908361e9a01ec37b0d1e173c00e80c306f2007403285df022a012465e867f06de1a3c19b803d09f6091c46989a9019a280201ec35305e60bd419b85df197a197c34784631cde045c55b864f0b061aa401e8a010a5a438c6434117966e12344fb411590ea0de2032c0490bbe0dbc226833f0db629a2024c06500920074347844f0056030e1aa837880931a3c02484330b9d012634785cf0d1e019427e836504720dac30e867f0256162c12388f900023df47c68f93009206bc13680e9055a1d2c3a4872b242616bc0ed40658d1e019451085ce80cb1a3c55a817b0b36161459981d702f600742cd8585047204ac03280210186431c08e8649022e460c2a6811480cb05ec095868f0b9e166c2c185850cfe113419f8065112600ea0bdc2c10d1e28842ef8cdf02f62394131417b9b6621940bd8cdf089a024411c811c83af197c45d411d86d61a3c27c811c82f70074347808b005611345e984770d1e0074045802b0bbe197c1cb88d522361ffc3ca89e11361047612388f91f263a2c7be8f8d01da085c0eb832503d901ee24486a880b736742e7401d803a197c347811d00b614a42a0898b02f6179c87581f90ea624ac03d832517f202d62538d1480f702d403d41f98bce1c9c294865f1b0e1aa40da8091037b0c4c0b340b58ad62d7202dc11d003a1a3c2a081bd03f205ec02d8553125602d44e98325144a2fca05ac69d0bce197c34089dd19be2f0c3b580b50775016e08e81bd0d1e016c08e81bd03f21d4c495801d0a820dac0b68697100a201c36c873d00f60c944538bf111522a120fcc1bd003a150432f868f0bbe0d94346817b042a128a0dec01d0a8206f40bd817f8bce0d020bdc90b023b007432f868f023a0f5c17085e702f614a44c590eb057e07e20bdc17b0a820b8408e85e70cd61a3c241861d21aa1a4c3ff87950ec218741cb868f15660c940bf8a9a857f19ac34988050db20afa241c1f908670d94204429591de107414a42bf88660c944a58aa9057e26ea219cabb1a2a2afa1ebc1bd003a0b842f3854106831c9c229417b82f60b8608e88b6836b14a40148a1b03690b0634785ce852b2be4661417b8aa6007208ec68f023a05ec2a0411d803a1a3c4c5801d0d1e0d9408e8a210a82128c2a9821580560f5c11d411d8cbe00742ef868d0b86047410a82cb06620c9447f8b071a4a2c1210ac11d06624a320dec01d033f1a3c510417f8bce435466f8397136a1daa08ec11d0a821a3c0bdcc0b1055047600e868f131615041b284090d1e007451088870b861a3c00e8a210bbe197c08e868d0cd61a443ff8805100e1e54392873d02f6166c2bb864902fe240c67e85eb1c961aea0bfcbb917562e641cf829482f719ac34888070e7a1ff488a88050e4a1ffc3ca8761023a252c1cb89d5052a240c2b2852d1cee2b245b7411d929632dc40288d512061c94539407b911a2d943488d411a29007600e860100f60d94197817b08ee123c08e85c3065e05fc4e4411d866604720bfc2b902fd05ee300807b135d047600e860100f60d941978a9d023a26ba03dc17b0c0201ec00e85c306ca082c197868f033e0ae423b848f06661dc44e0419f82f601ec427417b80f6007454a860106ca0cbc3a3811d88ee123c0cf407b8cd60cbc300801d06ca047403d817b0d221ffc3b089b108ee0294247819f1536301c54c419f8572170c0bfc20b0d1e1dc20bdc68f110d01ee300811d003a0d9403d89f5137e170c4ff81f30cd60cbc4a5817b0d221ffc40287950e4a172c15489f30bd6281c1cf90ff0f9a27e203dc601023a19ac00e83650bbe0cbc32f817b0d221ffc3ca807b15362a641cf82c080f70cbc00e811d0c020d940bd866b0d221ffc3ca88050e4a1d844a585c30bbe197c0bf819f00f635f423b90eb089a10cc396407b8b9617ac3e6807b15c62b847278ae6833f2eb45cd839f037a120a03dc5df0b9617ac3e6819f072e166c324807b0d79067e87e8d71174d05fe197801d023a18041b2817b0b86082c347817f057211dc247877082ff19ac34888050e4a252c347867f02fe29cc4c7417f976a2bdc5f080a903e60c4c7a3417b9296170c27384db15322e6c5ca81f302f62e8c1738db705510476300817f0cd600742e1836504160cbc1b582e10d221ffc40387610f2a1cf4199819f138e27344e2839f090615b420e8331023a15fa0cfc36b042a0cc419989d913c6276c1cf819e842b0ae423b813318fa437410a42e189ce1394401417f803a18041b2817f065e180400e866b0d221ffc19987950b860d9410585df0cbe1a3c45d82e1057211dc0998771138e) (q (ReplayFast.packedGroup 6 0x14ac347831309fa388c426420591aa20b447541f98d1e1ea20f6cd870892076e3c4872c838f071c22380dc82e73a0c4a5411582e60ac408a41d980722b520ebc58b0ba1037606e81c78b1628a20b9cd870f5904f6407835081bb1a3c2c583c103c60072048c32f02e6071c293866101221abc2f490eb01ba04f20e3c1c7112228240eb88ce838f22440e388c503af19ac652885e8123224435782e7100a05cc2f4870d0b1e024435741cd85ce201436c8d151621072617387ff0f920cc44a5857b1b16246433285ef047d071e5048a8a82e707240e38172839303340e3c1c70666071c19481c50396072485c857b129507263358b52838f07140e581c9141219ac0e341c993da19ac0e281cb038f1a4c3ff87c9008616420e2c01d065d06fe0ae8a96835b24a41988e408113125c43e80890929067e13f83b482f70ae413241159b0e1e3a079c66f0711022e28d820f193d01ee555840c80cf0a1c470401d81e6022c00e881306aa18a41bc401d811605ec34780670bc60ae46be87270f760072033c08b00f617ac3068067033e263448588b70d260454402894b12061c942e5419f90ba1a3c18981f080f7022c007817b00f60d64449868f056a20aa0bfc6a50d7501ee449868f003a1b4c35e8ac30d82198c296817f06d222dc08a894b0af62b1c56e8adb15c62b9c57482cf00f505fe2a482b482f703cc357868f001e022c0bd8afb08ed05ee6be844d0f76218a08ac1d31b6223fa06ec333064a28b2045c08b01e5030e6c380dc8117030c08a808a80cb1f240324173864a0ccc50f40c38186057619988d68187030c4a8413d940e0ca45be41179356137c4ce40c3818603ce0078a288187022c06180f3022b128c15c809106f20a2c1a98b1c81e70b9c3fe90a9100a1b643ff91690f92199411e80f3022a252c6c5813d02ba2a6c45189f517562ec40e6832902e62edc29a811682bb1f244a58e8d1a2a2e7a09ec2e70ffe45a43e484a30276087460c813d17562ea459785b8827b3a344b84117854e1a6a08ac0f3019a23141ca88d281e70b9c40286d901e6252c68a858e81e7178c15c84a308ee123c0798a6925560fe41ee83e104222792079c0cd118a0b6c44240cd93ea0ca45b540c3801e251a048c68f0781022e46a806701160cc4581833105ce1ffc3e48091150e3a34547409186620b9c3ff87c9064a074c2c883a11601022e033891f116e0b9c3ff80778f9236344a54067801e0da2032c3a705b1010e1d0885e807b281c0548bb480531a3c464401d86260dd2008c20d051e0dd2007c68f003a003c00880910b0200a42e1827b007a2ac41d887af0d12160418b8b3702ce2b4c3e8403d8022160404880290bce170c007801d19be1a244f7805d027a0eec0798263070a02c416385bd040a1702008c2c1003a01dc342869d01160194007865f0d1e177c1ad809106fe0d9446080430b360c5c01e8011032e23c2021c69d06fe306c34e837f06ca08f42ef868505ba162c46084fd166e0c5c7788567203e40dc0218783035a413c0ec80670de1024600784b481170b040cf806480ef0194347807680f70fec439403d862e00f2032c00f065d00f632a864f02b9003e00e868f001e135401e869d06aa01ec0458c1b049e38dc294864518f2048c032408b86f22884605407b803a00f4409800f09aa1a3c04580cd1836030c5658581022a0adc0148bd3012201ea08ac813159616046e986850d3a35cc1618aff009204542ac87d108c620da061c01d018600f2066c01d007a0d5445e86ae8117007401e869d001e197c347808b0d5e179c6788274807b00f4066868f0056302a066c03d0d5e0adc34782b90bce43545e9801d038a003c01e86af05720a5c4bf8991176e265a032c3b70762212a024c957193e248c1c38514807b1a3c01e8049005605fc294800f09aa00743478065049e38dc322868b18f20edc1d881230f5e1f1442588ab0d420b3458d4065822e0332024c03d003a1a3c35785e704c609a403280a1091e16042e1868913ba2ac41d88bd30f5e4aac45591d102f500f601e800f1322265c219882d12fd00f6007868f0d5e306c26a837905de0cdc2968d2d132d003e00e8049001e00f4409865f037e1a742928c10838b179c86a82b7012201ec2e7418f8a5204940c7400f807a012400785290cbe0d3c0e285e70d52154c166805506e6059a08ec325005b0cc4490400f8d1e0124015803d052e197c0e285e721aa0e5c66f90fb001e1dac052868d005a252c08e8325189e31746328c491c9a310208ecb61176a2f645e88e4d174500b688d87ff0ec21e5408e8294801f179c32f85251d3222ec016800f00aa45e473541c58d1e0124015803d052e23ac46a811d9d0a252a024c03d003a01242c086af056e00a45e98091023a01ee2f382670142160401486890cbe2ac41d887af0ed64aac45582cd095a01ec0e3411d8d5e179c0248581005200f415b8bd304ce0ac466f823a809300f434786af0572173a01ec03d0b8604740bf8048827b1a2466f83bb070a4aac64785c080930dec08e801d007a07142e1868f0cbe224c0e490d50d42012429486890b02197c1bc82eb06a60bc409e41c9966e0edc1d886890b02197c3d788ab190a1b6c3e880490229045e29486890b02197c1bd8d8706f20bac1a982f110ea22ac43480f1022e1a8409ec1c919a2) (ReplayFast.packedGroup 6 0x43a424f8167105212e425890391f7a11144f486c718fa03f40dd81d682cf2f6c24f838521d2432407d902b04e603e476680f51e8e00fc04a8ff11bba377c0b38aad1f7a063421f9035083e430c04c84ff0a8a3f9422788670b8637e47c0418d893e0e1407180cf13d21b1c63e80fd04ce075a0b3c0f91d9a3fc481b849f01f640ac139806901ea3d1c04a80e301a640e42b1844510da3a040b6817109fe1b147f2401b8af6006a06fc65f1c25034602a88a5151a059a005c65f0172002c24e8d8f038e30cc06f823b046d00d62e4802a801700d42cc891d15e2077414a852b0cbe1e2c05c8d09093a04240cb82af071a44f403a8b2101be034c0ca88bd0c2e115c0fd80d106ee194c005841104220c2a01ac2950a5602e40da85e70cbe1aa432886470c9e194c4f88c33041600d4618818c852b033c6c38d7d08ad0a4622e8d64851f0f64354428b98d60c945ef42838cde17bc70d427d883e430c0e1844f115a0ee45e48dff19cd0946075886c845314b421e88be8423149417882f7061a0de4513863301f60a0c66285d1047a32642a983db00aa4bac320918123a2070c698841507fa0d1402585b680b7016c2e6420b8cbe166c350865a840f16641dc41eb89a625d20d8c5470a46190c31f85110ece1afc0c982930f61067e22e8e390ffe1e54190847d0a1243f20bdc5330f96134204cc50d081502163778331108901b61c08417027e0914056403989ae2512013c099121d002e012803300721a7400590c7004e18740cf83e100da021402a8405095a0d848a4892501360fe41b583f7113233240d881d90fb208f40bd879b0822324421e91b082f708f41fb86a3082608b42cc85c90e8a0ff44bb82a10daa05ea042c3e10d3e193c323869d07e243d430180850c66189c0f584130b820c742cf83790671067e30e869f0d3a4aac1058d2b0dba081c1fb859d063a01541fc80df052202641f891d1246a104c301844700de156c0cf8410804f00948638167004a431c34f869d006e00e4013890d191e18ec562831d00aa0fdc89f8c5106760a1c1fc8d31068a0acc1ed40278422217c01290c70d3e193c32380370072094425680270451094601290c704220f84209827d00da217c01c83f9051601542028925087e0fdc6648c910362174c3ec823d04a10a2e34f864f0c8e009401b803907e208a687a845f0c0617041fe83e30f6e103a108c025218e1a7c01b803925561b74695820707ee0fe41148055052248d41f8845f23a2104c30183fd082a01bc2218d311d1e0d12101c6a30d3e17246578977148e02cc3278125102107f632f869d1c25079e29481a083bf33e4108862083730d1c1af41ad972a0c9461b419783be077401d403d807a2bda096c913064a2442092c5df123a2cdc2cd411780de026c21d91f6802f0cb44aa401381221a2400985e3002e14a433081170d2e1ffc3e48123072e300c24d41239baa252a08bca190bc614a433084d5183e1c4463c8651072e3a6444d8ca9022d004e009858b03c6007425a40b1832e1d7200bc0b109161984048868f0b16004c00b83171142320200bc123024a19840dc860f002d02c600980910a52162c34780b1092a1944096801d06fe078a096c529092a119c2318651024a198418b81ad040617643da40b1812204b4347858b002602c40dcc125003a35ec0f181d903ce06e41d785e30406170474b90e108aa1142096c6610122049409184870026162c347860f002e02c618b85290cc202346044017803a35ec0f1812d03b207f461680b11105004e18a80130d1e16742c580170bc228d200bcc6908964344223841502da189c319841307f20a2c1f88e3f10e2437c91a8603002e0ff41a2837d0886127c0258baf07a90a2e02a800d114a02e40f186da8027119c23186590ca2178429486611d46437c009828b0f1a11a42458d0911250a2e33080910c4e162213dc3a10c3e1d8c2c8424f8cbe093a133c4c1097606ea12fcc2704be433a074c0e90c9909960ea9195095211046f7885884c7108474a426180420efa127c5e52161091e1cd8b81221d06b632581ac847f40cc2209038847319a46864237943a36d210ac6130825083e2be85d4841b1a7c28e8636840b197410241b5876606d2102c69d1b1d07e6276888108c643246df41ed979e281457a8bb316f6252c5f1850683af018c01d41d18a6607362b28cf316e107262fa9106838f14ac2f288c6827b04f4130401b8512006c2ea41bd89e6447a0d6c6550cb20b520bbc5ef02ee1ac20c7c3a10716188a0c5c45b09b237ca06ec0dd19ed05ce2ff8bdb0871037672b86728167054c61f40918a82008e048868f0b16037401180b30ba202e415c84771b6a06e40c781e6816702cc01180dd01221a3c0b9818b0f860af429e90d10379062e0928e7e82e702cc102894a8167008c06e8091069202cc21a81ed0846153c43440b383f2024401180dd06ae0d640b9885f137220f43cf869701661ffc1139169024620bc359880907e217ac743894a82e706b40b98029916e074c0e8891e8047024406e80290a5617a405c8d090316042401140298d1e20ac01481f901f620f2096c1d905fd008e1a8812d004627ba014c09101ba00a434781d7017214ac0c582b9117a304c6da4029838e252c014820d11aa23ac0e481cd1376242a106c1c7005203742f08091038e))) (q (ReplayFast.packedGroup 6 0x1bfa09cc36b206a012c6ee8ddf080213fc09c8193205e0dc4815863105890516072803f00da3f9404f841700d200ec6ee8ddf0e461c8438f922d2452355c094c5bb0b5a09ac14c80e1035640aa036c17100d9044604680f9009617fc276812a817700ec07c8ddd1bbe01c454840b1807603e40258ddd1bbe02ec5498110811b0234818804b08363d1c248806101f215c481c8ff10ae6267c4748129083e3f9464d903502e21404482408d81f23fc42b890390076014c76680eb047e40cc037856107ca011404086df0dca48b48ca82650dee238c7de89ad093e041c5c28145016220fc419902f23ee0d0c4c1404b837640c40258f471fe203e4292816d0ac200ec6ee8ddf011a3b3402280eb034a1c8c916808107d222cc81b8453086a2a420ddc04b1e8e3fc402c816d01f200ec218820b01c640cc2b08ddd1bbe03ac0d287230dee48b40dd9011189a036c1f3902b206e075e4058a9083771f7c2188ddd1bbe096412a825f2056409c11f84c480973fc40eb8ecd009640c403080f91bba377c0dd903709222a442178597077106ee072816d0ac200ec103820b20660f9c25581bb0dc9082e2928bdb1b5a1f8c4bb8452840f00fc0728ddd1bbe105421780ad219e1bbc81c86f7164d07ee861903483af012c818803b03ad059e81d82732055012e02580e71fe1012e07c804b02da15847f881a510b61c8491480ad082a21240b3902a83d30bec7f841bb8dee06920c6c5610dee06947f84185895603944d94183893e06ea0b5c26b01c103e67f880f9031a04aa07cc08d1d9a03ac07c818502d503e60c180f920620234766804502da07a401d8f471b06081c05686ed245a12ac44f81fb0b8e1144670852b0871060e6ee8ddf030622cc0fd42078076105420b87b916461f9481a41e983d2063427e41fb8076115a0f4d037031a306c6ba9037031a09ba0d6c41508a103e607c818d186103e60f4818d021a041c08490fb1f7a3f9407c849f1852324c39181ad206e133c33e88871fe210c47a3817101ce1f9a0d6c0f9031a098427e8ddd1bbe19f42c98b8681f306340838fbd03d240cc03080f909ee40da07cc03b094a06b41f380f883d301840c68ddd1bbe1f6c0f48e05021643242c08ad9170e19ec473863883d3063403087db070a0eec2f28ddd1bbe42fa0f2c49f21c1075e03090d083771284252903911b63ef20dac0531d9906360c6803b08a1065e1f3815509550636293816b807637746ef8e2c82cf08f4121824b204e1ddc80840f9a1a23b32074c0e91d9903d60998f4681d300ec19f40e3966e3b3206acacd1f7902be6ee8ddf0d51024e0bc896f16d9017e59b90308077038c6ee8ddf01f603d407c902b1e8e3fc47668095007e01a401d903b00be036c04085bb2022029c6028627012640cc44f818d0b32095c91485d1204e09f4136903508764aca049c03b2076189c06a80ae80bf00ec81d80f91d9a3fc407a8f4701f640ac07180d50dbe1b84916922902ce029c81b805f1f0205ac0498627015f16c430a40939d9a01a401f8095113e08fc24880610efa03a48179027015e404440c8093082a05b40b890fb1aa63f92057c2070b32105423f823d015d05ae76680a7206e00fc2b8816b113e0184313844f082a20640579011047a090c2cc847f204d05ae053816b206d029e1f483e72062029c819416781f640ac07a8f4701f23b3401d903b0dc248a40b386e50dee3fc420a8627089e15840be885282cf1dec40c823d04864044146902680bf1b84914824d108900ee07c8ecd01ea3d1c01f80e302ce00ec44f8081007640cc22180fb205609cc07c8ecd00d203d47a3809501c6456201dc1b5206e00ec81c857102ce40c407d902b04e603e4766806901ea3d1c01f8ff101a612cc68790e1075617fc18f859d06fa13fc81a86ab087e105c7cd84011fca1e1415081d70dfa1bcc2dd8609053e2d3201dc0fb205609cc07c8ecd00d203d47a3803f012a3fc4071844525661d64914871f13d200ec7c08179108a0a740d1403b9fe203d47a3809501f23b3422280e301f640ac13981b5206e059c818806910ae48b40f2889f032e033c6ee8ddf00be07a47de820b093e12c425b86c7037603f401d838d03f5082e87085ff03f740d45a3823d0fb107a60698a8883cb12ac76641b582ce40c407d902b04e603e4766806901ea3d1c01f80951fe2038c1f482d10dbe06d47049038836b038c07d80f901ea3d1c7f8816720623b3401f83e905a206d43709229205603540eb8fe502e20f240559027047a310a0ebc6df01f640ac13980f91d9a01a407a8f47012a038c0eb875883bb143403a41d781f603e407a8f471fe2059c81881b50dc248a406980d5019e37746ef8443087e40cc81a838d1bfa143420a87b10fea2cac67090e91f0212ec2d58b8705fd06d63709229245a40ac7668069202207a440c80931f02105c0b68171206a3f9408488570eae111481c416781f640ac13980f91d9a01a407a8f47007e02547f880e302ce40cc22181b5206e0f9c0e3d15905a106d60b39033088603ec815827301f23b3403480f51e8e02547f880e3256648a40cb818d80c600fc2cc818d03ca08f40578845082a3e042488206832f0254766803f18fa27a20c6c3bd046610543fa8f8082cf03ec815827301f23b3407a8f47007e02547f880e3019e37746ef838517b6) (q (ReplayFast.packedGroup 6 0x40ec5ed8aad04f2127c65a8fbc802b03ac01f8f81008240e40cd803b0f46409c16886e1245200547a3817901560f2411e902b050a211a00ac6e106c61b7c917803f1f0201040cd803b0f46409c0029035013a1f7c20d879b111208f40b6903b112a09ac116822f002a0c22025c85f2072001481a804b206610ec037809b007e3e0401d857108a2115c20a8097113e18cc313902b207603bc13980632565025e81c85710076114422b842d1bba377c459409381ce03ac53e8f4680c748a43fa80f4809700ec01f804a80a715742ab404b896615c4228845721c2343c064851d079e001e2e384f4800b018c0038f471fe200fc7c08179009640c4026800500a610543668ecd113e0612031cff1000e3d1c01f8f8101ce001401d85ff093e12e407c8fbd0e12024c9148561012e1142003c00700c5020e24781b301e1018e7f880050076377406d805280af0d3c815404b817e001601f80571e8e018c0288005009640c421381108097012c0b68005071a020c7f2803f1f02040402b8f47206e21ac380808702b213fc733404b80ae3d1c03180510076012a002c0571e8e018c028803b000a012e21280bc800b001481c90372066018c01f8f8101063f94080816d00960432031c00520720fc4766806301d63fc2002c00500ae3d1c003c42b085202ba002c0051c6240c402b8f47007602f40b68ff1007e3e0481b80831fca04044358705000e066405d408380ae3d1c01d8425010605b400280bc8107015c7a380832072109481b8ff1081a158c01f8f8106fa0e1c1c69031206611e41f184a1018d020e212850d032a026401b913c80af40dc01f8f81008e3fc4073817900ae40e40728fe50a1a430c818847903ba3ef407f86d707d6158420a81f501061a0c1c940e59fe2015c81c803f1f0205e481b810101760664003870510d6041c81887212186468439b40078e46001a058c6272075015e1f880e5007e3e0402390370076377407381790ac6232c0d2841500ae1c8c81891f3090a02c481940e59d9a039403140b1871a43dc058845281b743dc1c68d310163114483688ba80c740d401d806308a237746ef826280c73b3401d80b100c6070a058c561206e00fc7c0804120620fa423c80810dbe1b948ca86f9090a02c427540ad82aa0202031cecd00c6404401d861d0c66111c313902b18fa40ec076827301b61b9c3a7920705563d1c11e8d6a80c700ec6ee8ddf0b32018c316811f0d51018e2cc8063007e02b41dc85f7115a1e3418285d0815b00fc7c0841508623d1c05681791fe102b6072803f1f020104056818d0ddd047e21684510a420ee2088c38704ba43da064cd0f0192156207cc03f1f02127c25c8b6d1f7903560948ff0817f02fc20f80531fe102fe67085ff007e00ec20f81c308a2170c6cb83b8810b089c5ee4061807e3e0407f8179008e2db438490e706c6021408f4053a06600ec6ee8ddf00a603547668b2508a6114481c80611e8e014405f81b3091d03560299033007e3e0403c80eb01f21b7c37286f7022205b40bc8f47163e106c286889f2072099406a41298ac2069207cc0eb007e3e040208079007601fc040889f08a60e1c0a8863318f9014e819803f1f023f94080816f00a63b3402080eb02521c8c390922d234202040ac80f9113d04a681980531d9a03ac01f8f811fca05bc088c03b25a60692029cfe5007e00ec5928451207215cc0298f4700a2062405e4107807e3e040b78101206e041c4358ecd021b015c8184097807e3e0420a84250fea3d1a003c03b0fca00fc7c0871705be001c81587a5050a0892003c03f1f02040438b815909fe00ec3f2810b2076001c87a9032800f025c0378443000d042e1438293205602348174057870e015c1cc4107807e3e0405d80eb164e052481c9031155a430c81984ff07ce2cf205dc03f1f0204047de80bb1d9a03ac20181490e2e40c40ac80f989fe430a05dc03f1f7a3e040808b37206221ac38081d5192a30a4058d033093e17fa046c0ef0a7d01862b08ff1012a1104037803f1f0200ec073817910da069413587230fca324c0c88fbd09522db2029c03f1f02011c04a844100de158408081751fe2039c17d885b10da1c8411e826b2342056416f84ff043e102c11a9026809712143b6886a807f00fc029804b01f2018481990e1110204aa01fc0612066014c01f804b01f20e3c676814080db0114168406180a600fc81b903107c6217a029c0f900c21464029903300da07ea029c0610926012c0298e0480db00ec0da804b0076018421b8f47007e40dc07c8197094215bc81c4061807e40dc025806d2066106c7a38061206a2cdc7668183032d01860369033007e40dc59b8ecd07ce00fc59b8ecd0096106c7a3806d2066018481b84ab0dbe1b940ea86f70df2023423a812f020e04247de8fe5094a30a2046c03f206e012c07c8561180213ac7de84a1020e40e43ab81e91fc901b6029803f009603e45ed8dad1c0a122c0368447199e1742036c0610076377c3f18d9d08a5014e1c2810d021637746ef90e4807f012c07c8ddd1bbe0234058803f2062018424883851c0a1f6c3eb810b0a4617940b990e30b022b6201fc0bb007603e40298ecd01623d1c01f80e5012a01a42b08ddd1bbe15cc2b88ff12072044481a843d0702105c0368fe5013e05144d681390f020a8491686f30252) (ReplayFast.packedGroup 6 0x3e0401d873b0e36059409a802101fa02f40134041813e011c00a804b007e3e040049031009a001481a8003087a026c01d8ecd00d203ac4f4804123ee227c64980f908a218cc8708af10fb231f2023c009000a00ec22885e10a5604cc21c40158096001481a80092062000c21e809b007e3e0401d8ddd1bbe40dc00a8ecd00ba3f9404f805f09fe011c0c880e100c22c8c364888b0109018681b80092062001481a803f1f02000c02e8fe5013610f402580151d9a011c02f84ff101a2f7202fd037007e3e04002903500060024818805d1fca026c21e804b002a3b341c0803b1bba377c023806102b61ecc8f3805e80c3064429680051bba377c24f84a1029640cc87083df071e345c483846c80bf100420a841708a2114c0418f4680bb04040b7850110d6015e1f68480809703a403c8057093e00246ee8ddf0096227c1ef85b10b6a40ec751827f04f240bc2d090268097002403c806100ae127c062803f1f0240c402680030076020437286f7009640cc870838f00ba035459d816d03d5017622883ad09ed012e01f8f81009a031404086df04d6001481a843d115e09942ce8fbd00be40ac568903b0bf2012c0fb4057818a00fc7c0800920620134002903500ba3ef402b8ecd00c201b4819889f015901b6135803b097243841ef803313be40bc2d8827f207501867669031000600fc7c090370ac611e41f4897b0a0a25d202bc05d1f7a015c02fc03b04e209b4139902f204e40ec05088de80bb00fc7c08b6d00ba3b3403080f480bb439c3728c930e460314135803f1f0200ec03f804b08ae158403681a8809718cc31381668013000c01f8f810012012c7de805d16da324c87387230dca01d413580c503460dac59b8ecd00be01fa03ac00300963ef402e803f1f0203fc0029035087a026c69086c701d640ac07b8ecc80bb127c254805c8097002459b8ecd010e3f9404f8191011a40dc02584ff00e902360348005206a000c21e809b0076158c0b582508097012c59b8ecd010e3f9407580690012001481a8003087a026c4f3903301320f2c0468251256649ec2b0853323ce1bf425e8415089e187431386092075026659b80871fca0234002903507062cdc76680eb00d20024001843d0136094408b92b30dfe15848f991e70e0e0f5425e84070a8610542fe80b1089d02360c8809f007605aa043cecd01d600fc7c080690012001481a8003087a026c28081a709021c64043819d0e3e09ac0d1806d86d6017e14d8a1d205501765ed9032809701747f2809f009606440718041800a40d4001803f1f0200ec034804101d6020436f816b1aad012e001803f1f023ef459b8ecd008203ac04086df03aa0994025405d8006001481a803f1f02140459e80e280972db4819849f17b5002601f8f8102da05e420d8f468007001481a803f1f0240e40258003087610fc819903b00120174766804105a21b7c0ea805f20622ab41c28fbd03ca2db202fd0390096001481a8003087640cc21f903b001240dc01f8f8100ba3b3402082d10dca1bdc37086f50dbe48bc01d847907020ea420a841707ea0fcc7a38b3d013a3f940ca86b501c2043c813810b205605b46898d4d2021017681c804b000a40d4001843b206610fc81d8b372062011c261814c808f00fc7c0903708f2001481a8fbd01fe0262013c0971e8d002681b803b014e3b346e683c68007002481d804b206e000c0538ecd00be002481d804b206e000c0538ecd20720f8c8198133029a3d1c24f84c300c23ef2001c0092076000c817804b206e40e40029035013600fc7c0803b004e3b3402080eb05a202ac37086e504e209dc91486f720561ad402381951e8e3f94129816f02921f7c8184027801240ec001902f007637746ef802700da01741388277205606ac35a406d809640e4037903300d63ef42619037007e3e0455690e12062126423c88cc80bb002481d8003205e001481a809b00764acc3ac92290e3e011c8c98f46808f00fc7c08179108a02340d1823d20560dac2574009800640bc0029035013600fc7c0827f001240c402e8f47008e039c03680e3015701a40e3406d807e3e0402e8f4702f2039c0049031000640bc13f804b206e40e40029035013601b4766806907ce47dc8198403155a3ef2036c00900bd01760049031009640dc0368a7d00ba00ec1f39033083610c4105845080db000c817827f000a40d404d803f1f0204cc7668069008203ac0e34009800640bc13f804b206e001481a809b007e3e0423c80151d9a01b4004809981ea025e20b83ea80db001481a809b009640dc001902f04fe0054766803f1f0204cc7a380e7082e018e68c92b2804f039c07a401580d20fa4075915900d9000e02590372072001481a803f1f0200ec0cd87a3204e0054818804d08f20e040018ecd00d20fa4075806d0dc248b437a83a9082e3d1c04e879b004e40ea001c03f1f02012c81b8015206211e481c8005206a00ec001903b06361e6c7a3809f082e0fac0808fe4800700fc7c080152062013481c819b00761e8c8138005206a09e40018791013e02747f2818717fa3d1c40e84171f35000e0029035204e174c818803f1f0200ec6ee8ddf2056247480881af1a2621443a28f470542000c20a84510106114a00ac0e32072066c01d87a3204e012c81b8005206a026c01f8f8101d600541f380a72066)))) (q (q (ReplayFast.packedGroup 6 0x3445488ce101a2007c180803c803f050458b801f17ba051c5fe8503180a23da00fc31305d64b02006c0210b921b3400084470ac200342ba8dcf0c4e18cc292801f001e166448a80451e063c1477c8e6d0066105c2738984808b18bc02a900d2122424c847906121023d6c222827307d2011404a80aa80ab00cc57e80550a062bb41f48bdd134a31d47cc4055813618bc03490831eba42548079097008a105c114827313d2053c14e8ade803f26544c08987003e246c1cf8f0320c2085c84085992041003636683ff001900862e48633004200f6189837b0a81008601e86cd0bbe237401085df00aa28ec59d40558002373c2e486cd088e177c32f83171ba600ac09b80d119e100f601085df0b36193c5344021800214842e1887f07be172436684470b32003c010828a806725e44be83fb12e500c61998bce805329ec53683fb14a9007e4d389b6801b177c1e240018002111c8e8819b00aa0182000c063003e0034223852d0bbe17242a58029089a00ac0608031001e1de440a85990b2a220417c8927000200f41928ae48063189c223852d001a172400f80290a9600ac0f6860723a211340608031198e33bc6388a7b169602a40a98f3a80630c945158b2d16262c247af4029889a17242a687a11442111c2ef865f0ade017a00fc0310a96007c06790d1001a197c2e18029082600ca018c65f01ae157c34e85df219d003600680d70062018e2af869d00c100ce2b788b28063003406b80cf003e00c422385df0cbe17242a5802b0066170c2b7806300be078400740338b86033c00f90d101b200cc01885df0cbe08243ce90ce80c723b447a85fd11e50036006865f0bbe433c22391d10f220152030c5df0cbe433a006c5eb088e15bc8e8844d1b3a177c2e4865f0d3a193c0068055005604940cd88a50cfe017e14787a31311017687190c90722166a014c0d90c3500160148004803717bc00d40598c96030a026c3130099015e1cf8ac10ad9014e6a3894a80a3000c4a64013874a0e741cb8527000625444a2857b106201444588e2900b2253c32282e711721ffc8b4805300ae0fc46c08949002623ec0938335065203f436540579aee16e44a1405380b204240c0812680a304cc293800317261094028865100a61042028c6611115012e4a58947000625442fe866d00a2012c4a788151042329429683f108de24fa025c69f009501464a3894b000625442fe89430c4e000c4a884470896251419f85310522104c40a893f0146253a025ce110023149c28e8523127e250c1488944800720d4001862706b60d747034003809601444a78091128e170c2a08949126a244418981f30022000a028c935106a171c4a48911048e07cc001830f0c4e443c22587ba809718a4025893500a2171c88789491222091c0f9800306e60c3a028c04b126a253c04889470b8624443fd8313129201360f98002809718a44098540808f24ec023893f0b8a251c026804b1281013649d845b09b2013449e8dfb1295013632e85230f1600a455e404b927e20d4025877f1212146449e894b0b8a250c3ba8946809724ec023c945008e17144a34047927e19e439f80418b8e253201fc91f00770c9c49b4009801224da013c2a5122100862ef865f1b3a22ec642820307fe10141e58538802b199c55c85a480130cf4855400786aa22f2002c92f128e073c48b40039fe2005400490310006001481a803f1f020084003803b1e8e105c3fa80410dda48a42978c93004e2db48198fbd01f2064446c403b801200ec819804d0266227a01dc0150096001481a8003087a026c01d8ddd1bbe014425c80f91f7a439c035804703390136025803f1f020024818804d000a40d40498117245a017a003c007002a012c0029035001240c41c0803f1f020134001843d00ae3d1c02e90330126045c013922d23ce10041cf805f810203a202ec005206a10f401f8f81007637746ef8051093e12e407c8fbd0e120f348f38561035a100202bc381082e1fd4122840080a3438401280510fe201442288e990179014621a80711961009e0258005206a000c21e809b00de024c9594021800e001481a800920620e04001803f1f023f9428084810e3a0a8409f8417073e3d1c59e8a7c800f00fc7c08009206201340018005206a001c7f2810102de140402b8120800f00540049031000a40d401f8f811bba377c003856100823d1c01080eb01de3b34815805103ad008601f8f81000a40d40049031000e15840208f4700423ef409980268083105c4124027802a15cc2b0804b007e3e040049031009a001481a8003087a14b404d8ecd00d209448fb816d245a2f740408aaf0a1e227c23890e08043005400385730ac2012c01f8f81001240c40268005206a000c21e809b01fe1b5c690816d093e12a481990e1006e0e3c0e040078076115c0049031000a40d401f8f81000e06443dc8fbd01fe025c7a38047007e3e0407f806b082a012c0029035001240c41c08003087a14b404d8d212566127c25491e72066100487083df0a5e14dc1d68de319a5001e00a804b007e3e040049031009a001481a8003087a026c0208021004e3d1c023805d1d9a01a48fb922d1926020444f80f9000e0f7a02ec02701e9011e0758a7c804f012c0049031000a40d4001843d013600fc7c080e702f2105c4138062804340c40029035007e) (q (ReplayFast.packedGroup 6 0x1ff439290a90cca170c4a489110afa17f41548de703e6168c65c852d126a0f0c6d1894280a3000c4a8894b0c16170c4a7802b129223ec2fe8815066a14c448f804f8276250a008c00312a2004c002894f002213bc231825b01462cdc2074011800a253c49d8945127e0a4400889430d3e3842009c93b008e253c2e485c7128e252402781690096004a027c93b008e253c2e389490b92012c49d8047129e171c4a485c9127a00ec29081a0808f001427489470002251201cc047127e250401c86ab1726251449d853b100e013c88d894e809f171c70f8948808f24fc4a080390cde1aac5c98945129a011c4a3893b225e073401e894e808f1aac5c9893f128a389449d4013928a24f4002894f0d560e84022894d006225045c98e47002605ec2b28ad704fe1ef43df836d0f921d843b28591083a1d6c1f74045927a0e84002894f0b1601044a486230f9e063c398873d128210740f381a111f6146c0be8569128501064a380050b8e253a01dc947127624fc1d386230f9e1cc439a873d007625140b4885500ae159494a83f111f614b475a89428077251c002894f1276188c3e3911509e224441918939223e24d40dc8936806713cc019803b007b17144a4403b928219bc2908823039100ce2e28949126e0a0433681c9068e14b40fc8934806300c42c580448063118c277825b072e0056144894a8027250472380f2801300144a780150a8100162a0868f012200244a4894b0af600144a6834d12a2199401f88b91a8e178c15c81cb04d20074223893b194a004c49f40058122162c41a803b123e00c44a883551ba62a5c00287d5127a065424e4031816a252a00ac93b0b16197400a8949008e24440188005127a149c3c5891f053e189403b87ea802b162c00a858b006219e432e869d007a247c0198933128a1cfc49f403d8b1600c4120894a80670014115893c8063014400ac005127900264a5894f002a24e401889510bfa0022018cd93100a1b644a5857b0cce42e40e58053069633dc4a68051127a07141d38a19127d00564a78667129615ec04890b91b26072c3ff88050f9245a436c803112a2204c2f580150bae087449b8223123e128c48881df129900c64a78d93100a1b643ff9169129615ec33390b9039600fc2fe85d7043a128c713894c800b251c019803d0396001449d83a10062253423b85c7014a252420e8dc10c4500c64a38033007a0014018893f046224d449d83a1126e0b3c33c8415009e250433b8041128a148427981150112252c22c8a3e808324ec1d08e4716521f24091403d8066251c01e8031127d00f64a3893b074216443e3870b222a00cc49b8911046224d4167803d1292013c4a086770082250449d83a10b221f2433c894b147e11844a18769128a391c594404f882a01160f38a96807b0d9c5798940806311d40188047129100ce4a38415129e008c00e88130396078c2f58007129a09ec49d40318af210541d3808f0f8e24dc0188221061a013c4a740318af224d40188675059e18f422d845d1282250c0a18a96806324d42ce894f0046251c00786d1009a2442017c65d0cda389c0e487eb0fe614b43e487610e7a188c4a385e7005e22ec4cd84f105de2a5a017c5e7128a14c44a18553197a23ec49f816900ad00a654b893b004f00a440286d90c3e17ac013402984721a5c4a08d3b1466225c1738950804f197c31280271272252c2f68d151292254434086bb102614b449a866b007e44bc2f38dc91289009649d84d509c234ec01789408043002c5dd891e803f436433c869d0cba152c4e7801f1262044c01b83c70991007e2658b170b621b3a006c07b1549000632f85df11760034448800d088e007c01085c300020ca4199802516ea1ffc6c940258ec2234444280cd16de0e7c73b400d8b922882000c447003e003401085c3004a00cc0188001007a139c0228a4f142a0e7c3359129005101162e1801f088e003c0128033004200342cc8031000200f48e886d10afa01144df89fb13ea27b41fd839f03e640fa022c01f0066111c33384e70d220c9451187ff0f2a1ff422e92951b5e0e7c506403d947a29044f98a831415000600086851a4500ce34e85c30b9200f2018c0331471009600f80210b861724223802b004a292c52d8a590df62982012c5c90056111c00f80210b86009439a880705ce29dc2df9126804b0094480839f149228f437d8a40804b00a40188025149a27ac51b40318b7e29ba014ca4113d6299a012c57d0bfa009451e84e7224e2d3c3ff91690bae0c64511402587f600c200fc0210b861724223828b003e1aac015802514f629545238a5f14da00a41cf80319b021f843988e76804b172401089950b92170c145801f088e252c2fe857d004a32bc51780b3182d00962e485c300420a2c00f802512960e7c2e486ab005616cc01883fb00e61e5c6c040258b92111c40f401f8b92111c40f85c90b860a2c006801f07960094671803319fd009601285c900562a041998be6804b17242e1828b001a007c1e5869d004a00cc532803d8a4a016a019c6270f9900962e485c3051615f4006801f079600840128333179e2efc5e283fb08ba0e7c3e6847b0bd61e62012c5c90042189c3e68274803f17245d0400d801a18cc31385c319c200842e486cd0002111c2ef865f089a0f7c02e90e30f9a1654012802b017a) (ReplayFast.packedGroup 6 0x17b42ea83fb01be2562010c00512c6008c4ac877503ce256a00bc59d000a1a7441d851f004225742a8881b1aa224840f781f1002d008e00c80048043147c34e801119320022008c0050d3a19744b180111242363c4ac818f10bd00661028008801b43f43c9801f21521a7434f896d0506257a003cd8d025900164b3896b000e00144b6400792d600340038963000620ec19885411242008c1aa85550fa9001e4b580030d3a001c400833102ba2484399801f0bba1a5a003c003000e00844b040078ac225ac00387ed0f7e003434180030d3a20ec198854102ba248439983130bba07c43a88968800f000c00c896906622484003854080331fb42a0884110250036001869d001a258c00f801880431a7400fc33102ba007c490401992d62584006896312ba000c100801912b60ccc47e87ff0f2a07f44ac8e4f10bd0066006896300061a74198815d0e662482006c96b12ba000c00c800d12c224b427d802100460cac4aa402192ba08043ff80190056257c64f8119004202da015c2dd0a5e1d3423083030dc6040c38491a10666055a006c669000602443498331124206fc3ff8321001a257c34e82fd12b2259c6308db90a8100664ae866912b6268c22d86950ffe1e5408d801911fa256419889210172067c62c895f001a2582014c959003b00144b58003003a25a42f78d1505921fac3f4895f0f9242a400484d10aa625744b1857b0b1a01941cb824912b5007600e8002804f0fc475a401d800a25ac19889210bc62d244af853107f636842e38964800b009c8b487c90cca00a46c581cb000a06fc2ed801d0a8100a601781bf0d1e00a4355802a805f000c19289628053000c05a832512d1009e3328bc0804b00941928920804b19742c580250a4213cc2238027036607fc32884951bf22cdc09681d903a60f72013c5210b16111c279865d0112194468f40258cba06fc0d98525088e162c42f89bd0772289c1fe402183a604b200fc525193100563e684f1003d004e0e987c919f100362a080130a8e146400a802102fe1b041ac883d08920032010c0150a8e146401080d3089200340b040218042004c41e83788043004c3158066802b151c00a83790d7e1b0414380fb00b1005600985471ba620f407d837b002a36541894015802a36241ab854706b20c1c009883d089216a46e986b7004200a445540219956103200ac013107a1d7c2a380fb06f611bc55783d28027004c6c480210029004e00985471ba636240af87c106f6009433c8312804b151c0128d890026057c3ea83571ba60c1c3e0837b0262009c189402985ae1032013c5190d3e19743b4813c804b04546c4801302be1f041bd846508d60f4a010c51903621e2a00ac5190a8e004c00a850f081a00dc0b180d303b50056325847316161afa009c5470a3217ec2898471216a1032008c3310005003e1998002801300b40014005823a000e0018947002600144a380038012000a002c0030022253400085c3128a25242e4894f1276003c3338047220a14b42a08dd30da20012008c5410052253c2e280030c3a00444888949126a252c2f6857d0425004688f86b91ba50016488804d1269000e001894d0022253c0028029128d00460088003129a254400a8021004a25140088003129a00cc4a84025802a19f400884ef08c6000c4a689510062251c2e289490cda072429685310f5613344a18ce10196022a010c031128d00564a889410022000c4a68021128e00cc2e28945002a2522010c94b000625344a889410cde00442f7857b0b0e1754296888f1335005672381d0802300844a38951127e004449e83a7000600544a64021804200f4008893d0006253449d8951005e0a0459883371272302c1bc4021929e24ec001894d004e2a5a008c951002225043378021129e227400186910ffe1e5449f8005128e1cbc1cb84f90bca197c01c852321aa247437540218022250449f893b1d2600844a383a3004a37943e74025927600844a3893f1bae252a010c011127e254449d8e931282000c4a685c5129217d41e583df00421a643099096804324ec4a083df12920f2c4a88003129a17d43099072802300440108003129a25440b48025128e17144a486cd0bea08541274025802200840b48dad127624fc1d18541061a24d44a589510ce2000c4a68177068e24da010c011127e2544001894d0026251c49d8021128a148c27889110d9a252c20786e90c6e247a010c003129a25446448dc680272a5c005803e8023253c002894700062534012891100422a5a001c0030022014449d8005129e162c01a4003800624fc4a8893d002217244a38041129200ec4a0893b1186317c311401180962a5a001c003002624f2001ca970006172449d8947008a013c008894a8007253c00289470002170c4a48cb70ffa42a4001895117262dfc4a5404f808a2e4c2f0804b01462d24328855718d2431c208404b929e00ac0028946808b00044a38005129e00d62e3804b1291004e49d8951082a004c4a280010a42251c02080051292253c33685790c4606843e389410a821c2c1e581bd0b4e24d40f989108027105449d8951008a251c0098035009d004e0098e46809f24ec20a8045128e013c2e4894e809f199493e88fb13421594298804e80a317244a34003928a252c008894700a2000c4a88013129e13f43328695100a))) (q (q (ReplayFast.packedGroup 4 0xe5c00989590a4e096c32886370059004e021800d800e25b40008961001a257c29880051326255488f8953001625a40db8966801b000c0008961000e25b40028331124208344ac8967003a0122005c00712da00142e389650cda000c41c85c912c6217c09681d31326255488f8953059607cc3c380130e721d543e9821904360b94174836705c609c403e81050c0a3482000c541000a005426a84f309e2256c42f895d08b6000c0df83311242259c6f989630002002c4b48959073e003200ac00712da001488f89530ce2000c0df833105de14b44b3858712d200040128962800f001c4b08005002e00544ae401790be005c4ad800712c21a74001801f12c6062c4b34017800e258400284f3000e25840018541037e0cc408a8920800f06fc00389668023389442f4007800e00444b24007800a00644b18017040a248400387c90fd6008c015c5c712d1005e00c8963000a005c4ae885f12b2079c4ad877509c618d44af886112d100662e28004802f001400b85c512c5005e00280170031008e312829f0259005e00b89690af6001442f84dd0e52372c2f587cf1b2a008639e8e4a802f171c0024011802e2574008801712ba00844b480dd10bd00862e48004802f005c4af80050042008c2e48968803300644ac4023802e257c010857d0d3a) (ReplayFast.packedGroup 3 0x2c00284ef12b600044b0800712da217c567895f1d6a06fa006c00b00022584003896d000a003429685330a6225744af84ef10be256c00789591c4e0e7c3f587610832009c0df400f80022584003896d001a14cc4ae853112be11ac29685f50a3a143c4b383f1041d00360038c9712d9002e003896d000a002c4b4899312aa447c4a98671001a258c00785c503922592007c00d12c600140008961000e25b429685330a6225744af867d08d61ab426485170b8a3382006c0051326255488f800112c2001c4b6800d0a5a14cc298895d12be19f4356800f108621dc47e400d801a256c000801112c100360018005001a)) (q (ReplayFast.packedGroup 2 0x2c002896700560024006896300022584003896d003600a2006c019001706fc4b28011000e25b4336800b09aa00044b0800d12be14c440b400d801e25644b2800d12d217845a480048023001c4b689650bfa259a007c965001a25a400584d500022584002885f0b92258c42a8623031e0fc43e7895d0042) (ReplayFast.packedGroup 0 0x18325037e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45102 : (runProg 6 (evenMask 217) (s45102,get4 s45102 0) p45102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h12 h15 h28 h30 h64 h76 h80 h84 h90 h93 h100 h103 h104 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s45102 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R Z7441 u80 80),(R u1 Z4 1)⟩,⟨Z956,(R (R Z4948 u90 90) u117 117),Z956,Z956⟩,⟨Z1893,Z5442,Z1893,Z1893⟩,⟨Z2839,Z6484,Z2839,Z2839⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z4142 u84 84) u100 100),Z7797,(R Z163 u12 12)⟩,⟨(R u71 Z1158 71),Z5056,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5615,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3055 121),(R Z6738 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4740 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,(R (R Z5223 u93 93) u100 100),Z1388,Z1388⟩,⟨Z2310,Z5956,Z2310,Z2310⟩,⟨Z3412,Z6862,Z3412,Z3412⟩⟩,⟨⟨Z683,(R (R (R Z4847 u12 12) u76 76) u100 100),Z683,Z683⟩,⟨(R u1 Z1666 1),(R Z5341 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z6202,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3665,(R Z7097 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3931,Z7546,(R u65 Z21 65)⟩,⟨Z1027,(R Z4969 u93 93),Z1027,Z1027⟩,⟨(R u104 Z1952 104),(R (R Z5509 u93 93) u100 100),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6554 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4266 u90 90) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1197,(R (R Z5080 u84 84) u90 90),Z1197,Z1197⟩,⟨Z2194,(R Z5661 u100 100),Z2194,Z2194⟩,⟨(R u126 Z3197 126),Z6758,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4770 u12 12) u76 76) u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1473 u61 61),Z5242,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2386 126),Z6000,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3470,Z6892,Z3470,Z3470⟩⟩,⟨⟨Z774,(R (R Z4875 u12 12) u76 76),Z774,Z774⟩,⟨Z1724,(R (R Z5361 u90 90) u100 100),Z1724,Z1724⟩,⟨Z2633,Z6268,Z2633,Z2633⟩,⟨Z3725,Z7151,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4004 u12 12) u76 76) u100 100),Z7608,(R u1 Z37 1)⟩,⟨(R u30 Z1078 30),(R Z4997 u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1995 7),(R (R Z5531 u93 93) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2950 121),Z6630,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z297,(R (R Z4406 u93 93) u117 117),Z297,Z297⟩,⟨(R Z1230 u84 84),(R Z5119 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2232,Z5723,Z2232,Z2232⟩,⟨(R Z3261 u128 128),(R Z6796 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z535,(R (R (R Z4790 u12 12) u76 76) u90 90),Z535,Z535⟩,⟨Z1560,Z5289,Z1560,Z1560⟩,⟨(R Z2426 u15 15),Z6056,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3522,(R Z6939 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z851 65),(R Z4906 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1764 u100 100),(R Z5381 u90 90),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2665,(R Z6348 u80 80),Z2665,Z2665⟩,⟨Z3761,Z7220,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4069,Z7712,(R u65 Z70 65)⟩,⟨(R Z1123 u94 94),Z5020,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2095 57),(R (R Z5568 u93 93) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6716 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4633 u117 117),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1358,(R (R Z5196 u90 90) u100 100),Z1358,Z1358⟩,⟨Z2250,Z5810,Z2250,Z2250⟩,⟨Z3352,(R Z6829 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z632,(R (R (R Z4819 u12 12) u76 76) u93 93),Z632,Z632⟩,⟨(R Z1601 u93 93),(R (R Z5323 u90 90) u117 117),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2454,Z6128,Z2454,Z2454⟩,⟨Z3611,Z7031,Z3611,Z3611⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4929,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1817 u103 103),(R Z5411 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u126 Z2812 126),Z6416,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3808,(R Z7299 u80 80),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R Z7464 u80 80),(R u1 Z9 1)⟩,⟨(R Z966 u84 84),(R Z4952 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1902,Z5466,Z1902,Z1902⟩,⟨Z2850,Z6502,Z2850,Z2850⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4162 u84 84),Z7804,(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1167 71),(R Z5064 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2167,Z5629,Z2167,Z2167⟩,⟨(R u121 Z3059 121),Z6742,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4748 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,(R Z5228 u93 93),Z1392,Z1392⟩,⟨(R (R Z2320 u46 46) u61 61),Z5964,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3424,Z6870,Z3424,Z3424⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4858 u12 12) u76 76),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u65 Z1694 65),(R Z5347 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6212,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3671,Z7104,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3974 u12 12) u76 76),Z7574,(R u65 Z25 65)⟩,⟨Z1041,(R Z4976 u93 93),Z1041,Z1041⟩,⟨Z1959,(R Z5514 u93 93),Z1959,Z1959⟩,⟨(R u116 Z2911 116),Z6572,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z267,(R Z4315 u93 93),Z267,Z267⟩,⟨Z1203,(R (R Z5087 u84 84) u90 90),Z1203,Z1203⟩,⟨Z2207,(R (R Z5676 u100 100) u117 117),Z2207,Z2207⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6769 u28 28),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4775 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5251 u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2393 126),Z6014,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3489,Z6897,Z3489,Z3489⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R (R Z4882 u12 12) u76 76),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨Z1734,(R Z5365 u90 90),Z1734,Z1734⟩,⟨(R u116 Z2640 116),(R Z6296 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3735,Z7157,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4018 u12 12) u76 76),Z7639,(R u1 Z41 1)⟩,⟨(R u30 Z1087 30),(R Z5001 u100 100),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u104 Z2071 104),(R Z5541 u93 93),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2955 121),Z6642,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4422 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1234 u84 84),(R (R (R Z5134 u84 84) u100 100) u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2236,Z5752,Z2236,Z2236⟩,⟨Z3320,Z6806,Z3320,Z3320⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4794 u12 12) u76 76) u90 90),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1574 u15 15),Z5306,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2431,Z6072,Z2431,Z2431⟩,⟨Z3546,Z6964,Z3546,Z3546⟩⟩,⟨⟨Z859,(R Z4911 u84 84),Z859,Z859⟩,⟨Z1771,(R Z5390 u90 90),Z1771,Z1771⟩,⟨(R u116 Z2703 116),(R Z6364 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3776,Z7244,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4098,(R Z7744 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5032 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2119 121),(R Z5578 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),(R Z6721 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4666,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1365 u28 28),(R Z5200 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2259,Z5829,Z2259,Z2259⟩,⟨Z3372,Z6836,Z3372,Z3372⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4823 u12 12) u76 76) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1605 u93 93),(R (R (R Z5328 u90 90) u93 93) u100 100),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6144,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3633,Z7049,Z3633,Z3633⟩⟩,⟨⟨(R Z915 u90 90),Z4934,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1833,(R Z5418 u93 93),Z1833,Z1833⟩,⟨(R u126 Z2818 126),Z6428,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3826,Z7379,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R Z7491 u28 28),(R u1 Z13 1)⟩,⟨Z971,Z4958,Z971,Z971⟩,⟨(R Z1922 u117 117),Z5485,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2860,Z6512,Z2860,Z2860⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4182 u84 84),Z7820,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1174 71),(R Z5071 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,(R Z5643 u117 117),Z2177,Z2177⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6748,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5232 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2344,Z5978,Z2344,Z2344⟩,⟨Z3430,Z6884,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R (R Z5352 u90 90) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6240,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3677,Z7121,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3985 u12 12) u76 76) u90 90),(R Z7589 u28 28),(R u65 Z29 65)⟩,⟨Z1049,Z4983,Z1049,Z1049⟩,⟨(R u104 Z1963 104),(R Z5519 u93 93),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u104 Z2920 104),Z6592,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z287,(R Z4369 u93 93),Z287,Z287⟩,⟨Z1210,(R (R Z5102 u84 84) u93 93),Z1210,Z1210⟩,⟨Z2217,(R Z5686 u100 100),Z2217,Z2217⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6780 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4782 u12 12) u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5270,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2404,Z6028,Z2404,Z2404⟩,⟨Z3501,Z6909,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4893 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,(R Z5370 u90 90),Z1746,Z1746⟩,⟨(R u116 Z2645 116),(R (R Z6312 u28 28) u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3750,(R (R Z7192 u28 28) u80 80),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4030 u12 12) u76 76),Z7660,(R u65 Z62 65)⟩,⟨Z1103,(R Z5008 u117 117),Z1103,Z1103⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R (R Z5555 u93 93) u117 117),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u121 Z2959 121),Z6660,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4562,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1253 57),(R (R Z5179 u84 84) u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2240,Z5772,Z2240,Z2240⟩,⟨Z3324,Z6811,Z3324,Z3324⟩⟩,⟨⟨Z606,(R (R (R Z4798 u12 12) u76 76) u90 90),Z606,Z606⟩,⟨Z1584,Z5312,Z1584,Z1584⟩,⟨Z2439,Z6092,Z2439,Z2439⟩,⟨Z3564,Z6988,Z3564,Z3564⟩⟩,⟨⟨Z877,(R Z4918 u84 84),Z877,Z877⟩,⟨Z1789,(R Z5396 u90 90),Z1789,Z1789⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6376,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,⟨Z3784,Z7265,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4121 u84 84),(R Z7751 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),Z5039,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),(R (R Z5582 u93 93) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3031 57),Z6728,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4707,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1372,(R (R Z5204 u90 90) u117 117),Z1372,Z1372⟩,⟨Z2274,(R Z5834 u117 117),Z2274,Z2274⟩,⟨Z3378,(R Z6844 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z654,(R (R Z4837 u12 12) u76 76),Z654,Z654⟩,⟨Z1614,(R (R Z5333 u90 90) u93 93),Z1614,Z1614⟩,⟨(R u104 Z2485 104),Z6172,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3647,Z7064,Z3647,Z3647⟩⟩,⟨⟨Z922,(R Z4939 u90 90),Z922,Z922⟩,⟨Z1871,(R Z5424 u93 93),Z1871,Z1871⟩,⟨Z2828,Z6448,Z2828,Z2828⟩,⟨Z3830,(R (R Z7413 u28 28) u80 80),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,Z7514,(R u1 Z17 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z4963,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5500,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R Z2876 u103 103),(R Z6536 u28 28),(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4218,Z7837,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1183,(R (R (R Z5076 u84 84) u90 90) u100 100),Z1183,Z1183⟩,⟨Z2186,(R Z5647 u117 117),Z2186,Z2186⟩,⟨(R u116 Z3117 116),Z6753,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z440,(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),Z440,Z440⟩,⟨(R u30 Z1449 30),Z5237,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u126 Z2377 126),(R Z5990 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3446,Z6888,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4868 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1713,(R (R Z5356 u90 90) u100 100),Z1713,Z1713⟩,⟨(R u116 Z2602 116),(R Z6256 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3712,Z7145,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3995 u12 12) u76 76) u93 93),(R Z7594 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4992 u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1975,(R (R Z5524 u93 93) u100 100),Z1975,Z1975⟩,⟨(R u57 Z2945 57),Z6614,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z293,(R Z4392 u93 93),Z293,Z293⟩,⟨Z1223,(R (R Z5110 u84 84) u93 93),Z1223,Z1223⟩,⟨Z2224,(R Z5692 u100 100),Z2224,Z2224⟩,⟨Z3257,(R Z6789 u80 80),Z3257,Z3257⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4786 u12 12) u76 76) u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1554,Z5284,Z1554,Z1554⟩,⟨Z2415,Z6040,Z2415,Z2415⟩,⟨Z3509,Z6925,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4900 u12 12) u76 76) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1759 u100 100),(R Z5375 u90 90),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2649 116),(R Z6324 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3757,Z7207,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4050 u84 84),(R Z7693 u28 28),(R u65 Z66 65)⟩,⟨Z1114,Z5013,Z1114,Z1114⟩,⟨Z2083,(R Z5563 u93 93),Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z6708,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4603,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u30 Z1305 30),(R (R Z5189 u84 84) u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2244,(R Z5792 u117 117),Z2244,Z2244⟩,⟨Z3335,Z6818,Z3335,Z3335⟩⟩,⟨⟨(R Z621 u15 15),(R (R (R Z4815 u12 12) u76 76) u93 93),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1589,(R Z5317 u90 90),Z1589,Z1589⟩,⟨(R Z2449 u103 103),(R Z6112 u80 80),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3591,Z7012,Z3591,Z3591⟩⟩,⟨⟨Z887,(R Z4925 u100 100),Z887,Z887⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5402 u90 90),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6404,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3801,Z7274,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4125 u84 84) u90 90),(R Z7765 u28 28),Z141⟩,⟨(R u7 Z1145 7),(R Z5051 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,(R Z5589 u100 100),Z2151,Z2151⟩,⟨(R u121 Z3045 121),(R Z6733 u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4734 u12 12) u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1376,(R Z5208 u93 93),Z1376,Z1376⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5847 u117 117),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3385,Z6856,Z3385,Z3385⟩⟩,⟨⟨Z663,(R (R (R Z4841 u12 12) u76 76) u100 100),Z663,Z663⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5337 u90 90) u93 93),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2509 57),Z6188,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3656,(R Z7078 u80 80),Z3656,Z3656⟩⟩,⟨⟨Z940,(R Z4943 u90 90),Z940,Z940⟩,⟨Z1877,(R Z5430 u93 93),Z1877,Z1877⟩,⟨Z2832,Z6464,Z2832,Z2832⟩,⟨Z3837,(R Z7420 u80 80),Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R (R Z7446 u28 28) u80 80),(R u1 Z5 1)⟩,⟨Z958,(R Z4949 u90 90),Z958,Z958⟩,⟨Z1894,(R Z5444 u100 100),Z1894,Z1894⟩,⟨Z2840,Z6492,Z2840,Z2840⟩⟩,⟨⟨Z164,(R (R Z4144 u84 84) u100 100),Z7799,Z164⟩,⟨(R u71 Z1161 71),(R (R Z5057 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5618,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3056 121),Z6739,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4741 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,(R Z5224 u93 93),Z1389,Z1389⟩,⟨(R (R Z2316 u46 46) u61 61),Z5958,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3413,Z6863,Z3413,Z3413⟩⟩,⟨⟨Z685,(R (R (R Z4848 u12 12) u76 76) u100 100),Z685,Z685⟩,⟨(R u1 Z1672 1),(R Z5342 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),Z6204,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3666,Z7099,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3939,Z7548,(R u65 Z22 65)⟩,⟨Z1032,(R Z4971 u93 93),Z1032,Z1032⟩,⟨(R u104 Z1953 104),(R Z5510 u93 93),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),(R Z6556 u28 28),(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4269 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1199,(R (R Z5081 u84 84) u90 90),Z1199,Z1199⟩,⟨Z2196,(R Z5665 u100 100),Z2196,Z2196⟩,⟨(R u126 Z3198 126),Z6760,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z473,(R (R Z4771 u12 12) u76 76),Z473,Z473⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5243 u117 117),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2388 126),Z6002,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3471,Z6893,Z3471,Z3471⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R (R Z4876 u12 12) u76 76),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨Z1726,(R (R Z5362 u90 90) u100 100),Z1726,Z1726⟩,⟨(R Z2634 u52 52),Z6272,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3727,Z7152,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4006 u12 12) u76 76),Z7609,(R u1 Z38 1)⟩,⟨Z1079,(R (R Z4998 u100 100) u117 117),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R Z5534 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),Z6632,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z298,(R (R Z4408 u93 93) u117 117),Z298,Z298⟩,⟨(R Z1231 u84 84),(R (R Z5123 u84 84) u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2233,Z5729,Z2233,Z2233⟩,⟨Z3317,Z6798,Z3317,Z3317⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4791 u12 12) u76 76) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1562,Z5290,Z1562,Z1562⟩,⟨(R Z2427 u15 15),Z6060,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3524,(R Z6943 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4907 u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,(R (R Z5386 u90 90) u117 117),Z1765,Z1765⟩,⟨(R u116 Z2693 116),Z6352,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3762,Z7223,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4082,Z7714,(R u65 Z71 65)⟩,⟨(R Z1124 u94 94),Z5026,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2112 121),(R Z5570 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3018,Z6717,Z3018,Z3018⟩⟩,⟨⟨Z334,(R Z4636 u117 117),Z334,Z334⟩,⟨Z1359,(R Z5197 u90 90),Z1359,Z1359⟩,⟨Z2253,(R Z5812 u117 117),Z2253,Z2253⟩,⟨Z3353,Z6831,Z3353,Z3353⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4820 u12 12) u76 76) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1602 u93 93),(R Z5324 u90 90),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2461,Z6136,Z2461,Z2461⟩,⟨Z3613,Z7033,Z3613,Z3613⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4930,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1820,(R (R Z5413 u90 90) u117 117),Z1820,Z1820⟩,⟨(R u126 Z2813 126),Z6420,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3818,(R Z7300 u80 80),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3868,(R Z7465 u80 80),(R u1 Z10 1)⟩,⟨(R Z967 u84 84),(R Z4954 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1919 u103 103),Z5471,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2851,Z6504,Z2851,Z2851⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4170 u84 84),Z7812,(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1169 71),(R Z5065 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,Z5630,Z2171,Z2171⟩,⟨(R u121 Z3060 121),Z6744,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4749 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,(R Z5229 u93 93),Z1393,Z1393⟩,⟨Z2334,Z5968,Z2334,Z2334⟩,⟨Z3425,Z6871,Z3425,Z3425⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4859 u12 12) u76 76),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1695 65),(R (R Z5348 u90 90) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z6224,Z2560,Z2560⟩,⟨Z3672,Z7110,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3976 u12 12) u76 76),(R Z7578 u28 28),(R u65 Z26 65)⟩,⟨Z1044,(R Z4977 u93 93),Z1044,Z1044⟩,⟨Z1960,(R Z5516 u93 93),Z1960,Z1960⟩,⟨(R u104 Z2914 104),Z6576,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z268,(R Z4316 u93 93),Z268,Z268⟩,⟨Z1205,(R (R Z5088 u84 84) u93 93),Z1205,Z1205⟩,⟨Z2209,(R Z5678 u100 100),Z2209,Z2209⟩,⟨Z3211,Z6771,Z3211,Z3211⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4776 u12 12) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5256 u100 100),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2394 126),Z6016,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3491,Z6898,Z3491,Z3491⟩⟩,⟨⟨Z811,(R (R (R Z4885 u12 12) u76 76) u117 117),Z811,Z811⟩,⟨Z1735,(R Z5366 u90 90),Z1735,Z1735⟩,⟨(R u116 Z2642 116),(R Z6300 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3737,Z7160,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4022 u12 12) u76 76),(R Z7644 u28 28),(R u1 Z42 1)⟩,⟨Z1088,Z5002,Z1088,Z1088⟩,⟨(R u104 Z2072 104),(R Z5544 u93 93),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2956 121),Z6644,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4467,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),(R Z5167 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2237,Z5754,Z2237,Z2237⟩,⟨Z3321,Z6807,Z3321,Z3321⟩⟩,⟨⟨Z545,(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),Z545,Z545⟩,⟨(R Z1577 u15 15),(R Z5308 u117 117),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2433,Z6074,Z2433,Z2433⟩,⟨Z3547,Z6978,Z3547,Z3547⟩⟩,⟨⟨Z864,(R Z4913 u84 84),Z864,Z864⟩,⟨Z1773,(R Z5392 u90 90),Z1773,Z1773⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6368,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,⟨Z3778,(R Z7249 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4104,(R Z7745 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,Z5033,Z1129,Z1129⟩,⟨(R u121 Z2121 121),(R Z5579 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3022 57),Z6723,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4702,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1368,(R Z5201 u90 90),Z1368,Z1368⟩,⟨(R Z2264 u12 12),Z5831,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3373,(R Z6839 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4824 u12 12) u76 76) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1606,(R (R Z5329 u90 90) u93 93),Z1606,Z1606⟩,⟨(R (R Z2479 u40 40) u64 64),Z6148,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3642,Z7050,Z3642,Z3642⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4936,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5420 u93 93),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2825,Z6434,Z2825,Z2825⟩,⟨Z3827,(R Z7398 u80 80),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,Z7497,(R u1 Z14 1)⟩,⟨Z973,Z4959,Z973,Z973⟩,⟨(R (R Z1923 u103 103) u117 117),Z5487,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R (R Z2872 u103 103) u117 117),Z6520,(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩⟩,⟨⟨Z194,(R Z4192 u90 90),Z7822,Z194⟩,⟨(R u71 Z1175 71),(R Z5072 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2180,Z5644,Z2180,Z2180⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6749 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5233 u93 93),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2345,Z5980,Z2345,Z2345⟩,⟨Z3441,Z6885,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4865 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R (R Z5353 u90 90) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2589 116),Z6244,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3707,Z7124,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3986 u12 12) u76 76) u90 90),(R Z7590 u28 28),(R u65 Z30 65)⟩,⟨(R Z1070 u93 93),(R Z4987 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 Z1965 104),(R Z5520 u93 93),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u116 (R u104 Z2923 104) 116),Z6600,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨Z288,(R Z4371 u93 93),Z288,Z288⟩,⟨Z1212,(R (R (R Z5103 u84 84) u93 93) u100 100),Z1212,Z1212⟩,⟨Z2220,(R (R Z5689 u100 100) u117 117),Z2220,Z2220⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6783 u28 28) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4783 u12 12) u76 76),Z493,Z493⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5275,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2407,Z6030,Z2407,Z2407⟩,⟨Z3503,Z6913,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1755,(R Z5371 u90 90),Z1755,Z1755⟩,⟨(R u116 Z2646 116),(R Z6316 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3752,(R Z7194 u80 80),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4038 u12 12) u76 76),Z7663,(R u65 Z63 65)⟩,⟨Z1105,Z5009,Z1105,Z1105⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R Z5558 u93 93),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u121 Z2960 121),Z6664,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4582,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),(R (R Z5183 u84 84) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2241,Z5773,Z2241,Z2241⟩,⟨Z3325,Z6814,Z3325,Z3325⟩⟩,⟨⟨Z609,(R (R (R Z4799 u12 12) u76 76) u93 93),Z609,Z609⟩,⟨Z1585,(R (R Z5313 u90 90) u93 93),Z1585,Z1585⟩,⟨Z2440,Z6100,Z2440,Z2440⟩,⟨Z3572,(R Z6994 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z879,(R Z4921 u90 90),Z879,Z879⟩,⟨Z1790,(R (R Z5399 u90 90) u117 117),Z1790,Z1790⟩,⟨Z2735,Z6380,Z2735,Z2735⟩,⟨Z3786,Z7266,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4122 u84 84),(R Z7753 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5047 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),(R (R Z5583 u93 93) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3032 57),Z6730,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4716 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1373,(R Z5205 u90 90),Z1373,Z1373⟩,⟨Z2280,Z5836,Z2280,Z2280⟩,⟨Z3380,(R Z6845 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u30 Z655 30),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1637,(R (R Z5334 u90 90) u93 93),Z1637,Z1637⟩,⟨(R u104 Z2491 104),(R Z6176 u80 80),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3649,Z7065,Z3649,Z3649⟩⟩,⟨⟨Z926,(R (R Z4940 u90 90) u100 100),Z926,Z926⟩,⟨Z1873,(R Z5426 u93 93),Z1873,Z1873⟩,⟨Z2829,Z6452,Z2829,Z2829⟩,⟨Z3831,(R Z7415 u80 80),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3895 u12 12) u76 76),Z7518,(R u1 Z18 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4966 u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5502,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2877 u103 103) u117 117),(R Z6538 u28 28),(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4221,Z7839,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1187,(R (R Z5077 u84 84) u90 90),Z1187,Z1187⟩,⟨Z2187,(R Z5648 u117 117),Z2187,Z2187⟩,⟨(R Z3120 u128 128),(R Z6754 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z459,(R (R (R Z4766 u12 12) u76 76) u84 84),Z459,Z459⟩,⟨(R u30 Z1450 30),Z5238,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2380 126),(R Z5992 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3447,Z6889,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4869 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1714,(R (R Z5358 u90 90) u100 100),Z1714,Z1714⟩,⟨Z2611,Z6260,Z2611,Z2611⟩,⟨Z3713,Z7146,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z3996 u12 12) u76 76) u93 93),(R Z7596 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4993 u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),(R (R Z5525 u93 93) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z6616,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z294,(R Z4402 u93 93),Z294,Z294⟩,⟨Z1224,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1224,Z1224⟩,⟨Z2226,(R (R Z5703 u100 100) u117 117),Z2226,Z2226⟩,⟨(R Z3258 u128 128),(R Z6790 u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1555,Z5285,Z1555,Z1555⟩,⟨(R Z2423 u15 15),(R Z6044 u80 80),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3517,Z6931,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4903 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1760 u100 100),(R (R Z5378 u90 90) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2651,(R Z6328 u80 80),Z2651,Z2651⟩,⟨Z3758,Z7211,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4056,Z7705,(R u65 Z67 65)⟩,⟨Z1115,Z5016,Z1115,Z1115⟩,⟨(R u57 Z2086 57),(R Z5564 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2964 121),Z6713,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4614,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5193 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2245,Z5794,Z2245,Z2245⟩,⟨Z3337,Z6822,Z3337,Z3337⟩⟩,⟨⟨(R Z623 u15 15),(R (R (R Z4816 u12 12) u76 76) u93 93),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1597,(R Z5319 u90 90),Z1597,Z1597⟩,⟨(R Z2451 u103 103),Z6116,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3606,Z7016,Z3606,Z3606⟩⟩,⟨⟨Z889,Z4926,Z889,Z889⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5404 u90 90) u117 117),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6408,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3803,Z7289,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4127 u84 84) u90 90),Z7769,Z157⟩,⟨(R u7 Z1146 7),(R Z5052 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5591 u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z6734,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1381,Z5209,Z1381,Z1381⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5848 u117 117),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3386,Z6857,Z3386,Z3386⟩⟩,⟨⟨(R u30 Z664 30),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5338 u90 90) u93 93),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z6192,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3658,(R Z7079 u80 80),Z3658,Z3658⟩⟩,⟨⟨Z941,(R Z4944 u90 90),Z941,Z941⟩,⟨Z1879,Z5435,Z1879,Z1879⟩,⟨Z2833,Z6468,Z2833,Z2833⟩,⟨Z3854,(R Z7427 u80 80),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R Z7454 u80 80),(R u1 Z6 1)⟩,⟨Z961,(R Z4950 u90 90),Z961,Z961⟩,⟨Z1895,(R Z5447 u100 100),Z1895,Z1895⟩,⟨Z2842,(R Z6496 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R Z166 u12 12),(R Z4150 u84 84),Z7800,(R Z166 u12 12)⟩,⟨(R u71 Z1163 71),(R (R Z5059 u84 84) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2164,Z5623,Z2164,Z2164⟩,⟨(R u121 Z3057 121),Z6740,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4743 u12 12) u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1390,(R Z5225 u93 93),Z1390,Z1390⟩,⟨(R (R Z2318 u46 46) u61 61),Z5960,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3415,Z6865,Z3415,Z3415⟩⟩,⟨⟨Z696,(R (R Z4849 u12 12) u76 76),Z696,Z696⟩,⟨(R u65 Z1689 65),(R Z5344 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z6206,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3668,Z7100,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3947,Z7563,(R u65 Z23 65)⟩,⟨Z1034,(R Z4972 u93 93),Z1034,Z1034⟩,⟨(R u104 Z1954 104),(R Z5511 u93 93),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z6560 u28 28),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z247,(R Z4295 u90 90),Z247,Z247⟩,⟨Z1200,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1200,Z1200⟩,⟨Z2198,(R (R Z5668 u100 100) u117 117),Z2198,Z2198⟩,⟨(R u126 Z3205 126),Z6761,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z484,(R (R (R Z4772 u12 12) u76 76) u100 100),Z484,Z484⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5245,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2390 126),Z6004,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3472,Z6894,Z3472,Z3472⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R (R (R Z4879 u12 12) u76 76) u117 117),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1728,(R Z5363 u90 90),Z1728,Z1728⟩,⟨(R Z2635 u52 52),Z6284,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3729,Z7154,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4010 u12 12) u76 76),Z7614,(R u1 Z39 1)⟩,⟨(R u30 Z1081 30),(R Z4999 u100 100),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1997 7),(R (R Z5538 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),Z6638,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4418 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1232,(R Z5124 u84 84),Z1232,Z1232⟩,⟨Z2234,Z5736,Z2234,Z2234⟩,⟨Z3318,Z6799,Z3318,Z3318⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4792 u12 12) u76 76) u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1564,Z5296,Z1564,Z1564⟩,⟨Z2428,(R Z6064 u28 28),Z2428,Z2428⟩,⟨Z3525,Z6955,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4909 u84 84) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1767,(R Z5388 u90 90),Z1767,Z1767⟩,⟨(R u116 Z2694 116),Z6356,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3763,Z7240,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z87,Z4090,Z7727,Z87⟩,⟨(R Z1126 u94 94),Z5027,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2115 121),(R Z5571 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3019 57),Z6718,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4646,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),(R Z5198 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2254,Z5821,Z2254,Z2254⟩,⟨Z3355,Z6832,Z3355,Z3355⟩⟩,⟨⟨Z647,(R (R (R Z4821 u12 12) u76 76) u93 93),Z647,Z647⟩,⟨(R Z1603 u93 93),(R Z5326 u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6138,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3620,Z7045,Z3620,Z3620⟩⟩,⟨⟨(R Z913 u84 84),Z4932,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1822,(R (R Z5414 u90 90) u117 117),Z1822,Z1822⟩,⟨(R u126 Z2815 126),Z6422,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3823,(R Z7322 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R Z7468 u80 80),(R u1 Z11 1)⟩,⟨(R Z968 u84 84),Z4955,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1920 u103 103) u117 117),Z5476,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨Z2856,Z6506,Z2856,Z2856⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4171 u84 84),Z7814,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1171 71),(R Z5068 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2173,Z5631,Z2173,Z2173⟩,⟨Z3069,Z6745,Z3069,Z3069⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4750 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1427,(R Z5230 u93 93),Z1427,Z1427⟩,⟨Z2336,(R Z5972 u80 80),Z2336,Z2336⟩,⟨Z3427,Z6878,Z3427,Z3427⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4861 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1698 65),(R Z5350 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6232,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3674,Z7114,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3978 u12 12) u76 76) u84 84),Z7584,(R u65 Z27 65)⟩,⟨Z1046,(R Z4978 u93 93),Z1046,Z1046⟩,⟨(R u104 Z1961 104),(R (R Z5517 u93 93) u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u116 (R u104 Z2916 104) 116),Z6580,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨Z269,Z4319,Z269,Z269⟩,⟨Z1206,(R Z5094 u84 84),Z1206,Z1206⟩,⟨Z2210,(R (R Z5683 u100 100) u117 117),Z2210,Z2210⟩,⟨Z3231,Z6772,Z3231,Z3231⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4777 u12 12) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5261,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2401,Z6018,Z2401,Z2401⟩,⟨Z3498,Z6900,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4887 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,(R Z5368 u90 90),Z1743,Z1743⟩,⟨(R u116 Z2643 116),(R Z6304 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3738,Z7167,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4024 u12 12) u76 76),(R Z7645 u28 28),(R u1 Z44 1)⟩,⟨(R u30 Z1090 30),Z5004,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u104 Z2076 104),(R Z5549 u93 93),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2957 121),Z6650,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4473 u100 100),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u57 Z1242 57),(R (R Z5168 u84 84) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,(R Z5757 u117 117),Z2238,Z2238⟩,⟨Z3322,(R Z6808 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z599,(R (R (R Z4796 u12 12) u76 76) u90 90),Z599,Z599⟩,⟨(R Z1578 u15 15),(R Z5309 u117 117),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2434,Z6076,Z2434,Z2434⟩,⟨Z3548,Z6984,Z3548,Z3548⟩⟩,⟨⟨Z868,(R Z4914 u84 84),Z868,Z868⟩,⟨Z1787,(R (R Z5393 u90 90) u117 117),Z1787,Z1787⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6372,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3780,(R Z7253 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4105 u117 117),(R Z7747 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),Z5034,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2123 121),(R Z5580 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3029 57),Z6724,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4704,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1369,(R Z5202 u90 90),Z1369,Z1369⟩,⟨Z2269,(R Z5832 u117 117),Z2269,Z2269⟩,⟨Z3375,(R Z6840 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z652,(R (R (R Z4825 u12 12) u76 76) u93 93),Z652,Z652⟩,⟨(R u30 Z1608 30),(R (R Z5330 u90 90) u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6160,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3644,(R Z7058 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z917,(R Z4937 u90 90),Z917,Z917⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5421 u93 93),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2826,Z6436,Z2826,Z2826⟩,⟨Z3828,(R Z7402 u80 80),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,Z7508,(R u1 Z15 1)⟩,⟨Z976,Z4961,Z976,Z976⟩,⟨Z1924,Z5492,Z1924,Z1924⟩,⟨(R (R Z2874 u103 103) u117 117),Z6524,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4200 u93 93),Z7827,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1177,(R (R Z5073 u84 84) u90 90),Z1177,Z1177⟩,⟨Z2183,Z5645,Z2183,Z2183⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6750,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5234 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2346,Z5984,Z2346,Z2346⟩,⟨Z3443,(R Z6886 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4866 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R (R Z5354 u90 90) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2590 116),Z6248,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3708,Z7138,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3988 u12 12) u76 76) u90 90),(R Z7591 u28 28),(R u65 Z31 65)⟩,⟨(R Z1072 u117 117),Z4990,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z1966 104),(R (R Z5522 u93 93) u100 100),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2939 57),Z6602,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z290,(R (R Z4374 u93 93) u100 100),Z290,Z290⟩,⟨Z1217,(R (R Z5105 u84 84) u93 93),Z1217,Z1217⟩,⟨Z2222,(R Z5690 u100 100),Z2222,Z2222⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6785 u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R (R Z4784 u12 12) u76 76) u90 90),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5277,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2409,Z6032,Z2409,Z2409⟩,⟨Z3505,(R Z6922 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4897 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1756,(R Z5372 u90 90),Z1756,Z1756⟩,⟨(R u116 Z2647 116),(R Z6320 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3754,(R Z7195 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4042 u12 12) u76 76),(R Z7689 u28 28),(R u65 Z64 65)⟩,⟨Z1108,Z5010,Z1108,Z1108⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z5561 u93 93),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u121 Z2961 121),Z6672,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4590,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R Z5186 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,(R Z5784 u117 117),Z2242,Z2242⟩,⟨Z3326,Z6815,Z3326,Z3326⟩⟩,⟨⟨Z618,(R (R (R Z4813 u12 12) u76 76) u93 93),Z618,Z618⟩,⟨Z1586,(R (R Z5315 u90 90) u100 100),Z1586,Z1586⟩,⟨Z2446,Z6104,Z2446,Z2446⟩,⟨Z3574,(R Z6997 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z882,Z4922,Z882,Z882⟩,⟨Z1791,(R Z5400 u90 90),Z1791,Z1791⟩,⟨(R (R Z2740 u54 54) u61 61),Z6392,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3787,Z7268,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4123 u84 84),(R Z7755 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),Z5048,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,(R Z5585 u93 93),Z2136,Z2136⟩,⟨(R u57 Z3033 57),Z6731,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4732,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1374,(R Z5206 u90 90),Z1374,Z1374⟩,⟨(R Z2289 u100 100),Z5837,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3382,(R Z6847 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z657,(R (R (R Z4839 u12 12) u76 76) u100 100),Z657,Z657⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5335 u90 90) u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6180,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3651,(R (R Z7072 u28 28) u80 80),Z3651,Z3651⟩⟩,⟨⟨Z928,(R Z4941 u90 90),Z928,Z928⟩,⟨Z1874,(R (R Z5427 u93 93) u117 117),Z1874,Z1874⟩,⟨Z2830,(R Z6456 u28 28),Z2830,Z2830⟩,⟨Z3833,(R Z7416 u80 80),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3898,(R Z7523 u28 28),(R u65 Z19 65)⟩,⟨Z1023,(R (R Z4967 u93 93) u100 100),Z1023,Z1023⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5505 u117 117),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2878,(R Z6544 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4224,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1193,(R (R Z5078 u84 84) u90 90),Z1193,Z1193⟩,⟨Z2188,(R Z5649 u117 117),Z2188,Z2188⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6756,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z460,(R (R (R Z4767 u12 12) u76 76) u84 84),Z460,Z460⟩,⟨(R u30 Z1455 30),Z5239,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 Z2382 126),Z5996,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3449,Z6890,Z3449,Z3449⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4872 u12 12) u76 76) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1715,(R (R (R Z5359 u90 90) u100 100) u117 117),Z1715,Z1715⟩,⟨Z2613,Z6264,Z2613,Z2613⟩,⟨Z3716,Z7148,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4002 u12 12) u76 76) u100 100),Z7605,Z35⟩,⟨Z1076,(R Z4994 u100 100),Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R (R Z5529 u93 93) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6620,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z295,(R Z4403 u93 93),Z295,Z295⟩,⟨Z1228,(R (R Z5112 u84 84) u93 93),Z1228,Z1228⟩,⟨Z2228,(R Z5707 u100 100),Z2228,Z2228⟩,⟨(R Z3259 u128 128),Z6793,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z519 u15 15),(R (R (R Z4788 u12 12) u76 76) u90 90),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1557,Z5287,Z1557,Z1557⟩,⟨(R Z2424 u15 15),Z6048,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3519,(R (R Z6936 u28 28) u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z847 65),(R Z4904 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1761 u100 100),(R Z5379 u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2656,(R Z6336 u80 80),Z2656,Z2656⟩,⟨Z3759,(R Z7217 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4060 u90 90),Z7708,(R u65 Z68 65)⟩,⟨Z1118,Z5018,Z1118,Z1118⟩,⟨(R u57 Z2089 57),(R Z5565 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6714,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4630,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,(R (R Z5194 u90 90) u93 93),Z1341,Z1341⟩,⟨Z2247,Z5795,Z2247,Z2247⟩,⟨Z3341,Z6825,Z3341,Z3341⟩⟩,⟨⟨(R Z625 u15 15),(R (R (R Z4817 u12 12) u76 76) u93 93),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1598,(R Z5320 u90 90),Z1598,Z1598⟩,⟨(R Z2452 u103 103),Z6120,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3609,Z7018,Z3609,Z3609⟩⟩,⟨⟨Z897,Z4927,Z897,Z897⟩,⟨(R Z1815 u100 100),(R (R Z5408 u90 90) u117 117),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2745 u61 61),(R Z6410 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3805,(R Z7293 u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z160,(R Z4131 u84 84),Z7773,Z160⟩,⟨(R u7 Z1148 7),(R Z5053 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5596 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),Z6735,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z387,(R (R (R Z4737 u12 12) u76 76) u93 93),Z387,Z387⟩,⟨Z1384,Z5221,Z1384,Z1384⟩,⟨(R (R Z2294 u76 76) u100 100),Z5852,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3388,Z6859,Z3388,Z3388⟩⟩,⟨⟨(R u30 Z666 30),(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1659,(R (R Z5339 u90 90) u93 93),Z1659,Z1659⟩,⟨(R u57 Z2518 57),(R Z6196 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,Z7091,Z3661,Z3661⟩⟩,⟨⟨Z942,(R Z4945 u90 90),Z942,Z942⟩,⟨Z1885,Z5438,Z1885,Z1885⟩,⟨Z2836,Z6472,Z2836,Z2836⟩,⟨Z3858,(R Z7436 u80 80),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,(R Z7461 u80 80),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),(R Z4951 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1897,(R Z5452 u100 100),Z1897,Z1897⟩,⟨Z2848,Z6500,Z2848,Z2848⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4154 u84 84),Z7802,(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1165 71),(R (R Z5061 u84 84) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2166,(R Z5628 u117 117),Z2166,Z2166⟩,⟨(R u121 Z3058 121),Z6741,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4746 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,(R Z5227 u93 93),Z1391,Z1391⟩,⟨(R (R Z2319 u46 46) u61 61),Z5962,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3422,Z6866,Z3422,Z3422⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4857 u12 12) u76 76),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1692 65),(R Z5345 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6208,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3670,Z7103,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3973 u12 12) u76 76),(R Z7568 u28 28),(R u65 Z24 65)⟩,⟨Z1038,(R (R Z4975 u93 93) u117 117),Z1038,Z1038⟩,⟨Z1957,(R Z5513 u93 93),Z1957,Z1957⟩,⟨(R u116 (R u104 Z2910 104) 116),(R Z6568 u28 28),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨Z259,(R Z4313 u93 93),Z259,Z259⟩,⟨Z1201,(R (R Z5085 u84 84) u90 90),Z1201,Z1201⟩,⟨Z2204,(R Z5673 u100 100),Z2204,Z2204⟩,⟨(R u126 Z3207 126),(R Z6764 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4774 u12 12) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5246,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2391 126),Z6008,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3473,Z6895,Z3473,Z3473⟩⟩,⟨⟨(R Z782 u15 15),(R (R Z4881 u12 12) u76 76),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1729,(R Z5364 u90 90),Z1729,Z1729⟩,⟨(R Z2637 u52 52),Z6292,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3733,Z7155,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4014 u12 12) u76 76),Z7627,(R u1 Z40 1)⟩,⟨Z1082,(R Z5000 u100 100),Z1082,Z1082⟩,⟨(R u104 Z2070 104),(R Z5540 u93 93),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z2954 121),Z6640,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4420 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1233 u84 84),(R Z5126 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2235,(R Z5748 u117 117),Z2235,Z2235⟩,⟨Z3319,Z6802,Z3319,Z3319⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4793 u12 12) u76 76) u90 90),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1566,Z5305,Z1566,Z1566⟩,⟨Z2430,Z6068,Z2430,Z2430⟩,⟨Z3545,(R Z6961 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z856 65),(R Z4910 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1770,(R Z5389 u90 90),Z1770,Z1770⟩,⟨(R u116 Z2697 116),Z6360,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3775,Z7241,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z88,Z4092,(R Z7741 u28 28),Z88⟩,⟨(R Z1127 u94 94),Z5031,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2117 121),(R (R Z5577 u93 93) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),Z6720,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4648,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),(R Z5199 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2256,(R Z5828 u117 117),Z2256,Z2256⟩,⟨Z3357,Z6835,Z3357,Z3357⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1604,(R (R Z5327 u90 90) u93 93),Z1604,Z1604⟩,⟨(R (R Z2477 u46 46) u64 64),Z6142,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3632,Z7046,Z3632,Z3632⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4933 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1827,(R Z5417 u90 90),Z1827,Z1827⟩,⟨(R u126 Z2816 126),Z6424,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3824,Z7370,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R Z7470 u80 80),(R u1 Z12 1)⟩,⟨Z969,Z4956,Z969,Z969⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5484 u117 117),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨Z2858,Z6508,Z2858,Z2858⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4176 u84 84) u117 117),Z7819,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1172 71),(R (R Z5069 u84 84) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2175,Z5636,Z2175,Z2175⟩,⟨Z3071,Z6747,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5231 u93 93) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2342,Z5976,Z2342,Z2342⟩,⟨Z3428,Z6880,Z3428,Z3428⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4863 u12 12) u76 76),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1700 65),(R Z5351 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6236 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3675,Z7120,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z7588 u28 28),(R u65 Z28 65)⟩,⟨Z1047,(R Z4979 u100 100),Z1047,Z1047⟩,⟨(R u104 Z1962 104),(R Z5518 u93 93),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u116 Z2917 116),Z6588,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z270,Z4334,Z270,Z270⟩,⟨Z1207,(R Z5101 u84 84),Z1207,Z1207⟩,⟨Z2212,(R Z5685 u100 100),Z2212,Z2212⟩,⟨(R (R Z3232 u61 61) u64 64),Z6775,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4778 u12 12) u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5266,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2402,Z6020,Z2402,Z2402⟩,⟨Z3500,(R Z6907 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4888 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,(R (R Z5369 u90 90) u117 117),Z1744,Z1744⟩,⟨(R u116 Z2644 116),(R Z6308 u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3739,Z7180,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4026 u12 12) u76 76),(R Z7648 u28 28),(R u1 Z45 1)⟩,⟨(R u30 Z1093 30),Z5007,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z5550 u93 93),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u121 Z2958 121),Z6652,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4554,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),(R Z5171 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2239,(R Z5770 u117 117),Z2239,Z2239⟩,⟨Z3323,Z6810,Z3323,Z3323⟩⟩,⟨⟨Z605,(R (R (R Z4797 u12 12) u76 76) u90 90),Z605,Z605⟩,⟨(R Z1579 u15 15),Z5310,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2437,Z6080,Z2437,Z2437⟩,⟨Z3550,Z6985,Z3550,Z3550⟩⟩,⟨⟨Z875,(R (R Z4917 u84 84) u117 117),Z875,Z875⟩,⟨Z1788,(R Z5395 u90 90),Z1788,Z1788⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6374,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,⟨Z3782,(R Z7254 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4108 u117 117),(R Z7748 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),Z5035,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2125 121),(R (R Z5581 u93 93) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3030 57),Z6727,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4706,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1370,(R Z5203 u90 90),Z1370,Z1370⟩,⟨Z2271,(R Z5833 u117 117),Z2271,Z2271⟩,⟨Z3376,(R Z6841 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z653,(R (R Z4830 u12 12) u76 76),Z653,Z653⟩,⟨(R u30 Z1609 30),(R (R Z5332 u90 90) u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u104 Z2482 104),Z6168,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3645,Z7061,Z3645,Z3645⟩⟩,⟨⟨Z919,(R (R Z4938 u90 90) u93 93),Z919,Z919⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5423 u93 93),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2827,Z6440,Z2827,Z2827⟩,⟨Z3829,(R Z7404 u80 80),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R Z7512 u28 28),(R u1 Z16 1)⟩,⟨Z982,(R Z4962 u117 117),Z982,Z982⟩,⟨Z1931,(R Z5499 u117 117),Z1931,Z1931⟩,⟨(R (R Z2875 u103 103) u117 117),Z6532,(R (R Z2875 u103 103) u117 117),(R (R Z2875 u103 103) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4206 u100 100),Z7829,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R (R (R Z5074 u84 84) u90 90) u93 93),Z1182,Z1182⟩,⟨Z2185,Z5646,Z2185,Z2185⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6751,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z436,(R (R (R Z4762 u12 12) u76 76) u84 84),Z436,Z436⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5236,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2347,Z5988,Z2347,Z2347⟩,⟨Z3445,Z6887,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4867 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R (R Z5355 u90 90) u100 100),Z1712,Z1712⟩,⟨(R u116 Z2598 116),Z6252,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3710,Z7141,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3990 u12 12) u76 76),(R Z7593 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4991 u100 100),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1968,(R (R Z5523 u93 93) u100 100),Z1968,Z1968⟩,⟨(R u57 Z2940 57),Z6604,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z291,(R Z4390 u93 93),Z291,Z291⟩,⟨Z1222,(R (R Z5107 u84 84) u93 93),Z1222,Z1222⟩,⟨Z2223,(R Z5691 u100 100),Z2223,Z2223⟩,⟨Z3255,(R Z6786 u80 80),Z3255,Z3255⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1553,Z5283,Z1553,Z1553⟩,⟨Z2413,Z6036,Z2413,Z2413⟩,⟨Z3506,Z6924,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,(R Z5374 u90 90),Z1758,Z1758⟩,⟨(R u116 Z2648 116),(R Z6322 u80 80),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3756,(R Z7198 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4046 u12 12) u76 76),(R Z7690 u28 28),(R u65 Z65 65)⟩,⟨Z1109,Z5012,Z1109,Z1109⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R (R Z5562 u93 93) u117 117),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u121 Z2962 121),Z6700,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4602,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5187 u84 84) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2243,Z5788,Z2243,Z2243⟩,⟨Z3333,Z6817,Z3333,Z3333⟩⟩,⟨⟨(R Z620 u15 15),(R (R (R (R Z4814 u12 12) u76 76) u93 93) u100 100),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1588,(R Z5316 u90 90),Z1588,Z1588⟩,⟨(R Z2448 u103 103),Z6108,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3579,Z7009,Z3579,Z3579⟩⟩,⟨⟨Z885,(R Z4923 u93 93),Z885,Z885⟩,⟨Z1805,(R Z5401 u90 90),Z1805,Z1805⟩,⟨(R (R Z2741 u54 54) u61 61),Z6400,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3789,Z7269,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4124 u84 84),(R Z7763 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),Z5050,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2145,(R Z5588 u100 100),Z2145,Z2145⟩,⟨(R u57 Z3034 57),Z6732,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1375,(R Z5207 u90 90),Z1375,Z1375⟩,⟨(R (R Z2290 u76 76) u100 100),Z5845,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3384,Z6852,Z3384,Z3384⟩⟩,⟨⟨(R u30 Z660 30),(R (R (R Z4840 u12 12) u76 76) u100 100),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2507,Z6184,Z2507,Z2507⟩,⟨Z3654,(R Z7075 u80 80),Z3654,Z3654⟩⟩,⟨⟨Z938,(R Z4942 u90 90),Z938,Z938⟩,⟨Z1876,(R Z5428 u93 93),Z1876,Z1876⟩,⟨Z2831,Z6460,Z2831,Z2831⟩,⟨Z3835,(R Z7419 u80 80),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3899,(R Z7527 u28 28),(R u65 Z20 65)⟩,⟨Z1025,(R Z4968 u93 93),Z1025,Z1025⟩,⟨(R u104 Z1951 104),Z5507,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z6548 u28 28),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4260 u90 90) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1195,(R (R Z5079 u84 84) u90 90),Z1195,Z1195⟩,⟨Z2189,Z5651,Z2189,Z2189⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6757,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4768 u12 12) u76 76) u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1461,Z5240,Z1461,Z1461⟩,⟨(R u126 Z2384 126),Z5998,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,(R Z6891 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z773,(R (R Z4874 u12 12) u76 76),Z773,Z773⟩,⟨Z1723,(R (R Z5360 u90 90) u100 100),Z1723,Z1723⟩,⟨Z2632,Z6266,Z2632,Z2632⟩,⟨Z3719,Z7149,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4003 u12 12) u76 76) u100 100),Z7606,(R u1 Z36 1)⟩,⟨Z1077,(R Z4995 u100 100),Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R (R Z5530 u93 93) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),Z6628,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z296,(R (R Z4405 u93 93) u117 117),Z296,Z296⟩,⟨(R Z1229 u84 84),(R (R Z5114 u84 84) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2230,Z5714,Z2230,Z2230⟩,⟨(R Z3260 u128 128),Z6794,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z531,(R (R (R Z4789 u12 12) u76 76) u90 90),Z531,Z531⟩,⟨Z1558,(R Z5288 u117 117),Z1558,Z1558⟩,⟨(R Z2425 u15 15),Z6052,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3521,(R Z6938 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4905 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u100 100),(R Z5380 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2658,(R Z6340 u80 80),Z2658,Z2658⟩,⟨Z3760,Z7219,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4068 u93 93),Z7709,(R u65 Z69 65)⟩,⟨Z1121,Z5019,Z1121,Z1121⟩,⟨(R u57 Z2093 57),(R Z5567 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6715,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4632,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1352,(R Z5195 u90 90),Z1352,Z1352⟩,⟨Z2248,Z5800,Z2248,Z2248⟩,⟨Z3351,Z6826,Z3351,Z3351⟩⟩,⟨⟨Z629,(R (R (R Z4818 u12 12) u76 76) u93 93),Z629,Z629⟩,⟨(R Z1600 u93 93),(R Z5322 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2453 u103 103),Z6124,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3610,Z7026,Z3610,Z3610⟩⟩,⟨⟨Z909,Z4928,Z909,Z909⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5410 u90 90),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u126 Z2809 126),(R Z6412 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3806,(R (R Z7297 u28 28) u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4136 u84 84) u93 93),Z7778,(R Z162 u12 12)⟩,⟨(R u7 Z1149 7),Z5055,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2160 u58 58),Z5610,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3048 121),Z6737,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1387,(R Z5222 u93 93),Z1387,Z1387⟩,⟨Z2295,(R Z5871 u117 117),Z2295,Z2295⟩,⟨Z3390,Z6860,Z3390,Z3390⟩⟩,⟨⟨(R u30 Z669 30),(R (R (R Z4846 u12 12) u76 76) u100 100),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u1 Z1663 1),(R (R Z5340 u90 90) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2522 57),Z6200,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3663,Z7092,Z3663,Z3663⟩⟩,⟨⟨Z943,(R Z4947 u90 90),Z943,Z943⟩,⟨Z1888,(R Z5439 u117 117),Z1888,Z1888⟩,⟨Z2837,Z6480,Z2837,Z2837⟩,⟨Z3859,(R Z7437 u80 80),Z3859,Z3859⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45102 ok45102)
