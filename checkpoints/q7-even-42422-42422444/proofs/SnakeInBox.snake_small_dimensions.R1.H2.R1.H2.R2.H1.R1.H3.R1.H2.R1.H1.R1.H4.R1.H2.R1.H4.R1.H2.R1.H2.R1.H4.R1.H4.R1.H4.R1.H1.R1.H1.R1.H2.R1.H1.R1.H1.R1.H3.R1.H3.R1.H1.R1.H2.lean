import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s23545 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8053850136) (lf 90117) (lf 90117)) (node (lf 783720904639398026) (lf 1130522262853320712) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 118211661586583) (lf 909815092638990368) (lf 118211661586583) (lf 118211661586583)) (lf 3211543)) (node (node (lf 1269899) (lf 981879282807029804) (lf 1269899) (lf 1269899)) (node (lf 34638576050203) (lf 1130507971215212582) (lf 34638576050203) (lf 34638576050203)) (lf 14832738461) (lf 3490139)) (node (node (lf 10182728842672787832836) (lf 119853210615872) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 127007083520195) (lf 74773770174472) (lf 127007083520195) (lf 127007083520195)) (lf 66528037642341) (lf 954848892238331932)) (node (node (lf 4228112407) (lf 1026937269984690260) (lf 4228112407) (lf 4228112407)) (node (lf 1695943) (lf 720658405899026452) (lf 1695943) (lf 1695943)) (lf 2056439) (lf 1026940571136852058))) (node (node (node (lf 1138823) (lf 8412490002516081475612) (lf 1138823) (lf 1138823)) (node (lf 15906250925) (lf 137998105378828) (lf 15906250925) (lf 15906250925)) (node (lf 66526426882121) (lf 1071953475720249392) (lf 66526426882121) (lf 66526426882121)) (lf 3260711)) (node (node (lf 7527046280383705464964) (lf 112161729380396) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35738356162593) (lf 1130507971886301232) (lf 35738356162593) (lf 35738356162593)) (lf 53332690018337) (lf 3441003)) (node (node (lf 48930482233367) (lf 7896161336625625464904) (lf 48930482233367) (lf 48930482233367)) (node (lf 57730333745221) (lf 7305658325498614562824) (lf 57730333745221) (lf 57730333745221)) (lf 1941613) (lf 981879286095626284)) (node (node (lf 53328528777241) (lf 126458199326806) (lf 53328528777241) (lf 53328528777241)) (node (lf 131955221430472) (lf 891800691847462932) (lf 131955221430472) (lf 131955221430472)) (lf 13872496543863466164312) (lf 15435874315))) (node (node (node (lf 9463472261) (lf 85769021030428) (lf 9463472261) (lf 9463472261)) (node (lf 16040468655) (lf 1130496975025029142) (lf 16040468655) (lf 16040468655)) (lf 119311374647496) (lf 3350935)) (node (node (lf 1695879) (lf 1080958476622889004) (lf 1695879) (lf 1695879)) (node (lf 15235375299) (lf 1130514570298343492) (lf 15235375299) (lf 15235375299)) (lf 107598678076773038304280644) (lf 3473785)) (node (node (lf 85232590957989897410068490) (lf 125357748158536) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 50032947060803) (lf 999873891047030792) (lf 50032947060803) (lf 50032947060803)) (lf 15906480301) (lf 1105978)) (node (node (lf 1368227) (lf 983136) (lf 1368227) (lf 1368227)) (node (lf 14430134419) (lf 130849266532372) (lf 14430134419) (lf 14430134419)) (lf 2105565) (lf 94562295316504))) (node (node (node (lf 4899020805) (lf 954848890963263516) (lf 4899020805) (lf 4899020805)) (node (lf 132503030833297) (lf 1130514567479771162) (lf 132503030833297) (lf 132503030833297)) (lf 1810525) (lf 3342667)) (node (node (lf 10805715081) (lf 981902372551442490) (lf 10805715081) (lf 10805715081)) (node (lf 125907571875973) (lf 630578715964833800) (lf 125907571875973) (lf 125907571875973)) (lf 135805726941383) (lf 109960223064088)) (node (node (lf 33537319477261) (lf 1035940071327137868) (lf 33537319477261) (lf 33537319477261)) (node (lf 14832738507) (lf 5903651734897633214476) (lf 14832738507) (lf 14832738507)) (lf 62129856913457) (lf 981896878281670732)) (node (node (lf 1035923583015338118) (lf 983146) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1761367) (lf 7969714100451206758426) (lf 1761367) (lf 1761367)) (lf 3260681) (lf 109957605818392)))) (node (node (node (node (lf 155659) (lf 15301640216) (lf 155659) (lf 155659)) (node (lf 95668988559498) (lf 137998104690700) (lf 95668988559498) (lf 95668988559498)) (node (lf 9076798002144061571222) (lf 7969786164642314584102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326231)) (node (node (lf 42334217805837) (lf 94564442964012) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094124061) (lf 1130525563401519142) (lf 4094124061) (lf 4094124061)) (lf 53332690034767) (lf 3375457)) (node (node (lf 84023517438318590189256710) (lf 786496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7896134315035445444742) (lf 7231799291609604079624) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8121032805) (lf 1035913685262712860)) (node (node (lf 10805829783) (lf 1026937270387376212) (lf 10805829783) (lf 10805829783)) (node (lf 14966972619) (lf 82470351585300) (lf 14966972619) (lf 14966972619)) (lf 2056403) (lf 14630838362))) (node (node (node (lf 1204363) (lf 85766202408988) (lf 1204363) (lf 1204363)) (node (lf 3288719399) (lf 137999446966292) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769429) (lf 7969885260326791331908) (lf 66526963769429) (lf 66526963769429)) (lf 3522857)) (node (node (lf 647185) (lf 8043744281021662281772) (lf 647185) (lf 647185)) (node (lf 1597507) (lf 1130525564072607792) (lf 1597507) (lf 1597507)) (lf 1859683) (lf 3285391)) (node (node (lf 48929945329673) (lf 963880277863219272) (lf 48929945329673) (lf 48929945329673)) (node (lf 12101532535098123534344) (lf 792708308187611144) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 7315742765) (lf 94567329103916)) (node (node (lf 53330676293657) (lf 14630518874) (lf 53330676293657) (lf 53330676293657)) (node (lf 131955221397648) (lf 891803990382395412) (lf 131955221397648) (lf 131955221397648)) (lf 2056315) (lf 16107044875))) (node (node (node (lf 13221601413) (lf 7822320292945868685340) (lf 13221601413) (lf 13221601413)) (node (lf 12819226791) (lf 1130512368188047382) (lf 12819226791) (lf 12819226791)) (lf 52232909840411) (lf 3522881)) (node (node (lf 7600842271574581133446) (lf 112155286831162) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 42336097181701) (lf 1130514570432561222) (lf 42336097181701) (lf 42336097181701)) (lf 13134604257418583777348) (lf 3219847)) (node (node (lf 711654513434574986) (lf 13422641224) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 99739700883462732043010058) (lf 747674506507747340) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 61030076833871) (lf 524295)) (node (node (lf 15235080355) (lf 1080989262411546724) (lf 15235080355) (lf 15235080355)) (node (lf 1744981) (lf 7305658333195195957270) (lf 1744981) (lf 1744981)) (lf 3187075) (lf 94566053412888))) (node (node (node (lf 79791760533807327459983364) (lf 119857237147676) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 131953275027600) (lf 1130494776672829472) (lf 131953275027600) (lf 131953275027600)) (lf 6241869853) (lf 3457357)) (node (node (lf 1319057) (lf 786490) (lf 1319057) (lf 1319057)) (node (lf 8412670172896167502018) (lf 7305541231908302716936) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1108016365720846534) (lf 117656804573208)) (node (node (lf 87971467575436) (lf 1026932872340865100) (lf 87971467575436) (lf 87971467575436)) (node (lf 13758931085) (lf 7969687071156861091852) (lf 13758931085) (lf 13758931085)) (lf 17248952559) (lf 112159515148364)) (node (node (lf 7046832137) (lf 1130480481410842632) (lf 7046832137) (lf 7046832137)) (node (lf 65427317907527) (lf 972862188887408666) (lf 65427317907527) (lf 65427317907527)) (lf 3260685) (lf 963886874261880856)))) (node (node (node (node (lf 548883) (lf 868376) (lf 548883) (lf 548883)) (node (lf 33538393350157) (lf 1130494775330652172) (lf 33538393350157) (lf 33538393350157)) (node (lf 1777753) (lf 8191327237512327004198) (lf 1777753) (lf 1777753)) (lf 3277083)) (node (node (lf 81000834017453136398098442) (lf 7527172396562072010796) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1564735) (lf 1130507971483648042) (lf 1564735) (lf 1564735)) (lf 122610245099679) (lf 3490145)) (node (node (lf 10671546515) (lf 131949449314368) (lf 10671546515) (lf 10671546515)) (node (lf 8486466157489704943750) (lf 5903651732698609958920) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8121032777) (lf 10469212167)) (node (node (lf 12819095707) (lf 131955623329876) (lf 12819095707) (lf 12819095707)) (node (lf 16040845519) (lf 855768595756695572) (lf 16040845519) (lf 16040845519)) (lf 958565) (lf 1106016))) (node (node (node (lf 1597587) (lf 981870486714007580) (lf 1597587) (lf 1597587)) (node (lf 4228243499) (lf 138001460477972) (lf 4228243499) (lf 4228243499)) (node (lf 66526426865689) (lf 972886378143219782) (lf 66526426865689) (lf 66526426865689)) (lf 3326251)) (node (node (lf 1302673) (lf 11543511084) (lf 1302673) (lf 1302673)) (node (lf 13356277955) (lf 1130511271360757822) (lf 13356277955) (lf 13356277955)) (lf 15504023779) (lf 3457393)) (node (node (lf 32437539397651) (lf 981894677983346760) (lf 32437539397651) (lf 32437539397651)) (node (lf 119310502125705) (lf 7969876220142187741192) (lf 119310502125705) (lf 119310502125705)) (lf 7315693645) (lf 112159514787898)) (node (node (lf 88521290514576) (lf 14630600794) (lf 88521290514576) (lf 88521290514576)) (node (lf 6107603027) (lf 891820483057057812) (lf 6107603027) (lf 6107603027)) (lf 2056411) (lf 85766202163224))) (node (node (node (lf 188423) (lf 7822338307344378200092) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 1130534358420930582) (lf 1450033) (lf 1450033)) (lf 121510733439131) (lf 3211591)) (node (node (lf 3288473613) (lf 7114063930) (lf 3288473613) (lf 3288473613)) (node (lf 125907571876035) (lf 1130522267282505802) (lf 125907571876035) (lf 125907571876035)) (lf 1892455) (lf 3441021)) (node (node (lf 981871590588432522) (lf 8412670172889455689804) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8043708269824413548682) (lf 882782497342128140) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 13503521126143398363182) (lf 963880280480464968)) (node (node (lf 1417349) (lf 131956697071716) (lf 1417349) (lf 1417349)) (node (lf 121510599237843) (lf 891795196571336726) (lf 121510599237843) (lf 121510599237843)) (lf 3260675) (lf 475160))) (node (node (node (lf 109960357789828) (lf 1026906484061798428) (lf 109960357789828) (lf 109960357789828)) (node (lf 2023615) (lf 1130511269347491872) (lf 2023615) (lf 2023615)) (lf 6241820749) (lf 3490133)) (node (node (lf 1812111379) (lf 868410) (lf 1812111379) (lf 1812111379)) (node (lf 8412670172895966150788) (lf 720650709317615624) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1108016365720617126) (lf 9328918552)) (node (node (lf 120957017759884) (lf 1080976068272013388) (lf 120957017759884) (lf 120957017759884)) (node (lf 1695823) (lf 7453205258689818394636) (lf 1695823) (lf 1695823)) (lf 1153054011731837104) (lf 1035944471588290644)) (node (node (lf 162734700625928) (lf 1130491476527284232) (lf 162734700625928) (lf 162734700625928)) (node (lf 103367511405016791359471638) (lf 7969759139746015428640) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3244303) (lf 116556286296088)))) (node (node (node (node (lf 1138821) (lf 774704902110019612) (lf 1138821) (lf 1138821)) (node (lf 11879686315) (lf 1130511268005314572) (lf 11879686315) (lf 11879686315)) (node (lf 48934106603545) (lf 972870984980430890) (lf 48934106603545) (lf 48934106603545)) (lf 3244321)) (node (node (lf 112710479093893) (lf 918828888426643500) (lf 112710479093893) (lf 112710479093893)) (node (lf 1432179320012783646) (lf 1130522265135022122) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 122610177917086) (lf 3457381)) (node (node (lf 18143619768341) (lf 8412634141893413404744) (lf 18143619768341) (lf 18143619768341)) (node (lf 40136939708425) (lf 7305631303900850290696) (lf 40136939708425) (lf 40136939708425)) (lf 109412288176133265261609034) (lf 94567328596012)) (node (node (lf 14966841503) (lf 117654858498134) (lf 14966841503) (lf 14966841503)) (node (lf 16174915785) (lf 765699900402040852) (lf 16174915785) (lf 16174915785)) (lf 8121147479) (lf 1080989264223535204))) (node (node (node (lf 1409359877) (lf 954848888547180572) (lf 1409359877) (lf 1409359877)) (node (lf 7449600047) (lf 138004682096660) (lf 7449600047) (lf 7449600047)) (node (lf 66526426767385) (lf 8781650096957661364312) (lf 66526426767385) (lf 66526426767385)) (lf 3359035)) (node (node (lf 1433739) (lf 126455380754476) (lf 1433739) (lf 1433739)) (node (lf 13624729795) (lf 1130525565012131902) (lf 13624729795) (lf 13624729795)) (lf 15504007331) (lf 3375481)) (node (node (lf 50031738707987) (lf 8486529204579442917448) (lf 50031738707987) (lf 50031738707987)) (node (lf 14564270217) (lf 891787499989942280) (lf 14564270217) (lf 14564270217)) (lf 16175177933) (lf 125353654517818)) (node (node (lf 10805821584) (lf 15301640288) (lf 10805821584) (lf 10805821584)) (node (lf 14295916739) (lf 999917870841004052) (lf 14295916739) (lf 14295916739)) (lf 14020074998952721350716) (lf 85769020735512))) (node (node (node (lf 1237127) (lf 918820093004709916) (lf 1237127) (lf 1237127)) (node (lf 62126769446957) (lf 1130500273828397082) (lf 62126769446957) (lf 62126769446957)) (lf 9224371956933029675162) (lf 3457353)) (node (node (lf 9731940489) (lf 13422362682) (lf 9731940489) (lf 9731940489)) (node (lf 117111747322053) (lf 1130525566756962392) (lf 117111747322053) (lf 117111747322053)) (lf 61029808136231) (lf 3383707)) (node (node (lf 33537319477275) (lf 117661435084876) (lf 33537319477275) (lf 33537319477275)) (node (lf 1679437) (lf 999876089398591500) (lf 1679437) (lf 1679437)) (lf 131957436235950) (lf 109960491696200)) (node (node (lf 1368103) (lf 131956831289446) (lf 1368103) (lf 1368103)) (node (lf 120960776315090) (lf 6272613645666841002010) (lf 120960776315090) (lf 120960776315090)) (lf 3482023) (lf 126450682822680))) (node (node (node (lf 221195) (lf 10469851164) (lf 221195) (lf 221195)) (node (lf 12819161239) (lf 137999447556128) (lf 12819161239) (lf 12819161239)) (lf 14832853197) (lf 3359067)) (node (node (lf 14161207443) (lf 13422362688) (lf 14161207443) (lf 14161207443)) (node (lf 98530627489893313900199942) (lf 891787497707831304) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584161895) (lf 1105944)) (node (node (lf 4228128799) (lf 963886874932985940) (lf 4228128799) (lf 4228128799)) (node (lf 6375989319) (lf 7453250294686092181516) (lf 6375989319) (lf 6375989319)) (lf 974899) (lf 117656804655190)) (node (node (lf 90067113590792198824411146) (lf 1130507969201946632) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 135804250415303) (lf 7969876233336327274528) (lf 135804250415303) (lf 135804250415303)) (lf 3178773) (lf 14362001432))))) (node (node (node (node (node (lf 155653) (lf 786456) (lf 155653) (lf 155653)) (node (lf 783720904639398026) (lf 1130525561388253192) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 122609976533143) (lf 8191327234213792120864) (lf 122609976533143) (lf 122609976533143)) (lf 3227927)) (node (node (lf 1400971) (lf 1026915279751823404) (lf 1400971) (lf 1400971)) (node (lf 94905178124558541550665754) (lf 1130511269750145062) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 995415378645057692) (lf 3244383)) (node (node (lf 83418980732527781374738436) (lf 14630469696) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 127008023060679) (lf 5903633718300100444168) (lf 127008023060679) (lf 127008023060679)) (lf 62129454227529) (lf 981870490002604060)) (node (node (lf 6375596055) (lf 1035944469373648980) (lf 6375596055) (lf 6375596055)) (node (lf 1827023) (lf 792716001010696212) (lf 1827023) (lf 1827023)) (lf 2023651) (lf 119853881704455))) (node (node (node (lf 1204359) (lf 774704904928591900) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907596) (lf 1130534357749841932) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48934106505241) (lf 891817186803892286) (lf 48934106505241) (lf 48934106505241)) (lf 3309863)) (node (node (lf 7527046286980976582794) (lf 954857685445673004) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35738221944865) (lf 1130511270421233712) (lf 35738221944865) (lf 35738221944865)) (lf 1585320401457348696) (lf 3457387)) (node (node (lf 48929945346057) (lf 954873078608461896) (lf 48929945346057) (lf 48929945346057)) (node (lf 48933166948361) (lf 7969741112153366380552) (lf 48933166948361) (lf 48933166948361)) (lf 7584194667) (lf 94567328907308)) (node (node (lf 53328528777233) (lf 14362165334) (lf 53328528777233) (lf 53328528777233)) (node (lf 113263389507728) (lf 972865486348091412) (lf 113263389507728) (lf 113263389507728)) (lf 1693419988264583272) (lf 131950724382826))) (node (node (node (lf 1122437) (lf 85769960554524) (lf 1122437) (lf 1122437)) (node (lf 11745452199) (lf 1130500273559961622) (lf 11745452199) (lf 11745452199)) (lf 14564376776) (lf 3408193)) (node (node (lf 1433759) (lf 131952938975276) (lf 1433759) (lf 1433759)) (node (lf 1613893) (lf 1130525565414785092) (lf 1613893) (lf 1613893)) (lf 13134604257418583777378) (lf 3506553)) (node (node (lf 87421711769747) (lf 1035937873511891016) (lf 87421711769747) (lf 87421711769747)) (node (lf 58829979623499) (lf 675616911396077580) (lf 58829979623499) (lf 58829979623499)) (lf 1957999) (lf 1138746)) (node (node (lf 1400995) (lf 8855473108646722584676) (lf 1400995) (lf 1400995)) (node (lf 14698569923) (lf 6493974572352735019030) (lf 14698569923) (lf 14698569923)) (lf 1941725) (lf 954857684640038936))) (node (node (node (lf 1677860873) (lf 116558702215196) (lf 1677860873) (lf 1677860873)) (node (lf 97318457409680) (lf 1130525562596212762) (lf 97318457409680) (lf 97318457409680)) (lf 6510321755) (lf 3375437)) (node (node (lf 11879456905) (lf 14362001466) (lf 11879456905) (lf 11879456905)) (node (lf 125908377247941) (lf 5534653800828964536328) (lf 125908377247941) (lf 125908377247941)) (lf 135805726941351) (lf 109960491499544)) (node (node (lf 51129505521677) (lf 112157300359244) (lf 51129505521677) (lf 51129505521677)) (node (lf 13758980237) (lf 6272586616372495335436) (lf 13758980237) (lf 13758980237)) (lf 1657386792662171752) (lf 112159514951756)) (node (node (lf 3288653833) (lf 16107110512) (lf 3288653833) (lf 3288653833)) (node (lf 52232775720983) (lf 720660609754202138) (lf 52232775720983) (lf 52232775720983)) (lf 3178765) (lf 13422362648)))) (node (node (node (node (lf 286731) (lf 126450951569432) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 1130485979237498892) (lf 1417261) (lf 1417261)) (node (lf 9076770979996205891734) (lf 7305793449980110340134) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3490073)) (node (node (lf 80999653353768227677749252) (lf 1026915279751872556) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362575917) (lf 137999850209318) (lf 4362575917) (lf 4362575917)) (lf 53332690034719) (lf 3408225)) (node (node (lf 10256777027746147745798) (lf 15301640256) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8486430125394151096454) (lf 7305586267904576503816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7047258185) (lf 1035913685531148316)) (node (node (lf 12819112095) (lf 1026937271326900308) (lf 12819112095) (lf 12819112095)) (node (lf 16040714443) (lf 720660604922314772) (lf 16040714443) (lf 16040714443)) (lf 1859795) (lf 14630871130))) (node (node (node (lf 1335435) (lf 900805692213379100) (lf 1335435) (lf 1335435)) (node (lf 4228259887) (lf 137999849668628) (lf 4228259887) (lf 4228259887)) (node (lf 53332287332377) (lf 891820485338775620) (lf 53332287332377) (lf 53332287332377)) (lf 3195179)) (node (node (lf 81605370723245044590002182) (lf 117659287601196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4765294659) (lf 96765278486576) (lf 4765294659) (lf 4765294659)) (lf 6913040483) (lf 3309935)) (node (node (lf 48930482233353) (lf 963880279473832008) (lf 48930482233353) (lf 48930482233353)) (node (lf 13490512069) (lf 7305766411889671651336) (lf 13490512069) (lf 13490512069)) (lf 7584194661) (lf 11543085067)) (node (node (lf 87045020344130017658339344) (lf 125358956118106) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 131955087179920) (lf 91266444738580) (lf 131955087179920) (lf 131955087179920)) (lf 1007723) (lf 983051))) (node (node (node (lf 1613957) (lf 900805693824106524) (lf 1613957) (lf 1613957)) (node (lf 16040452263) (lf 1130514567211335702) (lf 16040452263) (lf 16040452263)) (lf 104576584825608357357961290) (lf 3547567)) (node (node (lf 1187857) (lf 116553870213178) (lf 1187857) (lf 1187857)) (node (lf 55531042086981) (lf 1130525565549002822) (lf 55531042086981) (lf 55531042086981)) (lf 15369789637) (lf 3375485)) (node (node (lf 8043492070650799079562) (lf 1080973869785677896) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 99740291179273090748661770) (lf 765688905285664780) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 61030076833839) (lf 1105984)) (node (node (lf 15235113123) (lf 125352379498596) (lf 15235113123) (lf 15235113123)) (node (lf 102762974726248130400632900) (lf 747680008495218710) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3195139) (lf 11543085080))) (node (node (node (lf 79174032212100) (lf 1026906483659112476) (lf 79174032212100) (lf 79174032212100)) (node (lf 131953275011216) (lf 1130496975696117792) (lf 131953275011216) (lf 131953275011216)) (lf 6510321749) (lf 3490125)) (node (node (lf 1450129) (lf 15301640250) (lf 1450129) (lf 1450129)) (node (lf 7822338331541218279556) (lf 7969624018563054534664) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1108016365720846502) (lf 117657073008664)) (node (node (lf 120957017759898) (lf 1026932873280389196) (lf 120957017759898) (lf 120957017759898)) (node (lf 14832738445) (lf 6272613637970259607564) (lf 14832738445) (lf 14832738445)) (lf 16175194289) (lf 13690830859)) (node (node (lf 162734700625958) (lf 137997836255240) (lf 162734700625958) (lf 162734700625958)) (node (lf 52232641372183) (lf 6494001599448057430048) (lf 52232641372183) (lf 52232641372183)) (lf 3293453) (lf 116554675683352)))) (node (node (node (node (lf 548899) (lf 16107044888) (lf 548899) (lf 548899)) (node (lf 11068532865974057410602) (lf 1130496974353940492) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 53332287348821) (lf 972868785957175334) (lf 53332287348821) (lf 53332287348821)) (lf 3293467)) (node (node (lf 81000834017453136196747268) (lf 8412616112101741101100) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11732417495893935505438) (lf 1130511270018580522) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 122610177982670) (lf 3514795)) (node (node (lf 14429642899) (lf 16107044928) (lf 14429642899) (lf 14429642899)) (node (lf 1646665) (lf 6125039683181291503624) (lf 1646665) (lf 1646665)) (lf 61030211084363) (lf 10470088732)) (node (node (lf 14966579355) (lf 14228062292) (lf 14966579355) (lf 14966579355)) (node (lf 13893214409) (lf 882790193923571732) (lf 13893214409) (lf 13893214409)) (lf 958549) (lf 786443))) (node (node (node (lf 1597603) (lf 85769020981276) (lf 1597603) (lf 1597603)) (node (lf 7449468971) (lf 138001997414420) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769417) (lf 8191327257303536304202) (lf 66526963769417) (lf 66526963769417)) (lf 3391789)) (node (node (lf 1433745) (lf 1026915280154820652) (lf 1433745) (lf 1433745)) (node (lf 13624713411) (lf 1130512370872401982) (lf 13624713411) (lf 13624713411)) (lf 15369789635) (lf 3482023)) (node (node (lf 50029725442067) (lf 119860189937736) (lf 50029725442067) (lf 50029725442067)) (node (lf 14564270277) (lf 882780300735184904) (lf 14564270277) (lf 14564270277)) (lf 7315693613) (lf 116557561364538)) (node (node (lf 88521290514576) (lf 131956025983066) (lf 88521290514576) (lf 88521290514576)) (node (lf 6107619411) (lf 107759119400980) (lf 6107619411) (lf 6107619411)) (lf 1007725) (lf 900805692213133336))) (node (node (node (lf 319495) (lf 8043699236229295472668) (lf 319495) (lf 319495)) (node (lf 4362477615) (lf 1130491477735243802) (lf 4362477615) (lf 4362477615)) (lf 122610245066907) (lf 3227975)) (node (node (lf 2214731785) (lf 8053588026) (lf 2214731785) (lf 2214731785)) (node (lf 117111747289283) (lf 1130525565817438282) (lf 117111747289283) (lf 117111747289283)) (lf 61029942616135) (lf 3473789)) (node (node (lf 1286173) (lf 8486457149184428113996) (lf 1286173) (lf 1286173)) (node (lf 927853687049044106) (lf 891789696731086860) (lf 927853687049044106) (lf 927853687049044106)) (lf 132507192058063) (lf 963880280748900424)) (node (node (lf 1876141) (lf 15301804132) (lf 1876141) (lf 1876141)) (node (lf 119311307530437) (lf 972859989864153110) (lf 119311307530437) (lf 119311307530437)) (lf 3318163) (lf 117653516058648))) (node (node (node (lf 109960827576454) (lf 125354795368476) (lf 109960827576454) (lf 109960827576454)) (node (lf 1368215) (lf 1130512368859136032) (lf 1368215) (lf 1368215)) (lf 6241820701) (lf 3359063)) (node (node (lf 1812127763) (lf 16107044922) (lf 1812127763) (lf 1812127763)) (node (lf 8412670172896167501956) (lf 747672307484491784) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 9076870067985174806694) (lf 125353654517784)) (node (node (lf 1302559) (lf 112158239965260) (lf 1302559) (lf 1302559)) (node (lf 5302214727) (lf 7969714092754625363980) (lf 5302214727) (lf 5302214727)) (lf 1007735) (lf 1035944471856726100)) (node (node (lf 1400875) (lf 1130494775062216712) (lf 1400875) (lf 1400875)) (node (lf 119311441748167) (lf 7969786161343779700768) (lf 119311441748167) (lf 119311441748167)) (lf 3260687) (lf 14227767320)))) (node (node (node (node (lf 1204357) (lf 7379472334386467536924) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 1130512367516958732) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287348809) (lf 891809490222497840) (lf 53332287348809) (lf 53332287348809)) (lf 3277089)) (node (node (lf 112711552966797) (lf 8412634126500250615852) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819218590) (lf 1130525563669954602) (lf 12819218590) (lf 12819218590)) (lf 122609909481630) (lf 3506533)) (node (node (lf 13745439023113) (lf 918844282260521032) (lf 13745439023113) (lf 13745439023113)) (node (lf 57730333745223) (lf 7453205256490795139080) (lf 57730333745223) (lf 57730333745223)) (lf 109412288176133265261412394) (lf 94567328645164)) (node (node (lf 8191210140627843104918) (lf 117655798022230) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13758963857) (lf 792721498568917012) (lf 13758963857) (lf 13758963857)) (lf 16577781975) (lf 15301640203))) (node (node (node (lf 4630585349) (lf 981870486714056732) (lf 4630585349) (lf 4630585349)) (node (lf 11879702699) (lf 1130488178931875862) (lf 11879702699) (lf 11879702699)) (node (lf 119311441764553) (lf 1071975465952804952) (lf 119311441764553) (lf 119311441764553)) (lf 3244351)) (node (node (lf 1695883) (lf 1080958476085968940) (lf 1695883) (lf 1695883)) (node (lf 14161600707) (lf 138001460822078) (lf 14161600707) (lf 14161600707)) (lf 1035953273856082082) (lf 3408249)) (node (node (lf 85231410240267290920763402) (lf 1026930673317609544) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 972888033719779464) (lf 8191327221019652587528) (lf 972888033719779464) (lf 972888033719779464)) (lf 16175177901) (lf 9329000506)) (node (node (lf 10805805200) (lf 15435874400) (lf 10805805200) (lf 10805805200)) (node (lf 14295916691) (lf 118754235842580) (lf 14295916691) (lf 14295916691)) (lf 2105595) (lf 85769960259608))) (node (node (node (lf 1368199) (lf 112160655638556) (lf 1368199) (lf 1368199)) (node (lf 7583834161) (lf 1130507970409906202) (lf 7583834161) (lf 7583834161)) (lf 9224371956933029609626) (lf 3195211)) (node (node (lf 10805715085) (lf 981896874993221690) (lf 10805715085) (lf 10805715085)) (node (lf 125907840344261) (lf 138003608305758) (lf 125907840344261) (lf 125907840344261)) (lf 131407143526599) (lf 85771235328024)) (node (node (lf 15944730714125) (lf 981896875395989580) (lf 15944730714125) (lf 15944730714125)) (node (lf 12249124504285601153092) (lf 76972793430028) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 131957436039342) (lf 1026930675532202056)) (node (node (lf 10847144907794593103878) (lf 15436021862) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118761551708356) (lf 7010483408616565243930) (lf 118761551708356) (lf 118761551708356)) (lf 3514795) (lf 7114063896))) (node (node (node (lf 352267) (lf 10469965852) (lf 352267) (lf 352267)) (node (lf 135252682260630) (lf 1130534359092019232) (lf 135252682260630) (lf 135252682260630)) (lf 14832853149) (lf 3391835)) (node (node (lf 14161240211) (lf 13690830912) (lf 14161240211) (lf 14161240211)) (node (lf 98531217785703672605851654) (lf 909801896485748744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66527500755017) (lf 85771235573788)) (node (node (lf 2080595991) (lf 963886876543598676) (lf 2080595991) (lf 2080595991)) (node (lf 7449731143) (lf 7305793435686459179020) (lf 7449731143) (lf 7449731143)) (lf 1007715) (lf 1035945568885194763)) (node (node (lf 90068884478223274941366282) (lf 1130511267736879112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311441649815) (lf 882793494874718240) (lf 119311441649815) (lf 119311441649815)) (lf 3195157) (lf 14630469656))))) (node (node (node (node (node (lf 286725) (lf 125351439925272) (lf 286725) (lf 286725)) (node (lf 95669055742090) (lf 137997836943368) (lf 95669055742090) (lf 95669055742090)) (node (lf 9076798002144061571270) (lf 972865487422292000) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277079)) (node (node (lf 1663115) (lf 11543199788) (lf 1663115) (lf 1663115)) (node (lf 4362575931) (lf 1130512369261789222) (lf 4362575931) (lf 4362575931)) (lf 1826911) (lf 3277151)) (node (node (lf 1237015) (lf 125351037239360) (lf 1237015) (lf 1237015)) (node (lf 127008023044291) (lf 6124994647185017716744) (lf 127008023044291) (lf 127008023044291)) (lf 7584161893) (lf 85771235885084)) (node (node (lf 6375858207) (lf 116556286394452) (lf 6375858207) (lf 6375858207)) (node (lf 1958095) (lf 891795194289242132) (lf 1958095) (lf 1958095)) (lf 2023635) (lf 119856096428122))) (node (node (node (lf 1335431) (lf 8855211860285916020764) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 137998775795732) (lf 1433647) (lf 1433647)) (node (lf 66526426882073) (lf 972881980096708670) (lf 66526426882073) (lf 66526426882073)) (lf 3424553)) (node (node (lf 7527046286980775231620) (lf 954857687056285740) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1441187619047702576) (lf 1130512369932877872) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 12986944728738600517664) (lf 3506539)) (node (node (lf 18143619751945) (lf 954873080219074632) (lf 18143619751945) (lf 18143619751945)) (node (lf 57729259970569) (lf 7305676339897124077576) (lf 57729259970569) (lf 57729259970569)) (lf 7315742821) (lf 94567328989228)) (node (node (lf 53330676293661) (lf 14362280022) (lf 53330676293661) (lf 53330676293661)) (node (lf 1080977173958426768) (lf 87967909806100) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 1693419988264583256) (lf 9329115242))) (node (node (node (lf 13221568645) (lf 10469507100) (lf 13221568645) (lf 13221568645)) (node (lf 12819226795) (lf 1130507970141470742) (lf 12819226795) (lf 12819226795)) (lf 14564360392) (lf 3440961)) (node (node (lf 1695903) (lf 11543707692) (lf 1695903) (lf 1695903)) (node (lf 42336097181763) (lf 138001863475268) (lf 42336097181763) (lf 42336097181763)) (lf 13134604255219359170628) (lf 3539321)) (node (node (lf 120407194837147) (lf 126457259802696) (lf 120407194837147) (lf 120407194837147)) (node (lf 58829979639883) (lf 693631310173995020) (lf 58829979639883) (lf 58829979639883)) (lf 62129856929895) (lf 125353654517824)) (node (node (lf 1859747) (lf 1035953266674679908) (lf 1859747) (lf 1859747)) (node (lf 14698569875) (lf 7969714098252183502870) (lf 14698569875) (lf 14698569875)) (lf 140754267504860) (lf 981879282806915096))) (node (node (node (lf 40133852274697) (lf 117658213859356) (lf 40133852274697) (lf 40133852274697)) (node (lf 131953275027628) (lf 137999044902938) (lf 131953275027628) (lf 131953275027628)) (lf 6241869909) (lf 3391821)) (node (node (lf 1187977) (lf 119853881704506) (lf 1187977) (lf 1187977)) (node (lf 117111747289221) (lf 5682227753418909384712) (lf 117111747289221) (lf 117111747289221)) (lf 131407143297191) (lf 112159514787864)) (node (node (lf 85837127663781805736280084) (lf 112158239883340) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14832738501) (lf 7010456379322219577356) (lf 14832738501) (lf 14832738501)) (lf 1657386792527921200) (lf 1026932874555457612)) (node (node (lf 7046832167) (lf 137999850315814) (lf 7046832167) (lf 7046832167)) (node (lf 52232641470535) (lf 7305793443383040573466) (lf 52232641470535) (lf 52232641470535)) (lf 3195149) (lf 112157300195352)))) (node (node (node (node (lf 548875) (lf 15435874328) (lf 548875) (lf 548875)) (node (lf 26941055131661) (lf 1130488178260787212) (lf 26941055131661) (lf 26941055131661)) (node (lf 9076798002144061472918) (lf 7969885243834116915238) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195163)) (node (node (lf 81000833945388945089052676) (lf 94566053576748) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362575901) (lf 1130534359494672422) (lf 4362575901) (lf 4362575901)) (lf 12913153249393756454942) (lf 3440993)) (node (node (lf 10256777031044749778950) (lf 15435874368) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8486466154191170060422) (lf 7969669054559328321544) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8121098345) (lf 1080949681804935196)) (node (node (lf 14966595743) (lf 125358553464916) (lf 14966595743) (lf 14966595743)) (node (lf 14966972615) (lf 747682203089190932) (lf 14966972615) (lf 14966972615)) (lf 137455464104146) (lf 9329000544))) (node (node (node (lf 1597579) (lf 918820090991296540) (lf 1597579) (lf 1597579)) (node (lf 7449485359) (lf 138000118136852) (lf 7449485359) (lf 7449485359)) (node (lf 66526426865737) (lf 972885278631592004) (lf 66526426865737) (lf 66526426865737)) (lf 3260715)) (node (node (lf 1187979) (lf 119858310889516) (lf 1187979) (lf 1187979)) (node (lf 5033730115) (lf 138000521297968) (lf 5033730115) (lf 5033730115)) (lf 7181475939) (lf 3342703)) (node (node (lf 10330573015638421454856) (lf 117661166649416) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 14564270279) (lf 855758702970912776) (lf 14564270279) (lf 14564270279)) (lf 7584194637) (lf 9328656442)) (node (node (lf 87046200935750735069642768) (lf 1035947768177016922) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1728595) (lf 93465468026900) (lf 1728595) (lf 1728595)) (lf 1007707) (lf 1138808))) (node (node (node (lf 1105927) (lf 900805695434719260) (lf 1105927) (lf 1105927)) (node (lf 16040583343) (lf 1130525562327777302) (lf 16040583343) (lf 16040583343)) (lf 104576584825608357357961242) (lf 3178821)) (node (node (lf 1140957193) (lf 119852807749690) (lf 1140957193) (lf 1140957193)) (node (lf 97926681079912863791333380) (lf 138001997692998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906676933) (lf 3391869)) (node (node (lf 981871590655615114) (lf 13422755912) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 99740291233317385855918090) (lf 792710503452540940) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 110620845065368920025317422) (lf 524299)) (node (node (lf 1417379) (lf 15301689444) (lf 1417379) (lf 1417379)) (node (lf 102762974726248130400632852) (lf 7305793441184017317910) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3219847) (lf 4295442456))) (node (node (node (lf 900799099506311300) (lf 85769021292572) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1564839) (lf 1130500274231050272) (lf 1564839) (lf 1564839)) (lf 6510321741) (lf 3391829)) (node (node (lf 1204243) (lf 126450951569466) (lf 1204243) (lf 1204243)) (node (lf 8412634141899923931268) (lf 675614712372822024) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1071983720075411622) (lf 119856096296984)) (node (node (lf 990879889489084556) (lf 125358016593996) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15906480269) (lf 7010483400919983849484) (lf 15906480269) (lf 15906480269)) (lf 16175177905) (lf 116557561462868)) (node (node (lf 162734700544008) (lf 1130485978969063432) (lf 162734700544008) (lf 162734700544008)) (node (lf 65427317907479) (lf 7305658338692754096160) (lf 65427317907479) (lf 65427317907479)) (lf 3162383) (lf 1026937269984591896)))) (node (node (node (node (lf 77978150488493595035746308) (lf 983064) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651596) (lf 1130500272888872972) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48934106603593) (lf 909820590197129258) (lf 48934106603593) (lf 48934106603593)) (lf 3440925)) (node (node (lf 112710479126669) (lf 109962706092076) (lf 112710479126669) (lf 112710479126669)) (node (lf 11732417495893935505438) (lf 1130512369530224682) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1004422578034032798) (lf 3391845)) (node (node (lf 14429708439) (lf 983104) (lf 14429708439) (lf 14429708439)) (node (lf 48933166964805) (lf 6493974564656153624584) (lf 48933166964805) (lf 48933166964805)) (lf 61030076801099) (lf 10469212171)) (node (node (lf 12819095703) (lf 981902373625217110) (lf 12819095703) (lf 12819095703)) (node (lf 16174932173) (lf 972862187813158932) (lf 16174932173) (lf 16174932173)) (lf 2023543) (lf 1035953267681312868))) (node (node (node (lf 7158066364012550996100) (lf 85769960505372) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228243495) (lf 138002265882644) (lf 4228243495) (lf 4228243495)) (node (lf 53332287234073) (lf 972888577166475338) (lf 53332287234073) (lf 53332287234073)) (lf 3522861)) (node (node (lf 1695889) (lf 8855464070661142249516) (lf 1695889) (lf 1695889)) (node (lf 14161584323) (lf 1130514569895690302) (lf 14161584323) (lf 14161584323)) (lf 15369789603) (lf 3359091)) (node (node (lf 50031738724379) (lf 109959216627784) (lf 50031738724379) (lf 50031738724379)) (node (lf 13490495625) (lf 7453376393276635529224) (lf 13490495625) (lf 13490495625)) (lf 7315497005) (lf 119856096297018)) (node (node (lf 10805821596) (lf 14630715482) (lf 10805821596) (lf 10805821596)) (node (lf 14430150867) (lf 108858631045140) (lf 14430150867) (lf 14430150867)) (lf 893021) (lf 954848888546885656))) (node (node (node (lf 581639) (lf 918820092333621276) (lf 581639) (lf 581639)) (node (lf 4362477613) (lf 1130494776270176282) (lf 4362477613) (lf 4362477613)) (lf 122610245001371) (lf 3260743)) (node (node (lf 3288473609) (lf 524346) (lf 3288473609) (lf 3288473609)) (node (lf 125907840311491) (lf 138002266128458) (lf 125907840311491) (lf 125907840311491)) (lf 61029942616103) (lf 3506557)) (node (node (lf 18143888236565) (lf 954875279242330188) (lf 18143888236565) (lf 18143888236565)) (node (lf 981897982156300426) (lf 909804095509004300) (lf 981897982156300426) (lf 981897982156300426)) (lf 132507192058031) (lf 981894679258415176)) (node (node (lf 1876101) (lf 1080990361923174502) (lf 1876101) (lf 1876101)) (node (lf 121510599237829) (lf 8781623039076013375510) (lf 121510599237829) (lf 121510599237829)) (lf 3350935) (lf 119852807749656))) (node (node (node (lf 1138699) (lf 1035913683316555804) (lf 1138699) (lf 1138699)) (node (lf 2023591) (lf 1130514567882424352) (lf 2023591) (lf 2023591)) (lf 6241755165) (lf 3424599)) (node (node (lf 5570256915) (lf 983098) (lf 5570256915) (lf 5570256915)) (node (lf 1630279) (lf 792708304429285384) (lf 1630279) (lf 1630279)) (lf 66527500755045) (lf 9329000472)) (node (node (lf 2214846491) (lf 13691076684) (lf 2214846491) (lf 2214846491)) (node (lf 6375989323) (lf 720652913172807692) (lf 6375989323) (lf 6375989323)) (lf 974947) (lf 116557293224020)) (node (node (lf 58827831877675) (lf 1130496974085505032) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311441748119) (lf 792721502327144480) (lf 119311441748119) (lf 119311441748119)) (lf 3293455) (lf 117654187327512)))) (node (node (node (node (lf 1335429) (lf 8043555121041219354652) (lf 1335429) (lf 1335429)) (node (lf 11611234445) (lf 1130514566540247052) (lf 11611234445) (lf 11611234445)) (node (lf 66526963769431) (lf 972874283515314224) (lf 66526963769431) (lf 66526963769431)) (lf 3211559)) (node (node (lf 6346382602072256233604) (lf 918828889097732140) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35738356260913) (lf 138000118644778) (lf 35738356260913) (lf 35738356260913)) (lf 1004422578034032798) (lf 3539301)) (node (node (lf 48929945346069) (lf 918844283200045128) (lf 48929945346069) (lf 48929945346069)) (node (lf 48933166964745) (lf 7969714090555602108424) (lf 48933166964745) (lf 48933166964745)) (lf 109412288167125515646877738) (lf 900814492534374444)) (node (node (lf 1318945) (lf 14362083414) (lf 1318945) (lf 1318945)) (node (lf 16174915729) (lf 855771894291628052) (lf 16174915729) (lf 16174915729)) (lf 2023655) (lf 126452897874022))) (node (node (node (lf 1409392645) (lf 85768349941788) (lf 1409392645) (lf 1409392645)) (node (lf 11879702695) (lf 1130491477466808342) (lf 11879702695) (lf 11879702695)) (lf 119311374647496) (lf 3277119)) (node (node (lf 1302663) (lf 94566053920812) (lf 1302663) (lf 1302663)) (node (lf 15235342531) (lf 1130534361105285182) (lf 15235342531) (lf 15235342531)) (lf 1876069) (lf 3424633)) (node (node (lf 85232590831888008332066826) (lf 8855464086054305038408) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1663051) (lf 972852293282758664) (lf 1663051) (lf 1663051)) (lf 15906676941) (lf 131950724382778)) (node (node (lf 1335331) (lf 868448) (lf 1335331) (lf 1335331)) (node (lf 14698602707) (lf 1071975465952673812) (lf 14698602707) (lf 14698602707)) (lf 2056429) (lf 10469212184))) (node (node (node (lf 1630343) (lf 8043735265026314502172) (lf 1630343) (lf 1630343)) (node (lf 91882494649641645491191824) (lf 1130511268944838682) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 9224362949183415074970) (lf 3260747)) (node (node (lf 11879456909) (lf 13690830906) (lf 11879456909) (lf 11879456909)) (node (lf 125908377215173) (lf 1130534363252768862) (lf 125908377215173) (lf 125908377215173)) (lf 131407143526567) (lf 94567328481304)) (node (node (lf 33537051025421) (lf 119860458373196) (lf 33537051025421) (lf 33537051025421)) (node (lf 12249124504285601153036) (lf 1071933684510261260) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 131407076245678) (lf 13422878792)) (node (node (lf 15503515811) (lf 131949449314410) (lf 15503515811) (lf 15503515811)) (node (lf 120960574963908) (lf 7231844337501482516506) (lf 120960574963908) (lf 120960574963908)) (lf 3178761) (lf 524312))) (node (node (node (lf 614411) (lf 94562295431212) (lf 614411) (lf 614411)) (node (lf 34638710399003) (lf 1130496976098770982) (lf 34638710399003) (lf 34638710399003)) (lf 14832804045) (lf 3440987)) (node (node (lf 115459056910483) (lf 14227767360) (lf 115459056910483) (lf 115459056910483)) (node (lf 98531217821735768226848774) (lf 972852292208459784) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8121032807) (lf 85771235622940)) (node (node (lf 4228112411) (lf 981901275053113428) (lf 4228112411) (lf 4228112411)) (node (lf 7449862223) (lf 891789699013197836) (lf 7449862223) (lf 7449862223)) (lf 811091) (lf 117656804851798)) (node (node (lf 90068884532267570048622602) (lf 1130512367248523272) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 135804250415255) (lf 891800694129475616) (lf 135804250415255) (lf 135804250415255)) (lf 3227925) (lf 125351037239320))))) (node (node (node (node (node (lf 548869) (lf 1080989262411497496) (lf 548869) (lf 548869)) (node (lf 94569476931722) (lf 1130534357481406472) (lf 94569476931722) (lf 94569476931722)) (node (lf 8191327264458147414166) (lf 999887085186564128) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293463)) (node (node (lf 1155085) (lf 900814488306450476) (lf 1155085) (lf 1155085)) (node (lf 4094124077) (lf 1130514568285077542) (lf 4094124077) (lf 4094124077)) (lf 53332690034775) (lf 3318163)) (node (node (lf 10256524826167014998022) (lf 126450683084864) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 127008023109831) (lf 6493929528659879837704) (lf 127008023109831) (lf 127008023109831)) (lf 66527500738633) (lf 1026906486276390940)) (node (node (lf 10805829787) (lf 14227865684) (lf 10805829787) (lf 10805829787)) (node (lf 13893198023) (lf 972859988789870612) (lf 13893198023) (lf 13893198023)) (lf 2056419) (lf 119856096542810))) (node (node (node (lf 1597575) (lf 94568469331996) (lf 1597575) (lf 1597575)) (node (lf 3288719403) (lf 137999044263956) (lf 3288719403) (lf 3288719403)) (node (lf 53332287332425) (lf 999903577860980798) (lf 53332287332425) (lf 53332287332425)) (lf 3457321)) (node (node (lf 253969) (lf 116559775957036) (lf 253969) (lf 253969)) (node (lf 1441187618913386528) (lf 1130514568956166192) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 1585320401323098144) (lf 3244399)) (node (node (lf 48930482233365) (lf 116561655005256) (lf 48930482233365) (lf 48930482233365)) (node (lf 57730333745161) (lf 7969786148149640167432) (lf 57730333745161) (lf 57730333745161)) (lf 7315742797) (lf 1080958477897957420)) (node (node (lf 35736342700049) (lf 119854821277786) (lf 35736342700049) (lf 35736342700049)) (node (lf 131955221430416) (lf 792724797103849492) (lf 131955221430416) (lf 131955221430416)) (lf 1693419988130267224) (lf 868363))) (node (node (node (lf 1155205) (lf 7527172387765978988572) (lf 1155205) (lf 1155205)) (node (lf 16040452267) (lf 1130511268676403222) (lf 16040452267) (lf 16040452267)) (lf 1794139) (lf 3506497)) (node (node (lf 1695919) (lf 109955995140154) (lf 1695919) (lf 1695919)) (node (lf 55530505183301) (lf 1130534361507938372) (lf 55530505183301) (lf 55530505183301)) (lf 13134604257418382426180) (lf 3187075)) (node (node (lf 120407060603027) (lf 109959216709704) (lf 120407060603027) (lf 120407060603027)) (node (lf 58829979607107) (lf 720652908340871180) (lf 58829979607107) (lf 58829979607107)) (lf 62129856929871) (lf 9329000512)) (node (node (lf 11476983971) (lf 126459138850916) (lf 11476983971) (lf 11476983971)) (node (lf 8043744303020015894674) (lf 720658410730946582) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2105584) (lf 94564442800152))) (node (node (node (lf 4899151881) (lf 981870487788011548) (lf 4899151881) (lf 4899151881)) (node (lf 1080961229026328720) (lf 1130534358689366042) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6241869901) (lf 3440973)) (node (node (lf 11879587985) (lf 14630469690) (lf 11879587985) (lf 11879587985)) (node (lf 125908377182341) (lf 5903588682303826657288) (lf 125908377182341) (lf 125908377182341)) (lf 135805189808295) (lf 116557561364504)) (node (node (lf 88521223397517) (lf 13690994764) (lf 88521223397517) (lf 88521223397517)) (node (lf 15906480325) (lf 7231817308207136849932) (lf 15906480325) (lf 15906480325)) (lf 16175194349) (lf 112159515033676)) (node (node (lf 7046750217) (lf 138000118751274) (lf 7046750217) (lf 7046750217)) (node (lf 52232641470487) (lf 8191327230915257237530) (lf 52232641470487) (lf 52232641470487)) (lf 3244301) (lf 13690830872)))) (node (node (node (node (lf 286739) (lf 131948912394264) (lf 286739) (lf 286739)) (node (lf 33538124898317) (lf 1130491476795719692) (lf 33538124898317) (lf 33538124898317)) (node (lf 9076798001593970114710) (lf 891803992664358950) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244315)) (node (node (lf 81000834017446539126980612) (lf 11543248940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4094009373) (lf 1130500274902138922) (lf 4094009373) (lf 4094009373)) (lf 12913148743045081579550) (lf 3473761)) (node (node (lf 10256777031044682629126) (lf 868416) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8486466157489772093574) (lf 675614717875765256) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 7584161865) (lf 85771236081692)) (node (node (lf 10671579287) (lf 14227947604) (lf 10671579287) (lf 10671579287)) (node (lf 16040714439) (lf 765696601867108372) (lf 16040714439) (lf 16040714439)) (lf 991349) (lf 9060679776))) (node (node (node (lf 1335443) (lf 954848888547131420) (lf 1335443) (lf 1335443)) (node (lf 3154468903) (lf 138000520839188) (lf 3154468903) (lf 3154468903)) (node (lf 48933972287513) (lf 8191327255104513048646) (lf 48933972287513) (lf 48933972287513)) (lf 3309867)) (node (node (lf 1187975) (lf 94566053838892) (lf 1187975) (lf 1187975)) (node (lf 5033746499) (lf 1130534360165761072) (lf 5033746499) (lf 5033746499)) (lf 7181492323) (lf 3441009)) (node (node (lf 1269787) (lf 981894677043822664) (lf 1269787) (lf 1269787)) (node (lf 13490512009) (lf 7305793433487435923464) (lf 13490512009) (lf 13490512009)) (lf 7584194605) (lf 109960491499578)) (node (node (lf 87046201075363972919820304) (lf 126458467762266) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5839167571) (lf 96764002959380) (lf 5839167571) (lf 5839167571)) (lf 1007675) (lf 774704900767711256))) (node (node (node (lf 73735) (lf 109961632350236) (lf 73735) (lf 73735)) (node (lf 8781505959783715651750) (lf 137998776467478) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 104576584816600607743361050) (lf 3162439)) (node (node (lf 2214731789) (lf 125351036977210) (lf 2214731789) (lf 2214731789)) (node (lf 117111478853827) (lf 1130534361642156102) (lf 117111478853827) (lf 117111478853827)) (lf 129757741859012) (lf 3416479)) (node (node (lf 981870491076804746) (lf 954875277631717452) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 99740291233317385788735498) (lf 855760899175251980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13503521126143666798638) (lf 954873081494143048)) (node (node (lf 1876131) (lf 1080989262948466788) (lf 1876131) (lf 1876131)) (node (lf 102762974726248130400518164) (lf 882787997316579350) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3252619) (lf 7114014744))) (node (node (node (lf 900799099506311300) (lf 10469769244) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1564823) (lf 1130507970812559392) (lf 1564823) (lf 1564823)) (lf 6510321693) (lf 3424597)) (node (node (lf 1543675923) (lf 15435874362) (lf 1543675923) (lf 1543675923)) (node (lf 8412670170696942895236) (lf 693629111150739464) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1108012517094375590) (lf 9060483096)) (node (node (lf 120956816408716) (lf 126457528238156) (lf 120956816408716) (lf 120956816408716)) (node (lf 8707854107422429315212) (lf 7231844329804901122060) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17248952497) (lf 1026937272601968724)) (node (node (lf 1333122667527847944) (lf 1130488177992351752) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 103367511432038939215151174) (lf 747685506053357600) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211535) (lf 1035944469373550616)))) (node (node (node (node (lf 1106053) (lf 774704901707366428) (lf 1106053) (lf 1106053)) (node (lf 11068532865974057410572) (lf 1130507969470382092) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 66526426882133) (lf 8191327239711350259754) (lf 66526426882133) (lf 66526426882133)) (lf 3178785)) (node (node (lf 95118293049477) (lf 7822338316140471222316) (lf 95118293049477) (lf 95118293049477)) (node (lf 1432179870104141854) (lf 1130514568553513002) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 122610177982622) (lf 3424613)) (node (node (lf 963857191810515078) (lf 918844281589432392) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 57729259987013) (lf 7231844327605877866504) (lf 57729259987013) (lf 57729259987013)) (lf 61030076604459) (lf 10470121500)) (node (node (lf 14966579351) (lf 119861129461846) (lf 14966579351) (lf 14966579351)) (node (lf 16174932169) (lf 747685501624123412) (lf 16174932169) (lf 16174932169)) (lf 8121147495) (lf 125353654567012))) (node (node (node (lf 872488965) (lf 900805692213428252) (lf 872488965) (lf 872488965)) (node (lf 7449468967) (lf 138003608223764) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769369) (lf 999917871512141912) (lf 66526963769369) (lf 66526963769369)) (lf 3309873)) (node (node (lf 1302667) (lf 125355869110316) (lf 1302667) (lf 1302667)) (node (lf 15235326147) (lf 1130522266477199422) (lf 15235326147) (lf 15235326147)) (lf 15504007363) (lf 3252619)) (node (node (lf 50031738740763) (lf 13422559304) (lf 50031738740763) (lf 50031738740763)) (node (lf 119310502109321) (lf 7969885227341442498568) (lf 119310502109321) (lf 119310502109321)) (lf 16175177957) (lf 9328918586)) (node (node (lf 88521290514576) (lf 125352379449440) (lf 88521290514576) (lf 88521290514576)) (node (lf 14698586323) (lf 111057654333460) (lf 14698586323) (lf 14698586323)) (lf 761917) (lf 1026906483658555416))) (node (node (node (lf 1122439) (lf 8412634117704157593628) (lf 1122439) (lf 1122439)) (node (lf 7583703085) (lf 1130496975293464602) (lf 7583703085) (lf 7583703085)) (lf 9224371956933029675210) (lf 3342663)) (node (node (lf 3288604689) (lf 109958276907066) (lf 3288604689) (lf 3288604689)) (node (lf 125908377182403) (lf 1130534361910591562) (lf 125908377182403) (lf 125908377182403)) (lf 57731273252903) (lf 3539325)) (node (node (lf 18143888236557) (lf 116561923440716) (lf 18143888236557) (lf 18143888236557)) (node (lf 981897982089117834) (lf 972854491231715340) (lf 981897982089117834) (lf 981897982089117834)) (lf 131957436235982) (lf 109960223260744)) (node (node (lf 125355869618308) (lf 1080990362460094566) (lf 125355869618308) (lf 125355869618308)) (node (lf 990910679573217476) (lf 1071939182069088278) (lf 990910679573217476) (lf 990910679573217476)) (lf 3449251) (lf 125351036977176))) (node (node (node (lf 106507) (lf 126454307012636) (lf 106507) (lf 106507)) (node (lf 2023575) (lf 1130525562998865952) (lf 2023575) (lf 2023575)) (lf 14832853205) (lf 3490135)) (node (node (lf 10403111059) (lf 109957605818432) (lf 10403111059) (lf 10403111059)) (node (lf 56630687899719) (lf 882780298318872584) (lf 56630687899719) (lf 56630687899719)) (lf 7047274597) (lf 9060679704)) (node (node (lf 2214846487) (lf 13691191372) (lf 2214846487) (lf 2214846487)) (node (lf 7449731147) (lf 7305658327697637818380) (lf 7449731147) (lf 7449731147)) (lf 974931) (lf 14227767307)) (node (node (lf 58827831894059) (lf 1130500272620437512) (lf 58827831894059) (lf 58827831894059)) (node (lf 122610110881991) (lf 7305793446681575456800) (lf 122610110881991) (lf 122610110881991)) (lf 3326223) (lf 117655797940248)))) (node (node (node (node (lf 1597573) (lf 774704904257503260) (lf 1597573) (lf 1597573)) (node (lf 11879686285) (lf 1130525561656688652) (lf 11879686285) (lf 11879686285)) (node (lf 53332287348761) (lf 999895881279586352) (lf 53332287348761) (lf 53332287348761)) (lf 3227943)) (node (node (lf 7526974222789667537028) (lf 8855355984270085161004) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35738356260897) (lf 1130534359763107882) (lf 35738356260897) (lf 35738356260897)) (lf 53332690051105) (lf 3391851)) (node (node (lf 18143619768329) (lf 112163608428616) (lf 18143619768329) (lf 18143619768329)) (node (lf 57729259986953) (lf 720650714149552136) (lf 57729259986953) (lf 57729259986953)) (lf 109412288176132714901618730) (lf 981879282806915083)) (node (node (lf 35736342732825) (lf 125358687682646) (lf 35736342732825) (lf 35736342732825)) (node (lf 16174882961) (lf 882793492458504212) (lf 16174882961) (lf 16174882961)) (lf 2023639) (lf 15436144742))) (node (node (node (lf 4630683653) (lf 1026906483658850332) (lf 4630683653) (lf 4630683653)) (node (lf 12819243183) (lf 1130494776001740822) (lf 12819243183) (lf 12819243183)) (lf 14564376788) (lf 3309887)) (node (node (lf 1433735) (lf 11543593004) (lf 1433735) (lf 1433735)) (node (lf 14161633475) (lf 1130512371275055172) (lf 14161633475) (lf 14161633475)) (lf 59930430971973) (lf 3449251)) (node (node (lf 85232590957989897477251082) (lf 1026930674257133640) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 58829174317131) (lf 8781623031379431981064) (lf 58829174317131) (lf 58829174317131)) (lf 15906676909) (lf 9329115194)) (node (node (lf 2886000675) (lf 16107044960) (lf 2886000675) (lf 2886000675)) (node (lf 14430134467) (lf 122052770775060) (lf 14430134467) (lf 14430134467)) (lf 2056413) (lf 94561892663320))) (node (node (node (lf 1122313) (lf 954848889352650780) (lf 1122313) (lf 1122313)) (node (lf 132503030849709) (lf 1130512368456482842) (lf 132503030849709) (lf 132503030849709)) (lf 9224371956382669815962) (lf 3293515)) (node (node (lf 1187981) (lf 14227767354) (lf 1187981) (lf 1187981)) (node (lf 117111478853765) (lf 138004682096744) (lf 117111478853765) (lf 117111478853765)) (lf 127008828350631) (lf 9328607256)) (node (node (lf 18143888187405) (lf 1026932871938179148) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758980293) (lf 675616916899020812) (lf 13758980293) (lf 13758980293)) (lf 1974385) (lf 13422362635)) (node (node (lf 15503581351) (lf 16107044970) (lf 15503581351) (lf 15503581351)) (node (lf 120960776315076) (lf 7453205266386399789082) (lf 120960776315076) (lf 120960776315076)) (lf 3227913) (lf 963880277192015896))) (node (node (node (lf 1155211) (lf 900814488306401324) (lf 1155211) (lf 1155211)) (node (lf 34638576115739) (lf 1130500274633703462) (lf 34638576115739) (lf 34638576115739)) (lf 14832803997) (lf 3473755)) (node (node (lf 46731190542357) (lf 1026938369496236096) (lf 46731190542357) (lf 46731190542357)) (node (lf 98531217821735768159698950) (lf 999873890375335944) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7047274569) (lf 900805696709787676)) (node (node (lf 6375596059) (lf 119860995244116) (lf 6375596059) (lf 6375596059)) (node (lf 1695947) (lf 972854492306014220) (lf 1695947) (lf 1695947)) (lf 111830139851395718072385586) (lf 119856096346202)) (node (node (lf 90068884532267569981440010) (lf 1130514566271811592) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 122609976631495) (lf 7969903254934091546656) (lf 122609976631495) (lf 122609976631495)) (lf 3162391) (lf 126450683084824))))))
set_option maxRecDepth 524288 in
private def p23545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ad41bb8abc9a8f02041038205005e030c64b44f589ea312a64ec18f19393516017801b03ad350e52b851714c1317662e89ee9a8316c462d4d3f870a032269ec3910931334e0288a9b152a334c0c1881c8f7f1efc2e78d3d1a7d34561bc83751a2934fe126826f196a09b42df816b147e29a452a8a2b023205543d74d3d8b9e34ee1268d3983220a6a3e2c7c51a7228240aa8a0c9a73057c0ab8a268f8b28a4529815b141d1efe687826f1a7232c4696824d196a078c4f889ed13de1efc08c89ea8f7f16fc2d887c50f7e04d40b587ae9a73162469c8195032203f269ccd2d1a6f093414d4d35818e0a6a682cd05147605d451e4d2d9a1e34b2699c37f06ad34c60cc84989a5f015c0728073865e01ca696c5cf03c607945024d2b8b622a5c63e8a949a5316c41aa8d0906b2349e01b808c9a4b06fc26c81da9a471adc30f4d21948228b44fa8d1f8236041a689c0d501a227a2687c0570086342e072806a8bbf1adc2ef4ce58b6227fc63e89fc8b9f09bc1368ce51a1616c451f85cf02ee060c6898a6899cb01d403c807b14aa29f40c88ce49a17032c06a89f300ae343a2e7c26d147e01440fb8d17045a02ac2f885cf0c06342c5348d19831632d405981b89a1734646858d1d80a2041a68dc0d900d5346608c8a2a9a2f16c41bb837b1a2b2a1c63e8a849a27316c5444d1180a202ac31b810e9a1f035406889f319522842685c0ed01e6342a36cc5b107c20fac24e8a888c731b6431c4d0d81d206e2685ccb114a934262d8808518fa0d541b18a1a93ab134c4ea4d0781ae03544f84d0582ee05ec5294d0387c62652680ca8709b22b2267fc6c90bc931366558a108d6b16c452a8a6109b231f452f457f8afe16e462686b499fb011c04e4cfb865e01b267cc6c90c5531ee1c68c7a99ef05d40ab80ab011a33d62f686c70bc501b602c806d19e716fc020816e99570dfc6554cf186ee0dec56445d58cae02ac2ea85f699df173c676c5f1015533ae35b865299d32a9426c82af05fd32ae03f85b11955339e15783eb05fd31ee2d88c7a99cb325c1228ce3805e0822670c5cd14d9337e2d8837706f633765538c7d1549336e28b82af08920d3a64ec0811939336663e8aca99af180c0834cd58b620df462d8a9a99a703b40798cb114ad097612e80aa99a30dfc0644ccf8d6e180a666c05b00d518de30186b70be1174e2c38581070213a212ec5f504ba174c31b4ccb8a2e292a664c07900f6295a662c6c70bfd20761f5810e8b931aa430841f783ee207410f8aaf008e33041368a8d03c61722650c17b020d17360b38cb88b9306ec50341f7944620746618cbd14f6033c03b85bf198a2a7c6648199032a064456e8a5114ce05b40ab81f7023228e20fbc0f300a2326465085c90156041c30085cd0c1a04ec0fb88789993207465d8cc2998f1b243064cc5903a0864661c5bd0446020c1228cbe998302c4059829a997f070c104464f8d8e193a65ec18b197708fc14d45c981e601442e44cb98b6232de040814c996b062c14d45c98bda17bc2f885c90b9a173c30b860d0c0606b409e8487021132ce0f18a8c9963064464b4caf8c0a1aa43104cad8bfe1b1c2ee481d903a02fc656481d903a329454f85bf053602c405b81910316098c557820d1446011c0b5809c995b09b4546881d194a2a7c059823f155e0834511804700d6078c50345fb8d9217ea40ec81d195e0a6a40eccad103932be05980bf049208fc5468aaf03c6281c454c04300d520762d885890b0206640ca819103162b74528881d15ae31f4567840f07d622a2656c5b10b1216040cc819503222b745288a6708922b5c63e8acf081e0fac4554ca581063292655c36306a931b60428c6c8c47174c3114ca9808201aa34fc6cf0d3d329e31180ab0ba617d264ec5b119393296122820499470cdc0384ca182e616c40ba817714ce294464fc081193b03dc0a8481d94ce29ec64d85bf0b6211240b5881c9937055451c4c998b620de41ba86b1959e31f456b407180ae01c22ecc5d90d6131560228c5481c303840354c978b6232560408150992709342ae8c91818a0a6a647c2d90c8b11f41eb45db839216322ebc5db0d85059609a8164854b1af42eb8645054932360e1804703ad322e1da8c8988fe0f62643c5d70c8916962c785a48cdf11e42e246158c2a1afc337460b8bb6182a33cc6d90cf119ce36c867287571af435f868c87430e8405a83aa990b006c01882ea9907100c1ff80fc9903015c63fc0e300d531f6042838705720d5a4a8c9550a12254263dc403092931e605a80c5036531de32a8c758d521812639c0bb018200d2638c5b90d2e1afc36841c5838a1632637c05d070e0c22636c38906ad31ae19c806c98d30e440644c678b06162c2044c6581c2318e0c481b298c303840ddc05700d506d60dd80b10369317e2a085c4881b030c0db4407881a16142034c5d93fe11245014c53810a0acc62944978702017419582b10615124e24b80c50925316e0c68c598706126262bc05707020cbc1854c5580ae039419a806c98a70d7c1bf835098a307540e78034989f12042e24c4d8db21b2a100c1c70401312e2c785a30986312635d86958d9e1a52623c5ad08ce0d0c2274c458b1e166421285a4988703ec0a54c418b1e144421985a6987f0ee41dd8034987b118c2d684870766112a2d0c58f0b41) (q (ReplayFast.packedGroup 6 0x94c0c481951b82043406185b101a603540668a5314de29dc53d8a6d141e086c6558a6b1b7f29d4140851708922392129c2531b7d371e06a856b148537162248dc38a2e26c26e0c253032e36fe51f81e7149d36762d8837706f636726dec517152136e60c6819914dd094e6de8db904a6030c0f38abb196a29e26dec1050b020a4413d4dbb94c606345294db984a60414061858114d232d413d4db794fe369e0f48a8a9b37078c2a4c1e71559094e2a482529ae3160413d4253821a094c08f8a5501e635c40aa8a2a9a4f03cc03c8d79027517fe0ce8105021a066c2d883130bfe2ac418c832315662adc1fb84928bff043452d80f300f20674082819b023e034c0b980c50162013c6cd81090bfe1b1c2f18da107460d641b48d27142d36860aa8a309b3716c43104d798b62183c35b8603021218861f0849284a7047c0698105021a05cc0278d790a92295403c8d770bfe181436386a90bc617cc31080ab021a295403c80d30162030c1298a7f19fa098c508820b1b2b00dc6d046218b023454544819904f51526086854903ce29922a4c17303c6047c069804f00f235dc30286a90be618846ca854903ce366a6d0c1570115364e6b98a9e8a93013c08f81731aee1814354862d0c4217cc03c80d3018a02c406181bf045e02ac0ed84d104c6157410581fb03f2364c2a4828103322af26cac173018a030c6c781bf045e02ac0ed8cdf09a215745574d79833a16fc0b5810d8b0232740c8827b030e064406280c3016e16c42de8d7f1af23654086837506fa0de464c8d2b0aba156c2728acd14e62acc564856b06aa3424655835f04462a941cc8abf0542083419288869b2b01ec03b807d142628a66558a96821b35fc0c3819102e6013c5148a9114d6034c6ca810d015536566bf80c5018608e41158a9f1adb355c547410d9b2a061c6bf8a6b023e034c0868d78945336540c38c9d1ada36846bc8d95032205cc06280c3017a02dc02785b11452053c017803101da0d5c08386050d5217cc32a80ab046208cc0f08ab5157a13442728ce7156536860c3805f01a6341c0668da714d928a60c3805f145236840c88a291b6a35e40b9804f021a02aa6dac231044e2a82514cd79032205cc06280c3009e36d46d3810d015608c41198d57157904366ca818702e6013c2d885f10be61adc3548603020e03bc514810d0ff5369e09781eb030e031406180d3141e32ac6d38a749b6b061c2df8db3810e05c26bccd7f1b2a061c0c9819102e6013c55c8a771536034c08f807b046235e405585f10d6e180c08380ef146d35e66bf8193153601ec6ca818714ee047c06280c3016e16c46d88ad318fa0d5c565803105660dec0a78ac315ba054c01d83191956156c50f856b1af208345544db1818a030c1b9837715962b746d7c4e50ab936b601c8a2a9b57013c01d832500d134562d88d149b5308e454f4da78a2e355c53d4da587d6238a6d1c31905f5365e26881e09b2b32740c98a4d1b2a06445228da3147e35fc5208231030e28f40698173009e01ec05585f30d5218f46cb8a4305420a5a6cbcc9d032629346ca8191148a368c51f8d7f148208c40c38a3d01a605cc027807b015617d434386ab018a030c05e81c103c213446cb80b1018615442af82689b47064464e858103b209ea6d0c0d31a0e29b26b6cd6d023e28a26cfc37d1931367653a8c7d14e5043630d860502e602dc02785b1023e041c08680ed090e053c0a981ac9b3735cc54e4d999ae629aa6cbcd5714a136562d8837506f2292c63e8a489b2708bc0df807b0be6188405581db09a215242ae8c9915b93646667860e8c5f1a1c3174d8f951e36360418cbe9b1336245334d73838635ca6c5c189037136261408a9e9b0f08ec53e4d858bee0bf432bc6410cad086e03f821b040933d667a80aa9b0717bc0554d81951e0a045504d7f8106358a6b9c0831ae535b608d8d6c9afb0a0409d4d79809e03346bc4d7b81a603345368cfd141d35e604580690bbe179a6bbc0f3020d35d614081f8889b118c1d98487089935ae24389b8990f039c6434d4f832232ea643c187192e008c0178c9d0102160465e827b047a078406485d304d119b603d81f88ba7154c2e9414d810216fc2d8823d04c602c406e8171029918961458255054d07ae5138c9d0102161c2de88f11ad606740c38c970b9a00bc00d890f102227841428067129207ac45f81d704aa0a9c32186cf0cda133c2c785b113620b0c16e898f0762119421883ca83d723c4142819d0b0216f40e989cd0a12353c13d81d91ac6088c12881eb054e321c3124d73847608226b8c04f01a605dc0d58107199e18626b7c6a90c5935b60928a3c9ad7289c4088c9d1aca327451e811b14513596092811f1449289e6b28a26933316042c489988bd718bc34385ea9ad3037410f826299fb01fc06e821f19f935966b489ef00ae35940218d1b18c21f1443c4d699022046c0928a3b14a606241398a5503c629646b3c0e70371359602b85bf02de33cc68d4d63838e090c1044d61863229726afc5a31abb16e435d86cf0d99189e35986269ab7006c0208171029d356635485f29aaf15ac2ad45d78bae19c24ccc4a107c6121420489988b9f173c53f467b8d9e19ea6aac1a9094d1af635f86bc9aa717d40554d5194b632745224d4f997a330a6a6c6cf0cd9352e6848ab49a93) (ReplayFast.packedGroup 6 0xd5a3e6c1e915990fb62de80611afe043406280b70b620fb452f8acb152a2b341ba828115920d546848cab18a60e641068223157e0c9443f43ed8b7a01846bf810d018a02dc2d8837906e636ec54d8adb15a60a0418f835519560e6450f822307d917562a381e914f10fb6106887e853b0a5c03080c50186157427284d10a8e04346bf8cc902e6013c6dc829d14d629bc53c8a7314ee089c0ca831f06f228f405583eb1b090a762a38db9052e018406280c30aba1394268810d1afe33240b9804f0312062c5228ddb15762acc55c831f07d60de42ea82fc852f151c08680611afe33242d8826d1bb61f3414e80611afe09b46ed854707da0a5c412c3771b890a5e08680611afe33241368ddb02e6013c05585f30d5218f414e829687db04340308d7f199205cc0278a7b1b12063456e8c99052702ac2f986a90c7a0a4a14ec0611afe09b46ed8547021a33240b980c5016e013c2d88825053a299c53d8d89031206345288add01e6326405585ef0be21b2435b860d0ca605042248ad718fa0d5c56782a905660fac17c8319158d0a76027810d00c2151c1368d7f1bb6209414e8cc902e6031405b85b11bd20fb428b8dc5015617c435b86531bda294c6dd8a61031231f41ab8a3b14be0aa415983eb1ac20be2694c0c5016e013c2d88ad318fa0d5c56582a9056634a26e2c5b11b3a0df46e24ded850204340308d7f199205cc66ac04f015620762f986a90c7a0a621f6ccc902e616a45358a5713ce33540c4818d0156290454d85ef0be217cc07986c90d6e1aa430686030d0a0f9c40e8d2a87cf03cc22485150a26050409e848d091e09fc23783ed07ce15fa6f4ccc902e616c45138de914d633540c4818d14822a6c0798d1107d626c42248d2a9bd30a044784dc586f6063466c4d4b98fa2b4a412cd7f199216c43e6cdb914de296c55e8a911572062452280f31b8a18ee0b982530b622ad463e8ab307d634422a3c82504b61f3403080c50186156c13688251afe376c6a5854700c235fc0868d8914ce05cc02782730526294431d811f01e6335e35b8cd68a8f04340308d7f199205cc0278547015617cc354863d052d352e08680611afe33240b9804f14b62af46f485478a8e243a412c7cd104a244e12a8912904b01846bf80c501861f342ad826d1bb6067408685bf0b7a244c1508d4b14b6021c0ab816d044620926a5c0c505422af46f6837706f6352a6f6c2a1021a296c0308d7f199205cc0278de9815617c413986b7148a180c6e447cd8b7616f43e685709b93047c6bb4cf199e22b3c1b98ad69acb2ae40cb8a448f9b06746b287cd033237226f1c5ed0155359603082731ac91f366f18de9021a07a412a8a6515760a043e64deb99562ad26f4c0611bcf35fc6f34de380c235fc6f18de783d22a726f1c5bd00c235fc6f1822319560314061855d09ca157c0ce810d199205cc02782271b9206646f08de70542297c530837304b9379e11385bd00c235fc6f182231956157c0868cc902e6013c2d88de105420a0412e88cd11a20d146f2c1e915a9378e0308d7f021a1efc6f081e914ca377c54e4de183d22aea6efc2a1050221f26edcdb504562a426e4c061021a09cc6e0c26d033501866e08db7018a030c6ab80609b8301840f181e7155a368e06280c31aad094e2d8837506f22ad463e8ab280c3094c0ca80611b1f363c11b82391501363e5468235157901866e48253031206546e080c3016e018453d8abd15ba363c6ccccbf153d363e0868a6700f205cc0278c99015617bc364860d018a02dc2d88281193604ec09f800308922b5c1aa835919ee27966558a2280c3372412981951b8204342d8806115122ae453189e515360a046c7837706f6336666c8ad29b1f279454d81bf021a298c03c8173018a02dc02785b1015617bc2f886c90d6e18ac32981ff0a2e2b4c63e835715960aa415984d91a53368c56149e5818602dc65f40619b92094c0c4819502e6013c2d8837d13ca01846cc8079015617c435b86531a52363c5348a81150e376c53f4ddd8542240a6c7c0c303c6363a6edc2a11bb311244814dd788922a9a6ccc10d1b2901864f2810d00c2365652a81e314b127961be8dc9021a05cc06280b7009e16c44f281eb1ae6332452b8d430156145c63e83570be21ad452f82a905661adc52e86531b452796129818900c236641be8dc902e6013c03c80ab0be21adc32980611a5217cc35486850bda1b1c2f180c3016e27946eb8449152e081410d820b1b2a28726ebc173018a02f42c38581091e12341f084a11ae62a5454c832d1ba713ac18749e586fa37240b9804f00f202ac2f886b70ca6018469485f30d521a142f786c90cb6094c0ca85b10b0e16042d482f509e6374c4f28a81150e1124157834f11ce123c24689af095e144c13f827d07d20f9424f857e9ba713646b98dcf8b622a5c22489ae9a53031406180b7009e16c419e835700660aa41598209152629f46e88d2a80c30df46e48173009e01e405585f30d5218f42f886b70ca617b436385e304a606240ca80c5016e16c46e78c7d06aa0d5c1ac82a9056632ac6e98dd500c2286c0ab8d289bab01e45418a110076055c046406180f2013c26c82fb00c20c6467b8a189ba7013c5348a7314e2374626c8da29b9f05cc2d88dcd1b8a2ad26e6c281053136fe2d88dbf14dd372e28b88e49b93))) (q (ReplayFast.packedGroup 6 0x286a53cca79046208cc5598daf157929e66bf8a91152a36bc50c413983fa1ac40cb819901ea04340308d7f199205cc06280c3009e16c405585ef0d9218343158a2518fa36bc53881390276003c07981ff1996294209cc6b114e217c435b8603033212140b985b102720a046b28a6e94e317c435b860300c235fc5388a6a944b292454a8ab301e635f20fec1fd0baa2894412c82514f5289607a80c502aa055c64d83771a1228d250dcd2b06ee2a7a0fec6b1033201846bf8a1b03fa188650c8dc483fb1ac450d813502a603d408680611afe33240b980b1016e013c2d880ab0bde17c436486b70c1a18ac32d8603148e28cc63e862114f636e453a83470a2e0d2c0fe83590112082c0518a0e8c4304cc0cb81730b6205543108a24946729cc0aa8a32948f04340308d7f199205cc02780ab0be21adc30180f5052e34ac67e8a789437054c07a829700c203140618daf14e6055c67e8a1a8d631ac46d44a3782ae3422358c061052e03d44158d7f053a04346648173009e065431d8281046202ac35885ef0d921834315813b001e35da415c0c5018616c46ab8d9f159636c46a546b180c235fc07a829d032a18ec118810d199205cc02780ab0be61aa431e85d50d6229dc0aa8a368d6318ec11882810b62112432a82950d6229cc63e8dbe8d63067c3e846558b621ac231dc5b115662ae463e844915690a766958449153503d608680611afe33240b9804f0baa20ac07a8a6714ae291c11980aa8263145c55a40f5853a04c466d80f502e6013c31d8655033236e43e68a449b1303cc5204655853a36ea31dcd89053b336c07a85d505ea01846bf85b10b0216240ce818b031a0a745488abd0c76291420783eb156a145c2248994826304c466d80f51056175408680611afe33240b9804f0caa37040558dc905ea16c42c08589081e066c6d181f69b83336c07a810d00c235fc66481730bde1b24306813d01e609b4522465599b603d441585d5021a01846bf8cc902e6013c09c8dc1015619546e4c1991b8b2a441198abc8cab01846bf810d02e6031405b804f0b62066c0fb823314d6290454d83eb08920d3c54b860506ae1aa415482b30caa0be418c8a929b8303d40b985b10be21adc3018dbb090a06646dc8d659aca1886310834e9b77336c6d4c061021a370266dc0f51056175408680611afe33240b9804f020a06546b28a91157a08cc05585ef0d92196c31d8cdb156918ee08680611afe33244158173009e03d42ea8abd152208cc05580c5018602f405b85b106ae293c1598ab0826303d42ea82f5021a01846bf8cc90b6216042c48135026236240ce81890316063414e8a45081e2a4455e83eb0466265428b863a9b4708cc6d0ca411536365e1f589969b13362413680609b1303d46c2cda114dd291e41585d500c2043406280c3017a02dc2d88d2706ae293c1598a5c90ff0d641aa449f823604221a7c04f023e042207ac10d00c235fc664882b02e6013c2ea8a19015617cc35486850be21adc30185ef0d92196c30685b10b5221fc6938d85153e279c54b82af148e29ac6c48a71153611241a7848d11ce04f424785150a26127c13f827d01ea0fa42bf4d8980c235fc0aa8a2c9b0b175443f8d27021a01846bf8cc9105605cc0278a19015617bc364862b050236146bbc1f9041635da6c2c5d500c20bd406180bd037a161c2c084e903c135de14b8d618162030c1314d298b1212142c082f5081e16c447388e308920fac5254d2780c235fc0868c9983d62b1e6a18a66955b145c1a74a71821a01846bf8a5702e6013c5384a7980c235fc535810d14ae05cc02785bf142605b40ab8a53153629c60cb8dc91481294e2d8844910d1291e0b98189031a290454d83eb0892123a50cc2311b5121fe41585d5021a01846bf8cc902e6031406180bd016e013c2d8833d06aa0d5c1af8cab06b221fc54f8a930472293c055487f806620ac08680611afe33240b980c3017a013c11880ab10fe293c52e8a19050200dc5238cf7031229c2523c48505ea16042c4840f1b4a291a527c5f10d6e194c1548033009e0c646cb82fa90ff04340308d7f199220ac0b9804f046202ac2f886b70ca6030c05e887f031a365c694487f821a01846bf8cc9105605cc0278231015617b436385e310fe29c4507803b0f8a023243fc231105604340308d7f1992013c43f819714c62b0c5278a1e90ff08c4415810d00c235fc664804f10fe291c5058a3b149f00ec67b487f821a01846bf8cc9105605cc0278231015617c435b86030bda1b1c2ee811f1aee297401d831900d120ae2ea82f500c235fc0868173009e0dec1bc8cf114ce2a7c0fb8add19562af40c6819714460a0453d8a5102ae1f3608f8d268bab368c14b454786ae2a5a14ecdb91572062c53b429780c20a5c14e826d15410a760308d7f052e2a3c0868a59018a030c05b85bf0b620a0414e8cdf155e156c6d78aad154a0c7c1bc837315522a9c0c68355195629b41cc816d142a055c41543ed8a2e23c21a3c231050200440098141068e07fa14ec10d00c235fc6648297151e08c40b9804f015617cc354863d021a0a5c52c806102e635fc54782311b990a5e08680611afe33240b980c5018602dc02785b10a8e0a5c2ae855b09a2139414e822b0baa06240c683ed015617c435b86530f9a07a456d8a4f19ce0fac56a82ff0552) (q (ReplayFast.packedGroup 6 0x15ac55481e915b500861f1824b0482089406380b9089205fc01080790b62235c63e835519560d7c1ab82a9144a28dc1cc88d9148e2afc1928acc948f0c7c18c8ac4946f155c2688a2914672a140f18aa49453013c1bc8cef1435289606a80cd1429286e027865305f60c6454181e31545282e547892f83c629f246bc24b048220ae55387cf83c62a1a341c5b10d051f3665e8aa68d0702141ab8027027d04361c2855b0ad604322eacaa7152e16f407480df14ea28741118297841a377a09fc5b1010a04fc1aa425385f20f8408b40218042094c12682971571094e030829705362ae2010c135026e01e4027802107c60894120824d048e17fc54882531542033401b820d19ea022a1f1c38500c216c42ad83e3010a0d541ab839d0a8f009c06443e3870a156c2b58449021b37945534021889216c4140810d004a008401380bf018208242a34297850204e454d413f873a0322086c281021a0a7409cc083048e32fa098c083048e082401985b107160d5a086c281089204d409b807900c2013c2d882f506f20434074838501ea2a5c1f3808506aa033401b80c906b202341128cf4821b0de417a844900f2013c2d8838501ea2a5c53583e7010a0d54069803706b233dc112822b1ad903d61c285870b02020c6b1824700cb13bc2ae40618186031408680f501aa03340308a59141a32ac6ab8d2680c303d406680d500c2031406185b10272062c0c681311a1204fc14b806507c62ae45698add0502372a1f1c13f0b62239c03280c3018a018407a80d502620a5c09f80cd1a1204e40c6818b031216c42c085890502291455e8ab50a2e0f8c2048d03156d0f8e09c818b0186031403080f501aa04c414b806505022af40668d09156a145c50b8ab3027e02c42d8832d125e0e8c1b48ab1064a2aea032c0c500c204c409f8139031a06246bf80bd0b622a545208a9b00ca265c1f18a99065a24cc18482b115260c9454e406580c203d40988d7f0272063454d8189148203cc54a813f015205cc02785b10b0216241f08409091e0cb434189330d6e01943018108852f156c6d7856b154904fe07a80cd018a04c46848139031a062c0c480611afe16042c4863b053a1754140813f15a60a5c2048ad107c6238a14bc13102720634062806101ea03340c5863b1a1204fc50e8ac91afe0a7414080b1065a23641d1836915820c9456a413f826204e40c680c3018a018407a80d5019a04fc3588d7f053a062c31d828103121754224851715960a5c56c81230f9d0a5e07a818d019a287c06280b1065a235c1d1836915860c9456d413f827e156a098c139031a062c0c480f5019a01846bf85b1052e1f344158cdb0261265656e83eb14a104c62c4858105ea103c2d88ab9148a2af450b83eb195604c44ca482b8b12160417a840f0b6236823e6c589027206342c0818905ea103c0c580f5019a03540308d7f07ce17542ff8281141620ac22487cd1551282e6d288e19956287a415cd2915a51f3607a80cd0272063406184491ad2287a2ffcab9142e11246f545d58f9a32ac50543e79536284c2248a28852f162409c818d0b02062417a840f031603d406a80611afe031406185b10ab6371c14b856b1b022aa41f588e0852f03d406a80c50186156c09c818d019a04fe2b58a15155232ac6eb413981ea035408685bf02d635ea07ac061021a031406185b101ea04e452f8c7d1b5e349a09cc0f5052e04340308d7f199205cc06280c3009e04e42ea81890316063453c882b015617bc2f986c90d521834315865b0d0a286c6d783e7027a04fc6c443e78b62286c63e83e70bfe35e407981410502370c55a45ff94a217fc55e43e78b6216a44f38a911a56290454d8a9f01e605044d8828907cd286e5248a95156617fe07982810281175609c80f5021a01846bf8cc902e60314061804f0b6235940cc819714f217542ff8a2518fa286c09f860d0d9217bc51b80aa827f04f409f80f30502291250dc0c3018a018407a819914f204346bf8cc902e6013c50d8a71015517fe2ea8d65033204e407a80c50b62054c52385ff146631f451bccdb1a9128ce5398a3719e117fe0a98a470baa030c062806101ea35940cc8a79032e04e40868d7f199205cc02785b1015617b42f786c70d921774306862b0cb6326c5198c7d1af203cc0a0828114de2ad42ff811f155a001c0344d79948a292c1a3c3471559291e2ea80c3018a018407a8d65033229e46bf8a1b148d35960308d650186031407a826d14f135962ea8061052e03d44158139021a35fc6648173009e02ac13685f30d521a142f786c90cb618346648173018a02c42d88d65027e04f40088d7705022acc55e8c7d155a2ad26bbc5f30d521a142f786c90cb62a546958a6b15360d241ac848d09422a6419683a29acb05cc6658d8519fb16c466dc28111cd326e64d8a7a999716c45358a9b091a17de0d087fa83fb17dc055413981ea0a5c08680611afe33240b980c50186013c09c818b031a18ec53c882b015617cc354863d03f9209614083ec8f9b29342248a4a8d632b74224865483fb35fc6e6829c827303d40308173018a030c2d886b10332065c0fe8a790272332c5128c7d1b5e35241408cdb0f9a209266dca5106ee292a3e6c04f0f9928960cb819901ea04340308d7f199205cc0278a7314922894079811f1af1332e6bf8a951b5e) (ReplayFast.packedGroup 6 0x1842d885870b0213cc55e82048d070e14341838115251a0e01085b10b0e160417a84f3157e2a3434189ae957f00842d88abd950a00842d88cdb1b252a262d885870b020bd45444ab78ca22a96364865a86ab020c11d80c884c302141aa42058b62161c2c08acf09e626bc47389b10f12151414089b3152a08ec041820504c20322551cdc315212a4e01085b111ce0a046b98a9495170a74544c4f3150b13644d74a83815618dc0844a79815617b42f886c70d6e17743298069000e0be2538c5b114d1019617a806494d3316c53740658b0e16040324a4f825e05d4682827914dd291e2d88a33810a0d5a514c05b047a032243fc5870b0221fa50dc24b027d27961c4849891e7092c6d748e18542234246bc2f506e633c446b810c806f05f403c803690ff0904032481d8b6231623a0c061093118f61c4863c80430084326c3830c7b018430fc5b10931175607580c881eb0bd41b980f487cf08ac11a8a7e826716c40308d3c81eb03d454b40878482355a01bc0f31a2100860108087006e04cc14a8ab907c70f8c2ea429587ce01e40be829487cf0334470429595ba08cc2d88c7d15960dec042804f015617b436385e3052a2aa4655837f0b9e287a14ac5b118fa2b74565837b0466013c05585f10d6e187c1f38add04662b2c0278d25151104ce0438037153602146b18a890266018411d8090806f00840438add15a600dc06980d5019a29dc5548a1f197a2ae410d82948bff2a2456e85870b022b2c279854789b223b210dc23b043500de0438ad3006e2ae42a385d584da2a222a3c08707c704cc1a0c061197500de010808715ba00dc6bf8295904a2a6a01bc021010e2b741bb807902fa013c11c80ab0bde1b243158a89006e2a6c28b8281037e07fa01bc0871512008456e837700f205f40278239015600dc099c1e3155100de04185ef0d92172c2f686c70bc6021c03c804f0476086c1028209143e082c0de8037011e022c1a081330029021e01083e3010e151c14a85d5019a09b42ff45d5810e00841f18547052a0a7411980851b3e05fc03c804f0b6202ac2f686c70bc617541368aa10e8217fa2e7c20d0b9d17561f1854707cf018411e8090852b05fc03c8281052a08f452783e6852b2074118805b03e616c463e80851b3e018402785bd015617cc354863d0c9a0a546558c5306fe17541118355019223cc442839b04b22a8c46c831915491d06106837f0b9f21fc0474547810e0f8c01085470e82173c06685ff047e293a2e7c02107c6021c2a38741053a02142d880c706ae0acc154822518fa367c0bf8079009e02ac2f886b70ca6279411f8a33145213642e749e580420a74027863b1502374455847418b62031c112858118fa161c2798d9f02fe01e402782810e8202ac0668d0913ca23bc26c8c4c8e8308943a0468389a62a2a2a3c3e300c2151c0488a4e8a8f021c0108547053a08cc2d883e318fa02146cf817f00f2018402780ab0bda17c436386b70bc61a0c5198cab18a60dfc1aa835706b2009c15480c9143603a426c8dd514d11a0e1f1864d80c2024604285b10121151e01085810b620f8c63e858709e6021c0bf807900c20a042a388ef11e2151447985d586fe1a0a2a3c3e7019a27921f3c2311b3e3352048c37f01d6151c1ab408780c2021c0488d7f15220b36124829a8123021c04882cd048a08ec54081e315410b3604883e30b620214538429d83ee2af2048c0870b620f8c63e80211b3e05fc03c804f153e29f45488237053a29e46778090853b021c548823f141502463018cd304de2902043c3e3010a00846cf817f00f2013c2d885bd0baa031c112835506ae0d64019801f05520acc0488d7f047a0a745498a8f00760c6406a83e70156021c2f682230d8e193416684bd03ad02461f180850b621754063835700660894523823b040e0244527ccab14490246105802107c6367c0bf8079009e02ac2f986a90c7a32ac14c8079009e02ac2f686c70bc602142d8835506b204d40488a1103c62852523c021153e291c06683e68bab0f8c04280211b3e05fc03c804f0b6229e42ea805b1afe0a7450c80ab18a60dfc5498a4f06ad29e60428061019603341f38209004a33422eac0210b620f8c04285d5148e29c610480331a65023e01b808e948f00846cf807902fe0a446c7804f015617b436385e30b0216c41f18c7d0b0e13cc042829d14fa1364477813507ce0dfc01b887f011917560428d9887c711241f185d5156a092411f882a8bab008422485d5152e0a041f182251b3e05fc03c804f0f9a02ac40ec0630fa11f36140874182fe20722eac3e3089208ec55380b91ac61f3a1f1c02108922b5c6cf817f00f201840278d8d152e08cc52385d5156a1d0405585f30d5218f41f1474181a603543e68a748bab2a5c14087430e82032407585d4948f00842248ad71b1a2a5c1198d9f02fe01e402780b5148e02ac06980d514ea2a9c65e8ab5050209a41c08ac90ba62b5426988ee948f00842248d8d152e018452385f50d0e1aac2f986a90c7a02d456b82331b3e05fc140829514e22a9c15081b914e929c61c08ac9016a2b5c134855f0aa2134c56a4a4995ae161c2c084f31a0223ba1f1c06107c6291e14d8ab487c708cc0bf8dcc827f02141c585b106ae009c09f855a804300841f1824104962aa451bc1e315110f8e1c280210ab6)))) (q (q (ReplayFast.packedGroup 6 0x152614a801300c216c42bf8549010a31f41ab8a5f00620542302ca8d03ce2b7a2e7c5b1010201840a880ed193a004c0f5804f00fa0ddc28b8a2d1482046c08386050d5217cc05580d3019a29ac2e68a128aff0a542d8806109321604043858705ea13cc6c782950026018402785b1014615fc19e808506ae00c415482b3192e297453386b506320dec17d87a10ca61adc2f880ab019a32ac506457f8b02021c14a857f0b02161c17a84f3002601845338a550b5203ac26c808304761e7c06440dd8b7e16c406e45a98026326214ac01303d6018406385a91afe18dc2e782948c6f031c06080871afe02442d880bb00c2054401781e10b0e160417a84e88c5701ec6884091802607ac0308a670122350a2e7c27f0a2e02441c08ac88b53031c03080910a93021c2c085490aff327413d4549802607ac5338d731a8508161b8801303d6013c102807b015617c435b86030a92145c5258d1f146915260278a511a3e28e2102c371018e02ec027805f040a01f405586371a410fa60c08a5114960f9628b8a4087c72a7c26c8a7c869b0fac24f4235846a29f206ec0811972054401180c901ba039c0b8433f8c9e1772043c385010d043600980610b62296c54880810219081600980610b62298454b810d99c60542051c181030a293464e8a6280432a0414e85b10b0e16042798ab309b226b2009c021002616c403187fa8027081400980a3021a07dc13680f503c6345a086c0a300c234da051c0210b62028c66d810c827f0a84466410d802604346cf874115710436051801306e201841a6805b11e6092c09f810d15660dcc55a410d86e2156c030813f004216c4140810d11ca1cd419f80c9073a236a1a6c3e30afe0d341f180a3004201842d8858105020f9462d88cd04f60a8463d8a7287cb0f9451b83e287cb004c1f181e31a290d361f180a300260dc403085b106f20d3424c8ab8869b004c1bc8373040a0084140834d0c7a235a1a6c1f30b6216f45698cab0446287c1a3c20d1101028e00982050146367c07a813306f60ddc3a081f98b623362099ca9f0106358c65940f599be2aba051c0130272028c695837502662a6a051c37901ea18f454d4013802609b41a385a91b4d004e1a38205004201e402785b107ca0fa46bf8ddb015617bc364860d0c56196c0fc85490b9e33f414e8ab318fa2ad45458517155a0d34008801306b204f40fd81530416083450b80df0145173e2a481f907ca01e40278347040a0fa46bf8ddb015617bc364865b0bda1b1c2f180210b62193414e8a99156a0214655837f0b9e285a326c6830a91187e1f0849c8a9307e41a3820507d235fc01085b10b7616f454f8571153a15844d941f987ca01e40278347040a0fa46bf8ddb015617bc364862b0c1a379c6f0824b00b6008403c80610b620a0439a8141001e07e410683850192037c0f48a2087d3152410280210b7616f42d483e9151916a60f183468a930d1c2a486830aff078c5404549868e04e449743e582fa05d45388a92868f08141a3826d0a9229fa1a3c205004201e40278aa102fa0f8c5578239015617bc364860d0c56196c1f2848f0afe35fc1a38a8e8aff2abc01085bb0b7a0fa62b885b11362161c2c089b30a8a13ac4d743e5840a0f8c01083e91afe0f921f1c205004216c41f1448f8b6233721f1c13907c50fa617a85810b0e13cc2d88a7f150a2aba1f2c5b107c73604473427d95520fac5214205804201842d8820500b608f413e837107c909f6102827d02fa293c65e8d41152509f6102823d00c20a6c13e8205047a35fc02d802100c20f8c2d883e581d62a8a1f1c27f19fa0e045594295870a0e04567427f87022a5213ec2050042018413e827907ca021c0fb829504fe187c1f143e584fa081413c8021070a07dc14a827f07060f8a13fc2f50b021624242840f04fd0a5613e820500c208f413c8d7f004201e40278a41012208cc52580ab15322a942f7427f8b62365a13ec205047a35fc010807900c2013c13f80870c4202ac2f786c90cb60f943268079009e08146bf827f010e188413e427f840a35fc03c804f04fe0e1431080ab052a0e0c55c42958bde1b2432d8385040a35fc1c1829484ff081411e8d7f004201e4030804f070a188405585ef0d92196c13f83e595220a740488a99156909fe03c804f04fb02ac01085b119b617cc35486850bde1b2432d8205047a35fc010807900c216c42d48d9313ce123c04888e7136212341f483e5152e09fc13e85150a260abc1a4846d0afd19362f786c90cb608146bf864d052b008403c8add15360a5454c8ad295471e2c0644a99855e2ab2549c17d02fe2ae2341c02119f908161a0820501d6008403085b10d06021c14e87891566017463e8ab51516032411d8aa2951716c40418dbd0f091e2614e8a8915011a0e1028a81004216c42c3858107020e145458ab2840b008403085b10d060dc424c82048e8316c41b88740840b0dc42d887891b3e2b741bd83771a9608123c4c371010d1a0e326802100c216c43418a9301d6239c3c4878b01920a046c34a9382fa01e40278683010e363c05585f30d521a1401085b11526336c02e806115322a6c55fc0eb06a92a6602e817d010e008403085b10b0e1604247878b091a0f8407580c904762a641898dd2953300842d88933065a2a6420e89b4957b055c5294a938042) (q (ReplayFast.packedGroup 6 0x21fc14e8ab309b2161c27985bf004223b42248135157221d40c6816a80e71604008807304f6031443f8ad71a0216042c384f30b7e16c40c48a49135e0a0409a8a9710ee086c0b640738b0209ec00880c510fe030c05b8197026e01cc051809115350046008808304760824012827d04ff03ac1c080c88147028c104427d8022020c11d8209004a021c13e80e300bd09f609b823581d608161c180c88147038c05141378b02161c27980130b6227cc50389fd18ba2a12051c02500bf007403540118b0e1604008805f04a605f40bd8a93156a2a04548829d148a31ec28b84f31566008426c813711d9017e1028a5b0302028c02f8a3a840b05f40bd8a93148a017e63d805e83f3010c037410d802627e417a805d0b6218ec197806f008233cc3e2886680231604008827a80c3010403740118022021c1298205046a038c13e806119f63192030c011010e094c11a827d18f60bd410280e300c216c40fc8ab514de18ec14e8517065e01b4086886702ae285a0fccc7b05ea094c664827f104a2a1c53a81f900a6367c3e6832f015604340678a1c84ff31ec17a86b119f909f62c0858709e60814071805904fa2ad45408ab3053a1e2426c851711da04d443a8cf300d509f61408a490b621264039c28107da01cc56e4253958e289a11ac011010e0e0c1c08235156a0a045244235846a2ae456e82810a2e17fa11ac44919fa008428b829c840b004c2d885870b0227cc4fc89ff140e0a0428b88e518ba31ec279854713f907ae22480130b62336c4fc4073889233f2008c5b1010e004462d801313ea038c52b8059153601cc048c5870b022a5427983e31b9d004654b8087153e0ddc53e8053002627d40718a5700b201846648a6b0122004405580cf1952284a086c04101c601640374011953e0ddc53e80530b6217c435b8653002231ec24e8a9507c20abc1f182fe802317cc35486850bde1b243068a9f06ee004c4fa80e314fa2a6c2248ccb027a2a240088d768123161c2c0827f07060e041f18a9b09e6373a030c061046208bc5404061846a2a4202fc39110fd004e02f801300c20b32009c013010a01842d8810d02a200c41ab80c70409004e02f8061059a004c0f5809100be0814122824d04fa07dc50585170f9d0816030829b00bd043614a80918682017e00980610b62017c52d808102a200c4086801300be354452d85b1010201840a88a31023603b4048863d03d601f42bf8a811afe2a4406e8517053a0194099818302ee29a455c4133809e0d14055406586e20dcc4798ab280bf024400980610b62017c099805b1afe037450d806513ca028a032c5b118fa02140098061040a019452f42058b620214030820500ca004c030804f0b62296451d8cc914ce03541bd80ab0be21adc329837f148e0aa41598a5d06320be41f083eb093a298a102c01300c2013c64e8a591992299c06a837b015617c435b865306fe291c01882a90566297418c82528267024402f85b1010a018414a806582a200c4699405f802607ac03281331afe16a464e83e900ca04cc6bf85a90b620204030815101da024431e8c9d002607ac13e8a19040a013c02f8655149628d454b811b00f60d140558d9f15a6316c6ce82a10fb90d1602781f399ae17c202fc065026635fc2d485b1010201840a880ed012218f464e801303d609f450c804f00fa0f9402f80ab06ea0ddc1a28a3915ba046c62d8a7b05421f5202fc01303d635fc027805f0be21adc30181f30a2e34820f9c1e915bd04ce04880130b620a5464e86830122081409987cf091d04ce0328d8f01220a541a681f3093e03d41bb8132893f351c105807d0b620204030815101da32e40a9863d193a013c05585ed0be21b1c35b85e30c06127c0f18dad01160874508449f809e290c68f8a2e869b173c302420580ca024400981eb040a35fc2d48c9d0c7a0fa42d88061143231642d485b1010201840a880ed193a0bd4678801303d6013c2a4807d015617c435b860307ca0d3428b8995093e28e21a6c04f145a0d3454d43e587ca29422a4c04f152e292c51a8ad300f6046c1f58a8284fb2a9c5478517155d0816009820501460e0c3264205812201946c782950b620204030815101da00bc64e863d040a12640328d8f01220a540408c9d0c7a16c40308151005e03b410282f519e2013c2a480ab0be21adc301863700ca02446c78295193a16c4040806102a203b431e82f519e2078c13e45498b12160417a840f0b0e13cc03e8ad714962b4c68083eb0ef509f65538a4304fa01f46884205818e08241024065802601841c280650c9e016c12588f314be02042a48cb88d0706040bc80a318b628f2327c0911b6e15fe0488d9a8a9303242df857e80cb0e1403085bf0b6215240408cb902a2008c032824b019215fe07480df02e101961c285490c9a024431e8065048e15fc415464d802601842d88499014518f603080d301aa3384512457f855e0dcc03e83e70b620204030815101da327402780ab0bde17c436486b70b96180c505857f0c6f28fc51586d9093d15fe2d8808100c20544076804f037e005401c81e3145d1526048801314b207a453242958026365206ecdb51bb62a3a048c01303d601842d880870122296c14e808102a200c406e8517021b34cc55a40dd8122043411d8a908123021c03082950a9235fc11e80dd0121) (ReplayFast.packedGroup 6 0x171c2e2407380f605f414080730275021e02e831080e707fc6b7861080d71a1c31f405f8022353c02f40658c82198202fc06d00be004411f829b033232f40098c5d1ad2004c4f88a270b7e16c40b689e902ae219a02fcd7300da004c0484011810e004404080130b62017c0c381510046006c07089ff13f201f40c38cb902a6173464e80130b6227dc4f68d1313d227ac1158051030200f4032808b0bca1b242f780ab06ea316c50140658026082c1068d4713e9017e008801300e60044009806b010e017c6bf80dd0022019403e8c9d002627dc68389ed13e201440c082a113d603bc08c810d0326280c1ba81f3015504360098c9d13da014403e85b11972054c0d586190c361adc35486030be6042405583e106e20dd424e8a0280e701944fc406b93fe019603980570b7e01ac68d80b100c9041e0778119020d021e0088c8700be0044043801313f201cc02d8c7e810f017c04380e3002201cc66640f580620bc2043c05f047a35fc0088c9d002627fc4f889ed13ea01f40bc80510462021c50383770a2e03ac0a68269121e082c2af854f0d4e1aac35686b70d0e190430185f50c6202ac0fd81a7001e041a048c9f50a2e021c5034073810216fc2d88d5a80cb05c465c405f802232746b8403780a2014c51f40118022004c68789ee8023004401b8013004227e2008c037004200dc0088d7f0b62316c03940418312032201bc0111afe332402d801300be01044fc8ab5152200dc14e851701ca07e414e8aa1002627e42c385810b7616f41978571157613a4559856113a900de5508a6f01ae05d400989f91afe0374125803700ca2acc02a82af015617c435b8653070a15742688abb05f60c5c62a8ab08083017c0088d7f03d6004402f809100820a0407a805b1a1501860e081d6808303946bf805b151e29ac1508041065e018409c8a6a808335fc5478a6b0542043454d838301ca016c2d885810b1204fc02084930932065c635840a827f2a3c53582a1027316fc0b68341142504362d88dd881eb16fc2d885bd008233cc02287c506de20c44198343105902466bf80130b6227d44fb89f1027e094c14081b30542092c1c8803711a223342ad89fd06862324502839906d2231c18b89fa80bf004402d80130b0e160411e805f010e024407a89f88123021c02f8011047a016c00985870b0202444ff80f581ea13a40e081e08123021c02f8011047a016c2d885870b02162404880e301ea13a40f0801d005601bc11a8339027103d61c180e30b7e16f4197806f008201141b783a281470c0c20540919afe004c503882513e9017e0088d7f1992016c00985b11526017c4fc8ab5152229bc55c80e306ea1124043829d0c42145c3c1810d15662a6432d86c90bde02ac0678ca9142d017e02f801300da27fa02fc011010e0244071823d1afe016c2df85870b0203d40b680a305ea13a402f81e081eb038c02d8ca8806f0e3c4794011806e29540088a5903ca299201bc037002203d454041af80ae07e209cc493032e102a07acaa103ca2aea06cc0db037100de01b858101b2062413d40d99a1a00de09c801107ce160401b80f5150e2a9c53a80530542035c06c829715a503d601b80f5032e35c207ac01102720b3453f8a6d01ea2aa40298344806f004409c83e70b6200dc5438aa714ea014c15080d701b2316456940d9802627fc02b8a7502fa01e42df85b11b3e02ac48188d50bda04d436388450c2e33cc0b681af01b212846358ad0806f004409c827d006e2074166c01102720b3410d80130b6227c462e8ddc859b16fc0b6834705421d2416643478b7e05b453b87c514a50b3615082cd06ee0d141a08a1e859b16c456e8a230892055c41d403787ce29fc53680f5155e014c1a28aa9059a014c0be80790b62285406780ab0be21adc3298d8d018e12741f08037148631ec674434587ce05f403c85b10892240c3fd81a9034e12340558d590d0909f640e827c8683055c42241b38026281c4fa89f10a2e0a044704139827200440d98a87154e079456a41b383660d040c48d70868306cc2c0827d052f065c13d42538b7a088c00989f5052e27da0d9c011002606cc4ff8a97050207ac1298a97154e16f41118a1d041a22120f5ca9705022a9c53a82a111a906ce00885b10682316c0d98345068e094c2d88c5b002607ac5014347850200442de82230042004c2d88c5d068e27a21a2c013004227da0d9c01313ea03a40d98cf318c10d061c285b1093209f2166c013043627da14bc01313e20a5c4f442958be602aa13ec011027e086c2df85bd044605b413e8281052a0b342248a77052e287a166c5b1119a2204150820d141d0a562d88a6d142a2aa40ab8449106109f62d88a8f142629ac54d81570542112441d413f802616c44fa89f713e23174140813e84a70104630421b8082015c68d402180863182008c011010e35cc12940118022008400989f9026f02c405e88a880db010c640402180da00840098d2f13fd01b62c0827b010e008417a80110162030c05b8189032e0244197806d026e00740208209014504de05880bd00dd028e051828119fa11243588a77143e145c0ab88328147284c5358abd1535024600985bf18ba280c4f88cfd13ea086c0b68abd13d101ce0098c5d19fa27d2010c011018a21fc0398ab5053a008428b8d73152100862c08a81018a))) (q (ReplayFast.packedGroup 6 0x17a623d81708a9b0114651444d97ea078c5f7434b818a02d40dc4341816a02cc2ae422785660d02002c34b0a9a113432f400385020834002813b0006003c11340058c26172431785e90bde00140454299889205020c2c18504720a62113c2270bd528160bd80f3021d280e160858c940308bc0ed467f8302043a22fc45f0cfd27fe1da89fd8b3e163230bc617067527ee25684c093f312c4267469b86b6123c34d49f78a8a12bc28c49f58a82026c11149f385a20b8401a40f5803603d24f8c5330516095410b46af8ba21aba4f7c5370b8927b62a484a6932b14d44ca49eb88d6129a4f4c5270e49279e2e1822293cb01fc040847f02dd028e2cd80a28d4f1a9c1a8499984ae1b664cc86d90d81275605d80b7010a0204476849b061926b625684c291e7020c47989ad02ae056c5cc49ad91e601fc0418b4b02aa2daa4ccc50d0b4526562948766925f02140408477076e0c2a479c07f010602045b18bd902be2e3a470c223017202b413448db91c2236c5ce815b16d923864708bda91db021404083bd06151b5636a83ca91cb1a541f1857b098523865c8815f16c9236e0aa8157169d235e0ad8b72838f090c0e381e0919b36ac6568d1c919708f445441cb83961632464cc3d083a121c463c67b0d161292454c1c103c12206073826290ff0ddc15784d905fd21d60c580c890cf13ec61d8c1309b230c2418c4ad098d20be0258636867f176436042f9867e0be2416cb5702462d0a336c1e3169117ae106808b0bd619b2415c17b01e604ea412c23f04c520762a483e48fab314c5aa47cf81de03cc5a247cd80a22a0a3e2c04b00691e7e25b868d8b3a16321e7c0b50166156a135c46b09461a2c3468d4d0d7a0f3c1e683170aee1682132c26b016609923c4c82f051a232a3c1c4ab09851dee1db83d68e93174435042f3830e3432174c2e9003e0bca3a0c3530db317642b246d781be028236ac49f07c91b4e23b83b707b11a8e29286a28da30edc1ee46cf8b3e103a366c3b507b51b2e2c584cf00960ad417546c9876a0f62363c68b09451afe36185a48d6f091414d46b58a5a0d72359c2e307b912d625a84b300691ac61db8308842b096410a46ad9aba1682351c07d00f61a8a355c6bd0d411aa61a2867d0d4f1af42d246a3895a147234cc07f01b6032234bc049013d114e1c6818707fe114c24a4693831a03a4102469180a20fac1ba8c77021d0a4e11582a1052500ee01d831905f60cfe19f80688d0f063c07b81488d0b15041b7468383023472340c149196e03ec1844677867206ba334c3fb065a19a431946758332126a270c4db09c21632338c4bb0b1919ae06181b88cd309dc332c2bd05761632330c5fd05d5196e1c082f0835b121c0d6465986b20e8a32ac01b0375194e120826280830164020464f8ade15b42e2464d84c6192e06383a28c9314e42e2464188fa171231fc28102fa04ea31ec23f033208d22fcc1990bf118ee21d83b5191d18de2fe82ee8bff11c41f345f9849a31a22e5c5cb0bcd04062fc81008bbf177c2e58ccf0bfe01a231ac47d07b118ce1c082528c630e041d14629807e0402310c1c503ad17e666285f88c370fac0874619808606ea30bc381010d06c60c581b08c2314ac1f1460d98e2131a0bac0f302ea18162f38ccf1a39180e06f8369014117fe0818415021117f615b82b50b1901ce0ad80728beb03a41d145f3823e0d1a039c0f100e517c6208899880e708c403945ef80f635d22f6c07d1531179602a8d2486eb0dd4673410782ee041a13fc05d04fd0d3e0bb834e811f01dc0474069809e01a228fc5ab0a3d146e2d5851a8a3b16ac28e45198b561462225c5ad089513162c884c4898f1644263413b80f204ea049c077012504f603c813c828301e40a042fb80aa0bea045c07701150d2e03e834a85f3015417c42ff80aa0bfa17ec05505f9076e02981da821f0144087410980a20422085c05102150d2603e8348811b01dc04643cf8b260f3a1e6c5930799168e2c785a2889f16b422742838b5e0a0a2d3c58f0b4d0f2e2c983ca8993164426444c18b221302261c5910985178e35f86748ba31afc34b43e38d9e0f8a2e7c6cf0cc9173636786328b971adc2fe45b98d8e378a2d4c64b0c9115fe32586348a9f192c31445498d261a422a3c6930d0112863498676893f1a4c338448f8d2619aa22fc6b30d451176359866888b71acc32c44598d661a6222bc6410d59113634386aa87db1aa434243e98d52186a1a6c6c906990f9e36b85b887cb1b542dc43e38d9a16e21abc6cb0b710d4e36985b886a31b442dc40158ba200521a6c5cb00290d1e079805119410d162d6844c868302141a840a580fe0292050c07f01410c46042835283c3016c0f0420981060822101c083040508060418200840f020c103430f8b621162186c5b108b50c2e2d8845c861316c422b42f180ba0c2a04fc07f013d027603f809c822f016408b406f80ae01ba166c0811885052e040814a829302040a4414f8102053a14ec5b108bd0a5e02e830c84fb0174187425380ba0c2202fc33d00bd004e0098ce483ff0ae463741fb8026281a0fcc013140507ce0098a0083d7004c4ff41b3802627f20d5c01313f5069e00989f682a3004c4fa414d802627ca09fc01313e104e600989ec821b004c4f540e1802627a206ec01313dd02ae0098a048123) (q (ReplayFast.packedGroup 6 0x13a220cc50f0a1a24fa0e1c1c303ad0d9e033881486b30edc187416588d205921a7c58d0bfa06de25c803482070ac431940c18712285a046c557018e156202ec23d03c1009e20c841f084a2612012c5310981005e2988c4a800b016402b8027002e00140128a1b1605009618f805914362f1a002c027002e0014189819d011a0c6418f802502060a940db805900ae04e406080af00ba016c50683a90b8a15a45af8bcb17ae13b40af84d90e1106de02c8365179d040e1898319063e01640818bce811b0c4c06080af07460014013805900ae06dc571815f033a005c18980c1015e0a9450683a9069e0d94046434f80ae016402d8b05027201742e28569161e13b426b8708854b12040b841b7804e005c02b80590626040c046cb09062e2c3a013c027011a0c4c06080af08860e8c1358444821711f41ee410788ca0ec41e540278626023400b8005018202bc02d8057020e1be408d81b7088a009c50d8b1309ae1e740858770804f0c4c02e805b09da0a941b38026854b030405785690751009e189844507aa171402b8027027d06de02b8a1b163d042e17183a2820f1b840024101854a169a077c81d094d024e2238494811b001450c808c811f057c0aa8b68811b0014046811d0dde10cc37b408d869e015c002808d163a005c18980c1015e2cf418b8b3102062bac32c8106811b0c4c06080af000a005c1a783a306b2015c07780bf017a06dc0a984a115d600f404783e10216180467f8093011a082c0688263164d023e02b8017017a02bc1a781b7018212845758153011e126c59d408f800a00f407780170202023a2efc2a7094e152432344a180ae0c4c0818b31062e2cf21a7c057000a02f4057811903722c720d9c53d189d05d62c2827a820f00f407781770c0a18a2081c0c1015e0da41d1408f83060fac08440179436005a01cc25905160a9a00bc0170072017402d8bed03ce2ff2026c59907de128435f4039807205dc00b805900ba016c5e481e717a100e600b8005024a00e418980c1017a02bc02e802307460ea41ac808f0366040c240847906ca052c0ba8325009a179c3148b7c809b017402c804d17a2333c083417580ba01645bd8bcd17ca05d431441b3818202bc18983a907460dac081c05d00ae06cc32781e700ba078c60d408f818202bc18983a3002e0174002805b011e2ddc1b48c0b064a303a047c05900ba016c5e480ef018202bc1d18359024a034c01c815f0c52040c2f383c9199e177c1a78c0d07c210f200bc05700ba01645858005011e286c58c817701de046408486010626015c02e8b19018202bc1d185fb002e00f401f8ae906d22cba00bc35919fe015c02e8059161603bc02d8b21009a18a45748369165e0d8c00b8b35164a0ab41a6462982be284a00bc0af002e087404e45fb86b217ec67f805700ba01645858b19023203bc0a98a1515d20da43148b2e869b01ec0df834c942b00f4509c0cf011921fe2cf827a8dc3046437c4375899e162c1ee408f86260f8402e80570dc2110c59b400580ba015c002808f15f2015c57b8057062e2c021a4c445088609ae23e8203876a0f72047c203064a023c02e8bb484070174002808f1761033636085a6811f001418c831f1765001600280258626030405783a2800b015c135800500b200941f58aed063e2e22012c00504d60c4c1a4831f06920d641bc80c1015e016c02c8bab17120d7c1b483a903062edc5ad802510fe2f042b581e3175d0096066807d00b62eac05f804d004a19446758cff19da023c117820b04062eb21a4c05706b20de405e805b00b201340118aed15e60d941af836915f60abc58084d706ea19445528349088e1124577814b143605c2135c05d00b22e1402b8af9143609aa3cac5990b490c8618d8321165d009e06080bf004e291c65a80108f1f193c1d4477d8efa30a41938c2a8efb0c8c1928c308eeb0c6418f831d18590d9e06080af06ce28541d2431596720c5459946b38a7617120f5c05f03d509ae1358ba0800b1acc00280670ddd1ace02b8aff000a1acc37784390f1d1ace02b86b2800b015c002877515fe1ace57e8313018202bc1d1835900ae1114221847d0d660ed41ee835f15f6015c02d8af300ba2be45808a1309ae1dc43ce4775818202f402e8059082210cc213841b0eea1df420386d309311de6256852509851dc627d85070f2914562c585830815144e552861c84d7047c37c400586260304057805b143a0c6418f831d17562efc5d983a9074628341af83650abe0d645db8373055e284c3bc8bc1046e1364002879d0a26145413585a70ee21aec171869509821e523bcc77909e1284e1578373018202f4268849b09320f842238a1305fd287602e805b1752079c5da44f18ad21712276c4f10b0613b250dc0bd015e06e250cc11b0df1040e0af81028d670ed423e86b2942f115424c4a15804e005c29c853705d9284e55b8348942311fc1ee4779818202f402b85b1093207e23abc5cb15e22b840ab8aee8b97172c573815b1621172e0af815515c9040e04685cb02051d4629b84ce8dd314cc264403b855600ea370c6e10dd21de421a87508dd3107c21187568dc31bbc370841b0dd1283e0ed8caf021d283606080af075214e41d14a0b9626079458a4a0783ce07a45f5465f8432098a317c47b0b89184e5d78af503ce2e9a2f5c4b109dd) (ReplayFast.packedGroup 6 0x109c07b81430932103c21e851105ed1df6076842713ee2a1c136826f088a304c61b8c31187630d43be8bd293ef27dc0b381b91517062407e49f7884e05ac07b81430932103c4fb843d14f6095460e4a89808e074c36b4a87833234d424c49698b1e235a487c53714fe12cc26748d5911e243c47e891511aa243414385290b2625a2542c317166d0c4623d83c5028e0c44541ca4106150c4623d8a65061e0c440a38c7294f3051418742f789260bda522ca790ae12526143828b11a9249e1058927148a25244a28937129a11ac2d585290b2e13f43564a3d8a6a085a463c4fd12891f7e3ef8a3c916b22d44634a8181f2163253fc1d30c0522e645c88c48c0701243014a7d877a299253dc8b1115a121c4554a79870a0e8a53bc24b03c129d660c8c2505022fa2539c46d094d29c60a3830a94df259c1a189a894db11ac236895694d7167c41849f7983e309c1508c068fc311fc4fb44278fc2109a43fc6470932124c0cb887e85ef0bdc4e04427929a264c21389c094d31fec24387f88003015400046cf822a1b3a342c4810d09299e64a816894cb11ec18449a1837205a2494c5990b2e26823f0c7e11251298e2cd84ea8e3b001438e429785620a5a530cc13183a078c59e4a5f8b3a13aa52ec40f06061112384c58f0e1128e62d584671471296e2cd858d036f12dc0db4a59946a00d252bc42510052956218880285a70b4c1ee40cd819a130a354c41d0d511b2621d86c894a7012c3104a518b9a190a066c459019926b62d38c4913591fd621884170fe9293e33986b8949b019c0f845d18b561742463c9a908ca261a45ac46b08c625fa20fc463083e231c61e487190e2148c294852511691abe357856490bf0e2c15f8a3288bf117c28c485590aa217a204c665010d0e36204840b071a1262354c5990d51292e06283a291370efc628433f8a1a096c19f46c788c61b1c22543e7851606a444d83e694930efc2c64a4591f20a2c44a4a4381b601240b74a4187120c4250fc4b10606284a4adc95b143d036e0b5816f01b6028245cc89509f622e24d3c4b10d1922f62d588bc8fc310a421684310fc125f663e84049253261c2198926924b261c21b87f2924711ac23289a6907302b405d83a88efb13643484415882a1df441c8924882b248c4948414926b118c4be492392f2261421089229253105c2168928882b24d420a899a924b25ec20d89248d4f163c3534a3f831605aa3efc437083a10cc3ef4a3d947a109421c8928947b1f8421087f4947702d424a416d837205b206cc16b01b205ba51cc3570cf2311a4eec2b3062122fe45f85270a52228245fc8bf0a6a25d2459c8b30a52148c461489f890e1b1c61e489d913a149c2948523113d253e21a894e917722ec29485231181272627784eb071e094a490c53d124125c6097844e917b16b44d848bb93ba14bc45e48b393be14bc45f489d913a25c429a88ba90b311bc2368858913b14b4297889c90e321c4297852b116521c64e485331175208e4388533104528de11e8570946b167425c858c907b20f4231846d12b920f64b38467135120ee41d846310791ab62c786ac94630b0c1ee4a2f98921682516c53713f128ae2cb89ba92bf166c2c648218a4a14a4410485792be11b4237885692bf257c23a886a869f16741a74a27944e259c23a886e944f11b4237885a944b26e4236896c944711dc1db8a2180960f7250fc97f08ce255a50ec53307c5286e1bf8260943314c416586d49407012c17749698b2e1a9a4adc46508e211ac4ad44f58956165c27a494f835203ba44dc5a90c491b562c986d4814b011c05245d18a4e164c2e88350857f0afc50148558a4a21522f3c0eb04c517462e885e690bf217c29985311139217e459853512d1215629485271135214642a894f10a211b442f494f88de11d44a7485588e211ac2398854942f011c04f496b8a4e14944b544bb858212ea50ac37f0621284e2cd84e8941b0ae41c38310940f31c42614a01834a067c3fe49f7987e0f623cec79d107d0eae1d585a093d311f417283dc8ebb00143ae47098b321c22363c67b0d8d24ae519865985820acc26745d78b2e19642eb492185b627e2471c0e90751235e1f186bb0b4d214e075826890731074219892090630f042c642f7936a276c4a689a505ee121c617481d8782044c36746898cf21a223f4c4a70fb30eac2d347d7830e03223e9c7d305ee1f623dac523139d1d0612d87408f3b06843eb4789865a13b23bec4270852104c4954775883a1fa23b8c9dd0a56272a384c41d0d4d000e1158002889b281c226469183061a422f8c1050be1179e29285e68ab316642ac4165851205921a6c05306990a663ba877c82ff05fc14c46f7831a126a2f7c2310bdd17b61b985ec8bcb08cc2f240c1832603022ebc52313ed04c603c85b100fa298463e8a5f00f6295c6bf8a550262299c2c385810bad1bbe2d8814f006232dc0628a3303220042370c53513d11afe2d787428403090c10046ab84c20c441db82b307b9175e26c84f30f410be62eb8c44800329e4000800d05f1196635585a4867f159419f85a68c8f0e446984629837e2802302c789050a0a2441c45fb90ca0a24471455788ca155a2f3c2cb1061156620b83af07e1155e239847110a5135e3da87b3085a1eea047c08f11ae2f82260c59f0b3a0a5a250c59d0962))))) (q (q (q (ReplayFast.packedGroup 6 0x1e6403f808102d21e6437287050f5a1afc37686e10db61b7c14d85090de6074c37a81f50db90a6e36f87ad0f321d54497858f015a01fc00c8081033e0a6c37d81bb0b96142428884fd03d21dbc3a78773054e074c49089948df71e64056807f003202045c582810376236c57881e704da273a14dc0b9016e01fc04080ff17160a0414d88da8dbf1eb43cc892f017202b400c87330dbe03fc0cf81bb15e214240f487390e7a2e6a36dc7ad0f321b94376892f0e0a1b6a370c7ad0f321b94376892f0e0a23cc36dc6db0df61c041428431125e1c042d886bf0f5a142428884fd0e0e1bfc385853703a6269c4fc8921075a0b0c37086d48ddb1bf4479872d0e2e074c3a381f50e351b9637286ed0e2f1d143d646ed8e5e1b943d6876515be1e643d68509010a02043c087390de61e5c09a819f06862f7a372c72f0f32074c37687170f32021404086e511421c9436e8719068604d45ef81a10e451b963cc808500fe1b9439080890e621b7c39d834316e2068439b47318f3201fc040813503ea2d8437a81a10f191c8639881f50ecd1b9604180810e061cc4372813517b206843b14703810a01fc041808101122de45b18343026a1cea376c07f01061bb438187610e42022439a8b6b03421dfa3aac28d05121cb2397c7ad07321cbc28887548e5f1eb41cc8759086614e43cc80810eda1b8c37f872f034204d45f0844515ba1d6a3b6c5110f59023e0478ac68eb31eb428887588e0b01fc230876d15c605c438184630e091db603f8081125e05a4572847308de1db2572c70108d61c12571c46f08d21dfa56fc5090e0d2b7623e82e315412b6e56d876308c61d8256dc46708da1dfa3b2c7ad0a121d923adc7ad0a121d6a4cac64307c61b864ca86e111411d162848744897f12fc3534799816e02b40dc445f8f5a117c286879888bf14243d6444b8686149c22f844a8f47079c0f48ba68f0b02e405b829a8e6b1cd40fa87848e7b074c13147278e4e1e8c0fa873c95b30ef414e4ad78a7a133a56ac5ab0a4e11d41f1490190d211bc4d4483b907611bc234890095a70a3c23783e2898b3124262469781be0da434b47ef930610dc3f747ff885210c43ff4a6994d2200a568c59d04f5158e2a28562841b0a1c10643d788fa0b8c1eb4acf94d600d2357c6af09911b5e02386d6959b226c159801084fb0e0413e4025858e0092565c59308e60f8a0afc15f02b605545b7415f96ce057c5ee49cf939e2d22564c01f00dd2b1e5ab8b9502ae2e8a562cb9302ae2e7a4e7cb8d02ae2e5a27cc9cf09f1275e0af815b17c5273e27e85090a1a270a27cc9d7139e13e44e249d789ee14144eb4ac38a16273a560c24d0ab5176e0f082750bb52af601682ec82070cac08149dd86fe277255bc01b15791bc655b86f115e92af601882ec8cef039433b4a8981b206240b54a4181ee2a22457c3870572021a452c8a512121f740d08844914b2294437819f100522960d481a50f790c3e25b830509dd0b062c5830f06160b0452047c3957a1f1c21487c28f932294457842b0f912af621b843111452aee234828907c519be2d8866e9573163c23a828d11ad25f6636897c9397012c4934973939614c44b9461b8306186a55bc125023e2e0a1acc47706b114fe16e853f13f12ad623683e2956711b42514345826a0d1200bc4ab002d2ac616e8750955b046c08c8b1e955314dc553c2dd13f12a962728a769193118c4644a4588f62912342c09b0d0927ee29289fa8ef711dc3bd41f78b622b3c0fb8aa398fa0042149c179052528762c88a1c91cb1644472461588ce0d420b2c469076203fc1e6861502c90126024816882db020403f816c954301fc042836e950b0a645988a8516792a7e0898514953b30dc617831f16752a6e138858c9533268c4de848713612a5e2c280fc81a312cc16b84ce8007034400146f1824a046458344338de210cc21b86e28de31bc421c87588ea732f40084425884a10e43a944e389c6163254ac59d09dd00160e980048e1311b43844a938aaa0822335c0b30cd52a460c38c949493098400843418b3e2922109c2770b1908360fa821281c3069c10680e085e716bc2d588f0800b0d04002816f05e605c2547c2d707720f72418c59b10612556547898508da2552547c46b08e225920b6c0ad016e05b2536ca6d130e11c44b34927810a249a546c0ad0172098a522c14702dd1efe1de89fc8c9b031c3df4341868212042e085370c9a03a45224a67808a01c21a0c5370c9a120423f847b0b8200145228341016228b46428a66949702c45254341948a0d042b84a8b86822912544c18f022d2a1e02584ce94ff09540f8464d89021932523c28b14770a14442482599822092326c0eb0c991efe05a8262841b32943df820d02a1192e059864a93ef064464a4927856600d2487c90f17462bf408f8b868b7300242dc490f91aa2c340928bc491ab046408d8b1c91730914104489b948e0042002ca7f000a11fc1ee83df0efb0ed4221475d93fa0bde535889a812b02c451d4005884e0bdc48781d314fe28b423d807f008e073c0028c510622051c1e2871d02d602540dc471d82862a2c0b540058e3a001449342f783a62a2404a8481117a243c53f8a2d00fe14dc3ae8427116a235462884cf0b16161c2c185c50ade15a432d8363072a1df445c892705ee03f46c5816a85ef) (q (ReplayFast.packedGroup 6 0x6fc38c828104260f842f28b590c3a331c0498140843301ac5a9837b00ba2d2426c8053168605ec03c804f01da008c0148007012a34441f586fd046a2d6204ac06b16a6014c5a180ed004600a400380cb01920e0c1bf8b590d222d5202ec02f044a0254031805d1699025609780950432090c124823d16962d3c11b8b4c8433089410c409580d62d4c02980230052001c1b8837b06f22d745ac824b019203f41e283c1012908961128b5a846b08d45a6423780a62d0c03c817b01da013c0288d83198e18fc1408153052606d45a34225825e01ac02980230052001c11b824b04720dc411280c88473014c035812f046e092c0d184dd168605ec03c8b5300a2013c076800714120a5463a861b140a2d641f08391093a0f143464237952e13a4118c58b01f905fe07d822c80d70e0400d806b02fe01c4570417f82fe038e3838b4c80d7014c0358c750bc20cbc570817f169a018c196832b105a2d6c6d58b5080d7014c5a18231169e01ac0bb817f168e2d340108ae10cda0924071406b80a62d0c076806a8463014c5a180ed030201ae68e806b15c20cb4416406b80420cc40358b4682ff014c5a180ed006205fc120823d047e08ec5ae8b49169e2d2c118832d16b613543148623065e181c570882d0d0508c612982f107c2134433f822f995e18a20bfc029000e09fa071c053168600bc504818302ee05ec5ac8b47168a114c11681e08153078c391405380a6038c5a6823d169201b40548ae081c71c2c02980b30ca9014e029826f169d02a60f38b5a80a703dc5a280ed005e02a402985c901c60e441c58b5916aa05fc140813c81c709cc5a4802916b6001c0f281e7169a038c5704053815203dc5a2817d00f2013c1398b4900a6068c14a80290046001c1b880c901d61c345a641a3804600a400380cb1a7d02a607b8b4502fa03b40118029005e001c5ae822f019603241c0838306fe2d4c5ac8b55089202a432e85ed027b08245a540a987062d641bf8b55089202a42e483ed027a12340a981a318f22d1a117cb5d045e03dc5a28079009e05f41398b4900a608c46a98623046e13545ad423784e62d2401782090c522d2a118c0f706fa0dec1bb8b5916a62d5464188ae845f16745ae80f7168a05f41398b4900a603e400d802f141216342588209169606fc140822f0bde082c0eb422f80f2013c076862d19f217246c1814106f60ddc2238b5318fa2d52116c4df09ce1632112c0eb01ca08b210cc02f03c1013e10c8225005e08245a58231009d08ae26e84e28433008c5a4823716ba001c1c2822e842708dc1f584d90e2d072607c8212830b1bf45a6417381d6001c0dc413781ca06ba06bc6230c5101ae0908b56800f01ac570800f16b6001c06ac1e5169101ae5ad800700d3079c5a4406381ae03545a3802115c1013e1368b4e800f1bfc061813715c2001c027811f00ce2d745a38187031a070445487cf16b22a942688b530c360fac1bc86090cae0bf2003cb5b15c205cc0618a0900c607a45ac8b4d04e609b413a8b43169e001c5a3818711022d143e78219068e2d2c30086070502331c035817f028206145aa844710be2d72031c197033206345a18007168d013e5ad81e716921bfc08f8b47020a20b4028806303162d3c11c818d16b20df40c38b4500f205cc0fe845716b6062c5a78239031a2d641be80b10186013c2a8855f0ac209a45a6404f818a030c50484d109a607842ed8b5303920fe4204400d801a2d2c17f84d1038d001e57080d3169e05cc05e80b71412013c5ae822d0382232c133827509a213745a9858d063e08ac5ac8193168a1f3c2f988cd0c1231d45a886570bc21c0403483c5000e0bec1b987d4845b08b4570404f95c2013c116c1e91699013e57080d30e4a2d140c98b5906fa08b45a78173017a02dc0278a09038208ac465827516a6137c2c680fb0e022d446d588cd0b721772133c0c309ca22a2115c0d302e602c4061831f07d60de40008239045608c45ae8b4d169615ac10c82668e4b08b4570872716a60dec3924727838203cc1168ae10e4a0ddc5aa82b902e6031405e8ae1141223345a8804b092e0cac49384df14d6094a392c0f300f205cc099422d846608b45a58d7316991c8e0dd8ae081cf039c020472180b616342fe80f9187e0f1a38dc32f1592315a0edcb490dfa003e0368b4c80170604028800919da3444691800f03b50026004800b141d1c66112823d169206fc38bc1db195e28120bcc17702f22d0c13c8b4e8e1b0394385cae10e0f07a45ad40e380ae038c064470580f608c4676422f845208bc5a68abf16951c062fe87c48dff09cc5a144098b0a282426884d308122d4a37ec1e516b5180e1af89dc843f087c30146fb940a3644415416582ca202237ac5330de90596439898d11d605944d546f58a622282379c431086e26021fcc3f907e61632376c123025204ac5c046e58f861f221f4c47b14f106b61c78aa509ca00cc043410982f631d42e483e9021206b409e45df851a11bc2ef444d889a282c58f46e18932275406446138c261b8458081e317551b863d181e515e51b7e0f0827a8dbb16bc46c416382c627c236dc5311121172e145828d1035117e1da895e882f0cac26743cd875e105c1e6429b8f32117c14d87ad03a614342e546bf8a7a2b7222fc29b08bd172e03f808102d21c3439388f28537) (ReplayFast.packedGroup 6 0x5041a881d3117d033e28380cf12d9032e23b83430ff60d0c293847708fa29bc2c7846112060a344a7870902b9022e23b847d004a022c09a8527117a11842088159126e10ec4ce859901961a9a0acc477004a022c45e81590fc611dc45e802501160564230841108761fec44f87f882b311dc23e81350a4e118420881a102b2058421d85fb0b1e03ba0b0c41107a2110c29385bf02c2165c4a289fd11f212c455c81798a1225020b0c461026623620aec9330876265a0acc1a10a4e11dc2308599119204cc473413592ba259c48f843b12b21f9c0d088c8811711dc45e847d011604d429288bf03a625b209ac47d07aa1184208813512da141c0abc41112d20a3447d413588fa11dc4ae858f08c2170c067814107ca1ab42a38577089e04d446e414188fa0a3c0e988a0819f13ec26784b112dd022e2c78477117a11842088527019e022c0a089ab02ae17dc077415788ee0a3c0e988ac819f149c06741418a4e05ea067c461019e0d6c1ae82c7011226e40e988b0819f163c22e835301970a34484408b88ee22f423084110a22149c2c7808b06ba032c2bb85a10d5a1b0c0b089ec8197149c06580ef02ae28e2065c16102ba129c3448c468117149c2c786670cc6117435e86790d1e0d4c2d084a702b215dc623402588ee22f423e846110b621e44348527068621ec0458873095a032c4278507058e0092065c47d10b611dc434834310de1184208843b0301022e43d847d10b611dc434834310de11842e1808b109e10ec553886510ee0ecc24384af0282112a045c87b0b1e11f442d847710d20d0c29387110e2a21bc2308411113e144406587bd0916122403385a711ae1aec36086c30b9e1a7c313845b0a920d6c1ae8329094e0b1416480cf0352060c17f865119fe05e404541838bae12bc28c851d0a961364107825d03dd060644f886482f7141c16384ad004b1a6c012417988fa216c23b88690686118443d886f0822163c620851111ae1aec36085cf0c4e0d743de8211149905de1e283c318a105ce44d858c80cb01942838a2e828310742cc83b3187a121c33e86bd0bc6168426983ee827b10a435641338b5e0a24353410f8af6312a076c5090a66095426180cd0d3a16a42a78625025607c2071c4b7060a13a206bc3030bd503561598a328197118c36384a30aee0eaa013c027019610c421b897881a71ffc3f740cb804e266c013842b12f5030606088010fe2104c3fb40c181821fd43f540c188521dd2054c53b0a820e92006c05b0019029e1da83d6812b1614049ca1105861322035c47f07b20ccc5084069875e0b2c23883ca80cb141c264406385b2110a02ec5091371015600d80da80a7248c49a898480a3037c04e404f88fe0264172836e8087093443a403b80ae0cdc3f0400f8b8205c2000c00f15c2038c0758000801b070438040098562094a000c001001e1c2a000cb4d00022d6a003c23b0cbd000600084d1008500060078ae10002016c03440018536003c5708001000e28240f38b491452070413a837100121c045a8838116a600ec0068d67168d010e0078ae103ce232c5a4400f801e03940218b5d16b60a6c02b8007070a032412580d480872d6c02184d109a62d4c072871a8087076c02187a11a5e2d4c1bd8b5b18aa2d4418b82ab05f6195c02a8021168e071c5a5823302f207f403188cb1699010e6978b5b0a860a6c02b800109da010c0e08035096e1674274400d823e1bfa005c11707ea0ff42c6400981a62d1c0318173169900060358b5300ba2d14000837906e62d640608b54800300245ac8001001a01945a4806b16a6014c5a1804f012a01445ae84d90016024c5a74095801a01945a4806b16a6014c5a180ed014e018c5a682410476043c5ae8b4b0c0e136406b4051801a014c5a1804f01da09341238b4f16960604315400d80ca2d240048b5900d62d4c00383e100a2018c0068b4d018e090411d849516ba2d2c26c86290a260252028c05316860f840048b59004600a40288177168e1a4c06386f6812708fc0c24051812601445a680b300ca2d2400d80a880a301945a4806b16a6014c5a18051009e090411d8b5d1696136403d8ca70c5101960048b590126090c5a5824b16ba01ec027823d169a018c0298b4300a209245a7818103fa019404a80c701da001c30f8d10812b01745a2806b16a6111c22a85ed16a9024e0048b590003003402e8b4500a62d0c02780ed004600a4003869307062d1c064817701ca2b8408f800107c2125422a8b5500fa04ca000c00916b201745a2806b16a6014c5a1804f01da1f34000807d06322d545a8845518a500360118029000e032c102400980122d24006824900a62d0c0c1806b16a60fac02780ed0126344403d8d7f1695024e017809509a20782006cb4f00d62d4c07680531686186c3048657199e00245a4818307d6014402780931a221c14006409380ba2d1407d8a0900c62d3411e85db09a20252004c6fd169a01ac5a9809316ba136409e80531686060c1f5804f01da02540048d10827b01ac5a98053168603b411d8b4b045e186a049c6fd169a014c5a1818300d62d4c1f5804f01da09040d18d11005e01ec09e405d80ba2d240c2809316ba008c014800704821754049838516b9024e02e8b49030a0864063806b16a601745a484d900a62d0c0bd80ed000e08ec11f8b4b169e))) (q (ReplayFast.packedGroup 6 0x74435c86730d76163c42a826307c612240b582050c0a156425a40699482353421f80270536045c06481b91a8a097c244824f043a05c4047848b10e621bc431806910b508be2158179072e135413681df053605e4215839f01920c0c26c84dd04260e644ad856b03ba138c19c84d30b1203041fa841103a213940ce819b025e127414f8a4710aa256c179858f045e1a9c1ab81a90af218e414188e8853f0a8414f86f1045d139642a82f30b1e13944a48509116d13960778967137a261c2e889b8845f1fcc40488110ff608bc3f344e386060a6c2038115097d1356215817906060a6c2768a950aaa135226cc1df06060a6c50984d58b16134e36784bf873e0322026c04d091512d628488fe81ff03fc245449d8a12242a07fc50901fd126e2cc848b8a12267a106c48b041a24ea24ac47f06ef162c1ec430f851a055a0bcc51102f1025e69c88250546006c04b82fa840b21542c786bb0d7a0c3c4a882050c0a2b541bb885c861f155c20f830e891b162c26f840e8917083429389188307139426e8183022a084c69e44898b8617042b84233892208ca07fc809131a03fc439446588ca267421b87f888cb107452b445d8702050222dc2850b5e119425f81068857142421544198b5e10621a3c113068d0fc62ce83ad0b162a5413d82f5020a0fc222bc1dd152911562d883b7146a284416f82d9059e089401a445388fe1b22225c1b7065111262d589cc885714344e8441f851a2b2a1dfc3bf078910661438a1c840f171c62741f1890207c20e5c1cb040d104e27e8938881b0ed41e2440b86fa0f62204c40908ea11bc48b4409909611b442343fd87ba0eec1dc81d107db073401a43eb96520a8458f40bf817e05ba1f2c3dd0efa0d9a1ebc3cd01b10f565208a88879b064451f43378b320bfa011c023066d0d76011835c868f008c1a3437180460dc2194c023065105fe011817e8623008c18842a380460a8a060c0230181070601181c082ef008c0bb41b7804606da1e2c02314b5032e01180ca8787008c38043b38046272a021c02300850ebe01184b485ef008c17b43ab80461d721d2c0230fc10d3e011834e8723008c4f9435580460d521c7c0230d310e2601185f88707008c31e437f80463142064c023019100d6011803486fb008c61f42a7851a067c153437b8b9620dc147888686f314cc36d420d8a62149448d41f181361a140b7833d12e104763bc820d0d3902fe5488170817b077452f40af9502045a02dc53106ed016624185c480af11dc36840238df2015c05e8d6700b6016401187910e9609440f88712804702fc02b80bd1ace008c6b4817102d211ec64a405b8e961be40d4879080af1be43a580bd015e016c02b8791037206a4226405980b2015c3768b03023a2bc21bbc5ad0c290dd62918562859b0edc166437386e62714285894286e713fc27b893e86e30e541ce86e086df14f4171847d06e90d9e23f83de86bb02043eb420d8afe08321adc35b0a121064288893c86b70d6c561894a86b7141420c43519226230a1a3c59f081614542c480c08683095412d88c0866f30fc1ee40c186822b3a013c02701810cc64d189bd13c21aa44d843298b621634188c3c5078600d20bfc30102fe00d2151c58b05450c3e0ab83e285ff163c6af42fd932610ac4e042f985f205a217dc16902e211ec4fb42f98bd2063a172c38b044d0b6e00c8abc85a710c421c88488593048457642c5822603f2001c15b00050aae28b8bfe854703f40db429590c611bc4c34293974a2ab45e34281932211ac4df427f83760cea13cc9df0a4a2742133c267100e149440742678a56148c402425d914a1292125c7b3049320dc0d4884a848f11f432442438b32265a0edc47703b5070607481c0804b11fc012420d8a5208320c6c18d037108960178224800705f400142418a8219ba071c59b01c5087610e8c8c847b03ac329423b88fa0b4a070ccc301c108e62cd830e846f11dc358418f831e327a11ac5810b0e0234277838f0b6231f4560801083ef161c2c084e90b7a16ec19784eb0ba616c41cc8261002209e4181849303f215c43a9813f05ea004c0fb8d7f02a2145c19681f30be204e2119c39110fd08be23285d0844b006c1884219823a2352109c5b10f7d083e23686b4840b14244c441fd85461fa20f8c1a50bbd07be181859b076a10120edc77b0c061ac20e0c385008503fe23980ff05f20f320d1c2e31459065e2d883b7144618820c2c9db13c615144f041838b36102a0c0c4b9041105ee16d875082c310743ca415d832e126a034c41300d105664a68937083a24b20abc15710320a1440b415785160a1c41440d5871203520a0c66504a504d6059840c819f011c0b740cb8f3e2962045c5310a4e2732012c47708fa022c0658977004a0d0c4da402588fa022c09a802508ee269421d80cf1436270440a81a1129a0d9c33b8b1a826b022c23e897708ee032c0458025136a0d0c4e08815090e068420f40cf98f217d2065c9e10117009423b88bd08fa11842c7808b137a25d44d888110342032c34588f1157614c445f81d31399032e20884a68117163c0128477117a0f5423e84610b86104404580cb028216644ac843b123e033c2d386bd026a25b42928156828310442d2847708fa22f4065895d0b1e1aec35e813512da149455d88dc826b11f423b88bd08c2) (q (ReplayFast.packedGroup 6 0x1241cc829b0a6e27e4554859d09620e5c16182e105a2343c0e9837f039e0ca44ad88bd044e057421f8027092607cc4d383ad117e062453487fb0fce20441a18c328313163c0c488fd114e0f9c4c3418987961b5424f89490d8631144554183804e06d40f989a701f203ec0c0c90f02ff023c3de415d86060574250881d0c8e2b320bcc59d0aaa077c27540e387a61632024c04901c5059614d83af07861d420b0c37f09660eaa071c511118d012600385370536167451684b10096012422187df01c603444e481dd1a1e07cc02c40e38092001c29b8a2d01c61f7c221804b0d9601c40f989a681c701240038a2d009612c42ce800505360b8c16a843d082a27240ee8d0f065200d40f98493134e1c8407d81b50312300c5dc8be702aa14441254049800e28b402584b10b3a14dc024816101c60ed43468acd19820e8a0b0c59d0962012451682e3088a109c0ae8acd03e633040d7415d89620a6c1d540e38b3a0bac36584450472038c18281830809055e687833a825f222c14388ce81ff11ac236895281a711bc253409f8ffa10a43f640978a622ad2035c157061e0a24147887c800f001c28484fd138d017627e80d2809b142428884128093154c18384e8808329f43438ad8800f001c02081790b3a01240a28493076a10ec0a74049800e01040bc858b009a0b64024404d87b60f7421d84770925012602081790b16161c003829b05be0d3c0248493060610ec54f4049853601040bc82c3000e12a424284770da6115436484110936169435d86c30d2a1524026825d00b9001e2158179000e0e7c1cc804101fe012403483b500d6074404b406b808205e4215800707320a6c07f839f009201a41dc83b50776057401a40498b3a0a6c199832b05be01240a78a9503ba0df2024c2df066601ac0db8049025e0ddc04f89e71a8905760e680978936119404b414f8b1a16fc1ec406980d20f6a097ccbb1a9e065415140ff876e0d6411b847707ba064416c8d350d5501362da84c710ad001e215804102f216741cc8397000e15a42b3804d01fe04bc0a2c5b1076e1632097c261002216341e885c4812f025c24e40ff808205e40268333025d01362ce8041085605e41cb8399000e076c13080110536155402681450b1a07bc0a781dd01fd053e020859d085605e41cb8399000e076c13080110536155402681450b1a0eec0f7837d05be0d9c0da814f033609cc07f41458b3a162c26e827b07b6044416f834e800f05e4020859d000e0cb419984e9025f162c034c02507b9001e14d842b02f216740208069073e0e640f7815d09d2162c25b806b06ee076c50a81b509120f6c16f833504e6001c151812f08ca2294198814505562fc20aec29b0b3a01a40ef804d03ba07dc19584df00b20f7c0e88d61091101a627584ed0b1601a2099c1eb01c103fe24d848b00ba10740b08a4f07e1025e41e809680d7162c03540698f120cac1ed405986fa1a32026c397097d01261228180808305e4215839700b210fc01380ff03ba077c020848502f21674215829b07320e7c06484930326126c2d8804d00d201242748133036e0744131404985361374194849d03a20122099c489058213a2026c2f5045a0eb4026405982f20c0c07f81dd03be01042ce842b05360e641cf818d019204542488193033209840088133018213a42b4856700b2011c0b4413382f210ac020839f031a0c0c0ef829b09ba145420882a303a205fc0b588a50a12059207fc04101fe19d42ce815d04f503fe215817905360c0c2768555046612fa020c17908560e5c020404994da025a020c179045e10fc2158399073e0124020829b03be032409981ad00d2159c2b481dd0b3a09b413980ff0b620ca42c6801f142a062c0cd830d08f606d20c5c5b108a2171207fc261002216341e3801f01fd04ce136813282ff098c24441338b3a05e421581f70b1a13a4506830105e607740ef822f0936009c14d82730b4a1aec3618d4d0a9204cc0e8817f0652066c4ad819d094e127447489a9130e116c4dc414598722cfc5ea8bbd023629a2099c85504c612240c5830d028a21443538157051a0a3c099887c831735141e340ff856a09fa024c04102f210ac117843f004e16742758a950aaa15a42b382f5065e07cc2c683ad045e009c21f81f30936169435c8673009209bc65a80ff09160fbc2e2847b0313243c534409785e6215452386a6809308bc24d80270b4a1ae433983f10915010614d842b045e05e41cc839f096e28542c5843f0082077c26f84dd04da09cc0648069036e0744131848906120122034c01b01ea09fa024c29b04c61224034819b036a01240b7406980d235140a74069830e050c0b88047036d010614d842b045e05e41cc839f096e285403485550ad2159c26d804115a2070469c80ff02d2012602382a280830a6c06485870b1610fc520804102220a740db85c50906012417c821b067501a6215822f0936009c2d2829b02f20e641cf84b7142a161c2c584ed065e01a413782050186062c0c88181053a062410e864f012e120a10ec53b0912088c1e68a1683130bcc4128489079a0622102c027087e32ec35b81b909120c244878a69187230cc60b851710210626102849c80d305e427682f50d7610ac14d822f07320e7c17984b7142a162c2ce827b020a290414e895b00d2030c0c48111036e) (ReplayFast.packedGroup 6 0x1ba0f2c21914c207940f48b2280df196450a404f800e1674027847f097a01bc06dcd45032e036a037c9e5039a0f6c0e8837d05863224208854d01561634254806e809f013c2d883b706361a32027c04f0637162c25484950822042c161806f898a169a027c04f0d1a0e644f4839d00de02aa027c3b9076a162429c839908ba0e54519804f08ae27941be4317800e0a52091c31b133d04860908123163d0b2618f8317064a2c62088c2dd022108664528bf2824f243c37682c90432049c58142c98dda0b245784221844209921f7c03106b50c7e5fb831f162d0f66132885301d60f621f6cd4500ae036a15fc2bf14290f060b883c102dd0f6e23f83fc87b3031c054430180360c021e8c50f09fe142c4e143cd8696238a1e5c37d07b5046e08d81250c2611340f481e502322c12124c2490342067c47b41f583ea1e92111c6b71976088a1e3c1a513d5065616e8195099d0f1601a80c10dde0b121e0c1871acd0efe161815e867713e419d8265011a061461043bd89ee276a04bc591012d0eee2d78884875f2704235899286b718d417683da80a3011c028427f86b609fc45143ad938211b44bb43a7916211ac45343979a1e02aa162c3c105890e3e041807f044508261048924871b2a841fe428d921a0a3443b42ff88ea0a52131c47704c502be55380ae852b043c14a82fe85970b2c264437f8b620edc3464379818e32421b9c1dd04f508262148a54816702cc10441e783ce3022198c0b701020cc21a0c0ff032d0cc603f80ad1341036e06d80bf008e0cc210dc5fd06c1040612a810080db086c036822286770d04488834106750d860e2867081b7033c06d42df93ca0ff416f82cf07d90d6e236846b112d03fe07f809102210d664b589728677095c446418b839e0ebc0c542898676210c14488d2869f1dc429287b4868702b4037415f8b221832000c15f158a000219fc445084e243a19dc28d050a20d208dc6f117362c5408d8bc2866b10fc19d41a983520cd219cc00712d10a562ba832081c7038c14a4335833e207a199c947123a0d0c49842e788e22862092c12505ce2c02198c0bf014202c464a432f85d20a62195c5b10c5d0c8e1bc89190a6a224a0fac72903ea1cfa190c591140d0c6e6b589aa862b0a6c53a874285fb0bf440a40d186fe03442e18a8e85a30d6c05541f3977607cc59e42a1876a28420f8c1f113ed0a4e61a82d118310226147808914790496149811f824a047c5c44299950a0a6419082a0800730745f48c19184a2eec0018b7e861f0c8c3ab430d804a1b32185c831077e00d2184ca4b18b10c0601882ee85ef11fc24082e885cf2ab458742e38a16274a123c24705d90a7e530815982b21f7c14f42e1980a2cf408f8bd285ab0d8450a42d18a2e30ea160c90f101101a61d0883900d105063328c7302810aae1d982b3039e0bba150c29906290a7e14f843508361fda14fc8010846266a14ec4250dd610843714263876e098c159830a80c71b4c0318056835f020c03f88e0820f06bc0834287876a1912141c92f15b509fe238889880d301a41bf4263876e2a0c1ac41bb83aa06ea130c5291359097e1cc800484bb06844444109850e0422125c523067d091609a838e84772eec59e81251809089e1138a010f3a2412119c589046508e62c1848c809b01341b9410f8ae6043a088c9e5022103fe4f280fe817b12e405e418d81d20632112c031044901a6259806883fb0ee411d413d8b6e07f2084c46b0279011607981088077011401d42338b160bda087c5b3021d08be23885d0844f20fc3db81a910d5081610288d10512210210ec28511bd08161468285106507de52e8c6683e7046c5e941f18b6223b41de83c483df28c426441e1937a11ac4c741db931a11ac4dc41c19202118c234886e81ab004463e80d5081d057642c815d08ea258a0ddc1cf004506be16181f0822328440ea8110835b10ec0f7412f88761b32061c0c3025d066655882dd032b162c508418b87221d4204fc6f3013d06264a48a3b111d060e410882282bb216443640d78b36035a099c1a50c4904460e7837c81ff11fc54783d907760dfa077c5410c810086258802081cb0c6c59540e388e611ac43740c3850a0a2c44140af89620a6c06884cf1392077402440918996038a034c2d515ad01661da84b113f900861718ad6800f001c010850d09fa2762024c4b105ce0162003c007010e12c4010829b0092248403485bd0b860e9c1e780e901ca037c25080bd06060c04196837f03aa05c402c8182810f0e041c284a080d30124258859d082e12842f5838500bb077c2ad404989620e8429e8ad706ca0b8c62a8445084e07cc048402782660042010c0070092008455882dd0b1601a2010c027000e012402e83990a6e07540e981cf02ba00c407f843f01de021c5208277151204442df80af0996185c10d802102d1021e29b815d006208941cb839f0dae021c0dd833b031206e406181871ac215742448a428313124c007890f031629a460881e7167503fe0038537009207540e7815d00620e642cf83c1022603f4077822502860e341cb832d09322072077c007004e01240e9805d073203fc179806b114a03ba0aec29b07220ebc26740ff82ba13f407f415d82ba11c427e896081df163c45f80ef0311062e0f08a77146d062651586a682bb13f44c14027800e)))) (q (q (ReplayFast.packedGroup 6 0x1d620887ab1242029c3af842d0eed018e3d5874d00fa01dc03d80630a461e6c28e857505921aec2e682150199018e07687a100c61ea43cd806f896205e43d5800700fa01ec6c6806f1829018e3d487ab01da1e8403a807900fa01ec07884a90aea15f416486bb0cf61e6c1ca81a3017a018c0298543089e1a3428d852902ee074c38f40f181da1e8403e807b0a3e150c3cd80bd8a7201d42588395145a018c54380bd0942059c08140ed80fa01ec257851d0f3614a4066c1d30e5502663bc87490d45018e3778130809f02640278007029e14cc10581930d761a540314099829e03c4299820b09ea21dc2ce884500d60c5c0e08145095203b43de404f8a66082c0278a270199013e04c8153009e25bc236817d0d761064477417d901a10dc00385a6809f053c027814f097a10ac0be82c303261aec34a86e88327169c2088c8b08c905f625e814f08fe082c1f641538132053c29989671376013c4df850104ae0b1c49b8453133a166436c40998a6613d2031c47f097a02541238d45017e132404c82c306ce018c1f2414f8416062400380530a660a52078c153041612f41478533000e0a54237846900a613d407885a30b2a065c4d440f188de014c29986bb0d8a1a542d484c3095203c441d837f120d03c60788624811302242988007029e05f414782fe82fb0224437853108da03320a7c089104e14c423a80cd80d60c5a044c8b71372242c43981a504aa18945288088814711141974019876a167c00c843b0146161c0a740a383a60064097859f076a071421d821b0146044c1e1892f00960b3c63981ad022a126200cc01903a6167c1da80cd01aa086a066c13b076a167c0e9801901aa086c0da89ff06c20af40e284bb095204dc0fe86cd00ae104402688a5027a30044a0820d019a0cca06ac04d026e02aa00cc1d1003227fc2cf83b502fa064c06a811304f611f401483dd054606442a083690445064e00c817d0a8211f41da879f0b3e07142068c73015a1e3c1c7417d876a00643cf81d305da0f7400c83b50f3e074c176830c81ab00644ff80d508fa11dc1398309047103561da83dd0032167c1da81c503a628844ff879f05da317c1da8a2103be171c139823903260dc200cc019076a05f42d885870b3e13bc136827301a905f62df8202803316fc1da830507ba05f414d8019015505f61da85bf1442074c17685b118fa161c0e68a67004e026c1e241758972196a090c5b102420acc4be412184de0042047c2e10242023a0b3c4cb0181058e14d8445084e00f20abc30302ae035c2588a1f03660c641c88273016e084c69e840682570d3c0e988ba811f2c3c0958bc680030004187808e82b7070445e800714f62a642948969051e21bc432848710d1046e0da811a8297052c3d787c1034a1f1a0a5c1a904ba206209dc9e507b503c614585330b9a058c472407f8da60b341f7814a80e705d40b38c78807b0f84040808300fe02145f48c1916fe00f45e9827304de304c6128a75037e05f45dd80f102b601cc09d82930c1e348c19384d10c5100f65dd808117d2281430386230c0203cc0428c3500fe2dfc0418c1902b600f437d8a7504da304c1a68629055e0ab42688c31092e30b2100c7d1040229d21a0c081010601fc3c28a8d00050c7e2c88610802f005c1d242c9800e168a155c25b05550b1e2958503058e1aba0c3c5b104da2a8a09ec2c9027902be02c80ae82eb061c0ba41b3803606ca15ac2b5063d0cf62b683d885bf11fc16f42158516085218cc4b908ad0a0e1418052862b020418a41f78b1607da057c59d015d0aae2968564848f16c41a042158a5e08520c5c1d50315091602582aa846f170454584888423081c1d0417582ce091209ecbfd17f60c6458f410b895a057a00bc815027a204c003801715620094123401790120e6400b406385b211f421d80611a8a018c08583d502ea27dc1eb40178822169c35d86950876084402789290ef21f9400b880a8423169c35d86950ef2043c3f287b90a622ae43ed413d900610ec3fc8007082216642d086c10bb204f4003881106ea203209ec411000e16642d086c30a921b042ec86bb0b9e10ec1a3852d08da15945598485102229a409e85ab046e14fc356833d0f960844107413d800e104440888090b56025c09e87dc868f104400385990b421aec34a834710221de4404434792421f9a169c34705a6135a1a3c7bb109a10bc4304327817202ec2ae40e581ca0c9c18e8c2281cb03945964337914a3012190cc1b181e078c59c4281922a27040d2887a84c3001c055425f8c9a35841aa42478b16132c1ee41078762041a118c24714050786298832083b7001c19b41b3805200bc1a34193816e064c118803481c70d941d1405384be22d40f0826101c629b42d885c703660a04029811d03b50986474846b11bd097e12f8007075d097e536805301c6097c1d781db041209840f0411d84ae141408e405394da0e9c2a080e300a60dcc1034053916a16c41d384610d66038c1d380530ade0e644fa8137084e11146bf8a6080a7001c0e98053131611ac4db405381c6001c4aa809b00a60a6c52284f713b616740e881cd08950e761888a7100690e56490800486e716c445a4343949217120cac19500090c7e1e982ee81a70684069431b8b0a0dca00cc01906850bf6003894c8433082417e406f8a6e) (q (ReplayFast.packedGroup 6 0xc041748637048a0da40134011801a000400a81cd00220ecc1af8ab6802b012c18c81d680230034009804b14ce00040e68015156e0f0c0db85bf0022009c1368cb119820de450b84f3008605aa00ac0bd0032110c31a4013809600ac042878505b6075c008847d0a82317c1c7856f035d003600080098996073c26681d3152a13a41368009028a008417280110092016404880af0f5a0a741a040098996000454a81df09d2074c0258009005a02ec14d82eb0ab601ec0b18443068100262658001152a09b427481cf00120f0c12280108013132c0008a9504da00c400480110716226a004cc850996000454a81df099a021c1b284f10ab50006004800d0002299c15884c10026005400d87850785006e00082b109820034004801d00360bc400a8a67002609ec02384df08be0f0c04183150f5a10e421686e6803b00541588a67002613040258140802b0ac431982b10982005400dc0c706f20c1c36f40158562299c0098a6b003600a417884b10602006404e40138982061c13d837905e2094c1f080128013000415884c1002a007408980f9001207fc2c683790021007615884c1003900562c580010562007c14b80150962006c180844306b5007e000800d0226007c15882f10962130401784b10b0e162c00c8a52805f161c417401f8b0e0ac426080bb0785003600082b102ea00bc53382b10982003400ec01508020fec090858c802b00240628116801b0ac4260800d05e2094c0ee83e104f6004c00a8a9a801b00bc01582b109820e1c1bc8011001a09ea00ac02f0056007415882f104a6103411982ee80030004019802d0062007c15c82bb057a00540088036802b000400f8071002900de06080cb04f9005603182b9055200c4016803304e209b41378665006e06ac09c814d196207ac6608379117203740d3815101e606fc696810d00860e2401f813f1a0e07e400a811902aa0112000c4c1070218cc32d813707c2004c0008041008e00f405c81df15a210040898a3509c200d412781d10395011e1fd83f909be2b4201ec63301320e0402380c9053600f421987ac808f18cc32d8099070204dc1f08013000202dc08a8ad103ba137c116845f06160ffc023805f0336029c0da405f826e0d740938815000e0e8c21382a5066d01063198041151a00640b14041867a00041c0865b026e18cc1f080130132017c2f3826504be358411e81df0ade193c56882d508060fec020818f026e0e8c0dc8287189e109c0548073852629d4478405f80020e0432d81370c660f84009807313fa29ac200831b00bd02a6003828117f20c9458e40738cb618cc25c84df15a2044c02fc1d10069000632d8633013213043c2826d04de0004412823f04d215ac1c1801903ee298a000c09907021e1432d81370c660f84009805f00e600040c880a9013a00bc25c821313ed02a605482228003026402f863300020b1468c82fa800301cc04c805f07021e14137865b026e18cc1f0801303620b14151803507f20734035800080e702b404c838100be18cc03980a7036204dc0e8806b00020fcc058c3dd0889000613782910d9a000409382d3102a1ebc3d88007020102b604c838100be18cc32d878500e6029c0d883a9015a03241268488815b029c1378a2d026e074403582f3149611841358445084e0cfc000881503060ce2053c0cf02d212042fa4073803606444fb814908f634640b8405f808e18cc02f819107021e14039826d0cb604dc1f080130c6209ac1b5836303e200bc04e809b0d020fdc21381e4813b0c2c25881d680bf18cc02f8785058a011c01a405f803a18c41b58d19039a05ac04e401389a20bd400981871136017c0a6826f034e04e411480a701ba1c5c69681bd037e09342ad8a9302a1029e69d8d2c813304dc1c080df01d60264070889a8133196c3198099014e044c6608ad0814f026407580e901be02c405681370cb618cc0b08cc115a219a417c86cd029200041698a61000e0b8a04cc0ad0cb618cc0ee84df14d60c2c22f821307f209cc13680e901be02c409b81d1024e20540038c9502d20004169820080cf26d403389330f16029c2cb8243135e001c04c88ad009e26ac50f80d704660e5c1154099814e090c00c8098814f029c4d585090b461aec34a8779136102664bf8099120502f60e8837c814f26a42c780671266074c45680a7136622f44d880070a52168c35d8ad310d206644bf810911cd029e0e988ad0a1a14bc4cc4067817a26ac4da8067009e22b2033c313120626d428880a70b4e1b142d486c30c161b0431381d10ff601c403380e510d20a9c0cf8251025a04140f681d9023503961898903013225fc00c81d10f1611fc066c1cd0886102a05ec9b50a22029c2d386c10c4e1fec03381d3120629fc45640a78ff610d44d44099936a26a400384290b4e1b0c2a480991aaa1fea04cc3c900a5023e04781e303d2304a047c1e7183901f60748c62804b074c0888025125e1afc394870f0f0e1da40fa8702804b0b740ea81cf004600941e5407b82f6109a03cc5930bfd005e0e881cd002d01de0478a6106421f8c072831d07d61f4a03ac5810b0e02ac11a800709d606140fd406380c61e9a037c2c30275018e03187ab000e0262031c7a70f56001c03e807700c61a8435286bd091e0b242d3879b0b2e11943d080750ed601bc3d4820f0f25) (ReplayFast.packedGroup 6 0x29942fe84850b3e004c21f83d5033a0b02018c1cd0766007c07a402980a6008429d81cd0036009c00b806708f627540e883110b62002436185490732128c1128485006a299415c82bf0b3e0cd200dc619016601b200bc0090d7619ec6a6869500161124003858f088e118c0e68027002e00a4475898d050a041c00d83e28053002c48540178016279400c813b08fe005c091849300760f54009811f1681009e005841108ca322c04f40218002002c00486bb004e000c0618020804f009c00486bb001611242c7805301860f8a013c00107322152010c00b0892163c42a8a2507c5003602982dd0045002e00380090d761a5400587790d7a008401383b700ce00342c7820500b5002e00680090042002c35d8695000e14c403784c8804f00840068531000e002435d86950126130c254878303de16fc230858d052a1674146400d801a23ec01482850b5e001c00680210016006400486bb0d2a25d44ac852513f6076c161813b004d00a600688dc8043001c00486bb0d2a1b0c2a4800d0052008447d87e70862014c6aa8966805323f410e800700121aec087800d12ae025c4c3400d801a001c00486bb0d2a1de2006c00b0002007c1cc800b0002000c00685c70481003602982f300121aec25e8205001a0c7c13c401f813612040b883c10cd636344fa400b809e002c0c484bd0b1e00041dd88b100121aec04b88a10006014c43883e2801700a402788270052002c25e80890002002436285a90d861524027888f003e000c45386e5078d00ae02b80668053013c1dd802d097a001c0148695031200ac01786f5012900ae02784bd0b1e00aa017c47f01b500b61cc80008057215413f83e280531aec004402780121aec34a80070ef20572010c53105950046088800080070b6402b8027073206d4014802107260b6423e863b00a20f7c1ee8411065a162c0088003067500a616c847d0d7e06ea013c11100420e6416c847d07ba171c6a285890c820db405f402185b211f42a0838c8023001c02b82a5092600440ad8c06803f259c09988a0803b09844f7401b811625b43bc8974802b009400040138fb21292006c0090d76163c45e83e28013001c2d384650012006400385a70822005400d80130019006e0048019000e169c21b801b0f96013c404401b802a001c2d384110025005600385a70592165c4dd84371019004e0ab8000801b26e4005c04f1161002600382090b4d00161a8825704b6223a000c0010012001409b87e3036a092400582fd163e30140948ba48017110c00c844480130014000800d0026001c00580091281004e000894c801b00044a68001000a001c052837b026e1f8c36e81b50492102458f8b75109e04945d2812913ae30144b4808101ee11140688322801706d409b87e306de1114213823a800b04dc002800105f900260278894800b00043f180ab001200140ac8c8b084d002622184450b3e0ed400c82a101fe294a002cb3d066207cc11d82730cd60d2c073808e8007167454a805d09d1000600180050b1216fc0588000800b0014000c003000204dc14c40058006000422184450032110c222813706920ed41ee85c3054206d432583a10bce04f40088059046d000e002800300021674004400580060004006827309da2a5415b8587000a15a40094005800600042ce8a67001a0b441398a9509da0f3c002838501c60ddc4174005800600040068a670b3a0b441398a95000a20bc00c8442800b162c5294003800a002c53383d10156003413b85fd04de012c41782ed0006171c07740038096299c1e880ab04ca18840e18197056a0ed40c783690006119419d400b89960014533800d04e601d40e48068800b003400a81cf099600140e98a6704ee09cc00d8281000e02ac0e483c3016e2a34219800b14c1006e13b81cf0996012c00281b514ce04fc0e483c302ca02dc3d684330016301200aca67001a013405582770bfa280c006827714ce0134055801500320ed452940159482005423f8a88802b29040268a67088601f434b8159047605fa009c04b04610046140814b009e089a006ca670586000400685850b0216542cf859d04e209d40088013002a0f34093881508ca099c03288088027110c0268a67002601dc0c680e902b206d40dc81f3153a0fa4534401394ce012c10f864f01d6038c17b8365018a31e4051807f024e05640bf4011801a167413a82710b3e299c008801b000a110c2b5801280370044006859d011900460e984cd001a167413a82710b3e1604533801104ca00541088012802b00342cf8442802700040da812700ee001c40a4011800200142218159036a243c40a886710190036533800d0022132c26681d3002a09b4009858d0b76324c03a88250ae1004e00881cf002a1e14533800d002613342c482330d960f0c220841501f60d941b4816f036a060200aca67001a004400984cd039e132c025827b038e22a453b80b9018e0ca4566892b0b1a0f0c1d5866101f6110420a807306ca0da4003816f102a04d40934013899a073c265804b05ae004c13d88a90172031c1be81728027073c3c2826d01a20df407e858d0dde065403a4011801a0354417804b0bfa0bb40268a670022018431082b5076a004c19d826508ca2982009c47d0c9e0a7a008c0d5105e012c2fe82ed08fa004c00c80cc801b012c533800d0022))) (q (ReplayFast.packedGroup 5 0x40018d450042161450882c3006e057a004c01b004a00740078005000e1644018804705e600fc1ab867906a6116400c801700260d140248009007a00ec3c140098b3a00242c684a900210096002800300010086002802500060b7c0174011877e00aa002c04100420044002800f004600b4179841f0c86096c0214005809e0014011802d00220074014800b04b2252402582f300f216a42bf8039033a36cc10b40298046006c179828508e2164c0268740800b006c020804f00a600a4046801f000a099401a8aaf00a1014e0008921000e007c006811d0015014629e8206809f0104010404d8a0a074c003404180360044020800107320072020c00d004601040e98007050a08ba020c00b05e6008c029802d0022004c2c98040805b00b400e803f8a4e0032016c02d007d006600a859f00320ed400086c9025e16fc529404b809611fc00883b10b26008c0098481003a01342d68461009e001c02881d3001601061f3804080a314d40e9800a809f004410c82e6809b006c1428022804f118c2338026809711ec03340498b62019a023c01308de003a022c14700cd010e1538040800f001c4e94015800e0052012c007004901060038814807f001c095403d800e276a01dc007077900de00383ac806b001c19d4033800e0d62018c007051100a60038184804f001c4b24023800e2452010c00713c5007600389768037001c47a4017800e2692009c007138100460038992801f001c43d400d800e2782005c007118900261db8066800f002435d800b000e163c0e981d5039e003429085c30a7a14dc26682210026001455583e30506008c029400d8016074c0068461001e22fc0c480108027002c0e98188801f11840e9800100121aec2c7848108f20e6445e8012801b002c0e9800100121aec2c7800f001a000c1cc805305e6004e03588b307c50036007800b039e07540e98001001a01ac0e988bf0023002435d858f05e60f8a006c2830019003e6878013001e02d466080110b8e0cac1a14011801e0e7c000400f82da004c005801103a6075400080a1002e062c00e8055001e050c0dc401780a60bcc00486bb0b1e22740c483e280270004003839b0c320e6405582068017004c0038017001626e44398809034210dc2d386c30a92002c4dc8001000629cc4b64017800e002c4dc898d10e6202421485a70d86152406940138026005c00080030016273448589d1013e092a00bc01300121b042ec800b000e25b448582ab13a1004e000800b1372008400b8067002604ec16f8003028e098a009c0210a76073400d8027002e019c23d89d503a20c442d880070016014c0148031073a) (q (ReplayFast.packedGroup 2 0xbcc23f8007039a04ec05e82c30022000c01182df050a1c7406c8045001a00cc013810a8023002400289e5039a02f464480190885002e00d8007007a12ac00482f30046002c01d8285003e00dc0f0801c801f0044007803c802300241058001800235142ce8020801f001400480070a66252410582f30956) (ReplayFast.packedGroup 0 0x5002a003c004800b0002006c002800913ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23545 : (runProg 6 (evenMask 217) (s23545,get4 s23545 0) p23545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h84 h90 h91 h93 h94 h104 h112 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94) u122 122)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s23545 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4887 u76 76) u112 112) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1070 u93 93),Z6016,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2230,(R Z7477 u116 116),Z2230,Z2230⟩,Z3424⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5227 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1461,Z6416,Z1461,Z1461⟩,(R u126 Z2394 126),Z3739⟩,⟨⟨(R Z461 u26 26),(R (R Z5625 u96 96) u112 112),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1794,(R (R Z6746 u74 74) u116 116),Z1794,Z1794⟩,Z2677,Z4084⟩,⟨⟨(R u7 Z722 7),(R Z5768 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z7038 u74 74),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u121 Z2954 121),Z4628⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4931,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z1115 82),(R Z6096 u116 116),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2250,(R Z7732 u116 116),Z2250,Z2250⟩,Z3503⟩,⟨⟨Z296,(R (R Z5267 u63 63) u127 127),Z296,Z296⟩,⟨Z1614,Z6500,Z1614,Z1614⟩,Z2461,Z3805⟩,⟨⟨Z553,Z5663,Z553,Z553⟩,⟨Z1832,Z6811,Z1832,Z1832⟩,Z2772,Z4224⟩,⟨⟨Z771,(R (R Z5810 u63 63) u127 127),Z771,Z771⟩,⟨(R (R u104 Z2077 104) u112 112),(R Z7075 u74 74),(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,(R Z3092 u64 64),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4987 u96 96) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1165 71),Z6188,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2292 u76 76) u124 124),Z3613⟩,⟨⟨(R u71 Z329 71),(R Z5310 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u65 Z1704 65),Z6608,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2581,Z3862⟩,⟨⟨Z625,(R (R Z5697 u63 63) u127 127),Z625,Z625⟩,⟨Z1876,(R Z6881 u116 116),Z1876,Z1876⟩,(R u126 Z2818 126),(R (R (R Z4418 u63 63) u93 93) u127 127)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R (R (R Z5852 u63 63) u112 112) u124 124) u127 127),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u121 Z2125 121),(R (R Z7172 u74 74) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3202 126),(R (R Z4771 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z5019 u124 124),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1224,Z6272,Z1224,Z1224⟩,Z2348,Z3670⟩,⟨⟨(R u71 Z365 71),(R Z5551 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1754,(R Z6713 u74 74),Z1754,Z1754⟩,Z2656,(R Z4002 u76 76)⟩,⟨⟨Z666,(R Z5733 u112 112),Z666,Z666⟩,⟨(R u104 Z1952 104),Z6917,(R u104 Z1952 104),(R u104 Z1952 104)⟩,Z2885,Z4524⟩,⟨⟨(R Z966 u84 84),(R (R (R (R Z5871 u63 63) u117 117) u124 124) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2189,Z7303,Z2189,Z2189⟩,Z3355,(R (R Z4842 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z6032 u74 74),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2238,Z7584,Z2238,Z2238⟩,Z3430⟩,⟨⟨Z267,(R (R Z5240 u96 96) u112 112),Z267,Z267⟩,⟨(R u62 Z1510 62),Z6440,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2403,Z3758⟩,⟨⟨Z515,(R (R (R (R Z5637 u63 63) u96 96) u112 112) u127 127),Z515,Z515⟩,⟨Z1813,Z6756,Z1813,Z1813⟩,(R u20 Z2681 20),Z4102⟩,⟨⟨(R u71 Z736 71),(R Z5775 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z2018 71),(R (R Z7051 u74 74) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2959 121),(R (R Z4646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4966 u93 93) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1135 7),(R Z6112 u74 74),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2254,Z7799,Z2254,Z2254⟩,Z3515⟩,⟨⟨(R u7 Z306 7),Z5277,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1659,Z6524,Z1659,Z1659⟩,Z2507,Z3823⟩,⟨⟨Z561,(R Z5673 u112 112),Z561,Z561⟩,⟨(R Z1843 u40 40),(R Z6837 u116 116),(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R u62 Z2781 62),(R Z4248 u124 124)⟩,⟨⟨Z777,(R (R (R Z5822 u63 63) u112 112) u127 127),Z777,Z777⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z7100 u74 74),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,Z3124,(R (R Z4727 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4992,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1172 71),Z6208,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2310,Z3619⟩,⟨⟨(R u71 Z333 71),(R (R Z5510 u93 93) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1725,Z6632,Z1725,Z1725⟩,(R Z2586 u18 18),Z3868⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1893,(R Z6888 u74 74),Z1893,Z1893⟩,Z2837,(R (R (R Z4465 u63 63) u96 96) u127 127)⟩,⟨⟨(R u65 Z853 65),(R Z5857 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2136,Z7220,Z2136,Z2136⟩,Z3318,(R (R Z4782 u76 76) u124 124)⟩⟩,⟨⟨⟨Z163,(R (R Z5035 u63 63) u127 127),Z163,Z163⟩,⟨(R (R Z1233 u84 84) u96 96),Z6300,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,(R u62 Z2358 62),Z3675⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R (R Z5571 u63 63) u93 93) u112 112) u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1759,Z6724,Z1759,Z1759⟩,(R Z2660 u116 116),(R Z4014 u76 76)⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z5739 u117 117),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u104 Z1963 104),Z6928,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u104 Z2912 104),(R Z4548 u124 124)⟩,⟨⟨(R u20 Z989 20),Z5956,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2206,(R Z7393 u116 116),Z2206,Z2206⟩,Z3376,(R Z4859 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1090,Z6052,Z1090,Z1090⟩,⟨Z2242,Z7627,Z2242,Z2242⟩,Z3446⟩,⟨⟨Z271,Z5247,Z271,Z271⟩,⟨Z1553,Z6460,Z1553,Z1553⟩,Z2440,Z3762⟩,⟨⟨(R u91 Z531 91),(R (R Z5650 u96 96) u124 124),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1817,Z6764,Z1817,Z1817⟩,(R u20 Z2686 20),(R (R Z4117 u63 63) u127 127)⟩,⟨⟨(R u71 Z745 71),(R (R Z5787 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2023 71),(R Z7059 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4670 u63 63) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4971 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1143 7),(R Z6136 u74 74),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2258,(R Z7828 u116 116),Z2258,Z2258⟩,Z3525⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5297 u63 63) u112 112) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z1689 65),Z6572,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2535 121),Z3829⟩,⟨⟨Z605,(R Z5685 u124 124),Z605,Z605⟩,⟨Z1853,Z6859,Z1853,Z1853⟩,(R u62 Z2789 62),(R Z4380 u93 93)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R (R Z5834 u63 63) u117 117) u127 127),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u57 Z2089 57),(R Z7145 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4738 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5002,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1182,Z6232,Z1182,Z1182⟩,Z2328,Z3644⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5517 u93 93) u96 96) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1741,Z6660,Z1741,Z1741⟩,Z2613,Z3876⟩,⟨⟨(R Z651 u93 93),Z5711,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1919,(R Z6893 u74 74),Z1919,Z1919⟩,(R Z2850 u63 63),Z4478⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R Z5861 u63 63) u127 127),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z2163,(R Z7276 u116 116),Z2163,Z2163⟩,Z3323,(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5043 u117 117),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u92 (R u91 Z1374 91) 92),Z6320,(R u92 (R u91 Z1374 91) 92),(R u92 (R u91 Z1374 91) 92)⟩,(R u62 Z2365 62),Z3713⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1763,(R Z6733 u74 74),Z1763,Z1763⟩,(R Z2664 u116 116),(R (R Z4024 u76 76) u112 112)⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z5747 u117 117),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1977,Z6940,Z1977,Z1977⟩,(R Z2926 u116 116),Z4570⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u28 28),Z5972,(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨Z2213,Z7430,Z2213,Z2213⟩,Z3385,(R (R Z4866 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4924 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z1103 82),Z6072,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2246,(R Z7683 u116 116),Z2246,Z2246⟩,Z3471⟩,⟨⟨Z291,(R Z5261 u112 112),Z291,Z291⟩,⟨(R (R Z1579 u27 27) u63 63),Z6480,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,(R (R Z2451 u112 112) u127 127),Z3780⟩,⟨⟨Z547,Z5657,Z547,Z547⟩,⟨Z1822,Z6786,Z1822,Z1822⟩,Z2740,(R Z4200 u93 93)⟩,⟨⟨(R u71 Z751 71),(R (R Z5798 u112 112) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z2068 104),(R Z7070 u74 74),(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u57 Z3021 57),Z4684⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4981 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1149 7),(R Z6168 u74 74),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2262,Z7850,Z2262,Z2262⟩,Z3589⟩,⟨⟨(R u71 Z325 71),(R (R Z5306 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u65 Z1698 65),Z6592,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2548 121),Z3858⟩,⟨⟨Z618,Z5693,Z618,Z618⟩,⟨(R u104 Z1862 104),(R Z6867 u116 116),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u126 Z2812 126),(R Z4400 u93 93)⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z5842 u63 63) u112 112) u127 127),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R u121 Z2117 121),(R Z7167 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u62 Z3194 62) u64 64),(R (R Z4747 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5008 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1197,Z6252,Z1197,Z1197⟩,Z2344,Z3656⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1749,Z6692,Z1749,Z1749⟩,Z2632,Z3881⟩,⟨⟨Z655,(R (R Z5724 u63 63) u127 127),Z655,Z655⟩,⟨Z1924,(R Z6898 u74 74),Z1924,Z1924⟩,(R (R Z2873 u117 117) u127 127),(R Z4488 u112 112)⟩,⟨⟨Z917,(R (R Z5867 u63 63) u127 127),Z917,Z917⟩,⟨(R (R Z2185 u74 74) u122 122),Z7295,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,Z3335,(R (R Z4833 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z1384 91),(R Z6344 u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u126 Z2382 126),Z3733⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5597 u63 63) u96 96) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1787,(R Z6741 u74 74),Z1787,Z1787⟩,(R u20 Z2673 20),(R (R (R Z4046 u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z713 7),(R Z5754 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1995 7),Z6976,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2941 57),(R Z4594 u112 112)⟩,⟨⟨Z1044,Z5996,Z1044,Z1044⟩,⟨Z2223,Z7464,Z2223,Z2223⟩,Z3412,(R (R (R Z4875 u63 63) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4888 u63 63) u76 76) u112 112) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1072 u117 117),Z6020,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2233,Z7483,Z2233,Z2233⟩,Z3425⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5229 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1470,Z6420,Z1470,Z1470⟩,(R Z2396 u112 112),Z3753⟩,⟨⟨Z462,(R (R (R Z5631 u63 63) u96 96) u127 127),Z462,Z462⟩,⟨Z1799,Z6749,Z1799,Z1799⟩,Z2678,Z4092⟩,⟨⟨(R u7 Z723 7),(R Z5769 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z7042 u74 74),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u121 Z2955 121),(R Z4633 u117 117)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4933 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1126 u94 94),Z6100,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2251,(R Z7780 u116 116),Z2251,Z2251⟩,Z3505⟩,⟨⟨Z297,(R Z5270 u112 112),Z297,Z297⟩,⟨Z1620,Z6504,Z1620,Z1620⟩,(R (R Z2475 u40 40) u64 64),Z3806⟩,⟨⟨Z555,(R Z5665 u112 112),Z555,Z555⟩,⟨Z1833,Z6814,Z1833,Z1833⟩,(R u62 Z2774 62),(R Z4228 u112 112)⟩,⟨⟨Z773,(R (R (R Z5813 u63 63) u117 117) u127 127),Z773,Z773⟩,⟨(R (R u104 Z2078 104) u112 112),(R Z7078 u74 74),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,(R (R Z3093 u28 28) u64 64),(R Z4712 u117 117)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4989 u96 96) u124 124),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u71 Z1167 71),Z6192,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2293 u76 76) u112 112) u124 124),Z3615⟩,⟨⟨(R u71 Z330 71),(R (R Z5311 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1712,Z6620,Z1712,Z1712⟩,(R Z2582 u18 18),Z3863⟩,⟨⟨Z626,(R Z5700 u124 124),Z626,Z626⟩,⟨Z1879,(R Z6884 u74 74),Z1879,Z1879⟩,Z2825,(R (R (R Z4420 u63 63) u93 93) u127 127)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5854,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u121 Z2126 121),Z7191,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3207 126),(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5020 u63 63) u127 127),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6284,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R u62 Z2351 62),Z3671⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1755,Z6714,Z1755,Z1755⟩,Z2657,(R Z4004 u76 76)⟩,⟨⟨Z667,(R (R Z5734 u112 112) u117 117),Z667,Z667⟩,⟨(R u104 Z1954 104),Z6920,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R (R Z2899 u40 40) u64 64),(R Z4528 u112 112)⟩,⟨⟨(R u20 Z976 20),(R (R (R Z5872 u63 63) u124 124) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2196,(R Z7305 u116 116),Z2196,Z2196⟩,Z3372,(R (R (R Z4848 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4894 u76 76) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1076,Z6036,Z1076,Z1076⟩,⟨Z2239,Z7605,Z2239,Z2239⟩,Z3437⟩,⟨⟨Z268,(R Z5241 u96 96),Z268,Z268⟩,⟨(R u62 Z1515 62),(R Z6444 u116 116),(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2405,Z3759⟩,⟨⟨(R Z517 u27 27),(R (R (R Z5642 u63 63) u96 96) u127 127),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1814,Z6757,Z1814,Z1814⟩,(R u20 Z2682 20),Z4104⟩,⟨⟨(R u71 Z739 71),(R Z5777 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z2019 71),(R Z7053 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2961 121),(R (R Z4648 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4967 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1137 7),(R Z6120 u74 74),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2255,(R Z7801 u116 116),Z2255,Z2255⟩,Z3519⟩,⟨⟨(R u7 Z317 7),(R (R Z5284 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u1 Z1663 1),(R Z6527 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2509 57),Z3824⟩,⟨⟨Z564,(R Z5678 u124 124),Z564,Z564⟩,⟨(R u104 Z1845 104),Z6849,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u62 Z2783 62),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z779,(R (R Z5827 u63 63) u127 127),Z779,Z779⟩,⟨(R (R u104 Z2082 104) u112 112),(R (R Z7105 u74 74) u116 116),(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,(R u62 (R u57 Z3129 57) 62),(R (R (R Z4731 u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4995 u112 112),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u71 Z1174 71),Z6212,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2316,Z3620⟩,⟨⟨Z334,(R (R Z5511 u93 93) u96 96),Z334,Z334⟩,⟨Z1729,Z6644,Z1729,Z1729⟩,(R u82 Z2596 82),Z3873⟩,⟨⟨Z647,(R Z5705 u124 124),Z647,Z647⟩,⟨Z1894,(R Z6889 u74 74),Z1894,Z1894⟩,Z2838,(R (R (R Z4466 u63 63) u96 96) u127 127)⟩,⟨⟨(R u65 Z856 65),(R (R Z5858 u117 117) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2157,(R Z7225 u116 116),Z2157,Z2157⟩,Z3319,(R (R (R Z4783 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5036 u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1234 u84 84) u96 96),Z6304,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,(R u62 Z2360 62),Z3677⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1760,Z6727,Z1760,Z1760⟩,(R Z2661 u116 116),(R Z4016 u76 76)⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z5741 u124 124),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R u104 Z1965 104),Z6934,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u104 Z2914 104),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u28 28),(R Z5960 u74 74),(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨Z2207,Z7412,Z2207,Z2207⟩,Z3378,(R (R Z4861 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4902 u63 63) u76 76) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1098 u18 18),Z6056,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2243,(R Z7628 u116 116),Z2243,Z2243⟩,Z3447⟩,⟨⟨Z272,Z5252,Z272,Z272⟩,⟨(R Z1574 u27 27),Z6464,(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R (R Z2448 u112 112) u127 127),Z3763⟩,⟨⟨(R u91 Z535 91),(R (R (R Z5651 u63 63) u96 96) u127 127),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1818,Z6780,Z1818,Z1818⟩,Z2722,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5788 u63 63) u124 124) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 Z2057 104),(R Z7060 u74 74),(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4671 u63 63) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4975 u93 93) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1145 7),(R Z6144 u74 74),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2259,Z7837,Z2259,Z2259⟩,Z3528⟩,⟨⟨(R u71 Z321 71),(R Z5299 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u65 Z1692 65),Z6576,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2541 121),Z3830⟩,⟨⟨Z606,(R (R Z5686 u63 63) u127 127),Z606,Z606⟩,⟨(R u104 Z1855 104),(R Z6861 u116 116),(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u62 Z2790 62),(R Z4384 u93 93)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5836 u63 63) u127 127),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u57 Z2095 57),(R (R Z7150 u74 74) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 Z3181 62),(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5004,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z1187 20),Z6236,(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2334,Z3645⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5519 u93 93) u96 96) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1743,Z6664,Z1743,Z1743⟩,Z2619,Z3877⟩,⟨⟨Z652,Z5712,Z652,Z652⟩,⟨(R Z1920 u117 117),(R Z6894 u74 74),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z2857,Z4480⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R (R Z5862 u63 63) u124 124) u127 127),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z2164,(R Z7288 u116 116),Z2164,Z2164⟩,Z3326,(R (R Z4829 u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5046 u63 63) u127 127),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u92 (R u91 Z1375 91) 92),Z6324,(R u92 (R u91 Z1375 91) 92),(R u92 (R u91 Z1375 91) 92)⟩,(R u62 Z2367 62),Z3716⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1764,(R Z6735 u74 74),Z1764,Z1764⟩,Z2665,(R Z4028 u76 76)⟩,⟨⟨Z705,(R (R Z5748 u117 117) u124 124),Z705,Z705⟩,⟨(R u7 Z1990 7),Z6942,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2938 57),Z4572⟩,⟨⟨Z1023,Z5980,Z1023,Z1023⟩,⟨Z2217,Z7440,Z2217,Z2217⟩,Z3386,(R (R (R Z4867 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4925,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,Z6076,Z1105,Z1105⟩,⟨Z2247,(R Z7716 u116 116),Z2247,Z2247⟩,Z3472⟩,⟨⟨Z293,Z5262,Z293,Z293⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z6484,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,(R (R Z2452 u112 112) u127 127),Z3782⟩,⟨⟨Z548,(R Z5659 u117 117),Z548,Z548⟩,⟨Z1826,Z6787,Z1826,Z1826⟩,Z2743,(R Z4204 u96 96)⟩,⟨⟨Z754,(R (R Z5800 u112 112) u124 124),Z754,Z754⟩,⟨(R u104 Z2069 104),(R Z7071 u74 74),(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R u121 Z3058 121),(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4983 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1158 71),Z6172,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2270,(R Z7851 u116 116),Z2270,Z2270⟩,Z3609⟩,⟨⟨(R u71 Z326 71),(R Z5307 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1700 65),(R Z6596 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2556 u117 117),Z3859⟩,⟨⟨Z620,(R Z5694 u117 117),Z620,Z620⟩,⟨(R Z1868 u116 116),Z6878,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u126 Z2813 126),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z5846 u63 63) u112 112) u127 127),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u121 Z2119 121),(R (R Z7168 u74 74) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3195 126),(R (R Z4749 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5011 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z1200 20),Z6260,(R u20 Z1200 20),(R u20 Z1200 20)⟩,Z2345,Z3663⟩,⟨⟨(R u71 Z362 71),(R Z5534 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1750,(R Z6704 u116 116),Z1750,Z1750⟩,Z2651,(R Z3976 u76 76)⟩,⟨⟨Z657,(R Z5725 u112 112),Z657,Z657⟩,⟨(R Z1945 u40 40),(R (R Z6899 u74 74) u116 116),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R (R Z2875 u117 117) u127 127),Z4492⟩,⟨⟨(R Z943 u27 27),(R (R (R Z5868 u63 63) u124 124) u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z2186 u74 74) u122 122),Z7298,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,Z3337,(R (R (R Z4834 u76 76) u96 96) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5056 u63 63) u124 124) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z6348,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,(R u126 Z2384 126),Z3735⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5607 u63 63) u96 96) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1788,(R Z6742 u74 74),Z1788,Z1788⟩,Z2674,(R Z4068 u93 93)⟩,⟨⟨(R u7 Z716 7),(R Z5759 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1996 7),Z7009,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2942 57),Z4603⟩,⟨⟨Z1046,Z6000,Z1046,Z1046⟩,⟨Z2224,(R Z7466 u116 116),Z2224,Z2224⟩,Z3413,(R (R (R Z4882 u63 63) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4890 u76 76) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z6024 u116 116),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2236,(R Z7484 u116 116),Z2236,Z2236⟩,Z3427⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u62 Z1504 62),Z6424,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2401,Z3754⟩,⟨⟨Z493,(R (R Z5632 u96 96) u112 112),Z493,Z493⟩,⟨Z1805,Z6751,Z1805,Z1805⟩,(R u20 Z2679 20),(R Z4096 u112 112)⟩,⟨⟨(R u7 Z725 7),(R (R Z5772 u112 112) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z7046 u74 74),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u121 Z2956 121),(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4934,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,(R Z6104 u74 74),Z1129,Z1129⟩,⟨Z2252,(R Z7792 u116 116),Z2252,Z2252⟩,Z3510⟩,⟨⟨Z298,(R Z5275 u124 124),Z298,Z298⟩,⟨(R (R Z1628 u28 28) u64 64),Z6508,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R Z2477 u64 64),Z3808⟩,⟨⟨Z557,(R Z5670 u124 124),Z557,Z557⟩,⟨Z1834,Z6822,Z1834,Z1834⟩,(R u62 Z2777 62),(R Z4240 u117 117)⟩,⟨⟨Z774,(R (R (R Z5816 u63 63) u124 124) u127 127),Z774,Z774⟩,⟨(R u104 Z2079 104),(R (R Z7080 u74 74) u116 116),(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4716 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4990 u63 63) u96 96) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1169 71),Z6200,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2294 u76 76) u112 112) u124 124),Z3616⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5312 u63 63) u124 124) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1713,(R Z6624 u116 116),Z1713,Z1713⟩,(R Z2584 u18 18),Z3864⟩,⟨⟨Z629,(R (R Z5701 u63 63) u127 127),Z629,Z629⟩,⟨Z1885,(R Z6885 u74 74),Z1885,Z1885⟩,Z2826,(R Z4448 u96 96)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z5855 u124 124),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u121 Z2128 121),Z7198,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z4776 u76 76)⟩⟩,⟨⟨⟨Z159,(R (R Z5028 u63 63) u127 127),Z159,Z159⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z6288 u116 116),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,(R u62 Z2354 62),Z3672⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5562 u93 93) u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1756,Z6715,Z1756,Z1756⟩,Z2658,(R Z4008 u76 76)⟩,⟨⟨Z675,(R (R Z5736 u112 112) u124 124),Z675,Z675⟩,⟨(R u104 Z1961 104),Z6923,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R (R Z2904 u40 40) u64 64),Z4532⟩,⟨⟨(R u20 Z977 20),Z5902,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2200,Z7370,Z2200,Z2200⟩,Z3373,(R (R Z4855 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1079,Z6040,Z1079,Z1079⟩,⟨Z2240,Z7614,Z2240,Z2240⟩,Z3443⟩,⟨⟨Z269,(R (R Z5245 u96 96) u124 124),Z269,Z269⟩,⟨(R u62 Z1516 62),Z6448,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2425 u63 63),Z3760⟩,⟨⟨(R Z518 u27 27),(R (R (R Z5646 u63 63) u96 96) u127 127),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1815,Z6760,Z1815,Z1815⟩,(R u20 Z2684 20),Z4112⟩,⟨⟨(R u71 Z740 71),(R (R Z5778 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z2021 71),(R Z7055 u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R Z4660 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4968 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1139 7),(R Z6124 u74 74),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2256,(R Z7813 u116 116),Z2256,Z2256⟩,Z3522⟩,⟨⟨(R u71 Z318 71),(R (R Z5291 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u1 Z1666 1),(R Z6528 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2512 57),Z3825⟩,⟨⟨(R Z571 u28 28),(R (R Z5679 u63 63) u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u104 Z1849 104),(R Z6854 u116 116),(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u62 Z2786 62),(R (R Z4372 u93 93) u96 96)⟩,⟨⟨Z780,(R Z5828 u117 117),Z780,Z780⟩,⟨Z2083,(R (R Z7116 u74 74) u116 116),Z2083,Z2083⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R Z4732 u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z5000 u124 124),Z88,Z88⟩,⟨(R u71 Z1175 71),Z6224,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2318,Z3632⟩,⟨⟨(R u7 Z335 7),(R (R Z5513 u93 93) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1735,(R Z6648 u116 116),Z1735,Z1735⟩,(R u82 Z2605 82),Z3874⟩,⟨⟨(R Z649 u93 93),(R (R (R Z5707 u63 63) u124 124) u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1895,(R Z6890 u74 74),Z1895,Z1895⟩,Z2848,(R (R (R Z4467 u63 63) u96 96) u127 127)⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z2159,Z7265,Z2159,Z2159⟩,Z3320,(R (R (R Z4813 u76 76) u93 93) u96 96)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5038 u112 112) u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u92 (R u91 Z1372 91) 92),Z6308,(R u92 (R u91 Z1372 91) 92),(R u92 (R u91 Z1372 91) 92)⟩,(R u62 Z2362 62),Z3708⟩,⟨⟨Z387,(R (R Z5577 u93 93) u117 117),Z387,Z387⟩,⟨Z1761,(R Z6731 u74 74),Z1761,Z1761⟩,(R Z2662 u116 116),(R Z4020 u76 76)⟩,⟨⟨(R Z702 u94 94),(R (R Z5742 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u104 Z1966 104),Z6937,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u104 Z2920 104),(R Z4564 u112 112)⟩,⟨⟨(R (R u20 (R Z994 u18 18) 20) u28 28),Z5964,(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R u20 (R Z994 u18 18) 20) u28 28)⟩,⟨Z2208,Z7416,Z2208,Z2208⟩,Z3382,(R Z4862 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z4903 u63 63) u76 76) u124 124) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1100,Z6060,Z1100,Z1100⟩,⟨Z2244,(R Z7676 u116 116),Z2244,Z2244⟩,Z3454⟩,⟨⟨Z288,(R (R Z5257 u63 63) u127 127),Z288,Z288⟩,⟨(R Z1577 u63 63),Z6468,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R Z2449 u112 112),Z3776⟩,⟨⟨(R u91 Z538 91),(R (R (R (R Z5652 u63 63) u96 96) u124 124) u127 127),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1820,Z6782,Z1820,Z1820⟩,Z2731,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u71 Z748 71),(R Z5792 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u104 Z2059 104),(R Z7064 u74 74),(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3018,Z4674⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4977 u93 93) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1146 7),(R Z6148 u74 74),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2260,(R Z7838 u116 116),Z2260,Z2260⟩,Z3534⟩,⟨⟨(R u71 Z322 71),Z5300,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1694 65),Z6580,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2542 121),Z3833⟩,⟨⟨Z609,(R (R Z5691 u112 112) u124 124),Z609,Z609⟩,⟨(R u104 Z1857 104),Z6863,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u62 Z2792 62),(R Z4392 u93 93)⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z5837 u63 63) u124 124) u127 127),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R u121 Z2112 121),(R (R Z7156 u74 74) u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 Z3191 62),(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5005 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z1193 20),Z6244,(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2336,Z3647⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z5520 u63 63) u93 93) u96 96) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1744,(R Z6668 u116 116),Z1744,Z1744⟩,Z2620,Z3878⟩,⟨⟨Z653,(R Z5715 u124 124),Z653,Z653⟩,⟨(R Z1921 u117 117),(R Z6895 u74 74),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z2858,Z4484⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z5863 u117 117),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z2173,Z7289,Z2173,Z2173⟩,Z3328,(R (R Z4830 u76 76) u96 96)⟩⟩,⟨⟨⟨Z194,(R Z5047 u117 117),Z194,Z194⟩,⟨(R u92 (R u91 Z1376 91) 92),Z6328,(R u92 (R u91 Z1376 91) 92),(R u92 (R u91 Z1376 91) 92)⟩,(R u62 Z2368 62),Z3719⟩,⟨⟨(R u1 Z405 1),(R (R (R (R Z5586 u63 63) u93 93) u124 124) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1765,(R Z6737 u74 74),Z1765,Z1765⟩,Z2668,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1992 7),(R Z6944 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2939 57),(R Z4582 u124 124)⟩,⟨⟨Z1032,Z5984,Z1032,Z1032⟩,⟨Z2219,(R Z7442 u116 116),Z2219,Z2219⟩,Z3388,(R (R Z4869 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4929,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z1108 82),Z6080,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2248,(R Z7728 u116 116),Z2248,Z2248⟩,Z3500⟩,⟨⟨Z294,(R Z5264 u117 117),Z294,Z294⟩,⟨Z1608,(R Z6488 u116 116),Z1608,Z1608⟩,(R Z2453 u127 127),Z3783⟩,⟨⟨Z550,(R Z5661 u124 124),Z550,Z550⟩,⟨Z1827,Z6789,Z1827,Z1827⟩,Z2744,Z4206⟩,⟨⟨Z758,(R (R (R Z5801 u63 63) u112 112) u127 127),Z758,Z758⟩,⟨(R u104 Z2072 104),(R Z7073 u74 74),(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u121 (R u91 Z3059 91) 121),(R Z4702 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4984 u96 96) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1161 71),Z6176,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2289 u112 112) u124 124),Z3610⟩,⟨⟨(R u71 Z327 71),(R (R Z5308 u117 117) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u65 Z1701 65),Z6600,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2560,Z3860⟩,⟨⟨Z621,Z5695,Z621,Z621⟩,⟨Z1871,(R Z6879 u116 116),Z1871,Z1871⟩,(R u126 Z2815 126),(R Z4412 u93 93)⟩,⟨⟨Z811,(R (R (R (R Z5849 u63 63) u112 112) u117 117) u127 127),Z811,Z811⟩,⟨(R u121 Z2121 121),(R Z7169 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3197 126),(R (R (R Z4750 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5013,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1206,Z6264,Z1206,Z1206⟩,Z2346,Z3666⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1752,Z6708,Z1752,Z1752⟩,Z2652,(R Z3984 u76 76)⟩,⟨⟨Z660,(R (R Z5731 u63 63) u127 127),Z660,Z660⟩,⟨(R Z1948 u40 40),(R Z6900 u74 74),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R u91 Z958 91),(R (R Z5869 u117 117) u124 124),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R Z2187 u74 74) u122 122),Z7299,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,Z3351,(R (R (R (R Z4837 u63 63) u76 76) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5222 u93 93) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1450,Z6404,Z1450,Z1450⟩,(R u126 Z2391 126),Z3737⟩,⟨⟨(R (R Z436 u74 74) u89 89),(R (R (R Z5616 u63 63) u96 96) u127 127),(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,⟨Z1790,(R Z6744 u74 74),Z1790,Z1790⟩,(R u20 Z2675 20),(R Z4072 u96 96)⟩,⟨⟨(R u7 Z719 7),(R Z5766 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1997 7),(R Z7020 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2945 57),(R Z4614 u124 124)⟩,⟨⟨Z1047,Z6004,Z1047,Z1047⟩,⟨Z2225,(R Z7472 u116 116),Z2225,Z2225⟩,Z3415,(R (R Z4883 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4891 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z6028,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2237,(R Z7486 u116 116),Z2237,Z2237⟩,Z3428⟩,⟨⟨Z247,(R Z5235 u96 96),Z247,Z247⟩,⟨(R u62 Z1509 62),Z6428,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2402,Z3756⟩,⟨⟨(R Z514 u27 27),(R (R Z5633 u96 96) u112 112),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1808,Z6753,Z1808,Z1808⟩,Z2680,Z4100⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5773 u63 63) u112 112) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z2016 71),(R Z7049 u74 74),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2958 121),(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4936 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1132 7),(R Z6108 u74 74),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2253,(R Z7794 u116 116),Z2253,Z2253⟩,Z3512⟩,⟨⟨(R u7 Z304 7),(R (R Z5276 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6512,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R (R Z2480 u40 40) u64 64),Z3821⟩,⟨⟨Z559,(R (R Z5671 u63 63) u127 127),Z559,Z559⟩,⟨Z1838,Z6835,Z1838,Z1838⟩,(R u62 Z2780 62),Z4244⟩,⟨⟨Z775,(R (R Z5821 u112 112) u124 124),Z775,Z775⟩,⟨(R (R u104 Z2080 104) u112 112),(R Z7096 u74 74),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,(R (R Z3097 u28 28) u64 64),(R (R (R Z4719 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4991,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u71 Z1171 71),Z6204,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2295,Z3618⟩,⟨⟨(R u71 Z332 71),(R (R Z5509 u93 93) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1724,Z6628,Z1724,Z1724⟩,(R Z2585 u18 18),Z3866⟩,⟨⟨Z632,(R (R Z5703 u117 117) u124 124),Z632,Z632⟩,⟨Z1888,(R Z6886 u74 74),Z1888,Z1888⟩,Z2828,(R (R Z4456 u96 96) u117 117)⟩,⟨⟨(R u65 Z849 65),(R (R Z5856 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2131,(R Z7200 u116 116),Z2131,Z2131⟩,(R (R (R (R Z3315 u96 96) u112 112) u124 124) u127 127),(R (R Z4777 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5032 u117 117),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1231 u84 84),Z6292,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u62 Z2356 62),Z3674⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1758,Z6716,Z1758,Z1758⟩,Z2659,(R Z4012 u76 76)⟩,⟨⟨Z680,(R (R (R Z5737 u63 63) u112 112) u127 127),Z680,Z680⟩,⟨(R u104 Z1962 104),Z6924,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u104 Z2907 104),(R Z4540 u117 117)⟩,⟨⟨(R u20 Z980 20),Z5906,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2202,Z7392,Z2202,Z2202⟩,Z3375,(R (R (R Z4858 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4898 u76 76) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1084,Z6044,Z1084,Z1084⟩,⟨Z2241,(R Z7616 u116 116),Z2241,Z2241⟩,Z3445⟩,⟨⟨Z270,(R (R (R Z5246 u63 63) u96 96) u127 127),Z270,Z270⟩,⟨(R u62 Z1520 62),Z6452,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2427 u63 63),Z3761⟩,⟨⟨(R Z519 u27 27),(R (R (R (R Z5649 u63 63) u96 96) u117 117) u127 127),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1816,(R Z6762 u116 116),Z1816,Z1816⟩,(R u20 Z2685 20),(R Z4116 u124 124)⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2022 71),(R Z7056 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4666 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4969 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1141 7),(R Z6128 u74 74),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2257,Z7827,Z2257,Z2257⟩,Z3524⟩,⟨⟨(R u71 Z319 71),(R (R Z5296 u112 112) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u1 Z1672 1),Z6532,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2518 57),Z3828⟩,⟨⟨Z599,(R Z5683 u117 117),Z599,Z599⟩,⟨(R u104 Z1851 104),Z6856,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u62 Z2787 62),(R Z4376 u93 93)⟩,⟨⟨Z782,(R (R Z5831 u63 63) u127 127),Z782,Z782⟩,⟨(R u57 Z2086 57),(R (R Z7126 u74 74) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5001 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1177,(R Z6228 u116 116),Z1177,Z1177⟩,Z2320,Z3642⟩,⟨⟨(R u7 Z336 7),(R (R Z5515 u93 93) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1740,Z6652,Z1740,Z1740⟩,(R (R Z2607 u116 116) u122 122),Z3875⟩,⟨⟨(R Z650 u93 93),(R Z5710 u112 112),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1897,(R Z6892 u74 74),Z1897,Z1897⟩,(R Z2849 u63 63),Z4476⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z5860 u124 124),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z2162,(R Z7270 u116 116),Z2162,Z2162⟩,Z3322,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5041 u63 63) u112 112) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u92 (R u91 Z1373 91) 92),Z6316,(R u92 (R u91 Z1373 91) 92),(R u92 (R u91 Z1373 91) 92)⟩,(R u62 Z2364 62),Z3710⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1762,(R Z6732 u74 74),Z1762,Z1762⟩,(R Z2663 u116 116),(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z5746 u63 63) u127 127),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1975,Z6938,Z1975,Z1975⟩,(R u104 Z2924 104),Z4568⟩,⟨⟨(R (R u20 Z995 20) u28 28),Z5968,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z2210,(R Z7421 u116 116),Z2210,Z2210⟩,Z3384,(R Z4863 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4923 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1102 u18 18),Z6068,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2245,Z7682,Z2245,Z2245⟩,Z3469⟩,⟨⟨Z290,Z5258,Z290,Z290⟩,⟨(R (R Z1578 u27 27) u63 63),Z6472,(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,(R (R Z2450 u112 112) u127 127),Z3778⟩,⟨⟨(R Z541 u76 76),(R Z5656 u112 112),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1821,Z6785,Z1821,Z1821⟩,Z2735,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R u71 Z749 71),(R (R Z5795 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 Z2062 104),(R Z7069 u74 74),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u57 Z3020 57),(R Z4680 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4979 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1148 7),(R Z6160 u74 74),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2261,(R Z7849 u116 116),Z2261,Z2261⟩,Z3550⟩,⟨⟨(R u71 Z324 71),(R (R Z5302 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u65 Z1695 65),Z6588,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2547 121),Z3854⟩,⟨⟨Z615,(R (R (R Z5692 u63 63) u112 112) u127 127),Z615,Z615⟩,⟨Z1859,Z6865,Z1859,Z1859⟩,(R u126 Z2809 126),(R (R Z4396 u93 93) u112 112)⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R (R Z5841 u112 112) u124 124),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u121 Z2115 121),(R (R Z7161 u74 74) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 Z3193 62),(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5006,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z1195 20),Z6248,(R u20 Z1195 20),(R u20 Z1195 20)⟩,Z2342,Z3651⟩,⟨⟨(R u7 Z342 7),(R (R Z5528 u93 93) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1746,Z6672,Z1746,Z1746⟩,Z2623,Z3879⟩,⟨⟨Z654,(R (R Z5716 u63 63) u127 127),Z654,Z654⟩,⟨(R Z1923 u117 117),(R Z6897 u74 74),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R Z2872 u117 117) u127 127),(R Z4486 u112 112)⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z5866 u124 124),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R Z2183 u122 122),(R Z7292 u116 116),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3333,(R (R Z4832 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5050 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 (R u91 Z1377 91) 92),Z6340,(R u92 (R u91 Z1377 91) 92),(R u92 (R u91 Z1377 91) 92)⟩,(R u126 Z2380 126),Z3722⟩,⟨⟨(R u65 Z424 65),(R (R Z5591 u96 96) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1773,(R Z6740 u74 74),Z1773,Z1773⟩,(R u20 Z2670 20),(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5752 u63 63) u124 124) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1993 7),Z6964,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2940 57),(R (R Z4587 u63 63) u127 127)⟩,⟨⟨Z1038,Z5988,Z1038,Z1038⟩,⟨Z2220,Z7461,Z2220,Z2220⟩,Z3390,(R (R Z4874 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4930 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z1114 82),Z6092,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2249,(R Z7730 u116 116),Z2249,Z2249⟩,Z3501⟩,⟨⟨Z295,Z5265,Z295,Z295⟩,⟨Z1609,Z6492,Z1609,Z1609⟩,Z2458,Z3803⟩,⟨⟨Z551,(R (R Z5662 u63 63) u127 127),Z551,Z551⟩,⟨Z1828,(R Z6791 u116 116),Z1828,Z1828⟩,Z2745,Z4223⟩,⟨⟨Z770,(R (R Z5806 u63 63) u127 127),Z770,Z770⟩,⟨(R u104 Z2075 104),(R Z7074 u74 74),(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u121 (R u91 Z3060 91) 121),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4985 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1163 71),Z6184,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R Z2291 u76 76) u112 112) u124 124),Z3611⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u65 Z1703 65),Z6604,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2572,Z3861⟩,⟨⟨Z623,(R Z5696 u124 124),Z623,Z623⟩,⟨Z1874,Z6880,Z1874,Z1874⟩,(R u126 Z2816 126),(R (R Z4416 u93 93) u124 124)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5851 u63 63) u112 112) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2123 121),(R (R Z7170 u74 74) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3198 126),(R (R Z4770 u76 76) u93 93)⟩⟩,⟨⟨⟨Z141,(R Z5014 u112 112),Z141,Z141⟩,⟨Z1212,Z6268,Z1212,Z1212⟩,Z2347,Z3668⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1753,(R Z6712 u116 116),Z1753,Z1753⟩,Z2655,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨Z663,(R Z5732 u112 112),Z663,Z663⟩,⟨(R u104 Z1951 104),(R Z6915 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2878,(R (R Z4511 u63 63) u127 127)⟩,⟨⟨(R u91 Z961 91),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z2188 u74 74) u122 122),Z7301,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,Z3353,(R Z4840 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5223 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1459,Z6408,Z1459,Z1459⟩,(R u126 Z2393 126),Z3738⟩,⟨⟨Z453,(R Z5619 u96 96),Z453,Z453⟩,⟨Z1791,(R Z6745 u74 74),Z1791,Z1791⟩,(R u20 Z2676 20),Z4076⟩,⟨⟨(R u7 Z720 7),(R (R Z5767 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7032 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u57 Z2948 57),(R Z4624 u112 112)⟩,⟨⟨Z1049,Z6008,Z1049,Z1049⟩,⟨Z2226,Z7475,Z2226,Z2226⟩,Z3422,(R (R Z4884 u76 76) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23545 ok23545)
