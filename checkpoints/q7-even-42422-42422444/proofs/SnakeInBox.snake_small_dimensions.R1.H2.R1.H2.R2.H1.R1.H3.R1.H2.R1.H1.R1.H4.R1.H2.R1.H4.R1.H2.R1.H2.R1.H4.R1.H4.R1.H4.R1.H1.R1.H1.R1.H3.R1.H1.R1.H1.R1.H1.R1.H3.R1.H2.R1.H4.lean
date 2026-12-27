import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s38001 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1053941278180196404) (lf 57349) (lf 57349)) (node (lf 14966579351) (lf 8486457122796149047324) (lf 14966579351) (lf 14966579351)) (node (lf 47833655337027) (lf 116556286312532) (lf 47833655337027) (lf 47833655337027)) (node (lf 66528037642341) (lf 7453223284083444187168) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13490004101) (lf 954873081494143048) (lf 13490004101) (lf 13490004101)) (node (lf 127005875364007) (lf 98963563216948) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 7969660047360073564168) (lf 1679437) (lf 1679437)) (node (lf 135255098540210) (lf 7969885243834116915238) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3288604689) (lf 8456634379) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 918834387595395126) (lf 7449468967) (lf 7449468967)) (node (lf 48933972369429) (lf 8191020978444014092300) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211553) (lf 8781650087062056714310) (lf 3211553) (lf 3211553))) (node (node (lf 18143619768341) (lf 109959216431128) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416639157) (lf 116554004594752) (lf 12416639157) (lf 12416639157)) (node (lf 1827033) (lf 8781541973183208931348) (lf 1827033) (lf 1827033)) (lf 3219847))) (node (node (node (lf 1335429) (lf 1026920777309929483) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 7379517379178834346028) (lf 2886000675) (lf 2886000675)) (node (lf 927851487757353094) (lf 119854821228630) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 130857656139946) (lf 936849888300892192) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 81000834017446539126980612) (lf 1026937272601968724) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101166882259080) (lf 954862085102796852) (lf 101166882259080) (lf 101166882259080)) (node (lf 6375989323) (lf 7674566185375712411656) (lf 6375989323) (lf 6375989323)) (node (lf 8121139288) (lf 7674755355251759988778) (lf 8121139288) (lf 8121139288))) (node (node (lf 1812111379) (lf 954857684640038936) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 8486529194683838267446) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 65426780905495) (lf 7453223273088327909388) (lf 65426780905495) (lf 65426780905495)) (lf 3309867)) (node (node (lf 102815008792731) (lf 7516897304) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523358263) (lf 126452293746752) (lf 8523358263) (lf 8523358263)) (node (lf 15504023779) (lf 7674566193072293806102) (lf 15504023779) (lf 15504023779)) (lf 9328836632))) (node (node (node (lf 2483101701) (lf 1035930175722176523) (lf 2483101701) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 900814491527741484) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 468422745127460934) (lf 1026940570264436826) (lf 468422745127460934) (lf 468422745127460934)) (node (lf 110620845065368920025317422) (lf 8191291205416773091360) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 253969) (lf 8053768203) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 1035926878395613236) (lf 129205167022243) (lf 129205167022243)) (node (lf 8781650092566125297862) (lf 972878683709308936) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3260681) (lf 909823888732012592) (lf 3260681) (lf 3260681))) (node (node (lf 29139004497941) (lf 837769590141796376) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 102262098100282) (lf 12282388627) (lf 12282388627)) (node (lf 12691900403601495359512) (lf 7674755338759085572108) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3293511)) (node (node (lf 18143888236557) (lf 774704905868115996) (lf 18143888236557) (lf 18143888236557)) (node (lf 1663171) (lf 109959216545864) (lf 1663171) (lf 1663171)) (node (lf 15369789605) (lf 7453376400973216923670) (lf 15369789605) (lf 15369789605)) (lf 954848892238331932))) (node (node (node (lf 188423) (lf 5771886603) (lf 188423) (lf 188423)) (node (lf 125905692565637) (lf 94566456623148) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 126452293828710) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129789796400) (lf 972867686445547556) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1695883) (lf 125353386295396) (lf 1695883) (lf 1695883)) (node (lf 95119232770189) (lf 954863182198341686) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724066449) (lf 8191327221019652587528) (lf 114912724066449) (lf 114912724066449)) (node (lf 3195157) (lf 114361558171728) (lf 3195157) (lf 3195157))) (node (node (lf 954862087519248530) (lf 102262634922008) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101167217803412) (lf 981886981401952314) (lf 101167217803412) (lf 101167217803412)) (node (lf 122060489244826) (lf 7969714097152671875092) (lf 122060489244826) (lf 122060489244826)) (lf 3162463)) (node (node (lf 1302559) (lf 819740902544556060) (lf 1302559) (lf 1302559)) (node (lf 13758963845) (lf 109959216758856) (lf 13758963845) (lf 13758963845)) (node (lf 127008828350631) (lf 6272613645666841002010) (lf 127008828350631) (lf 127008828350631)) (lf 94567060668460)))) (node (node (node (node (lf 548869) (lf 98964099989515) (lf 548869) (lf 548869)) (node (lf 35736342732817) (lf 981870488727535644) (lf 35736342732817) (lf 35736342732817)) (node (lf 56630687899719) (lf 8486529211176512684116) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282196226605860044872) (lf 6494019613846566944800) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 221195) (lf 1026930675532202056) (lf 221195) (lf 221195)) (node (lf 11208532105) (lf 8486403092794760036404) (lf 11208532105) (lf 11208532105)) (node (lf 5369339916) (lf 6493929528659879837704) (lf 5369339916) (lf 5369339916)) (node (lf 8121147479) (lf 8191264187117543702566) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 8456699915) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 8486457137089800208438) (lf 16040468655) (lf 16040468655)) (node (lf 5906276372) (lf 7305586270103599759372) (lf 5906276372) (lf 5906276372)) (node (lf 3195173) (lf 936859780147445834) (lf 3195173) (lf 3195173))) (node (node (lf 48930482233367) (lf 112158239719448) (lf 48930482233367) (lf 48930482233367)) (node (lf 32438948806682) (lf 116556688949312) (lf 32438948806682) (lf 32438948806682)) (node (lf 1826977) (lf 8781559987581718446100) (lf 1826977) (lf 1826977)) (lf 94567328481304))) (node (node (node (lf 1335431) (lf 1053942377691824182) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 819749698234925100) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 125352379449430) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 7453376406470775062560) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787525) (lf 116557561593940) (lf 112709673787525) (lf 112709673787525)) (node (lf 90067113590792198824411146) (lf 98963563397172) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 7969732104954111623176) (lf 7449862223) (lf 7449862223)) (node (lf 3162371) (lf 8781559999676346351658) (lf 3162371) (lf 3162371))) (node (node (lf 10403094675) (lf 94566456066072) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409680) (lf 1035927977370370102) (lf 97318457409680) (lf 97318457409680)) (node (lf 1777753) (lf 7453250294686092181516) (lf 1777753) (lf 1777753)) (lf 3260721)) (node (node (lf 120409073885339) (lf 119854821228568) (lf 120409073885339) (lf 120409073885339)) (node (lf 3959873567) (lf 8456699968) (lf 3959873567) (lf 3959873567)) (node (lf 15772475619) (lf 7969732112650693017622) (lf 15772475619) (lf 15772475619)) (lf 126452897726488))) (node (node (node (lf 9463472261) (lf 102262634921991) (lf 9463472261) (lf 9463472261)) (node (lf 15369281699) (lf 954857684774584364) (lf 15369281699) (lf 15369281699)) (node (lf 13490512009) (lf 119855224062042) (lf 13490512009) (lf 13490512009)) (node (lf 131407411994831) (lf 7453232293481722200100) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 647179) (lf 1026940571136852058) (lf 647179) (lf 647179)) (node (lf 8633913991695749628042) (lf 98964503134260) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843434569) (lf 7674737322161552801800) (lf 62127843434569) (lf 62127843434569)) (node (lf 3195149) (lf 1071953475720249392) (lf 3195149) (lf 3195149))) (node (node (lf 83417800140907063963435012) (lf 100061329932312) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 900822188109135930) (lf 1482805) (lf 1482805)) (node (lf 52232909905995) (lf 7453160227091591118868) (lf 52232909905995) (lf 52232909905995)) (lf 3244363)) (node (node (lf 17594132414476) (lf 8412526031313100505116) (lf 17594132414476) (lf 17594132414476)) (node (lf 14161600707) (lf 8486529204579442917448) (lf 14161600707) (lf 14161600707)) (node (lf 57731273482279) (lf 891795196571336726) (lf 57731273482279) (lf 57731273482279)) (lf 85771236016156))) (node (node (node (lf 1237127) (lf 125353654517824) (lf 1237127) (lf 1237127)) (node (lf 30239724199971) (lf 8043600170231632674868) (lf 30239724199971) (lf 30239724199971)) (node (lf 113813212455107) (lf 8456700016) (lf 113813212455107) (lf 113813212455107)) (node (lf 974931) (lf 828759099599880230) (lf 974931) (lf 974931))) (node (node (lf 1433759) (lf 126453166243942) (lf 1433759) (lf 1433759)) (node (lf 96768634470540) (lf 1035927976698970166) (lf 96768634470540) (lf 96768634470540)) (node (lf 1728595) (lf 5534689831825006821388) (lf 1728595) (lf 1728595)) (node (lf 3211543) (lf 1071975470918910040) (lf 3211543) (lf 3211543))) (node (node (lf 1237015) (lf 125351036977176) (lf 1237015) (lf 1237015)) (node (lf 3691307031) (lf 1035930176930496570) (lf 3691307031) (lf 3691307031)) (node (lf 1826911) (lf 7453232284685629177876) (lf 1826911) (lf 1826911)) (lf 3318163)) (node (node (lf 6375612447) (lf 900805692213428252) (lf 6375612447) (lf 6375612447)) (node (lf 15369674957) (lf 112158239801420) (lf 15369674957) (lf 15369674957)) (node (lf 135805189808295) (lf 828753601236353050) (lf 135805189808295) (lf 135805189808295)) (lf 819754097288069172)))) (node (node (node (node (lf 548875) (lf 837769590141796363) (lf 548875) (lf 548875)) (node (lf 10625612834976808796176) (lf 1035913684256079900) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630687948871) (lf 1035944470044786772) (lf 56630687948871) (lf 56630687948871)) (node (lf 58830516477995) (lf 7305703374689027883040) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1269899) (lf 109960223457352) (lf 1269899) (lf 1269899)) (node (lf 12416589989) (lf 7822338320538517733428) (lf 12416589989) (lf 12416589989)) (node (lf 14027432077) (lf 7674521149379438624776) (lf 14027432077) (lf 14027432077)) (node (lf 8523800631) (lf 972868785957175334) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456905) (lf 85767678558232) (lf 11879456905) (lf 11879456905)) (node (lf 1071953480082866342) (lf 1026920777310191670) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14564368533) (lf 828747003226963980) (lf 14564368533) (lf 14564368533)) (node (lf 3227943) (lf 1071971067906293840) (lf 3227943) (lf 3227943))) (node (node (lf 48929945329673) (lf 1035944469373550616) (lf 48929945329673) (lf 48929945329673)) (node (lf 12550750362) (lf 8456421440) (lf 12550750362) (lf 12550750362)) (node (lf 1712289) (lf 1071938082557460500) (lf 1712289) (lf 1712289)) (lf 9328656408))) (node (node (node (lf 1597579) (lf 100064887242806) (lf 1597579) (lf 1597579)) (node (lf 12013887651) (lf 837764097147093036) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 126452293746774) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574823) (lf 891800694129475616) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112710479093893) (lf 125353386082390) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816082665643) (lf 981883682330198068) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966989007) (lf 747672311913824264) (lf 14966989007) (lf 14966989007)) (node (lf 3252619) (lf 972878686393663536) (lf 3252619) (lf 3252619))) (node (node (lf 12013723795) (lf 98961818288152) (lf 12013723795) (lf 12013723795)) (node (lf 3557187619) (lf 100063612108854) (lf 3557187619) (lf 3557187619)) (node (lf 66526426882121) (lf 909828289194442764) (lf 66526426882121) (lf 66526426882121)) (lf 3244351)) (node (node (lf 120409073868947) (lf 125352379449368) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732696716321784971294) (lf 8486457146985404858440) (lf 11732696716321784971294) (lf 11732696716321784971294)) (node (lf 15772442787) (lf 7453277321781414592534) (lf 15772442787) (lf 15772442787)) (lf 9060679704))) (node (node (node (lf 10000375941) (lf 102263037575179) (lf 10000375941) (lf 10000375941)) (node (lf 12148121765) (lf 94566053756972) (lf 12148121765) (lf 12148121765)) (node (lf 14564335817) (lf 1035953267077333092) (lf 14564335817) (lf 14564335817)) (node (lf 1076488969238724782) (lf 792723701350400036) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81605370723245044590002182) (lf 119854821228555) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 7822257256844736544822) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901283135817486237712) (lf 7674755336560062316552) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326221) (lf 999907981276201030) (lf 3326221) (lf 3326221))) (node (node (lf 117108525670547) (lf 100063611633688) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740197) (lf 954865381355978810) (lf 101716973740197) (lf 101716973740197)) (node (lf 51683154083866) (lf 5903651739295679725588) (lf 51683154083866) (lf 51683154083866)) (lf 3211601)) (node (node (lf 88521223397517) (lf 819740898383806492) (lf 88521223397517) (lf 88521223397517)) (node (lf 13758963907) (lf 1026930674659786824) (lf 13758963907) (lf 13758963907)) (node (lf 65427989127207) (lf 909809595080851478) (lf 65427989127207) (lf 65427989127207)) (lf 810742500255236140))) (node (node (node (lf 13745036271621) (lf 9060614208) (lf 13745036271621) (lf 13745036271621)) (node (lf 10847144912193109417990) (lf 819754096684089396) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129206375243971) (lf 630578721601978376) (lf 129206375243971) (lf 129206375243971)) (node (lf 679987) (lf 909828290939273254) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 126452293746699) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 7822320307239519846454) (lf 3288719403) (lf 3288719403)) (node (lf 6107586627) (lf 6124985642184786214924) (lf 6107586627) (lf 6107586627)) (node (lf 3326231) (lf 909835983359918150) (lf 3326231) (lf 3326231))) (node (node (lf 84023517438318590189256710) (lf 918844280247222296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802102669479) (lf 102263038017594) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364418639) (lf 909828289731313684) (lf 69825364418639) (lf 69825364418639)) (lf 3162479)) (node (node (lf 253975) (lf 8486403079600620503068) (lf 253975) (lf 253975)) (node (lf 1026937276964864194) (lf 1035940072535146572) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 1108012517094375590) (lf 909828290133966874) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 900818890849321012)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900819990092513334) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521290514576) (lf 7822230229749414133804) (lf 88521290514576) (lf 88521290514576)) (node (lf 98531217821735768159698950) (lf 116556286525524) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 58830449360938) (lf 8191147090228696973344) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 42334217707533) (lf 1035940073810214988) (lf 42334217707533) (lf 42334217707533)) (node (lf 101166882275492) (lf 8043735278220454035508) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436465223) (lf 7453178234893030866952) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 909828291207708714) (lf 16577781943) (lf 16577781943))) (node (node (lf 14027202705) (lf 85769423388696) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446957) (lf 8412697182392592056374) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106488855) (lf 7305631306099873546252) (lf 48934106488855) (lf 48934106488855)) (lf 3162411)) (node (node (lf 85231410240267290920763402) (lf 116556688949272) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362559535) (lf 1035953265466703936) (lf 4362559535) (lf 4362559535)) (node (lf 7181475939) (lf 6272613643467817746454) (lf 7181475939) (lf 7181475939)) (lf 112159514787864))) (node (node (node (lf 7158066364012550996100) (lf 102263910039610) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894275619) (lf 900814489246040108) (lf 55528894275619) (lf 55528894275619)) (node (lf 57730333810761) (lf 8456634454) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826572574767) (lf 8191264183819008819232) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7526974222789667537028) (lf 9060614230) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129205167038635) (lf 1026919678603984948) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714443) (lf 792708308187611144) (lf 16040714443) (lf 16040714443)) (node (lf 3350935) (lf 7969885249331675054128) (lf 3350935) (lf 3350935))) (node (node (lf 7748434236364146507923) (lf 1053941275965161496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 954865381221597242) (lf 12148170915) (lf 12148170915)) (node (lf 48933972287513) (lf 7453376395475658784780) (lf 48933972287513) (lf 48933972287513)) (lf 3162439)) (node (node (lf 8043618171440365453450) (lf 128650914381848) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033746499) (lf 1026930672914841672) (lf 5033746499) (lf 5033746499)) (node (lf 6980149346) (lf 936849887629803542) (lf 6980149346) (lf 6980149346)) (lf 810733704162213916))) (node (node (node (lf 1220741) (lf 112159514787904) (lf 1220741) (lf 1220741)) (node (lf 15369412773) (lf 1026915281094344748) (lf 15369412773) (lf 15369412773)) (node (lf 972891882211819656) (lf 125352782200932) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129856913457) (lf 7453376408669798318116) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1433745) (lf 1053967666459263076) (lf 1433745) (lf 1433745)) (node (lf 24741830492172) (lf 8486340043499488362550) (lf 24741830492172) (lf 24741830492172)) (node (lf 114912858317001) (lf 8781559980984648679432) (lf 114912858317001) (lf 114912858317001)) (node (lf 3260687) (lf 972888582535184458) (lf 3260687) (lf 3260687))) (node (node (lf 117110136348821) (lf 102260353220632) (lf 117110136348821) (lf 117110136348821)) (node (lf 101167217918116) (lf 1026922976333447226) (lf 101167217918116) (lf 101167217918116)) (node (lf 122610245066907) (lf 6272613642368306118676) (lf 122610245066907) (lf 122610245066907)) (lf 3178841)) (node (node (lf 87971467575444) (lf 8043600157037493141532) (lf 87971467575444) (lf 87971467575444)) (node (lf 15369609411) (lf 1035937873914544200) (lf 15369609411) (lf 15369609411)) (node (lf 4353927054535982596166) (lf 972859989864153110) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 981879286095626284))) (node (node (node (lf 9740205138888510980100) (lf 8053587979) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282355879) (lf 954862082686713908) (lf 12282355879) (lf 12282355879)) (node (lf 8043708269824413548682) (lf 828743704423596040) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023603) (lf 101166210678822) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 9060679792) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 900819989085880374) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 7305577262904345001996) (lf 14698569923) (lf 14698569923)) (node (lf 3277083) (lf 8191327255104513048646) (lf 3277083) (lf 3277083))) (node (node (lf 86871553228934) (lf 1026930672914726936) (lf 86871553228934) (lf 86871553228934)) (node (lf 1107986675685277846) (lf 109958679560256) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 14967070927) (lf 7674737328758622568468) (lf 14967070927) (lf 14967070927)) (lf 3309935)) (node (node (lf 10805829783) (lf 8412634117704157593628) (lf 10805829783) (lf 10805829783)) (node (lf 1026937276964814980) (lf 1026937269984608340) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 57731273498697) (lf 7674755346455666966554) (lf 57731273498697) (lf 57731273498697)) (lf 981883684142137396))))) (node (node (node (node (node (lf 90117) (lf 98965375549492) (lf 90117) (lf 90117)) (node (lf 999887088878043286) (lf 954848890963263516) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 56629748359235) (lf 116556688965716) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129454227529) (lf 7969732118148251156512) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13490069641) (lf 109960223178824) (lf 13490069641) (lf 13490069641)) (node (lf 8486322024707295297670) (lf 98964100087860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 8191020976244990836744) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 891803992664358950) (lf 2023543) (lf 2023543))) (node (node (lf 5436088337) (lf 9329164400) (lf 5436088337) (lf 5436088337)) (node (lf 909359) (lf 954863182332723254) (lf 909359) (lf 909359)) (node (lf 5906276434) (lf 666609717644263436) (lf 5906276434) (lf 5906276434)) (node (lf 3244321) (lf 1071965570348154950) (lf 3244321) (lf 3244321))) (node (node (lf 13745439023113) (lf 109959619084312) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416630964) (lf 1026937269984591936) (lf 12416630964) (lf 12416630964)) (node (lf 14967054497) (lf 7674755343157132083220) (lf 14967054497) (lf 14967054497)) (lf 9059893259))) (node (node (node (lf 1597573) (lf 1026920779927552054) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 7822239236948668891180) (lf 3422871587) (lf 3422871587)) (node (lf 8486430125394151096454) (lf 119855223881814) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130857655943338) (lf 972878685319921696) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 81000834017453136398098442) (lf 1035944471588290644) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1400875) (lf 954862085505450036) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 7969714090555602108424) (lf 7449731147) (lf 7449731147)) (node (lf 8121024600) (lf 7969903260431649685546) (lf 8121024600) (lf 8121024600))) (node (node (lf 1812127763) (lf 94563771711512) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 1026920778115612726) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 4353854988144777773126) (lf 738667311682322444) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3178801)) (node (node (lf 120407194837147) (lf 8053768216) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523358255) (lf 128650914381888) (lf 8523358255) (lf 8523358255)) (node (lf 15772459235) (lf 7969714098252183502870) (lf 15772459235) (lf 15772459235)) (lf 119856096296984))) (node (node (node (lf 1409392645) (lf 1035930178205564986) (lf 1409392645) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 900814491930394668) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 396360752573235208) (lf 1035947769116541018) (lf 396360752573235208) (lf 396360752573235208)) (node (lf 110621361578709332567638062) (lf 972865487422292000) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 385041) (lf 9060728918) (lf 385041) (lf 385041)) (node (lf 6862972516324592599178) (lf 1035926878798266420) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 999900281473581064) (lf 1712209) (lf 1712209)) (node (lf 3293449) (lf 7969930285327948841008) (lf 3293449) (lf 3293449))) (node (node (lf 46731190542357) (lf 100059853537304) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824099) (lf 102262634971194) (lf 12550824099) (lf 12550824099)) (node (lf 14564368585) (lf 972854492306014220) (lf 14564368585) (lf 14564368585)) (lf 3342663)) (node (node (lf 15944730714125) (lf 6715425576528734748700) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 109959619199048) (lf 1728707) (lf 1728707)) (node (lf 15369781412) (lf 7674737329858134196246) (lf 15369781412) (lf 15369781412)) (lf 1026906486276390940))) (node (node (node (lf 319495) (lf 119856096297024) (lf 319495) (lf 319495)) (node (lf 125906229436549) (lf 94566456688684) (lf 125906229436549) (lf 125906229436549)) (node (lf 99739700883462732043010058) (lf 126452293894246) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129789599792) (lf 1071946878650482724) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1302663) (lf 125352782102539) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 100061330014262) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432081) (lf 972852293282758664) (lf 14027432081) (lf 14027432081)) (node (lf 3227925) (lf 1071971072872398928) (lf 3227925) (lf 3227925))) (node (node (lf 954862087049461892) (lf 102263037575192) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1499191) (lf 1026922977675739194) (lf 1499191) (lf 1499191)) (node (lf 122060489179290) (lf 720657311219318804) (lf 122060489179290) (lf 122060489179290)) (lf 3211615)) (node (node (lf 2214846491) (lf 837755296893321244) (lf 2214846491) (lf 2214846491)) (node (lf 15369674953) (lf 109959619412040) (lf 15369674953) (lf 15369674953)) (node (lf 135805726941383) (lf 828750302701420570) (lf 135805726941383) (lf 135805726941383)) (lf 94566053412875)))) (node (node (node (node (lf 548871) (lf 98965375615028) (lf 548871) (lf 548871)) (node (lf 35736342700049) (lf 1026906484464451612) (lf 35736342700049) (lf 35736342700049)) (node (lf 47834057990211) (lf 1026937270790029396) (lf 47834057990211) (lf 47834057990211)) (node (lf 13282196226605860028488) (lf 7305676353091263610912) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 352267) (lf 1035937874518523976) (lf 352267) (lf 352267)) (node (lf 12416589991) (lf 900818889037381684) (lf 12416589991) (lf 12416589991)) (node (lf 14027432139) (lf 828744803935240200) (lf 14027432139) (lf 14027432139)) (node (lf 8121147447) (lf 909818391173873702) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 9329164408) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 954863184077553718) (lf 11745452199) (lf 11745452199)) (node (lf 14564368595) (lf 7453160222693544607756) (lf 14564368595) (lf 14564368595)) (node (lf 3227941) (lf 972891875701358672) (lf 3227941) (lf 3227941))) (node (node (lf 48929945346057) (lf 116554004594712) (lf 48929945346057) (lf 48929945346057)) (node (lf 102816351084699) (lf 125351037157440) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777873) (lf 936830093333495828) (lf 1777873) (lf 1777873)) (lf 98965375057944))) (node (node (node (lf 1597575) (lf 100063074762763) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 819749698637578284) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 125352782102614) (lf 1646665) (lf 1646665)) (node (lf 62129856929895) (lf 7674737335355692335136) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 95118293082253) (lf 116557293224020) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 98964100268084) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4058707078566841499718) (lf 738665112659066888) (lf 4058707078566841499718) (lf 4058707078566841499718)) (node (lf 3187075) (lf 891813893100847152) (lf 3187075) (lf 3187075))) (node (node (lf 12013707411) (lf 819754091852234776) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 1035927977907241014) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 765688909446594572) (lf 48934106603593) (lf 48934106603593)) (lf 3309873)) (node (node (lf 102815008776339) (lf 119855223881752) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523309111) (lf 918844282663174216) (lf 8523309111) (lf 8523309111)) (node (lf 15504007363) (lf 828753600967917590) (lf 15504007363) (lf 15504007363)) (lf 128652189450264))) (node (node (node (lf 10000343173) (lf 102262634921995) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499043) (lf 954857686519414828) (lf 99517413499043) (lf 99517413499043)) (node (lf 119311039013063) (lf 119855224127578) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407411994799) (lf 7453250307880231714852) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 385055) (lf 1035947767908483083) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 98964503199796) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 7969885227341442498568) (lf 62127843418185) (lf 62127843418185)) (node (lf 3244301) (lf 909835988728627270) (lf 3244301) (lf 3244301))) (node (node (lf 83418980732527781374738436) (lf 981884780365135896) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3557179428) (lf 900822188511789114) (lf 3557179428) (lf 3557179428)) (node (lf 52232909905947) (lf 7674521155976508391444) (lf 52232909905947) (lf 52232909905947)) (lf 3260747)) (node (node (lf 15944663597068) (lf 8486313007608072929308) (lf 15944663597068) (lf 15944663597068)) (node (lf 15235342531) (lf 8634103157169387765832) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 7674755344256643710998) (lf 61029942616135) (lf 61029942616135)) (lf 85769960259591))) (node (node (node (lf 1368199) (lf 126450682822667) (lf 1368199) (lf 1368199)) (node (lf 10846928735012479320070) (lf 8412535051706494795828) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410416455883) (lf 5460866824533992112136) (lf 120410416455883) (lf 120410416455883)) (node (lf 974899) (lf 7453277330577507614758) (lf 974899) (lf 974899))) (node (node (lf 1695903) (lf 126452897874022) (lf 1695903) (lf 1695903)) (node (lf 95119165653132) (lf 100063074844726) (lf 95119165653132) (lf 95119165653132)) (node (lf 5839167571) (lf 5682263784414951669772) (lf 5839167571) (lf 5839167571)) (node (lf 3227927) (lf 130854232637544) (lf 3227927) (lf 3227927))) (node (node (lf 47830836387863) (lf 7516717080) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957927) (lf 1035930177333149754) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909938767) (lf 7453250299084138692628) (lf 52232909938767) (lf 52232909938767)) (lf 3342687)) (node (node (lf 2080595991) (lf 1026906483658850332) (lf 2080595991) (lf 2080595991)) (node (lf 14295867525) (lf 981896877006602316) (lf 14295867525) (lf 14295867525)) (node (lf 1108016365720846534) (lf 7453232287984164061210) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 837768496066019380)))) (node (node (node (node (lf 286739) (lf 837769595577647158) (lf 286739) (lf 286739)) (node (lf 10625612834976808763408) (lf 1053928082765594652) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 98530627489893313900199942) (lf 1035944470581657684) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 60480320979018) (lf 7453277327278972731424) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1400971) (lf 109960491892808) (lf 1400971) (lf 1400971)) (node (lf 11879620745) (lf 8412634130898297126964) (lf 11879620745) (lf 11879620745)) (node (lf 114362968260748) (lf 7969669054559328321544) (lf 114362968260748) (lf 114362968260748)) (node (lf 7986798679) (lf 1071947978162110502) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940553) (lf 981870486713761816) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 100063075024950) (lf 1450033) (lf 1450033)) (node (lf 118761551708308) (lf 7453178237092054122508) (lf 118761551708308) (lf 118761551708308)) (node (lf 3260711) (lf 999917871512141912) (lf 3260711) (lf 3260711))) (node (node (lf 48930482233353) (lf 1053958868151468056) (lf 48930482233353) (lf 48930482233353)) (node (lf 102816283967642) (lf 1026940568519524416) (lf 102816283967642) (lf 102816283967642)) (node (lf 122060287901856) (lf 6125012669280108625942) (lf 122060287901856) (lf 122060287901856)) (lf 109960223064088))) (node (node (node (lf 1335443) (lf 100064618856502) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 94565516705836) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745223) (lf 128650914381910) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856897103) (lf 8781541979780278698016) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 112711552835717) (lf 125353654517846) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204361732267) (lf 981883682867068980) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040730831) (lf 7453250292487068925960) (lf 16040730831) (lf 16040730831)) (node (lf 3260675) (lf 101166881767472) (lf 3260675) (lf 3260675))) (node (node (lf 14161207443) (lf 981883680853491736) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 100064014762038) (lf 3557187603) (lf 3557187603)) (node (lf 48934106505241) (lf 936849886958714892) (lf 48934106505241) (lf 48934106505241)) (lf 3277119)) (node (node (lf 6862900449933387776138) (lf 125352782102552) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362477601) (lf 954873079682203720) (lf 4362477601) (lf 4362477601)) (node (lf 8634112179769926238370) (lf 7969786155846221561878) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 8053260299))) (node (node (node (lf 11074117765) (lf 102263910547514) (lf 11074117765) (lf 11074117765)) (node (lf 11611185285) (lf 94566456410156) (lf 11611185285) (lf 11611185285)) (node (lf 14027399305) (lf 1053967664647323748) (lf 14027399305) (lf 14027399305)) (node (lf 131407344681134) (lf 909828290805055524) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1187979) (lf 119856096542810) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 837769592020877366) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540220432) (lf 7969903241739952013320) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3162383) (lf 108864000032838) (lf 3162383) (lf 3162383))) (node (node (lf 117110136283283) (lf 100064014286872) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740181) (lf 954865383100809274) (lf 101716973740181) (lf 101716973740181)) (node (lf 50033282596890) (lf 6272586620770541846548) (lf 50033282596890) (lf 50033282596890)) (lf 3244369)) (node (node (lf 86322065875085) (lf 7379517370382741323804) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295834819) (lf 8634112164368642523208) (lf 14295834819) (lf 14295834819)) (node (lf 57731273252903) (lf 8781559988681230073878) (lf 57731273252903) (lf 57731273252903)) (lf 819749693805658123))) (node (node (node (lf 40133852209157) (lf 7516717067) (lf 40133852209157) (lf 40133852209157)) (node (lf 88859811120685952352403462) (lf 8412553066105004310580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314784459) (lf 5534689829625983565832) (lf 129207314784459) (lf 129207314784459)) (node (lf 64877763379250) (lf 936849888703545382) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1140957193) (lf 128652189499498) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 900819986804178998) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 6272559594774731063308) (lf 14698586323) (lf 14698586323)) (node (lf 3162395) (lf 7969930297422576746566) (lf 3162395) (lf 3162395))) (node (node (lf 84023517546408279848181766) (lf 954873077803057176) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135802102669463) (lf 102263038083130) (lf 135802102669463) (lf 135802102669463)) (node (lf 12913148743045081579550) (lf 972878684514615316) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3244399)) (node (node (lf 6375596055) (lf 900805694897848348) (lf 6375596055) (lf 6375596055)) (node (lf 954875284611940484) (lf 1053954471044661324) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 1108016365720617126) (lf 972878684917268506) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 918833289358835764)))) (node (node (node (node (lf 1106053) (lf 900819990360948790) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 810742498980167724) (lf 1335331) (lf 1335331)) (node (lf 127007083520195) (lf 116556689178708) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407411962027) (lf 8781442900588476366880) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 42334217805837) (lf 112159515082828) (lf 42334217805837) (lf 42334217805837)) (node (lf 96768164659336) (lf 8412670159695316156468) (lf 96768164659336) (lf 96768164659336)) (node (lf 6376005711) (lf 828750301493461000) (lf 6376005711) (lf 6376005711)) (node (lf 16577773750) (lf 972878685991010346) (lf 16577773750) (lf 16577773750))) (node (node (lf 7674638256168252833928) (lf 85769960259608) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62125695672337) (lf 981884781841825846) (lf 62125695672337) (lf 62125695672337)) (node (lf 47834326425623) (lf 7453205258689818394636) (lf 47834326425623) (lf 47834326425623)) (lf 3195179)) (node (node (lf 85232590831888008332066826) (lf 125351037157400) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362559519) (lf 125352379449408) (lf 4362559519) (lf 4362559519)) (node (lf 6778806339) (lf 6493974572352735019030) (lf 6778806339) (lf 6778806339)) (lf 116557292929048))) (node (node (node (lf 1089541) (lf 954865384912748602) (lf 1089541) (lf 1089541)) (node (lf 29140078338053) (lf 8043681230626878980140) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933703852041) (lf 8456699990) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324327) (lf 909815092638990368) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7527046280383705464964) (lf 9329049686) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102816082649251) (lf 1026919679140855860) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972615) (lf 891813890416492552) (lf 14966972615) (lf 14966972615)) (node (lf 3178761) (lf 891809490222497840) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 98963563118616) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 102260353269818) (lf 12148170899) (lf 12148170899)) (node (lf 66526426865689) (lf 7969885229540465754124) (lf 66526426865689) (lf 66526426865689)) (lf 3211591)) (node (node (lf 8043618172539877081226) (lf 8053981208) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5570650179) (lf 1035937872303800392) (lf 5570650179) (lf 5570650179)) (node (lf 57181383442468) (lf 972878684648833046) (lf 57181383442468) (lf 57181383442468)) (lf 837755301926486044))) (node (node (node (lf 1351813) (lf 116557292929088) (lf 1351813) (lf 1351813)) (node (lf 15369281669) (lf 1035922480349102124) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 125352782266468) (lf 1663051) (lf 1663051)) (node (lf 62129856716849) (lf 7969885242734605287460) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695889) (lf 125353386180708) (lf 1695889) (lf 1695889)) (node (lf 26391299260428) (lf 837769593765707830) (lf 26391299260428) (lf 26391299260428)) (node (lf 14027448525) (lf 7969930263337716285448) (lf 14027448525) (lf 14027448525)) (node (lf 3293455) (lf 999910180299456586) (lf 3293455) (lf 3293455))) (node (node (lf 117110136283269) (lf 1026922976333217816) (lf 117110136283269) (lf 117110136283269)) (node (lf 101167217918100) (lf 102262098280506) (lf 101167217918100) (lf 101167217918100)) (node (lf 122610245001371) (lf 828750302298767380) (lf 122610245001371) (lf 122610245001371)) (lf 3227993)) (node (node (lf 87971467575436) (lf 8412535038512355262492) (lf 87971467575436) (lf 87971467575436)) (node (lf 15369674947) (lf 1053952271484534856) (lf 15369674947) (lf 15369674947)) (node (lf 4353927054535982596134) (lf 8781623039076013375510) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 1035922481624170540))) (node (node (node (lf 9740205143286557491204) (lf 9329115200) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15503581351) (lf 98961818386484) (lf 15503581351) (lf 15503581351)) (node (lf 8634004080183119200394) (lf 7305577260705321746440) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1859795) (lf 1071957877524906022) (lf 1859795) (lf 1859795))) (node (node (lf 2214731785) (lf 8053981195) (lf 2214731785) (lf 2214731785)) (node (lf 385067) (lf 900819989488533558) (lf 385067) (lf 385067)) (node (lf 14698569875) (lf 7453151215494289850380) (lf 14698569875) (lf 14698569875)) (node (lf 3293467) (lf 972886378143219782) (lf 3293467) (lf 3293467))) (node (node (lf 100065692762246) (lf 1035937872303685656) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076626847213796245654) (lf 109959216431168) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967070879) (lf 7969885233938512265236) (lf 14967070879) (lf 14967070879)) (lf 3342703)) (node (node (lf 14966595743) (lf 918820093944234012) (lf 14966595743) (lf 14966595743)) (node (lf 1026937276964864132) (lf 1035944469373567060) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 66528037642343) (lf 7969903251635556663322) (lf 66528037642343) (lf 66528037642343)) (lf 1026919680415924276))))) (node (node (node (node (node (lf 155653) (lf 98964099989511) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 1026906483659030556) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 981901275053113428) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500738633) (lf 828753601639006240) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 900799099506311300) (lf 109960491614280) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879637157) (lf 7822320306140008218676) (lf 11879637157) (lf 11879637157)) (node (lf 5369339978) (lf 666607518621007880) (lf 5369339978) (lf 5369339978)) (node (lf 8523817079) (lf 7674755353052736733222) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436219409) (lf 8456699911) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 8043735279319965663286) (lf 11879702699) (lf 11879702699)) (node (lf 48384216547348) (lf 8781316788803793485836) (lf 48384216547348) (lf 48384216547348)) (node (lf 3277089) (lf 7969930299621600002122) (lf 3277089) (lf 3277089))) (node (node (lf 48929945346069) (lf 112155958018072) (lf 48929945346069) (lf 48929945346069)) (node (lf 1531963) (lf 116555749425216) (lf 1531963) (lf 1531963)) (node (lf 1827025) (lf 7969903248337021779988) (lf 1827025) (lf 1827025)) (lf 9060401163))) (node (node (node (lf 1138823) (lf 1035927978913873974) (lf 1138823) (lf 1138823)) (node (lf 6644097059) (lf 8412535047308448284716) (lf 6644097059) (lf 6644097059)) (node (lf 1035937878814244998) (lf 1035953265466703958) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 129207784521898) (lf 999900283084193824) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 81000834017453136196747268) (lf 1035944469373550603) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 58826892337187) (lf 1026919677798563892) (lf 58826892337187) (lf 58826892337187)) (node (lf 6375989319) (lf 720650714149552136) (lf 6375989319) (lf 6375989319)) (node (lf 8523735135) (lf 8191264189316566958122) (lf 8523735135) (lf 8523735135))) (node (node (lf 5570256915) (lf 94565516541976) (lf 5570256915) (lf 5570256915)) (node (lf 11879702701) (lf 1026920778652483638) (lf 11879702701) (lf 11879702701)) (node (lf 4353854988144777773078) (lf 828753600296828940) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3211569)) (node (node (lf 102814874558611) (lf 8456421400) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523358239) (lf 8053981248) (lf 8523358239) (lf 8523358239)) (node (lf 15369789635) (lf 720658410730946582) (lf 15369789635) (lf 15369789635)) (lf 125353386082328))) (node (node (node (lf 2483134469) (lf 1053944576715079738) (lf 2483134469) (lf 2483134469)) (node (lf 11611185315) (lf 918828887755554860) (lf 11611185315) (lf 11611185315)) (node (lf 14027399367) (lf 1053962167626055770) (lf 14027399367) (lf 14027399367)) (node (lf 110621361578709332299202606) (lf 1071944679627227168) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 647185) (lf 8456421387) (lf 647185) (lf 647185)) (node (lf 8633859947400709554314) (lf 1053941276905127988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523156041) (lf 101164197412872) (lf 44535523156041) (lf 44535523156041)) (node (lf 3326217) (lf 972874283515314224) (lf 3326217) (lf 3326217))) (node (node (lf 46732801155093) (lf 900819985864507416) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824083) (lf 8486403096093294919738) (lf 12550824083) (lf 12550824083)) (node (lf 14564360392) (lf 1071933684510949388) (lf 14564360392) (lf 14564360392)) (lf 3162443)) (node (node (lf 18143888187405) (lf 7822230220953321111580) (lf 18143888187405) (lf 18143888187405)) (node (lf 1859779) (lf 981894677983346760) (lf 1859779) (lf 1859779)) (node (lf 1892455) (lf 7969885235038023893014) (lf 1892455) (lf 1892455)) (lf 1035913683047514123))) (node (node (node (lf 581639) (lf 125353386082368) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 7379517383576880857140) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291179273090748661770) (lf 128650914431082) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129386946608) (lf 828755801064947750) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 1433735) (lf 1053968765970890854) (lf 1433735) (lf 1433735)) (node (lf 96768634470564) (lf 981884780365217846) (lf 96768634470564) (lf 96768634470564)) (node (lf 14027399313) (lf 999873891047030792) (lf 14027399313) (lf 14027399313)) (node (lf 3326229) (lf 999917876880851032) (lf 3326229) (lf 3326229))) (node (node (lf 7822230220957683957892) (lf 116553870213144) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691405351) (lf 1026922978078392378) (lf 3691405351) (lf 3691405351)) (node (lf 120410617757850) (lf 7453223277486374420500) (lf 120410617757850) (lf 120410617757850)) (lf 3244383)) (node (node (lf 2214846487) (lf 837755300651417628) (lf 2214846487) (lf 2214846487)) (node (lf 14295834757) (lf 109959619477576) (lf 14295834757) (lf 14295834757)) (node (lf 135805726941351) (lf 7453205266386399789082) (lf 135805726941351) (lf 135805726941351)) (lf 94567329103916)))) (node (node (node (node (lf 155659) (lf 98964502642699) (lf 155659) (lf 155659)) (node (lf 87045020344130017658339344) (lf 1026906485001322524) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 56630151012419) (lf 1026937271326900308) (lf 56630151012419) (lf 56630151012419)) (node (lf 1925227) (lf 7453250305681208459296) (lf 1925227) (lf 1925227))) (node (node (lf 614411) (lf 109960223391816) (lf 614411) (lf 614411)) (node (lf 11879637129) (lf 900818889574252596) (lf 11879637129) (lf 11879637129)) (node (lf 114912724082829) (lf 7305586267904576503816) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800679) (lf 8781559997477323096102) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 819740897712504856) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 954863184614424630) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530389) (lf 7969669056758351577100) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162407) (lf 8781623070961850581072) (lf 3162407) (lf 3162407))) (node (node (lf 18143619751945) (lf 981901273039798296) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550815914) (lf 7516897344) (lf 12550815914) (lf 12550815914)) (node (lf 14564335777) (lf 972858890352525332) (lf 14564335777) (lf 14564335777)) (lf 100064618266648))) (node (node (node (lf 1204363) (lf 100064887177270) (lf 1204363) (lf 1204363)) (node (lf 15235063971) (lf 837764092986343468) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 126451354222678) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826572574827) (lf 7969885240535582031904) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112710479126669) (lf 116557561659476) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267570048622602) (lf 98964502921268) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448523) (lf 828753600028393480) (lf 14027448523) (lf 14027448523)) (node (lf 3195139) (lf 909828291610361904) (lf 3195139) (lf 3195139))) (node (node (lf 14161191059) (lf 900818886352863256) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 1035927978309894198) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882133) (lf 7453277316283856453644) (lf 66526426882133) (lf 66526426882133)) (lf 3326257)) (node (node (lf 120407194820755) (lf 1035953265466703896) (lf 120407194820755) (lf 120407194820755)) (node (lf 11732417493144888000542) (lf 918844283200045128) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 15504007331) (lf 7453232285785140805654) (lf 15504007331) (lf 15504007331)) (lf 9060614168))) (node (node (node (lf 11074084997) (lf 102263910498362) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565667) (lf 954857687056285740) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614601) (lf 1035953266137808996) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407344877774) (lf 765702103586127908) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 647199) (lf 1035947770391609434) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 837769590544482358) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418129) (lf 8191246156226359771144) (lf 62127843418129) (lf 62127843418129)) (node (lf 3260685) (lf 936857586492899398) (lf 3260685) (lf 3260685))) (node (node (lf 83418980840616371454885892) (lf 1026920777309929496) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3557179412) (lf 918836586081779770) (lf 3557179412) (lf 3557179412)) (node (lf 52232909840411) (lf 7969669061156398088212) (lf 52232909840411) (lf 52232909840411)) (lf 3342667)) (node (node (lf 17594132365324) (lf 810733702887145500) (lf 17594132365324) (lf 17594132365324)) (node (lf 14161633475) (lf 1026930673720262728) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 7969903249436533407766) (lf 61029942616103) (lf 61029942616103)) (lf 85769960259595))) (node (node (node (lf 1630343) (lf 126453166161984) (lf 1630343) (lf 1630343)) (node (lf 10847144907794593103878) (lf 819754095744565300) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206509478091) (lf 7453115184498247565320) (lf 129206509478091) (lf 129206509478091)) (node (lf 811091) (lf 792724800862027814) (lf 811091) (lf 811091))) (node (node (lf 1695919) (lf 126451891093515) (lf 1695919) (lf 1695919)) (node (lf 96768634421388) (lf 100063611715638) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107603027) (lf 5903624713299868942348) (lf 6107603027) (lf 6107603027)) (node (lf 3277079) (lf 7674755370644922777670) (lf 3277079) (lf 3277079))) (node (node (lf 47832447000599) (lf 8053587992) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957911) (lf 1053944575440011322) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364451415) (lf 7453277320681902964756) (lf 69825364451415) (lf 69825364451415)) (lf 3228009)) (node (node (lf 253979) (lf 85769960554524) (lf 253979) (lf 253979)) (node (lf 15369609349) (lf 1026932873280389196) (lf 15369609349) (lf 15369609349)) (node (lf 1108016365720846502) (lf 7453250302382673575962) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 98960341893131)))) (node (node (node (node (lf 548883) (lf 100059853537291) (lf 548883) (lf 548883)) (node (lf 10805829789) (lf 85769960947740) (lf 10805829789) (lf 10805829789)) (node (lf 98531217785703672605851654) (lf 1035944470984310868) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 60480320978986) (lf 7674638256163890004000) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1663115) (lf 109960491941960) (lf 1663115) (lf 1663115)) (node (lf 12416491657) (lf 918833288083767348) (lf 12416491657) (lf 12416491657)) (node (lf 1695823) (lf 675614717875765256) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 7453277332776530870314) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879587985) (lf 1026906483658555416) (lf 11879587985) (lf 11879587985)) (node (lf 35737416622125) (lf 100063611895862) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232775721031) (lf 6272613637970259607564) (lf 52232775721031) (lf 52232775721031)) (node (lf 3309863) (lf 8781650096957661364312) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 116555749425176) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 119854284357696) (lf 102816283967642) (lf 102816283967642)) (node (lf 1859683) (lf 7453178242589612261398) (lf 1859683) (lf 1859683)) (lf 109960491499544))) (node (node (node (lf 1597587) (lf 100064014286859) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 94566053576748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 128651317035094) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856897071) (lf 7674755349754201849888) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 112711552966797) (lf 126452897726550) (lf 112711552966797) (lf 112711552966797)) (node (lf 102815948431523) (lf 981883683269722164) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 7453277314084833198088) (lf 13893198023) (lf 13893198023)) (node (lf 3293443) (lf 1071957878195994672) (lf 3293443) (lf 3293443))) (node (node (lf 12013756563) (lf 1026919677798285336) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 100064014827574) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882073) (lf 972878683977744396) (lf 66526426882073) (lf 66526426882073)) (lf 3309887)) (node (node (lf 8043492070650799079562) (lf 126451354222616) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362469408) (lf 954873080219074632) (lf 4362469408) (lf 4362469408)) (node (lf 1876069) (lf 792716004769005590) (lf 1876069) (lf 1876069)) (lf 9329115160))) (node (node (node (lf 1155205) (lf 109960223064128) (lf 1155205) (lf 1155205)) (node (lf 15369347237) (lf 981879284820557868) (lf 15369347237) (lf 15369347237)) (node (lf 14564270217) (lf 1053967665184194660) (lf 14564270217) (lf 14564270217)) (node (lf 131407076245678) (lf 972878685588357156) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187975) (lf 1035953267681312868) (lf 1187975) (lf 1187975)) (node (lf 26391299309604) (lf 8043618185729653817398) (lf 26391299309604) (lf 26391299309604)) (node (lf 12396716465226540187664) (lf 8191264170624869285896) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3211535) (lf 1071965575314260038) (lf 3211535) (lf 3211535))) (node (node (lf 99516339626117) (lf 102258876825624) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 954865383637680186) (lf 99517816152213) (lf 99517816152213)) (node (lf 423388398255423514) (lf 828747003763834900) (lf 423388398255423514) (lf 423388398255423514)) (lf 3260753)) (node (node (lf 88521223348365) (lf 7822239228152575868956) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369576643) (lf 1035937872975020104) (lf 15369576643) (lf 15369576643)) (node (lf 65428391780423) (lf 8191291199919214952470) (lf 65428391780423) (lf 65428391780423)) (lf 94567328645164))) (node (node (node (lf 9739988966106397196292) (lf 9329049664) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282290339) (lf 837768494790950964) (lf 12282290339) (lf 12282290339)) (node (lf 129207314800843) (lf 5903624711100845686792) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023651) (lf 972878685722574886) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 128651921129578) (lf 2214731789) (lf 2214731789)) (node (lf 401455) (lf 8486403093894271664182) (lf 401455) (lf 401455)) (node (lf 14295916739) (lf 6493920523659648335884) (lf 14295916739) (lf 14295916739)) (node (lf 3195163) (lf 8191291226307494019142) (lf 3195163) (lf 3195163))) (node (node (lf 84023517546408279781031942) (lf 109956934729752) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 828762948696850582) (lf 954873077803057216) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12913288357382577569822) (lf 999900282278887444) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3260783)) (node (node (lf 778271) (lf 900805695434719260) (lf 778271) (lf 778271)) (node (lf 1026932878649868420) (lf 112158240014412) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 62129454243941) (lf 101165405372442) (lf 62129454243941) (lf 62129454243941)) (lf 954862086377865268)))) (node (node (node (node (lf 1138821) (lf 100064618528822) (lf 1138821) (lf 1138821)) (node (lf 2617548835) (lf 6863008545114027376684) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 116556689244244) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407411765419) (lf 891813892027105312) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 80999653353768227677749252) (lf 116557292945492) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101166211170440) (lf 8486457135990288580660) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449747535) (lf 7305631303900850290696) (lf 7449747535) (lf 7449747535)) (node (lf 66528373178456) (lf 101166479114282) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1204243) (lf 900814488306286616) (lf 1204243) (lf 1204243)) (node (lf 62126769446929) (lf 981884782378696758) (lf 62126769446929) (lf 62126769446929)) (node (lf 65427317907527) (lf 7969714092754625363980) (lf 65427317907527) (lf 65427317907527)) (lf 3244331)) (node (node (lf 85232590957989897477251082) (lf 126450683002904) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8523358267) (lf 125352782102592) (lf 8523358267) (lf 8523358267)) (node (lf 7181492323) (lf 828750302432985110) (lf 7181492323) (lf 7181492323)) (lf 116557561364504))) (node (node (node (lf 872488965) (lf 981886982677020730) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 8486403088396713525292) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874249) (lf 1026940569324912730) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076833839) (lf 8781559994178788212768) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7527046286980775231620) (lf 8053768199) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129204361715875) (lf 1026919679543509044) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040714439) (lf 909828288926007304) (lf 16040714439) (lf 16040714439)) (node (lf 3211529) (lf 7674755358550294872112) (lf 3211529) (lf 3211529))) (node (node (lf 29138736029715) (lf 98964099989528) (lf 29138736029715) (lf 29138736029715)) (node (lf 12550856883) (lf 1026922976333267002) (lf 12550856883) (lf 12550856883)) (node (lf 66526426767385) (lf 8191246158425383026700) (lf 66526426767385) (lf 66526426767385)) (lf 3227975)) (node (node (lf 1286173) (lf 8456634392) (lf 1286173) (lf 1286173)) (node (lf 441397848425676867) (lf 1053952271081717832) (lf 441397848425676867) (lf 441397848425676867)) (node (lf 6778798116) (lf 999900282413105174) (lf 6778798116) (lf 6778798116)) (lf 85771235622940))) (node (node (node (lf 1105927) (lf 116557561364544) (lf 1105927) (lf 1105927)) (node (lf 99517413499013) (lf 1053936878858616876) (lf 99517413499013) (lf 99517413499013)) (node (lf 43435877294147) (lf 1053968764695822438) (lf 43435877294147) (lf 43435877294147)) (node (lf 62129454063665) (lf 8191246171619522560036) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302667) (lf 125353654616164) (lf 1302667) (lf 1302667)) (node (lf 97318390292645) (lf 837769594302578742) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448521) (lf 8191291192222633558024) (lf 14027448521) (lf 14027448521)) (node (lf 3326223) (lf 111063023288394) (lf 3326223) (lf 3326223))) (node (node (lf 810733704834072708) (lf 1053944574500093976) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 828761849185206420) (lf 102262635151418) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 120410684874907) (lf 7453205263087864905748) (lf 120410684874907) (lf 120410684874907)) (lf 3277145)) (node (node (lf 86321998758028) (lf 819740901605031964) (lf 86321998758028) (lf 86321998758028)) (node (lf 14295867593) (lf 1053952272021405768) (lf 14295867593) (lf 14295867593)) (node (lf 131407143526599) (lf 1071939182069088278) (lf 131407143526599) (lf 131407143526599)) (lf 1053936880133685292))) (node (node (node (lf 9740205143287027277830) (lf 9060728896) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15503646887) (lf 981883680853590068) (lf 15503646887) (lf 15503646887)) (node (lf 8634058123378647646346) (lf 7453151213295266594824) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1859763) (lf 7453376409769309945894) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 9329115248) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 7822338321638029361206) (lf 7449468971) (lf 7449468971)) (node (lf 981901281160872082) (lf 7674512144379207122956) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326235) (lf 8781623065464292442182) (lf 3326235) (lf 3326235))) (node (node (lf 100066162565254) (lf 1053952271081603096) (lf 100066162565254) (lf 100066162565254)) (node (lf 1107986675685179542) (lf 109959619084352) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122610177917086) (lf 8191246162823429537812) (lf 122610177917086) (lf 122610177917086)) (lf 3252619)) (node (node (lf 10671579287) (lf 8043735265026314502172) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 1053958868151484500) (lf 1630279) (lf 1630279)) (node (lf 62129454243913) (lf 8191264180520473935898) (lf 62129454243913) (lf 62129454243913)) (lf 1035926877187244043))))) (node (node (node (node (node (lf 286725) (lf 98965107179572) (lf 286725) (lf 286725)) (node (lf 35736342732825) (lf 85769960734748) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630151028807) (lf 981901275455766612) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642313) (lf 7453232291282698944544) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 106507) (lf 981894679258415176) (lf 106507) (lf 106507)) (node (lf 12416508069) (lf 900818887292551220) (lf 12416508069) (lf 12416508069)) (node (lf 5167988748) (lf 8781316786604770230280) (lf 5167988748) (lf 5167988748)) (node (lf 8121147495) (lf 7969903258232626429990) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 9060728952) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 8412670160794827784246) (lf 11879702695) (lf 11879702695)) (node (lf 5704925204) (lf 5903633720499123699724) (lf 5704925204) (lf 5704925204)) (node (lf 3326241) (lf 8191291228506517274698) (lf 3326241) (lf 3326241))) (node (node (lf 18143619768329) (lf 1026932871938015256) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959775259) (lf 116556286296128) (lf 3959775259) (lf 3959775259)) (node (lf 14966988961) (lf 8191264177221939052564) (lf 14966988961) (lf 14966988961)) (lf 85771235328024))) (node (node (node (lf 1204359) (lf 1035927976698888203) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 819749697698054188) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177416278150) (lf 125351842578518) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1071985919098699946) (lf 101165808025632) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 95117487743109) (lf 116557293158484) (lf 95117487743109) (lf 95117487743109)) (node (lf 58827831877675) (lf 1053941275965440052) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 7453223270889304653832) (lf 7449731143) (lf 7449731143)) (node (lf 69826908110942) (lf 909820590197129258) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 10134659219) (lf 94566053412888) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 1026920779055136822) (lf 11879686289) (lf 11879686289)) (node (lf 4353854987594686316566) (lf 7453232280287582666764) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 3244337)) (node (node (lf 120407060603027) (lf 119854284357656) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959873583) (lf 8456634432) (lf 3959873583) (lf 3959873583)) (node (lf 15369789603) (lf 7453223278585886048278) (lf 15369789603) (lf 15369789603)) (lf 125353654517784))) (node (node (node (lf 2483200005) (lf 102263910432826) (lf 2483200005) (lf 2483200005)) (node (lf 12148056227) (lf 918828890037256236) (lf 12148056227) (lf 12148056227)) (node (lf 14564270279) (lf 119854821408858) (lf 14564270279) (lf 14564270279)) (node (lf 110621361574202983892762670) (lf 828753601907441700) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 385035) (lf 9329164374) (lf 385035) (lf 385035)) (node (lf 8633913990596238000266) (lf 98964100481076) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843434573) (lf 1071957875511640072) (lf 62127843434573) (lf 62127843434573)) (node (lf 3178765) (lf 8781623053369664536624) (lf 3178765) (lf 3178765))) (node (node (lf 46732801187861) (lf 954863182198259736) (lf 46732801187861) (lf 46732801187861)) (node (lf 6863008549520194945170) (lf 900822187572265018) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794139) (lf 828744804740546580) (lf 1794139) (lf 1794139)) (lf 3195211)) (node (node (lf 17594132414484) (lf 8043591149838238384156) (lf 17594132414484) (lf 17594132414484)) (node (lf 13624729795) (lf 981894678385999944) (lf 13624729795) (lf 13624729795)) (node (lf 57731273482311) (lf 8191246163922941165590) (lf 57731273482311) (lf 57731273482311)) (lf 1035913685531148316))) (node (node (node (lf 1122439) (lf 125351036977163) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 7822239241346715402292) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 128651317149802) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 7453250308979743342630) (lf 974947) (lf 974947))) (node (node (lf 1695879) (lf 126452897808486) (lf 1695879) (lf 1695879)) (node (lf 792728653582860428) (lf 1026920777310011446) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 941365585509941392) (lf 1071931485487693832) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3162391) (lf 118759604682840) (lf 3162391) (lf 3162391))) (node (node (lf 954862087519248516) (lf 5771886616) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 30239992635415) (lf 1035930176393625658) (lf 30239992635415) (lf 30239992635415)) (node (lf 999919527894007962) (lf 828753600833699860) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277151)) (node (node (lf 270367) (lf 837755301054070812) (lf 270367) (lf 270367)) (node (lf 15369576581) (lf 954875279242330188) (lf 15369576581) (lf 15369576581)) (node (lf 131407143297191) (lf 7453223280784909303834) (lf 131407143297191) (lf 131407143297191)) (lf 94566456066059)))) (node (node (node (node (lf 286731) (lf 837769595309211702) (lf 286731) (lf 286731)) (node (lf 10625473221738958618640) (lf 1026906485403975708) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 56630687883331) (lf 1026937271729553492) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076604459) (lf 8191120068630932701216) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155211) (lf 109960491827272) (lf 1155211) (lf 1155211)) (node (lf 12416508041) (lf 900818889976905780) (lf 12416508041) (lf 12416508041)) (node (lf 13758980237) (lf 7453160220494521352200) (lf 13758980237) (lf 13758980237)) (node (lf 8523800663) (lf 8191291208715307974694) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805715081) (lf 900805692213133336) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 954863185017077814) (lf 16040452263) (lf 16040452263)) (node (lf 14295916693) (lf 6272586616372495335436) (lf 14295916693) (lf 14295916693)) (node (lf 3211559) (lf 999913473465630800) (lf 3211559) (lf 3211559))) (node (node (lf 48930482233365) (lf 1026937269984591896) (lf 48930482233365) (lf 48930482233365)) (node (lf 12550815898) (lf 8053768256) (lf 12550815898) (lf 12550815898)) (node (lf 1777825) (lf 999880488116797460) (lf 1777825) (lf 1777825)) (lf 102263909990424))) (node (node (node (lf 1335435) (lf 100064618807350) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 837764096744439852) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 126451891093590) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856929871) (lf 8191246169420499304480) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 95118293049477) (lf 116557293273172) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884532267569981440010) (lf 8412697181293080428596) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448519) (lf 7453232278088559411208) (lf 14027448519) (lf 14027448519)) (node (lf 3227907) (lf 936849889374634032) (lf 3227907) (lf 3227907))) (node (node (lf 10403111059) (lf 954862082686615576) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 1053942376416755766) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603545) (lf 792710507210866700) (lf 48934106603545) (lf 48934106603545)) (lf 3211583)) (node (node (lf 120409073901723) (lf 125351842578456) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732696719620588290078) (lf 954873077937373256) (lf 11732696719620588290078) (lf 11732696719620588290078)) (node (lf 15772442819) (lf 7453250300183650320406) (lf 15772442819) (lf 15772442819)) (lf 9329049624))) (node (node (node (lf 1122437) (lf 102263642112058) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 954857687458938924) (lf 125906229436579) (lf 125906229436579)) (node (lf 119310502125705) (lf 1035953266674679908) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407344877742) (lf 7453277329477995986980) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 647215) (lf 119856096477274) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 7379535399074901999670) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396576851988690042896) (lf 891787499989942280) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3293453) (lf 972886383511928902) (lf 3293453) (lf 3293453))) (node (node (lf 99516339626131) (lf 100063074762776) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557064724) (lf 918836586618650682) (lf 3557064724) (lf 3557064724)) (node (lf 51683154083914) (lf 675621314945531924) (lf 51683154083914) (lf 51683154083914)) (lf 3178833)) (node (node (lf 88521223397525) (lf 6863008536317934354460) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235375299) (lf 1026930674257133640) (lf 15235375299) (lf 15235375299)) (node (lf 65427989127239) (lf 8191264178321450680342) (lf 65427989127239) (lf 65427989127239)) (lf 85771236081692))) (node (node (node (lf 1122313) (lf 128652189450304) (lf 1122313) (lf 1122313)) (node (lf 10847144912192639614982) (lf 819754096281436212) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410282221763) (lf 7969624018563054534664) (lf 120410282221763) (lf 120410282221763)) (node (lf 811059) (lf 891813892429758502) (lf 811059) (lf 811059))) (node (node (lf 7600842271574581133446) (lf 126452897923174) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 7527172402059630149686) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 6051198665889813790732) (lf 6107619411) (lf 6107619411)) (node (lf 3293463) (lf 8191264204709729747014) (lf 3293463) (lf 3293463))) (node (node (lf 84022336846697872777953286) (lf 8456241176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107859607) (lf 102262635364410) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451407) (lf 891813891221798932) (lf 69825364451407) (lf 69825364451407)) (lf 3309929)) (node (node (lf 6375596059) (lf 85770363207708) (lf 6375596059) (lf 6375596059)) (node (lf 15369674885) (lf 1026932873683042380) (lf 15369674885) (lf 15369674885)) (node (lf 1071983720075411622) (lf 7453277323980437848090) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 98965375156276)))) (node (node (node (node (lf 548899) (lf 100064886784054) (lf 548899) (lf 548899)) (node (lf 10805813393) (lf 85770363666460) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768226848774) (lf 1053958869091172436) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 60480320782378) (lf 7969786161343779700768) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1155085) (lf 1026932874555457612) (lf 1155085) (lf 1155085)) (node (lf 12416589961) (lf 954862082821095476) (lf 12416589961) (lf 12416589961)) (node (lf 5436465227) (lf 7305604282303086018568) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 792726999885283370) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027071633) (lf 1035913683047514136) (lf 14027071633) (lf 14027071633)) (node (lf 62126769446959) (lf 100064014549046) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232775720983) (lf 828750301761896460) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326247) (lf 1071975465952804952) (lf 3326247) (lf 3326247))) (node (node (lf 50031738724379) (lf 116556286296088) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362559543) (lf 119854821228608) (lf 4362559543) (lf 4362559543)) (node (lf 6913040483) (lf 6125039690877872898070) (lf 6913040483) (lf 6913040483)) (lf 112159246352408))) (node (node (node (lf 1597603) (lf 100064887291958) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 94566456229932) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 8053981270) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574799) (lf 7969903254934091546656) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6346382602072256233604) (lf 126450683002891) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129204227498147) (lf 8486529193584326639668) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972619) (lf 7969786148149640167432) (lf 14966972619) (lf 14966972619)) (node (lf 3318163) (lf 7453376415266868084784) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 1035926877187244056) (lf 14161240211) (lf 14161240211)) (node (lf 12550840499) (lf 900822184887844922) (lf 12550840499) (lf 12550840499)) (node (lf 66526426865737) (lf 101164465848332) (lf 66526426865737) (lf 66526426865737)) (lf 3350935)) (node (node (lf 8043618172539944263818) (lf 126451891093528) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1597507) (lf 954873080621727816) (lf 1597507) (lf 1597507)) (node (lf 57731139264549) (lf 909828289865531414) (lf 57731139264549) (lf 57731139264549)) (lf 9060728856))) (node (node (node (lf 11074183301) (lf 109955995140107) (lf 11074183301) (lf 11074183301)) (node (lf 12148056197) (lf 981879285223211052) (lf 12148056197) (lf 12148056197)) (node (lf 119311039013001) (lf 125352379547748) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129856913489) (lf 101166076461092) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302673) (lf 1035953267949748324) (lf 1302673) (lf 1302673)) (node (lf 26391299309580) (lf 8412553067204515938358) (lf 26391299309580) (lf 26391299309580)) (node (lf 12396716465226405969936) (lf 909801898499457032) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3244303) (lf 936859785516154954) (lf 3244303) (lf 3244303))) (node (node (lf 117108525670533) (lf 954865381221548056) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973625493) (lf 954865384040333370) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245066955) (lf 7453178241490100633620) (lf 122610245066955) (lf 122610245066955)) (lf 3342673)) (node (node (lf 720662262378037388) (lf 819740899860201500) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14295867587) (lf 1035937873511891016) (lf 14295867587) (lf 14295867587)) (node (lf 61029808136231) (lf 936831192845123606) (lf 61029808136231) (lf 61029808136231)) (lf 954857688331354156))) (node (node (node (lf 79791760533807327459983364) (lf 9060679744) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503515811) (lf 900818886352961588) (lf 15503515811) (lf 15503515811)) (node (lf 129207314768067) (lf 6124985639985762959368) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023635) (lf 999900283486847014) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 128650914381835) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 900819988549009462) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 828743704692031500) (lf 14295916691) (lf 14295916691)) (node (lf 3244315) (lf 936857581124190278) (lf 3244315) (lf 3244315))) (node (node (lf 819742003734659206) (lf 981894675969933336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1107986675685277862) (lf 109956934729792) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12913288357382309134366) (lf 7453376399873705295892) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3285391)) (node (node (lf 10805829787) (lf 900805695837372444) (lf 10805829787) (lf 10805829787)) (node (lf 1026937276696379524) (lf 112158642733132) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 66527500755045) (lf 7453376403172240179226) (lf 66527500755045) (lf 66527500755045)) (lf 98965106901044)))) (node (node (node (node (lf 1204357) (lf 1026920777309929479) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 819749694476828716) (lf 2885984291) (lf 2885984291)) (node (lf 127007486173379) (lf 119854284357718) (lf 127007486173379) (lf 127007486173379)) (node (lf 130857656139978) (lf 909828290536620064) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 81000833945388945089052676) (lf 116557561380948) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101166882275464) (lf 954862084565925940) (lf 101166882275464) (lf 101166882275464)) (node (lf 5302214727) (lf 7453205256490795139080) (lf 5302214727) (lf 5302214727)) (node (lf 8121139304) (lf 7453376411968333201450) (lf 8121139304) (lf 8121139304))) (node (node (lf 1543675923) (lf 918828887084204056) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 981884782781349942) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641372183) (lf 8191075021639542636556) (lf 52232641372183) (lf 52232641372183)) (lf 3260715)) (node (node (lf 85232590957989897410068490) (lf 128649974693912) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362526767) (lf 126451891093568) (lf 4362526767) (lf 4362526767)) (node (lf 6913024067) (lf 7453205264187376533526) (lf 6913024067) (lf 6913024067)) (lf 9060401176))) (node (node (node (lf 1409359877) (lf 1026922978950807610) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275589) (lf 900814490990870572) (lf 55528894275589) (lf 55528894275589)) (node (lf 57730333745161) (lf 1026940569861783642) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438324303) (lf 7969930276531855818784) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 139275) (lf 9060679766) (lf 139275) (lf 139275)) (node (lf 129205167055019) (lf 1035926877858742324) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040845519) (lf 936849886690279432) (lf 16040845519) (lf 16040845519)) (node (lf 3227913) (lf 8191264192615101841456) (lf 3227913) (lf 3227913))) (node (node (lf 29139004465171) (lf 98964502642712) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388643) (lf 1035930175722225722) (lf 12282388643) (lf 12282388643)) (node (lf 12691760790363645214744) (lf 891789699013197836) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3260743)) (node (node (lf 18143888236565) (lf 8456699928) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630403) (lf 109958679674952) (lf 1630403) (lf 1630403)) (node (lf 6980149284) (lf 101165136936982) (lf 6980149284) (lf 6980149284)) (lf 900805696709787676))) (node (node (node (lf 73735) (lf 9060401216) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 94566053969964) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 126451891175526) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129789796432) (lf 891802893152731172) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 1433739) (lf 125353386246244) (lf 1433739) (lf 1433739)) (node (lf 97318390292621) (lf 900819985864589366) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432137) (lf 936823496263729160) (lf 14027432137) (lf 14027432137)) (node (lf 3178773) (lf 972891881070067792) (lf 3178773) (lf 3178773))) (node (node (lf 954848892909928580) (lf 102262098051096) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 99517749035156) (lf 102263037804602) (lf 99517749035156) (lf 99517749035156)) (node (lf 122060489244874) (lf 7674566191972782178324) (lf 122060489244874) (lf 122060489244874)) (lf 3342681)) (node (node (lf 87971467526284) (lf 819740902141902876) (lf 87971467526284) (lf 87971467526284)) (node (lf 15369609417) (lf 1053952272424058952) (lf 15369609417) (lf 15369609417)) (node (lf 131407143526567) (lf 6125039693076896153626) (lf 131407143526567) (lf 131407143526567)) (lf 94567329038380))) (node (node (node (lf 9731907717) (lf 9329164352) (lf 9731907717) (lf 9731907717)) (node (lf 127005875298467) (lf 1026919677798383668) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478159274122) (lf 7674512142180183867400) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1728691) (lf 7674737338654227218470) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 9060728944) (lf 5435957257) (lf 5435957257)) (node (lf 385063) (lf 8412634131997808754742) (lf 385063) (lf 385063)) (node (lf 1744981) (lf 7969660049559096819724) (lf 1744981) (lf 1744981)) (node (lf 3178785) (lf 999907975907491910) (lf 3178785) (lf 3178785))) (node (node (lf 819742003734659206) (lf 109958679560216) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1107986125593821334) (lf 112158239719488) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14967054545) (lf 891794097059708948) (lf 14967054545) (lf 14967054545)) (lf 3187075)) (node (node (lf 14966579355) (lf 8412670146501176623132) (lf 14966579355) (lf 14966579355)) (node (lf 43435608825923) (lf 116555749441620) (lf 43435608825923) (lf 43435608825923)) (node (lf 66527500755017) (lf 909811794104107034) (lf 66527500755017) (lf 66527500755017)) (lf 1035926879670681652))))))
set_option maxRecDepth 524288 in
private def p38001 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27285fc11f030205ba85ec03507f142ee04881ff213d42e60948038a16f174c7ce50b583f203ba859c03707f1402e80582ae9e7f013c79f50b18d2219ca857cb41174e0eac5754f9581a2196c7ca50ad85a603dc7cc50ab820e01240338211037a02e426f8084a153018c13650a7820a126c06846d98db20342821c0632085429603183691f91428e08c84af01dd42862778f38a13f04644f1c4b101dd273e4e783a113c5427610e826aa1370ecc106509986d23e6a84bc08b1ff542560c18074a1271ce435d5091837a0862847c2cb063d40a68148212a0c70ee4831508d800e01d27e4cfc901a1422e17c8f9aa1131cec3a3c7810e8d421e049830501dd421608580ee9f97017c06886d30efe1aec03c80071f391cf60688fcb02e11b5e06886d30dae1dfc3be86bb0e7a01dc0048412a103034436986d70efe1df435d873d2102104a23fc09508fd420e035830701dd41f60f6808920f94206004807893d30ecc4f4507f86d23ea283ec12320f70da47fd5079855e004c0cc50778d2e19ca83ac03d014141ce7ff871ca0e303f424f905ca0db125c02f83b920d941be02f906d88621052835c0fd094a174c82e4fa39f46034236ec6dd01a141a635283b0a0cf0344369877f0d7601e2832c05f030e05c2831c60f08cd414606b80dd20a141861cb820ca0bf3ffc3a9505d886e1ac602f86b0a0b70b3418f50598a3e3fea82bc6d301a13e567ca83229f3b3e741365045a08a03427aec0571eb9413602f904ca0ab0e1c1d650539ffe1c9a828c4910171413e07d807d80be01f2826c04100e9412e0c380fb05e63ea2824c05f1f7d411e1d983229f53017c7ea87690e2a09ac00980071f513f5602f86c30dde3f527e4cfc904e1411636c87338eee1cca7d8c0d11f62084a821c12303d6022c1c38369033240b47e686f69f6700640688fb30d5941063b48720a07f049c81d503d8612194a81dc069040205e281cc1ed011240e23a1c7370e8540e61d681990e6a40de3b486faa06b1b540684fb5870e03447da81989e93034426a8f490da540ce800820ca063017c079809d00ee40be7ff86caa05b048c0b742a9870e0aa2815c08b055140a67e68702a04f1ddc38f50258eae1cdc3685023813a408639087690d9d407e047810b05c63fca35bc6b70ead4076276901b8a76141280ccfcd0e39405e36d80d09ee30cbc1a647198e323dc418f501584423fbe7f78f9a9f8704247e14f8f9f1e2952809c4b301dd40460838fc49f23035c06e8f90a01f0cbc1a5500d8556402e0688fb30e3540263bf8718a00f061c03a500581a23f247cd50038efa1c42800c7031fff1df435f4ff580c63fd27fec18704193fee03080d11f9605d27fcc71b1fa20c827fbc04b1ed93fd601f80748d931e043644f979f2e0c827f9c053016d3fc6045806304423f7c7f7c2ab1fdb1c3c7f5c7810e353f267e487109fd3018c7ef4fc5811e012405b46b98092012c0ee46b781a21ae436e46ab8e1a1c5435586b70d761d047e24fe78dae0342358c0d10da61b5c35586b10d761cf47e2cfc500f13f9606884150dae3f8e3be873c9fc31c543b487409fbf08841364fdd83aa08627edc3b90a3e10627ecc0ef005a05e27ebc1231f8d3f5603a800502dd3f4e04e831f0d923f463c087249f9f025425680ee9f8f3f1c0684fcd8efa1baa7e5c6eb1f931df436b4fc78db23d9c0b7472b8d6e1caa7e2c00908293f0e04781d51f213f063bf86e69f7f01d47c9c0d11f261aea7dec7770df13e967d2870c9f7707ac0b74fb98efe1c327dbc7810de91ce63bf87389f6b1bd47d9c7810da93e8e7d186da9f633e4c37f41b7812206da7d7c0d10da61aac37f820e9f5b049c0bb4fab8dda1ddc3894fa982de01d47d3c6e71f4b1dfc35d46e18f021b827afc0951ebd3e8e1358fa18d6e1c527cfc5990c253e7638a80d10d6e1b6a7cdc22104d53e6618f8f9781a23e563918f938efe1b4a7c8c051016d3e3e2b68a50923b248c298891c837702440dd4f8d8a62294a7c5c6850d3d3e26303869c9f0f065c0e34f85866a0d6a7c1c22d00713e0627785509eff0e3c1c88343058916ce01980350b653df6056821703b53dee0b685249ef30c2c1624f7789d6140a7bac01f006a0fca7a2c3c71e893dce04a84b5078e11fa71fcf731c5a10bc71f4f73887210cc7154cdb9ee6336c2178cca9ee73dbc66f843319913dc63bf87229edf10e42168cce884301b42104f6d80ce043c0424f6b801200140008499085a146420981711ed31cfc7b3c7770dd93d9619b83589ec703840738038845b08ac11686809ec301b425a84209ebf12dc23f4f5d86ae05727adc067022e115c0424f59821e3d5e0fc82189eab04b427e4f53892e134a7a8c10f00ce11540424f4f86ae059a3b0c77f0ec13d36093815e9e97133c39c8f498efe1d3a7a3c3090ca93d1604a84b508f13d0e0fd82189e7b02541e08f3c9e8312bc0368445077e108a79fc0670226114c0424f3d891612b423c4f3b895e1134210424f84c6093c01c4f3988be153a79bc22f05853cd622f86169e6702c410b805903bd15562b7855509461a9a798c45f0aa53cbe2f38f1c89bb137427280ee9e5b1a24795c5350d413ca609b81b49e4f1a2c3504f2589ea13dc01c4f238d423c86335834a9e3f0c643324f1d845e0c2c1414f1b89de153a78cc31905a9) (ReplayFast.packedGroup 6 0xda436d870d9c960a5474c46db81ee018c033821d05a6011413587150e1a1da43bf86db0d6a1b3c377872301a20064050817506420edc20584c71d3e3cec7504fef85ea022c1108fef1b2a342c1c382af0e3a1c6c3be87810e161c443928db7059e03dc1108063052a369c0228fdf0642090c2fa8dd09fdf0da4110808b00c60bd484c8d13059e3fba84cc3691f370884045806305ea0e1c8674f5b85ea399c6f58dad1a4e022c0f6838700c2048c07b82cf055a1c6c39087810ed21b5437d80d1033206f40e081c31c0e35a40878ff7043207ec74490a7094a3a142268e7c8ddb0bd4033810700923a2c0318f9b1bda36bc04481ed06d21bb40428f5b1c1a04040c48e991d460a5422b844f1d4e392c7508e9f043a126485b4f5b80ce041c02480850246018c74c905b21321c5408287691d421bbc7ad844d02ea3a8c28c8e9ea133048c044806320b63a9c38a870d0ed21dfc36d86ef0df61c8c0688175213206f40ea819b1ad615ac0c290d91d4942660248067020e02140478fc501720b2c190865d09be3a82376c369205a1bb43bb871305ea3a6482dc063052a42747254f9b85ea416c6ca83690442022c0318f9b0e221df438e82ab059a42566f382951be1416e110808b00c60bd41c382af0e3a1c6c390877d0f021da438887250df6416c08290990442018c024810705ea019c6e580851ba2113413685d31b81416e1c381ed00c60bd47cd90c706d2425414a8d9f1b4e0ecc82d5095a1b6041c7e2829505c940b60f6806306d240b2745cdeb1d16041479f8e849d1736b409181ed1cce0e1c04582f51d1606f40cc86f90eee1c7c157821f1c920a547384e8b8092019c0838085011e0bd47e280b91fe60b2c38d87810e4a0c8474584df0cba3a12846c6bf0efa1c0c1075045806e00d413283e902c9401e04490c8959b2b3486a8e6b1cce32bc6f58dad01160e1c07e81ed0246401c0cf8199037a411470381870766423438d87810e02084a846c0fd00be022c17a82af1fe6001c0868e8500ea3a2c35f865d0efa1c9c8235045837a017c04582f502123fcc38e877d0dd6423474490451e3605c2846c71b0f021b5438e877d0dd6434a7f9c08b011e0abc156821f05963fcc724500781fa017c1c3808b05ea1bdc37c877d0eee1afc38f82af055a001c165908d200e381a846c05f1f8642546b446e7824607b407e805f070e022c17a90d7033e15bc74486e7030e411470346e783da03f402f838705ea40b4373877f0d76017c0458fd50ed21c8484682aea08b062c2c18e868adf41147fd81750ade1bbc39a83b0a08b15b42b590450761435e02f808b0dee1be43be87770dd61c7c81682ad030e060c1658e071f8635a286acacd011e018c17f90d506d236546d88c8f1b5e02240f680fd070e0884157871d0e361c843be87810ed21c4436a87010e4a1cbc37d826d01a2171424a90d71b9e43746cf83b3208e0ebc18f863705960b346e98da70caa014c06c80b721bf06f410850dd83da04240fd821921b702240de81d5033204846a450d781fa034485384a51b963d046e050d585fe018c86a8c991bde37b46ca80fd011608840f8904b1f363ea46f2871103061df46ab871d1f860b2c15550d585fe018c04490d503da0bfc74a8daf1966412c07e8e0d1f5240560c58cb58b1e3a8a566cacd196a40547358e67195e37ac6d68d2705ea022c1c3805f01fa07b4091803d059e0ab438e871b0e421df43c087690d7e1bac36a86cf013a070470390d31d12160c2c38e871d0a062c21d8076a1a703f402f82f501a2429c2b58e8502e2062c2c68e86a02b0da48698d94996b4054566808903da32d47358e67195e36b469382f5070e017c09182cf055a1c7438d877d0f021bac397902d02ea0ec40c3818b0ada381c866ce870b063a2265ac1ed0112018c17f90cd196a3a546d88d2d070e088409180f3007a0abc38e871b0efa1e0435787110daa006413980d1076e10342e284951d6e10a60368428a19b0bfc0318089219a43561c38221219f0abc38e877d0e223e6a866c2ff03da36bc6598d29209603f47068fa903163a8c2c1803d1d4a03f486681ed05fe3ea40c58ea32096383403180891066163475090a709361b4c83e8fc90efe147c2e286bb1d3e01e421583bf0849433617f856f0ada41f2566d0d7159a40566f58def1a2637b403182ff010e0b3c80a4acda1ae02240f690d503da022417f8acd1d2a36c41c38221024643260cf9027a04e0aba7f6c5fd1d4d2b3617f81ed2192433456680fd219e3fb48258fa921b63832566ccb3070e0e4456650cd85fe07b41d98fed024643346598e0d01fa3ea486dc18b21b3160c75150cd85fe018c0f68089070e43327f6c2ff00c602246d78d0b070e3e6c1678fed0559435e86b8deb06d2365286bc08903da434c86ace6b1cce36b469382f5070e048c167819f055a409e81386f8a1a707b4044806305fe0da46d88c8f1b5e342c07e8387044200f416782af0e3a1c6c390877d0f021da435f86d50e4a1b3c03a807901a20c8418f809d0142081c2158495099212046cf8dcb21a3045c27347358ed21cd2867c2ff00c607b482a90cb1f3543367cd819f206f40dc38a50cb8e221df439850c98ac62b9458f839d07222b52863ce71218b0da46db474d8e6e1d32379c77f0de5430e2598492a183021c07b82d3008a)) (q (ReplayFast.packedGroup 6 0x5c20b9c06102e505be030816e88c70234231409f810e027a051c08701450abe04582ae88cf023423342ad81160ab2357c77d0d5d1db63be876c8eb71df43ad470b8efa1c2a371c77d0dc51dc63bf90568d531dfc354476f8efe1dc23a2c77f0e891cde39b877a8ed71cdc3b5475f8e6e1d7a3abc7370ead1da63b487788ecf1da43b7475d8eee1d9a384c7770eb91c163bb87048d5b1e0435646b58f021c2200cc6b500311ace35980188d5f1abc00c46ad8d5a0062354c6a900313de607d805f20653d861c381ed05f60eb27a8c05f03c603f40c6803f037e40ca79dc06321153cde09180611f753cbe0f18fde9e5301548284f1d81263de275bc06d1e7511e604a8478817b023c05e40bb811e02ea6b6c06b1e5d11ee04a847a88fb025423e428380d60a0a164c09305910b0e04982c2858b024c1624d2d81263cda163c093058d108e036842282ff01a40bf408580ce021205cc08f017102de04780b682f301a40bc4acd81223ca20dac091036906ce04881b2837302440dc442580da1092213c06d084d1c861e38f608e33013c7a846eb80d63c72136c1d51c9d05ee38c82aa81a31bac13680d102f637bc7358e951a5a02240f682ff070e088415787210ed21bec75b8ebd1ad91b560c9820e82f70bd4811817b1bd6344c6f68de5010e0b3c11090ce82f707b4566817b0daa32ca819d03300e905ee17a8069044243240bd4acd81120bd47338caf1c0e349c1c380fd038200f41678acc9feb07e47d6c0691f59034637580d11bde39ac74a808903da0e1c17f8221055e1c843b486fb02ee35b67098fdf0e2a35b27efc089024206fc0cc417780d207e40bb811d1d81034613686eb01a237b47338cb303da408c36ace0d07661b5475fc7151ad51c6e2d780388e2b049c388c06902f51b5607e818d037e40cc7fa40d184da1bac75f806921a6034464c8de50c6642646ab46bf80a205747c8835705c918ce1d981e701fa06347fa86bf0efa1c0c10940d180d2034484c863281a30bd40458221070e0abc38d87810daa1c743be87110d7e1abc0f6806302423fbc0df8c9f01fa00fc0688fdf003201e424a85c5076e100c21584231c5118ce17a808b04420e1c157871b0f021c9436a871d0efa1c440f6806300d231f46ae80fd076603447ef9047092a17143198d890caa0364074871502ed434e17a8069195e37ac70380fd03da0e1c1d9908f1ad24266093817aa11f06340df86f504193f1607e8ff49d8304248488fee9d7f408c375417d80d205f2727c10904311c5608e801f070e022c17a808f055e3fbc38d81bd0f0202dc392908e84db1bac1368def1cd63a5404481ed070e0bfc11082af0e421da437d87151a5a3adc75e8e1301ea070485382d11c9e0a547564ebd80d207e40bb4eb7811204740938199038635b238ace9505fe02241108387055e1c6c3c086d50e3a1df438881ed0e2a384c024810700c601a40428fdf1d82174c75b844d1d7a040c068849b1d7e08040be471580d207e47ac8177037a04747f7426d8dd60bd438a90991bda02240f690231c1a04041d9826d1a5207048698fc51d31434e01d804d1c960b4c7e94fc59a5237b4044806300d23f14093817701ae080404282951d4a392c84e90ac9f8b34a46b580431c1a37b40e0810101123f4c16986d3852a392a136ce0d076637b40f682f51d3201240838e0d020237b4044806300d2021414a826d024e05dc1008ea51f8a06f484e80d10da61dfc37f8210a13b126c2528ea1089a3a7a7e2c10705ca3f12136c04900d20a54725821d020e021470681011bda02246b58121008e09b416581d91f8909b6031831f1f321c9c3be86af0e220064136840d08923a7a84cc2f5011608848119099213a344c6f282cf219f0aac38d87810e4a415284ec22105ea42746988e1f01ee0b3c0e090a6a19304740938fef216f42dc0e081bf19f542de68d81c31ab94276110909d059e0b3414a8d20a13b0bd40458387055e1c6c3c087250e3a1df438590551a3603dc85381c3213a012c6ae50a781160e1c15787210ed21b3c7f780050139415617a9054a13b06f468d81c31aba049c0ae834906ae38040228240a1334264813cdf10442022c17a82951bce0b3481382aaa133088404582f503da0e1c157871b0f021c0484c90a7213a387a853c71b0f021c041109027059a0a54700909d82020ecc1085099820e08840de8fc50596409a83cce1f037e35c282ac10107660c7a813c71b0f021c9438e877d0e220124083806305ea01a4042826d204e04140808e351c7611342e98e28a04f0bd418f8321076638ec2e9865d1c52113471a502380d207e40be4fef811607b41c3902703311c5617a8e671bd607b41c387151c0e3f461d98101070e0bd47e88e708deb022c38287010eee1e0438f86f520f13f4604582951c92087c1668719055d36c67e8871a8e2b022c03481f902ee00cc016801f023a04c40938d690e2a349c07b82cf0086070c566d02305591c56034810f010a3d6437cc10f011606f40cc86f90eee1c7c15782ad043e0b2c72480bb052a0d6c1ef82648dd72b3438a8def1cd63a546d8808903da0e1c091806305fe08841b482af200e1c7438d87210efa1e043b486eb0e5e1bec816817520aa0ec40cc82070ada06f47098ebf021e3d0a38ac2f50dda3d6c7f78ded1b5e34a404481ed0246) (q (ReplayFast.packedGroup 6 0xcb41a540d181a21b9c0a68def1d2a088417d83ff870e0df61b1837c841b070c7ad414d841a1b9c068814d07fe3a646948e0d076637b40e086331c960d8c35f8cb30f023d446d78d6b024e015c1ab81db02b91afe6948e0d076637b40e086d30c670bcc2a5c0f7008a0b4c7e9414d81a21b9c1ff8ded041a34a42a583630c6632cc74c803d01ee07b404482f300c605347d086c3202e01e48138ea3087e3a9a111c4cb090905360fc81ed05e60d8c135827100260894111821d1c961afc0a68d6b0ddb049c0bc414d807a03dc04482f300c61bb481a8fe70dc23edc7ff8199033601d40c8900f029a1be627685028ddb00f407b86ed0d761af437986e10332066c8078fd102991bb67f080788d7f06f40e1850d1ad518ce38680f705e6011410e82d304d61c3c364809d037a3d622a5c3751b5e0d8c04481ed024618cc65980f705e63ea40c58ea320720d8c07b82f303da0224091863319663ea40c18d6b007a006410e8e4b03163a8c11182250b8a1afc75381bd0b9a174c2e88ea91d3e12f437686f70336160c752854b0ce51bb67ff80790db710ac21346bf9eba1ddc01a90270a86160c2128ffb1d4a147c74f401980c609ac3898fa11ece1b0c80b8175092a01e400c842b080a0edc37c463385e60a5436d8e4a8a1b049c7ae43ff8dce0884179820d01a20d8c7cd8d13059e0aac38e90031e75083637380d106c60834735426d830e3cda106c6ed0dce03443198ded196602240f6826d1c1a0ecc7a88d6b06c61e046d7812700a203f4179808f00c608340c98ea31d3240ec75283ff04d60874725850d1d3e412c75343ff87661c4c7d08fb90e0a405c391849b20aa3a841658211021a06f405b420d86c61e046d783b301fa0bcc106826b000e3de403a81bd0d863e4439582cb20a908361b187811b5e0ecc07e87131f721c14391820d20aa06f41658f9084db0bcc07e86bf03f207b4044806306c609b46b58121007e0ffc1128223043a392c72781bd1f8a06447518fed2073409c7e44fed80a6042407e90271fce1b747ff875700f23fb47cb82cb017612042c884d31d41409e2c1858d1d4a126c7504fe1892a17142158407084e3a7a7e2c03f024207b41798fc50d761af43798fb90dc2066c138814b1fa313b433985d11d4d0ffe0fc826d1ad600fc07e82f300c609ac3878fa10d86405c24a80790d5a10ac1db83ff0df3108474f46bf83da02241b183751b5e048c7d48183031635ac75181d50b06393c75280eb0d7e00d41a0837f0d3210a474f84a520b118ce37386ed01a21be4319450d824e01a41b9836d06ae058c2868681045a0f2c01c463384420bcc1b18f3b0e1e1c4c7f58705055e0aac1c382cb1932379407e863307661e040f38d571b2a437c7c8c1271f2205e237cc3630442022c17980631e761c3c7d090031fd61b0c15782ab070e0b2c64c8fc301fa355c7e281911bf61be47f381f50b0637f237cc5910b0637e424d8dfc8ddb1b9c06883631cd61be437380d106c61bb47e88e0d1d3237b408081e307660bcc14a8e4b1d4e087413587131f721c1439190330cba415c7504fd19f36409a7adc1211fdd3a3e3878feb1d170e1c15746f98dce03441b186f91cd737bc74a872f85f60e1c110837d855e1c74801826a86eb0dd433c837c8df3012408386e700c603441b182f30df237b404481ed010a10ac3978e9920b61c5c7d08fb91d4e1d5c80b8723213a3a942c38ea10cba0c8426b82cb090202ea397c1051e7e3a82392cfe108291be637382f301a20d8c1108f3b0e1e3fac15782ab059a0e1c84a46e781a20d8c6f58e671cd60e1c17d81ed0dce349c16780f7055a1c7438f8feb20823ffc7e68fbd0e661c9436783b11ec20ecc7038e710df232bc01e877d013a06f43978dad03f2086408b8e850642132c03c472f82463cdc0ba819f031615b486646f99a4e03dc73382cf1bd63d6c14a8f591c9206f410f90648dcf37ac0f68e6705f60e1c73580d106c6023c37c8caf01fa1b9c6d680691d16381c1d983ad20d61cbc6b48feb00a2049c15782ad0436004c10f82cb007240e472481bd017a41141ab8e709d1737ac3738dad03f2393c74581d51ad13a2e6f586e71b5a07e4727803f1bd604843738dad03f203f402f81ed05f60e1c04481bd03321bdc7db8fff206a05e403a8079092a00d40998191085610842b28e871cfa15f42c684a508623a3a37cc08f1bd607b473382fb070e39ac06881071d163f440248e0703f23d6413680851ad20484760821b0df20db4738456f83ea15ba835c1e3211d05ee178817aa0cb0bec8535045804641127e9c0871fa5418e04390aca0af023c8554f9d80c63e727e4c0631f9141460469070a0970bcc83546ab80ca1aaa7f7c2fb1fdd0aa604582a8a08f126c26a503385ea411a818c08d20c53fc617f907c9fb712847ed4fdf810e40c27ddc1e5217d3dbe03690a29e9f0794832478183ca412a3bfc49920dd1df604390748ef70be47f8477988763dba3bbc0571e9d01e602f807880eb017c03a407b80be01ea03bc05f00ed0666044819884d7018c13540a1810e0282052c08701490aae04582aa833702240cd419f8112067a20ac06508290276043809c88cb0234232441380ca104a20cc0650831105e0328416833b02240ce426f80c609ba139c06304e509c6031827082eb01840ba417180c2) (ReplayFast.packedGroup 6 0x88406883a901e21bd4808c2971eb73d6c63e4f798442323c1c3902d20320aba37ac6f5220641e21dec221077a34c480882cb05561c7487a8db68deb1bd414b8e5998fa06fc64f46f5837a3d5c14b83bd991e0da47bc43a987523a641d48e8d0dea03446f68e59077a34a275fc1bd0382383408a8f56877b00f403a81ed00c6022417f86bb0ee23ee483f8daf0522392c10e906121520d8c1de8ebe9cb339646f65061843a4134754cfa504d53966085808f05fe07b483f8daf00d2022403182911c963a9c10e904d0d763ee43b890a9092a17142e685d31d523a7c18480ef04023a9424d8f411d4137be19a83588deb0ea40688cb3081b0a5c74c440789361dc21d4c6f51d1a03442068def080e39641d486ba9cb343bc68944078dea10340688e8d1bde344c17c8221080e0aac1688de7052237c26f7cdef03ce37941d486bb209a01d46f3803f203e07546ab43a985f208847dc90091e760ea41574def9cb237946f882f9044237bc88086bb0d823ee480487051e7641841575101a09a0a446f34def82160be40de901f1bce37bc874c2cb1d17015405b4e5982160be483f8d9503f23d5c0ea8d57007e01d435d8fb91e7634861b1817c92bb40bc04f450da16e143468581c11b3d14360de8d210a1a25746984d219a4207047004d65a20234c269ccd21041a3592354cd0b041a3522206c1ed1d1a1bd417c8221081a101c745459f8382083a1dec6f30779101e17c808b00c61c747f58fff200640d403a807d1fd2125401e842b080e17142138d38881b0344746840d0de913c61848328881b0be4110808b00c60e1c87482af037a1c747f5901f1ffe400c81a904d00fa3fa424a842b080e17142138e58877b04840e186a90336167c20684f1077944061068d7092bb070470f46f59d1a0be4068895d0222042c08a8c99193e31b40f6838703821bd24aec0d112ba43ee64c9043852e37c24aece8d05f203444ae904303da435c88082f90e1a0a4c14b8e52a1af025c17c8221037a070485b8c9f00960e1c157871d1f9a1c2c8168d9f21920a4c0ae8e01069201141688240a0870be4110910321ae0e1c1069043055e31f4647871d21f63fd286bc2f904420e1c7f782af023a1c748018fdd21ae3af2881c2f921ef08840de90c7070e0abc38e8fcd205a3d5c64750c785f208841c382af0e3a400c7ac8fdd852e431c79d495d9d1a0be44ae8fdd03da43dc880cc9f070e1bd637a820ea1ef3a3406882f904420e1c7f79043055e047438e900321ee43fe79d90fd86c61c4287bc2971b6d3f764ae8e8d044243dc6368fef208604846478c7d03f23f7287bc95d1d1a0be411090f7070e3fbc82182af023a342c38e8ebd21f7400c86b50f792ba3a34068829721fa43ec87b50fd81a20a5c4ae8e8d21e643ee0ea8edb84423fbc0908d7092bb034474682f90442022c031895d03da3b6c6368387011e0abc38e8feb1f9a40d48168495191e01a4077820119aa12a466cd0e119b13b6e76d90f9852e34c276dc1ed037a0be4110808b00c6404416582ab1fd640d4033808f092a03bc11082f9037a404416582ab0e3a400c02480b9092243e410082971db6126c76b50f99e760a5c86250b580d242d287bce8d05f20884045806301a2019c87b838703da0abc38e8feb1f9a40d481684951a1607e407783910f1d43de17c822120220b2c155871d1f9a3d6414b902d1b6d25760688309070e0e44311895ca1eb3f3481650f381d20862878d08d00ed43be01e80749fe70bf47f34e8da1ba32bc7f98d2701e6399c6f590e91bd6399c86e8caf1fe6349c079803d01a23a3403a50e78a8e067a746c1c11c0e04540f6838705f603cc02f80890d7640243b882ad05960ca41848e8d093a12a474285871d113fce06890dd195e37ac7338ff31c0e03ec87390e8a1db12743b850e9a1d21aec03a8005000e3fba874c38705f61bcc80490e900260aba873c0fb021606f40df901f1ad2392402880b705960bec6f74ff39ce2439c7338deb01a23fcc0ea8d6902423fbc10f90eb85223922874c38703da0662873c1bd1fe703446f58e6721ba32bc80f8e490082042c17d83871fe61c747ff807501fe3a140858f290431437686e8e70a1cb02e41ee90e382be059c0958358a1c3195432990df8b52189286ec29701a143660bc80350841435e1b18f3aa1ab083c04f90d38d921c02867c6e707ed433625d8428a17f168c31250ad8b5217c2855c07d20be133a853c3bf214712ec210470d85a21c3284ec4af20e942663b886bb20fa01e284ac4af0841423e0b88f670d65422e2b2857ca0fb10f47535075877e1082839c03707e941c628f8174a0df053c1238038a0d7077410c50658b8a10a282dc385033141661168264a0af3e9479d50459ffe01e281cc1eb031640d46c2849b0b06361a813c4bd084d18ce07e843b0c653fe63bd8edd9dba174c7654fed8442022c76b8d711dba36dc0f581851db2113c76585d309323e727f0c3bf08513f4e25e80ee9fa30bc47fc82aa9f8b0b2c0ec90109f371d3c2674f91806604c41ad82649ef33cec7d58f369ebb3ffc03e4f519ffe01d2735c10d092202ea727c3bf07ed37be10f8041055641cc03a4777a11a01d2386c045043e027481082aa82f7022c166821f02f51b9e1e283c30d011b4e0f787708d7f01d47d38f368c67196c24e84d0829b)))) (q (q (ReplayFast.packedGroup 6 0x3fa422585c5084d35260f683a9092a046438680691a9206340c8820d1c6e346c2bf808f1c7203bc25483091c7935260f683a9092a1c346ae81931b0a15fc693844b21b132be031822105f21c340f683a91a920804657818d1c6a126c71c4d49892a1c340348d49031a083471a8d1b093a023c0858e3d061203ba6a4c4950e1a01a46c18caf093a362481d8309005a42148644caf995e360a386c70d1b3e06346a4470d8306061c6ae46a9994e0dcc17c80bf01a21aa46bb8d571b0e37e438681f91b2a062c2c68dfa9b0f35dc6ab82f91b0e1c363868df09b0f07ec6fe849b1b0e07e46ca4d8785f2018c04581f106d24012386c115043206f40ea82911a261c346f34d77807e06446fd858d0b0637e46fe849b05f2018c04581f51fce3ffc03c843d1bfd1aa62c886a89acb088417c8387055e1c748018e528d53034405f8373194e1aa408a8d651aee08640de82211fde047409181791b6d35966b28d7783c207e40fd82f90442018c1c383a9055e1c748018e531cf9359608a8219037a075417c8221070e3fbc15781230e3a400c80c8d0b0e1a0a446d346a98b221aa2693cd871aee07b425283a88d531aa41108d271ac932be24d8d868d530be411080631a4e04541c382af1fd639643548f57037a0a446574e598116060c81c8d829a4f045417c822100c6349c17c822100c60e1c0f683a9055e125438e871f20063ef47298e5903f207ec73ecdcb0936373a72cc08f043203bc03490da9ca70da479d4d2781d20c240f683a91d8204846c1849d1b11329e1b98221017e329c6938c99193e34c464c82f904420e1c72982af191e1c7480190d69ca7088417c8387055e1c7c399812306d23fbc1038f609a6339647ad4d2786e603446939043022234c402582971c93021422682f904423b747478fe89a630a4c17c82971a6204440248085089a3f147fc4d399ae2387c0c78ed89a4f034414b8df101a20dcc69381110096021414b81ed0442018c2248ed71d9612641d44d27a0860a5c6934d31a16e34c2693d0791db5329e1b982f9017e034408a8d271a723cfc64c8ca705f20884031808b03c207e40fd8c8f19aa0e1c6b4c12306d215bc8034d39844235a464c8c7d1a7204547ab8c8f0b1a06146694d69a08635a40de82971db535a608a829720c2012405c84df0109349e068811506e60be411080631ad2392464c8cd11a4e329e10c81bd03aa31b43868ca7052232f2724c37301a20a4c7fb8e491bce37fc0618d1305a21dec2e984491bed3926068829705260dcc17c90c7037a0754698cd310e1a394a6f5c2f91fb935a606883731ad232f406883731ad237c406880bf06e635a46f58e07837a3b6c1b94deba0c2045417c8049010a3d647f64d699ad236b614b8c989ad3143408a822100c60a5c69382191a7306f47ad4d2783c207ec7da8cd4995f3fbc69c81210e1a33ea286ccd1052e3b5a1b9c0bf01a237ac86e8caf00be349c70380fb031a064c0c38e711ad23a1c6d6812720763a242868495093612947428e7d08961c44210836d86da0dcc1e5c3cb07921a02286ce0703c60ea4009821f1d1a39240de901f0a19349e86e8caf1a4e03fc2c88e849a4f349c7384f2981160bec1d486dd002e1d0c2094d2781a202fc86e8caf1e5235a402f8deb2016349c8168e8521ca06f417d870d21d5439608a8f570b1a36b40c58e86a05b437465780d1017e37ac02f8f291ad2402c693811521d607b417d821f0e1a0ea40de849b043207ec744500b822a3f0c0ea82e31e8608642c88e491d120784742821f1f6b126c1d44f29822a017c6f58121030606446d68e871eae06f42c685831d0a3a240f7849b1d1b022c17d8fb48753022c17d83872015030e088804b010a0a5c14981d521c902fe1d480bf018632cc07d80ff1c1a38a62c88ea088073e9485443bd86d240b47d5826a8187034420680bf87520ef407d80ff017e37942c88df8817f0ea41de80f301f6030c0788e8d017e346c2018221070e0abc38e8fcd200640b480c8d0a880733ec0908221070e3fbc15781bd0e3a3f348168f570d5102fe05f83a9077a03fc07d8e8d0442030c07880d108060e1c157871d1ffe3f343859003205a3fa46cf81271c5206f47f78391000a01ec4af85fd1c7538a6028901f016e057470082cb06920104120440384423f0c16582ab0e3a3f348018f3b06c63fd42c8902d1b950ede04784371c523ca47b7437d8dce0fca05fc3a9077a03fc07d8e8d044202fc061806306fa357471a8387024200fc157871d1ffe400c35783b700f63fa421584030b8a43dc714437d87520ef487a8e8c82ef08841c3837d02ed43d607880c301fe164487a50f7895e108a87ac2211b060e1c09082af1fde1c740de8fcd205a3d5c6e543bd81a20ef487d50ef8896109a862c49101713de669880f51c3d1bd670f81031dad0ef61de86f51d1a0ea406180d1218a08841c382af0e3a400c7bc90d7824e43fa862c2970442030c1c38fef055e047438e90031e760d8c38890c49fbb08841c382af0e3a400c7ee90199e760d8c7fa43bd9d1a0ea406180f101a243dc86b83bd21f231b21dec0d11d1a0ea407880c30dea43dc1c89019197a030c07881bd00a202e487b90d7037a0ef4093815f07ba021280cc297193e0e1c10489548deb3a3406883a901e21bd480c8edaa0c308846b250199d1a) (ReplayFast.packedGroup 6 0xf0c1f948278a5a22da3fec33506b91f1641388cb027602240468087195e154c0e588a50ce21ff43e248278276209a420c2b90725209e044808703961f146d68827108136de29685049b5f18b430b486b8b46187a413c8f103520e3c19e8827074221aa6d6c8f1073a21aa6d3c4730abd367e0d485609b2b0cac1a64d898b4e00e26c3cd8311e13576044808d09d213cc6ae4d838d0a1a826bbc5050cd21a823fec1590ff935c633385b88ffb0d343fe4d6b8b4e169401c4d6989e6157a6aec5531195352634486a09a83085c10a80ee9a7314a43504d3182b20d7a693c31905ad346e0a381ca9a1714b43504cd984b20d6266ac2b90c41334e2d185c299a30ae41c64cbd865e0e2265ac229058932ce2cc8618995f13b42a9474180c61d047f18fa11fce003c8544ca7811a128c3b84c9f811e04240774c99877e111c2104c8f80aa02e2636c3c108fd278e364873a8e5f0ee421b86f5882a424c03c46a983f6045c4f1450d80c2147c7ed8f6902e913160e2809c881b0bd41d983ac87ff16a430f43af85ea0ecc80b873507590ea6849807686e7012405c436d83fa04bc0d9420b8ab22b32101c6570b9619020dbc09d21a6083a0bbc135066e06ca092c1f106d205ba068c12903ee073c0d940bf836606dc09b855e80e30b3410f8fd08033034405f80711cce103465980191c1a06340c981871d3235ac7518daf024e40ec75282ff01f637b40f1808900c60494694803d02ee3a841068e9f094a1dc435d820300f105de093903b1d4a126c84c4125824e40ec75282ff01f637b40f1808900c60494750820d1d3e12943b886bb040601e40208176840710dc753412580a2042c093903b1d4a03ec24d86dd0ee21d5c35d907d00f2133c02084811c960b8c05d40199d321034659801901fe38a200cc125081a32cc6f680191a5200f41018daf1fea3afc1b182ff0522392c10e826b01861c3c7d086c90d86027c03c84c51c51080e2069015196505de1488e4a803304540448fc303aa0b8c7ab8e4b1b5e07b417f821d0082048c1b48018824b10346598d6b032232d2061c08900c60bfc0f68fa280e302fc0688373024a03c406180fb01fe01c407981771c6a346c6f282f90442080c1058d9f024e342a105c18b0b1638da101cde51aba04841c38fef055e06f40a0871d203e1c2c70090e9048105de2c88d4102ee372c0c5858f1e0905de6fc82f902ed030e06890fb018604941b980bf01a2080c1b6820b197a0494078837300963922105c0c105f2088414b8c9f04160ea46478127070e0abc38f87331ec20ebc1b1817f01d203ac1008cd50d4a33621d4c2970312162c669436d844234c414b836d08ae34e21b6c0f1010a01247bc42038186049406886f507520a5c0818cd081870494068836d040632640618f3f1a2603e46fc420381a20dcc1b682030e5d0db61018df10b22080c65e836d1c0e3d62101c37305f208840688dad0a1a080c1ff8ff48407034409283730a1a07e4101450d86da049406080f106e63cfc647812304421aa47f781fb21210db609280d106da040c286436d86da03442c78c6c8d530be41108cd5070e0da415790070e3a1c7c7e6873302ea15b41d8436d824a0dcc05f80d106da1aa4636c3a91c3d1aa6354872f9bd632f2354c0c101e20be41108297191e3344669812301f231b47e181d505960aac7a183690e3a33547e6851702e90db61b686a90e5e061414b8cd28e5f0a5c64746a9852e31f21d4c297193d080e078822104050db676c8d71030a36da101c219037a4042092c37305f2018c04580bf194e1aa40928de5031a064c0c38df11aae37ec6ca8127207637f40f382031bf208346fb84a5195d0836225871106da4252101c18d1aae061c6ca81e7024e40ec6fe82f900c6022c693412581a202fc1b98ca70d5204941068d4907521cbc1014d0b870e0abc38e900321fd1b3e020807887531bb40f6811905f20884031838707520abc24a90410d9e35a40c981871b9a373c25484a51ba637041848f6f0896023c2738d0b090200f40e0809e9ad30e1c17c822100c6022c6cf8d691c71352635480d1017e0dcc6538125041a35dc1008d831a91361632a90ad0ca5360e0c382010326373411082f9070e0abc38e9003096237447f485c50ba643bc6e0471b8b621c6a6bbc6ed1a92064c0c3857f1b9935266cf818b0afe38da092c20d024a1cbe093872e9a4f126c657d0171f4243fa397d0fd0e5d06760ce849b094a3bb20cecf0709323bba092c20d024a03ac0f682f90442018c1018387075215a4157871d200606740c38dcb093237047f485c51fc11c3601a812b025a10a41dbc5dd0bc61a020cec22105f20e1c157871f0e661c747e68e351b3e1264091818b06d2401c0ba83b10d1e13bc29141258dda07b417c822100c6022c1c383a9024a39f4091818706d2401c2b78e38824b088417c8387055e1c7c7de81ed00c60ea42b483b70e1a081c7f7819d024a153a386c22105f20e1c24a8d9f0246401c2a3857c876f0be41108063070e0ea415784950e3e3ef43998f6106d2367c2be8547033e06742b2811d037a0704279815f00a2342a106ccaf0e1a0be41108063070e0abc38e8fff1a9203a41008d270242063401f820d1fde38ec68d81bd076e01e2693c22105f20e1c157871d200607b403183a9092a357469381931b0a)) (q (ReplayFast.packedGroup 6 0x10b465f4e41a2f2326a672cc830b0a01b40338ce1199a10cc6724c838b16320c0338e411cba16046724ef78a221512768c1a922613976033842f0b023372720cc8300da019c2c08ccc9c5f10dc7704dd5887a3b4a641cc830b0201b46ea858f0b1638ba6eacdd500da01a4013801b01f63bdc7688dc70a2207940b1815f06ae06f47208e5c9def10c421b858b1e1d3906846904c9bab01b4034858f0b16160471781871b8e10c46ea4e2f9c8210c47174d8f8cd60d326bdcd7b087610f477d4d7b9de610fc77b4c8380da019c6418c7b1af635e46bec43d1afd35ee641806700da31ec6be8d7f087e15fc6bd4c83990610c421b84351b1a362c2bf8d8e9907019c641806700d231cc8ba8c7522f245cc6405179831245de28c879ea2eb160c2c38c81085a31fa8b9c57f22b231fa8b8c73f1fc63d9c7f3800d02e145be2d085c28be70bfc83f45ef8be619d42f74ddf83ca377a8b6c06d22d345a421f916b886a3b4a8b4cecf086e3b9a8b3c01108314596338866b0a45458e34286a6a2c311cc30f515f843a44d2231c3b908c5457611e85bea2b701b40338cbb085e33128acc06d00ce32142178c7a8deb005c00386f4a2af01b40348067192a10bc646515580da019c652842f1939454e24083f8a297165c2dc4e0380d2019c8a549e393c6027a6d4c431085e3392654cda91952061c70151518d1a18c4353514f99820624645514ba292452c63c806900ce45360c08c8aa29701a48a48067193545268a48187031a351a8a4cd5b030636728a3c2731f5605d28a2cc91030231fa712c1871c49450e0d481d8a2830c4c14d4d4b830e06346a5513f8f521e4c204879ea27b01ac034833506f544ee036806b227316842f851378d821cfc2188413001201da206c1e7081944d61798f9c8d571aac85451338cf619fc11a5131867a0e3a897c1fd02f144b610e912b860242a2822c4cf208a1d4a894c049020e0212893c4bd084544962d48626a24719242d485eaa243123c73ec3c108f11bee09081c3033515662ac81ba8d9b0e1c16786cd033200140098e7c8d9b1bec7de90410d9a0aa4003809ca23f15340cf506983ea0c0c8344e7d85e239f288ec1eb024605d288dc06103e6405a88cc10903a202da88bc3cf0d01445606a80d30782016401c51138ab63d12888c2f904e527fe099817e8ef707c40ba431b811a183c1108f9d21521dec38b831b0e6e19024e4c17906fd24564e49111122a05144ff51118282051c4c749c9926a27240a18a9a9fb301a47ec510f81360732886c6011f15442e2cc85b8a21319a428251078b76199c34f51058cda184a881c6850d39440633685bc904f170c02d8826a1ff168c15986209b9f373c1a650fd88da124a87dc62d1f3d43e619d815306bd43d6315859d0c2543be05a82e8a1d70f541f38038a17b007c85e50e980aa02f286fc0950126437a872c3130cc1097e047809304be0baa86ec25106c1100e2018078a1b73a7469b82cf1d65436604a808f0925435e0a18ff88d2b1a542ce8672a1a7132c32f50c9812a02442b150c787723eca856c16d1b794266300869ea0f3025404990bf011e00c400e9078a12309642e14d559ab635540e08cf6a10b05141a6507d812a024427484ed0aca1f6283cc49309be0fda830c60120871a2c34f50399e5a22ca816c32d20214066196834ca02b023c04881dca02305041a6500b8c8a1da480b5007847a403a6acc5990b75354e1538d158126354c68a81c10386356268acd53011e024c67981bf1a29401622f86129f6b023c048813b03b91f0604a80911f691e1e3c387c10f16051c3ce47c1828605043fa47878f0e1ee40a287c09ff313ac29785049feb1a5c0b6852f0a493fbe09d834c9fdb16641538fdd88be18627e8c1450a093f16047809103b53f0e11b900e9f6b13cc2b24fa3811e024c1754de18ad215426a9c08f012602446878de1038a354a43fc3ab10fd1cbe24f872e9ef309441754f61811e02446f18d11038a35527adc03d00ee40bc3be4f57805a03740bf4f4389da1412783c055017508ce11882330d013c1604582f1202d3bbe2eb84169ddb023425087709dbb0bfc0fa8fe69db7042c16f80ba9daf04540fd80ee9d970c1416e8ec184520b0a75fc04d01093a9e302860117a93a962fd85ff0bee2f32751c63117c13a8627685509d3f18042df4e998b3216f21d4c3a908253a3e67f818b19d1045e08b810919f93a2630780709d0f00f4241809e9cfb0b3c73e4e8580ae058a73ec09d204240aa733c5e7050539660f581230331394e82f84d09c973d443654e498c423dca71ec11f024633aa39ec0610e7938e602d80389c6f16ac71ac6990d0138a606d80d90ca536c6178831f1b6240aa70fc2f1043e0b341554e0d894e172c20a4e078cb60c8a700c1fd025e05fa6c3c4b51b0d37fe04d84889bfb18546fdc2a3071937e633386a69bef042c05d4df1867a0e326f6c0b503bd37ae25f8f469bcf165c2dd48ed84a20d620b3c129036505860b3801f02c11f163e288ec9ba715e423d4d87878e108a6aec0b505d90fee33785bc87e30fc401183fa914b043405d482787820fca3e2c7c5104e22946c385291aba144a478c4f30a25209e4788685104e1a826e7c66f0b71373619b83929b97021c0458d269b83097c1af4dad8d0a34e2465c53b0d4122de33d85c300b6) (q (ReplayFast.packedGroup 6 0x3a945e44559826e156263ac21d05fe09aa1b9c10706e531c627985608f2f07fc0b347858d021b9c3c1c5ad00711ace1178f1c8c9f16bc238861e8c9b1934076864e8a430ae4172451b85ea041432e8f4888870b7c74543678d0e1a7a134c32d0ce508962eb912a808f01a42218047044a09a421a84371bb109a60348067192610cc64a42258b1601a40338047044a455c64842258886011c0348431086e375a02ec1d10171011e0238c750f0a089402e818300ce162c2c78ca0844b1e140c0805d888610ac036806b0f3e44fc28f85210bde18a435387b6808f1e141b38181008e1e5c26587ac808f1e141b381810f06040c0f28443085e10c4134806b00ce120463f8c711962123c66b8225197201740238291195508960c08499023e0bcc66784090a42146c112405d88860ee40338431085e01ac658878503021e0c08f826900ba32e41488cab043a1acc7b3812498ff010c63f4367888631d4218858f22a9089608181e50932047c02e8fc706ce44d4112867299cb156c0da4ccf83ca040439e4c9da05641047824c75888640bc2218785193a060c63a8585088610dc21a8f12993b1e1464e8443030a45da64ecc9d00ce338c3d686070f613276221878500ce06046518591205d09a63c2806704d2333c64e8183030a330264ecccf088601a40338c8b086a36ea134c06704d232748ad8cbe993b3274134844300ce16342c38cc1198614543cf4c9d80ce01a41348c8b0886326c8bc879f1982147c2bf8cc284d3110c0368431086e09a407d91691dc2163471342698f0a00fc03a8443086e10c403691691dc2163435d8fc10d7a1e1401f8443086a04ec215806b00d201743c18ce50b16388c6dd8e75193a3eec0f2811f1db2127c1dc826899cb1e1403487830d763f0435e8443086200fc035805d1c4236e47398fbb03ca047c0b88401080a09a613486ac999707cc28f817084d309a43b84c9d8056006c643c48b1e7a31f647883f28887110c6438c7c992f0c641da4c8780da163c2c88d7a98fb110c0368c7d1c6201b421f843d1c5a162c7154c7d98fa110c3c2818d01f601b40348c871b860794034806d1b8601ac2f98e7e990f110c0368069087a3724221843d00da01ac74184430f0a07940c680fb0be5320e24780b88eef079407d877698fb31f40f2806900da07a42c28dc698fb110c3c2818d01f600fc63e8f510e0531f62218785031a03ec1078785088631f40e2818d00d201b468485851a7a162c72d8d3a98fb06f406a801b2189110e03680670f0a110c6418ccb190e327463e806700da01a464681e5023e06040b88fcd0e061bc43b580e3004e040c10781bd037e325c0da85470b02333424d85729993071407a809e990f019c0368c830b1e332a641c06700da01a464681850f3d110e033806d0886332464187791995320e033806d0f0a01a46468c830302163c64e4c838a521ec43448f890f5931fe0e290d4888731fc29484c3088531fe033806d00d2323466585170b0a333263ec58b19911e061b487808eef061c3bb4c7b8d7601d263bc2d3014131d628f879e98e70d8c7e447858f0a320c21580690056006c63d8c7307e6144463a8431086e353c6c5851f0b1a1e7c0c38d6298eb019c215802b00360fcc28891590b1631fa639c78508563bdc6418c7b0f0a34fc6398c75086e162c6c54c7583e6120425280e701ca01ac033805d18fe31dc6728c85091612442c685d318fa31ac63a8fdb077203d439d8fe30e8e3f9c23283010c1a194c6434c7380ce01a463984371a9d34fe63d8067086210bc64246b78d6e134a672c087011a31ac2478c7c98f701b40338ce51a7e35e46be8c7a9a7f1e142158ef699cb162c3c24ccf8b16019c6678ce51c5e32fa672cccf0862456a2bbc6f10ed615da667c06700da32ec6ea8ecc8f0b33940348ccf1b8a10dc21a8dd9190634fc6678dc5086e10d472e8ec50f0a16440c38e429cbb01ac7484dc5999e01b40358dc51d0210fc7414dc5999e01b40348e5d1b8a10fc6e44e5d9a7e333c0368e5d1d7210fc75d4e5d999e01b472e818b030e16447164e5d85e6333c07e8c8303e641fa72dc5170f3d1e16252805d03e6147c3c280fd05e61dc439e86bb000a01d2667c06d00ce333c66585911cb5333e6418ccf0b22397a667c06d00d2019c6674e41886e10d46c64d3f80da01a40338d3f1cba45b465d8c8b198216447204e5d80da39748b9843508623b7a8b9cecf08763b3269fcd3f19c940be03680671fd245ca69fcc830856039c07280d500d2139c14883290b2212041658d3f1cb610dc21a84911c863764730902f1a85396e641806900ce397c6498ce30a3e396a72fc06900ce10cc6529179192934fe06a842b01ce139c036806900ce34fc6658ccf991a333c28b8e5b9172181c45f4d3f890201b403484911a7e10fc72d8e2d1b8a40bc69d4d3f80da01a47188e5f1b9234fc817c0fb030e0104826902f01413396036806719ca1de48bf917b199145fe219843519bd33968bf8ce522f545fe036806719b6338a8bec2211f3945d611e834e9fd310d4672c43708623c2a641cc8322ea339217cc2f91fd145d6036917522f6161477c843f1dfd45ee0368d7aa2eb10c421b84351e2616147854ce5990601b40338ce519b6333c036806722e7336c671806d00ce336c2168cde9cbb01b40338cbb1982) (ReplayFast.packedGroup 6 0x1984166929aa56b095c1af4c9d85e23272959c60123ed4ac674c8c44a55f14e437c52ad8c06442a955c4eb0a5e140a954c68f0ada49e2953c0b103bd4a96700871125470d141c74df99bf21852950c62d25354a7e1f583d7249d4a7630191f6a537166430a44e186520a6a26cc4d909c13f4e0368fd2a53308f41a55297828a406294ac1d903b601440b1529388123bea948c53b1e4d37860ca8de0a51f04cc388528d87020d6a945c1d306bd4a2619b926324b63a92943c15504c60d7a942d26f250701540ee52818632198293fd1ed05a949f6182838ca4f718b434886a6a4f318b43535277896e11ea93ac229249549ce29d91fca4e3120c331526f83b2077408480baa4db18b432f526b804200dc1f94e8188be3a02865c6a10cd2140a242c45f090938d62d08e3496131a2c3438b08875b432c1d6523581ba48d23c9c0470f2549a6927838ca4cf00a411a82bb01dd496e92d9252a4cb024492b526381220e3a930c6850d161a1c596525f8b3a18ac30a525d8be217ac13d8652a4b70394162525995523cb449d4a898c0e2a2292bc38f0722024c92752558122024c1c85253a49e00e4928c1a5071d493e1a1834500714936345868915c5492e18282c4a493181c3514fd780c23f5a923c59d0c7637f2922c69904fa16842f6518ba3161542921c45f23c537162b68dc4a4830654798523fa3fe0d2a91ec45f1bf636ba91dc33d1bf548e62f885ed246f12f4210523581d23dfa8dfc4ef237d27261c6838f0d6606840d289c8a3e30c648f852338632198a918c4cb1bfd314e169834e88fb0f0423e4bcb98a618043038bca98a7314c3028bdaa45f1a2434f522d80a202da915d1e7165d48a614685eea44f2c745cb83a11895489658e91e714a9488e34c85ad0d014886028810b016d45de350868522ed487e34286891845487634386891861486e33e838ca43323c41e0805907e9485e2d382490b85363e6c786a09a731a1c69c52158b4e09342e152138d3209f41bf521184ee16b411a520f8202457a906d0191e4e04ec2948512a4170cf41ca5209862647aa903c4ef18014816276920389d630821fdc3fb0695480631d868d0d4d375613e8dd4a3ff0cac1c651fd828a35da8fdc037058947e6162838ca3ef08f46ac51f58cf219f42f551f38cde184a8f8c3b523e20b6a6c4c5c307da36228f8c1c5069d47be8f2814ca3db08dc2e151db8d32476a8f5c205076947a6186838ca1630cb485851e7847a053288bc3cd222d479611b916ea3c7167431d86129bab1a646ea42d981360b628f0c09b090d477e02980b8a3bb0cb48ea51db84fa17c28ecc147208d475e0ca8d1aa3ab08dc1a551d389f606c42b051d1846e16fa823d0470a0d473e19e8e36a39b0f1c25a847aa39714c434e51c9937214cc5ee51c78d361a028e2cf71069a0cb456b51c38432164a8e0c0951e4a144c1e08151007146fe2b6854ea37b181c7c551bb81b603ac10c51b98c5a46de2b69162a173025428983c1217146d630185bea367021414f51b1825205728d7c047112121560238854a35b065465e51ab806606ea8d4c53d0d41469e09d8504a34b1a1446544e189c203ba8d1c1452039468613e85eea33f00d40118162a33b065c65e519b828e3dc2740ce810c314666303869ea32f17ec34f51958bf63e2a8c9c52d0a6e2efa8c8c1fd025e06d28c7c4b90ca546366c7869ea31706541c751898b2e17d42dc5187853e0b7414e518594ee0e845324cab8c5a18ec5ea477999561de26dbc4eb1b6d460e0a1901ca15b15b4856518180520394164517f881217628bdc39d16b545e63169162a2ef1a245564cdb99b62f6a8b9c52d1a9136de0a38db6a2db051c80c5169828e14128adc66f0699456650a81471831455e0fb80eea2ab08dc1a7513f828e0d3289bc147069d44be12a85c2a2570dd434d511fa08a17ba888c22f06160b2286ac44b0bdd43160948164a0df1414823c67106994116186865294e33c9c538503381fe4112366c2f50d9906de07a81b6a063095c8374e8d83da3a327c8c1271f210d9e2fb836698ff03d463f502f81fe44da703c1051c0d3b760318edc8dab03ec36a450d83e61432101c4a704050ef617f83bc8e1b12f43864c77808a31da7fac1ef223d3bbe2538eee9d4f17dc7534fe989d63fd2262c04309890aa617d82a89fbf040c8234fdb820240ca7ddc49f20613e2601e8fde9ea307fc67244438216110a664c04319913c760fc81789def04bc8974ebb8bea379a733c30f1ccd1df6079877c9d4b0cdc1c6455983fe1562105c1ff041534b61858d2c9cb7396c75280ba9d730f0423d4ea58042008c16280ed08f53a0e2eb86aa9d0319b42a94e7f8352158a72fc1a90ac219fc1c94e5d8112022c65e4e5b81b2036c162803708f538be25f830d01dd38b625d8c989c4304ec1a74dd7835231c26eac33d06ed37260a28ff89b8f18043514dc58d1e1a9a36bc6d7000600441d44dc38cfa17c26dcc1870be535f607e86aa9af73e9c03b4d79866e0e3a69fc2cd20a91bd625c830d0c3a1942355c6f50d551e8611091108f3b1ed43ce852d0f4134f634986890d1e318a69dc56d2141342630185fd0c0e313a66fccdb17b218ac5ef4cdb8c6218b45e94cb9930217ec4bd4cab9956336a3bcccab19be1de46714cab9fd235ea648c5f50c0618045eb4bc9979e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e065c092b917fe2ef629a89949703266429a8c0296ef2e0429a896493930cf496192e1067a137c96192cd1392481c19e852916ea293c18c83b5040a0e3c6f085929393307460c92a9180102c67bf90ad0162249694592650a7214bc5e0446988d2124a058c52909be25f4492833d24a24b345ba89c9040a164c91a857d01ce12dc24980b107a213f471b92d3231630ba5bacc19137614bc61b49c98c5a272464b8a4f971e14bc4b649c99b8a30024bec1a91af1249660e89bf0a5e30ea234cc6d08d23d7a015c549005624941ee897d14861a144e4869e94873e34521497d8a9214a40158925251225f2525cbdf0a6230d24bec3dd12f924a6547853115592496015854916ea292c29d8929221a2492525ca4f221a292a5bacb7500562ddc2a44b758056152429491fb09be2ef45ba898b8a6e262a5bacbbd16ea14ec4ba4bbd8a5a14c45ba49238a7a248a4bec97d17fa2ef429e899e97fb2ff4302853d23ee24c25fecaf323ce2a1a4bec5310a6a25fc4be92b312592926524852d0a76248a524ca490a6a24825bbd22516ed264e5fe853513252dde5bb8bff20c22c0a912c52d0a76267c4d092b312612dde3448535213226524c5c53d131500ae0158b771ef7298c51a83a114512dde9158b7707ba23d47bd91e716624adc57c5077a3ee462c61b860317812dde5bb922b0b3241dc91292c106560cb459a918b162941de5558ab320ee2b2c195918a96ef06a494a838e80571524015923d2516499429c852f16ee2bcc1d08bc296eb2dd457883a1176d4a4e9038550a51730044cb8533176949964c0852b134548f62a4852909be47ee19b923d0b2648d41c781a90afa03b425b91fb2516124a91ec3371caa0e3c1af81a903a247ec0768c6d092547ee65a8ea4a15b305c619852f13713dfe5268a510a5e249a7bdcbe514c64a746344ee98d2e3dea2a4c5490d461524772c60125cd3b7e342868b16653b662fb8601157d27263028601147d1f860d485648a93152419e92c325c2152419e87e125864b7c97b8ed88fc34b7c3f08a5d25962b123f0d2d50a920cf485689c925aa4b7c2a4833d25864b3476f90ad02ae143c1ee83d70fc23a6471b823d084a296c5288a5f148217d494949c98a2619dc4e44edf958e2aac9548aca9db32b1c5598a95247a2b2a72ac1cf071d152696a92df215a15249158e550cfe0cac7bf85131fde47ea72ad2d525be42b42a4922b258647ec91292f51db20e0c9528e55071e068476f857d01da12fc25b8cb525e53b7e2c98e2103be04347834ed98b120e0c1c78ee5032a073c28984e9253e3cc42b68be88a934994961925109024be41c18549246a15f40bf80ed01b6125426d84bf096e0ca47588dbb1c463b6476f8ee9060607c40808061011a4bee32d86b68a9348ac93292c3259a0e0c97c85990b26122c26d84df11ea0e3c7008ee51db2152497d83d708414bee6dd8ee51d9e147c58a90b118754be6932922b07064be2932c3dd07d60f5c8d79265249d4be69528dbb042e0e3c0d481cf259a35cc1f583dd010a33040c189a313764aa44df529f98963cc45fb525b8d1a30ba8fdcaab15662b2c2b68aab1566428454a4dd39ba61592856d2d50a864b7c97d925b0b02163c0ef90ad067a47ec1c650ad83b206940d081791bae0e0c91590ad244a4bf497c525ba5f64b542a1925b235e4a7a92dd2fb202a4b542a1838d0d660fac1eb925b04520aec97f81df225202b427052ff842e3db427052fda5320cb459a8b1525522cc2856caab14de24f455990ad15954bee28892d4a5f329445318a29215a249a97bd2f51d3138de9318e36a5eb08f45288a552316298a47acac714362a3495b8aca8fc3241c47c88f50fc24adc448522ba4562972979c3831b763ba476c8e9b0c1e2cbc619816d137147ee02a8f0707ea03648fd52f1877e109294fd015253d4bbe14f8ebf053117e62fc8c5ea5bf00ac96a52cda5be312a015d289066e05641af858f0056077c0298247017603641628ea4a5130cdc0ac92cd06bd00ae19b815906be494493192ef00564a22977c3d725913dee2b68f7aa5db498434e52e982da36ea333c6670d394b5697492d4a5d74b241ac52e99b8e4b9e35092e58d0a1a2461c4f7b89de3dea96ad2e525a93dfe33f81a91b3e15942bc8589012a11ec0ed8f7f0046036405d52e5867a0cdc19592e5252a4b042cc8b2f17460e8463352c1a44a481c33986912582298a94ac337068a19fc0d48d9f0b124a52972ca8314de0e84565507795662b145558a6f240e166483b517f8c5645fa971ca5f047a2b1a95bc6030c5a4ada96ad2e325861be496a52e398023074971918b18094b8e60b8c1d03520e4c151929b0c5a306291ac1a124694b866198c672316311296fcc4725bb18b496dc38d25b30a8c94d46918d1e1a4458a51eb863247aa96bc0db0af94b567bb8c20a40f13b490352d38bea18ac95b44e389c6136c077528d82b24a32968cc2b1e5a26ca8c5c56d23154b3e33d84f524711e0e2d58782a31713bc8c552cd8a2613d494452b98c5a4ae271bce372446494a965c23d07f54a26123825725114b26123825700714b1e34c827d0b56106c2f852c5966629868f38a60a58706a41c752c19596479c59a52bf8d121a2c58852bd9e4e352458852bba04a133a95cc601256d48ae9158ac48ccf199c2dd52b79ab2) (ReplayFast.packedGroup 6 0xb4c00b80090e1e1ad4121859b0b714e06094812d0ac137be1c08deea6ff0714688537d985e26dc2978c1297430bfc1384b3f8ba64d22574cba1167e0eac574537b8c3a0b12741c4a71d054de60798078a6ef079c08186dca2f70c34164514f895e109a68bcb8d22f630e2688cd17037e34426f1c1c31bc536ce02080768e531c143944cb7a29e064c0c38dba991332240c981871b6532266448189196d4dd60918170a6e72ddc0ae53718246066a9b7c2330585362e25b855b1cf935fe6c584311afd4db625b8e7c9a9f061c6a7536b8a8e06d2829d053063d3ec617a8fb0a6d3146429f5367888a42729b2c03d00ed4d8e06b80eb09cd4d862568eb8a6bf26c44dd92ad13714d7604d8926a6ab007c9aa535b83fe06ca9acc20102f94d5e02d803907b64d027cac2f71f2936c610f82cd1b6105ee67a8cef02f633ca9aac03507e935966748ceb19e23594679502983ca40a40b74f9981160bc41668f98a6a70704022809ea6a3040c107534fa03e0b7c11a534d82fa1c4406b801f01094d2e25a83c708514d263a08415268f004400b8f9ca68b10b42675343878249da523c4a90c8d29162398564923f291c48f8d49148942ce02d90b304c9247e522891f148d4d0602d8264923f14d448f46678c02199a99fc1591f090f3e33d85610aca0f3c93b533d896e11e299dc15911e13dfe5248f7e8ec715cc0cd8fb70ec54ce613e86990b5217b299bc4770abd4cd6082849b1f314c4e2cc93130b754cce02d8c92a66314b46c1532f8bae17347694d7d85e635f2833c05f20cd4b0601f8121037e03ec0cd92c100ed4cb60f9851719454cae1e38f731c9216a4214532981260c2c0775327893e0ee42095325888a429a991c12103c6066a990c1e90da941c60978f509c3307cc8384e118c3a41126cdce191c22147c6cd531f8b46188298ec3691ce94c6e07e8078a63304ec7b84e258b523352661cdbd1c4a330a392c4a7043a1c9298bc45b0c3d4c5630e847a994b1a641c0913c8303060c0c08ca48753147c1d45313a53608dc15182e4a62301b403580690d324a9433e837ea61f0ae4752517199aa0ae490d4e0785ee381a0cec569033931de07b8c76898b03d4262502f824e3c72794c1ed1e5115be030856e9f8f01847e343af83ce0eba7a7c06122e11c962eb872504490ea60c3902f08623d9c7a78015000a0ea2986c04d1f05314e62983b4a61701647ba815ea61309548b7530780960212982d21721d54c0e02c83f2a6030cbc80852ff89da4bf60a18504a5f30c2476b50918b42424289dc341067e1a6489d90eaa5ef35cc66081831b753c4e07480eb0ca53be604880950ac933867898ef9086e338297ac6770cf204e2979c5a125c31a6413e9238a5bf041c05d52d798762f942958c1c8d9b03dc36652d58b4e092413a833f04690de633e867506f14b3613a8234910b14d429e8884a5833edc35e4d3d8d0a34f295cc52d17854ade2f28680a5670e744a05203a406140a952c6990be138de1f78e36a53f07dc0dd4e8583be076c0948e84a51701640b1523da5162ea2131c26324794a560ef81db029e4a528a6c2a705a945268a48c9b229a31e294ec40918754a560488038a35746ac1614c93812a324a50ec3a1073a287251dc1a71475368e18283090c41358660e86f91895353619b835a997b0a9c65e4c93878200e2640cc931ac232040c38d4c9947047c0b84c939946324c0c68da2994706040c18ca2833b12840ce528da01e2d8292dc0d725ad34f669e925a9e1f3c3c531528b96e60e5c59a520789f6069c6e99288a407481c90152898abe158423d81a71ec549960d18560a47b093c83b923ca4a31a647c686809ebf2e047af523d829e0d6a567c39d159d48d601f8076a4570efc83b5225970e0e745aa51fb86f647de09986809e1f319c1538b729dff3bfc6d48f0ea39310bc21e8cbaa373170c33e85a50b4e0d7c856c14f007141de19c833b007138de1ed8e36a0c349843504f8d867e3e32521c06b148539ae02a8e6a9f1b0d0401c431b86020c6a71bc1591c6d3d7e5a183ab15d938de87c835f067200e2491c15906c123d647a89229bc33c9401c81510a2530d605a849295a70e741d08ad297fb3ac41d98e2297970e5c4b146d780ca1b5a59ccb3907562b825c0c3a1073a2b725bbc12b025a1a02348c6850d21293e2d1912e9497132c3324a4380d20dd251dc4fb0ac128e634f8f8b2439267e15c899f03520e424cfc99f057202d412a82ea9393402437f499f8572264e2d186250c4224a625c8e7c9247293c5c348f596ee14b45bb853b12cd02c602980ba8057152405883dd005623d45e58f8b149523d62a4802b01620f748e48c328057152401580b107ba3b444c988f51252290c491899f147d248e2988922933f28e48dc8a3a932700ac768833d133e264a494c92913923e2c3028bbf0a6a25fa4e4cc390a622f8a494d2b3257224a24cfc54901620f744cf8be1186e14cc4dd499f8a9202c41ee802b1da20cf4966899f256e18b46e28bc0933f2f9461d8533137d23d619e928c816315240158ed1067a02c447a92e0816315240588b81149102c60158ed1067a02c44c9d2cd14c6462c52840b1805602c42a448f5932614b429d899e816302c419e89c91da24b3447a907723ee31a43018be4816302c45c0cb810a5a14ec4d292b91341)) (q (ReplayFast.packedGroup 6 0x20c23c3c02500321e1c6e6883d278e1eec3c788388f0f00943ca80190ff21fac3e093d122861e1a012c019005a00742a380250f223f140ae4025804a1e2c4188dcd108e17ec8488842804b151c01287890f230064047809103ae1e2c9db87950f221e723c4c019004a0e143c593b71062097c0e5c7df0bf64244047809103ae1f1c4728d530fb500963ca8019004a023c018801d005e072c3c48803252a1f223c4c1cb0f161e5400c8831004a023c018802d003a00bc3038789279d1e6612c878a8f131e241f187f08f1305643df41cb82760e143c5802d003a06f40cb815d02be097c1f481cb0f461e6404d87888f470fa42a393b70fea1e8c12f87d48f1720c43f78dcd107e1e2c3ec87a70c021ebc3e187c9032e1f5c09d88750feb081c0e347d78f161f643f78dcd107e20c43d386010f861f240cb801910ba3d841c0839710591f0e3f78019278d1e9e41890390f4d1e2e3f78dcd107e0064418808f01221f049e881d70f1621743fa86010f861f5c3d347f5811e02449e881d70f5e1f5c3e447ef8f2a20c440186010ff51f7e047809103ae1f243ef8d148f1720c4454860111411e1e3dc87870fde4f443e087f50f16024c04882071ab60e0c3eb920b0fd51f5e10393d10fae34523f9c3811f091f5e9e8809102860e1c6a8478f803237349e887d70f8220ec3c78143040e0e046ad47d79026205c42947bd8f7a1e8e437886310b220e415387a28f57023c0498f788f47025404780930122026c6948d0f08be065c422479d8ff21ee43f9880108be02540478091216e1e746f281c51a251e7604a808f012242dc6ab4795803220c43ce8795069200740168163011e02440eb87871b1d1e5641887a30c0e1e743eb87ab1b1e1efc0a083e30f291efe1f187be8fbb05046c747d78f3a20c43d1860100321e9c6c7808f012204ec0a081d70f851e7641887d7113e1e723ebc8310f46181c30087d70f4e14d445947d787c622143ca47ab80323f123d1c8310f5e1eac00c87a3011e024409d81d720391e8e6c788308033006441887af1e5a22ea00cc7d700321e449e988310c02181c3d187a711121f741ee88a08fbb49cc41847a387be1e5444383e910d222023c8c8311006180430387fb07be1fc200cc7d7040a20c400c88030c0217ec3fd87ff0b4244bc3e887ef0632406a00cc0dd01a608647da93d3040a006442e87d90f221e8c1a6832f065a20fc9e2882c8f4741f43d147d99062233c30088c88f231e44418845f0f46237447985f721be23a23d1c8310c0217ec46c90df11ad1e46418889b0c02225a00cc83127a6081400c87910f46216444d85fb113216848978c97123d1e8e9db883108be21bc47985fb11ca0ed42d08319225e1f723c8c83110c6233c2fd88cd0b4244bc64b87d880334edc3c88831012a024c04887a311e600642fd834d11ca0cb413e88288f4720c43d18d8f0f5714d445d47a390621f5c069820501be025404985fb0f460ed443685a1225e0ca43ea8ead1d2a0e0c15393c510711e8e32c91f306991e469e982050f221ebc3d187990f56117c83ec34d076a19bc32c8612a03b1ebc0a087c8a0370ed43f749038a86144a434c53b0df11f5e9e980dd01a6086480a813b02b220c43eb88690c021ebc467901d115121a63d388c9203a228242ec83110d2180443a47d7a7a603740698219202a056409d88310fae1e44431901d10b91f5e9e980dd01a6086480a813b02b24f5412f82051062240c4548c970fad240e80d839d192e240a80dc78920fa406a9eacdcd106220ec3c7901d107920fe418883f0c02211a44fc5350a76227a9e9c58921914f463e08025011e00c4016801d005e4f3e0af929502c54f1e012808f006200740179294906320c443d80930122482c9e3487f890648ca41bc381066a336240bc83710fe205a41bc813072e20da892c095012644929e6c59d0c564f2e1538614a79343843114813873a0e8440950c7893e431a9e3c84d073a242a6e1c6791b854f1619e9262a787025404986249063242c41883a110f5373604980911b991f7e3ef88f3054e211a87bcd8721ee124a8c0c2eb05da460484353c1806a13e49adc56526b6157a9dfc49308b643ea9ded3bb056a49a29ddc0390362495a9dcc5a3006a0ae41a28cd5217e0e4c25c81b108f14ede0498095217d4ed615c852127670bac08580b8a763094417243338c06434a09fc333027e0d329d7c5fb0cc13b660878ebe921b24ac4a3814712192ae62fb89b4956f3b6455b85fb157109be10e826ea75b19bc1a553ab80f6424e8499326a75314ec4984f4b9e964c9a248c491191d278e07c93270906278a9d3c1f119454e961149332a747120c81953a1927a08f44d8539f940605144e6539d981617dc608539b8a76266a7cac1051f290eb617f8369075a09c29ccc69906fd4e5e2d48620a72b39e41b48dbea7273bdc1bf531386264c4a9c8c5650f2e157a9c7c23d220d4e3615a8392a0e7008483940bd80a200e40a880bca5f312fc97c4e7f88e639fa9c5c1ff071d45fe2fe917ea7130fe42a183f4991b017c646538781fa4e1a198c33106994e1e08081051941323603080651919385607f80fb1c294e1602f80fd05e21b622a5c3b305ea152a9bfc037005e00a40109268a0a7414c82652df80924b7a452c0531149378e31686149a234dfc6f18d10a707) (q (ReplayFast.packedGroup 6 0x33a40fe81f919d633b404480fb0ee233dc3918b889a53129c24e84a319f233f467d8d1588961c82689c42b086e10f467c909d19f9344628f84169a1f061c479cb2d18d51b5e5968c6b11e6022467581f719da061c36b48f398d60c0c0f088f3030e33dc676828b050e07ec67a8d0319de340407e8659008212a4352911b20ce1da421b843d0c8a33e467e8cdd8b8a3d02479cc6b06061b5c67681f703f633ac68084a919ba0104677828511e603f467a4cdd83f63404254830300c207847df80fd17972e7467a46d79a0605ee5ce8bcb1a0a31ac07d81e101d603a467a83b319360d8c7ea87350e56103482a8385059634b432a865319e6179c306838719f205ec67586d703fe340264dcc6b07660bd407d883d19de010482982cb059a33cc1178d6d0dd60b1467c85c50c3a1cbc67d4bcb98d603ec5ce8cf50cb23f6c393883d1ffe41346774b9d851633da36bc0fb03c210dc28f84a50dae0bd41428cf497130a2c67a83b30647196419148f381120784479904896d728ac67c4b6581fe419a5afc5e716af12f421448f3808223ca5a6c11521692cf6146888519e92cb61478cf695d3161c68048998e3233fc0278d03021e021479f844919fa226467c4ad98b1a33f239bc30b19e6022c1838cf5061e341403082ef01da03a4082849d0cb61b7481a87371f6e1904322860f0d4a33ec680857d0a8e156c6758e3d070e067a139c1f100c20da456c8fe71ff6400c009827295b300340079146959f0bbc1838cf104420da451bc2731f56447218dc4a3063528c65008212945b04c48fb4a2b993233fa50fcfa500f1287667d934b19f128060c3889e93ff147c44f49cb886e340a4b7c49b1e91250e21580f119fa045c089844b19da31ac67f819300f9245e30e908a91e733dc1438cee91d318341644831906233ba472c067022203ba46ec385037a06ca46cc1e705ea1dc246bc08b05f63f9a467c0c5019a126424b849b093a33e467d8d011a0a02549a592f909ae33d2466c6e71c71232667b836f19d122ee0978178916710bc68148a98ba6340a450c0410e5d227e0bf8ce8913703fc03c48998032043c44080670932019444d8011002e0ee467d889f113212e445085d319e20c3c07781e10a36225a450c10f1102019c24c84170a3214546748d0103f23bdc7ec92f919d60c3c67a81ed19e2041489a489b9136227e6828203112d226e08788810932226420a84130ba6146428a8cf119d2340418781f9097e3f6244ccfe30ea6220424c8887112f33d4444c29719ed221e082865d09a922161018d02910310c42168c6b0e3233fa43ac2cd064121be1b78cf68e930ee47dd87491fc6383421b886d9e7e31aa434c1f719d9218e3908cf890bb018c36e8f9d0e9a005c2334859811645f2429c105060210c4741484789164d82422c0191a05210e2ad8f728faf173420187d690630a5467b44fd83ea07b4680855b19d5100e001800f0805135e2e281fb097601b42f38cf11a060bcc00c84d70d5203bc67e810f18d610f42ee8cfb09fa1c822eec08d092e3f2a27ecd0319fa043c635843d0bce33c40fd84fd083600642ee85c500da20c41b18ba11f721aec03c803b02f204cc92844d79a06179c67882f30b8a0c343258cf30116088417c8f9d0e2e1d5c26b858719fa20fe24b872119f5135e215858719fa197424b84d719f612048e6455783e23bdc67444fd877e179c67484fd24ee444c306861d1ac913f62f38cf100da340c00c92f919ea0bcc240848b19fa041432e81f1012a01b42f38cf11c5a0f040fd84b70aae33ac2ad911308fe13f4325872d01de043c63545578bce33c471683c103f612dc0ca855709fa20c493b861d19e6482c1c38b4c8aaf1cb46358449084113f685385dd00da0f0404a83e107ba20c492881330aae13f2418c17f13fe04c41db472d99d23a3c83f42038b9610bc32d81050932080c20a8fe30e59080e32d8105085e1264101872d8ea61352101c0170012196c17b81050e5a0c8416585cb085e12647ff900300f242a46358cf1051233bc1668cf30d661834101876f0e9e1352396c42f0cb6041424c88310e5920ee67a82f7020a10c47418cf1107620f61438cf6907733d4218865b093204146778041107301e436288318eae1352416c22519f120a61718e6a902f34446aa48019002200c40983672479204e5748b6b072e2cb2401cb27173a0e5c5b248019ebe1fec1b387ff8ffe2b9c1d58b3c8fff0e841ce8ad68ff72ba41d0839d15b11fe63fc8a1f145a0eac51b47f9943a28ac1cb8a308fe31efc5e5896e8f7f1efc4a947ef9c46326c0c58d9c8fd73d7c91e47df81f63ff20b9c1e50a3205ca3edc499085a13523ecc0f31eb51f5e1808fca8fab03fc21d84d520be01da3e8d02509a11f2639e8f4f0f8f005420947c3922e28040a289ca8f7f4acc4a147bd826a06ca3ddc113260d1ee61d08ace8f5f2c3c5ab839717111e9e5af8b17072e2e423d1c04f01091e7641383f08f330924669479599ba10dc77a47918b3a40123c7c15920291e2e2db86728f1309f414f47878f7a1f520e5c09b054e349a012c29308b10066418808f012200643ca878b276e00943c381cb0ff2200c40093d10bf6075c3ff87b90b42345489782a70fa1072e012878b003220c40e593d10f32233c2fd916f1199072e3c5825f0f0e0e149db80190396) (ReplayFast.packedGroup 6 0x19c0618d03003210cc077888919ea04040b9830f061a33c467981e70766174c17c87130e0a084a0b9cd0319f234142e58cf500ce044c061801901de05cc994828904f633cc1738cef059a28f20b9cd0319f234142e585ef12f5033e7a78412818f3e843d040c3819e31ac061842b02e6031c67c40cf8186033c67e817319f203ac21d8a2a8187033c67e83650186126c680817b0a3631aa0bdc0cf19fa030c24b8cfb02e633e40bd8cff041b113c390417b82f633c40678cfd0186126c680820119d20da40fd8ced03fe38f41b2818916d640a2063c0eb01ae2e22061c0cf19fa0d94106842718d6031c2e88ced02e633e40bd8cf100c6078407580d705fe1b643828ad919d22dac10980c3089e2e26210802301092dae1d988968187030c67f4ad982f633c40678cfd06ca031c0f082ff214921b60c48cfe818f033c67e836502e633e40bd8cf101d6023404480c719f633ac1e381fd03fe33a468082730a2e10842278cfe884f174467680cf19fa0d940bd8cf1084e0224001800d19d607f467481871af60492213c0cf19fa0d94106817b19e2078421346bf8eae133a2e8c0cf19fa0d94106817b19e2078444c81f718d633ac044842785fe3f2a1b2c0ff02060d92106c5c502e633e41068c6b089205cc67c80eb084d08362e2817319f203ac2e8820d084d17460bd83bd85fe33c2106c20d19fe2e246818d3f00062daa106c173088e33e20b9c17b19e205cc67482ff019e33f40fc8ced02060834635843109321aac2eb8d0501d603a42e28654841b05ec6788063019e33f40b98ce903f233b4081849903fa33ac04481e105fe3f9c80183bd041a0d8c9a643bd819e33f424c817319d207f4675808903c205ec678806303f233b408182ff1fce3f8c1008d0101d603a4215845519fe145420b8eef0b8a195468240c38186344c6824173819e33f424c817b19e2018c0f0817319fe0ef467681030ba2147c68081ff19d638f417f836901123f9c7e39003030e31ac22a820d82f633c406b8ebf041917460678cfd077a33b424c810302f633c417f88a904e50ef60678cfd093205ec678889903ee07ec6358ceb1a0203fc28f8ff082e7033c67e849902f633c428c817319da22640fb8c6b19d603fc7f841738a32033c67e842d093205ec678806303c2040c0c481730de23f343a187570ebe104c20b8eef0fb615040088fe705e64eba0b9c18902f633c41b48172819f033c436420d98ea33ba067cd0302f633c406780fb19da07e40fb8ce919d60da410685d1077a1bbc7b380071f421b0435f85c51741083606780fb19da16345c440cf819e05ec67881e1041a33e42e9843705fe4d22106c17b19e2033c0f08d1519f602346a88d5315b22e246828d5519d248dc01a820d19ed355617f83691f9217148134d539a2a33ec04680cf01d628ac69fc17b19e2146c680843f1a7d354668a8cfb011a05ec678851b1a02033c215844b171234fe03e8fff1db93456222872096d72e240bd8cf100c607847df808919d607f439647d786021f5a36bc5a90c3a17b2067c0eb01ae031428d8d01094233ec067842b073f122c27340cf819e3414062851b1a02129467c839f0d76128467d807d1a2a2e2228dc17b19e2078428d40cf818a033c0bd8cf103c212a46948d0104021cb21cfcfb90de6033c0bd8cf1073e171417c90a904e233cc10d80130dae21a61b48ce88daf078407580e903fa08046758d01094233ec1e3861d059211fc1c290e6873f03140bd8cf103c20e7c680851b840207ec6748db919d90e7e250934b19f505ee0f0817b073e33b444c81f903ee07ec6358e8f19d6340456c80891a0a33dc14582871a0633d467780fd05ea010428d85c9887a17221cfc8f302f607840c38ad9171203ec6748d0519ee07f41008287051633ac6808d0319de33d417a808900820e7c28dccfd0a3633e421b84a520cd146e2f3844b229d0e7e02f843d0936146a0bdcbcb02f60dbe08080fd06cb33b444c8c6a82f72dac0f080e919ee0a3c1438c6b1a0633bc02f886906ca1b0c680872b05ea3bb467d817b19d207e467683b31a7e41541918cf305963414117937a82f733dc14782f518d621a4361872b1a060d946808fff00be0dbc1438cef16d61bcc7e086d702f6341467681f7073e38f418f8ccb059a33e46b68cf2873f07840fc81f70ba233a46758e3d073e0e5c0b88089033e15ac7f34b6b8d7621a4479432385ee0c8a434cd03179603ac07e807d087e10dc5b5436f907a0dba35fc07500f603fc21b8cfd1e8233e21b7ccef06de2f2a2e8c1f903ee33a479b8cea86df2cb4635804106c603f467b836f1a0633a435f817b10d233aa2e4c49b20cd0eee3788743082d0d9610081fb19d205ec67640c399fe2e2463581e101d603a444c8ced031233a467b81fd051e0a5c14a8ceb19e2340c67a8cef0112018c17f821d0766040446c8f9d01863e6481a87230b8a17442e4836519e61d1c7ed865d0ca21bd4339860d19f60eec24484649a2707e46768cf7032631ac0fe8ceb0112080468081e10952340c1478297052a33c467a8cef0b9a483a5c4ccff1d1e064c0fc8cec95b32e2456c8d02971312a46948d0104023a3a56cc1e1171233c418085cd1a2633a4747818719da07dc675808906d23f2407f8ad89a270c040f081f919da03ec68987d69713017c0f086d70606)))) (q (q (ReplayFast.packedGroup 6 0x20b40cf83bd0116151c32085e119e20da42b78d01006a10a42e2831b0f42341438984d70e6610346764641897612d4680854d19f5178604583bd09b233a40f88061054620c47828769006a217468286cf0b8a17847248d0319f6196430786408d9f136467481f100c20ef47f38fff006a108c2158cf7051e0a1c63586cf19dd20c601a8495106221762f384289063125468284a3265633ea416c4d919d207c40458061077a1bdc7de8fff0db21dd4678882d061e341424e8cfd1a52125426c80351d6e1084635842b1d1e01f2416c495006a009c01680c301de10a42f38d05093a250c21047758dee400c110875d86d209aa26cc035105a3414418877509b220b4682830f19e20c346798221077a1d7445490a88ebb13644168d05061e33c4031812f19d60c34679838704420c2467a836f0eba03b404483bd023a00d438790031fd63edc7f382af033e127c306885c906313644168d05061e33c41868cf304420c2467a836f01da04bc675813302620ef42e283b719f2291c81b90a8905b13644188cf5060a0c1c6798cf110de1c3c41685c505f120b6437870f09b220c467a830719e20c146798221105a136407689cb806a10a2437c12f19d613644188cf5060a33cc1c3830719e208843ae80ed077a047401a8feb1f6e0abc0cf860d0c1e21762a3847f19f520c642e8cf9106233c426c80ed006a09ec214485d906233c442e8c6b00be04bc67584d9061633cc1b7875d01b202241de811d0186129c80b8e8d0e5606f443783b3043233b2437c36f0646340a42ec12f19d613644188cf1061633cc1c3889919da0ecc1b78db1051233ba418c36f0eba04bc675808910de3404254885d18d628741b78830922f0dbc2eb8831a2be20c23ebc7d71a0523a603e842b084121be437849d094e33f49928cf890df018c1b7875d025e33ac04483bd202e1cac42e8c6b113233b47ed86591a0521763ae812f19d602241de84d901da00d4061885d19f2175c6908fc890bb10a421085c508563f2a3aec12f03da33aa3a5c8811d0631aa358c495023a00cc25e84bf097233e46808cfb0a9a3fd41dc88e889b31ac46788063025e33ac0448131077a047401981ed09b21c7c3a58fbd10ba125425e84bf09721b7467c8d0119f61d342a68ff507720e1c3ae846690bb1d2c7de84d90e3e04bc67581ed0d6233c4044813302620ef401980c3139617141db8cf9148e33cc43789170c1a18746808cfb094a153442e4a4783da0ef408e803504420e1c42c82f9033e127c387854719f63fac23f860d055d245e48b886e9397195426c48a18ac211fa3bacb5719f11d2e26c871f025e33ac0f686b119e2018c044813302620ef436c874b0932125c67c8cfb076e4d2a3a5c035026204cc26c86c1025e33ac0f68089077a1ac467880630e3e1b64016802701861254077871300661d2c67c849f19f619542e282f919e61874437474b876e250c893471f804e00b406180f106ca03bc2598cfc89b304bc67581ed0d6233c409883bd004e00b401980c31a0a1364078836501de33f425784b1095a33e46808cfb0bae1a942a6871f0eea1d2c5238fbb0ebb18344378cf28e3f0d9467e84b11a0212b467d854d018a1d742ba44d99a0a1c7c0978ceb01120ef40f686b119e2018c45090170ed2272c68084d9143b173468144d98d4a0ef4523860d09b1272e4508035219a33e49ac86b119e2175c0978ceb01120ef40f68c729143129c2518a1c8e3f030c38f869902f913660978ceb03da1ac4678806302620ef401984d88e3f1714682812f19d607b43588cf100c604cc09883bd00661a042d484d990de33cc11083870e3e0abc3078cfb10b200d4013802d0186125424e84a708f633f467c84d921291c7e04483bd023a1c7c7f58fbd206a067c25384a30a8e33e47b98cfa90df0e3c16446b190de1ac23a4c5cb1a051ac6099813100660a0c3588cf90bd317842f486808d6304cc09880330506177c68285c5025e33ac1de83fd13962cb463587490d6207bc68084b7096233ec67e88a110751d26253811d00660d9467e84ad096233ec6808d030772153421b84150e921cec6798fb70e8e3fd4474c467070a23a2358c5df165a31ac68284a70b8a022435849cb826604c401982830bbe3414013802d018603bc4e58c6b167a044c67e49cb805a009c06180ef01e204cc09880330506177c68284a70b8a04bc6758089077a354c358c9cb0d61354e0168027018603bc0f781e31a0233b408b8ed71075343e70c816f02ea340428c8cff0b06343c6764d5199fa045c0898ced18d6061c21b807c877b0ef45ce82f519e9228667c8283050a17149148cef18d622846814b5f806a2d7a69fc1751ed24c9a2efc5df256d344e2be8d0098eb07cc0f78ce919d604bc5d0c0c302f12e260f4896e805300cc061889f0b8a00a413b8cf0805307c41b2821b005e00a406183011712022c0468cf319f60c1411484b519de23940778c6b022a33b485481871f721aec8264b89860212741b2821b1f3928de180851f0bae28da5b5c49d094e128c67e8cf919f602547b74ad98b8a179c3bf8cf8947b12741818fe69457125c2674889897a030c184884511c91c5e18490128ba303ec28dc19300ed109e38b8fb90e861aec20a800900f50b9e04582cd1f2d05ce0b9817b8afe33fa0b9c1130962429c67c889919da) (ReplayFast.packedGroup 6 0x1ac61b7847f89b233a40f9812519f2147c1de84199152089218dc4b90c3a0b240d8847e844b1d049a38418833f067c1128d05063633c426c8ce903d602240928cf9077a0474013802d01860c2438f86b101de239408a811918d633b467e818709320da47e346b1844a341426c8ce903d602240928cf900c20ef424a84b9097e12cc36e8cfb1a0233f43a183b90a3e22cc20944678c3a11fa0cfc4d919d20c6c678836919ea067c1b782251a0a0c6c67884d919d207ac044812519f201841de8027005a00cc0618775206a3fc43bd87331f6e1d1c28f8cf3070a340435882c901de183430e8cfb0772119c3d0c54724b51dd60928cf909b233a4013802d0186125424c80ef19fa044c08b8c6b0f0233b20cfc36f044a341418d8cf109b233a40f5812519f20ef408e80c301da0c346798369070e1dd43bd819f094a151c6894225863633c426c8ce9044a33d41b783690f410896112812519f20c6c67885d709b233a41828cf304422b3c1b48a370a321e846808cff10870d942bf8cfc844b049467c831b19e2175c26c8ce9044a20c61b4850c844b049467c84a7063633c42eb84d919d207ac0448061077a405c36e8fa10e861e844188cf5122e08946358017000e10640b68fbe90631364674831b19e233dc0928cf9094e07ac1de808900c2405c7d085d7052244b467747a1824a33e425384d919d207ac1de8089063633c42eb8fc88a1b049467c84d919d20474013802d018603c41b280ef19fa12c42568d010a1a33ea18dc12519f21364674811d004e00b401980c306361e84078836506de33f467a830721061c5c84f8283095a3414680836319f6340c2e5850c8f43065418d87a109b233a40f58089024a33e41de88311a0a33dc1478d0318d6172c82e48318112136467481eb077a01840ca831b0f421b647b3812519f20474019830f05060d8c68747a1824a33e426c8027005a00cc0618495094e12946828d01061e0a0c0778341027213ec92d431b8636340a399c12519f21364674808903d604741de8ffb0a3233fc28f8d0100c21cca3bdc12519f21364674808903d604741de8ffb0a3233fc28f8d0100c20e1c399c3af09af160c676431b832a049467c84d919d2009c01680c306360c3c38f84d7092a12640778cfd022e354408c811319da1aec67a8c6b1f8209b40c383631935135e26c8125032a0c6c187871f0b8a136467481eb0112049467c83bd19ee0a3c82e8c6a86374bd48fa85eb0cf604e2092c4d919d201841de812509ae171418d877b19e2179c6828d030e6633ac04481eb0f42405c3958769173a33d432c8323105b0e8432247a189ae1dec678827b004e00b406180f106ca03bc2578cfc8e6704d409b85e886370c6c635812509b233a41b4840d965a33c218dc12506c61364674803306363a3c6948d051cce1cca18dc31b018a125401a88e88637049426c8ce9063633f42068732863700d424a8421024a340c39a8cf509ca1b0c39580c5092a135c092802701861dec67885e7265234146798323072e0c6a3bdc12509b221a239ac4d919d200b4061873489af00d426b84288e6b0464841873386d233c2367c3bd0dd633cc045906689af04941b184d919d20ef408e8035006603b424a84bb096a12bc25e82831a0233ec67e8d0519e207cc04683650d9e1cf42128ce90856135c3eb8c6a8d9f136467484bb1a0200d428b8425088e33fa092c4d919d20ef408e8035024a125425d84b5095e340467d8cfd03e602341b28ffb0a2e33fc367844708491b3e09284bb1a021364674849503e612bc67e8365077a12d467d808d00c21b743ab84bd1a0a036c00f841d010a31ac681843d0c83195c26a4125806a108426c842b0c823d9c360844918d61b3c678812519ea1ccc2238e8e8e670dbc03e440d893a1032092c0c3024a0c1c5b5840c8d9f112463586411ece1b043778fa108560ef439886cf19ea031409246cf88560ef436780788e634c6c367c00704d5190626c8ce9023a07c40b784d718d6326474745e188063f2226bc899089e21b4676412589b233a403083bd023a00d42f08309060e0c146828cf119e607c404584d71fce0d9467e84210896340c2e687a11f4211343778c6b1d1e049231fcfab0f41178626c8ce9077a0474013802d018603bc7b788e501e2045467e8c6b19da061c0f2816f1f8e3d9c00186c100ee0ec621e8d0286370c6c67a83b10adf2e74678440d96be34121d8c4d919d207c40458061077a0da41d88495097612f436c8d011a0a1ccc83443b189b233a41b48221063633d40f8808b00c20ef401a8027005a030c26b871d0e623f9c15783b10c7e3414184888901de31ac08a8ced030e3ea218dc4d919d207c40458061077a00d42b78cfb063633c41b485e109ae1cc47f3840d092e12846768ae919f9178624a84bb097a3c1468086411a090c6e18d8ceb026e04d426c8ce903e2018401985e90bc203b424a84bb097a0a0c7828d011a0a0d8c320c73520d1178618d8ceb026a04dc2f489ca8adf0c6c6758137026a00d425a856f19e217a4214456f896a0c6c67584d919d207c40458061077a047401a822106d2135c38e87311fce0abc1d8860d10863cec68087130ae23d9c3bd44d7a00641943d0431b89b233a40f882a3023a0654416819f0a8e19042f0831b19f63dcc3068d648637047426c8ce903e2)) (q (ReplayFast.packedGroup 6 0x30c0768495089e11fc67c8f6f097612d467e8d0119f610f40fa85dc88ff10dc355444f819231ac13880c4884f00640648c6b018605d41848cfd01de0d9424a84bd097212fc67c8cfb1a0241b40468fe30e5e010467782851dba33c2206c3bf007103260648896844b0d8c1b4889e8193032479f8cfc8193103406380c3044a0bcc1b78d03113233b40f280c919f212642178b3e8193226467681e505e6018c681865d06de03242138cff089e20fc80b872b1fb5109e064889919da079417980631a0619741b7843912de3404106c449214d03261798d03011a03240078cfb078e12d41068cff0872221c3a9900320ca42a2106c08d041a33ea173c4b906122392133cd05097233ec25f8d0111660ee4046806506ca12541338227045e33bc67982f103ea0b9c80b8fe70cba41047f18e1f08261054308851d0bb5106667a865d06de12f425a8d0519f61064113822f19de3a246794419896a33ec25d8d01097a34141b780c703ea23cc18dc43d011a0bdc24a906700760efc7b1430589763f820bdc2f306de031c0618fff200601f4398817b1d1d09ce67481f10e5908960bc8ce8818b0314674801906de33d41b28cfd018601bc03d8f6f19f210dc07d8ced0b0e340428f879f09ba25d2062c0fb19da0d941128cfc80f731ac07d8ced06de33d41b28cfd018a031c0618309060e0c146828cf119e6173417c807b19f210dc2138179044901ee635807b04e3031c5d0407b81f633b41b28cfd19d201ec112c58d1d1d01ee1b78cf5060e33c41b483091a0a17341828cf305f23ee435d87131ece0d9467e80c102de001403d842b2139067e0f48eec82f70d8c0bf417582321c5a0b5cced18d6061c0b580c5019a01ac0b9c5f319e105ae42280c302d60c2484f416b99da31ac67a8125030e031406684950f0233c41d9816b06c615fc814821319fe195400287030bce3ffc67c8e410ba105ae6358125030e326c6814125861e1e0467840c7818600b4013803509b233a40928cf9033e33ac0638495094e129424f84991a0a340467d8cfd0ab611e42c38ced0afe138c26f8cff061e0c240c48cf119ea05cc3c08c6a818f067c67584d919d20ef408e8027005a030c23f8d0102f6031c0ba8d05063612fc077816b19fa045c85d811319da33d46358187199d05ae063847f1a0214340bd816b19e2049467c84d919d20ef41128ced03ca1062112c12519f205ac6788881005a009c0ba8d0508fe340497c8cf5113231ac4548d7c82eb031c23f8d01004e067c675817519ea42ec67e812519f205ac67885d70a1a05ec26c8ce9077a08940f28ced11321d2a0bac12519f205ac67885d708fe3404063850d02f6136467483bd004e00b411281e519da22643548c6b10a633f2063c17b02d633c40928cf909b233a41de80c704e609c468240c781da05ec0b58cf1024a33e426c8ce9023a03041b2836f19fa33d439a8309060a05d46828cf30dde175c063427382f605ac67884d919d20ef408e830d19e607c41b4909684e3175c139417b88fe34040928cf909b233a428c8cff1086049467c84d919d2146467f847f1a021c7c0928cf909b233a40b58cf106d205ec1388d05063622a41de816b1f9233c2138c17b02d633c40928cf9077a175c7e4847f1a02067c6758027005a030c0468cfb096e156c92d80ee82f711fc680819f19d6030c076817b011a33ec2ad857c82f705ac67884d919d201841de8fe7200605ec682830d1e7633ca0bdc12519f20ef42eb827082d711fc680816b061633cc1878d0501160ef41838cf506de1364674806103e21b743a6817b01da030c2be417b833e33ac0928cf90a8e156c7dd8cfa82d711fc680819f19d604dc09a84d919d20ef408e80330a1a05ac0bd8d050bbe0c6c141836303e23fea0bdc17b0d9e31ac0928cf9173a20ea0b5c17b08fe34040928cf909b233a428c8cff0d6205ac68286cf18d6061c26b416b89b233a4358816b02da11fc680850d024a33e403083bd023a0c6c36c8f671a1d1ac60bd847f1a0214340cf8ceb026e04d426c8ce9077a047401986b118d6226467681e50d9e34142ef831b05060d8c7e346cf824a2cf467c46b1824a33e426c8ce90a3233fc0bd847f1a0214341de811d00661b3c358871f83ca135a367c12519f210c423f8d01033e33ac01a808d000633ec03b84b70ab611e436284810d7d1ac60308fc70dba41241b1874300120a0c2e2877e82f711fc680850d024a33e426c8ce9004e00b40618cfd0d5212c467680ef03ca044c63581870d6214640bd46b188fe34040cf8ceb09b233a41de811d0e7a023467d863f8ab63cf2286c027005a030c078836501de12c467e447f88fe33c40928cf9004e00b4061863f0d6203c41b2836f19fa33d438b83071a0a1d2428646b1824a33e408e84d919d218fc70c8fcd08fe33c40f9851f00c20ef47fd88d719e60c2c18d8d050d4a231231fc47f19e2136467481f3024a33e428f83bd06c62e7467a8cf706de0a3c143863f18d633bc02080790d8a1b3c83387430b8a459a31fc28f1a0610dc635447f8d6233d40928cf90e3e34142eb863f09b233a4418847e8c7f049467c84d919d204741828cf306d218fc70c471f8d6233d426c8ce903e6049467c851f077a0474184871f20f60c6e0cf8ceb006a00cc045808d19e60c6c67d47418c3a45ea399c5d70449) (q (ReplayFast.packedGroup 6 0x413409286bb0d861ce43b7872b15b234146818659105a381a038c0c918d609c467481f1005203c406380c3030e0ecc82686c10e0a28c2007c27119d207c401480f101aa032463580c706c6003c6788071011602340068cf319f608bc9998cef0406045c67681870249080e063808b19e608bc0468cfb005203549998cef001a000c1b1827119d207c407880db019231ac2618b9d02360494747817b0d763f0464c8cf91c32160c680417b819231ac01480f1076201e2092c16f1f4e4132038c36304e233a40f8802901e20324635805f0ee23f9c37f8fcd00e201ee1388ce903e200a407880c918d6017c06380c319fa045c08c8ced19ea09b41d983af19d623743ef407184e233a40f880c918d600a407880d501a6031c67b836b06e201c467780410762419a038c2271199003e1388ce903e200a407880c918d617cc1b1827119d207c401480f101b603246358e8f030e33b408b811519ea326467c84310406000c0078ea9263500a6135812519e6024c03d826719f201b4014807119e20bcc0648c6b06de017c06183bf02f63f9c0468cfb096a03bc1868d0504421714201822588561c82110c07119e228743e2417b84ce33e40bd842102f6099c67c84b519f6023421285c5044904960928cfd00f6099c67c802900e233c417980c918d60dbc02f808b044221647828fe70b8a41043b483bf02f6361c8938cfb1a0a183c32d8f95055e0e74321417b819231ac014807119e2099c67c842b088e05ea092c07b04ce33e4036802900e233c4179836f018612bc0928d03003203bc1868cf304d6337442c426b83da155c675412584e6049467d808d044a099c67c826b0b8a453a112c07b005201c467882f306de031c06182251f9109ce0fa81e71a02161c676426b9a0a099c67c807b005201c467882f3019231ac1b7842b089605ec3eb8d030e4e1dcc32c85cd06460e94322412584ce33e49a580710186099c67c806d1f9e00a41898d05062201ec67882f3019231ac1b780c7024a10ac86a827302fe1f5c34c84fd0dae3dca092c26710c501ee014807119e20bcc1b780c918d609c4139827119d2099c67c806d0052032463580c31a5234141358d010936128467e8cfb1f9e049403d426b84ce38b467c4267818e030c13580cd02f2099a135c0c918d600a41b7807119e20bcc454847f1a05099e1338cfd005201c467882f3019231ac1b78ce90502171417c8d051a0611fc252826a85f30324635802900e233c4674826719fa0bcc1b78e83094e1ccc21a851f19fe15fc680428199d200a40388cf105e60324635836f00be0a0468285d7094e1ccc3e28f9d1f921dc4003816d18f50a06674826719fa00a40388cf1019231ac68185d3086e1f146be904b04d734042c3816a84cf00a40388cf105e60324635836f0862126445486aa8407017c3b88fe720ce420435d9003000e01f40b6826a80e300a418980c918d6080c1878d0500e233f4133883b19f1099e1408203061e3414014807119fa0c2c67982ef06de03246358d03087a0be413d8cef1b0e099a140c203061e3414014807119fa0c2c679808b05de037c035836f019231ac06380c308560be46778227110a33e468183011a020c142e2828102fe33a40f887368603032463580c703ea172401d840c85f3022c02f8041059a087c03c86bb0d8640243958e1f20560c0418f839b0c5e1dc2038c203061633cc1878d0500520dbc6818659107a33bc038860d0c1e211c67d4267844e03246358203061633cc1878d0501be01ac0638cfb0c1e016c01c83bf078a33e431384370b9609ec5e9420380d6030c1018cfd1f9e33ec17c826719f10be61018cfd00d6030c25782f884cf080c67e806b0186099c68084b105f321140774267840633f40358d030052032463580c3003203bc2598d050b960bdc63a9050840701ac0148313019231ac0618d03003210f407782f9083233e41018d0504ce12fc25c82831a0233ec1b181f51192147c69f9327000a1d0c362826e85f303246358d0300520dbc06380c3060e33e42f384bb096a34146808cfb04fa09dc0bf82f906350c1e2e28495019231ac21e80290406341425c8cfb20da3f8c3a9888686030bc443a42f983e633a2014c02919e909be218889a8053340c2b780290032030c2e685d31a0a33e4062c3091fa500a6014806900d633a467882f9018a0da441240c580520324635806d19f210dc0358cf100d203141b1826f19de0a4467b426f84de010450f42f980520324635806b19e201b467c8069018a33a406380c326220bfc13981f108fe17cc24c8a0119fa01ee2c68cec8053109c6828019019231ac0618423005233c42f78301089e421c0778cf300f6022c17c90031f721aec183807d04e233a474781f106d234a42f04307819231ac21f8cff1c5a34a476e8d008053108c2138d050032032463580c70186420c0148cf904fa0a1467784d702fe0312014c495060e006406380c31ede107c67e836500763d8c13f802886cb032463583070032030c7b78cfd087a195c1b288388847108c2b744d7819231ac21b8041092a031c061872f00f233ec35d84b70e72340420b8d11119227fa211c4271a0a00640648c6b01860c04227908701de33cc03d82f91f721aec2118cf9094e11fa211c6db019231ac03e82711d1e0efc2238422889f0c0400c80c918d6) (ReplayFast.packedGroup 6 0x3f924e7c68109f713ec27c80389397127432d84d4931b168c43185f8931708bc25c8cd492df14f429889a092ab2dbc4a1cba5073a31a249cc93903c607ac6cb49399bbe364a499c5b1056e1882492c2b905d1245e2968bbc91e712e498a48e9836213ec09c48e5812638ba369c0890da5216628b8732833f125c081819f1f35210e42c884313cd237602783f891af3bac9978e78919f2ab42968aa291933fa461b48b3916623244a8852d12912326297853b162922ce4a38b030a6a2c32454cf0d0cb23b0a44fcc6318d217d462d489b807e03ec0c680748c8b022c1788fe68c871914321489988c6422499347978cfe13d427b92c91a6115662ac87970a25225e33c867d0bd922267458492910b0adc2d892cc91030adc11a487588e60ffa437c7b9169521b625c847890d300d4011816490c7192c1ff485da42a43aa42cc843139d1ca6122825300710c7e080831f0e52084a421c84313de0eac4e842cd859a26340a3893290a728343018a14908b21149cf814302822a82422c9971236051c49e4843873a0e5c4f0483f865e421241ecd630302369217dc2ff05f63992401c6eb05060c3c98f47ff8ffe200a119c67d0cf219fc119911122f617b2291c4ef0ada148a41dc68b0d0a2c5a34bc6910d2e2cd22cfc1e30b3d12c60f184b08ebb0bfc3ae4839894a34423edc1030fb520c623793c0905b022c9c2482581ea4d4a3b7c0330edd00ae2da802a8a9316d42a446cd83da1b32231c49f08c50b9e04a82e68fe3046427847ef81fa38523efc0f326c91f5e01e93788f8b12e470847c3830a4cb23dfc1bf264512460359328877b073c1de410d821a12423c0c06726191dfe1a192668ef701947944775868247ea3b7c01f240d1da600f8f908ecf1a1490e474d8be624923a5c33f24451d26390909d09251cf60848c8e80bb042402e473780ae3e0a2cfc0f50b3d1cd602c815c8e6707ac9ba4731889a1eea397c0550782123c1fa439f895a0e7a396c30d0c3a32d2393c1f50d4a402a391c15702a21e0a36dc6db15891c7e31492448e2f18c432f4713845245ea387c27f04691bbe0cb85508db72a9c34486a10a6a24e236bc4bf0ca51b3e3018f1e8d8713ac97e46b18a6a4ba2355c143221d1aa6375838c8c8b191462f863b18c91916316863118b9190e6318c690c56319a031c21d00c60b4c02280870e1e4e0c36486b50d5a430409f82408c5f026c16d4611835249ba1a3c131068d183e239939109f601640af4609980614ec4d245f98c4a187c186865484e718c413945f38be614c44c545f38be614d429d8bae8be725cc29689748bc3022c80645dd858208d22ebce051b56061c65645c9a75a16ea2b7c45b1ad1155e301860117c9143629a888289fb061c0c48c6e89b3079410744d7831e4d42258c18d258112be036922a837306cc0dc81ff0abd0f2e1e5842089470084019815e88ff0364879444f806600dc9358d8907ed112e0aa814f0f05109e02c90ce88471f0c2118143028e24da211c99102822a7220fc39707562df220cc1db00a20762206c05700a60772203c08d218d100e09481b4877b04a40fb81b48763014405c43af86761c421d4c4fb09f2093a1b8d0770d010dbe5698ae286cb189417584b9224101ee03d8d0906ca18142ff8c4c86cb34241b28c5686d715ec93243658b6a34242fc42c7806e0b0c163830d0c9d0c8e2d8820286430ae4175431b82160a7a188c2511bdd0c1e3409399026605e2182c03500460572166c2cd13fa050454c42cd828605144e340c7818e34bc69182cd1a550c0650a8141158d0be63188dc485e74bdc1798d470322322a179c18b030a31e2140c08705e20b3c7cb42738bea197a138c6c70d761c8c3be937909960c82137ccb70fdd09b619d814f1b8109ae19691d519a5099e29a8d8284bb18142df422f85721892113c3d7007216c416082028443016c007420388e618920bdc25d02b60d7a0b9c2070632384c70d860f1c1105ae1eb8038824b126c0fa8770822f05848a440cd80ce11546f040c98f7e1fc41d083ab12a9031e0638e9705a23942063c2d3059e3932061c103080d01ee5e48ea719222f82039c055192501c632686550972189201dc0fb075100a623683fe801b0ef401480d5001a00ec46781168077003406480730052046c01d8cfb00e2345467c403b84e233a406484a3094200ea039c00d019a09c4674802901e203246358119022a33f46768073030e05ca039c07119f2126c24e8d011a0a179c182407184e233a401480c90932129c2528cfd022e00ee682816b1a01003e19b835e801b09c4674802901e2032463581f1001a33d408a8ced030e05cc5e5800d805203c40648c6b00be09c467481f1001a3f9c8018fcd0ee21bfc35d80db001e33c41b485f31f921cc403d85c500e609bc7f08cf8801f003c1388ce903e2032463580710076010467782270052036406a80d3019231ac06382830b8a00e464983bf19f633e48288d0280e3003c1388ce903e20324635805f005203c400687710d76031c0618fbf140233b40bd8116801b00a406a80c7011602346798cfb001a4e94677400d8626032411b829b0052003c0388ced022e0324635808b19e6000c1388ce901e21bac2e2800d0316340c32e843d00f21b0c3b386091e4e20aa006c5c5019231ac008800d04e233a40f8802901e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf941ee83d300722a9c2d4876e99af26bc7968c2699ab0bd40924ccf8282266a1bdc12706f532de2759168994b04a40af4c9fa2e62efa3cbc78f0f2d326e0ac878f1935324605a81da8f171e2c8074c8b991625e6648855712f218044bf8267177d25e6648855712f2099c5dc4c9b8f2e144a649cb9d016a2f4a648cf8b15f6155c8214c8b97ca2be41d58b48991318b442f4b4b9f162d2a63dd2b9176d155e5e8855717c51ee6324864b01dd1dde1f883f70782124a20fc7b9083e2b7a020c0410eed2cde41d86a0883f1ee420f8b3692eb45cc4ba486f8c92448c25a83fe8f7321bc1cb87b915f531e68c8837e98eb3bdc6bc4c73928a3cb45794c6f911a144a635d3810e693136192832701dd2f4e478851309ee0b4244cc54d11312f2e38d862697930bc473242d185a207725cec8f10a2613dc27a83f5173a0154168424b849622325dec1591a992ebe77b92129743322470b4b9d95d20fd25bed2191ad12dae446827724712d7e14e829916af044404248e582b21fca00dc01b11c9280600d8a0089f7006c27d473780361cda3cbc01b0f2d1ca600d872890bb006c42e472380361c8a1d4c01b0751113e00d844e8f07006c3c1444b8036112a1b8c01b06e12cfe00d8fce80e7006c03948cd8036233259ec01b266505d600d817482d7006c0b54b2d80364ef2553c01b24a1290e00d93ba945b006c6b540bd803602f24e7c01b26ad241e00d926891ff006c97c48f980364c12477c01b24a523ae00d91b891cf006c64942638036098a470c01b1bc1237e00d907691b7006c71b44e38036138a46ac01b1f19230e00d92c8917f006c92748b98036495a45ac01b1b1122c600d90b8915f006c8e0478580361e12455c01b21d5229e00d8ed69147006c64f489d80363502448c01b2175093e00d824e81df006c07744dd8036137201cc01b0071223600d8f24911745cc5434883840e0ed243ec14d203208dc09d88779aba48246f648719a922efa1e5c3350795219605a82ea90bf4c4c33048559ae21a7a427c13b040a025c0eb48338a521be2417c2b9243608ba113c01b07d6089a40ec67f0fc1009e99d8159004d206600d84fb266e00e2407c345066e057238dc01b0e35201e00d92ea8fef006c12392c90b5e273a3dbd3591c0231c23d8c01b1cbe367c15a84fa85a34a7c0ef42a9808a0b4410f809d20420aa23d6c01b02aa42b23d4c033056a4a7a3d2ca2d02f11e7e2ce917e8f3713ac28240e781ce0d6a3c9c15901ce34c20b1c35f01cf19fc28940e58b1e077a036c23719a5019e24c8412808f151c23c401b80da011c033801b0a52203a036c01b1a72011e023801b0a861fda034c1431aed011e03380470f4a222a033c067235e019c00d85290a8622fc45584eb00d222ac3d88fd1100d01a642a8ca500d101ae1288d3080cf019c00d852900d601b42f780e701ca361434c8f271039019e00d85291a91006e033806b00da17bc42a80e701ca361434c801b00d3241c1d0882e8037006c072806d00d617bc0738d850d320e0c329806911fe1eb413388b880d3011c03487a902c6220c3cf887d221a0f8c45841638a6a14b43c981630f351ea63db8535118501a634c80691b061edc41988c302da376430088e10f1b096466940678f1a011c03680671116239c22c84c311de1ea46c188ea8f531ea440c88a30a5e22d240cc04711160f8c46a88eb00d6019c74f8601046e4504332480f9a9222d23c6c80f0f1a237c033806d008e224422c84c311f209cc483480f8f1a1e941f187f7917e22ac95587b08f4b46bc3c6c68706ce465c02387ad111a236c1f188cb114d143631492808183030403b40e3846e003a00dc01b0f6e038c521878c82c70f8c3d287ad0c023e2c3db40d583d2083a013c5832285006e036806900ce009c00d881901aa13fc0b182f32292160c2868807117e05146a38d6f0a3e35d2286c06900ce006c01384ff02c60bcc29491fd1e5a1fda06ac0d5120e290c41780e38742215206ac8190a1a01a4033884f10be143403580690a86035407187e9a63a36ea071c0d510aa14d41d088c281ab038c06a821900d2019c286854305e6073c09d88551032290c3f48833073a203c6ca838e909f01a403380270036058c4578dad05e52066432806900ce213c137852914862062432c8651156213c701813b1ff222fa427c84f117e219442788ab10e204ec7fc484f90ee038c06a821910e2073c42a8d79109d21de4328877227a1a0c350887d8a7614d444e4877954e22cc350487180d2019c2c782f2909f0e5c1d0884e90cb143407180d500d2019c43282190a86056417948658a1a01a4033885f8a8609ba40ccaa70d4114368d780470f26290c40c850d1e4d215643e88551b0621da42dcefd0a3e376a42ac87710e2217c42a852d10b62cb430083e310c92cb642f868f0d3d2c5e160839295d301649414ad985720e42567c4f315992b16340838b26dd2a9e344868b1039291e30f8625061a4dba51bc035004e1fcc8188dee8efb120c3be403b833a335c7848ef11c7600ec6e84a318cae19747634a1fa2220b9250ecb6f0c062d22500c09122ad1b360e086cc8f9345bc1fb40cf877e112406d842080231f2400880ce93ff02247eb43bb877605c24f7c4a7082d20ee344883a93cf125c24184cf204a02824f0cda5076636d24e8c065094e) (ReplayFast.packedGroup 6 0x237a393c9f104ae091c39349f186b20d840aa88de8e4f1eb446f835a895312a4393488b866e3d943feccb507191d9e02b80388cd70d2c2db8ac30ce517fe920839286ff00643fe837f00f617fc3b39215225e19f42d2866b1b8204ec5ad8a890a7614223b3c7fd0bfe0dfc03d87670cd62a8c544853b15511d9e2ff87fd13e22b7c2fd87670bfe1ff41bf8af51756026c54e807b04b22de41cb888b001e04ec335820703992bd603d83e9193e2a2256fc7fd0bfe2bd22f9c1a50b1e07621bfc5f30bfe1ff454e837f15be2bd654e8f27177614d43354adf8bf62f6c1968695158713a490645ff8bfe181c3fe826716521a2c350853118592afe67c82e4950b2a142968a8693e327c42fd89f295533c9c54e488b911617ec5a24a9d84ce2bd42fd8af695132ec42fd8bb28ffb1ff454e8267261225e23feca9d0be6099c4bc8a890ffa2a8e12c8aa88ffb2a743fe8aa295132a745448267212225e2544cabf0ffb2a7454487fd07422a3a55fca9d04ce17cc4bc83e914422bdc56f89d315de0c648f2862e9553006446d4aa384ce31ca544c5f3153a099c4bc83db07de1684544920c953b181c4b782670c0e3b7c3504a89803219dc5b54a7787b60ce45ad4a3fa39232fc21b8ecc936b3b3c21b8cc09323065465e45f38be6099c59b497f8c0a181c62c497b9186003a4bac0d904f64bba4b9cf27164524de1ed88e091172d9c2ff8b4684ff168400c83db247209fc18347fd94ee181c54047678bfe17ec51f466b997225fa1e7c0db06510f2e5bb815e86bb168489c83bf24710c1e1ed8cfc84cf0f3c18383e304ce0c1c1e7835d06fe0f6c979435d87d20d721bfc37f0bf62a221bfca8b0bfe2afa133c307079e0f8c1e5837f0c0e17ec18383cf07b64bcc5dd826717b10f2e18383cf07c60dfc30385fb060e0f3c1ed92f312f50dfe1a48307079e00641e58cd307b6485c11b83e319fa0dfc3b385ff177e14d4335476797aa14f4791437f879e0c1c1f1837f079e006418383db242e33f41f1876687970f2c1e783e3060d0f2e1e587fd0bfe2efc1338be28ffb0f2c6828c6104ce30b21e5c307079e0f8c68283ca8ecf30b45ea85311b0631821e5c9b506ff17fc4bf4307879e0dfc1e5830719a609643b38aa304ce2a5a3b3c3cb0a760f3c1838cd304b20dfc8bb430786fe0f3c3b385fb0c0e1ff441b8a9d060e2a123fec3cf106e1d9c2fd837f0ffa0f2c8d28ac28ffb1d9c1bf8607079e0c1c445476786fe0f3c3b38837153d1d9e1e7883706fe0f2c55484eb0a76140a1e5c37f079e0f2c6698259125e34443b383cb87961ff44ca85fb13211ff61e583cf06fe25cc2fd893717f626741c082590ffa13ac8d34973879e0dfc4de893b070209647b2896b073a257a25ed17315510f2e1bf83cf0d3209f49228307227212f41e58973153e181c5424973879e0c1c4ba83cf248a1a6413e9139097a0f2c49d837f879e0d2467885fb12e6334c11b837f17f619aa1bfc3cf06fe25ce4b98cf10bf634145fd8c149a0b0f3c34c85a104fa0c1c89c83bf25c125ce6828cf10bf60f3c4b9837f132125ce6828cf10bf6264430383cf060e25ca682ccf11a261d9e3b383cf06ff334c12d85a300321a6413e9139077e341446a8aa702660dfa689ccf112ea1d9e3b38d0b0bf626724bac3cf12ea0c1e13e801922760c1a4bac60712e933c66898cf11a21344e9398d11932a4b9c29689a09a1f13ec2af4c15a3fa360c60a4d09867a491a682c0191a0745bc680d21704b600e2183c5a10d320c1c2f64cff825a4a2a335c6a11b0619aa183c6991e260c1a67ec5a107de307a335c66b0d0e0d2c5614cfb88920a2489c435da42e00641c0833504b2170c1ae85a516b64c0a67cd1df05d133de00c85c319eb0fbc5164cf387b200e245ac3d911692fe62d083d925c116ce2d98b76931f263c9cd8bf897f733cc5fd8535132133ce29d852d133933b61e988e098ff31c425b824b89e64e420bdc17b0495307e4468aa69163269c4584b5b82b633b24d6c3bf246d1c8e33d87230a2502a6249855f015213ea4d3c0590a25266629e8bc28fbb1dbc4978535152d1dbe29693a88c131824296853513311cd663f82da8aaf0f4c01c43cf935a17dc30083cf185a3cb44da43cf8d3226b4300827d079e155c39a8aa88aaf155c4d6860125ca3caa2abc3cf04fa1a644d686010e6a24ea1e7c76f069206f413e8699135a18043028557177e2e344d08141040e1f7429d8bff079e307c7c38ceb16b51f7630087dd1341155e4d686010c0a155c4d686010ede0d240de869925ca33cc48b8535079e25ac4d38cf512be26f419e856d09de09f48db862923424e641fe81690a4d33d64d68601073a26f2679cee513591dbe13e8699135a1dbc67586011a2d1dbe4d686010ede3cb448c476f935a1804302876f0aaf155c133897e8edf180400c8d49122e14d43b78cf3134e18a48db89bc99e709f434c8019234217b433d8723088e144a678cf2d17fd33b60a98038931f14d4296898e96b313bc2b686ee8e6b0cd41c08376879f150c1ee88f10e6a04a45bb85a9079d26b65ac8cd70bf630942fd8f2d13592d666768b5919df3cb45c54b5999da09f434c8cef19d6360c29a839d16b133be6768f2d185533b613e8699136625a41ce895b19d70cf49c9838e99d309fc9524cdd84fa0dda3b7c4f30e96)) (q (ReplayFast.packedGroup 6 0x37fc4874dad8ef2254a6cfc9b91376254493d89be9b270ebc7b28dcd048e1f3c6a68b5b07ae096419b83bf1ae209bc8dd90d10ef226f23e7c7cf0a8926f64bc88fd96f62be41d08be48f9f0ebc257c5111a990ebe1d780dd01a608647ab8da5075e037406982191b260074016851102bd05ce3f287cf02e623f21d7c4af06b626f41d782f3019112be2578d9f04b2236a6cfc4af1b3b330467849bd895e1512403c6070c0a26ba257c80711da43740ad8d9d14ee12bc64589bd0b221de24dec8071b3a4374476815b095e26f4137825114ee0ce45ad83d70676239c33e8c8b1b3e2c0c9af4d9f9916187c3bc810d26c605d417648079b3a039c0a9815b100e367c1fa9073078a0f046d6847f058618946d8cb030fd536b66ce89bd1b4b09bc0644d6f960635ba6cfca7719b1201e1eb88069b3b14a42888361046e096464587eb04ba492466b4d978d020f1c2f185e90c4e3b2c14f4bcba6c6139c07682c31795364e7ab8d8fa29203226c6d219049536266a4912902220bb26b6c33711be0b1c6b64d7d8ed21c426bdc7e917fa2b9c12e8aec9acb00d46b24d7781d2035c1944d75836a0e3a6b8ce01071d35666ac8ebb18b935be4dc89a912c226c44c48fed124d141690285049adb19f46ad88de98a331946ac8c5697632ec42fd860118a135ae3dc85ee9acb11dc9ad4d53983226ec50a92ff188d2f6e5968d5291932f6c60c88c916611aae5fb8c1d0d56285a6b1c5af19fa3d8c32a4d5b88e218926abc455053d3556041829e9aa7310c7a18c12830f331471381871b7d353e3268d4e9aa30b0c6854d4f9e2e4bb43214d499d7e021402583609a7311c485f4d1d9a722cba671cd0d0ef1336e66d83f6981336346048ce29a1b1444985483d907a06346a74cf9949a14e44934cb19db233e264acc9b07e113f668684fd1a3906060c08c94861b16b42f78235061a194a1b4cc9506d232c26a3c97914822eb416c89f4995732ac7734d419d82189269fc69b119934e663383ab16d934ce61f856d185134466888cac9a5f26ec30189b09a573e3c5314c7b934626a42b689be97bf31ec5ef4c7f91be31fa0c5ce75031636aa694c3f107ee0f0432780350b5e189418682c302be3532691cb6520ce03cc6994d218e4248dc313495392f226022e6c9530b9a174c76a49539cde172c73d49499292254c2b6894a9a2b239c3124bcb89ce12cc59f80e11795344e27393631ede12cc2f74d119cde10c47394d0b80e21882682c30d058533fe67e8f4700e216bc7b14cfd8c42188c04a871a99f33fdc1b043cb80b20f2a678c05907ed33be01b842099bf36f41b48e7699b70efc3bc4cc1806a008c0af4cbfa1c60d8265ec05919490b7616e9274801b00fc01e800c98f7337c63d4cb981f6084a655d16b1989327e5ed8603185230fc2b68c5a97b730dc623856d18d128fe51f8c9e900f2f6c40348a991523c5c762865b1e15327e6628ee108623b4a63fcb5b06b531ee6558be280af0d641ad80571e9931ce76a8e7b0ba63baa46dc8db06c12f7e66d8bde98c330ac29a89b2987313cc4c283c10ac930b6884869c97ff08dc8834bfb86fe3e2a54bc66d0a0d2a1654285370a622a5a5a8cbff0a622eca4d0c0ff00ed097e12f8dc107b60fbc46f498589e6374c63849718d122682488c9850a6225c2487c9110a62243a4b1cf8b12c5272e4738c348b6716cc0af485d815603ba136c25f04da21723c7c2590f1d1ec686487b0804f009c6eb4697820a272a291c6890d2d00be3478522804300bc01049f1820627c24acc10312b11dfe2878cfe86cb0d94310427181f209c2203c065080d0a0607b8280819b013c066476383de1d8a227c02f0efd0086010844e91b3040446c40c383d2030a113c7c1044d290e92a8a42965b2fec9be40bd811e02f24f8c499268925660f48210875b07c41d64907a4aa2cb23cfd255120d1a4e349879e84c7098c4f848db80b2438a3c7c78f11b5255e4ab852d0a7625624abc9570a6a2d42164c2ed05d60c941644c25849611ec075816718fd3056123825706ae31ba604c1831bb1109e2138c7a980714a4289874c884f14c429b8c0284430cdc867842704412f6e1f588de97ab37bc0a988c296130f941e98b5b111a240a581c37f146320ec34f49a186fe1a7a454ca31115125ae13b89a080d701ac87c833907ca155a1bfc26706fe2f544b583e31166432c6a48b0292d7099c4b5860117aa2c443448b090d412f565ea896b0c024b441d08bd999de25a25eac37f17aa2f6434583e30d4247bc3ee4bd986fe0f8c4b585fb17f63c9a5eac37f07c60964793916f12d617ec5fd4bb198b217dc6304bab8a86326a5b5d17316d52de61718df692d7099c76f896b160e1a824b5c96b04ce3b7c3508535171a0e8461c49bd8e221c5427b851292d725ac1d089bc96d7309c2fb8c2c95732ae44d749a1856a08d248bc91717fe14ec4d04b679dbe1a8448b8bff119626825a3c3190c5d2ca61338b230bee2ca25a2c45b1b5d2c26588853512992c1e5898535129d2bd66048d0b18492b7e33b867b24b92b0e1338b0b0c022c1a329c4b30ca52aa60d280389547116420d83f8943f06bc50f85630cfe4e2a50fc1af0ac9204e50f829a8ff71fec409499b8bee266a334c6a10cd2140c58448eb803209644754a9d86720cec45548e9868a23a2544c3e507a6) (q (ReplayFast.packedGroup 6 0x25ec7bd4cf9907626f43f5807f06b20cdc63a883b19f2003c3f78291050e142c65885ef071a1f142c785811ad200ec64f879499f314442878cb10ef112be13b85dc86b312bc1ac89bc8d9f33e429c8c0d18321b3c5c34d1da23e3a92257cd1d1b3a003c11b883b0a8a1d3463a8591190212ba68ecd9d001e095c4de89738a8a336a4a4c603107b2e9459883a118d120ee41d89791a2e1a7a1b4c36910791fbe289883d0cfe0da6143835e833b25cc3ca403b83023bfc4a4803b03ea06741b4808d1afe00fc3f7904905fe0bd47364d178c0e181466b4cdf8c4e336666c829a8c4f16a413b8d2d0bca239c3134cd98fe217ba661cd431c863b1477d8e611e2e079c1d982f5094e418a658c721076e0ffa642c9b1181a30fc97f8a0c96a726e4491929b13612ce61038ba482db364c59c8c3b02da2cd259cc6a70c5a2a765d183a1165d25ee27e8ca905a62e82491c9b9137618b44df48eb87ae2d6a41ec5130cee4b3a0c0c83d030232121aac35500aa0b42459cdcd16b625ea445c403071d218e0d68560875f16c41d748019b460ca2334c6a10fd51246867849107e10d6642187af06b22d4a30dc5a910c63502248c3f70cea0b1a1d7c71b0c36024c67e435982860322137d0c909f615820ddc1bb05a101fe1ac833700fe3734393826f06c10d6e4a889bf074225b21accdb106b60d6412c826f10010d8634d86e686b709bc1ad825910010d6e03f892304de19f49e1872700460d6c54e88eb11650d6e03f826f12461fac1d7866886ab0cec1688d6d24de06ee05d80d7037509be03f83551b9a0cdc5de8f651a9a1c9c4768cd90e2a39541ad8b031116036413d91e90bde106c3a685451d7e152413789b086b701fc1aa83371a9a39545de8cd91eca3734393899506b60d8432783f1083617bc13d8289050a0e3c1c681950342074c26e811b0782124426085690b574a4c913436180fe0d545de8f65066e23b466c8d4d1b9a1c9c1ad8360895f26ec4d891b512a50d8632586490e2a39544ca8237071e0e340d081d305461ee42be836109ba020c08d8313050a12bc66f8cc312a112be16a8d2a86c315141c682bf071e073c0d086490afa164c27183f086b70d5403f8bbd095e2cda1aac07f06aa0d6c0ac83610e4e1fac41d8019095e1a721b0c3611b610f262f78e2909e10d862d5807f06aa0d6c0ac88ed06b233646be8b390792106c6cb874d0a8a0d8259cc5ab00fe0d541ad814f11da0d6412b824716720a242f7864b0586345259cc5ab00fe0d541ad814f06b2095c12388ed1a2e0a7c7658d148d631fac3d791730f4d0d5603f83550e4e437c6d84355877e0d521b0c29319621ac21aac35500fe36c41b08dc3051247d4187803106761c44324889d1b1d0d561df8db123ea370c187835500fe0564018833b0e221924669889d16720a3468e86b117fb12bc3f546b197fa032477387eb0ffe1e9c30086b115d5347603f91f50c92370c18780310cfa0ce419d802302b20d5444e8d1d08aa2ce2694cb370fd52ce619d8dc300fe47d418780310c9222743888da500fe056409d8529167134763888545019209bc6c48d179a5a34524cac1a909f211dc2b249658b5e187a490c995124248cc4b24ccd8ffe452c3fd4b3b8bea217a569d1010a050b1e1638d5a8cab036406d86548c37193438d861b01be358a3d3c7a706df0dbc1d58ad3167525ce64f86070c0a25ca3cac795087a36a46664cbf8b7e315a61ecac3161922ce3f5841f11664bb2605cc190c5a30725d8d3b305c92d4e3d788b30a112ce628487ae94ef2d8c5cd839d18b5282e8218b2691b74e7460c48b38fd614dc3d7c7af16720e741d08ad0913f16bc39083c9148d205e5cf878787422caa073c6251a0a187a03fc07f01ce1da67b282571a5d1b0e61e8c0b2306282a073c0e701910ebe48b898f221a1822073c3af04b201fc11b80e68ccf30ec60e86c3142d039e42187ff0fd6039c257c8f511660e8430440e78cce039a234cbb1113d0ebe03f88da84bb0a246e141878c022ae20b9c8171085039e68b86c316a62e141cb8b0a80ff01fc12e82471612373403f825d048e2c243e080e101be037404a80930a86039c12c8251030e020c14982190afa164c26f90e10c462c0c68e878702e635ba0c3c2a101a6037400c8f570432061c06442a187a62d6a141c5af1ad6471a12ec07f06b209743d58a8884bb0d6419c867d0cf201fc58480d301be038419482a10532112414190df24b901fe1d78d49225232c403f8113095e164c12e8cbf1a5e091c128825907e234a41fb883108d109761d78cb11a92044c257859301b601fc06b80d3022229dc1238259051231fc44683d70a260d5412882370b261da46dc838d0546351c6bd8dbb100e09746d64dbb8a6614f45288c3717d248c45034a7786c20d647b28a7711be0f5c6dccd8d0af912be25785449a5f0cdc6a687cf994a0e3a3b4c76902fd12be25787ce900f201c6974dada72a25426c9cb3102da30da3e7c7cf0a220d6a3e7c3af1a92034c03f88df0a5214441b083bf07b60a246e1807b0d461faa1d7c3af1a9a3d9412c8d9d075e35340a98dcd1eca091c19b87cf16b60efc1eb82591b2636b26dac927131226ec918891a84bb0974488896f121f132c487425d84ba1fa44a64dad9b5a4d8c6ba858516f9247649389891bfe246a487c91d1222) (ReplayFast.packedGroup 6 0x1fc1a983571eaa17a414d8d771115008603f802700f60084581864d1b62190c19b8031001e364414a838f06b608846734031804e01fc0108db1066e00c458186430c9a06f403d83571caa35c47318e451bba01046739129052e35142a58ec8804300c401091290076077c10b87a2807744a43dd815502b21dda010c03100fe009c010901502da091c12b835100760d84477403b80f63332010c03100fe009c1ab815902aa053c678802107e20f14238864f0c4a17e432a86eb09660a6c4e584f0806301fc013807b00622c0c3268db10c860cdc01d8ce722520a5c14a828f1a8a3b247318e931ae20874031875d1bb900ee01380311b620cdc58188fd0c86193403d803b1a9e06046c8838f06b6088670081831bb906062888d9c807710ec21a8f111e823c0a018c07f004e01ec0188181052a00ea0cecd87204e187a0c0c027006201ec0b68181199a01fc1a88247004e37340ce93551a7d06766e684db0916162c2fc8c150cea08820c0c07b199a4bc44de807b0ef2163c2948c75030241841ad416d80f600ee0078ccc806301fc013835706a600c4025808501a6367428790f90e36471a018c07f06a60d5c013803105161bac01d8051276202dc32a872f0c4500ee375807b05d2031c35487f8806301fc1ab8027053600c4047922105be0c9468585af0b622d6c6ce403180fe009c1ab829b06a600c419087ab05d6322c15b8d9d00b243e44758b5b075e239c1df861f0bf212cc6714031937a367402c90f90a2200c483983f5077e338c1b48119179500c61eb83af21ee200408c8778804f01fc0139129052a0a3c018803b02da077c1af82170cf219f40428023247105b60258159010a38a472785ee807744a401d81df06be405410a82170f72225a01dd12900961eec0ac814f010a151464a8021222a124a018c07f004e0a5c14a828f00622c0c01d800f0fd500ee03f8027052e0a5414780312252012c1a9808501b2036c71482ed0075058e5808b7f07422fda01dc5ef16061fac1c68cef058900c689482ed0062003c1af86791b8616a444f92388063012c7fb83530f76021406980d70062059c24885110a1e164c92d824b148a4862018cfad0b5217141c285dd071e32942018129159e20641138569196214442f78629007626f44098163006236ec6da4163900e214c71f8603167100ee4bc803b12de14f448789108077458c4bf80319d2237647218ec507660eb2013c02704a200c40078db1004e09440b1803106be0cec19c8679001e322c80a886f00760fc45ce858f0b1616043888c9903be06743ca80af1a2e206464f403b9aba37b410a8c4c8063009c12882cb02c606f403f834902b205540a78cf107e2393c01b8031078612046ae8865016a272c14583250b22076c26d858b0b0a138c3a687150bde41146d381a1191633840648ca909fa011405286cb0e16090410e8e911a2e327a013c02716061fac013816d04661fba013c07f02c605b43cb8233202a009c01d828706a232c42f7864b0c9222740ef872f0c3500ee0138c8b02c605b464d8233202a0d7c87c867906720d54388803b1032160c0ce8d170fd506760c080c8807716a480a802300aa48e40ef827b1a5a22746909122804f01fc0b1816d193614a43cb8233202a0cdc013800f18ea091c12b8291050e23bc65885ef07ae0f043258649250a22740d081df0afa22944de819d007505b60b185eb02da36c22f5c3f10466058c2d489bd0d9e1e0c16385eb256a0fda3c1c00f04ae25ca119c78316061fac0b18783160605640aa85451c9e0fc4119802b0ef22f3a3c1c07f02c605640aa835306ae33c42a283c31c9e0fc44de864f19b6177c66c46cf9cd616440ef45eb86760ce433e901501ce11cc1aa43598ada3fa2186c5a904ee22020b6cb030e9a05b2119c4c302c601fc1a98b031ae23954119836906b2254c3a6830c86d3046493e832886b32c0c9af86cf061b15245d08c5717360c6452c4233960614a40b6c5491025058e0b18369021a17ac1288f7902da003c119835e82db01fc1b4810d0bd63de4128816306a605b49b39111061a0b220b6c3590a1e14440ad807f06a617ac12890f906d204340b1883b11fa37346b887850f064d9c341896b191a23ac9b1838f071a35d41588b7d0ca615a42c38891102625246618d9f0a6605b44f08b8e8bd70da40b183590bd6337c1b4883b02c64d9c03f835719b21acc3f5807f06a60e32409cb9b164a0e8462d45eb8cee19ec27a909515be12cc2f5436980fe20ec0b188fd06b20da4128891d001e0d7c33c867d0466204c6e1828b2761204e1df92390516204a48ec25121f20d4c0ad85110a1e1de41df83f50f561e0c5ad85e90e924d3c14d436982c60d6441d88fd06d21fac3f7c07f066e003c3f78247050e0f3c64c8d1c879f03b48fc436980fe0d5c1a9815b02a6144428787791b620efc6e688b30bd21e0c210823505760f3c14d416386b201fc67c810d06d2094486f82eb05da162c15982b7051604640b188eb1a250da667c835900fe24744bd83690cfe337e2c5851286d333e41ac807f123a25ec2c5836892f716a41ab835302b6054c2878cb119be1a0248eccf906b201fc6e6891d001e162c60a491d80fe0d6419b8c751b9a20ec4de8cf9021a130c1ab81530a220e3c1c682bf058223ac9b1891d1aea36ec5be85871122)))) (q (q (ReplayFast.packedGroup 6 0x6040138813050e060440980270062061c00782371bce205a0c3c181102604ec10e4181804e498413b80271f1606040c386010466236a0c0c181044e17ec5b54233a5222ca2113cb9907422c820c0cc3d07422e0a054cdcd004e00840548227066e37340a9815b0e360e3416082328153009c054800f046e09441208181050611a46318de718b50a0e4098283050f205c2fa8ba507422cc2141c81306b60a0c0a1821c8507277c1d089ec84ef11a434f4251801e095c19b8d711b9a23a434d87f68483498434f824106ce061c30088cb1821090612086c3157109062fd8af4846b11542c94233911a471a10eca970b7100ee8c48b9e804f009c581803b0fd5046e61d89bf183a14bc10e403b807609440138b03066e003c09d811b1a6225f41c682a3046630ec4df8ff9183908ce581823316a608d494d862d166230dc6238b751dd108d65978c1718660d646224233936230345928c5b185234cc7f4411b8076094419b82331b9a0084584811a81530cdc05442338b5a25aa10ec667137d046e01d8251066e003c054ccbd071d00ee0138b030fd601fc0548351050e091c1ab8237004e00846e6838f079e065470087fd01d247a42f7841b118623a42be81a50bde11fc2238b0902362c0c0c0859309be48140b1803b25623cc454e40a9804e2c0c3f580270236008405480e70a52152208dcb031025039e19b800f1caa01ac0738083023617bc8f486530dae164a08dcdcd001e112c19b841b083a1cc43d685932716113a073c337001e395414d83691aee11642c9897d083a15f2054c027066e01ac007802101ce054c05485ef0a860e3415180e716060f740b1844916060a6c18983691aee11646ba91cd1ad215a47bd811b02db026c16b411b9426277c50a927b142d039e251838f194a020414d924b071902a68f48f13231e1b5c6b48d7480d71acc1c64027804202a4013901501ce4c3c128806b0d61039e05480211756046c07385290439039e0b682470236039c85e8b3d0c35039e0b6824700fe009c0548295023616a4073845b08e6123c0ee81951c021fac06487ff0f5e2ff46048601195e3c9c58d421d8f5e3ddc3d3416d804e02a480a80210152009c1af85a9023619e40b688df083617c469683c10c4905b61af816d0c96192402a889d03bd05b633c816c823702a40108bab00fe008401380a91b9a003c12382570466184414385a9023614a4477841b0439046e013800f04ae02a403f80211b9a091c1198337052a2a8c08d864b071e068426e411b80fe008401380a91b9a003c123825704660a545518c75050e046a119c3d111dd02a601380210152094486f835f151202a498786b081530884010802701523734113c00f0357091c584416d8b52188469685ec815302a4358413782322002054c1370a52009c00782571b9a091c05490bd02da160440c416d966e05b209bc027001e0cdc11b838d054604dc7bf88f51e32010209bc3371b9a01fc013800f052a095c63a80a900422a8c272828702361ee431484c3046e1644640838f0356230c37386830d42248456989b08237003c6e685a90bde17b420d88c325ea06ac31082bf09b902a603f85a9066e009c0078dcd048e0a1c010811b0a52162c2c08137071a1f1444480a9088e08762f886830d4205b60c086f9244d04de08d807f004e003c1438021088e17ba08dc07f0b520cdc013800f1b9a31d41438291052a00840b68f7f11ea137c22c841b083a230c09b85ed07fe188497a848f057e06ac077811b040a325c020416d80fe16a419b8027001e373463a828705220a5401084df08b2106c46188e9026e17b445486830d4223244dd4137876e04dc1c74027804e05b486f807f06a60d5c18687ad261e056411986e682db008410e8455044e009c0a7815502b201fc1a9823505060084013823504ee090413d807f05160874294815906a60d5c6e6816d132a39541c7819503a6068426e811b0f7203bc37383c109821a0c2b486a10b5508d610e8529044e01fc013815902aa0d4c01083f90dce111c34185ef0c5219a496186a1244e1be46008dc5183905b66e6816d0f590876113802700fe0d4c1ab8021046a0874147815502b20fe422483c1006e17bc32586490586438214bc89d03b508760a7815502b22a8c10e828387f2189c37342418836399c89287ac843b0a6c66c87f10232106c892821d0f5908d6113802702aa056403f835306ae00846e6816d0f5a265411a828f15463cf41e185df12c908d601080271b9a01fc1ab835302da1eb420d8155044e056411a845319b108d620d85a90be219dc5518083050606841c74227804e056403f835306ae16a401090df09be0f443d68277046a177415e830d044e08742d484490be208ce3418bfd0cd1089e06b80ad1efa124c23991aa804f008403f835706a6009c1138221844234a2113cdcd02da2c22013c07f0042009c0408353194a0e3c358421d8b5209dc11a82bd09c1009e013807f06a616a410e850f0d021a0c33482218fd6032429a87a6843b009c358418180623072013c07f06a60d5c0108dcd00b205b41508cc1004e137c1fc416d8b5212ba013c059261e04ec2d4802119820f2c65283f90cee1a0c522802708b214a43508d610a1200c2031c98f0c02245a020c91716e900ee4df8a1714c62ea410386aa80632c341d08b86804f) (ReplayFast.packedGroup 6 0x13841ac84a909ba139427e83a106b212a41ce87ff027e2c0c3068821103e2c8c1138a2501360c6464b8d2705b6079c10483a3043e0abc11d871d1fd61abc81a845d0816131c31b8571095513f61d08b1089cb0e8453544e189ba12a41ac89db0742283a26ec4dd04ce138226ec359095227ac26e8a7e89c30d64254922f1715137657384dba05a25a2260c45b09670a8c31244a9896612a225ec5a9154d12ce1338854895f151c7a2444f9dbe113a254c00f10aa0d643008edf04d212a4257844f0c022cca257c6011dbe2c0c2278aeb073a2b6c11392cb144d12a63008a6d150212461d08ac884d3180476f849104d2306c939891922da45cc58942698c02360c1348b8507422b0a134d04723b214044ee82690b6e0532248c4bd153d113e196866a889708f416a441d84ce3e2a206c9af0a6a309a1e7ca49131e4e3c3ee43cb9f1631821c0c5ad07010b1e2d682c6879316bc6ad427f87c609fa1e2c00f20b10f0e18184a884e300f413843ad82062e221c0c34312d50de6864881886d307ac4ff40ed81da2632166c1bd059903361e980cc86cf31ac47843659f16282a1b0c22f131611e21afc2f725f50d761f1831086b71f042798aa686b345bc19d435791ce343a1aad2df03ad0d4e07c89e686a315e423a8d688447434c1118629262d0cee0ad8a3886730ce429a853113050ce64cc89a4863f007c5d842d1803e055c16843118d3209f41ae430d8aca4d0c2b042c7867e1c3a14dc3e707aa23ba147d33116250a2e47080390a2217ca141c1a5250909de1f7893684b306a44ca8ae91171095e0a38c2c848f0ae41b2424185ea0ecc18f4227a76a015419041ab88e645842fc8655096622220b1cc79071d01a629d806882b7334c1bf4155a63e21ac16180ed1cf9054e15b8364829f03ac23d411b9352117c4c440e7881a49ba029c05316f100c6528809b17d1008616881632509003e01080e7001e0cd4113402789c6124a010c031001e37bc12b83811f0a04ec41b83111b9a0084120802711ca28dc393811b00560c3208dc71b0c9e11c41e885f9097e12cc2a290fd03aa164a013c031001e37bc12b824707023e1419b8021004e1f3a01dc5f5250100c6010803b0482003c18883810fe620dc6f78155029e08dc123828b006101ee94e8be48077090401d800f062209dc11b8259006300c403d8a7706a20e74234403b8042003c188824106a6054c141813b0c1e0a3c01d811b17b645443188c7b1a564a0416341538042003c1c0831102a6056c14582471bdd01ee5b48b631d762dba01dc339053617d46098c43165a4bfc4db402181ce090403d833711da3d9412c80211a9a04ec11b8bbd258600ec0d58f7f16ea0b1618c824b9bf60b520d5c5051826303475d8c1880ff034c042407b83560084073933f001d008603d80e70ed2008203dc02101ce3d941238dcd04820cdc4768259046e2c2403d8cbf0b7e2fb45068a5924622f3a010c3530042039c03f833506760b14125827704b20d5a162c33b06a6008433b835519820b141a980210cee0cec1aa80371df22c221aad39108f649dc07581670ac10cee073878d00420d4c1aa824106750d5e12b85b286ab01fc27987c11aca2f52162c2c505060fc2162c02106a60a0c2888d8c8507039c41b807e835709dc12c824106a608dc09d8282804309040d5827704b208dc1628020835709043c681ab06a60cee09d8277046e0a0e19d8a768357039c03f835302a60a0c1aa81ab04ed0d561a9815b01ce01fc0a982830e360c441aa824704f2354406c8da325dd0d566f7807e84f309d413c8d5086a7039c7c2807e86a33564628433b8b7a19b42cb85071825092e612911704950ce661489b1190a14bc60643258cae184a186cc0d18523fe44d842c7971e3fe45c342c58b7a3a642cb8c5c8543352c8a2403b80762e9214dca110bea2832018cba5173600c45cf428f96ea354a01dc03b17350a2e141871b058e00e2143c2670d3d0a0e06e93c302f20de213bcdef001d0906007833501ce089c120426da3262d42120c00f04ce28e2113c69919b906ee25f85f8830f18c4940418184ce1a8a0b1c0550375039e1c0800e80d7263c95e40279b9a23aa010cc5517da313c62d9243187d003e0138b03107a003c0138db0801f009c5818021066e089c007818707be01ac32180e718c6319c2ce8dfc81cf2c0c3c38a9d0742058c4be9243163901ae010825904da0cdc01380e700d606020c3c0271606061c1208c6318ce3a94151925e84a317f494042418042009c113800f0f1e2c0c1d0897d15f2254458692af1639038e5ee8bad08be2f12007c0271606003c63381870c86318c2ce8ea505461852007c227004209640078337004e2c0c02c87cf07b643e445982410742038c4ef4241856a3a92119c59d0c29089e0138b031746061c5cf859d17520cdc10ec38d0546378a0c3d0910041060622a844707920a6a013c78d0043008458187eb004e008475282a31606190c0c08c672536316a0c0c02700423a9415183371606190c0c0818716060e8494d8b2e830f0e84592418196062e8c9238b9e81c70e844a88a290153081c64b403197464b4c51a402180421fac0139261004200c413b87fb19ae17dc7c54031804e00843fd9261232d008601080a91756009c0c0803108d2318c60e8c5b0b2e16ec0c380e28063)) (q (ReplayFast.packedGroup 6 0x39ba3d5cd670f531cb473847a381b63264089842f9ce639bc2178e788f2f37a477b8daa8f2b32b4737878f886e39e23c6c43f1cf11cb60de81c11bd204a467241198fb231dc16582cf1c8e1cb473241138226046414f47878bae063481f8d668f0b32b470287838fbe175c3aec18d0eb91dde2eb875d8dda359a398ce05195a175c0c68fad1acd1c96329814c8e2b077415191ac8e2706a456c4711801e2a6a387c5a923b505d6387830902e91c3e6ae871321dd11b61ef8bf888d746ec23f8a01216a04e2164c46d218621aa10bc217192202446f6812904aa22d210bca4f042e00dc01a80230b22272a10bc00f0b2209542358033016a124c1f690d90e1e12d425b84b907d20f7c10b808505924c240d2858f03ba049c3a6877917be0c4442d8f1488d702d424983ed21b21c3c23583e90c4e3d8c94588650f520772387c217042a31b42c48a3b0f62189c8c045458e1e1c44609800f1582151482347118e2a0fa4388471598c62e7c3c38c4f0e4a317432192d90e2a37c45b447258e2a2da419e8cd10e491c46392870f0e2a2da43988c5d044e0ae43ae87110b4603643b4cda3157d1d7611b8c4f001e0fec560473197e2317c38a8b6918c62e7c1d08b2b067a18b46178d3d1a761a9c6218569071a35a41518b448e4b2e7c52d87250632317a393cc5303991c965cf870f14220ed410389b68e3b0a8c91f471b856a0b04015470f8e2a2da45cf8c6307422cac19e838f032a1c6c621870f0aa215b4617471b8e2a2da45cf8ed116560e84631471598c60e745cf4711857216ba387c4ef185d1c2e8ad86148df3245403188448dd7437c3dc46d7a30a2a3a367c00f0db5129e2ad933c88f3070c02181210112019425382f70db240d47de86c90336027c2a3848108f11b0e288928a8a1f143c55d45cb81163fca146c3fd0b960a3414985cd1cae39e43928eea8b97331c2e58cc48c7b18f423246ab97e22fd48a88bf68a0b14142af467787da19da136ce2517b9095e5f0825704da21c45f0425797c21aac1338af70d161a845f0826712f20dfc1ed8cd300b6095c4f9888f0a52092447046ab97c63e2c5f0467787b223ba12bc6770d562f840de8257047608dc359cf210d3d1aae5f081bd04ae08ec11b8267029a2bda12bcbe10d562ecc12b8be10d56099c3598af68d571aac1f48bcc84af09b412b46b397c209b479346b187da0ae469c879e8d5706f45f08269083a2f8a354c5a3133e0ae41238203044d19de0078a8a8ceb3a8c5eb466b84aa0d62188cbc3177e2f041889195177519a62d18667a3da403a188c31117862efc5dc910d17810df67e18358860f1a64183833d06f90c46188916f046e2bcc007814d150d194e11b83588c9f0cb47c591d502b501fe218800c803b007403f464b97ca2dec1ce8b488c6f3ac474d8d351c461b346f9462784c2093401c400d801a01da1a3c22b068d08b6340822d026a2cf2311c065011a127c7f3402191e2144c27b80208923099c8834383801e0e0a132c229001e0992056c473092239fc50f867b0b0a02b2308d0bf01da3b02307c62b1675181649382a712c1109e21392d68bf703dc32245f79f821ce428f84a50f8e332a26ec5330f4d0dee6af8ca103063682182c30502ba23541bd4275828a2aaa040c0810bee09d41bb84dc8bef223426e45f3a742249a1bbc67706ed17c673784a51ced17b634491ca858f0ad416345eb87de2232293c0d925dd0da61b485268bbb102471945bd98ce3c3c1198c628b67485c1f68cf28b5f168c68545ab8b4645822becda319fd152e22d86248a93284c0a38c168a8b304c0a38a108a6b29340a389c08a6327040a0892689bb1154289433f867e13721bbc67f06ed14be1eb83eb11c1143e56385f51581138619e8cd089bb091444243cf80f6318a168c7b90c41054e05782d080fb417c03e4063966e14a4581826900c6054c1348063166e2c0c2da83cf09be25e430285370a7a410c4a343cfa0f2003c61a846d079e085428743cf816a37b426e81da80c7018c2da8b3712f218147c5833880c70f7459b85b500c62cdc00785b5079d054e1eb84e10b2230d41f5809508e6238412285b102a513861eb8fc51bda13840a888e10e520adc432450f913a313415990ee815b124c30f8625015a006a284c1a5072514160dd861e89fb11c401c44e5834a33f21bcca3b06f113860ab92a689bb04a494541759e2605d48c78c34892311cc3f0444f889e23ba134c00f14621374581826909c2139424884fd23ba12a227ec60107422982248c4e509c228c4300849089cb28c430084dd00322c0c1348a6d259612ac51344e1946213743008019160609a45408aeb23ce28cc255c2b9095233441e484aa89bb1374518860109c20e5c30083a116e113865a083ab174d1376518860114da18044ee8adb2602253a255c3450e5112a615c8321079202cc3cf445d865633421fbc0b307ed113e160879e881711cc41742698b6a003c11d8269046e0fea134c269081618042488a6c84d3102c22e860115d6113c134445d88161804540440b97fe08ee007823b06b212a45498bef06b212a411d89f90816107457f440ba05a261a11dc00f06b212a411d8267081648bc1338aa5199e4632205c267245e281211dc4a906b2138411d840b08ba40b44d9445d89520d64593440b84760d642548abc8477) (q (ReplayFast.packedGroup 6 0x8ac02d88bf058509c63d187df0d7a1b2401e80030cf219fc07880d901a61f6463b809f05960b3c0418e47037a39946f4822b00b60f1416181c3117e0f6c19b88691acd08463d285830315020e001867d0cf219fc06c82cb059e2b147324079995a00263d1904e800b003c09586c2800701e413880d301b6000c06c82111c0a229c7348009195a001473a87a3022639cc15687df0fb21b1416582d3059e1d5c7238e650c6632d473d861d0106125c738427181a6036c00180d9042238144538e69001232b4043805f0f46044c73980f10902120c73883c1094e37a41388e7b093a0bdc15687df0d7607b43b842ad801232b40028e75031606441d68d6684e3120400181131ce6120c73883c1094e37a49a1860d01a6036c06c82111c0a229c7348009195a1a5c73282f1059e0e1c156900904e10eb606b86ec84230024656803d000a39d400187a3022639cc2e881930d7a1b0436286c90e0a1d5c2cf8de904221204241876684231e8c0898e7301e2035c664809f099e359c24b87a8819f1cb46b340098012033c7374009820e3494043810f1c0a044473480051cea000c0898e7301e2002424084831ce20f049b684a70a8e37a40e081e30422066c08e8123207636aa108c49900ca1bf47de86f30eae1b6437f87db062e0842004c1131ce612640878e05020e34940028e7500061e8c06b89f10ea61d447f187470d9233246b383ad0012104c28c84798dda36aa1d6c1071a4a043c1d68e048807100c6f443ad8f421d92002c51b021e38140888e690eba349404381131ce60eb4737849900ca000c07880db009e11540028481090639c41e0936d094e0fcc2a38de90a22078c6b387bf08f23ef473d86d90d2e2f22002c51b0eba34941d68e6f0006043c70281131ce612643d180f101ae496c2a384cf0ea23edc3a386c90eca118c66480051ce2359c2ad872d207e37a449c819a8a371d746568d250f461ebc001875d01a6036c06c83ad1cde17ec70288a71cd21d4c0898e73075a39bc24c87a30a3517ee6928cad022639cc24c87a301e2081431c85fb0e061d4c267859f0902120c3b5cde90ecf362c738476581e2035c664809f08c61eaa3aec0030f46041c0848cad1c0a17ec82781131ce60eb473784990f4603c4362875709aa042c73481130197032c739463d8766215c46c45fb9c0a1e1c656407980f234921d6ce2d0005067e5158e7081071e8c0898e7301e239e43eb865d1ca5000e73b80031cde01e469283ad1c0a043c0cf80831ce1067e0878cad007a067c0898e7309361e8c81981151cd2043c656808700ca044c739849b0f4603c406d80d709021a5c73283c105e211ec30685fb1fd6410481a911b03de36ac45d8de88bf70b3c17880650556387c10d8e47167a1ebc2fd81ef03e637a40978daa875b021c03281131ce6126c3d180f103d218f41d68fe70c7232b408880cb1cd118f631e8cad02220bd4734469789020f04479463d833e044c739849b0f4603c431c8753099e12042418e71078223cc17d463980de08143d180d70ec9067e03281131ce6126c3d180f11cf61a5c73481150222381465686391ce20ee424184cf033e1d4c3a8875d0e8e18f231cce7b0d2e39a40888cad022a381403287a3022639cc06b87670c723f7c3a987659ffe1e0a31cc6971cd2045470281e9022232b40898e7309361e8c07880db0c6a18e43ae87530eca133c2ba84810a8e39f23aec7a301ae3f8c7ff88390fbe1d746d547679c0a021c0898e730f46035c06186bb0f091a5e0438065022639cc24d87a301e20bdc34b874f0ee21b4c0f987968197197473c40798216041c14f40039cee000c3bb8e71078e01e4692810b1cd20bdc1788e7b1cca123c47940799cee044c739849b0f46032c36586d11ffe1d5c03c8e69022a04447028cad0fbe1dac0c68d66819739dc00187771ce20f1c06980cb195a04440878e691c0a0bdc1788e7b1cca23cc30e84811ee631dc6648e471ace4e0411487668197032c0898e7309361e8c07887b11cd2045470287ad1ace06340e2908d0fbd1ec63d180790ea61ebe7ff87d68f5b1ddc73880cb022639cc24d87a301e2036c702876b0d761b0436287610e0a1d5c26784d509023d142a385750c724d2c64c8e7b076e39d42ae9321038237a23b5c06f0f46035c3b587de8eef044c739849b0f46035c3a287530ea23ffc36482f51cd2042c08a81111a4a3814656848319921ddc3ef476b8dda175a3a2c7a3022639cc07884cf09063494085851b1cd1000e0898e731cee126c3d1800b1a4a041c08581091cd2146c656805f1c0a044c739849b0f4603c43a780030da6175c36ecef71bd1000e02f87530e9e3ffc061800300ed01e63d181130a3639ca005c1131ce639dc24d87a301e2036c043800b1b5601840f987710dba1d3c3b584cf0902120c7388f450a8e15cc28b8c991ce9002e0898e731cee126c3d180f101b60364069800b1c0a043c5a68cad1cd200f403c86c50eae146e4438e78810732b401e81131ce6126c3d193a28017021c0898e731cee126c3d180d90a361d14061805f0002002c65681111cd2020c738848306a6119416582d3059e18347238cb51cc9020e02f8cad01061c8228dc7a3022639cc07880db0d761d3c26784831ce232643908e75089232b401e851a8f47044c73980db08561e8c73a842d20ea) (ReplayFast.packedGroup 6 0x128c6608d79025a22843a0860d0ef63992022c0031c0a02840fd8e7703ee37a4075809d1b5601840208d2501f2021c0008719009e0a4c0428e751cf2003c723842b0892061428b8e6f0146359c3bf804502c20f746388e7d1ce2030e2418898808b011407580f9037a49944f182a91ce239941e08466814302746d580411a4a000c70280a11cea062c0c28cad1ace3fdc73c842b089239bc28c8019000e018407c808703e2030c73b88ff1cf6173451e8fe313dd030e73780f9010e028c1738e7109063d2a051ce7b0b9a195c1e140a18006163c702409d800638140fc8ef7205e000483540419cd2349407c808700063814000800f053e1c640278e751cf24bbc14c865d089239bc0328499013a36ac0c28d67008205740b0803302520f8c6f4934103d60b2c17a8f968083000c70287191cea06146b384491cde12640328e790cba006469281cf1bd207ac1408e6504520334020409d853e00049778e691cf219740018e050e3239d404e83e3008102760018e0503f2000410c8d250006381414f800125de39e400c902f1ace010c0fc84491cde1264734865d013a06f4050848102f200cc06690bc814303e43e8809e813b000421592ee800f127424d8e7b11fe39da001c001000632b40038dab0312002473a4007800632b40038d67031e012e73a800b8002002622a804f16be0a4c9774007824e40ec0018cad0002012c04282051e7e08d2001c06f040a064c73a818d1ace000c2eb4005801e0582001c00f024e1b0a000c0d301ae000c33c800b1c0a00046928107195a001c0de8005031a1cc46b3833500a20c12002c0011a4a041c656810b1cd2001473b800b1c0a07a40898e730f4603c403c8e6500120b2c120407980be07a424d86451ffe413a004c0011a4a041c656805f021639a40028e77001638140f481131ce6126c001867d0cf219fc07880d9158a37a404483b31f61001e00080091a4900060028e77001638140898e7309361e8c078808700f2133c3a8874f0eaa1b24382800712b2027c0008045007a030c7238cad052639a418a80a2800f02746b3800b1c0a001c06b81bd0382100a04ec1131ce6001473b800b1c0a126c3d180f10086071403c8083a576027a03cc007022639cc06d8481090639f4738400b800a39dc00180db01ae036445181151a4a39a40058d6700f21bdc04e82cb059e020c7328de903de08c416181c30242416a04ec0790d96035c06c80db114634940878cad007a001c0898e7301e21df40508e71090239f203cc00b1ace035c06c80db114634940878cad00061e8c7ff87df0306033c6d5400b800e001473b83bd1bd207bc06b80d901b6228c6928087021e32b401e81151cd2044c73980051cee126c3d182f51a45001e00280030cfe151c2b0800b037a044c73980051cee126c00180d7026a06cc1c5833d03ea39940038d25020e042c0848cad1cd2381441683b30e0a1cc465c40078006002c0de813501ae06cc1c58e6501160bec0028e7703ea01e4656810f1c0a07140038d6680f3044c73980051cee126c3d1803d16c9002e0898e73000a39dc00187a301e200246928087001638140878115195a39a402f803d00f2033c6d5811126e237a4041809d19aa1b1a088c7af0ded033e0988f1c80f300140fa8e768017001473b81e9022639cc10280091a4a000c07880d70016083c4ac83b31cd204442eb813102f1002e0028e7703d2044c739808709361e8c07886ff0e0e1d843ab8575099e1a942418e7b1c5239c430e82fb00161dc40328e6e8013044c73980051cee126c0788107021604246568e691c0a017c00483b305ea256437f86d30db900260848e05020e03c46d585d709b21c0c7ff8078800f012c40740058006084470287a3022639cc0788009195a0444083804f1cd234940038e751c5a115473780650932033c09580051ace075c0218083013a18f4363412b842238140048cad009e041c69280071cea033c22a81110f4639a44f48e04819f000c06b81bd038207146f48d6702ee14448624007801232b40838d25022239a400182111c0a079c3d181131ce603c406b812b037a07040678de91ce2020c3de849706a60e141c58001000e3274732412b84e2002465681071a4a084470281e7022639cc9a887070eae06dc09583bf078239bc738848313e106de0898e7304e2084470281e726a21c043648009195a041c69281111cd203c40db809f0456120c1e08e708257041c69280030cf219fc06980450086391c6b3812b0f0109c61088e05000619f433c80d703121e946d540098422381406b806f04e20ab46d581e5001239d403c86c10d8a1c143ab86d505a639c4067831b1a49033e0e280ce85a7044c73984970e8901ce2588de88013084470282ad1b560794037827100be000c0898e7301e238b473784990bf6042c73480091ffe1914732823105a602340448e711bd204d403942d380de08447028e2d1cde17ec0858e69022639cc24c827100be236435d8078855b000c098903a84e30844001867d0cf2035c3d285d68423000c33e867901ae043c656821101a6036c06c88a71cd2035c4518d25021e32b400186790cfe1e8c0898e730fbe1aec80482710902120c73883c1094e49dc6f4860d04563e240e18d670256016401c87370462391c70f8e648457000c06c80d305960b4c1678e471cca))))) (q (q (q (ReplayFast.packedGroup 6 0x226c6b3409d8e023edc04e40a3800a359c0df8e750146013c65640c580060c24061c07d1cd1013e1e0804f08a6321a051c0051ace078c26b8e73264239dc9928f3d1cde151c21a84b0813b01640cd407d8202426a037c11f0a3e15dc6654061800a359c09084a50a2a1d8c02cc5471e7901460278114807b006400084d5110e195c73480c51cf500460028d67000608040fd81ff1b5638146f481bf09b1001e2c48e76800b014473a80110006001c73780051ce60434692803d1ce2016465680cd014501660028110807b001473980071cde014473a8f3f195a10d402880051ce63cfc65683c10916211c04a8011021a34940038e6f00b239d400187df0d761b047e087050e1200f427f83f919a6018409381291b5637a428c873280c3093c0b2403d80a239d4008800326d214fc6d58515024e40bc73b8f511bd2167c7024005800e001427f8e6f00a239d4216849900060334188853f07c61d6473c8739013a105a003c059000205dc00393671ce5001e03e8d25007a01bc03083bf00a239d4001843b0fbe1b143ab80070902120c7388095096a3d148e680c30faa034c73d86571cf1034e1df80011cf2221c73484f10e520a72061c0010936127473b8e7b0af61ee421440078006014473a843b0fbe1b143ab86c10e0a1af436480f30022133c24d849d092e39dc73d8e711ea2025408c8de91cd2167c0038e0480fb014473a80110006043473980d3195a03fc21d807d0185034e02c8001022901861df805900a239d400880030002047409381291b5637a40f580611a4a0ec40868e730102034c0b886f10eae030c0428cac818700440868e7300020ec40288e7501fe10ec0ae4081800610ac2248cad01fe0422030c1271b5604a46f481eb0112018401683bf00a239d40018001018610ac2248445195a39e473980f30fbe020435d81c11f82381442c8e7703f612ec38680ef1cf60bbc87640c3824e36ac0948de903d604740288e750006034c0b88fcd1ece1c0c360859f1c0a3fdc656878d0fbd01460af8051024614441df812c80f3162c73940518a2201e4028815f077e111c3e492f080f30004008922d018632b4001901f05c216047348e650b1639dc2c793871ce6381406e807882bf000400880c3195a39bc091815f1ce6344424c80ff0a2205e424084cf01b61d4a0bcc0ff0022000c0008c8f260634941e087df1ce21b1424186be82bf048c008810d1a4a144402c857f1cee163470280031a1a32940af848b1bd24e0473881c10a9a244a091c543000b004400240c3a60e150c0024011802234940ea8e0503a637a40f181bd01864d9c091812b9e7e32b2091ce6f000603ec10787030e0a3ffc0918e471b6610d409541239cd620a417085851cd239942f8882c8187004469281d51c0a074c6f481e3037a000c7398103041e1c0c7ff8123018632b4688904e818739cc0918e6f0932004469281d51c0a000c0de81030002002473a8593085a00540614123802234940288001024605de08a8cac8247004469281d51c0a074c6f481e3000606f47398103041e1c0c7ff8123209d0576240848f033d048e73980dd887a39e2008c1bd012e004465680dd1c0a048c73980f10856344421d83bf1cea1444096c749260503c607980030fbe03c43608e770e0a0352091c0dd1c0a004465681230257162c73a412381e606f400193671cde10d43ef86c10e0a079c10740dd802206f40e78de901ba000c0f581230b0e163473b8e7510b21ba47db93710a8e153479e8e70824732b473980811cf1044e0f580031f821bcc3b88f37074e3962040c1eb007a03cc001843d02161f7c24084830d761b1473886f30eae4dc42a38e7d125212543208e7a802306f40018001001239d40898f3f1ce604ac70281cf1fee37a421584491cf239bc00c8499205e36ac28c81eb024600447b583bb05de278c2e68081113904ae79f8e73022600040048e75012e06f400182050b26076c0ff812b1cde10b424c8479002b079426c8519002a1bfa095c059022b1124042411381f2044679f8e72821f1614739410b8fbe03cc4ae40158e723f04209801502e10426240848f1ce2125c85540f18206000c01e87df0d7a1b043648705013e3a1c2cf84810ed503768178daa81b732b40018f5c81a7145c8518e76819f10e473c40cd8a2a146473b80c3a07e36aa051c43521261f7a050c4331cf102764cd89a28083014c14e4003808239cc00180458b223812020c001008a000c7028219008a01040018e0503f20dd404e912906e60f741ef800f0df205846b3409d800638140fc8cad0b1e062a040c4b91ce1011602080031c0a07546b38045195a064404040458082000c70281d51ace01146d581850103163c73a4045800638142c780031c0a07e40be8041011e000c702912903aa020473a800f1ace01147378e7904ce162473b851504ea3002022c041008a11248944045995a01040018e05000201146b38183032236ac73a81f9088e38b40be8ef706ee1c8473b8de90ace39c42a68e7904ce10f45e2404583aa086407581f91932062a020c09d014203ac0228cad0316326469280031c0a02840fb8de903f639dc73780450986344404e8dab0a3e030c7388cad0316060c6b3851100b2048c02080dd000e03ac03080f9010e39e405180cd037a3a346bb91871cc903366f4816102be) (ReplayFast.packedGroup 6 0x38b4737849f00ca023473980411a4a01540278dab023e07940b78771002607fc6f483a71e5d013e73b80411a4a01547398e2d1cde000c0028d67001632b401f80fb00ee1aec36287571ffe08040f38013811e0034738849f07721ce420a8065011a00043b882ef05ea03bc73484bf1cf6172c31a8e6500261342020c0051ace071400b401389023b6a006c041000a359c00180131a4a0404737804f1ce6005c07c81c5038638146f48719195a344400686bb00b236ac2fb85831ced01660978f1c809f033402040138082004c21584511ce6013c0808e6f195a03fc06d8753093239e402a8001091e3c1c1e0938909aa221c32b8e691cf6293c25c903c8027010403c8001091e3c1c02a80b907820fcc39785b509fe00146b3804f195a00fc0de8041020239bc1658095000610c407f80770d7a1b8435a814b023a004c31382431c8d013e0008009008300140278d250082012402c848f0892020a02cc04f1a4a01040248001190601bc73b8e751cde14542f880051ace01646f48121009e349400181bd091e1d8c2a38e79125217342f7899c808301bc73b80591bd2013c6928e7508b601cc04e8e73008239bc08681bd00c101be037804f091e3492037c059009e34940028001191e16240ec4059809e349402c8e77096e156c890405980b239cc0278d251cea116c0028d670006027406280a303a238140f483c10206083c38186ff0e0e3f343ad87570f8636ac0fe812f091e03c47ef8115012a0004077806f08f5028e0278d2508b6016473980a3013903160278d2508b60164739809d037a028e2478372813b32b407f807280b3013c692845b091a161473b8059037a0dcc656807301f6011202cc0590aba013c6928585013a4994086409d8002013c6928b3f021a01640278d250b0a39dc24684ad012a116c0e88a3b1c0a07a41e0847b00de32b407d807280df1834177804925be00e416582b3043624cc73282ab1392031202cc04f1a4a12b4890404f800a359c0278e05038a03f400b8e7700b218fc6f44059809e38140028d67038a005c09081e3013a028a027ce75000a359c001804f195a042473784350fbe01bc6f481c301a6016400b406f809e116c0678e770b0e116c02780cf1cee32b473a81091cde10d40798e73002e06f4838806e8213116c02780cf1cee07ec0008cad012a00140848de90ab6161c00b81bd159a06d409a846a82130f1c0028d6703860894084404f822239d40028e6f009e39cc2168e6f1cea39cc00b80f9037a3d64037cdab000a359c00180070a32047c24c81f30bee0eec037874f0eb213548ca854081fb116c06780051ace07140278016819f32b4079807280831234390844d195a03f40208e6880e739d473880051ace32b401f8003019e39cc21d849b00ee1f5435d86c10e1201cc08ac7391ce2000c25a84b91cde39ec28a865713de175434f854080e739d40678e73195a10ec24d8003000a359c01f80770d8a1d5c26784810d763f043e18dab0d821c2404a805f000239f42a388f100e603bc17786d31bd204bc01e83f124d61c8459e8e6f06b214542a0403d995a39d4739843b000a359c001803f00ee1aec7e087c31b5601cc36287570936116401e8e7880e700146b381f903fa01cc70240cf800a359c656803f000601d435d8761019d042e9478560819f39d479e85470ad200041cf84451cde17c428a81f50ae501fe21b93671cdd005e0028d67022a39cc0028d670086000c03f8e75019e0f040788017195a042c3ef84810d7a1b840a584ff02320a7402d845907e504660028d670086000c739807f1cea033c0788017195a1f7c35e86e102920d240a584ff0d761bcc7c482cb021612041e08095096a47347a2829d2166170414f8547000a359c0008da301de078468086fb035a37a200bc0cf0222005a041c3c118fa3d1200bce7300fe39d406780f1000a359c02180031cde020c240801702961b7c37286f30ebe046473b85150a7d04661e080051ace129c9b68de90a8e07b437d4017810612047398e6f093201fc73a80cf01e20f0404a800109fe23742da8e79002e145428c852d1cee36ac25b92770402168c0778da31cd2221c32e87530eda182a00bce7300fe033c1e08083090213fc73c88dd000a359c73a8501002e195c32e8e7b1cd212e423d829319a5005e7398e6f093201fc73a80cf01e203e40028d670086000c26a87530ea23f8c371875b1fd6105c03381490a8217142e685c70b9e005c1bf86f50ce61834732832f05f60aba041ce731cde126403f8e75019e03c407c80051ace010c04140f1885a089473740cf80fe39d473980cf000a359c0218e731ce2120c07c809f0da21d5c515407f9ce603e40028d670086000c0058cad00fe39c47258e8680ff002c6568e7301f200146b38043012e000c0808e6f1a2201fc0858f890d761af424082cb1f821bcc370814b09fe03c470285831cee332c6d58f1d1dee00cc85e81331bd207bc0cc8561070a037423e40f181e239ca08ac11f02421e5a088c4490e4104260028d670086000c3ef810b09023d14253854701a637a2080c4470e41033624580cd0b1a381206ec92902a9034e0028d670386048435d86f303da066a066c4ad00020334656845709cd03360028d6701f60334360870501a603560de81c5021a3492069c0030afe035473b40cd800a)) (q (ReplayFast.packedGroup 6 0x39da001c00700161114739800d1ce2000c2418d2500aa12040048e0500ba37a40008cad01fe00442a6803c800b00242c48e048007000c0008cad001610ac0028d67007e001c2228e7301fe01dc3628757001a067a008c00b088e001a005c007077e108425d8e7726ce39cc91b8001195a0024702800d1ce2000c0058ef720460ddc6f485670a9a39e421e89768017001c9b38e73000e12ec73b8dab03e6000465680ff1cf6017c0068e71011a002c7ff8a3c8017000465680ff000a359c01f800300e90006003800100a1001e0058f3f1cde32b43c780051ace00fc003800d1ce239bc00193aa8017001c737800d1ce200146b380031ce610bc99387430d8a002c656803f1341002e0068e71000e39bc21793271fc61d4c39f87090e761d1c00980091c0a06f400b8d2503a2023c739801103f20ee424f800300021ae40058e750a7e150427f8e79110e0dfc1338e690c1a35ac75e829308ca0cec01a9152802700247028011000a000478e802d026604c423540078012381400881f91cde00340be8ef706ee37a42b280131cea14540034013801238140068e710006160c73b8e790a9a099c4d440119cde00247028dab0022147c00a4011802600440028d671b56047c0068e711cde0ee424f806500123814046801b264e010437487470d92118c23285470c1a011473b854d1bd2007c0de81d11a4a010c04f80f7014a1ab473482cb04360a949258e64803f002470281f7085606d400f8f6c808b39bc0068e711b56006c99380091c0a161c2c18e73085a39d2020cdab000a359c00193a6803700146b380030e7e3d9c9d340139b5639bc0068e71000a359c0018cad007e006c3ca8013264d006e6d58e6f0a3e146473b8e750012160c70240159cee14642c18e7480271cfc3a18f670d8a030465140119b56004473980090089004624080051ace047c0068e711cde0ee403280091c0a023400180010906349402a873d1e0e01740de8de903d6004407f8105195a39a438c82df05c639d47328e470a323dac10f908e802307ac0028d67023e39bc0048e05001a39c400886e91f9a3edc311819b05de153473b81fb114612fc73d82f705fa39a416f8e64802307ac26180051ace00347388e6f093e01940048e05011a000c65185191cea1c646568d11007e01dc08986ba8013000c000800903d2004473980410206349400d8481191e06f41078703002a00440208d250002006c24080550176004c1df83f526124bc200dc01100823494009804900be006a024c009002239cc081800d1ce212840f4808d000a359c00180491fce3ebc35b8fcd037a06fc6f480150022010469280551ce600340048569000a359c1df804f1b561f0c0258e751cf6326432d80eb1cd202fc221879e809f000400880411a4a015405b9191120e0db2024c013009236ac02c8015135a39ec17b804f1cd1005600980110082349473780152252344200ac00d1ce20ee47ff8fe3002239cc08180051ace000c0338015246a32b202cc0110082349402a808f001239cc08181e90ad2003473880051ace000c00087030ea6083c1098f53037a06fc18b80b71bd239a416f82e3025e46441ab91330abd012600880411a4a0024739810303d2000c0248e69009e39ec0258fcd0e06083c0de844305f5012e0028d67023e004c00480030095013e17780110082349400082fd1cca0b7c1944049800a359c08f8013001200447398103001a39c425081e9011a000c1af8e7b0092134c3a98fcd0097332c4d68e6e809300440654013809639bc2158011008234940048e7303d200146b38001088e112473a8cad00260204024404b885600440208d25001239cc08181e9001a39c400180010772013c73a851500ce1cfc7f187050095013e2158011008234940048e73020607a4001800108aa036c381804b8ea6013c1074049837a323a00dd129195900560048515009500460088f3f195a01fc73c4011802204ac00481e9000a359c001803f01f643c2009c03f0ba2400436a4011800a03546b34009801a39c473b8009093e125c73793251ce500260048e75002210ac73b90a700b100460098e7b03ce002473a8e77001a39c404680051ace000400a8cad007e03ec2e880610d820bec3828011003500560028d671cee004c73d800100de01e402482fb003607fc6f481bf040236ac0048e750006005403940799cee0194039c20d1cdd01be73b8103021d012673b80131cf612fc0f3800d1ce202340028d67000240d480b87710d921cac37f806f1a4a023c0248073037a06fc05b8de9059607fc077830920aa39a2039c1e7001a39c404680031f5d01be0f380051ace000c0e28041098a01f416587f11cd1004e0f380091cea39dc0068e71011a00146b380030c520c0c0098d25008603d40e2804100de01849928e6f00ca0ee44e88ca7051a1bfc061406180be0182037c0131a4a01040048e751cee4c9402cc0a11cdd004e0048e7700b2004c08740598606079c0048e75001a39c404680051ace0164656805f007e03ec030cf930ba101661818e77041a39bc032810f03ce0034738808d0006000408193771f5e1d5c027c1bd02ba323a009ce75085610b48538e6e801339dc00080131c5a39bc004878f1959004e73b857f000600146b38e77001632b401f80fb00ee1b143ab86bb0de63f047ff800d1ce2) (q (ReplayFast.packedGroup 6 0x16d40a48f45045e249c2f981538e3a3c620a4c5a9137e0e848ed895080f301e4067812b873a26fa03cc9bb002a26a4095899700f20e441c681950cfa152c657407980f2003c3da82a30572249c18c82d50be60fb41ec844e825705240958927001e4b2c008414b87d62232095c0790572219411b800f07f6004203cc079132e04ac0a4c3e9136104ae4dd800f00f2265c48d80110f6a01dc493812b19a101e603c891a8287117489f4079801e47640084015802a26fa006c13b001901261ee810b2215005600a89b1028626e42cc89230092246c007801123b2265c4d1868f00f1050e0078011002a26c44dd8049123601dc493839d019e102c1fd8237044d02be3149338802b0054024c39d019e0e847688950802b02bc1ce80cf009200544dc83a112a204b619e924702434c242a24049873a033c4dd892706320e844a8833d015e01246fd82d6815f003c008891b07d247644cb408985ae49c430b4087810e04b404481430292048452787e6811302bc1d080888287050c04380af01121a2c34f86010742238a0a4c0af1b96050a044c1430112048405781491042005c6e587d28293050c043910d1069050e41580af07422402098d1dd02b5022609888511cba0222098c131073a02ba098c0af07422042096c41d050e1a24462412b87ae0fac45f41278d5208dc22e834a81ab0ae435880d4815f021c05782670d3e1a2443040af815e205404381270e4a219a093c087102a1a2c84c88728243021c08fc37f01e61a8a046c2670d65022e10380108113003c406408790f2022c3e68089010e072410387b2811702343f18879010e022c69388fa811b047c0908713011a23da091c54319d90236046808b024623ea090c12111a1047e08f884a824302240468120815f003c3f640ad815602bc05a87130342069415c8521003e00dc056857c824304842a941239b5e242208fce5d023d048627788c0823f003c404411d905e1cbc59e832081c319ec27b84f309ea00dc1b081530071037e24882688127024c04a80df01c24f22050c0a11519046e33a8be4820f1c64042810703bd0456150837a806f00dc2d881148233024c0874115856e043a089c039117e4e32088c09509f9043e310886d0c49043680780108217201c03941099d560ecc70e41058a62286a080c6910a4630ea07fc20b134e46c428940fd80223dc406740fba01e2b5a00dc90d003627540a289c281f3032426e841e81e703cc07c8bfb07c60ce207cc0f906fe0f2a07cc37f10a903de00780c481e72fec30440f19362050450640eb8c021512030c0611b360b3c7058e0f0a3e366206dc145208d03562d186210b5e19543b4402d835200b2067c96112be033c13386010c0e25044ad807307c6255c79340d38c220d62067c96312c101ce12b80731302033c04186011f16260a067c981019e08dc3598267029a2512067c359130100569db8014819b16b467440cb848a0e02062d259158d00a6324802881871a6413f40bf86f24a2205dd0c906ad02b62d483ae814b0a8c78c409f829a08dc04f40a1813a020c05080ad014a02fc1f480bb04ce3e2c8c689f7028e2eda05dc9f523b22ed2052c0a11da2029405d40c1a4c62aa41c740bb97ca02ec5e28dc5062102fe06080bf17ca2eb419e8bdd25862f1469d8310817f0cf4060926306b2096c12492c3060e02fc18840c181820d6412d824917f6099c44a830714710306060833d17ca29044fa8bad17ba478422d80e323b22ed46b484f30ad238d4900854481830cf412a930906b22f945ee92470a8902fe5ef897117ca37145e240b796f60c6452040ad8142029405b86b117ca02ec2d1831117f237145e280ad035502de5f280bb04ae02fc52080b7062102fe9db85a304aa005412340bb8c52491433a40b796f60c6434785a324fe1a9c151856d19a6485c85f920b178a06c459e40a584ce48bc18840a18142192a051c39d16f50286133837d1695027e0ad869e813b020c04e8af902b60dfc11b82550b46288404f89d3226e01f457883e915dd027e04e8af902b60954124825b06fe2bec342809f15de0fa457888cb1289027e2d18afb15f21a1424086a10a52027c30888af0f39027e57c881b062245cc47783db15e1027657d8f8b15f1020e0418979179d020e5e7841d17a102062dc8595044501fe2048e3080fb0b6426091e080f31a9c2b4856f0c2501de11e91f0802b005435440318062281a03ac23d07be30fa039c00f002101be68281548023004449d893d00ea01bc49a4011802224d403a893c8023004449f893d00e62a12008c93d002224fc881893c80eb24ec300922f126101be03783e3125901ce1f18931266224ba037c6070bda24c2033c4f3116d012e346863b0095018668f8d190a3e341a02fc11b137101764d48c050a722f1202cc00f1519014602d85c2809f0cf40b1400586c63b846628ee71a6e3a74001843b0009012e2ce85d8809326249ae891a808b37d47138e9d1d661b3469b4043945e298c1ce8a3480830aec6f8403f8b9a235a01ec1a90c5a4a847cf82a308b600b640e8392803f1ee4712401b82860504533401784aa1aa200ac5a3045e093413093b908ee00e2009c1952261004679382671255003605a871510c9002e55b850e801309540ad40079c024d640854005a0ae1f5a000c001265e31ca001c003000a) (ReplayFast.packedGroup 6 0x2c745b0827d0d32013a03fc07f0a89066e0be819303222e5c2548b6103330e74004419382fa063c61f818b031a05048ba8a548323062c0c6814122a9063e0c5818d028245540be8c4703162e5c103818d028201741f48beb1ee22d840e68097013629543548c4505d60d3400482a30cde378a0c6c00f03190176007805d031b05f4559405d8316003c166842b02fa01748378c04831728240bed21f2351055e079815381d609a458c412181e609a208dc00f200e2aca085c60707c600f2075c00f06c603ac13489eb09b629fa07ad1bd007903ae1d0836304d2410c50780eb18b2181c007803d157a30ac6db83dd181d03ae1b18269074208ec11b800f029a2af2071c00f157903565128ae706322c0c06a800f14d60e3c1c8832b0546325c1a6884f05ad035651280d5001e29aa06ac36503522c640ca81bd06321a1440f88230c0e00f464b8d83074a0e8c102852901aa0a8c16082d7012e03d40718ac3234613b42aa808681c733b40ab81de81ab0e341958c97069a360c0c7894c818316942d383ef018101ce0ad829508a601ca05bc5fd0c0e1512051c5f501d50286197878a813b2dcc5b7862d16d9020e1598da305d101664cf80d4807b00f402c80f312f1016601e80f3001e00f402c8359046e053436b40598b6a027201ec05916f62f9405b803d07422be4270864a807b095c051803d01422f940418bdd01c643ea05bc2570142020c52080b7047a042a01ec0a10106046c4fa803d148208f4807814d16923b4457c403d823627d40508be50106095c3258713007a2f72050c64b04ae046c4fa80a10146267c5ee815301c604820a9c11b13ea028c050899f02a62ed40be831082a706a461c40a184ae2dec52091eb1482095c05b810b046e334c5ee80a100922d22050c2571482028c05b80a10276042c11b8cd3023627d45d6914303be038c04b84868217403c16a871d169102862da83490141028e12b811b13ea2dec1a4889301462d2408585b5042e290464b820502a604ec050d0190141054e0ef80971a4e0a8c9bf867682172dec12b811b13ea020c0a98a41016e08f464b834f05b60814085415397ca020c12b811b13ea2dec0518b4910fa2be4270833d25ba2f72051c0a317c9046e0a98b490316290412b8be5031a18a4316826d023506365a4818b1482062457c833d031a33445ee418d96920634041818915f20cf496d418d83120d242da80a0831706241a48b7b04ae01dc0504049a01e08dc9e68048831340b400a418586862c5a0c1c25b06b10606295920282fb372400a417996c608f453a41778e6a0d3a05dd1d30175027604e8a6482e303cc2a2416f970e03cc5c3816f15c2003c3928a7882df2e0c5c38b850c02410c57041658bd6093416340f384ce1a8c7c58609001e05bc1338f8b050e1a24556816514a61a8c0798687186216a446392c7067e0f9460f416f84ce3e2c19c86a282cb099c7c582870d124e3c615815f06b1058e081808682bf08dc04640e7834a039a043c0871f5d0496043812482bb021c7d94155810e4cd2099c0870d5d00162d091db0d3245bc67d83d5000a00641f388d51c6a099c2d0844702663402002c5a123b649142d086990836179c3ba8005276e340a002d2450bce0f7c222844708920a743c4805305ba0012099c13316ee0bcc00a41539ee2050400a414994a230dc0a98c2902aa325c102831907be334c5f482370c5e05220aac0870632325c0f388bd0622055401a815d0cca4a045258103099218a41818be9206a4c7c43585ab0d920a8c22d8c211e320b5c41283e9195e30020aec3110b4617f46698545046e4b840a68b1482ab0c642d18cd3046e092459e84b305a9054e61b8a51192e081418c8077047a0526503834f05b6042e09d809703bd03f69cb854481974c7c151807999a608dc16a4009989601e40658bc70012310407e826707c62c7c603810b1e4d00260048a5702924e3a004c0fd001231040a4c6011891042e2968c2281fb487c34f40cb9896032c7938181163d032e4d58533184501e60078ab480e701cc75a865d1dc501ce32b86591d5d006e00d8d7280bf2854509862d142d00564b68015137501268b78544802b01e44dc800f002201cc4d880150092249c2f9831900ee453448d802b019d005603989b100f226e400a805f12463e7a024c079137201cc4d8800f002203f409d80cb019e403c11b887700922112065c0fd001e01e44dc80731362032c42283dd021632244df40cb80e626c4007801100f226e43078545019603f409d87b510fa442c43b89510216094c96388ee81fb01cc4d8800f002201e44dc80fd20322544307854502571a6413e8cea80e7003c039812b029203f4007801100e604ac03c89b902920d34195866f043a26fa0a4c21707d22112095c07300f226e400a805f024343d4090407380f226e400a8927063204ac0678605072e25448a6807300be497c30b871f0a8904ae4938319001e0044095898900e61c7416a407380f226e411b916f07be1514039862b04a104ae4938079137200544d4845f21ea15148f2800f02a6004203cc00f002204ac06789bb00f20524669823706960cac66882c5124d05262a289bb231226c203cc01500f204ac06789bb02aa26c40a485a91e8a334c85f822f046e0a8c78c892682ab16a40078011002a01e44dd812b019e)))) (q (q (ReplayFast.packedGroup 6 0x6004800500360f8c1ea80110b46014466993b70006188430f822909f622ac5218ecb008a00d406c90ff06163c1c0128d57053e114c2248001007e02fc8e1403f8ab616240ed8b2d02c200fa022c57b035a09ba01fc4231ae500d62d1862119a6293c760400380360f5400885a300a2334c9db8655242e44bc47c84fb148618446828f071aa2368c18780030d3608b42b0858916ee4a140b9400380360a7c00184491aae4edc2d18051242e13ec1f183751dee15842c480450c6e2cb447a85d3021100962d1805119a64edc1d4826311be0dc402b912a8037485c00880670036168c02888e70a09006e00880670b46006c2af8cd30ac208b434d80110066019c00d85a300a202ec2b08025025e0dd2012c5a3100644bc13c401b8b46067401e8cd300360a242c28a3e8037168c028801b1bd619548d9401b80223dd401a80330b46067402893b718fe160447888e126e600fc0b8869a8023168c0288cd3276e11cc2d58203045213ec0dd8da6800b00240029309000f00440038067276e334c1ed8d010036069c874812f0b4601441ad92171486186c6c588b10e4200f42c5858f147e0a4c4ba8ec101921fac3d388430ff2436c0308607040e42ba00dccd30b460144008800707b60d6c90b8a430c361c84137858504de00f42c0858911e21de40428b57017a036476080f90c6d00462d1805119a60f64239861b242e290a003c5a300a2334c033882707e603b443590bf0abe159430d8995239e2b142f285811c02003c8cf874d0fd2006a002c0090b46014466993b707aa001490b912f11f202dc00385ef272e09ec5218ec0800f168c9db8cd300a20f8c1ea8005242e44bc47c80b709f6033c2ef800700223554375857b10c5004609b8024800f003c1ef8cd3046e14a422a8d5700a6163c7428007022e0042067c5a3276e334c02883d5000a485c89788f9016e04d412e80cf04dd004600a8f230021033e2c2858108b102de27d800f046e111c22480b7076e1c3445f834705e6043406740b789f64e5c05b85e9117e34b205bd397053e290c765405b8c5a1b6a027c5fd00790026004811f00b5002602d80f3009e002458d83a11729013e00480b700b6099c02786011632042c5c9404f801e016c0278a7d01ba057c090404f80b6042c02780f31635034e1ed83e905063402027c0dd046e016c08580d300121a140af869f201e013c56a40dd86b2016a069c00f01e629a2063c3e5024501be087806f057a3b0205bcf8b00b5013e9db805b009e181c90b829b007901d61ac83df01a6092406e405b988e002403a8c3f016e2e5c1d08b1d00b6442c62284e1073a2d8202dc00900ea30fc0078b9715660e8458e80a304fa1a6402d832f19d62d8202dc0c7001201d461f801518421a3c2db805b007a003c559834d01b619cc09d8c0509d2240a02dc075187e311c301805b17d6442c0408c44818f003c559807507f630fa05bc00f156601d461f92cb14a901d60048b9700ea0e8458e407580ea013c05b899f025a311205bcb6103322e5a03ac00f1566295403a8b61188e01243348c4480eb311c0048075188a18b452a805b17d62e5c9138319067a0e34151861710fe0b5a03acc470012016c5f58075007a132c0638545016e1c5a063c075001e2acc02d88d322de092411b825b060e053458e4075809e016c469899305820a6a02dcc4700b630fc1ef807480ff0cf41c6838f057e0684077407580b630fc1f48c05007a0604610405b80b6180c007803d156601fc52a8075251a01fc02d8603007a013c01588d3009e0f441f0844e80ff016c0078ab30146013c05a807f05d221941488237201e05345b08dd5163901fe02d8603007a028c00482a300fe2d8415c92a1188901fe469804f070a01fc0ba91110bde3dcc2228c3480ff0e14004804f00520adc159807f0e820eac61a8b1d088a1a6413e8d8480ff002499c83ab1639016e02d8b6100fe046c52a407f80b62d8402791d1001e01fc559405b809e016c06380b514aa45740078ab2818f054c027800911a64efc2498c4502ae43f406382bf01de068414b40c78012054c9df8c450642295407e86610626031a0abc47111a6013c06c81570e3616c41a192111a15055e7998aa91ef9054e00484c31e7a49b432f8273188a18a41ff854481fb18a431880fc80b7016c02785b511a6054c52a802b04ca0f2445f8393034a33f43149281172d054e469804f016a442c62282b9124a0f2418988bf0cc2210431484e480ff00347b84069899600f2027c04f002a03cc03f815300d204863928ae480d3054c03f8069021627645828653226d042e1d0800880ff00240078a7d01e60e8453440698242003c90f8069155e2ac4085869e80d3055c027872501e6252a027c04f007a01fc03483e302ad01a603f921f00d2232c4fe406980d201fc939902d01e62c12034c07f001e271c0348a9882fb1a8429d816e80ff003c5598009172e28240a0839d16c240b458e801380261fd202ec013038d013e0c5818d028205f40c78c3f0322064c0278beb188e180c7b88a4b22162d8418985211889013e0be8c21031e30fc0c58b97040e10ac62386030336311402e9075009e151403f84090c563c0c23f865080bb05f40c78c3f188e180c02e83d71842062c5cb8207085646ec027842500fd013e0be818d03162e5c004902d073a) (q (ReplayFast.packedGroup 6 0x64e0008b008323000454a418f80022fa20c6c00117e5062e0008b7e831300045fa4183800227ea0c0c001142905f600089c082f70004509417580022a0a0b9c00114e905c60008a6e82cb0004550416380022e8a0b0c001182d057e0008c6482b700045974157800230ca0a9c00115d904de0008b0c826b000452641318002297a097c001146904b60008a5c82470004531412180021f9208fc0011751046e0008c68823300045fb411780022dca087c001187504360008b348217000460e410980022db207dc001169d03e60008a2e81eb00045b740f380022b72078c00116a903b6000884c81d7000442440e980022b2a071c001145103860008b3081bf00044f640dd8002279206ac001142d02360008a50810b000450d40838002319a03ec001139901d60008a0680e700044ef40678002280a030c0011831016e00081888043000452f8a5d0c5a298a00cc0011596016c0624001803203cc03383e30001006603380730031006e5d78394803303cc010823b046e006c00c80eb00c2276c5918a25168e2bfa00dc0f30036008403a823b04aa03ac11b800f003203ec535401b823e006c01080750476094c12280670a86024c2ab8c6f101e04a4420407580ce01ce079808480df28ec0044053812614bc288805280d713cc004401b8036019a01bc33d0d010086033801b023e019c2a1802107ca0f74031890301260f4c0a88ced0e5200da010c06f0032003c0358073004229cc1ce80e28043019c1ee806b003201bc2a180f3238a04ec010407380322f62037c01900d62f6400c806b01e64afc350840d18c20e8406a406b87c6019e033866b00d5019e0398f8b00d601cc037806704ce01d4098828e80eb01d4035807300de019c0ad823704ce44dc8b980030742275a03ac06b00fa099c039806f00ea09648b9836e80fb2fec039c06b0c120d6411b8f2300cd01be033806b06b208dc046806b00de019c3928b0e80df2fec03585a30d0a019c0378073007a0d641ef823701062c2c5118afd0d3e01f480789d515a2096403a408380d60d6411b808d00cd01ce342828723322c2a037c64f00cd01ae00c80f300d5019e041866b00e6037c11d823701ba168c0338685001e1a843b7806e81bf019c00783df01ea496206ecbfb00cd01ce039806781e6019c0078a7080e7003c039816f1f16099c1d08a6680eb4edc335807480e701cc041866b001e49645fd93b71f1601d6303803d11f201d40d292a280e71a14041800f24b203742b491790db6037c3148287001e020c2d1916110d649644138359263e19ac00782591a5a3b2c1c1876f053e355c0398ee681bf020c06e856922c503765fd818306f209241ac408380321c44007801922e62a92038c5b112660adc041807081a716a49e180d901d20acc16840c98c5a117c8828f30813f15c40b1408587ba000200cc0f30031018e27984f50cf6021200cc0c9003213cc27a867b00c6027c5818269010b0464070401981e6021404f8063003208ec06485b510762c0c1f280d3006f00dc15b835106d631341724085813e3e8c00cc237023e021400c93c30b2a16ea042c09f048a094c064808501e6034e2da81231075033e09d8902819303cc42a860116cd00fe15a83d7007d02fe1fb8492817b0adc19140bb8abe002205bcc710011027e04f82670c02003c06292c51b062c1c1d091e71465027e0798a30810b08dc06f406381e6018a025c543009501be54889c500fa2862033c00f119d018613480eb15cd0176295803c808b01145cd4057840e05043934045808a30a453b800918b60e845928c5702560be42a2404580ae2834022820713610116022806100ae2834033901900ba2c92033c05701e101865b18057141a003c55d93011361015e62d8b9b00ae2d8c1d08ed11649015e1ce8b9a80a7163c6f6404d8dce113a025c1590f26144c0108c95151205ea022c00f157500fe1f5828a806b00d40798c56806b00d401f80f3183100fe12a93c5004a00fc1f1803d0bd60fa41ac8bf5186e15142048c692486012c0048cf703620c3201fc2b525a900d60798c64804b4f1419e81651c6900760f38240803703cc0004003971e000c4b3400da01e3dc411b800c80232e3c342800f14f63e2c133809f15c5000e079801100062e2a008d24d0022006c47a869c8037006c00e4003800649341f1817c803b2e346e38b8e803714f401e83e3171600447c58b90802318045c6400795960cbc5b940058a1a4ce2001c001000a08dc007803d007e14f429b8a85029a251a000c83b000a000414a8ebf1606168c00e804d049222341ed825501b20fa400188bf0d021a0c68088b90252300c35040038b46354400385a300dd000641d83db07de006c1c1883b1606001401e80030c22000439085470089000e41d800500222c0c9db85a300060e0c012810f0f6e23a46804025a76e22fc2d1803d0452223463786810b161a6c01a8a3e800700941c1883b001e2c0c2d19373007a1444001803525e1011679e8a3e807f001411b800f007a3c8c92480c4806b10842f184b510d500961c1801b10762c0c9db8011000a003c1ed83ef004a273c470815101a600d498f8ecb1d8234b429340358b4600f46829237021e069c1bc857f0b060d5451f40258f3220ea00dc66b107500461f4883a800b0d6441d4003995626d4219843f1975) (ReplayFast.packedGroup 6 0xa8c01f8e81031d0476055805904aa044a056c0ab00b2044c27784e1261e02b40d691dd0059044e0e280ab034a495405e800102260e349bf832b067a031c0808263023a004a131c5990ce5044e055805924aa02f400082a30572004c2cc803f022509860c78119048a37120e2c1c519a20e3415182b1017a0004055805904c2004c0d0819524aa3cc42cc86192536116c12284e31869098600984ed02164a8403041c58156016419e81c509da0976085816f074204da12cc11903160e840c941c5817a0cdc01680ab07160cf41958059032a00040e280130b320d2c798823710ca04648588192838b0cdc016832b01564754056d255015a0c82055c0bd000202ac1c88d79071e0a8c15c82b5068a004c2cc81c50225095e080867304ab13bc087800303f70e840d641c5816a32442c881dd13960fac94541138c2a3f7412240aba4aa02aa077c62d1b8a063a05ed30901de02f44cf8013042e07f40ea864d0b3a1e440898615054607ec08c868d038907ee1f192f08227167408c868d0c2a0a8c08981c5833213b48ff867282270f8c0c782110ada3c02077c0bd133e004c10b8569261207f40ea859d200a07ea05ed25500b202ae08980bd017e162420c81db015603bc15880a9072619fc1a188e70385044e02c81c500de002404a83cd15d2044a0e2c0590389094e435801280bb01743cd4247832a0712010c019004208f412340ff81fe0d32128c135010a20fc07c424f81d2051c06a424d818a01a40c84247802600848a6809c848b06243168118848703a40a080d4848307cc1fd423b827608d603585128467031403e808b811600b464b8084846310ac267403d888200f2117c401007908b6202803c8457132401e42138a6600f2108c409007907b6301803c8013158400441c58ac600220e1c565001106c62398008835f11d400441a3834600220d4c1af0011058e23b800882ab11bc00440bf8af2002205ec57b001102060d8800880b306a4004405589f2002200fd0df003d00b6062802d00020154009801900b2028c42f405981d208440408059042605ca040c081007a137c016800100aa004c00c8081007a0f740b28f9f08b630d403e801521ae067a040c055005a0004956801280ab03a40168211000208ac0aa85a9017a00f430180810322058c20584731062197c0b984c30756124c05f817100aa0d6a05ec0bd0422055402c821a82ab03a401680010596070c0fe80a30d1a165c31887170bb645440aa8660817b08ac0748211038a102c05e883107c205cc27d83ab1b4e05c42b484bd03d908ae108871304350846115800901d208b400982110c6207f41ff845b237e067a116c0e900124aa40cf422b8c520846004822701d1058e07486290c62006443a81fc82ab0bfc0fa821102a901660c8802d00020164199803d02c613cc2a189a707a6241a0b1c163002600b400080e90b3205940cf84eb044b1a3c339832b0439058e074821102e901663148e25003100b606293090436058c074805903fa004c0c881c5033e34ec00482550d26478c92f803d08b60a8c47c802d063d030e06181fc82c703a411280130032058c11380088453491c0fe42279b8a067a0b1c175038a0e840b8819f0d1e1a9c1ce856902e6474c68481fd02c6340a01bc5a10d3200da112c6b10435088e94d82d50466000411b821fa2de07f210dc173043303a4109c39d02e908461ce83a102e613840b8420f87ba00f41f486030001082e02b8014840708f49408629014a4e5a0d3c00f00f90636007819082f7003c074416389f2473a0afc3ff03f9056e1ce80dc82af04d4084c0151b92023207fc32f065a03ca054c3450a11020e8858012808b069c004401382ae058c041820b008a004c0af8109001e0f6c054858107d203fc4c240a98026042405483e302be003c36d803d1ad21c84022817b02c600541b38207205a163c0ad802503fa075432685dc82bf020c00481570ada057c0c681eda2a207f20c6c0a926120422096d30100290426000816301060e840ad839d0212057c095918903f902a60b1812d02be01140bd80a9000201dc36740a980260f8c022817b01520634096815f02c348c401e40a982c6020c1058013015205ec01583e9000102a6096816302be02a400a401382c201140bd80130406056a009c00f008a058c0bd80830db607b41ce810900260052106c46d00010116022808302c6082e1ce8108808b01140ad81630742020a022c0451da20022022c163010601141d0815a840745b43674201a61207f2022c04502120cf4041918b02ad01160b1839d010500060008044800f000400340fd800203f204ec001013905e60008178809300040244105800204120a4c0010291017e000805e802b000400a4101800204020ffc001128500c600080308087000402141fd800215120fdc0010d5507e600083ce83ef00042de41f380024b8a0f8c0010a6107be000853483db00042a441eb8002456203dc00100f507a60008c0a83cb00044aa41e3800228720f0c00110890756000864283a3000418041cf800248920e6c0011e1d07260008b80838b000440541c3800220120e0c0010f9506fe00088ac837b000443d41bb8002242a0dbc001120906d60008c008367000461b41ad80022c520d5c00116b9067e0008aaa833b00045a1419b80022e920ccc00117cd))) (q (ReplayFast.packedGroup 6 0xa9c0e6839d025d00a60078011022e03ac0ce848100c2029c01480f9063202ac04e803b08da000494081e3192e198c1d1810303561a3c3538571024a1d3c118403b802202740ce81fd0076000494080b303f902ae00880f9022e067405581fd0c6200ec000818701670f7c02740ab8156025c008819d01f20c64236817905b502ae00880f9002206740b980ab022e11b4000820303c64ce426f86290356124c6e281b08157045c0fe8631007600042d182c90bf206c46e281aa8053004408b8061042e000401481fd014618c475d823721ca3572014c217000200440b980ed0156092c0698029113a38846f640ab802205cc0ce80a7046e35741898877076a04ec1028c911b2a2eba030c0f700c2004402380f4814f00441104093833a03cc1d0811680b7003c0b94051a1ae0052020d00f00820d3a024c0ab0011011e41f8014807f117c1928484806b01240004023846e08f40aa401f832a15a405b4009838649dc0044017807e005c15c882f22e20e341c884b9006a0ae41c68343068a45c441784b90722024c028801f0352008c0598110804702e40118046803f0ae41c6834522e220bc25c8391003e4dac7a381b1157d014615c838d068a0e4441780d7014e4dac0b188be806b024c1908925050a3d1c19384ab0cfa0ae4312801f035212bc6e14017806a0cf400b4035806a0434007803f01aa016c0164017802e0004009838d05464a6c09581d4806b00d400b80010026014419e92dc80a3004c01a862d002e00042cc8101001e00b47cf86a708b615a410e80c90cfe095c05d40358026046c01a8d09031d00d60cd80510235005e00b8025801e00b200bc02509fe005c08e4025807e049c009802501c200d406a40e1a3b200940938013021600d66848200804b0d24070825c802f0d2400b8013006a0cf40128228823b042c007802d024e046c0098349006a0cf401281fd1bf6497a01ac0e1005a049c01f80730026097401a80c920220052070c03f005a01cc0a39019069a038406481430025044e91d870a80e7035403983a101bd039e11b823d22de0002064c66f06560cb410e810c81830a8c38540ad823e0c6409140ab825206e40a78166815308cc0ba40a582b2097a01ac5b50c1a13fc0c081e5006a016c0704079a5e207f410881d50c9a3604288801504263bf202ac06b0e961a642d483ef148e058c60f404181ba051c078402781b60052008c02700fe039c0088153001e044c0ba40118082009c028800b0022168c0e2831919a608dc12d824905aa0a8c0548d1480830044013800b021a003c13580e88023009c02a807f01ce13b400580130022043400780e9029a0cb411b8695043d004602a8013004e002c008804100a30e840704041a55207ea008c19b25520042013c33d071e003c0ca805500fe039c01f81c5004e01e40568ea10ada03a408e811e804f010401383d9001501060d28195067a495400585a3145a4a1c1f68078804f06940d0819500fe039c02a803f24aa002c0288ea1195e15a422d83ed007201042718027223220cc2c94051834a015492a800b014a014413340a5832a003c03cc01300aa01fc07384ed038a3cc40c5819100f2062203fc00b00fe08dc2e1867d018101fe007807f07d2002a03fc1c500fe03a408f811b029a043419e82c480ff071403f813b069e05d40628f19247600aa03fc055001600fc92a83db07de49bc45f8195034a0304133801304c23cc406480aa809b02540e1402b82e20e840ba400b80160714000802b021a479c0bd402b80160cf400780a48017003c005818502fd002e0078001007e00ac92a81c5031a4b2c0058029074205c419e869900fe3ccc026419f841e4a04101863103f90636132817482ff05fc0e28001031a08f40ba83a102e22ebc005418d838a0fec06282c502e902960e2800101d2047c08d823d22ba479c0528469175e04320c2c67d031a067c0bf838b0c4905fe01f9255031a01540008185071e0cdc1a2833d03b6039c27685030a0e14a409d81d903ba085496f8015070605fc17941db838a031c0ed419f801e116c02a81c5000246fc965819e84cf00e41608cfd0c4a12e402341dba59603140ba824d063207b4332400b818a07f40058186815b02b4001418d80aa076c0c68265838a098e965800084973a6400941db8002004c0e2845f03b608f4659834b054619c419585fe83b7076c1254255801e05d2125c00f033d076e69d8012838b00fc091812f026201540468dc5074218c4071818f825607f20aaccd3000102fe03580b7038602fc75c4059871e0e340ca805905463a0209bc00f0109047603c833d071e065402a8ea1023615b40d94079867a0c641c682a30896000408e81fd24be01e4009411da3ca3c62073c03f026a003c0b2806102de0c640738001047a053409b833d04950296052839281cf04740fe800f02ca00fc92a85a122de08dc124814d026e0cf434c924523b62334386846d01cd047601f813500c2042c92a863102de0e8401d813700020cf41c781a511f2013c9404113a52e005202ac05924aa04740898055030a00242c4841911dd047608e81130385047601f8113001216240ed84190722396c0aa88b8822719fc1c7405580aa058c0e140ad8292067a047c08f10b902ae27781b2807f02ac02c819524aa071408984ef015a004c08e833d071a) (q (ReplayFast.packedGroup 6 0x19c024850b192501260008019000a019c02c806b09d2043c038802b07ba0464031804900261474050910a80b301c4002802b00160064040822100b207f41ce800300ee084202cc08100b2001400080870032000c34781bd0e96066c06381ed22161a9c0578012810f0e740384081810201640028067003213a4035806300260124077818881030164038800500ce0ff400c83dd073a00540de800307561a3c108821302a607f4066852f010213bc2928169029600641fe80cd07d605ac002801902a20d045d781388103162c1f5858100de272a02cc067000a00642b480710056000402c856d008202dc22d809503460e740cd900f21f608dc00981af189a0bb417282b3011d01de98c890280e30014033800b0032045c0d5808100ee07f41088543010e15a42b68041016e01ac11a81d301a222c403888470b25021e002800b022e020403b81fd22a203d2040c0050016024a03bc00500160ff400080ed00321c3c009807723b6150c391407783c6442a039d10b00260cfc0294067800200ac96580050016010a02ec23b1ee100ae00780050016086a002c02b002e0014033800f005a009c096811701ea06ac1d080f3000200ec09f801907460e9402e827d002a081c0a0834d069e0cc40e3832b047e101c0ca9399237e02dc035903b207e240c9aa4027802e009a033c01701be0674096802480570004033802b0037003c000807501aa060403e839d0632457403980dd0896028c19e82a3003501d600a8057840e325c02b80c480cf00040978043011a048c098817d07460e941d080e3001e0214095805d80ca07f40518411081e019a010c12300420002015d2cb04a9008611e817a800b01dc24c807500ba0194000910b002616e42cd8005025e048c098817d07460e9404040058002452c0fe85bf22ba008400780e9005600140ba40839106005203bc05d00ea01da040c067026d01de000910b002616e42df80210cca02b4336865f0d4a00c422d854f036101d602e801907ba00040f6800f048203da02ec05d000200641ee81ed0236005c00c83dd000207b403a839d033501d600c83dd03c501b61cc839b000207fc033c5c9047208fc01d813f02b9017600b83fd000201740fe82210e1e020a030c12d01bd017600b801907ba01ec10881ab00b30e7400140518062004a024cf390025011e0d8804180d602ea01cc0390102002201ac06b009100c6314863102bd00a602787168043003c0f94019803203dc0148021003207ac7b8801701e900a60108019030203dc098820b0335006600c80310042037c8ec816e8033008401880350032005c0204019806a00a40188021003244dc06a4019804200d40188029003244dc1a781c102fa051464b8f190632079c15182db074605dc07e8099010e131c9194035805200c401a8047000208f4084404780da006201ac021002e009c01891d9005300d411b8029006200840338019002e04d403b8154806b00d401480310042019c0858017026a0d3c3178141074a05dc1da403580520c6400b8134805303c4014810a806300840d38255001e022a00cc031006a00840188019008e00840078232808f4764013403b863a08241da402782b6035200cc0310042005c007801901aa07040be805f00ea01f49198dc90d1e325c1d283a3013e1a9a00cc00f0062004c0138019048a09640c88147022500660078021002e00c40098019000208cc023803b00ee0232023c077024500ee27585990449006600780210062004c00c83df004200ec1d08233028e017408981ac8077043c0748427196d006600780130c5a006412790468063009c0098199021607a40e78017036a1a3c0b781350632008403381bf001e059412e86a7044601dc2b682a3000216cc040920a804f004c0108027021607a40e7800f02ca09740f0811280530e740b74027804200a401380dd001e47640b94027806a004c01080270c5a0e841d283a3001e008411980170902008401d8195008e13ac0188d1b00e9011e0108047246613342638c970a0e051c0a281c1010d011e01081ef0a0d00ee0108017007607bc07180c1241500ee18c80890546482c1ca8073065644fa01ac02101be014400140298042009c1ce80df23360952013c013023e035401381170396048c8cd8024804f047c00b81230632026c0b682a3004e04348b68ea501d1009e19e8ea5072a475c0744021814e018401480270216046405c80130042045c19e80588043047c023812300260c641c2803b0112003c0748021006902e60308027023e042c02381230632325c10280b905b6025c0ef801502763fe408740b9804e042c0238123004605ea023c017022e003c02380e8804f003c05c8027038a005406d802d04a102e601381c5039d009e00880270052062c030819d0172004c31682a71e6a185430b8df90cde116c2b48247071102e6013825501570674011900e804f0044013405b8156004a013c05b004e073a059c04f030d02ae19e82c5046e491c10f405b80220e7402d40298052003c10c80ab0166168c3338028816702cc00080b9047a055a05cd00f005102ce00780b3005102ae0078029015602ce006802c8157004c00780290022018405582a7043602cc05c811f01ce3c6205cc0a70172166410640b98052018431693ca8167004c9e681fc81570044021403b8026) (ReplayFast.packedGroup 6 0x1e000c0028a4f0001000e000801907d200140168017001a06740308019000e0004006819b0006004c0c58d3b00d6001400583e300d2005c0ce83ab0012054c13b823b0e9601e2006c019000200141f18007002e003407a80fb013a01a40e4865f009e030a006c39d000d002e0028007002e06f41ce80ec800f003c00a8005005a005c08b800704863dc2003c005000202f410b8119022e001c08d40098032005400083e30b1616042c780b71dee0fbc28881070229001e00c8001000a0f8c03480a5005a02f47b8813b0912025c0728bd2800b003c0028009000e062a004c005025e002406f8175001a002c009400d800a04bc00480df03360064001811f0d1e05d493c8d3b0ad2004405b89910339002e00880aa8013066c000801907c60582002c001003200241f1801b000a01a40058130800b00240038001001a0064002806b07c6006c126891f0312060c09683a101f6064c01b80b303f9006e00d800d001205f40c08319003a48ca00dc00d00020064002806b07c601d40428131025a0e8407c80e3006e00a40fe400d801200840914009800200246698019000a01ac00d8001001a011467a80090b8500360028007017e0062004c01900020f6c00c8001000a01ac00d8007001a08d42e0807f003e00cc022806f0012160c0eb80b101b2354402a8220803f0064000800500d6006c680400d80320014035800d00370244026400d803205446808000800b001c00d800d0632001400e801f044d0016003801b000a0044010c07501a9007e003801b000a003418c801d00020e846e2814900b606b200ec0010c5218b40658012801b00040d9811b001a062200dc001011a247c091800d89de15b434786a70a9e3ce4314845b04a5002e03a8180800f00641f48000800b00140918005022e000400c80e9072e403c086835d004607540fb400580020e740d5868f09de15b4353854f0c52116c435809c8003001c007800d000a002c00e8001073a009c0214005801e006c00e8007001a00142b684ef0aa206541ce83a1003e03e489880e2803f000496580a88037003400d808c801b005c003801d000a0e74017801f0ada371478d90a108b6004c01880f4800b00ac00e800700420094000801900d600140068543134e0f4c00d8121026203e48c481fd0742038c3a584bd007100ae0108025003201ac00289030276006c7b88136804b0084012800b000203e40078027a59605ca010c01900d6001401280cf004100960138006804300740038001002e00640358005001a03b407a85431206269c1e9918903fa008401a84bd074203ca010c019000a01ac1e98543134e005c006804b0e4600b455380fe800f001c06a80210246005c0078117025a03a2010c01b000f00940058019000a0034007800701d2045c0008119069a403c09d80211206018c009811b0b3200fc885402580160064002800f01d2150c02e8116803f00740068119073a03ea002c005002e002c007801b010a07c400f401b8036007200fc001026207b46e74005801a00140008015003e009c0d580fb03c603d41098024804f0e7400e401f802a00340028001021e046408d821303da009200ec01d002e0674007817500c2007400b819d0032003400f800f02ea0cbc2a1818b023e000c01380131a7608ec1a64027803a005c0ce8019001a007c0078175065e018c7f78902803f0054006818b00060014109801f03360096034803c803f00040f6819a803b003c097826302e9003600f800d0039007e012801e801b003400f801700320f7400081e503da005c02482cb004e00ec01784ef0056153c377845b022e4aa40288dc4805f043c1ce81aa805707d400085c9047213bc2b5856d036e045c0cb919d073201b42a984610bc1007600f8019001e00b400e800d002e000402380410026116c7cf809d025a017a00ec00d003e005c00c85810ab20f74000800f005a00740358235038604ec0d8801322163dc40f1401d801a007c00b8049004e003400f8017000215a401681e5009200641ee81ed0b9200ec11b801d045600ac15182e5062600ba024c00301be047c5ac819c805f020c013402b803e005c006802d00320f74002802b004e467408b81ab0d1e13bc0178f8104260e841d183688057037c8ce819c803b007c00b800103ca00641ee81ed0b0200ac85185890596001433285851c563bcc1d9801d0426000a015c3d70031007e007800d00320f740028015009200ac0be8085025e02340828213069a1fd48b2802f003d0126091802b80560054006801907ba000411e915d069e07b40e8402b802a003403e817500ae0212006c00b001a003c10d400d801a01240158021201d00ae024839d00550126006800b01f2002c08b802b00320f7400080f503c64a040cf809c801b002c000800d00320f740f1910b0026014c15b91d110c900ae00580190002047c0ce802b0756054c0f2820f00e500ae005819d065e000494c812e800b0064002800b00ce01640dd804900ee240c0fc8221005602d41f583d703ba23545d7402b8032016402480771206000408c810f045e08b403d811f002a00ac0388065023607b4034900f047208fc7b8813d02661dcc885865f0732191a03bc071263200aa024c02b00e24c6400c80050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38001 : (runProg 6 (evenMask 217) (s38001,get4 s38001 0) p38001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h54 h58 h61 h64 h76 h84 h96 h98 h107 h112 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u34 := (R u98 Z1712 98)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u112 Z3293 112) 126) 128)
  have u124 := (R u128 (R u126 (R u112 Z3302 112) 126) 128)
  have u120 := (R u128 (R u126 (R u112 Z3304 112) 126) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s38001 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4300,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z749 71),Z5016,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1767,(R (R Z5759 u107 107) u124 124),Z1767,Z1767⟩,⟨Z2677,Z7405,Z2677,Z2677⟩⟩,⟨⟨(R u84 Z183 84),Z4476,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z961,(R (R Z5349 u96 96) u120 120),Z961,Z961⟩,⟨Z1924,Z6744,Z1924,Z1924⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7614,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4727 u120 120) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z5462 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2140,Z6898,Z2140,Z2140⟩,⟨Z3470,Z7831,Z3470,Z3470⟩⟩,⟨⟨Z547,(R (R Z4847 u76 76) u124 124),Z547,Z547⟩,⟨(R u84 Z1422 84),(R (R Z5608 u96 96) u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u128 (R u112 Z2486 112) 128),Z7157,(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4347,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z5210,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u107 107),(R (R Z5794 u107 107) u124 124),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7448 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z270,Z4568,Z270,Z270⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5380 u124 124),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1992 7),Z6788,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7673,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4774 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),Z5494,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2209,Z6953,Z2209,Z2209⟩,Z3524⟩,⟨⟨Z628,(R (R (R Z4873 u76 76) u107 107) u120 120),Z628,Z628⟩,⟨(R u31 Z1560 31),(R (R Z5646 u96 96) u127 127),(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨(R u121 Z2535 121),Z7197,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4403,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z885 u20 20),(R Z5256 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1839 u34 34) u164 164),(R Z5827 u127 127),(R (R Z1839 u34 34) u164 164),(R (R Z1839 u34 34) u164 164)⟩,⟨Z2848,Z7480,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4615 u107 107) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1067,(R Z5410 u124 124),Z1067,Z1067⟩,⟨Z2024,(R Z6844 u28 28),Z2024,Z2024⟩,⟨Z3355,(R Z7721 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z452,(R Z4799 u76 76),Z452,Z452⟩,⟨(R u121 Z1277 121),(R (R Z5518 u96 96) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2267 u48 48),Z7022,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3649⟩,⟨⟨Z654,(R Z4935 u124 124),Z654,Z654⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5678 u107 107) u124 124),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u98 Z2596 98),Z7272,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z4084⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4435 u96 96) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,(R (R Z5311 u120 120) u127 127),Z909,Z909⟩,⟨Z1888,(R (R Z5867 u120 120) u127 127),Z1888,Z1888⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7562 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4690 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1108,(R Z5433 u96 96),Z1108,Z1108⟩,⟨Z2069,Z6878,Z2069,Z2069⟩,⟨Z3413,(R (R Z7761 u28 28) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4824 u76 76) u124 124),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5564 u124 124),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7078,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3750⟩,⟨⟨Z705,(R Z4965 u127 127),Z705,Z705⟩,⟨(R u98 Z1751 98),(R (R Z5705 u120 120) u124 124),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2655,Z7295,Z2655,Z2655⟩,(R Z4246 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4307 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z772,(R Z5034 u124 124),Z772,Z772⟩,⟨Z1773,Z5774,Z1773,Z1773⟩,⟨(R Z2691 u20 20),Z7423,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4492,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z999 84),Z5358,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),Z6753,(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3021 57),Z7620,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4731 u124 124) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),Z5468,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),Z6910,(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3489,(R Z7835 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z553,(R (R Z4857 u76 76) u124 124),Z553,Z553⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5616 u96 96) u127 127),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u128 (R u112 Z2490 112) 128),Z7162,(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4356,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R Z5220 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),(R (R Z5805 u107 107) u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2825,Z7468,Z2825,Z2825⟩⟩,⟨⟨Z286,(R Z4580 u120 120),Z286,Z286⟩,⟨Z1044,(R (R Z5387 u107 107) u120 120),Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z6802,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3317,Z7677,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4783 u76 76) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5500 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2242,Z6976,Z2242,Z2242⟩,Z3548⟩,⟨⟨Z635,(R (R Z4881 u76 76) u124 124),Z635,Z635⟩,⟨(R u31 Z1565 31),(R (R (R Z5652 u96 96) u124 124) u127 127),(R u31 Z1565 31),(R u31 Z1565 31)⟩,⟨(R u121 Z2544 121),Z7211,(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4413 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z894 84),(R Z5268 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u98 Z1848 98),(R (R Z5836 u120 120) u127 127),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2863,Z7495,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z310 7),Z4628,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1075,(R (R Z5416 u120 120) u127 127),Z1075,Z1075⟩,⟨Z2036,Z6864,Z2036,Z2036⟩,⟨Z3373,(R Z7732 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z461,(R (R Z4804 u76 76) u107 107),Z461,Z461⟩,⟨Z1288,(R Z5530 u124 124),Z1288,Z1288⟩,⟨Z2306,Z7047,Z2306,Z2306⟩,Z3665⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4946,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1700 65),Z5693,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2617,(R Z7276 u116 116),Z2617,Z2617⟩,(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4448 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z928,Z5319,Z928,Z928⟩,⟨Z1898,(R (R (R Z5872 u120 120) u124 124) u127 127),Z1898,Z1898⟩,⟨(R u57 Z2940 57),(R Z7578 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4700 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5438 u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2083,Z6884,Z2083,Z2083⟩,⟨Z3424,(R Z7765 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z493,(R (R Z4832 u76 76) u96 96),Z493,Z493⟩,⟨(R u31 Z1358 31),(R Z5579 u124 124),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2401,Z7101,Z2401,Z2401⟩,Z3756⟩,⟨⟨(R u7 Z714 7),(R Z4979 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 Z1755 98),(R (R Z5723 u107 107) u124 124),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2659,(R Z7322 u28 28),Z2659,Z2659⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4315,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z782 u48 48),(R Z5049 u124 124),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1782,(R Z5780 u120 120),Z1782,Z1782⟩,⟨Z2738,Z7437,Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4506 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1007 84),Z5363,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u98 Z1963 98),Z6759,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u57 Z3031 57),(R Z7628 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4742 u76 76) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1177 u95 95),(R Z5475 u107 107),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u98 Z2177 98),(R Z6922 u28 28),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3501,(R Z7848 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z561,(R Z4863 u76 76),Z561,Z561⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z5624 u96 96) u107 107) u127 127),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u128 (R u112 Z2500 112) 128),(R Z7172 u116 116),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,(R (R Z4000 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4364 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z5234 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,(R (R Z5810 u107 107) u127 127),Z1825,Z1825⟩,⟨Z2830,(R Z7472 u116 116),Z2830,Z2830⟩⟩,⟨⟨Z291,(R Z4598 u107 107),Z291,Z291⟩,⟨Z1051,(R Z5394 u120 120),Z1051,Z1051⟩,⟨(R u71 Z2012 71),(R Z6816 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3322,(R Z7693 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4790 u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),(R (R Z5506 u120 120) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2250,(R Z6995 u28 28),Z2250,Z2250⟩,Z3609⟩,⟨⟨Z644,(R (R Z4892 u76 76) u124 124),Z644,Z644⟩,⟨(R u31 Z1579 31),Z5667,(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R u121 Z2551 121),Z7242,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R Z4042 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4419 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z901 84),(R (R Z5283 u107 107) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u98 Z1855 98),(R Z5856 u127 127),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R Z2874 u120 120),(R Z7520 u116 116),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4643 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,Z5421,Z1082,Z1082⟩,⟨Z2053,Z6869,Z2053,Z2053⟩,⟨Z3380,(R Z7751 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z473,(R (R Z4811 u76 76) u124 124),Z473,Z473⟩,⟨Z1316,(R Z5542 u107 107),Z1316,Z1316⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7053,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3690⟩,⟨⟨Z680,(R Z4953 u96 96),Z680,Z680⟩,⟨(R u98 Z1739 98),(R Z5697 u127 127),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2622,(R Z7281 u116 116),Z2622,Z2622⟩,Z4192⟩⟩,⟨⟨⟨Z152,(R (R Z4458 u96 96) u120 120),Z152,Z152⟩,⟨(R Z942 u20 20),(R Z5326 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1903,(R Z6729 u116 116),Z1903,Z1903⟩,⟨(R u57 Z2947 57),(R Z7591 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,(R Z4707 u127 127),Z334,Z334⟩,⟨(R u7 Z1132 7),Z5444,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2100 57),Z6888,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3430,(R Z7821 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z515,(R Z4838 u76 76),Z515,Z515⟩,⟨Z1376,(R (R Z5585 u120 120) u127 127),Z1376,Z1376⟩,⟨Z2418,(R Z7131 u28 28),Z2418,Z2418⟩,Z3818⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4997,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u98 Z1759 98),(R Z5745 u124 124),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R Z2663 u116 116),(R Z7356 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4268⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4322,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z805 u76 76) u96 96),Z5198,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1791,(R (R Z5786 u120 120) u124 124),Z1791,Z1791⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7441,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z263,Z4536,Z263,Z263⟩,⟨(R (R u84 Z1018 84) u116 116),Z5374,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1984 7),Z6773,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),(R Z7646 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4748 u76 76) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1197,Z5482,Z1197,Z1197⟩,⟨Z2198,Z6939,Z2198,Z2198⟩,Z3517⟩,⟨⟨Z620,(R (R Z4867 u76 76) u127 127),Z620,Z620⟩,⟨(R u31 Z1555 31),(R Z5638 u96 96),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R u57 Z2512 57),Z7190,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4008 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4372 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z873,(R Z5249 u107 107),Z873,Z873⟩,⟨Z1835,(R (R (R Z5815 u107 107) u120 120) u127 127),Z1835,Z1835⟩,⟨Z2834,Z7476,Z2834,Z2834⟩⟩,⟨⟨Z295,(R (R Z4610 u107 107) u120 120),Z295,Z295⟩,⟨Z1058,(R Z5405 u120 120),Z1058,Z1058⟩,⟨(R u71 Z2019 71),(R Z6837 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3328,Z7714,Z3328,Z3328⟩⟩,⟨⟨Z436,(R Z4795 u76 76),Z436,Z436⟩,⟨(R u121 Z1270 121),(R Z5511 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2257,Z7016,Z2257,Z2257⟩,Z3642⟩,⟨⟨Z650,(R (R Z4899 u76 76) u124 124),Z650,Z650⟩,⟨(R u1 Z1672 1),(R Z5674 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R Z7252 u28 28),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178)⟩,Z4060⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4428 u96 96),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u84 Z905 84),(R Z5301 u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1869 u116 116),(R (R Z5861 u120 120) u127 127),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2885,Z7546,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z321 71),Z4680,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5426,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2057,Z6873,Z2057,Z2057⟩,⟨Z3386,(R Z7755 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z485,(R (R Z4817 u76 76) u107 107),Z485,Z485⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5553 u107 107),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2334,Z7070,Z2334,Z2334⟩,Z3725⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4958,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u98 Z1744 98),(R Z5701 u127 127),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R Z2634 u179 179),(R Z7288 u116 116),(R Z2634 u179 179),(R Z2634 u179 179)⟩,Z4224⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4463 u96 96) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z948 84),(R Z5342 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1919,(R Z6738 u28 28),Z1919,Z1919⟩,⟨(R u121 Z2957 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4722 u120 120) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R Z5452 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6894,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3446,Z7827,Z3446,Z3446⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4843 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1390 u95 95),(R (R Z5595 u96 96) u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u112 Z2429 112),Z7153,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3824⟩,⟨⟨(R u71 Z736 71),Z5006,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1763 98),(R Z5755 u107 107),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2669,Z7383,Z2669,Z2669⟩,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4304 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z754 u95 95),(R Z5019 u124 124),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1768,(R (R Z5760 u107 107) u127 127),Z1768,Z1768⟩,⟨Z2678,Z7407,Z2678,Z2678⟩⟩,⟨⟨(R u84 Z186 84),(R Z4478 u107 107),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z969,(R (R Z5350 u96 96) u124 124),Z969,Z969⟩,⟨Z1928,Z6745,Z1928,Z1928⟩,⟨Z3018,(R Z7616 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4728 u120 120) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5464 u107 107),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R Z6899 u116 116),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3471,(R Z7832 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z548,(R (R Z4848 u76 76) u127 127),Z548,Z548⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z5611 u96 96),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u112 Z2487 112),Z7158,(R u112 Z2487 112),(R u112 Z2487 112)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4348,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),Z5212,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1814,(R (R Z5795 u107 107) u127 127),Z1814,Z1814⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7449 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z271,Z4570,Z271,Z271⟩,⟨Z1023,(R Z5381 u127 127),Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z6789,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7674,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4775 u76 76) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),(R Z5496 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2210 u171 171),(R Z6957 u116 116),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3545⟩,⟨⟨Z629,(R (R (R Z4874 u76 76) u107 107) u124 124),Z629,Z629⟩,⟨(R u31 Z1562 31),(R (R Z5648 u96 96) u124 124),(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨(R u121 Z2538 121),Z7198,(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4404,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z887 u20 20),(R Z5257 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1840 u34 34) u164 164),(R Z5830 u124 124),(R (R Z1840 u34 34) u164 164),(R (R Z1840 u34 34) u164 164)⟩,⟨Z2849,(R Z7484 u116 116),Z2849,Z2849⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4618 u107 107) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1070,(R Z5411 u127 127),Z1070,Z1070⟩,⟨Z2030,(R Z6845 u28 28),Z2030,Z2030⟩,⟨Z3357,Z7723,Z3357,Z3357⟩⟩,⟨⟨Z453,(R (R Z4800 u76 76) u96 96),Z453,Z453⟩,⟨(R u121 Z1279 121),(R (R Z5519 u96 96) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2279 112),(R Z7032 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3651⟩,⟨⟨Z657,Z4937,Z657,Z657⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5679 u107 107) u127 127),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7273,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z4100⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4440 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z910,(R (R Z5312 u124 124) u127 127),Z910,Z910⟩,⟨Z1893,(R (R Z5868 u124 124) u127 127),Z1893,Z1893⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7566 u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4691 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,(R (R Z5434 u96 96) u107 107),Z1114,Z1114⟩,⟨(R u112 Z2071 112),(R Z6879 u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3415,(R Z7762 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4825 u76 76) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1341,(R Z5575 u124 124),Z1341,Z1341⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7080 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3752⟩,⟨⟨(R u7 Z707 7),(R Z4966 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1752 98),(R (R Z5706 u120 120) u127 127),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2656,(R Z7297 u28 28),Z2656,Z2656⟩,(R Z4247 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4308 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z775,(R Z5044 u120 120),Z775,Z775⟩,⟨Z1776,(R Z5776 u120 120),Z1776,Z1776⟩,⟨(R Z2692 u20 20),Z7427,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4494,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5360 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u98 Z1951 98),(R Z6754 u28 28),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z3022 57),(R Z7621 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4732 u124 124) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R Z5470 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u98 Z2164 98),Z6911,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3491,(R Z7844 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z555,(R (R Z4859 u76 76) u107 107),Z555,Z555⟩,⟨Z1490,(R (R Z5619 u96 96) u107 107),Z1490,Z1490⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z7165 u116 116),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,(R Z3988 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4359 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R Z5221 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R (R Z5806 u107 107) u127 127),Z1818,Z1818⟩,⟨Z2826,Z7469,Z2826,Z2826⟩⟩,⟨⟨Z287,(R Z4582 u124 124),Z287,Z287⟩,⟨Z1046,(R (R Z5388 u107 107) u124 124),Z1046,Z1046⟩,⟨(R Z1998 u167 167),(R Z6804 u116 116),(R Z1998 u167 167),(R Z1998 u167 167)⟩,⟨Z3318,(R Z7690 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z421 65),(R Z4784 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z5501 u124 124),Z1235,Z1235⟩,⟨Z2244,(R Z6980 u116 116),Z2244,Z2244⟩,Z3550⟩,⟨⟨Z637,(R (R Z4882 u76 76) u127 127),Z637,Z637⟩,⟨(R u31 Z1566 31),(R Z5660 u120 120),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R u121 Z2547 121),(R Z7217 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4036 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4415 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z895,(R Z5274 u120 120),Z895,Z895⟩,⟨Z1849,(R (R Z5837 u124 124) u127 127),Z1849,Z1849⟩,⟨Z2864,Z7506,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z314 7),Z4631,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,(R (R Z5417 u124 124) u127 127),Z1076,Z1076⟩,⟨Z2042,Z6865,Z2042,Z2042⟩,⟨Z3375,(R Z7748 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z462,(R Z4805 u76 76),Z462,Z462⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5531 u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2308,Z7048,Z2308,Z2308⟩,Z3666⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4947,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1701 65),Z5694,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,Z7278,Z2619,Z2619⟩,(R Z4113 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4451 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z938 u20 20),Z5321,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1899,Z6713,Z1899,Z1899⟩,⟨(R u57 Z2941 57),Z7582,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4702 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5440 u96 96) u120 120),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),Z6885,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3425,(R (R Z7768 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z500,(R (R (R Z4835 u76 76) u96 96) u120 120),Z500,Z500⟩,⟨Z1369,(R Z5580 u127 127),Z1369,Z1369⟩,⟨Z2412,Z7112,Z2412,Z2412⟩,Z3757⟩,⟨⟨(R u7 Z716 7),(R Z4985 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1756 98),(R Z5730 u124 124),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R Z2660 u116 116),Z7326,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4316,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z783 u48 48),(R Z5052 u124 124),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1787,(R Z5781 u124 124),Z1787,Z1787⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7438,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4508 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1008 84),Z5367,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6760,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3032 57),(R Z7632 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4743 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,(R (R Z5478 u107 107) u120 120),Z1182,Z1182⟩,⟨(R (R Z2185 u110 110) u122 122),Z6926,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3503,(R Z7849 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z564,(R Z4864 u76 76),Z564,Z564⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5626 u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z7175,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4366 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R (R Z5244 u96 96) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1826,(R (R Z5812 u107 107) u124 124),Z1826,Z1826⟩,⟨Z2831,Z7473,Z2831,Z2831⟩⟩,⟨⟨Z292,(R Z4600 u107 107),Z292,Z292⟩,⟨Z1053,(R Z5395 u124 124),Z1053,Z1053⟩,⟨(R u71 Z2013 71),Z6823,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3323,(R (R Z7695 u28 28) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z428 65),(R Z4791 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),(R (R Z5507 u120 120) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2251,(R Z6996 u28 28),Z2251,Z2251⟩,Z3610⟩,⟨⟨Z646,(R (R Z4893 u76 76) u127 127),Z646,Z646⟩,⟨(R u31 Z1614 31),(R Z5669 u120 120),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2556,Z7244,Z2556,Z2556⟩,(R (R Z4043 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4420 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z902 84),(R (R Z5284 u107 107) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u98 Z1857 98),(R Z5857 u120 120),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7525 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4644 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,(R Z5422 u107 107),Z1088,Z1088⟩,⟨(R Z2054 u48 48),Z6870,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3382,(R (R Z7752 u28 28) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z476,(R (R Z4812 u76 76) u127 127),Z476,Z476⟩,⟨Z1317,(R Z5548 u120 120),Z1317,Z1317⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7056,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3691⟩,⟨⟨Z683,Z4954,Z683,Z683⟩,⟨(R u98 Z1740 98),Z5698,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2623,Z7282,Z2623,Z2623⟩,Z4195⟩⟩,⟨⟨⟨Z156,(R (R Z4459 u96 96) u120 120),Z156,Z156⟩,⟨Z943,Z5334,Z943,Z943⟩,⟨Z1905,Z6731,Z1905,Z1905⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7592 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4712 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R Z5445 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),Z6889,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3441,Z7823,Z3441,Z3441⟩⟩,⟨⟨Z518,(R Z4839 u76 76),Z518,Z518⟩,⟨Z1377,(R (R Z5586 u124 124) u127 127),Z1377,Z1377⟩,⟨(R Z2423 u48 48),(R Z7133 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3821⟩,⟨⟨(R u7 Z723 7),(R Z4999 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1760 98),(R Z5748 u124 124),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R Z2664 u116 116),(R Z7358 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4324,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,(R Z5206 u124 124),Z811,Z811⟩,⟨Z1794,(R (R Z5787 u120 120) u127 127),Z1794,Z1794⟩,⟨Z2758,Z7443,Z2758,Z2758⟩⟩,⟨⟨Z267,(R Z4544 u120 120),Z267,Z267⟩,⟨(R (R u84 Z1019 84) u116 116),Z5376,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1986 7),(R Z6783 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z7648 u28 28),(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z386,(R (R Z4749 u76 76) u124 124),Z386,Z386⟩,⟨Z1198,(R Z5485 u120 120),Z1198,Z1198⟩,⟨Z2204,Z6940,Z2204,Z2204⟩,Z3519⟩,⟨⟨Z621,(R (R Z4870 u76 76) u107 107),Z621,Z621⟩,⟨(R u31 Z1556 31),(R (R Z5641 u96 96) u124 124),(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨(R u57 Z2515 57),Z7191,(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨Z35,Z4384,Z35,Z35⟩,⟨Z881,Z5250,Z881,Z881⟩,⟨Z1836,(R (R (R Z5816 u107 107) u124 124) u127 127),Z1836,Z1836⟩,⟨Z2836,(R Z7477 u116 116),Z2836,Z2836⟩⟩,⟨⟨Z296,(R (R Z4612 u107 107) u120 120),Z296,Z296⟩,⟨Z1060,(R Z5406 u124 124),Z1060,Z1060⟩,⟨(R u71 Z2021 71),(R Z6841 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3351,(R Z7716 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z440,(R (R Z4796 u76 76) u120 120),Z440,Z440⟩,⟨(R u121 Z1271 121),(R (R Z5512 u96 96) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2258,Z7018,Z2258,Z2258⟩,Z3644⟩,⟨⟨Z651,(R (R (R Z4901 u76 76) u120 120) u124 124),Z651,Z651⟩,⟨(R u1 Z1677 1),(R Z5675 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7253 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4068⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4430 u96 96),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u84 Z906 84),(R Z5305 u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1871,(R (R Z5862 u124 124) u127 127),Z1871,Z1871⟩,⟨Z2888,Z7548,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z322 71),(R Z4682 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5428 u120 120),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u112 Z2058 112),Z6874,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3388,(R Z7756 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z486,(R Z4820 u76 76),Z486,Z486⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5556 u107 107) u120 120),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2336,(R Z7072 u28 28),Z2336,Z2336⟩,Z3727⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4960,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 Z1746 98),(R Z5702 u120 120),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R Z2635 u179 179),Z7289,(R Z2635 u179 179),(R Z2635 u179 179)⟩,Z4236⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4464 u96 96) u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z950 84),(R (R Z5343 u96 96) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1920,Z6741,Z1920,Z1920⟩,⟨(R u121 Z2961 121),(R Z7596 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4723 u120 120) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5453 u127 127),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u121 Z2128 121),Z6895,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3447,(R Z7828 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4844 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1391,(R (R Z5596 u96 96) u124 124),Z1391,Z1391⟩,⟨(R u112 Z2431 112),Z7154,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3825⟩,⟨⟨(R u71 Z740 71),(R Z5010 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1764 98),(R Z5756 u107 107),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2671,Z7384,Z2671,Z2671⟩,Z4292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4305 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,(R Z5023 u107 107),Z758,Z758⟩,⟨Z1770,(R Z5766 u124 124),Z1770,Z1770⟩,⟨Z2680,(R Z7413 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R Z189 u76 76),(R Z4480 u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z997 84),Z5353,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R Z6746 u116 116),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3019 57),Z7618,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4729 u124 124) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),Z5465,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6900,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3472,Z7833,Z3472,Z3472⟩⟩,⟨⟨Z550,(R (R Z4850 u76 76) u107 107),Z550,Z550⟩,⟨Z1447,(R (R Z5614 u96 96) u120 120),Z1447,Z1447⟩,⟨(R u128 (R u112 Z2488 112) 128),Z7159,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4350,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z827 1),Z5216,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1815 u107 107),(R Z5802 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7450 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z272,Z4571,Z272,Z272⟩,⟨Z1030,(R Z5384 u107 107),Z1030,Z1030⟩,⟨(R u7 Z1995 7),(R Z6791 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u31 Z3231 31),Z7675,(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4781 u76 76) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1209 84),(R Z5497 u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2212 u171 171),(R Z6961 u28 28),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3546⟩,⟨⟨Z631,(R (R (R Z4875 u76 76) u107 107) u127 127),Z631,Z631⟩,⟨(R u31 Z1563 31),(R (R (R Z5650 u96 96) u120 120) u124 124),(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨(R u121 Z2541 121),(R Z7200 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4408,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z891 84),(R Z5259 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u98 Z1845 98),(R Z5833 u124 124),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2850,(R Z7488 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4619 u107 107) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1072,(R Z5413 u124 124),Z1072,Z1072⟩,⟨Z2031,(R (R Z6846 u28 28) u116 116),Z2031,Z2031⟩,⟨Z3359,(R Z7728 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z456,(R Z4801 u76 76),Z456,Z456⟩,⟨(R u121 Z1280 121),Z5527,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),(R Z7036 u116 116),(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,Z3661⟩,⟨⟨Z663,Z4942,Z663,Z663⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5685 u124 124),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2613,Z7274,Z2613,Z2613⟩,Z4103⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4446 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z915,Z5315,Z915,Z915⟩,⟨Z1894,(R (R Z5869 u120 120) u124 124),Z1894,Z1894⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7568 u28 28),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z328 71),Z4696,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5435 u96 96),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u112 Z2074 112),(R Z6881 u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3420,(R Z7763 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z491,(R (R Z4828 u76 76) u96 96),Z491,Z491⟩,⟨(R u31 Z1352 31),(R Z5576 u127 127),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7089,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3753⟩,⟨⟨(R u7 Z710 7),(R Z4977 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1753 98),(R (R Z5707 u124 124) u127 127),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2657,Z7301,Z2657,Z2657⟩,(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4311 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z779,(R Z5045 u124 124),Z779,Z779⟩,⟨Z1777,(R Z5777 u124 124),Z1777,Z1777⟩,⟨Z2719,Z7428,Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4502 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5361 u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1954,Z6757,Z1954,Z1954⟩,⟨(R u57 Z3029 57),Z7622,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4736 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R Z5471 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2166,Z6913,Z2166,Z2166⟩,⟨Z3498,Z7845,Z3498,Z3498⟩⟩,⟨⟨Z557,(R Z4860 u76 76),Z557,Z557⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z5622 u96 96) u107 107) u120 120),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u112 Z2498 112),(R Z7168 u116 116),(R u112 Z2498 112),(R u112 Z2498 112)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4360 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R Z5222 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,(R (R Z5808 u107 107) u120 120),Z1823,Z1823⟩,⟨Z2827,Z7470,Z2827,Z2827⟩⟩,⟨⟨Z288,(R Z4584 u124 124),Z288,Z288⟩,⟨Z1047,(R (R Z5389 u107 107) u127 127),Z1047,Z1047⟩,⟨(R u71 Z2007 71),(R Z6808 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3319,(R Z7691 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z422 65),(R Z4787 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R Z5502 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2245,Z6986,Z2245,Z2245⟩,Z3551⟩,⟨⟨Z638,(R Z4889 u76 76),Z638,Z638⟩,⟨(R u31 Z1574 31),(R Z5661 u124 124),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u121 Z2548 121),Z7221,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4038 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4416 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z897,(R Z5275 u124 124),Z897,Z897⟩,⟨Z1851,(R Z5854 u120 120),Z1851,Z1851⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7510 u116 116),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4632,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,(R Z5418 u96 96),Z1077,Z1077⟩,⟨Z2046,Z6866,Z2046,Z2046⟩,⟨Z3376,(R Z7749 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z465,(R Z4807 u76 76),Z465,Z465⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5539 u120 120),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2310,Z7049,Z2310,Z2310⟩,Z3670⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4950 u124 124),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1703 65),(R Z5695 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,Z7279,Z2620,Z2620⟩,(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4452 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z940 u20 20),(R Z5324 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1900,Z6725,Z1900,Z1900⟩,⟨(R u57 Z2945 57),(R Z7586 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4703 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5441 u96 96) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),Z6886,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3427,Z7818,Z3427,Z3427⟩⟩,⟨⟨Z503,(R (R (R Z4836 u76 76) u96 96) u124 124),Z503,Z503⟩,⟨Z1370,(R Z5582 u124 124),Z1370,Z1370⟩,⟨Z2413,Z7122,Z2413,Z2413⟩,Z3795⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z4989 u96 96) u124 124),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u98 Z1757 98),(R Z5741 u124 124),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R Z2661 u116 116),Z7337,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4263 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4319 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u112 Z788 112),(R (R Z5054 u120 120) u124 124),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1788,(R Z5782 u127 127),Z1788,Z1788⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7439,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4512 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5371 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1977,(R Z6762 u116 116),Z1977,Z1977⟩,⟨(R u57 Z3033 57),Z7637,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4745 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1184,(R (R Z5479 u107 107) u124 124),Z1184,Z1184⟩,⟨Z2194,Z6934,Z2194,Z2194⟩,⟨Z3505,Z7850,Z3505,Z3505⟩⟩,⟨⟨Z599,(R (R Z4865 u76 76) u120 120),Z599,Z599⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z5629 u96 96) u120 120),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2507,Z7182,Z2507,Z2507⟩,(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4367 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,(R (R Z5245 u96 96) u124 124),Z859,Z859⟩,⟨Z1827,(R (R Z5813 u107 107) u127 127),Z1827,Z1827⟩,⟨Z2832,Z7474,Z2832,Z2832⟩⟩,⟨⟨Z293,(R Z4602 u107 107),Z293,Z293⟩,⟨Z1054,(R Z5396 u127 127),Z1054,Z1054⟩,⟨(R u71 Z2016 71),Z6833,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3325,(R Z7696 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z430 65),(R Z4793 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),(R (R Z5508 u124 124) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2252,(R Z6997 u28 28),Z2252,Z2252⟩,Z3611⟩,⟨⟨Z647,(R (R Z4895 u76 76) u120 120),Z647,Z647⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5670 u124 124),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2560,(R Z7246 u116 116),Z2560,Z2560⟩,(R (R Z4044 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4422 u96 96),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u84 Z903 84),(R Z5290 u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u98 Z1859 98),(R Z5858 u124 124),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7527 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4674,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5423,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z2055 u48 48),Z6871,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3384,(R Z7753 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z483,(R (R Z4813 u76 76) u96 96),Z483,Z483⟩,⟨Z1322,(R Z5549 u124 124),Z1322,Z1322⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z7058 u28 28),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3692⟩,⟨⟨Z689,Z4956,Z689,Z689⟩,⟨(R u98 Z1741 98),(R Z5699 u120 120),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2630,Z7284,Z2630,Z2630⟩,(R Z4204 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4460 u96 96) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z945 84),(R Z5338 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1911,Z6733,Z1911,Z1911⟩,⟨(R u121 Z2955 121),(R Z7593 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4714 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5449,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u121 Z2117 121),Z6890,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3443,Z7824,Z3443,Z3443⟩⟩,⟨⟨Z519,(R (R Z4840 u76 76) u107 107),Z519,Z519⟩,⟨(R Z1388 u95 95),(R Z5588 u96 96),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2425 u48 48),(R Z7134 u28 28),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3822⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z5000 u124 124),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u98 Z1761 98),(R (R Z5750 u120 120) u124 124),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2667,(R (R Z7360 u28 28) u116 116),Z2667,Z2667⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4334 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),Z5208,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,(R (R Z5788 u124 124) u127 127),Z1797,Z1797⟩,⟨Z2761,(R Z7446 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z268,(R Z4554 u107 107),Z268,Z268⟩,⟨(R (R u84 Z1020 84) u116 116),Z5377,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1987 7),Z6786,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z7650 u28 28) u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z387,(R Z4772 u76 76),Z387,Z387⟩,⟨Z1202,(R Z5486 u124 124),Z1202,Z1202⟩,⟨Z2206,Z6942,Z2206,Z2206⟩,Z3521⟩,⟨⟨Z623,(R (R Z4871 u76 76) u107 107),Z623,Z623⟩,⟨(R u31 Z1557 31),(R (R Z5642 u96 96) u127 127),(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨(R u57 Z2518 57),(R Z7192 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4392,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z882,Z5253,Z882,Z882⟩,⟨Z1837,(R Z5825 u120 120),Z1837,Z1837⟩,⟨Z2838,Z7478,Z2838,Z2838⟩⟩,⟨⟨Z298,(R (R Z4613 u107 107) u124 124),Z298,Z298⟩,⟨Z1062,(R Z5407 u127 127),Z1062,Z1062⟩,⟨(R u71 Z2022 71),(R Z6842 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3352,Z7718,Z3352,Z3352⟩⟩,⟨⟨Z443,(R (R Z4797 u76 76) u124 124),Z443,Z443⟩,⟨(R u121 Z1274 121),(R Z5515 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2262,Z7019,Z2262,Z2262⟩,Z3645⟩,⟨⟨Z652,(R (R (R Z4902 u76 76) u120 120) u127 127),Z652,Z652⟩,⟨(R (R Z1680 u34 34) u161 161),(R Z5676 u107 107),(R (R Z1680 u34 34) u161 161),(R (R Z1680 u34 34) u161 161)⟩,⟨(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R Z7254 u28 28),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178)⟩,(R Z4072 u96 96)⟩⟩,⟨⟨⟨Z88,(R Z4432 u96 96),Z88,Z88⟩,⟨Z907,(R Z5308 u124 124),Z907,Z907⟩,⟨Z1872,(R Z5864 u124 124),Z1872,Z1872⟩,⟨Z2897,Z7549,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z324 71),(R Z4684 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1103,(R Z5429 u124 124),Z1103,Z1103⟩,⟨(R u112 Z2061 112),Z6875,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3390,(R (R Z7757 u28 28) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z487 u76 76),(R Z4822 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1338 u122 122),(R (R Z5557 u107 107) u124 124),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2339,Z7076,Z2339,Z2339⟩,Z3729⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4963 u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 Z1749 98),(R Z5703 u124 124),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2651,(R Z7292 u116 116),Z2651,Z2651⟩,Z4240⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4466 u96 96) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z952 84),(R Z5344 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1922,Z6742,Z1922,Z1922⟩,⟨(R u121 Z2962 121),Z7612,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4724 u120 120) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),Z5454,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2131 u107 107),Z6896,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3449,Z7829,Z3449,Z3449⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4845 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1392 u95 95),(R (R Z5597 u96 96) u127 127),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7155,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3854⟩,⟨⟨(R u71 Z742 71),Z5013,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R Z5757 u107 107),Z1765,Z1765⟩,⟨Z2672,Z7385,Z2672,Z2672⟩,Z4295⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4306 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z770,(R (R Z5027 u107 107) u124 124),Z770,Z770⟩,⟨Z1771,(R Z5767 u127 127),Z1771,Z1771⟩,⟨Z2683,Z7417,Z2683,Z2683⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4484,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),(R Z5354 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),Z6747,(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3020 57),Z7619,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4730 u124 124) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),Z5467,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),Z6902,(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3475,Z7834,Z3475,Z3475⟩⟩,⟨⟨Z551,(R Z4853 u76 76),Z551,Z551⟩,⟨(R u31 Z1461 31),(R (R Z5615 u96 96) u124 124),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u112 Z2489 112),Z7160,(R u112 Z2489 112),(R u112 Z2489 112)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4351,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R Z5219 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u107 107),(R (R Z5804 u107 107) u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2771 u125 125),(R (R Z7451 u28 28) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z285,(R Z4578 u120 120),Z285,Z285⟩,⟨Z1032,(R Z5386 u107 107),Z1032,Z1032⟩,⟨(R u7 Z1996 7),Z6800,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7676 u116 116),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4782 u76 76) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1220 84),(R Z5498 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2215 u171 171),Z6965,(R Z2215 u171 171),(R Z2215 u171 171)⟩,Z3547⟩,⟨⟨Z632,(R (R Z4880 u76 76) u120 120),Z632,Z632⟩,⟨(R u31 Z1564 31),(R (R (R Z5651 u96 96) u120 120) u127 127),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u121 Z2542 121),Z7209,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4412 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z892 84),(R Z5266 u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u98 Z1846 98),(R (R Z5835 u120 120) u124 124),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2851,(R Z7491 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4620 u107 107) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1074,(R (R Z5415 u120 120) u124 124),Z1074,Z1074⟩,⟨Z2033,(R Z6847 u28 28),Z2033,Z2033⟩,⟨Z3372,Z7729,Z3372,Z3372⟩⟩,⟨⟨Z459,(R Z4803 u76 76),Z459,Z459⟩,⟨Z1282,(R Z5529 u120 120),Z1282,Z1282⟩,⟨Z2295,(R Z7043 u28 28),Z2295,Z2295⟩,Z3663⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4944,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1698 65),(R Z5686 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2616,Z7275,Z2616,Z2616⟩,Z4104⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4447 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,Z5317,Z917,Z917⟩,⟨Z1897,(R (R Z5871 u124 124) u127 127),Z1897,Z1897⟩,⟨(R u57 Z2939 57),Z7572,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4698 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1125 u118 118),(R Z5437 u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2079 u120 120),(R Z6883 u116 116),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3422,(R (R Z7764 u28 28) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4829 u76 76) u96 96) u107 107),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1355,(R Z5578 u120 120),Z1355,Z1355⟩,⟨(R Z2347 u125 125),(R Z7097 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3754⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z4978 u127 127),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u98 Z1754 98),(R Z5715 u124 124),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2658,Z7314,Z2658,Z2658⟩,(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4314,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z780 u48 48),(R Z5046 u127 127),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1779,(R Z5778 u127 127),Z1779,Z1779⟩,⟨Z2735,Z7431,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4504 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1004 84),(R Z5362 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u98 Z1957 98),Z6758,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z3030 57),Z7624,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4739 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R Z5472 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u98 Z2171 98),Z6920,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3500,(R Z7846 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z559,(R Z4862 u76 76),Z559,Z559⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z5623 u96 96) u107 107) u124 124),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u128 (R u112 Z2499 112) 128),(R Z7170 u116 116),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4362 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R Z5233 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,(R (R Z5809 u107 107) u124 124),Z1824,Z1824⟩,⟨Z2828,Z7471,Z2828,Z2828⟩⟩,⟨⟨Z290,(R Z4586 u127 127),Z290,Z290⟩,⟨Z1049,Z5391,Z1049,Z1049⟩,⟨(R u71 Z2010 71),Z6812,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3321,(R Z7692 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z424 65),(R Z4789 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R Z5504 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2246,(R Z6990 u116 116),Z2246,Z2246⟩,Z3608⟩,⟨⟨Z641,(R (R Z4891 u76 76) u120 120),Z641,Z641⟩,⟨(R u31 Z1577 31),(R Z5663 u107 107),(R u31 Z1577 31),(R u31 Z1577 31)⟩,⟨(R u121 Z2550 121),Z7232,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R (R Z4040 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4418 u127 127),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z899,(R Z5276 u127 127),Z899,Z899⟩,⟨Z1853,(R Z5855 u124 124),Z1853,Z1853⟩,⟨(R (R Z2873 u120 120) u127 127),Z7516,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4640 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,Z5419,Z1079,Z1079⟩,⟨(R Z2052 u48 48),(R Z6867 u116 116),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3378,(R Z7750 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z472,(R (R Z4810 u76 76) u120 120),Z472,Z472⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5540 u124 124),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7051 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3689⟩,⟨⟨Z679,Z4952,Z679,Z679⟩,⟨(R u65 Z1704 65),(R Z5696 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2621,Z7280,Z2621,Z2621⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4456 u96 96),Z141,Z141⟩,⟨(R Z941 u20 20),(R Z5325 u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1902,Z6727,Z1902,Z1902⟩,⟨(R u57 Z2946 57),(R Z7590 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4706 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,Z5443,Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z6887,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3428,Z7820,Z3428,Z3428⟩⟩,⟨⟨Z514,(R (R (R Z4837 u76 76) u96 96) u127 127),Z514,Z514⟩,⟨Z1375,(R (R Z5584 u120 120) u124 124),Z1375,Z1375⟩,⟨Z2415,(R Z7130 u28 28),Z2415,Z2415⟩,Z3799⟩,⟨⟨(R u7 Z720 7),(R (R Z4990 u96 96) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1758 98),(R Z5742 u127 127),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R Z2662 u116 116),Z7347,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4264 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4320 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u112 Z799 112),(R (R Z5056 u124 124) u127 127),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1790,(R Z5784 u124 124),Z1790,Z1790⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7440,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z247,Z4532,Z247,Z247⟩,⟨(R u84 Z1013 84),(R Z5373 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1981 7),Z6772,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),(R Z7641 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4746 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1191,(R (R Z5480 u107 107) u127 127),Z1191,Z1191⟩,⟨Z2196,(R Z6936 u28 28),Z2196,Z2196⟩,⟨Z3506,(R Z7851 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z609,(R (R Z4866 u76 76) u124 124),Z609,Z609⟩,⟨(R u31 Z1554 31),(R (R Z5630 u96 96) u124 124),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u57 Z2509 57),Z7189,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4368 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,(R (R Z5246 u96 96) u127 127),Z864,Z864⟩,⟨Z1828,(R (R (R Z5814 u107 107) u120 120) u124 124),Z1828,Z1828⟩,⟨Z2833,Z7475,Z2833,Z2833⟩⟩,⟨⟨Z294,(R Z4603 u107 107),Z294,Z294⟩,⟨Z1056,Z5403,Z1056,Z1056⟩,⟨(R u71 Z2018 71),Z6835,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3326,Z7712,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),(R Z4794 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),(R Z5509 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2256,(R (R Z6999 u28 28) u116 116),Z2256,Z2256⟩,Z3613⟩,⟨⟨Z649,(R (R Z4896 u76 76) u124 124),Z649,Z649⟩,⟨Z1659,(R Z5671 u127 127),Z1659,Z1659⟩,⟨Z2564,(R Z7251 u28 28),Z2564,Z2564⟩,(R (R Z4046 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4423 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z904 84),(R Z5291 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1862,(R (R Z5860 u120 120) u124 124),Z1862,Z1862⟩,⟨Z2884,(R (R Z7529 u28 28) u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z320 71),Z4676,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5425,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z2056 u48 48),(R Z6872 u116 116),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3385,(R Z7754 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z484,(R Z4816 u76 76),Z484,Z484⟩,⟨Z1328,(R Z5550 u127 127),Z1328,Z1328⟩,⟨Z2332,Z7062,Z2332,Z2332⟩,Z3696⟩,⟨⟨(R Z700 u110 110),(R Z4957 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u98 Z1743 98),(R Z5700 u124 124),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2632,(R Z7285 u116 116),Z2632,Z2632⟩,Z4216⟩⟩,⟨⟨⟨Z163,(R (R Z4462 u96 96) u124 124),Z163,Z163⟩,⟨(R u84 Z947 84),(R Z5340 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1914,Z6735,Z1914,Z1914⟩,⟨(R u121 Z2956 121),(R Z7594 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4715 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R Z5451 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),(R Z6891 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3445,(R Z7825 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R Z540 u76 76),(R Z4841 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1389 u95 95),(R (R Z5589 u96 96) u107 107),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2426 u48 48),Z7152,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3823⟩,⟨⟨(R u71 Z733 71),(R Z5001 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1762 98),(R (R Z5752 u124 124) u127 127),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2668,Z7377,Z2668,Z2668⟩,(R Z4278 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4345,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R Z5209 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1803,(R (R Z5793 u107 107) u120 120),Z1803,Z1803⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7447 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z269,(R Z4556 u107 107),Z269,Z269⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5379 u120 120),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1990 7),Z6787,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7667,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4773 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u20 20),(R Z5487 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2207,Z6943,Z2207,Z2207⟩,Z3522⟩,⟨⟨Z625,(R (R Z4872 u76 76) u107 107),Z625,Z625⟩,⟨(R u31 Z1558 31),(R (R Z5645 u96 96) u124 124),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u57 Z2521 57),Z7196,(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4400,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z884,(R Z5255 u120 120),Z884,Z884⟩,⟨Z1838,(R Z5826 u124 124),Z1838,Z1838⟩,⟨Z2839,Z7479,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4614 u107 107) u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1064,(R Z5409 u120 120),Z1064,Z1064⟩,⟨(R u71 Z2023 71),(R Z6843 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3353,Z7720,Z3353,Z3353⟩⟩,⟨⟨Z446,(R (R Z4798 u76 76) u127 127),Z446,Z446⟩,⟨(R u121 Z1276 121),(R Z5516 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2264 u48 48),(R Z7020 u116 116),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3647⟩,⟨⟨Z653,(R (R (R Z4903 u76 76) u124 124) u127 127),Z653,Z653⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5677 u107 107) u120 120),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R (R Z7255 u28 28) u116 116),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178)⟩,Z4076⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4434 u96 96) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z908,(R (R Z5310 u120 120) u124 124),Z908,Z908⟩,⟨Z1879,(R (R Z5866 u120 120) u124 124),Z1879,Z1879⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7550 u116 116),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4686 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1105,(R Z5431 u96 96),Z1105,Z1105⟩,⟨(R u112 Z2067 112),(R Z6876 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3412,(R Z7759 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4823 u76 76) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5558 u107 107) u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7077,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3732⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4964 u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 Z1750 98),(R Z5704 u127 127),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2652,Z7294,Z2652,Z2652⟩,(R Z4244 u120 120)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4468 u96 96) u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z958,(R Z5346 u96 96),Z958,Z958⟩,⟨Z1923,Z6743,Z1923,Z1923⟩,⟨(R u121 Z2963 121),Z7613,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4726 u120 120) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5458,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2136,Z6897,Z2136,Z2136⟩,⟨Z3469,(R Z7830 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4846 u76 76) u120 120),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1393 u95 95),(R (R Z5606 u96 96) u124 124),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u112 Z2485 112),(R Z7156 u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3866⟩,⟨⟨(R u71 Z746 71),Z5015,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1766,(R (R Z5758 u107 107) u120 120),Z1766,Z1766⟩,⟨Z2674,(R Z7386 u116 116),Z2674,Z2674⟩,Z4296⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38001 ok38001)
