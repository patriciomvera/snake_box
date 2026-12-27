import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s27145 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123154363039840) (lf 57349) (lf 57349)) (node (lf 10846928735012479320070) (lf 1008923972731666518) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 990906280989769868) (lf 122057199960106) (lf 990906280989769868) (lf 990906280989769868)) (lf 141303956300009)) (node (node (lf 7379382255801213173892) (lf 1008889887871205400) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819226795) (lf 1103478676735262756) (lf 12819226795) (lf 12819226795)) (node (lf 135804653068439) (lf 130849266401350) (lf 135804653068439) (lf 135804653068439)) (lf 3309861)) (node (node (lf 1466515) (lf 128658296897638) (lf 1466515) (lf 1466515)) (node (lf 12953559221) (lf 134705744511064) (lf 12953559221) (lf 12953559221)) (lf 123710025162911) (lf 3342687)) (node (node (lf 2080595991) (lf 1053968769527627840) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 855766398478565398) (lf 56630687899719) (lf 56630687899719)) (lf 130857656139978) (lf 112162266734644))) (node (node (node (lf 1204359) (lf 1008889885857382424) (lf 1204359) (lf 1204359)) (node (lf 15637733513) (lf 15033417824) (lf 15637733513) (lf 15637733513)) (node (lf 16040730831) (lf 127556100358206) (lf 16040730831) (lf 16040730831)) (lf 1720444884563509310)) (node (node (lf 112711552835717) (lf 13422362652) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 1103503965637296166) (lf 1466419) (lf 1466419)) (lf 66526426882073) (lf 3506485)) (node (node (lf 116560313385106) (lf 15704948788) (lf 116560313385106) (lf 116560313385106)) (node (lf 864796144030826654) (lf 96766150443016) (lf 864796144030826654) (lf 864796144030826654)) (lf 1585320401457250336) (lf 3187075)) (node (node (lf 1318945) (lf 119860189937736) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 91270202834976) (lf 57729259986953) (lf 57729259986953)) (lf 909361) (lf 12214951990))) (node (node (node (lf 4630814725) (lf 100065759117336) (lf 4630814725) (lf 4630814725)) (node (lf 15772000427) (lf 1103473177297993736) (lf 15772000427) (lf 15772000427)) (node (lf 941365585509941392) (lf 127556905664586) (lf 941365585509941392) (lf 941365585509941392)) (lf 3260681)) (node (node (lf 1433735) (lf 12215222326) (lf 1433735) (lf 1433735)) (node (lf 20669964324) (lf 1103509463866605616) (lf 20669964324) (lf 20669964324)) (lf 1558297154224275482) (lf 3211591)) (node (node (lf 6715326495144419672198) (lf 117659958689846) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1153027620231151776) (lf 1044909887320539144) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 15772442819) (lf 954846692946640920)) (node (node (lf 123708011454617) (lf 15034056800) (lf 123708011454617) (lf 123708011454617)) (node (lf 127557309112516) (lf 999887084515426336) (lf 127557309112516) (lf 127557309112516)) (lf 2023651) (lf 13422911560))) (node (node (node (lf 1122439) (lf 8265096191712208519192) (lf 1122439) (lf 1122439)) (node (lf 846773498580074636) (lf 1103503963892465676) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569875) (lf 8191291221909447508030) (lf 14698569875) (lf 14698569875)) (lf 3277079)) (node (node (lf 5436219409) (lf 116559776301140) (lf 5436219409) (lf 5436219409)) (node (lf 1107986125593821334) (lf 134703328313412) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 14832853197) (lf 3490133)) (node (node (lf 1269787) (lf 13691781184) (lf 1269787) (lf 1269787)) (node (lf 11953868501719538221060) (lf 127552744914956) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1108013067185963174) (lf 123151744991243)) (node (node (lf 12013854883) (lf 123159530176596) (lf 12013854883) (lf 12013854883)) (node (lf 129206509461699) (lf 122056931524646) (lf 129206509461699) (lf 129206509461699)) (lf 8523800663) (lf 116556688949259)))) (node (node (node (node (lf 548869) (lf 1916939) (lf 548869) (lf 548869)) (node (lf 12282290339) (lf 14362329174) (lf 12282290339) (lf 12282290339)) (node (lf 5436465227) (lf 11811881008) (lf 5436465227) (lf 5436465227)) (lf 136905708437736)) (node (node (lf 352267) (lf 10201579544) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 1103492970386636836) (lf 16040583343) (lf 16040583343)) (node (lf 135254360342678) (lf 999913472794493008) (lf 135254360342678) (lf 135254360342678)) (lf 3260711)) (node (node (lf 14161207443) (lf 136350985601144) (lf 14161207443) (lf 14161207443)) (node (lf 35738356211743) (lf 1103512766159634536) (lf 35738356211743) (lf 35738356211743)) (lf 8265145767599913156766) (lf 3490145)) (node (node (lf 6375596055) (lf 1117004871196672072) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 999881586957287446) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1957999) (lf 12080021511))) (node (node (node (lf 1335435) (lf 83571339657240) (lf 1335435) (lf 1335435)) (node (lf 15637815433) (lf 15705358438) (lf 15637815433) (lf 15637815433)) (node (lf 1712209) (lf 13154058308) (lf 1712209) (lf 1712209)) (lf 141303889002688)) (node (node (lf 918828891648401546) (lf 1117009263874179100) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12282405043) (lf 1103489672254357546) (lf 12282405043) (lf 12282405043)) (lf 66526426865737) (lf 3244351)) (node (node (lf 1237015) (lf 8486367065097252634678) (lf 1237015) (lf 1237015)) (node (lf 175926223028256) (lf 9127378952) (lf 175926223028256) (lf 175926223028256)) (lf 123710025113761) (lf 3383707)) (node (node (lf 53330676293661) (lf 9150593976835685220424) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333745221) (lf 10737991712) (lf 57730333745221) (lf 57730333745221)) (lf 860241) (lf 900825483422728199))) (node (node (node (lf 13221568645) (lf 8486367048604578218008) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 1103489669972656136) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 130855843250256) (lf 1728595) (lf 1728595)) (lf 3195149)) (node (node (lf 1695919) (lf 954873083708735560) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 2007110) (lf 1499191) (lf 1499191)) (lf 122610379350171) (lf 3342663)) (node (node (lf 7896026205551422750854) (lf 123157516910646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1597507) (lf 999873890375893000) (lf 1597507) (lf 1597507)) (lf 61029942616135) (lf 1035911486239457304)) (node (node (lf 1008911880453079192) (lf 1917132) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 127557309112456) (lf 11006427172) (lf 127557309112456) (lf 127557309112456)) (lf 1859763) (lf 117661435486294))) (node (node (node (lf 9739988966106397196292) (lf 954846692342661144) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228259887) (lf 1103503964563554326) (lf 4228259887) (lf 4228259887)) (node (lf 186922882998340) (lf 107758045675588) (lf 186922882998340) (lf 186922882998340)) (lf 3244315)) (node (node (lf 14026940557) (lf 117659287928918) (lf 14026940557) (lf 14026940557)) (node (lf 12684976283) (lf 134703730999366) (lf 12684976283) (lf 12684976283)) (lf 1826911) (lf 3227993)) (node (node (lf 14698111123) (lf 117660629778496) (lf 14698111123) (lf 14698111123)) (node (lf 117111747289283) (lf 8191075027137100775446) (lf 117111747289283) (lf 117111747289283)) (lf 8121032807) (lf 98967589650443)) (node (node (lf 8338730055520019054755) (lf 126458065109076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634004080183119200394) (lf 8560145025396877279270) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16712130791) (lf 14362435670)))) (node (node (node (node (lf 548883) (lf 16644137080) (lf 548883) (lf 548883)) (node (lf 15503646887) (lf 126458467762266) (lf 15503646887) (lf 15503646887)) (node (lf 5302214727) (lf 936845485422542896) (lf 5302214727) (lf 5302214727)) (lf 2105533)) (node (node (lf 1400971) (lf 1409052) (lf 1400971) (lf 1400971)) (node (lf 1369129474381430800) (lf 1103512761596231716) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 48934106603593) (lf 8781695128555888640080) (lf 48934106603593) (lf 48934106603593)) (lf 3195179)) (node (node (lf 14295441555) (lf 109963242962996) (lf 14295441555) (lf 14295441555)) (node (lf 11732696719070564040734) (lf 82472499068936) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 1004422578034032798) (lf 3424627)) (node (node (lf 12819112095) (lf 9150539933640156676168) (lf 12819112095) (lf 12819112095)) (node (lf 48933166964805) (lf 107762474844186) (lf 48933166964805) (lf 48933166964805)) (lf 131407344877774) (lf 1116991672695062580))) (node (node (node (lf 1597603) (lf 963864888458526744) (lf 1597603) (lf 1597603)) (node (lf 127554490237064) (lf 1917054) (lf 127554490237064) (lf 127554490237064)) (node (lf 123709085573325) (lf 13959299142) (lf 123709085573325) (lf 123709085573325)) (lf 3219847)) (node (node (lf 1187975) (lf 1035951066443415580) (lf 1187975) (lf 1187975)) (node (lf 1499315) (lf 1103509463463952426) (lf 1499315) (lf 1499315)) (lf 53332287234073) (lf 3408193)) (node (node (lf 84023517546408279848181766) (lf 900819989488533558) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115691421857) (lf 122054918258696) (lf 106115691421857) (lf 106115691421857)) (lf 1013431976714698912) (lf 3539327)) (node (node (lf 87046200935750735069642768) (lf 136352864600136) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933703852041) (lf 122056528871456) (lf 48933703852041) (lf 48933703852041)) (lf 974931) (lf 1008911876090232843))) (node (node (node (lf 1351813) (lf 7896107267041817853976) (lf 1351813) (lf 1351813)) (node (lf 103915460059277) (lf 1103503963624030216) (lf 103915460059277) (lf 103915460059277)) (node (lf 14430150867) (lf 127558247841886) (lf 14430150867) (lf 14430150867)) (lf 3211535)) (node (node (lf 2214731789) (lf 109962706534472) (lf 2214731789) (lf 2214731789)) (node (lf 11437512780695877238806) (lf 16443490398) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 120410684874907) (lf 3178833)) (node (node (lf 48929945346057) (lf 15704965174) (lf 48929945346057) (lf 48929945346057)) (node (lf 13624713411) (lf 91268860657676) (lf 13624713411) (lf 13624713411)) (lf 131407277777123) (lf 98965106622492)) (node (node (lf 2617548835) (lf 8043744303011894837332) (lf 2617548835) (lf 2617548835)) (node (lf 1486230763019452426) (lf 93469628776486) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2007253) (lf 13691314302))) (node (node (node (lf 9740205143287027277830) (lf 9150548914451132366872) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228243495) (lf 1103478676466827296) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 8560226106682844512324) (lf 1761367) (lf 1761367)) (lf 3490077)) (node (node (lf 11879587985) (lf 119858311184474) (lf 11879587985) (lf 11879587985)) (node (lf 104466222563498) (lf 134706147213382) (lf 104466222563498) (lf 104466222563498)) (lf 69825498701903) (lf 3391835)) (node (node (lf 1279039888305635340) (lf 123158187999296) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 117111747289221) (lf 107762206408726) (lf 117111747289221) (lf 117111747289221)) (lf 136904835915977) (lf 1409035)) (node (node (lf 11611185315) (lf 1035944470984310868) (lf 11611185315) (lf 11611185315)) (node (lf 114912724082829) (lf 1044926379994955814) (lf 114912724082829) (lf 114912724082829)) (lf 16577781943) (lf 117656200593419)))) (node (node (node (node (lf 1138821) (lf 136355146457208) (lf 1138821) (lf 1138821)) (node (lf 11208532105) (lf 1117012562812010586) (lf 11208532105) (lf 11208532105)) (node (lf 7449731143) (lf 12751257662) (lf 7449731143) (lf 7449731143)) (lf 140753864720572)) (node (node (lf 9887580933094851559428) (lf 12885426204) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879686289) (lf 1103489671985922086) (lf 11879686289) (lf 11879686289)) (lf 66526963769431) (lf 3309873)) (node (node (lf 14295670937) (lf 117659824472116) (lf 14295670937) (lf 14295670937)) (node (lf 106115691372719) (lf 8559982879317617229832) (lf 106115691372719) (lf 106115691372719)) (lf 53332689952801) (lf 3424633)) (node (node (lf 14966579355) (lf 117661166649416) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874311) (lf 122056126218266) (lf 57729796874311) (lf 57729796874311)) (lf 131407076245678) (lf 954863185621057590))) (node (node (node (lf 2483101701) (lf 1116987275789402136) (lf 2483101701) (lf 2483101701)) (node (lf 1342097980609806346) (lf 136355146350712) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 123709085556881) (lf 15972810822) (lf 123709085556881) (lf 123709085556881)) (lf 3383707)) (node (node (lf 1302667) (lf 1916956) (lf 1302667) (lf 1302667)) (node (lf 1466515) (lf 1103489672657010736) (lf 1466515) (lf 1466515)) (lf 103972048137830297584074776) (lf 3178821)) (node (node (lf 118208171548823) (lf 116560447045686) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115557105825) (lf 882780299661443080) (lf 106115557105825) (lf 106115557105825)) (lf 1859683) (lf 810731504870522904)) (node (node (lf 123705863954585) (lf 1008923977966157910) (lf 123705863954585) (lf 123705863954585)) (node (lf 128107132035269) (lf 855771896036704288) (lf 128107132035269) (lf 128107132035269)) (lf 2023669) (lf 105561572507659))) (node (node (node (lf 73735) (lf 900803496814116888) (lf 73735) (lf 73735)) (node (lf 846773498580123812) (lf 1103478675124649996) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698602707) (lf 999903577189695550) (lf 14698602707) (lf 14698602707)) (lf 3326223)) (node (node (lf 3288473609) (lf 1008922876307046484) (lf 3288473609) (lf 3288473609)) (node (lf 135802505322647) (lf 134702925660222) (lf 135802505322647) (lf 135802505322647)) (lf 990912328639266970) (lf 3342673)) (node (node (lf 10268893321) (lf 1117021362663129142) (lf 10268893321) (lf 10268893321)) (node (lf 15235375299) (lf 104463000387596) (lf 15235375299) (lf 15235375299)) (lf 135805726941351) (lf 105557411463179)) (node (node (lf 11476967587) (lf 963886876946251860) (lf 11476967587) (lf 11476967587)) (node (lf 129206509478091) (lf 11140644902) (lf 129206509478091) (lf 129206509478091)) (lf 8121147495) (lf 14227767307))) (node (node (node (lf 10268844169) (lf 981868290106933272) (lf 10268844169) (lf 10268844169)) (node (lf 11879702695) (lf 1103503965234642976) (lf 11879702695) (lf 11879702695)) (node (lf 47834326425623) (lf 114355115524166) (lf 47834326425623) (lf 47834326425623)) (lf 3277089)) (node (node (lf 1204243) (lf 15436447846) (lf 1204243) (lf 1204243)) (node (lf 104465551409306) (lf 1103503968455868496) (lf 104465551409306) (lf 104465551409306)) (lf 123710025195735) (lf 3162463)) (node (node (lf 2214846491) (lf 126456722931776) (lf 2214846491) (lf 2214846491)) (node (lf 954873085387358340) (lf 122055857782806) (lf 954873085387358340) (lf 954873085387358340)) (lf 136355080093896) (lf 819754097288069172)) (node (node (lf 12148056197) (lf 9150566962934502342742) (lf 12148056197) (lf 12148056197)) (node (lf 121510062301325) (lf 1044926379995103270) (lf 121510062301325) (lf 121510062301325)) (lf 1693419988264484952) (lf 119855223881739))))) (node (node (node (node (node (lf 90117) (lf 15436144742) (lf 90117) (lf 90117)) (node (lf 10847144907794593103878) (lf 126458199326806) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 990904631520952460) (lf 107763951239216) (lf 990904631520952460) (lf 990904631520952460)) (lf 1153058410315284712)) (node (node (lf 1138699) (lf 126454038577176) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 16443015204) (lf 16040452267) (lf 16040452267)) (node (lf 135254830145746) (lf 1071984262045827142) (lf 135254830145746) (lf 135254830145746)) (lf 3162407)) (node (node (lf 1728659) (lf 126455380951142) (lf 1728659) (lf 1728659)) (node (lf 12953559213) (lf 134706147213400) (lf 12953559213) (lf 12953559213)) (lf 122610245099727) (lf 3375457)) (node (node (lf 4228112411) (lf 1035933475868033088) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 82469278236694) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 130857656139946) (lf 954862086109429812))) (node (node (node (lf 1335431) (lf 10200776728) (lf 1335431) (lf 1335431)) (node (lf 11879620745) (lf 1053968771675111520) (lf 11879620745) (lf 11879620745)) (node (lf 14966972619) (lf 130854635290686) (lf 14966972619) (lf 14966972619)) (lf 17249018081)) (node (node (lf 774698310208405636) (lf 1117002666804314140) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691421747) (lf 1103509463195516966) (lf 3691421747) (lf 3691421747)) (lf 53332287332425) (lf 3522869)) (node (node (lf 954862087250788484) (lf 136351522422836) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1581121) (lf 792708307113869320) (lf 1581121) (lf 1581121)) (lf 1585320401054597152) (lf 3219847)) (node (node (lf 53330676293663) (lf 981894678385999944) (lf 53330676293663) (lf 53330676293663)) (node (lf 48933703852101) (lf 96767761055776) (lf 48933703852101) (lf 48933703852101)) (lf 7449944145) (lf 1035927978913873974))) (node (node (node (lf 9463472261) (lf 7896071238244798824472) (lf 9463472261) (lf 9463472261)) (node (lf 15772016811) (lf 1103478674856214536) (lf 15772016811) (lf 15772016811)) (node (lf 1008921229322190992) (lf 13959364688) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3293449)) (node (node (lf 1695879) (lf 1035927981396901942) (lf 1695879) (lf 1695879)) (node (lf 12148170917) (lf 1103512762401538096) (lf 12148170917) (lf 12148170917)) (lf 1558297154224209946) (lf 3227975)) (node (node (lf 7895918115861830975622) (lf 963870384271835190) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9445602264933595480224) (lf 8560199052099731406856) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15772442787) (lf 963853892201398296)) (node (node (lf 123708011454609) (lf 1117015866581385312) (lf 123708011454609) (lf 123708011454609)) (node (lf 114362699776136) (lf 1044923081460219936) (lf 114362699776136) (lf 114362699776136)) (lf 2023635) (lf 1117002667811340360))) (node (node (node (lf 1237127) (lf 116558433779736) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 1103509461450686476) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 999903577189843006) (lf 1744981) (lf 1744981)) (lf 3293463)) (node (node (lf 9731940489) (lf 14362706006) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220062870) (lf 134703328460868) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15101305045) (lf 3539285)) (node (node (lf 10404368998033136959498) (lf 7896161332227578953792) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1459205866317692932) (lf 999876089399148556) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 1108016365787996326) (lf 229387)) (node (node (lf 15235080355) (lf 8486511196778003169364) (lf 15235080355) (lf 15235080355)) (node (lf 129207314800843) (lf 127554489745446) (lf 129207314800843) (lf 129207314800843)) (lf 8523800631) (lf 981902375571374166)))) (node (node (node (node (lf 155659) (lf 1917067) (lf 155659) (lf 155659)) (node (lf 15503515811) (lf 1035945570495938646) (lf 15503515811) (lf 15503515811)) (node (lf 5436465223) (lf 122057602613296) (lf 5436465223) (lf 5436465223)) (lf 140754200461544)) (node (node (lf 614411) (lf 1035911485635477528) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 134701180977188) (lf 1450033) (lf 1450033)) (node (lf 135254830145686) (lf 1044949469739286608) (lf 135254830145686) (lf 135254830145686)) (lf 3309863)) (node (node (lf 12013756563) (lf 100067638165556) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956087) (lf 76974940848136) (lf 69823350956087) (lf 69823350956087)) (lf 1008928926708973726) (lf 3514795)) (node (node (lf 6375858207) (lf 7896161336625625464904) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 1044917583902081046) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8523735143) (lf 12080701492))) (node (node (node (lf 1597579) (lf 864785696656195608) (lf 1597579) (lf 1597579)) (node (lf 96768164659336) (lf 136354877866086) (lf 96768164659336) (lf 96768164659336)) (node (lf 6510223433) (lf 127556503011396) (lf 6510223433) (lf 6510223433)) (lf 3162371)) (node (node (lf 647215) (lf 14362001436) (lf 647215) (lf 647215)) (node (lf 1482931) (lf 134701583482922) (lf 1482931) (lf 1482931)) (lf 48933972287513) (lf 3309887)) (node (node (lf 47832447000599) (lf 8265042165009354391606) (lf 47832447000599) (lf 47832447000599)) (node (lf 1441187619047604256) (lf 111059801817096) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 123709890896033) (lf 3408255)) (node (node (lf 53330676293657) (lf 1008916276150272072) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933166948361) (lf 111061412429856) (lf 48933166948361) (lf 48933166948361)) (lf 860209) (lf 963875882433953856))) (node (node (node (lf 1155205) (lf 9150449835259330035736) (lf 1155205) (lf 1155205)) (node (lf 97318390292621) (lf 134699301781512) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 14898937944) (lf 5839167571) (lf 5839167571)) (lf 3244301)) (node (node (lf 7600842271574581133446) (lf 1008916279237279816) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638307581975) (lf 16443326538) (lf 34638307581975) (lf 34638307581975)) (lf 122610245066955) (lf 3424585)) (node (node (lf 1253401) (lf 8486511180285328752694) (lf 1253401) (lf 1253401)) (node (lf 4765294659) (lf 1044909887320686600) (lf 4765294659) (lf 4765294659)) (lf 61029942616103) (lf 1116976279532273688)) (node (node (lf 1008911880453079184) (lf 16644669560) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1044949476249731208) (lf 114360215797796) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1728691) (lf 1671303))) (node (node (node (lf 79791760533807327459983364) (lf 8043744270026546003992) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449485359) (lf 1103509462121775126) (lf 7449485359) (lf 7449485359)) (node (lf 14295916741) (lf 1044942872669372484) (lf 14295916741) (lf 14295916741)) (lf 3375389)) (node (node (lf 10805715081) (lf 14631141466) (lf 10805715081) (lf 10805715081)) (node (lf 12819259547) (lf 16442392646) (lf 12819259547) (lf 12819259547)) (lf 53332690034775) (lf 3277145)) (node (node (lf 981871590588432522) (lf 9150548936441364922432) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747322053) (lf 91269531746326) (lf 117111747322053) (lf 117111747322053)) (lf 7047274569) (lf 13691617419)) (node (node (lf 1351717) (lf 15705210964) (lf 1351717) (lf 1351717)) (node (lf 8634058124478226456714) (lf 8781505954281794551846) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16712130775) (lf 1035945571099918422)))) (node (node (node (node (lf 548899) (lf 1106046) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 15705260122) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 1044931877553242160) (lf 6375989323) (lf 6375989323)) (lf 2007261)) (node (node (lf 1663115) (lf 12080021532) (lf 1663115) (lf 1663115)) (node (lf 11879702701) (lf 1103475378334548006) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882133) (lf 1044957166320730200) (lf 66526426882133) (lf 66526426882133)) (lf 3309867)) (node (node (lf 14295670931) (lf 963882482523619380) (lf 14295670931) (lf 14295670931)) (node (lf 12953575607) (lf 675614716802023432) (lf 12953575607) (lf 12953575607)) (lf 1843297) (lf 3252619)) (node (node (lf 14966595743) (lf 954873080621727816) (lf 14966595743) (lf 14966595743)) (node (lf 57729259987013) (lf 10335338522) (lf 57729259987013) (lf 57729259987013)) (lf 131407344877742) (lf 98965107228724))) (node (node (node (lf 7158066364012550996100) (lf 1008900884732313624) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127555161342088) (lf 16644030584) (lf 127555161342088) (lf 127555161342088)) (node (lf 123709085573321) (lf 720966) (lf 123709085573321) (lf 123709085573321)) (lf 3318163)) (node (node (lf 1302673) (lf 1117015860944044060) (lf 1302673) (lf 1302673)) (node (lf 12282388643) (lf 1103512761998884906) (lf 12282388643) (lf 12282388643)) (lf 66526963769369) (lf 3440961)) (node (node (lf 100615582834835) (lf 13691699254) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115691323553) (lf 127552476479496) (lf 106115691323553) (lf 106115691323553)) (lf 1153045214564941984) (lf 117656804573195)) (node (node (lf 87046201075363972919820304) (lf 13422805064) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729796874249) (lf 127554087092256) (lf 57729796874249) (lf 57729796874249)) (lf 974899) (lf 12886007872))) (node (node (node (lf 1613957) (lf 8265042148516679974936) (lf 1613957) (lf 1613957)) (node (lf 97318390243469) (lf 1103509461182251016) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 130856782774366) (lf 14698586323) (lf 14698586323)) (lf 3244303)) (node (node (lf 3288473613) (lf 1671340) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841239) (lf 16443572328) (lf 105015642841239) (lf 105015642841239)) (lf 999920078253867210) (lf 3211601)) (node (node (lf 48930482233353) (lf 136351656640566) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161584323) (lf 7453232280287582666764) (lf 14161584323) (lf 14161584323)) (lf 135805726957799) (lf 98959536390155)) (node (node (lf 2885984291) (lf 8265105231896812109908) (lf 2885984291) (lf 2885984291)) (node (lf 12175256455500754599946) (lf 96768163708966) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2007221) (lf 963886877550231636))) (node (node (node (lf 9731907717) (lf 963853891597418520) (lf 9731907717) (lf 9731907717)) (node (lf 7449468967) (lf 16442982432) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 999906875724726340) (lf 52232775721031) (lf 52232775721031)) (lf 3522845)) (node (node (lf 14027071633) (lf 15033794656) (lf 14027071633) (lf 14027071633)) (node (lf 104466222563482) (lf 134703731114058) (lf 104466222563482) (lf 104466222563482)) (lf 69825364451415) (lf 3440987)) (node (node (lf 156132597514252) (lf 8486511185782886891584) (lf 156132597514252) (lf 156132597514252)) (node (lf 954875284611965122) (lf 10066903062) (lf 954875284611965122) (lf 954875284611965122)) (lf 16712016103) (lf 1409163)) (node (node (lf 12148056227) (lf 1117009264277127252) (lf 12148056227) (lf 12148056227)) (node (lf 112713566560397) (lf 936839987864404006) (lf 112713566560397) (lf 112713566560397)) (lf 16577650871) (lf 14630469643)))) (node (node (node (node (lf 1204357) (lf 136348502573176) (lf 1204357) (lf 1204357)) (node (lf 15637733541) (lf 126458870415456) (lf 15637733541) (lf 15637733541)) (node (lf 7449862223) (lf 114361960628286) (lf 7449862223) (lf 7449862223)) (lf 69826438225983)) (node (node (lf 1206973497100812292) (lf 1035933474257109020) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 106114751766673) (lf 134701315047462) (lf 106114751766673) (lf 106114751766673)) (lf 53332287348761) (lf 3375413)) (node (node (lf 14295670917) (lf 119858847760436) (lf 14295670917) (lf 14295670917)) (node (lf 106115691372703) (lf 87970057289736) (lf 106115691372703) (lf 106115691372703)) (lf 53332287299617) (lf 3449251)) (node (node (lf 12819095703) (lf 9150548940839411433544) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 936833390794637338) (lf 44535120453641) (lf 44535120453641)) (lf 1076488969238724782) (lf 963870384875814966))) (node (node (node (lf 4630585349) (lf 94568201568280) (lf 4630585349) (lf 4630585349)) (node (lf 129204361732267) (lf 1103458883646619656) (lf 129204361732267) (lf 129204361732267)) (node (lf 123709085524113) (lf 114362765934666) (lf 123709085524113) (lf 123709085524113)) (lf 3178761)) (node (node (lf 1433739) (lf 16643981340) (lf 1433739) (lf 1433739)) (node (lf 1482805) (lf 134701986136112) (lf 1482805) (lf 1482805)) (lf 1794139) (lf 3195205)) (node (node (lf 118209782161559) (lf 9150539923744552026166) (lf 118209782161559) (lf 118209782161559)) (node (lf 141300197630113) (lf 8560172030501967134728) (lf 141300197630113) (lf 141300197630113)) (lf 15772475619) (lf 819738704125280280)) (node (node (lf 123708011454623) (lf 14362968150) (lf 123708011454623) (lf 123708011454623)) (node (lf 114912455598217) (lf 8191210140623480274976) (lf 114912455598217) (lf 114912455598217)) (lf 2007267) (lf 954873081225707592))) (node (node (node (lf 188423) (lf 1008918476918358040) (lf 188423) (lf 188423)) (node (lf 792728653582860428) (lf 16442818572) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134467) (lf 1044939574134489150) (lf 14430134467) (lf 14430134467)) (lf 3162391)) (node (node (lf 5435957257) (lf 14228488276) (lf 5435957257) (lf 5435957257)) (node (lf 855784546461073558) (lf 134702925807678) (lf 855784546461073558) (lf 855784546461073558)) (lf 999919527894007962) (lf 3375445)) (node (node (lf 88520954929289) (lf 7822320312737077985344) (lf 88520954929289) (lf 88520954929289)) (node (lf 1017928978064244931) (lf 9395814412) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 1108016365787996386) (lf 13690437643)) (node (node (lf 12013838499) (lf 8265123246295321624660) (lf 12013838499) (lf 12013838499)) (node (lf 120410282221763) (lf 111061815083046) (lf 120410282221763) (lf 120410282221763)) (lf 8121147479) (lf 14228217940))) (node (node (node (lf 110511187435657) (lf 123155503644696) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819243183) (lf 1103509462792863776) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 1044949469739221062) (lf 52232641372183) (lf 52232641372183)) (lf 3326241)) (node (node (lf 1812127763) (lf 1917100) (lf 1812127763) (lf 1812127763)) (node (lf 1581245) (lf 1103509466014089296) (lf 1581245) (lf 1581245)) (lf 123710025195727) (lf 3244383)) (node (node (lf 2214846487) (lf 15705047104) (lf 2214846487) (lf 2214846487)) (node (lf 954875284410613892) (lf 127553416003606) (lf 954875284410613892) (lf 954875284410613892)) (lf 131407411962027) (lf 819754091852234763)) (node (node (lf 810742502000967812) (lf 981902374967394390) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 121509793800333) (lf 11409080362) (lf 121509793800333) (lf 121509793800333)) (lf 206716307161192) (lf 15033491552))))) (node (node (node (node (node (lf 155653) (lf 15435874315) (lf 155653) (lf 155653)) (node (lf 10847144912193109417990) (lf 15705227350) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 990906280989720716) (lf 11811733552) (lf 990906280989720716) (lf 990906280989720716)) (lf 1153058410315284712)) (node (node (lf 106507) (lf 15704719384) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 1103489671851704356) (lf 12819226791) (lf 12819226791)) (node (lf 122060220809366) (lf 8560226109981379395658) (lf 122060220809366) (lf 122060220809366)) (lf 3211559)) (node (node (lf 10403111059) (lf 136355146727544) (lf 10403111059) (lf 10403111059)) (node (lf 12685058221) (lf 1103509466953613406) (lf 12685058221) (lf 12685058221)) (lf 122610245099679) (lf 3408225)) (node (node (lf 6375596059) (lf 128655746383936) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 1044917583901933590) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 130857655943338) (lf 963869285364187188))) (node (node (node (lf 1597575) (lf 1035911484024258584) (lf 1597575) (lf 1597575)) (node (lf 15637815461) (lf 1035951068054077536) (lf 15637815461) (lf 15637815461)) (node (lf 16040714443) (lf 13153910852) (lf 16040714443) (lf 16040714443)) (lf 17249018049)) (node (node (lf 918813498284261508) (lf 1671196) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557187619) (lf 1103512761730449446) (lf 3557187619) (lf 3557187619)) (lf 66526963769429) (lf 3359031)) (node (node (lf 116560313335940) (lf 12080627764) (lf 116560313335940) (lf 116560313335940)) (node (lf 35738356162593) (lf 104462731952136) (lf 35738356162593) (lf 35738356162593)) (lf 123710025212113) (lf 3416479)) (node (node (lf 35736342732825) (lf 123158724870216) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729796874309) (lf 104464342564896) (lf 57729796874309) (lf 57729796874309)) (lf 7449944113) (lf 1116992772206690358))) (node (node (node (lf 1122437) (lf 8265006119719660945432) (lf 1122437) (lf 1122437)) (node (lf 15771984035) (lf 16442785800) (lf 15771984035) (lf 15771984035)) (node (lf 1008921229322158224) (lf 122059750096976) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3326217)) (node (node (lf 1433759) (lf 1008911881190768704) (lf 1433759) (lf 1433759)) (node (lf 12685058213) (lf 16443228222) (lf 12685058213) (lf 12685058213)) (lf 1558295504352788506) (lf 3260743)) (node (node (lf 7896026202252887867526) (lf 119858981978166) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1153027620231053472) (lf 936823495189987336) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 1053968771877191842) (lf 981868290710913048)) (node (node (lf 864779649745617040) (lf 123158993551456) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1044949476249731208) (lf 8560289137286418513952) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2023603) (lf 109960223506504))) (node (node (node (lf 1368199) (lf 8486457120597125791768) (lf 1368199) (lf 1368199)) (node (lf 3288719403) (lf 1103478675795738646) (lf 3288719403) (lf 3288719403)) (node (lf 186922882998354) (lf 8781695118660283990078) (lf 186922882998354) (lf 186922882998354)) (lf 3326231)) (node (node (lf 10805715085) (lf 1035945573582946390) (lf 10805715085) (lf 10805715085)) (node (lf 9076653868811560468630) (lf 1103509465208782916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101305037) (lf 3359063)) (node (node (lf 10671579283) (lf 116561118134336) (lf 10671579283) (lf 10671579283)) (node (lf 112713432342723) (lf 84672461881366) (lf 112713432342723) (lf 112713432342723)) (lf 1108016365720846502) (lf 15703703563)) (node (node (lf 12013887651) (lf 9150593983432754987092) (lf 12013887651) (lf 12013887651)) (node (lf 129207314768067) (lf 130853024677926) (lf 129207314768067) (lf 129207314768067)) (lf 7986798679) (lf 1008923973335646294)))) (node (node (node (node (lf 548875) (lf 16644104312) (lf 548875) (lf 548875)) (node (lf 12282355879) (lf 123159932829786) (lf 12282355879) (lf 12282355879)) (node (lf 6376005711) (lf 127555160834096) (lf 6376005711) (lf 6376005711)) (lf 2105589)) (node (node (lf 1155211) (lf 105564659515420) (lf 1155211) (lf 1155211)) (node (lf 4362477615) (lf 1103503965503078436) (lf 4362477615) (lf 4362477615)) (node (lf 1108007568553951382) (lf 1071971067906162768) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3326247)) (node (node (lf 14161240211) (lf 105565196386356) (lf 14161240211) (lf 14161240211)) (node (lf 69823216672815) (lf 630578720528236552) (lf 69823216672815) (lf 69823216672815)) (lf 1008928926708908190) (lf 3285391)) (node (node (lf 10805829787) (lf 8265096218100487585864) (lf 10805829787) (lf 10805829787)) (node (lf 1646665) (lf 8560289131788860375062) (lf 1646665) (lf 1646665)) (lf 131407411994831) (lf 12080021515))) (node (node (node (lf 1335443) (lf 900814493675225112) (lf 1335443) (lf 1335443)) (node (lf 127555161342116) (lf 15436071014) (lf 127555161342116) (lf 127555161342116)) (node (lf 12396644407632502259728) (lf 130855037943876) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3187075)) (node (node (lf 81605370723245044590002182) (lf 14630469660) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170915) (lf 1103492970789290026) (lf 12148170915) (lf 12148170915)) (lf 66526426865689) (lf 3350935)) (node (node (lf 84022336846697872777953286) (lf 109963377180726) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 175926222913568) (lf 114358336749576) (lf 175926222913568) (lf 175926222913568)) (lf 141302345375905) (lf 3441023)) (node (node (lf 53330676293649) (lf 126457259802696) (lf 53330676293649) (lf 53330676293649)) (node (lf 57729259970569) (lf 114359947362336) (lf 57729259970569) (lf 57729259970569)) (lf 663601) (lf 981890277923356683))) (node (node (node (lf 11074117765) (lf 864774699795087384) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059301) (lf 1103492968507588616) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107603027) (lf 15570108504) (lf 6107603027) (lf 6107603027)) (lf 3326221)) (node (node (lf 1187857) (lf 13423181896) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 16443375696) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 122610245066907) (lf 3162443)) (node (node (lf 18143619768329) (lf 9150593966940080570422) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033730115) (lf 8560289124092278980616) (lf 5033730115) (lf 5033730115)) (lf 57731273252903) (lf 83571944439832)) (node (node (lf 8265006124671624741008) (lf 1671294) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1663051) (lf 11006574628) (lf 1663051) (lf 1663051)) (lf 1108019663920054450) (lf 1671179))) (node (node (node (lf 9740205138888510980100) (lf 8265105198911463276568) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 1103503964831989786) (lf 3154468903) (lf 3154468903)) (node (lf 14832804037) (lf 8560199085085080240196) (lf 14832804037) (lf 14832804037)) (lf 3391773)) (node (node (lf 11879456905) (lf 128657491591258) (lf 11879456905) (lf 11879456905)) (node (lf 12819194011) (lf 134705073340486) (lf 12819194011) (lf 12819194011)) (lf 69825498701915) (lf 3342681)) (node (node (lf 18143888236557) (lf 119859653066816) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713432342661) (lf 96767089967126) (lf 112713432342661) (lf 112713432342661)) (lf 66527500755017) (lf 116559776374868)) (node (node (lf 160531180961796) (lf 136353669906516) (lf 160531180961796) (lf 160531180961796)) (node (lf 8634058124478159274122) (lf 8560172046994641551398) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16712130743) (lf 1117010364392734806)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1032203) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 136354072559706) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731147) (lf 1071953475720118320) (lf 7449731147) (lf 7449731147)) (lf 2007229)) (node (node (lf 1155085) (lf 12214255644) (lf 1155085) (lf 1155085)) (node (lf 12953460911) (lf 1103478676869480486) (lf 12953460911) (lf 12953460911)) (node (lf 48934106603545) (lf 1071984262045827160) (lf 48934106603545) (lf 48934106603545)) (lf 3178801)) (node (node (lf 12147957893) (lf 13691682868) (lf 12147957893) (lf 12147957893)) (node (lf 12953575599) (lf 84671522357256) (lf 12953575599) (lf 12953575599)) (lf 53332690018385) (lf 3375481)) (node (node (lf 10671579287) (lf 8043744296414825070664) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 114359544709146) (lf 40136939708425) (lf 40136939708425)) (lf 1076488969238724782) (lf 98964502642699))) (node (node (node (lf 1089541) (lf 11543969816) (lf 1089541) (lf 1089541)) (node (lf 127555161325704) (lf 1117021365884354662) (lf 127555161325704) (lf 127555161325704)) (node (lf 123709085556937) (lf 14898937926) (lf 123709085556937) (lf 123709085556937)) (lf 3449251)) (node (node (lf 1433745) (lf 123153758814236) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 16443113520) (lf 12282388627) (lf 12282388627)) (lf 66526426767385) (lf 3522881)) (node (node (lf 118207768879251) (lf 7896161326730020814902) (lf 118207768879251) (lf 118207768879251)) (node (lf 141300197744817) (lf 882780298453483528) (lf 141300197744817) (lf 141300197744817)) (lf 1153045214564843680) (lf 83571943637016)) (node (node (lf 87046201075363972919787536) (lf 14228750420) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57730333745161) (lf 130852622024736) (lf 57730333745161) (lf 57730333745161)) (lf 679987) (lf 12885426187))) (node (node (node (lf 13221798021) (lf 109961363914776) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511117) (lf 1103512759717183496) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916739) (lf 130857453863016) (lf 14295916739) (lf 14295916739)) (lf 3260687)) (node (node (lf 5435957261) (lf 136353133461624) (lf 5435957261) (lf 5435957261)) (node (lf 105015642742935) (lf 16443621486) (lf 105015642742935) (lf 105015642742935)) (lf 999920078253867162) (lf 3244369)) (node (node (lf 1261056276323049494) (lf 12214845494) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 15235326147) (lf 96766418878476) (lf 15235326147) (lf 15235326147)) (lf 131407277777063) (lf 100064618266652)) (node (node (lf 2886000675) (lf 117661971955796) (lf 2886000675) (lf 2886000675)) (node (lf 113813212455107) (lf 104464745218086) (lf 113813212455107) (lf 113813212455107)) (lf 2023543) (lf 1008922873824018516))) (node (node (node (lf 10268778629) (lf 8265123213309972791320) (lf 10268778629) (lf 10268778629)) (node (lf 7449600047) (lf 1103496268653133856) (lf 7449600047) (lf 7449600047)) (node (lf 52232775720983) (lf 1044942872669519940) (lf 52232775720983) (lf 52232775720983)) (lf 3178785)) (node (node (lf 14027202705) (lf 1117015864433901664) (lf 14027202705) (lf 14027202705)) (node (lf 104466222497946) (lf 1103503968053215306) (lf 104466222497946) (lf 104466222497946)) (lf 105784551419033653416149022) (lf 3490139)) (node (node (lf 156132798865420) (lf 9150593972437638709312) (lf 156132798865420) (lf 156132798865420)) (node (lf 7822338331541218279556) (lf 114359276273686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638257865) (lf 15704883339)) (node (node (lf 12148121765) (lf 119861129461846) (lf 12148121765) (lf 12148121765)) (node (lf 121510062301381) (lf 8560226090190170095654) (lf 121510062301381) (lf 121510062301381)) (lf 1117028512710705334) (lf 1117012563415990362)))) (node (node (node (node (lf 1335429) (lf 94568200765464) (lf 1335429) (lf 1335429)) (node (lf 11879637129) (lf 15705309280) (lf 11879637129) (lf 11879637129)) (node (lf 14027448523) (lf 12751405118) (lf 14027448523) (lf 14027448523)) (lf 1720444884563640414)) (node (node (lf 1206980094371930122) (lf 1116998268757737500) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 12953460881) (lf 1103492970520854566) (lf 12953460881) (lf 12953460881)) (lf 66526426882121) (lf 3391797)) (node (node (lf 98966248243332) (lf 123157382692916) (lf 98966248243332) (lf 98966248243332)) (node (lf 12819292335) (lf 91268592222216) (lf 12819292335) (lf 12819292335)) (lf 1585320401457315920) (lf 3506553)) (node (node (lf 14966579351) (lf 963880279876485192) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745223) (lf 999883785980543002) (lf 57730333745223) (lf 57730333745223)) (lf 909417) (lf 12214919222))) (node (node (node (lf 2483134469) (lf 98966247473176) (lf 2483134469) (lf 2483134469)) (node (lf 11611234467) (lf 1103469878763061256) (lf 11611234467) (lf 11611234467)) (node (lf 1008921229322191048) (lf 13556711498) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3211529)) (node (node (lf 1695883) (lf 1032220) (lf 1695883) (lf 1695883)) (node (lf 169328347856932) (lf 134701986283568) (lf 169328347856932) (lf 169328347856932)) (lf 52232909840411) (lf 3342661)) (node (node (lf 118209782145171) (lf 954863185017077814) (lf 118209782145171) (lf 118209782145171)) (node (lf 869299194305052832) (lf 936823494653034504) (lf 869299194305052832) (lf 869299194305052832)) (lf 15504007363) (lf 864774695634010119)) (node (node (lf 106113677861009) (lf 1008926176989413466) (lf 106113677861009) (lf 106113677861009)) (node (lf 128106595131529) (lf 1044923081460072480) (lf 128106595131529) (lf 128106595131529)) (lf 2007251) (lf 963880280480464968))) (node (node (node (lf 319495) (lf 13691453464) (lf 319495) (lf 319495)) (node (lf 846773498580123788) (lf 1103489670241091596) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14430134419) (lf 1071961172301365310) (lf 14430134419) (lf 14430134419)) (lf 3211543)) (node (node (lf 3288604689) (lf 1035944474071318612) (lf 3288604689) (lf 3288604689)) (node (lf 1107989974220161190) (lf 1103503967247908926) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15101305051) (lf 3391829)) (node (node (lf 10805780617) (lf 7896107289032050409536) (lf 10805780617) (lf 10805780617)) (node (lf 1613893) (lf 114358605185036) (lf 1613893) (lf 1613893)) (lf 9076870068535266394278) (lf 117656804573212)) (node (node (lf 15235063971) (lf 119860995244116) (lf 15235063971) (lf 15235063971)) (node (lf 129206375243971) (lf 114360350015526) (lf 129206375243971) (lf 129206375243971)) (lf 8121147447) (lf 1117009264881107028))) (node (node (node (lf 13490069641) (lf 8486511163792654336024) (lf 13490069641) (lf 13490069641)) (node (lf 16040468655) (lf 1103473179177041956) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 122052099637318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195173)) (node (node (lf 1237139) (lf 16644407416) (lf 1237139) (lf 1237139)) (node (lf 1548469) (lf 1103512764549021776) (lf 1548469) (lf 1548469)) (lf 123710025195679) (lf 3277151)) (node (node (lf 4228128799) (lf 136352327729216) (lf 4228128799) (lf 4228128799)) (node (lf 954875284611965060) (lf 130851950936086) (lf 954875284611965060) (lf 954875284611965060)) (lf 131407411765419) (lf 864790093561856052)) (node (node (lf 1368103) (lf 123159664394326) (lf 1368103) (lf 1368103)) (node (lf 990906280989769924) (lf 114360618450986) (lf 990906280989769924) (lf 990906280989769924)) (lf 206716307161176) (lf 15033171979))))) (node (node (node (node (node (lf 286725) (lf 15436177510) (lf 286725) (lf 286725)) (node (lf 11745419427) (lf 136353804124246) (lf 11745419427) (lf 11745419427)) (node (lf 1695823) (lf 114361021104176) (lf 1695823) (lf 1695823)) (lf 140754200477940)) (node (node (lf 221195) (lf 136349643374616) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 134701180829732) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951382) (lf 1044946171204403274) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227943)) (node (node (lf 12013723795) (lf 15704883326) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 1103512765488545886) (lf 1564735) (lf 1564735)) (lf 1008928926708973774) (lf 3440993)) (node (node (lf 4228112407) (lf 13691846728) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821732469624815622) (lf 936831191771381782) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 129207784521898) (lf 963869282075574283))) (node (node (node (lf 1204363) (lf 1116976278524887064) (lf 1204363) (lf 1204363)) (node (lf 15637717129) (lf 1117021365481701472) (lf 15637717129) (lf 15637717129)) (node (lf 16040845519) (lf 114362363281476) (lf 16040845519) (lf 16040845519)) (lf 17248821441)) (node (node (lf 7527046280383705464964) (lf 14227767324) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557187603) (lf 16443064362) (lf 3557187603) (lf 3557187603)) (lf 53332287332377) (lf 3424567)) (node (node (lf 116560313385092) (lf 105565330604086) (lf 116560313385092) (lf 116560313385092)) (node (lf 175926223028272) (lf 107761266884616) (lf 175926223028272) (lf 175926223028272)) (lf 141302345490641) (lf 3359103)) (node (node (lf 53328528777241) (lf 1053965471529566280) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120437257) (lf 107762877497376) (lf 44535120437257) (lf 44535120437257)) (lf 7449747505) (lf 100064618856502))) (node (node (node (lf 11074084997) (lf 105563317338136) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 1103486371437723656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1008921229187940496) (lf 127557308317776) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3178765)) (node (node (lf 1695903) (lf 12886310976) (lf 1695903) (lf 1695903)) (node (lf 1098981675319574692) (lf 16443277380) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 12765570287405265141786) (lf 3293511)) (node (node (lf 7896026205551489900678) (lf 9150566945342316298294) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1153027620096835744) (lf 8560226073697495678984) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 1892455) (lf 10200743947)) (node (node (lf 1008894837821472912) (lf 15436709990) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 127556839309448) (lf 91270471270436) (lf 127556839309448) (lf 127556839309448)) (lf 1859795) (lf 116561923440651))) (node (node (node (lf 1122313) (lf 9150539907251877609496) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 16442900502) (lf 3288719399) (lf 3288719399)) (node (lf 186922681647172) (lf 936856480001867844) (lf 186922681647172) (lf 186922681647172)) (lf 3490073)) (node (node (lf 11879456909) (lf 1117010366875762774) (lf 11879456909) (lf 11879456909)) (node (lf 12819341467) (lf 1103512763743715396) (lf 12819341467) (lf 12819341467)) (lf 14832804045) (lf 3178841)) (node (node (lf 14698143899) (lf 9150539929242110165056) (lf 14698143899) (lf 14698143899)) (node (lf 117111478853827) (lf 87970996813846) (lf 117111478853827) (lf 117111478853827)) (lf 1908841) (lf 8455946251)) (node (node (lf 15235113123) (lf 1008922873220038740) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 855775193363628070) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7986667575) (lf 14362001419)))) (node (node (node (node (lf 286739) (lf 16643981323) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 9150593986731289870426) (lf 15503581351) (lf 15503581351)) (node (lf 7449747535) (lf 1044931877553094704) (lf 7449747535) (lf 7449747535)) (lf 2105565)) (node (node (lf 1269899) (lf 123156845821980) (lf 1269899) (lf 1269899)) (node (lf 4362477585) (lf 1103509463061299236) (lf 4362477585) (lf 4362477585)) (node (lf 53332287348821) (lf 8560289163674697580624) (lf 53332287348821) (lf 53332287348821)) (lf 3162411)) (node (node (lf 12147957907) (lf 8265042163909842763828) (lf 12147957907) (lf 12147957907)) (node (lf 11732417495893667069982) (lf 5903633718300100444168) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1008928926440472734) (lf 3391859)) (node (node (lf 10805829783) (lf 116561655005256) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453701) (lf 91269800181786) (lf 44535120453701) (lf 44535120453701)) (lf 131407411994799) (lf 1035926879402246196))) (node (node (node (lf 1597587) (lf 954857689203769368) (lf 1597587) (lf 1597587)) (node (lf 1044931881714614408) (lf 16644915320) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912858317001) (lf 13556596806) (lf 114912858317001) (lf 114912858317001)) (lf 3195139)) (node (node (lf 1187979) (lf 15033171996) (lf 1187979) (lf 1187979)) (node (lf 12148170899) (lf 1103503965905731626) (lf 12148170899) (lf 12148170899)) (lf 66526963769417) (lf 3375425)) (node (node (lf 84023517438318590189256710) (lf 9150485880549023481910) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115691421873) (lf 9127526408) (lf 106115691421873) (lf 106115691421873)) (lf 1153045214564942032) (lf 3506559)) (node (node (lf 87045020344130017658339344) (lf 15705112648) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57730333810761) (lf 10738139168) (lf 57730333810761) (lf 57730333810761)) (lf 7047094321) (lf 1008911876090232839))) (node (node (node (lf 13221601413) (lf 7822320290746845429784) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 134699301928968) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 15972810840) (lf 6107619411) (lf 6107619411)) (lf 3162383)) (node (node (lf 1140957193) (lf 1117002670294368328) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 2007128) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 122610245001371) (lf 3195211)) (node (node (lf 48930482233367) (lf 126456051843126) (lf 48930482233367) (lf 48930482233367)) (node (lf 5033746499) (lf 87970325725196) (lf 5033746499) (lf 5033746499)) (lf 61029808136231) (lf 11542953995)) (node (node (lf 1008911880453030032) (lf 128658297159782) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12175256455500754599946) (lf 122056797306916) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2040053) (lf 136353133158520))) (node (node (node (lf 9740205143286557491204) (lf 117657945423896) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4228243499) (lf 1103509462390210586) (lf 4228243499) (lf 4228243499)) (node (lf 1098999269653364932) (lf 936856480538820676) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3440925)) (node (node (lf 14026940553) (lf 1117012565899018330) (lf 14026940553) (lf 14026940553)) (node (lf 12013887643) (lf 134705744511046) (lf 12013887643) (lf 12013887643)) (lf 69825498701911) (lf 3359067)) (node (node (lf 156132798865434) (lf 9150566950839874437184) (lf 156132798865434) (lf 156132798865434)) (node (lf 117111478853765) (lf 104463671476246) (lf 117111478853765) (lf 117111478853765)) (lf 8121032777) (lf 117659288002646)) (node (node (lf 1315079680977813508) (lf 14228111444) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 114912724082885) (lf 91265371258918) (lf 114912724082885) (lf 114912724082885)) (lf 16577781975) (lf 117656804900950)))) (node (node (node (node (lf 1106053) (lf 1138814) (lf 1106053) (lf 1106053)) (node (lf 11879637157) (lf 14630764634) (lf 11879637157) (lf 11879637157)) (node (lf 6375989319) (lf 107764890763326) (lf 6375989319) (lf 6375989319)) (lf 1810621)) (node (node (lf 9887580933094851559428) (lf 963875879145439260) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953460909) (lf 16443031590) (lf 12953460909) (lf 12953460909)) (lf 53332287348809) (lf 3260721)) (node (node (lf 14295441541) (lf 116560312827956) (lf 14295441541) (lf 14295441541)) (node (lf 12953575583) (lf 693629115311538184) (lf 12953575583) (lf 12953575583)) (lf 53332690018337) (lf 3408249)) (node (node (lf 12819095707) (lf 8265105225299742343240) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 10335485978) (lf 48933703852103) (lf 48933703852103)) (lf 131407344681134) (lf 112162400952374))) (node (node (node (lf 872488965) (lf 1035922482496585752) (lf 872488965) (lf 872488965)) (node (lf 1342097980609806346) (lf 1117019159881777254) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 114912724066449) (lf 15570108486) (lf 114912724066449) (lf 114912724066449)) (lf 3514795)) (node (node (lf 1695889) (lf 15435874332) (lf 1695889) (lf 1695889)) (node (lf 1466531) (lf 1103486374122078256) (lf 1466531) (lf 1466531)) (lf 103971162662587912732344344) (lf 3547567)) (node (node (lf 100615985504407) (lf 8043735279319965663286) (lf 100615985504407) (lf 100615985504407)) (node (lf 141300197744801) (lf 7674728314962298044424) (lf 141300197744801) (lf 141300197744801)) (lf 1153045214430625952) (lf 94568201642008)) (node (node (lf 106113677910169) (lf 1035944476218802260) (lf 106113677910169) (lf 106113677910169)) (node (lf 99135754491495030974873608) (lf 7674701306558673305632) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 1666396739890462770) (lf 12886040640))) (node (node (node (lf 1105927) (lf 9150485864056349065240) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 1103472078054785036) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 104459510792254) (lf 14295916691) (lf 14295916691)) (lf 3293455)) (node (node (lf 2214731785) (lf 963886880033259604) (lf 2214731785) (lf 2214731785)) (node (lf 135802505322663) (lf 1103489673596534846) (lf 135802505322663) (lf 135802505322663)) (lf 999920078253801626) (lf 3260753)) (node (node (lf 10805780631) (lf 1035927978309894198) (lf 10805780631) (lf 10805780631)) (node (lf 14161633475) (lf 7674638245168773726220) (lf 14161633475) (lf 14161633475)) (lf 131407143526567) (lf 100059182235659)) (node (node (lf 11208532131) (lf 9150548947436481200212) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 107763280150566) (lf 120410416455883) (lf 120410416455883)) (lf 8523817079) (lf 14228185172))) (node (node (node (lf 13490004101) (lf 119856968712216) (lf 13490004101) (lf 13490004101)) (node (lf 11879702699) (lf 134700912541728) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 8781695121958818873412) (lf 48934106488855) (lf 48934106488855)) (lf 3244321)) (node (node (lf 7674638256168252833928) (lf 123156846067808) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103366039781530) (lf 1103509465611436106) (lf 103366039781530) (lf 103366039781530)) (lf 105785658228184424395685918) (lf 3539291)) (node (node (lf 1302559) (lf 1008911878103760960) (lf 1302559) (lf 1302559)) (node (lf 918844288368394372) (lf 10067050518) (lf 918844288368394372) (lf 918844288368394372)) (lf 16712016073) (lf 136350985674872)) (node (node (lf 11611185285) (lf 1053962173934157910) (lf 11611185285) (lf 11611185285)) (node (lf 114912724033677) (lf 999890383050309670) (lf 114912724033677) (lf 114912724033677)) (lf 2039929) (lf 119855828156506)))) (node (node (node (node (lf 1597573) (lf 963853888912588824) (lf 1597573) (lf 1597573)) (node (lf 15637815463) (lf 136354475212896) (lf 15637815463) (lf 15637815463)) (node (lf 14966989007) (lf 122058542137406) (lf 14966989007) (lf 14966989007)) (lf 1720444884563640382)) (node (node (lf 112711552868493) (lf 105561572507676) (lf 112711552868493) (lf 112711552868493)) (node (lf 864788446912544912) (lf 134701315194918) (lf 864788446912544912) (lf 864788446912544912)) (lf 48934106505241) (lf 3424565)) (node (node (lf 116558434287748) (lf 126455917625396) (lf 116558434287748) (lf 116558434287748)) (node (lf 12819292319) (lf 747672310840082440) (lf 12819292319) (lf 12819292319)) (lf 1585320401457315872) (lf 3539321)) (node (node (lf 14966841503) (lf 8265123239698251857992) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964745) (lf 1044919782925336602) (lf 48933166964745) (lf 48933166964745)) (lf 909393) (lf 12214255627))) (node (node (node (lf 4630618117) (lf 8264961083723387158552) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 1103472077786349576) (lf 129204227498147) (lf 129204227498147)) (node (lf 8265082710607389065360) (lf 122059347443786) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3227913)) (node (node (lf 1302663) (lf 12081004596) (lf 1302663) (lf 1302663)) (node (lf 20669964338) (lf 1103503966308384816) (lf 20669964338) (lf 20669964338)) (lf 1558297154224275530) (lf 3162439)) (node (node (lf 118209782210711) (lf 8265105215404137693238) (lf 118209782210711) (lf 118209782210711)) (node (lf 1153027620231151792) (lf 74772696842248) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15504007331) (lf 112160387686424)) (node (node (lf 123705863905425) (lf 14631403610) (lf 123705863905425) (lf 123705863905425)) (node (lf 128107132035209) (lf 8560226086891635212320) (lf 128107132035209) (lf 128107132035209)) (lf 2007219) (lf 13422878792))) (node (node (node (lf 581639) (lf 7896161310237346398232) (lf 581639) (lf 581639)) (node (lf 846771849111306380) (lf 134699570216972) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569923) (lf 936853182003937342) (lf 14698569923) (lf 14698569923)) (lf 3227927)) (node (node (lf 5436088337) (lf 1117009267364134996) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974220161174) (lf 1103509464806129726) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 14832853205) (lf 3424597)) (node (node (lf 87971199107208) (lf 109964048269376) (lf 87971199107208) (lf 87971199107208)) (node (lf 1459212463588810818) (lf 9395961868) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 1071984270166999206) (lf 119852807454731)) (node (node (lf 11476983971) (lf 9150566961834990714964) (lf 11476983971) (lf 11476983971)) (node (lf 129207314784459) (lf 11140792358) (lf 129207314784459) (lf 129207314784459)) (lf 8523800679) (lf 116557293273172))) (node (node (node (lf 13490135177) (lf 9150593950447406153752) (lf 13490135177) (lf 13490135177)) (node (lf 11745452199) (lf 1103475378200330276) (lf 11745452199) (lf 11745452199)) (node (lf 122609976631447) (lf 127550328864838) (lf 122609976631447) (lf 122609976631447)) (lf 3227941)) (node (node (lf 1269907) (lf 1409150) (lf 1269907) (lf 1269907)) (node (lf 1548461) (lf 134705073340504) (lf 1548461) (lf 1548461)) (lf 123710025162959) (lf 3318163)) (node (node (lf 6375612447) (lf 12885934144) (lf 6375612447) (lf 6375612447)) (node (lf 56630151028807) (lf 855766397270605846) (lf 56630151028807) (lf 56630151028807)) (lf 129207851638955) (lf 900818890580885556)) (node (node (lf 56628540203047) (lf 9150593984532266614870) (lf 56628540203047) (lf 56628540203047)) (node (lf 936861435992506508) (lf 11409227818) (lf 936861435992506508) (lf 936861435992506508)) (lf 206716307046488) (lf 15033524320))))))
set_option maxRecDepth 524288 in
private def p27145 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c0a1446f8ba211ba163c5d3058d18162e786048c13173c3044ca3811e328a0b5c08f02d5339e2e98ce69937019464d4ddf851235626eec153036106be0d780689ad3063c03181571ad101c628d83b100e1376e2a080328c0717ac3014dd984d203746ec4cd98a5233626ecc3250521375e32f86a89bab1434287845909b11aae37f86aa868b183c30b833e867b0d14308833c812f0214069803d012d19fe389867f03d9374e017837a9973012465c4dd18506166a32ac0d31ab9080e02e8202815b19540564dcf81ea373620f80ca8d071a0c04d4dcb852a032a6e4c6bf0c75194605686cf0ca10f3e1a783ce9b8f1b04367c7230d9d3716048827701950fae04983ea9af303c40e346c38a2610b2329c0ad1af204ba327c0ad0c9e194c39087130c761b0c0358009070536fe056864f0ca61c84389863b0d8636fc1c143ed81260fb26e1c6d10859370603282790195362e1d3842c80e301c46c581b49b7f0024036468b85961a2a6dec037013536e62048059069e36e26ddc0591b730e6c1c24db7884a165a6dac2890b2d196614185968c37196405643118c360c426d9c0ad0c9e1c8431d806c9b6301640a6812e9b5f18fc36a4d5f8c9e02b2387cd5f040516de392870f0b6d35f602c8d7c9b5b035c6d5c05900e135f601c80689acf053406b82670d17016433186ff0d16080400780071acd198e02c86430cc635f26b6c0ad1ada06d26d4c65f0cd11a4e37f86928d931ab436446838d0602b26d3cd9b065906be6c581ae9b4b0164067809700d6368e31f864a9b43113c27584c0846f022411b464d8db21ab43264d9f8bae13b46a94d6b811a039c1298d6a9b3b070429b4d9b8e321aca6ccc44d095a353a31bc6370dc1365e223851e9b2b175c2fd4d938e561bc639286f08e331c6c38c46578cae02b236ec7250db9364610682dc9b1f085c16e4d459a8a0af26c6c5e109de1882477c3470e5303946ba47278e521c9c6a448e791de13cc4734d6f884e165a6acc421019518ce07186328d2302cc05c8d58847308e40568d6f0d211a3e390868e8d0f1c4c3434d8b8cee18fe389863e9b1335142fd4cef808a33ba6bfcd470bf5192639186488c63022402e86309aef01746bf46c7811a03a4051463183aa18c46bf46838c9e1c843234633811a010c051462d8d061a2c31686330c761b1c6bb4d878ca602b26bbcd7700d9361638986c29b071a2c37f86c69b03108c2884d7f83aa080a318c6850c621a4411c4d7d80d200140964d7b81261074065465f8e26197a6bcc65f0e26194a34cc6330d3135de00483849aeb02346ac465b8e42196a6adc069015a356c31d469585221a54316868f0471358e6b186829ae706040964d718e421a0a35fc7210d7d35be39186509adb356c33a4d6b809a028a6b4c0fd02811986330870d0d11359e09680691acb196c6b1c7210c7533860498ce09ac318cc3454d5f8d1602b431986569abb0a4405686951ab71c843274d598096028a6abc5d70c3e355665485f8995b175c6564d53895e10ac2b78d0e9aa317441b584e708dd181e2e8860683c707840f185cc9a9f119437085fd0c6f18dc38e46398c721c9a6a6c1a70a3d352e09d82e09a93175c3104d47857e351638b869d8e4a1a7231ac7190c6a1acc19346398c721c542fe4d4385160c9a6a0c0c90a1d34fe2f68d289a7b16d415f4d3b8bae17f269cc1dd006534de2f186208d5f1abc352c7290d4934d628e8d338dba1c94382469f8d3e0ca431a86b29a631c9c394869a9a5f0a8c15f4d2d80fe0f22695c4e10c310b3e09582ce9a531894693c5cf0c0d1c4638885b68dbf1c6c36f46ef8dde1ca43354d2581e60d1a333c6370ccd348e39486ee9a431bbc39487149a3f18d435382ce9a3b1b6c372c7290dc9346e68b85cc9a331c6c34f4d17805a00bc2a24d1583ce0a0c1234d1384fe091a688c4e107be0ff2687c5f91a1b1474223c7190e361c1a21ec43d016e111a685c5e306160b320edc1db03b20bda684c2f305ee02440ec8281048d3416307861709c63412683c60f0c2e1394682c1c9038e064419f4d0385863406080811c99ff174c18082c699fb055c67dc0fd023933e64e58569138d2cf659e8b4507322cfa305c6230c152cf66788b47073a2cf267bc2ff05ed33d6181861899e702dc06381c699e30ebc1cb8b4099df0184075815d010133b600480050002102c1cb8477070604bc675c6c519d31c343304ce785fa0aac1634ce583261432671c0bd018600ca0eec1db03ba1732670c42307d9337e2f5850699bb109c0654cdb89ca100266cc41f0326142266bc6250c1533562f4860899a700bc1a98355024a0b0c2e646f98e421be2668c157199f03f408f4ccd89ca10120e7c0b1017e072a0e4c1cf01660722665c5cf0c1533262948cc7883e1112662c0c50395330e19c8cc181e20a7a65fc42d0d7e1c843684cbd84fa1662245c48b0b86121265dc52d0a56186265bc5270a4a1862285c09306a232da283c50b018e141a65cc06101de0eec0404cb787de10741f34cb58b7a139430c4cb38b96170c0ca819705bd32c6219843b019532be2eb85610aca159c2c48cad8bf632ae30f8ca98e2a329e3948726994b176c25085fc994704340b54ca18bba17f264fc45508ae00ca64ec5b30579326e0ef827f042932662758c97889e12fa4e1c42b1385) (q (ReplayFast.packedGroup 6 0x100421a83789e0f0afc351871f0bf939b6736851e9e0b17bc2444efd889a11922f3c093011e137c77e42cf8bce0b3a781c44b092a119268ec5e70256125423e8d1d08c93c0623286e3857e1a8c3714eff811a024412e4efd88a6136277dc08d0122097a2a8c5510b993be601b8e478822391a77bc6170c1e35a41a04d1f9a3e1cb277ac223068d39f62e98e7c9de711142004ef1804e00642e985d102493bbe27684c09ddb00dc0358da30e113bae31b84649dd317ac6934ee78c2e0d1a772c5eb1a513b8e09d8ee188a212220f3c60d03cb07940f385cc9dbf17340f382f69dbb1bc4382851e9db7022413286569db3143c05984429daf03d42214415882a0d3c2a7838a9dab03ec3294ed38116104c3664ed18bbe187a767c0f10322032a766c0f11d97064c0654ec9805e3abc64f811e9d8f011c04047278e4e1c52762c06309153b0e75b80cb011e0bda71ece3d07053b066c984c08ddb12e437686449d7f102c1cd8e4307113af625e83d29d77188c30c4eb983223ad275bc0910502032a75ac27b06413ace0c883208ca7016c3294eb180aa00ca757c53d0be21732756c0b7016a165a14dc29b0606027c12e4eab84ca074c11b4ea9832a04140a44ea78bda349a752c31305620bc2751c42719793a86225848f08c91b7e22586de9d3f1bf439746df891e363423286df0e593a760fa82c69d37189430c4e9989c6186274bc4e308dd049e22c84d48243049c00d81209d2b114c6a84e9385020c82748c45308dd3a3e21385989d1b03a4221437d81e607321b9c373003e0df2745c6231a4d3a26276851e9d0f0f7c19c4e8585560bda263c4f3098d3a0e2f9848c9d0317cc16f4e7f89de126428f4e7d8602186273dc5f302760b7a73cc24119ed353e2498d4e9cef0c1c1794e7589c20f7c2694e7389da130a738c07f079539be33e86d29cdb1c1438386dd0e3211942d885fc9cd70afc2d985fc9cd3114c2694e6785fe1862732c5db0bfa398e6cd83289cc30f7c2dd85809cbf09042c14e5d84820bc272dc1d9048d396614b833e8cdf394c3374e57810e021472ac1a902e136866d086f31ca71c642fe4e51889a1312727c08d01ca032a726c61707f9392e27084d89c93013c05243eb87d60fb41a88ccc9bd703cc6f54b5781b6033c06c8b569c8f0d3c1d08e45870a390e6e4806c9b9b064c0798dcc9c8314ec2c04e3f80760e541c28e3d9b9201aa71dc043014914d6281845909a514c629a860f0a6138e666b860b039538de0c382cb02590ce622c84dd09f2134a12ac0c90881094e19c87290096095412981c91c22174465d4e35807201b26edc5431bb538ce2a285cc86730ce407887290096094c0528e1109ce17447154e3186660712717c0c5038938b613d829e9c570cec19c86189c53114423746ff8dfe1bcc25f4d639ac60802713c2a9058d389620686cc9c47018c0cd80ca99a7334c0354e21833a050270fc27d053d1abe35783269c3b055c0e24e1b819e00dc0344e1989ce186270bc32105620bda70ac3170195384e13d819f1b9d33760cf8cdc9c23047c0938101058d383e2cc85971c1b14ec2c34e0b88a23542704c51b0859381e1a583829c0b03f40a44ddf8336018c6ef4e039b620de20d7c03702da06ba700c4271bdd33761448cdc9bff36ac6d7cdaf085919fe33f864a9bfb0af434e86b1064d37ee28d81b087f303a41fc80a49bf300c41bb4df7805a07ea680c2ab1a0137d60cf8d8a9be7161c2a181fa9be318fc0364def851216626f6ccbb039537ae29481ca9bd3066c6f3c0fd028137960818d5084af013407282570145378e31f8daa814f03a41fb80a68d2b02240e986949bc303cc0e34dbd882e11cc1c14dbb8d6a0ca26d8c35506a617326d2c1850d9935ce0348d651ae5362e14483209acf06440e24d5f8dfa1472678c2e30285334e31e864901312cf632186991bb10b8e2f982dc85b70b6c2e282e28e4b360c1c2407180b201c234ac2650d29195604286548d070214341470f80ba1c3a391c05319a518b602f862c8e43036c6c543cf81160f3a38dc0851b491c4e2b38b3c8e2305ec6d8470d82f6359a385c40b1b751c260428dbc8c6309b43184701876233c2036c05900d901a602c806880df0164037406b80b201aa100c05d0401026e042809a82c7021c0b1438780be0e1a1c2c05f07090f4604583d08707017c1c1438b80be0e2a1c4c05f0711081602e8204825f016c097413180b604c2096c05b025902660428098813b021404e43d381160f4a301c5cf0c051bfe38d87108d971c6c36546a78e361a9a336c7250cd91ba638986e88d9b1c846af462b8e4218aa35bc7210d991ad635b86b48d471adc35146738d6e19ca37ec70b0e111bd638586f48dc31c2c37046718e1619c2356c6ad0e011bb635686ec8db31ab436c46bd8d5a1af2340c6ff0d011bae38686fc8d771c3437546798e1a19e200ac723002919f639186ba8c5f1c8c33e40158c5e0052315c62b002906be06b8059035d35ce07d805b1ae5181e2f586069a2b024468a4d138122344a305c5cf0c1533562e78cd49a0701446814cd78b9e335a664c0f319910f9e04983e6814f023405343e981260fa210ac0650429091e04882468283018c0a0414780c6051a0a4c063029102060308080814b023405240a3811a028a054c08d0151051603181448287) (ReplayFast.packedGroup 6 0xfc06a849509360d84737842c9db7125424d84a113c9341e02483bd01011f960e38cf503891f563f287d509321f4a3f2c4a509261f92661c54f1e812d4e2de85b9091918e631c861c8d27133c0b54237846e1a4c76d4b21810a022c5a94b11817e02c40e24b0b831211ec0974733875a2b82345c1870d151c362708400802b02240ea80148a4b17bc2b0443f85961c321bac1d10401095e1c680c30162009400b82571ede149439983f506ea138c21f473380c214b62968b2907563092296c39f07222c9a292cf6f04ae0e340308b2f18663e5c1ca8c28851f176c2fe425784ae3dba02bc41700ae062423d873301b2099c36686530c7600140344257871a030c0588445051e330c29284e91d8a0194031806100ae14b46198b7717be302420b8f83031211ec13380d90c221ccc29986cd0456191c12b870916bd14b629284e91d8a01940318061073e2dcc564815108ea1d0c115815f19760bfc7d4428f998614942748ec5071a030c058806500c601845908b29163a2c44597841708e60e441338189164e3dfc22083f716163e1c05f80b10042005c296828f038a341c08e428f8e66015c0a581c10f560a3c34180050ca52cd61ce83a91669330e2928f851ede1844274838d0186030405884450a660bfc6614f858a4a13a4762838d018602c403180611ede3e145948b11165e29142228cbb1f0f057c7c78b1a9f0b3dbc2748ec5071a030c058806300c211147c18c3316e62b2423a81510e8632ec0af4f839ede13a4762838d00c601841ca839f1f0a2ddc23d8cbb02be3e0c3a14f6f9f0e3dbc1cf8f818736310a7b1cda3013531ce6398c69076a31aa639c3ab075a31fa3a4c39507420e7c63a4527873e0e6c1d08c8a8a4b3e047b1874907360e7c7c88c43071a0e6c1ca839f0a4a3e1429380c10162018c0308021002e18647cd815f18e60a7c180811c98e7008400b8305023914967cc8c730a4a31ba7c8cf630e920e7c1cd8c431ec61d241cf839518523d8c3a4839f18123e047b18749073e3e447cdc52918953e467b187491f220fdc7cd4fa9802e008c16281fa9f370e7c5af80d9073e018c01b809b0c9618fc7c180689f0b3e6c57147499ec61d247b7cc331ea30ec461847498e9230ca6bbc26d1aed1d267c08f63186a14a4293838d0186030403180611f0a057c7a88f611ede1d0c24e874b1a4e17a42cc87490e9a3e9e2c58c389dc717cc77145279f4e0e6c1cf8c4b0a4e310a7d3cc33186a0ec42938c309ec73d8c7c34fa58e4e36527ccc025002e11b427283749f0f01845948b2f072e2cb27b1cf811f32019403180610a4e14a45948b1d16222cbc58d815f1ec60e747c78ee90e9a1d2c2eb8d9509521c543a08ca71f0e18742a787489f230e347c84b3b96820e4459d4fa394960e445244fa18bba3e7e6c48d2e9edf3e1c7b785789f3b008400b81249f37009400b85d106f13e660308b309f2f009400b83f508da0dd27c0cf810ff53e5638b8f938d3a34ba1d9cf9307620ecc63f4f9398f20ed463d4f91818602c42204f8f829e11dc3a14f8d8d8a36146748d87001604ba7c0c51308563da403180611f0212bc2588f8d0e9606840af4f8188563e041c680c3016201842228b449f1b12bc25184b1092e1d2c3ee87ed02323db43c885f30f4a148468ccd191a5d3e2e2e385c109111a2e138868a9f13162c30e4f878bde3db22b1c69d0581157e2b185c10abd3e06215838d018602c47c0842b071a030c058839f088a30c27c2cf85076a0e7c61b4f8598660e846264f8396ee05345d74f81888a310a7bfc38d1e993df62eb861c9eef0f7c2c04ed583023b52722cf771651004e00980071c893dee1b1867d0c793de62708e7c9eef0e6c1d38c249eeb18ec35f83829ee717b43024f718aee0f226fec2a31bf938fe1a58e3e9edf17ac7b64f67818602fc031850f1ece14327b6c0631dc13da60308f6916623da4031848b00ca312c61a8b7917c20e7c23b87bd1ed617a43f5854d0aee31427b5c5770c113da606180bf00c6143c28685eb1ecf11642444f639ec6018c0308f65965e053c5884f6380c22c6a7b0c021002e047a7afcc350a9e314a7aec6211abf357c3974f5b80ca018c2f682b105c13d661858d371eaf0c9c7aac6b50e613d4e34e82be9a3334643834f5180c601845b98b29029a2ea2683c3011cfa341c1a34f4f80ca018c15482e09e9b030c05884449e971904362839b07060024035470f84ce1c3a316c62d04053d262e385cb03d13d1e17f82f29e8b0d2c1c883829e8707447a0c27304053cfe1c280ab040537c62168df10da93cf602180e301013cee1f98f3986a20f9a188c18b04ea0c4279bc0e501453cd622d8f3386b21732798c0b1015e0d4402980329e5f055c0a14f2d89c20f5c29a4f2b9cc617fa752c52f1d8a32c2377c2fb1d4905c637781709e530bec30c4f2788a23c062f985cc99eb189c67a45b18b6216cc7804f2583223ada791c5d70bf13c861ef84029e3f17cc2414f1d89da12fa6e9c01b1ba53c6e18583289c1b024c0488e0c8dcb17a4302c6250c0911f6372847c9e33024c04885c10b0d3c5e78b83fe835f05e40d74f17817a02bc2224ef3817a02bc049808d1de53c560e083469e2710d429b4f1180fe057a784c093011a00ac00c8f089e1f01fc786c575078d1dd62c387749e1712b47834f098806))) (q (q (ReplayFast.packedGroup 6 0x116c1ad4e5388b61732379c4ed0bae129472986f30e5a3bbc6a48161060e3eaa85bc491095621b285ac4970962217a749c2f71d260bca859c4a3091e2672858c3071da142be13b82f0a15b108c1f450ab885213a428e50a984161582853c219078d42962568e54a14717c42b04d0d9a1a17f2777c44d1ddd426e84d8ff6a143129425484ad10a5426e25384ab1351279e4f384b310d13fde43f88570946219a7e9c4230a1d255e84d8fd31fee255a84fc06102bd2f0e6458bc30a32324a84ed09705e1426e84f909d2135427e4e989e5093a263284ec4930952265a84dc9a9092227fa4abc9d7092e26422cbc5d70bba17644ab455b8ac2156c1078596a1330bcc17a8091212d3186047809105e9317e2598499095e21425ddcbbb094212d44cb4bbb90a612744364bb7976e318428d8bba976f145c28a8bb697732ee462f851918c5425e15b82b9006540968128402a12b0324284509386a20fa2848c5d71e0d357e27784991abe3df27abcf570c3d423e1898fb8a11b1cbc1858f56a11713bc24c8d54a11308642af5027889e409a843c5730dc942162b98cd4a0bf1bbc189905e9d23137c748508389de35327fec4511ff9407e2b789ae8a3f06a428f4a1989da407a4a3c94712de0c2c50c50818be214fc2e6507f89e613b44ff503d856240f407f82f69fe70bdc1798281048d319e0d48ff287530ebc1d4839d18cd41f627989fca0f7172417850799b2e17f283bc35120eb014c1bb50738bde173273bcd4902c239da838c5cf056217b42e646358c6a17ea837cd0d1e4541b602a8378a09f0844827506b83521a7a834c4a5129140f615882f7207a05aa833c5b90b76156a70bc16b1c2e0bd2832c4ef0c39350e1838d42a0c717c417050618be2400a6a2cd451941417e6898fb88dc71b8c781505d8b121cba82dc1c10a65416615182bc9e670d5c799505782c2135282ac493094a27f2829c4250195414617d82b106260bca827c5f11f71013602680a4a09b129472a504b883a14ba801c2110ac139562d890028d3f0c2c34f432b8ce61ad40d482ff19ee0bc40b083071caa0cac04a828b04b940ae2d8902aa09308d471d8260a08f11840b484d49a7b34f42335045943e123c50350438bde156a820c2b11d5d40fe1e08049079136ee6dd87309c2f05ac70b503d85620c7c17845df8bae177c515503b85e2065c0b54d458546351281cc0951ca940de27383ef083a11bc22a845307d940d624e85f89f6b3ed42455033883a1112818c0b707d940be0d481a510f53fae1818feaa05b06a45e0502b8ac617f2814c5a1064d409e27984bea04b0fb420e84049fbb3f7444c5023a046269425a887aa04712bc2598854a043031c19044478a3e111c2fc501f89de27d280ec5d71ca5406e1818e9aa03303fc08e47c384ae1f0a80bc02f003e048a80ac43701953aee2e78ebaa027116c0194da79b4e17f2808c13b09151cbe2f1830b0c3d1bd637a872f0c39403e2f784829fcf3f9c396500d8b8e1704241500b8ade17e2804c58b0ad2355a803c2df200b0654082816aa00717f4800c7171f8f1a7436e8fc69fb703cc222466f8cde3f6a7ffc5ab064d1a7e34f8d2e9f13177c7c44ffd8bd6120a7fdc31f05bd0926119824904613fe62f4855a9747301c5d185191815274627684ef13a13f462538fd09fef1264257898a8ac7158c38b452788ba17321d9c3b30a4d3fd62768fa49fe70cb46cd85fa9a9f112c6a74ff19c0a057a74dc5cf1d353fbe2918fed888e17fa393c7270bf91b86370871d1e453fae14b82609a9f176c6a74fe98926351e1518d4719413f9e38c8d949da3162c7684fe5831a032a7f1c56d14353f862a68d548eff095c3bf4fdf894612944d84fdd834e211a7edc1a902dd3f662ba855e9faf275424b898e9fab03fc0924fd389461294247899a9fa3128c24788509f9f126442f4fcd831a072a7e5c41b0d053f2614c826095ff2bfc28a851b14f13f1e69e846495ff29dc28c8afe9be3036c6f8407181b601c27a5c0db1e95377606b8ddc9db3107c76c4ebf81b63afa7d8c5c91f6131ce01e809a802b017400a47498e9231ca790c4e11e413c9e2e88f269d9f09ec7674d1d88963472263c44f098d0f3e20883ce87a710241e94f8583323e127e2c1990d253c262728f089e5f063c7974fc3861634da7e0c0e9014937ae0c98dea8e13033c3844fb385563eca68ac6231dd10fe602583f88af715ec68a40138a9e004a7dfc0b5016e091c01883e89f7b109c14180ca9f7715a42fd4fb985620b727dbc57719ad3ed678f8d689f670bf4178464f8c9e000c0068e3c9f630bcc17c82ff1a293ebe2e485609f5b172c1704fab85560bf4179438786960e1a316c425050615f42ca4013802618b27d4c4271f37067c2864f9980a204925a3c6dd08c928de2b48a288e2717942ed85e1146d1c062b5856f14550ece1d987128a4f0ecc5a3870116950ece29383b29f2f26c42b489ac8cc319840984e3b81c638ea7c8c04501fa056408f4f8f88a613527c3c53f006535562eb8d550c390f4e1a683d29a27077c6894e1d831e039470e4f858846133c2864f838a820f742c04f7f803e3cd4154811c8b27075c10a45918b2203242c94f6f848209626d4cda902c53d0602780a29cdf0e8c01f80d508160d2c7378f450d82361433e86d506c2129c2164e6f8746) (ReplayFast.packedGroup 6 0xb2c60e472781b201b223ec36b0e7d11e60f5856704610a9e29d8e5e84af095c3f7816f0ff6018c03082a70932126c40d874d1a52073c0af42a784ae1fbc06180bf0a1e1ef415342578042005c09280c3017e143c0b7806504ae1f8c7b484790f0a1fb423e879b0e4e1fdc5f047279a923e4c395447d80ca018c61a8be105b644ec1838fa5195e15343f5447984ae1f8c06180bf0a1e0a9e031914a84af1fec06180bf0a1e019403182571ed21d742f082a70f22126463e8bf7171211e423e87790ea21e4c0e7902d0ef90a9e229816f0ff60a9c7b487c30cdf35443e742a78bc2114c26f84d502c201940318021002e126463e8bf7171211e423e87550cde04740a58f070e4e0a9c13881871c6e375c187475580ca018c3aa82b10efe0b923aec4530eb9095e3fd84ef08a6095c33887c482df05bc0e7806300c2008400b815f02391f263d2869f10351ef60318c3308f62dda3d5c7ab06161e6a3c7c5f30fdd1c9620c81d10e491a861e6858082df1a840619141017e143c0b78c4a8d43450435091488eff0c1c39346a18ff61264350475d84ae19c43de46a184ae1ef42e187d50ce335443e4416f8ff645043c787e309d21dfc8a485d50b861d743c99147054634bc78386a10faa145c33884df20ae05ba3e8c4b31e0d1e4e032806322711e3e8a487fb09320a3c38b86dd2282095c3e284ef0b863a843ef8d510fa11dfe3fd91410f0a030c05f850f0f2613bc61a87fb22821e143c984ef018602fc2879149093201945fb85d500ca3f843c785f10ef211f423c877f0ace157c2c486388eff018c5c685750efd3f862a78fe088fb1c9c165847d051d1fde03182cb16f11f8e3fd87f709de13b43f1514d8e9a13bc3a15149a2821fec12b91491ed23edc3e2c7bd09de1f128a4d1410fda1fec06180bf00c6143c8a4914b986a2de423b8c4aa293206c27787eca28f1e6c27787a6a28345047ce514589ce11ba8a0d1412287095c3df51419c161f2a3c0ce0b0f0141e62529078a27f17cc7a7513d97b211ec5f0513b80ca018c2e485c105c144e618982daa26f15d42b04eeb9dd617e272ec2ff1cb9433e2f88f4e9f1b397c120907a9e97102c7a54f6f8aea433a797c2ff1edd31ce0698c72824f13740934ec981fa3cba6f6c0311d91360e0748dec882b016c7c642058a9e10546c182048e4b153c3928cc29c7b0e9c01d806a8e2305347a5839b19d21c4400880051c793b560438ed4a26b138c29b5133808a020274ec3051d3944c60798d589cc7398c2fd512f84fa3b32896c4ed1a6d440e046809308052d2e3a48b3922062d2a895c13d1f1544a609e8488a24f04f41705125989611ec6194527a136149a891c13305c1448610481e88ab315642e6507f8272057a507c0530245274683f89d1141d394e15890ca941717cc72947138e26282a88fc1911d2525761548eae92b7256c24984a912b9049e27c8126a23b023c04882f6a217024c885511b8a1a3e1488cc19f05e5445e20f850ea22b170c2b04f0188b23c02889cdd509ad09de13b827d0b0544461838caca21f06540a1510d832a04140a0510b86a200ca005c12f00161b32884c2e105ba066c0a150e78b96172487350d9816643627e9cfd309b1166e144859aa20f11ec76a510585523c02678ccf105b5440e1c98b3ea20317c484d85cc98bf09e42ae4bbb98be2eea85dc2e1021304242e645278be6149a464c8cb094a2322157c2ad055e00ca84dc2b32135029e02780a6919f233c47a84a311bd23de0ce815e91e323dc47884eb11d1426e15a80329fef3fdc42784b313193fde25684a510a532ae2eb8caa8c73175c31c49f99836146c5d249d189de27e243ac9d110e9200684d8ff7217627923fbc8010fee13ac3f750ff8be6117415a85cc9e3f3c7c2f990b58b960b724edcc1d18120c945d7487593a613cc4ed486b90d621d4279886c9fa33f4485a487990f243f627588728c9f017c3274e83827e3a0a4b7c96f09da25d287dc6a70e5943e608081030b9943de15a82dca1eb064c2874a0b8bb2282a27ec4fd0a613f9e7f38f7c9c2b0c5470a50f3a1ea43cc255849110e543d64ec8869093e264a879c99d092a2162878c017004a01841bd83c6932304ec78843eb932243c4255849513350f5666d83eb07aa33824b1c963095212b44164963919212d4417485f895212d442f495b92b612744b1499193ae219c24f8990a1e3215c2488870a1df12247108482981b2ecc6068325184143b62e1846ea1d7188c75350e9816a02cc19050e786b6425a872c5970bf1438e3138e7ca1c3434416350df86160c9a86ec0d700d9436e7aa861e9d831784279844f1d82187286cc0b70a21435e09482d0a1ab21ec25089fca1a71264259886ea15312644ea501d8bde17347c3c53d1f0d39de29f90a889831c5c38a86f1194e39dc26047278bae1c9a6c6cd8d203a1cb223ec47d0e29368624c8da0a1a307cc0fc8032a19f17c410890cd8a7a1582865c5f31a95432622d8eaea18f01fc1e3423784ca08da862c4ad092621b2861c41f0a11430605686eb09e942fe2f0844f09e63b0431049b989e626e276ec49b1dba3262435c4ed09de21aa76fcedf1fe5405621790148c0715dc30150b5a16a262c24d884ea16f42dc4cb849510a542f605b850e995732ac2fe50bb896226426d0c5db1b4142e606384429ddf)) (q (ReplayFast.packedGroup 6 0x47d67b291f4a457067c28752298482161a913cf2106d248960198543048a488e1ef8586a443183c1fe86c70805487e0c69218a43b17242e082dca43710340c586cca43303fc0b54e2581be38926bec5910b3210942c34d6587b23902096c12d1aca35f227bc51909ed485e36a842c9fef00ec1d38ff6a42b107490a4eab899205aa347c03900da18ec3478eaaa42b0ee45dc468187363fda329c6810c851056205817b029e0e5c23b8415001a194a20ac14f072e1052909c42504fa47f220ac17b08ee1052907c17d241d484622084e50889483e19281b49ab303d46ac4201859608022accf47048d155e2ab8558a41b3d1c68982f88e43191436c8720a417103c13a8d869c13102c7044d5984fa3562904c0d702a601aa20ac4150705481e1c78e068ccb1994902c6d90859480e06d87c4a403066c0a451ff88120d341e84109820e0422005c6d50da2197c00551fd80c203b406551fb82fa09a436650a1811209bc6c34eb19b623ac2849c19d0285003e00782009fef036c03643ed88460fb22a9c3ef212515462a9855096733fdc59c839b18dd3fde1c78395168920064008ff7214212d42578860a3f30b1c028811ea3ef12b425989e08b27164c11a51f5975e2c6c0a88b66a3e732844aa4cf785fe33da746ca43064a291a47ace8d11e947c60bd8477026147be02a837a9ddb033c77651ed809604928d1c04f0ba2468a8f5c0530249468e1a891a2a3d30d441bc51e782ce3eaa329c653082a4796008838299ef33dc0cb82f0a3c706e429951138a1a444c06551e181de44ca1d2c3a518f1477e00e803106f1477622890729e330844119480b8896124c232480790163c642b488069e373c6c7e15113817a02e4049808f2225476e04680910c22097a8ecc2fb2239202e706880a9c1f383c2c251d7974a05345b751d58bda18228e9c2b122394746048808f056233da8e7c0bb015e0a7a78ccf1910213ebe2e28fae9e33473c78c880aa39f159c30451cd812602442c351cb82da06c230dc6c90c3547262b391c89cb30c0c72c51c9842215842e482dc9d0b024404782fd1d09471e17f824b04f60bdc0cb80caa38b090417f8f2f2387097c07380a4a383184c3068536a36f16ec2dc85cf0af2087c2b24afb94a646dc57d51bf9b461c228dec0eb1d8d46ee2748e7499c333841fe51b98aca15e2801c5bb0b72400a8dbc39b15dd46d62b4891ea36737042ae51b1884646be21385809b1317746c49058a35b1afc3734dc99b921dfa8acc3f101d245628d5c2410ddd46a62dc85bd0a0a04fc24349e38c2618344f180caa34b0744101c26704052bfe6e4806e94eb2bfc8d28a74a34f1afc35c4cbf997e1dfa8d2c5170a362be28d1c3f306f545fe1e383c922fe39261fb8e489c7b036c71e51a18b0227228cfc6130c1a06e48cec5010a6536462dc85bf1b21466e309860d037246660cf85329cc7177473151978b9e17444674fdf93da3f7c50f51938952464a8cac9a51fbe263a8c9c4af13c146462568854a31f173c2e889eca31b16e42de8193031e121a4f1c4ff1d4921964f184b310c9462e25284ad10f9462612c88fa908715a442151878ba246162b489e8a30716e42de8483083e0f228c0c4ad10dd45fe07480e3079145f6309860d087606fc29b487990d621e4440517b8be20b928bcc53b0b0535e60c68d78899703fc7e243ed86ae132c1f65177847a33da6fcc01d1bf144be07581c68a4f149c0195119884e44ba15fc19922310a9615282be836714640d940ad80b2036413280aca2eb17cc09d84889efb13b47be4d0f8bb613ac687517389ba05aa8b8c4e322df014c237516d884e36d2898c091050644c28b5c3db06b542d62e190b480271064009516980760d347bd9167819e01b230dc17d01be186a78dcf551e3519fe01e867f18e5459618083468d2f19e434b4f659eca054c0a68b76a2c700b408e516180560dda8afc0fb025d457625d816aa2b70d541bb5159883a11028abc477096d45561a784110709454e01b806aa2a302cc0638440a1271074849510f8036443a31cc59d0c71453e0ce8146a21f00bc1bb50e7811209946ae4dfb82b22daa67dc41f08812ee61f7844091632f641658c18913717b47b54825916220940d5889a976f439c17849778c4614da45ac0df1bf5227e5db8bb8912f0414887484d808a33ea091c0450245210e50d89e9094a28aa40fc4ef108606ac0d4881e9087210c0d38896905320a44bb884d034e227a414c829116a06944404829835606a44144e09872e3822725c3df1c95452e07e8144a293066c0a3504b89f6412c26951418276057a89cc2870b2542b603e83c885a33df487d82d0a0af01540fd502d8bd618227acc5ab1eb1363624c8d8c9fc3043c01946e18896124c370846486b3171c26a84d906b242b27c7c42307cd3d162e585c5090d3a367468833094a20ba47ac8df11ea129c41c4e8d896612b446c495d8ba625726eec4e70809375e1808e269b670a5c7974d1f87ca134a657c45d09112fde02a910a971b0fc47464b898a9e152c61b47f78bc6347c69b47e39b9a120a3e2c0591b651f0e30584448f7b105c7a24793881611dc7a2427f812209fc065477f88220d3c1c1477d8756334a19bc51702fe3772198c337066218623bcc57d0cb11d76074841d07e2029400f83e68eab137c7c7475197be) (ReplayFast.packedGroup 6 0x316423b8c6296db2dbc1928b6c931b11cc5b9435781260d5c4c652e78b9a2576230895ca5cb404c782495d88be00ca1abc35712b94b8e23b8c18a5c306440e552df8a6e064c29752dda452109472f40f7837e03da96dc543047e160a96cc2ff048209723eacec50fa919860c382cb0cc208027dec0911f7936960438da4a5af11d434252d5819e004a49fc92b12960e0449f52d38166031c222507da0fa2882968c4ed09d62672967c5410a8638da855cd11215639d270cc5d11c3132a66508ca90e5d232e25484a511952efe9678bbf0a2a2f0a967c51717854b36024837aa5970b5493a448788b2121a964cf97258f15e46264c8d991a169460852c5a12e3a4a961c4770efd33ae675868495ff0e5457f52c1811209946c34a3981ea11124d4c471177626a424d885683db313c5e68c43186607b45ef4a35946a28e257fce0700762bfa6e3c3cf1b8e1dfa6ddcdbb1da1266e5dd8871133612c44ff52bf88e611d45bf4f4188023d041fe52bd884a3ce2890c23f0a86448295dc07904554ae674b8e71256f115c08e52b588ae493a959c23f0a8607a27a9ce0b13910cb61968da70d6216cc7a952b1894a3bf28b0c01922c13fbe2b78feea55f10941f34fa59f4a16747ac8fe69fff1cc435a8ffea55b140474152ab811a096a6cdc3291b363652954c5f3220a047407e8ee0a54f0484882811ca54b00bc00f8124a5473b8c08e5237a46e35fa94dd29b0ced4a862b383c8a53f02841b692328b3f16b42cf8c14a53b3e5c62650c1810e12f420990c08d2f07c40fb803285230374148869703694a6e32f8684a533114474b52978be63b8294ac451090939ae19486b10d661a7438c8e6aa52317cc2444893923a224c0d4890ca4e34a447e1524f81420472137c27104de2f427b6c16f1ed949062e28488a427248450e8a2f209a27aa903c1072401250e2ee85d7128526f621589bc9c6f044408b803282f305e471b420184e2080220ac0df082947c60a791f0a0cb178483251dd8ba24772801c575200502b604480aca39703646d5504b89ba412a8c7c5c7222907fe07a81fea31710ec8c5518789ca49028b8c061249d459e2059206a2bf024c909484d82b221328a9d187231d446e0679152a20f00dc8b350cd8bde43325c6c41d17191de621287788f7b11cc3de427f80ca09fa389c5f70e2539a626f8e68a20b11448b84e4981d239226f6c02b1bd93dfe2f98f7ea177108c88d5081882e441a789c2b521750816139820480e3054c038484f8ba64412389c5d70e250fae42783ea93471394789499f856642024cac995134613bc4cf45938b2608ca69cc0511a7138de06891ca8d1b047409080531d211a160c0915e8caf06dc19e400f8cbe1a1c0078e368c5f016c0c3865683db074466186850c5e49c4346800903d949c62d38c089e87013c1a883f306ed1a362a78f430d1a1b24392870b07322cbc1148c4c977310745dc4fad832e3ada755c19901fe3aaa197c32f066a1862722c2830afa396a59cc5c31f592cde7228b39073e0e5c1c88b369c8b39146184fed8c4a49c271cce391fe135362598fed1a994a4e2ba8d2c9ebb13bc7ae46a78d4e0b32948ce9f0a3d41be2f58f6a9b2f167c837444789d2111a372cd97051d15c62b886e4a45f064c9174f1b83523c6a947c5770c154a368758e04a5170d9c23752898b1632b2943c21105b54a162728e66a507159c30551d789c614ba6add27519360bc251ac58b14690e2e8eb8b2483ff10842224069819e00dc034863b0cb61afc04280590312105c585847b1ab6004409881ff071542de3428fd18c9231ca4e9ccf10281263608a8fe093172764256887290bf161c2c0885185061662427c84f093a217a427c84f094212b44c5484f909e124c42848619fa242dc4c68861093e274a11cc08904714a0622984f90672154c93fcfb50a6127e64fc8c1ca4fb122407e90eea4f709140f4527997422dac0a68b1ca4ef08ac93ac285042949ce0cb8320a4e30c04937c2c70b8a349a936c4e31d7549ae2768d4ca4d30c4c933c2b11cf549960de925ca4c7116473a52618e6218822aed21d0ab9497e24c828ea32346444c7525d853a0d1a92dc0510461496622585db1dd51c462058710a4af05ec0d852559db6151468b801d0239494e00e802d023d38be05a8e2ea4a3189c794524f81d63c928d6c4170a2e11cc1c191ad096d493620e83e6a4970e549244ebd88263af27bac68108163dd2924ce430efd491e10490caa027040c8094dd189fe122a2cdcdd10b360bc27e0c04b1f81491607280a5809602926a5c5ef0422352c09d85cb09113e5e3808f96a48701fc2ba8234a48316e467a523f8482097e17f825e9a634164698872e9ff704dc1588ffaa47b183c202523b80a2375a795c1a51e553f661088fd8a4730aa486552378bae285a91ac4b518990c1618281f51c4d363e18082a91bae363c19f518b837e14c276dc02f003e04724ebcedb13ae12b425989d2a0a7024c032828720a521968c588649d97024c2118eca9dbb13ac76e49d79db6275c4ff5233886a33324ebcedb094e275a918c2fb0681431607f82db245a05ac0c682fb067a0d0430782171bae04748b781209f9f063489748678c2e0d02247cfcf10fe219c24788709f9f3f3c86288609f9f12947e7522f99e6143a916c5c30b960b7a8add15b0b01)))) (q (q (q (ReplayFast.packedGroup 6 0x4720d1c27325a901961a58360804b0d2c392402388f201940348057052e008c3b6811904ad008e034802300ae0a5c23c8065004a159c3fd84a503461c5c36e8ea10edd068e79185f90bb61fba032c05700c6018423381a300d2015c03282970ed901963fd80250046159c03184a500ca13c4359848b0342111a278d13f0bae17743d3406583463e72011c023004b01a402b82970eed008e034806300c2009400b80230ba6046423c815f0ff6019431b837916961efa032c05700c20f241e390f107ea38aa011c06900ae0194030801700460a5c0fd823082df0c04061c62703820d02034c0690042005c08e806908f205ba034c0690186015c1808627068e174c65d40c38d3e159c03480c3017e02c43fd85211e9a0ee408c8443038e382c278452180d220343fd869f0ace018421480631e9a1a2c33785210a3a148c27481a11eca3b140af914c8a431fec0318061096612943ea874109d2057c0d085208cdf1c1c38c86e30bf118de25784a50f7501a6034866f0dca18da39ac4e521c51b9602b81cf8c4e138c73e40698cde20348a1806107860f241ae868b039e01a42b387fb0eda12942fc87170dba11a2345c5d51e9e1a2a371c4a50fad1a7e032806104651a2e2ee85d90aea1e8a337c78b101a450c337806500c601843ce82db04660c1c2b3857510264a24401466f901a19bc8a1467198662f7c2a78c4e8cdf177433787170d3a0a8c15e81eb00ca0184115466f80c24a842fd463780ae008400b8627024a047c1808f148a3f172c92044f180c601848fa8e9107861d2c3a1874508521264687447d89de312a034c05700ca018414b806888f3015c031806108cf07040af444b85461b8a1c5cc6517d6153462e41cf86d61f2a0d6c4990dc905be0b7806304ae3d9c24541a382323db2034c1f50455015e8a18061162201a402b81a3078610d439f41a3962201a48a181a308fa1d0202bcb11034601a43a087b300c61fec02b84511eda3b147c5884f0e9a13a439d8f1b0e69015e1c58b1100d21d2c3fd874324be1c7437e84990bb61ecc39a81a900ae147a034c1cf22860194031844b00d206b459c8ee30ce106b60d6844b00d2119c03080632286057c0d087b308f21e6c34f87ee88f3018c0308e0b1dc2122c2ea8deb08f20f22233d14302321e043c24069889606b40d187d318ae01a2225c44b00c2018c8a1815f03421ecc0d681a300ca119c3c187df0ba622c43cc82db060e0bf46cd856709e1119e22581190f15112e0d685db00c2018c8a1815f0342019415d8f9d08960b6c31b866f08ce4492337c06316e62ddc2398b788c6f176c23880c3017e01846f5851107923a5423cc5671afe0a8c3cb44678f66068423380651622018423b847516522f6461a8deb1862036c345446780c639ac9718b6e88971ecc0328061060e11e20d6c1a307161f740d687ed0716068c3ee9143103622c433787a4835b0184031815f071604643c881a10f66315c3e441a39622450c1c587b300c601840d1874b035a18dc0af81a108ce113422587f50fda13e424544678652018435886dd08ce0d741e184350f9d18de1c581a316221d2c0e7c1cf0d6506b60328063060e0b6c3d2830b1035068e0d184631ec1068e0d187fb08c606b46a780699f3a0184031815f00d218dc24587388c6f18dc39cc7ab0fdd18de18384f90183487c7d5406983422c448a187b300ca018c03080c116de30645ea8b250c6e159c8bf83c916b237ac0348c1e8c6f366c73187a68183030405f832089e3018465d83c8835b0184031815f0342118c7ce87b300ca0b6c62b8f4f219e0c1c0d6878f1b761faa0d6c4931cc9068e5bf8b11034606b40d086b300c6019416d830722762ce439c884f0e8636343a641ad80c601940d182db060e12942898b7f0f6606b42788f4f0baa015c83c44f19cca1e120d1c4a50a26068c0d692ed1c72015e58887b300ca018c03081cf16ce2ea45d08b1b00ae369a0d6c4a500c6122c2748e6c834718dc25287b3162206840d681a30d661cec65087170e2a1b7465386a516221cec8a1838d0f66030405f806108ca16d43a683211f861cbc278830b1a162c94139864f183118de25286369c734bb483c4b7f8576118c7ce466f80ca018c59c866e91631ecc06080bf05920c2c19088b08ea31d445bb4b1180c601848fa814b162118de147863710151ace031909e88f30ca435886b30d3a1c6416084790bf522c603188b116de11dc60e438b9eb60e2a458c06500c622c21c5d1430aee1ecc06080bf0162019403180610642182c81687fb1ed2451c5bf914d039a06ac93c838b05962d9a5bfd02d017e02c40308e38916322c45bf4c5780ca394a5c0cc5717014bd62e5895d25e7091417b52f1848239e417a85c90562067c6c58e5ea5df114c65152ed8bb617743cd52eb843646e260ac5a30b5e3052609cc131916169c64a4fe585fe09625aac08f1fc903869758b5d01c22d52975c0d301aa301a974c9571899323e50a84ed143d2f165e2851b191d31f617f8260874b0e4c1d24c7598ea31fc1c78c8a92d731f464483991925256e4ad896b0922259a659c08f19664b9c90c508188320e22631c2ff05e1282e2f984891f16172c29349438cfa0d8a326c5db1285026e204842d0c9a026a293ca0b0a4d123e4eb848e98b3021c8404c5798b211ec23a8c5698b3) (ReplayFast.packedGroup 6 0x257a333c56702aa08bc10890cd026615bc6a588550cce201c0d28c5708a2441494c92ad0f1e0ddc662921916a9315e2b789b30bae464462b48b1a3f2494c455c13d1161199e2b488b70ade2284117c1550be6201c2b382111ede41847ec8e770a7644ac80680331ade01dc13e83c700aa08ba310c113006505562b48155145a15a40aa8a03116e17dc7cb81330cce22ac44184a119e218845084cf18ad222ac26e8cf121c6247a678c5691406220c25086270bb6201c78382a10626414417d816702d2225c1a0833f19e248b40e1904b1b8122ae4038567038201fc0af8137115632ae3928d2c91570c6414a8d1e8ccf176c2b489790cce220c25081a518ad199e2b489790bee3e5c0998667142213cc6a789e91156170c6ed48ab80fe201c2b38ffb1156083410487250aba39c2455c2331f720a2c18383271eaa3522453c30511f1199e2fb8f970ad2353c4f48e9519f118e614e833c86b30c4c91841559b9a0552172c4a10926218a0aac5f10ade04cc0aa88ab133225a450482110bae0d6443781a511c60b9418383290b3a436a172c2b10cce0b921acce3906b105562f88155042218e44534b55919a39e44d748a78ade257c2fb89b316aa0ac4655830705ca2334333c8971e8d18e61088567231e15bc4038d4f131e17444cf90410fdd15761b387ee82ab04cc0aa83590aba25fc423896d0942188627986388abb055409983590422176c2f8855d0942222443b84f30c420ac417288971e8e20d22aec28f0e3e1ad42ae83071bc915766558329117a069444443599ede08442f888070ace01fc7238f1904621a5c1ac829f21b2462a1acc5f10ab9055610885f1026638e471b8d4f06b2245c0aa896486b313742e88e950d1a03fc87c853b06b1055643188a713de06942508ca5212232ac38e82a1060e199c172812902a938e67b782110be2201c2b3807f046238e472387851f31157613d827d0ab9391e15a91229c73174422981110fe918861838fff0c4137962f891c89b9f382c67c4cab9a761c7c35a8cab18bb1694193413398ba37942b48a1b1c6e04ca6e6c313209d04ce2b48a1b042217c47b782b10ace0b8409980fd109a496c08e4133900e159c03f813304621a5c4794c5d8ad231741828e3711f131762b48c5d06261bbc82788f9048228da62ec56918ba37342fb8f970ad223e451b8cf905fe090474a903c98bb08442fb85670c52373c47d921318ba272271bcce703f20ac440385670be2084417080fd0fba428a70ac0fd05c1384e78991089bdb16a42ce8d5e9bcb15bc4d24ddb9aa233e26e6cdcd13d1373e29d90a29b9b413448f4dcb85fe3e323ebc2ab19fe07cc0fc86e50ba61f7c6e287d70a76044c0878da69b8b1f7c8394db3838649726d3c2ab05f633fc0fc8d091b1b03fc08f49ad87ba48822cfc59f188524c61f292288f8324c46ac88cd1f2e1f0417d8297130e26bc1208f2f054e14ec2c3829b03ee16341ee87910f4924c66ac89ad119a244449887170d3a24b415182bd03d636cc4d749ad936624c44668715194e26bc1208d8d1f6642c44d64d8d84820a9c2c491111f65356649689b31ab2257c6bdc5ab0b3a42326acc95f061632b42c4858b1a7326b44d782a7119918d665685a10c69347e0e0833c9a1f13e42434d0b89ca14da4cbc99509da13cc4cb4cdd89c633d2662ce87250132ce3138f149963189c27c905a926317ec6ca85dd126132862c6858f019505c60b884c4993f11443eb4c65a08e1a3262ec2ff1c31315e2d58da684ab02d412a4bf785260a640654beb816a33125dbc0db1c8d2dfe0c7814696df02dc06381c496b312f46e34b55936221542508998962310a43864a0b84163d224f1c22d23fa08c24d4c0a307fd1eae14e87aa8153039c0544017802e4bd24cdc0171f79257600b8b549163005c505481b802e32ca409c01725cd203600b895c8a4f005c2934357802e0d5a401c01725c91fee00b92ce8feb005c69c4697802e1a5a3f7c0171c6d1fb600b92c48fd7005c7d647e3802e3b2a3efc01720251f7600b8f868faf005c80e47d5802e35ea3e9c0171d611f3e00b8bf68f97005c6ac47c9802e471a3dfc01713c51eee00b91008f67005c88947ab802e372a3d3c01722611e9600b909c8f47005c5db479d802e1f8a3cdc0171fc11e6600b91188f2f005c8854791802e3852157c017055d1e3e00b909a8f17005c80a4785802e43423c1c017212d1e0600b90988eef005c792476f802e37123b6c0171bd91d3600b8ecc8e97005c75b4745802e3b0a3a1c0171d9d1d0600b8e4e8e7f005c6e6473b802e337239cc0171c251cde00b8dce8197005c0654725802e32c2019c01700651c6600b8c9e8e0f225c16f46e585563a72371c4471cbd1ace17f92f08d3f0da41b884788d17090483d92288cdf005c91383711e4118de31b82ed1c9518de1ef92230b0a14ec70045219cea171c27083df24460bb426b44f1802e257468f803288f3005c1bb8e4b02d24892233c5cd088f005c6ed4257821e073e00b90e0825b26a44cd4109831a071205fc017011a47b40198c9f01630da48a24069a48a018e08e8de50241018606c812c80af03f40a140238212050a00bd143002e3edc02b40219c5647d200bc05700d20a5c011873700c601848fa80230042005c12b8057023e02fc05881cf038d095e00b80210046)) (q (ReplayFast.packedGroup 6 0x448e2e98e850556204a6dbc30122960aa4667453d8a7a157c6db835aa1f317c416e4e378f9615921abc2a90be20b7418d82a90be238da16cc3010ba6057c7f88347067a0b0c16c83571c0648824cbc3010ba643e2451c8a316c626564cb899525a226aa87fc23324ea0cfa878c625060205bc08a843d21e2349c05e841d0b8617043cd90ff06b5446606b81b4a22b49dc19f4fed844e3fb259dc7491675444e20f8532a223281c50a84f31465442e08d80809b67189c6d949ff8e524974051487193fe12c424b887093ff21fc24f89fea0f70c0480f914506d2044c83d81ce9ea33d44596839716513d461cf8f50982b3024101c1d1216e080a609cc15182544062e4835aa1f331842f890f8a1bf437c614416f860232cc31390eb24de088c0b750ff87ea3a6a878ca391fb60d1a871c55b1241333e1638051199d438661c8be50a9a315277ac15d1de9437e59783951865436e6798fda9a1f17cc09d8d0ea1ab436429850cfa19e2592869c4b5093a21ba868c07f086a0f0a867c49312d1433675787dd0f7542f62548e54a16342c44a85069a0d224e2858c8fb0dca248415185dd041635fa854c4a50a4533166629298a14727bc2498a089eab036c035498b9eaa262a67bc2ff223a33dc3f7509f9a5e243284ec2ff19ef0adc11e82f719ee48626c0c4cf033236022d0c5a121bd23160d388c498570d2c615509b993608aa844c279042915662ac82f8a05f17dc9644fdd975e226644c902f1fba25c23cec0c90f391df6067877c84af0aac12b5061877e42223ebce850fad3dfe2ba906089ef103427b4e0981be38220d9c0df03651c4606b87109a4b11ac692455d8bce1572345c2ff0d153dd616992069b7f017c6df4e25805e3dfa630c2a923f1002e02d800a8f9302343e447a398c21e8a3cec0bd0f391df601f877c98570e6c7ba48d98076492a467c0dd23f523260bf8e2489ef05fc27b466f8bce19ba009c273002506ce0bf81b2915f232446747a598c21e9244cc899104606ac45748cb985630dc1c78c469193232446584af11b142661b292329f93027c7e45097803e02840299024a12b44541ad508d80a60dea64fc5ef08a243ba646cc8d1d2d21a625484b510d1276674282ab0226327a4cec9d9133a124c4c9507d855217c410882e10ba604f4864878493b3127425489d89e5720d47958890926b046449a4f4f9d0a3d3a83dc2ad0c41412e17e81ce8f370abc3cd501f8602172c22b8455039d32361b38620982b30546464fb1a1a643526dac53d06ca117c8b54d9d83ea23ea3cdc79b005a073a68fc07f0cb128de2f7927c84af0bf412b416f838205bc32ccff10336057a105c20b0ab71b9447d420b9242196480f855b0ace082c68f92b906d62722505ca0b0e31156e2ad8a369abf189c6ce455ba09604cc83d86590416407c403856705ca0f041e485ef1abe0d94024807d1cee00cc22e900f091213fc27c8501200a156c065820f0abe36d47d8507b8ace407c1058d2ca0e7412c82dc9eb09262812825ce5513d53f6622c84f9201d3d2631381c11345357e6e983c90bde3f649664659a03e40544e48e0b143a16a42ce86588417082c47d49cf86060a5c65946599462357c502436d834e148a09ac5ef100e159c8638e7706ca0db401981351005082e105901f086a40541b58567078e01fc32c420b8416273a6e7c0fd02bd082e825901f1392082c32cc36b09ce354474a845508ae493c812420b885e201c6a8811108aa1a5c40387ef04163d2432c8dcea0ab2224420830b108d282e11e8a0aa097407c80a8435139140760998938a02b17dc9094d8b832e362a809c36b0809403638c811d200f4a2c3f74fff9dfa202c4fd4fe19432393a7ecc35321dd39ae0b38e6a9f87059c26c4fbd82720afc2454cf1a0aa33c27dcc9ef095a2222736d1f71cd93ece2f78fad88a249f27cec19f09193e360cf819b09153e1e15582fd19ce396c9398d089cb70aac17e8ce71cb60bc27b6c0c5048e3da618b8fb29d633ac412c47c18bee1f0264fc5d1193d3d9e22880b10fdd3d8650b84eb14113d6e2eb861e9eab127425489d49e1717741518f0a9e9f174c1558ce703e607e408787dd1b893d366a389549e4b12d425488629e4703f48494f21818a425278dc0b7053d3c5687c811e90cb15a44324ecf88ba3b0a766c3130679273e2b489ce9d9707046598739868214cc39c85369a4b040c5074bc1816a03242214b9d9dae34942214b6396c62e740b68bc09d8b04dc18f82da92270af44894ec38be644a275bc825034a06a443e4eb1809a0972750c4eb144939f605b80c703950b96172918113a939c668b90fe8abb15747484e6d90f612944314e6b901a136a732c4dd0c31398e45f88db209a23ca727d07d141938e676482da9c6f015c1704de58b8e134a6edc0b32179373e2b3855e9adf45bc0194d1f86de01141e54cf1a1522782655c31d063e032a3b6c01f0ed9188608d862098af139c5aa846f06d21fba5aac4550fdd263e1588fb90e0e48324c5c9990926263a453c98b0926128443448559c46057a333c19f019508be1588313200e41420aac07f228206e40aa820d1ca505564038567195504ce0aa85f7045e3e5c0998dcf0ad2229c0904133845e04cc0aa85f71f2e04ec03f91410be6343c90f856911f20ac473c8a36845f15bc11786671b9a) (ReplayFast.packedGroup 6 0x2c5e04980af017a48441ff49638b8e3b0c22348b18c1e488477982d911611e6e1638021055248ec4dc84e71e4e044c47d8ef3088d1db63b682c796463a144b189b906020aac16381f30af21e6c6ad82328f37008418082ab058e01447cb8579166a1e6c0f98e9d052a0a7459d83d1162d2cee72d820f1e5a1e4258bc579162d2cd64008c4c964726e4742907a9373008477289b90eda15e44dc8305087a2c5e1d988cc8edb0c041548021042248e48318ccf0eda156a4e2cb7518360b2c5ee49b993723b9401049b992c610f42bc83b31311258e3eb802091630aa42e988b0921317bc3ee856491bf14dc29980f519f5228e25e8b428e932d2c3a48b35167520e629d8dc48edb14ec8ee45578486257226bc96311be12ac41c42d7805e0de2156c20f0602174c0f28edf1ed24862107c2ab06023fcc7b6921882df07a44cd8564804305bc08c83010042442c0578113041e00c415681ce841f05bc08c83010042442c059829d01d60d1c30780af203e36cc89d8113028641ec23780b7067a48ac09680ef0c423cc473482d719ce089c4c4896b041e10ac26b89c485af0c040b781190042442c14e80eb1b6644ec09685d305521db4964402199ce24240b781f30042458439a8870804326e4180816f121207cc45180210466156c08c85d3203e188416b85930556155c7204997873a30d216bc541005e0c042e982a90eda1f4c16b833d067e189c679885e9147024c1a8862080430a7410b81f31212265c4dc816f0232174c591914b1d0a1884017836900420aac2fa87d2804304642e98b1708da0ecc01088568b2708cc87f859324ea189c4514b2382de046410b905106262c7e44b82da937326e467349bd8a0e216c43c8c88937324240b7855b132e3a140f9862106a2407c2bc85d3058615447204997860224240b7846d1d3524be7a88f8090b710ac42d490999ce05bc0fa8e85203e41ec74b843d2299239e473890891df35ac4774823a59204b6411812c9147449419e487188da0da4779862090472eec438465789ce100a26bc9bd085626e20b7c16f19cd083e6458b8718f215bc23d8a0682df05bc18080470446086411381f50c66083c76391bd19ae194c05a80b701de0d1c1f5860f080a135c32b83010abe3ebc7228d8d05ed135e180816f0446083c8de83471d8e03bc0fa8633008e194c3078405044e335c1f580b7016a086426b86579f2e16645fc8c7f17de325226bc16f041e3b1c1808db3044646f41a38ddb0c1e089c66b83eb067a03bc2ad81f5008e194c319853b132e161c17684d70cae1f04451465792d631d42b7833593a228ca107c16f03ea18cc2ad820f11990b6604983dd0f35083e180822319663fb44ab8227041e3e5c16c843d06e631d216cc2271fda083c7cb8301044632cc4ab8079008e0b6463a837906a210043078ef485b3111405e84211f061e6a107c301044632cc7f6895700f2011c742879b041e10f41b99146841f3e0c65083170cad05be16c816f06020cd44118dd724a608d41078578904705bc0fc81f50ca614b4466475d97be05445b5452d8a5a437a19acce702de07e40fa8653066a2332329c379005e047a19acb3702de156c29d8997210e0fac19a873506e6437c4c4433583ea07e40b7908707d6156c29d830105b236dc2e990db087a0d1c8fa88231e2a047c2e1802f01fe0de472592210eba141c49742d999ce05bc19a83eb259205bc7428225042e0a742ad82d90666194c0dd8ca10abd194e0e3818d1f550b6611282170ab605bc19a82d9052a0a746db91f510ae194c39a8b170765194e8fa88570ca62c7a42bc7c110ad2c7e11283b2925f21e45b14653a5a607fc3ea8e4086af0d5c2a5854d18710d5e5ec854917c90cd61128cd685b3089410b816f1ee60d5c1f5929c841f1894843911482df339c0f981150ab60c0416c816f196608cc19a8957125e194c74281bd036e1e6c017820f0b26326c143913e841f32841078e4107c2032a497c30103e60cd478c929c866b18947b9908721fd05be16c81150ab60c0410b816f066a0704199895705863b2459187511d0a1e6c1e883b30f8224ba19ac16f042e0b640af82c3163e189c19a895716463aa47d54b23a1f24a7258fc30106820d6432c4b17888210842af416f83ea05bc4664b1381b636aa0b7c55b02de0c0408a82d91d0a1e6c1d983d1887a07fc7c142d983ea04542ad8301044a0f442bc82d91d9a06f40db8e850f3632847c1837322990b66180822519660f442bc81f503e604542ad843d25a60b6470681bd0f3632847c143d186020894659821b03ea04540a5855b0c4a43c4843913b1a7e499419f8e8501461e6c01783490a824804694914d06e647a47bc885f19be487c2038b0d1ea226548b5863b0d6e0f4461f4b0da2862c7c5a28b57162e2cfc5868b2316262d24069826718b12d5e1cd8c32968b30445a28b8718f22e6c644826716ae31628b5cb3116ae36aa8a6cb371199451e6218c33071e30a27c0cc331f022cba766cecd0ca526263e089889afb35f42c15143932a312a89fc5830b0a024c223513b860218941a34d6d80a60de265dccbb1bc12fce0688d6c97df153c4e34b1f963e2fbc1cd8bf2a263307c5bc82cb17c13fb67f68cd6a25719641a05129a4763634828401f805e007c08f5125816a03140e346538cb20cf20f7c65303dd))) (q (q (ReplayFast.packedGroup 6 0x47d42f485991f0620b47a889bc8c0b00bc0a2812d23ea215c05889bc87a3030467381f30c4200bc15583d122663cf405984db0cde234a1e8c0c119ce07cc0fc82ab062e27642e987190c4215042e685eb0af23e5c6ad81c9046605341e883b310ad17d606280b3053d136e0b58e92862f44346f482f286033adc42440c18e6a1b9447d80c1022a008403f83010ba63a1415586e504ae339c018802f0a820c5c18986ef20a2149c302824309b60f948f387450bea055c458860f07923b6427845f58dde090c18983590c72183c0658581084e13c226dd21f200a057a18bce850182095c2a08031022a008403f8fb709b60c5c89183e50bea15d46da83c91db239ac7f885870f4e390218bc0c10042136c6738e8504ae1b9408a807f0602232c32c8317062a06f43c883e10e8a234a26dce850182095c2a08031022a008403f87d70fbe23d41f288af11be0bb426d8e010b011d161b2874491970aac1798ea9243e057a457c2ab06023a1412b8fbd00621f5c6ad8ce705e20bcc12188cb044a0cf41a281bd115e2572465c021022a00c43ef802f00fe08cc46584851dee13c247ac0c1055600841808e8504ae3ef40178ce70dca04540b582f705e60a0442d836505b21d12477c5691459237e2a0853d0b0e35f41a88bc10785232e0108295044a1cdc69648b1867e085c16d40c181821cd667381f50e6a234a438c1891731204e21a88d28f3717242e291368ae3141c2b84605844a086c71c833c8b3f0f0411383c28797150489f8ce30b31030606083cb2251164e2e082048af715dc7b943cb81820f2c67382c30042174c42d836b1aa2170c2e38e130436429a29ec3dd0b0d117647d9103088d0f2e0608ce705860c041e58ccf0602318422e929087eb108c2c243cb99ce07d40108e0b11a50ab62568880841f3f4c26a40c187ea3a1467382c303e607e418085d30b260ab408f810301fe0f2c29e85f50182204c68b82f70afe136426d860f245e4592060c5930796339c16183f503f20ab408f80ff0a7a17d474281f303ea0c042e9820f05ee3c542bf85d30bea3c54180811f01fe0b0c17b857b01820c54302848f005e00843cd837b0f16167a3cdc0210602234c3a2d2210f1623bc1ff453d99ce07cc01083010c4a44ec2bb833f21fe33cc8b882f68797339c0fc82ad023e03fc74282c303ea008418083cb0c0a342407f81031c96374c29e4571866a312a29ec5751e1a14f41e043cb855a164c01085710aea339c0fc811f01fe00bc1fa8e8505860c042ad80c105ee181418a83cb0e8a0dec3c58e41215a32823a2c48f0aea3c3403e853d1942304a29ec07d194241821e5c571091e15d43bc83cb06f60fbc60943cb862a14f41ec878b0f2201f41e5453da49a0f02156c5931d0a339c16181f303ea00842e9901f0c420d9c29e8fb71d2217d42e68541055914f67428ce703e61884010857506ce407c0fc907b078e0f0403e8219178214f2060c0c10679164e1fa8e8519ce0b0c0f981f503f2008418087df0fae1e6c08f8ccf1b4e03fc17b8fab0c0a0a041838fb710e2159c2c9807d0e8a3e2c8d8848a90e323f447a80ff11a6392c43848af87c614d2438d0e50e2e1b74457887113dd22be80488f890e33bf450b479b99ce07e474281f30fbe008431083670f363a44307916519e633947da485b99ce07d4469479b804218841b38e28829b2ccc5d9814d16f5181618b8faa87eb339c74286050f0a03fc0f981f90c42089411180210ba60f1c1e4837b07ea0cbc7d5476d9c9e28647b046f38de62842302cce7044a088c0fc8021005e047c2afc367078d14f601787dd0abe14f484a842107ba110a163d13f11f508166be88fa808f165c2fd4021808e0b1c01083011b6644cc08c8cb304460874114829519fe3e447428f451ba214044f14047858e008423883010ba6011c1648dd724760aa42f98223043233bc19e913b24720b84040822723c204f40f980af016e073c3e9852720fa37bc79a85411f2e18141028c830b4e303a102c205071e26ba102cbed18da081463b460599222fd4642820518f5011e3728021058e339c113860503e6088c023830119de0d1c307876d0bde3e5c3cd885b023201e40ac82c7008e00842458cc710e20dcc8f48f4090e322bc63a485b8bde18cc8f0879b1f2e232c42d840110e247a242dc79b1f2e311c42d923513851e6e3e089b08edb0b1c67380471d0a00840f987df0eda0b1c67380471d0a00840f987df044633bc19e8de909111db60ac84888c0b17ac30242c78eda00842f982c70f3622c41808cb31dc23b3c63048b1860200846598dd70be60aa42e9813d199e114494c81dd0fa61cd48b0479b80421db42f982c70c4e1e6c1998d8e8f371db4163862700420c042e98e99228217cc1548dd70602333c10b82e08edb0b1c3b68e8519ce01441808627068e35a40108d1503e61f7c782857921fd1db674282c70f360ccc3b688b10e6a0dca458cce71d0a1e6c199822506020b1c31380211a2a1ce4272874913111e6e14a8301058e36cc3138021068235a40dd8dd101951db6313907b09c6237a163c0211dca0b1c182876d058e00842f982a92476375c4dc83010ba607cc3cd8e03116239c4630813b162e02340498f16962f17cc3ef8488916300842f982a90602174c91d8e031bae07cc458861911de2c5c4b1c9630a4d) (ReplayFast.packedGroup 6 0xaa42e9811f0be208442ad853b1e260b9470990c91d0a412a172c55b042217c42e9853b1e260aa48658e8519ce1e147b7898a823f23ec060801f0552174c7428ce703e607e408f896305c906ae8fa8834823f174c00f82a901823a1417e8ce703e607e42fb82570a82149c46982d91f06217c22e84210146336c1ff836512ad030647d80c119ce07cc43a410f8c2e043c2a280330b9a11ac88141158356215a087c3691e66195c3638e4c81830304087801f02660aa446382fd18c203fc17983071e55043e00f81330552174c08a8e8505fa339c12b81f3021e047c2f890410422413c2ad8f4f0fba206c00b83070aca16246ab86330e27176c504411f803e045467381f31d0a095c17e81330552174c08f884b0a82149c38985f90e2a329c31988d305b23e0c42f858908ba108430e80a319b63f8208fc115021e339c0f982fd1d0a203447d88d3023e0b6473a8f77113b109c42f488f8d8e0ff243fc569129d21d646983d185fa3a1408d83d10c41215e0d2888e909314ec82147458e8a21240d588b290973fcc123921885ef0bdc41392189093212c3a2889c90770dac6ee4247818a091c413483180a6012c919482f857e3aac749482d85e20c84413c2f1032e0bda409c5790e911f5e07a8e2d215e0a7a39ac30b146501ce03988268e5f4b7c0e285368e5b453c0a3818f0a651c162a1811e8de709dc14f46df8f2e336a36dc381093e30ca365c8f71fe11a9e8198402803f0bf400f411f823e111a348cc4d1766053c5bd466f81924082329c54b0a922f9a2cfc5cb2201136e2b98ff888bf00e45db445d816a02dc2cc43b78bc6187c353872c875346548c98fde803f1b7c42d8e85003e095c01782ab01820ea4272845d076e136c0a4845f09a615b42cf8f830ab5167e6fa899b05e115b603c81bf02bd0ede060801f05563a1412b802f0dbe0ea422e885b09ca00c408c86e5022a174c06280c7057e1a447358f871f06150484c8cdb1d76100c42f858908520d741a985510ca6019c1db8c511896265c46643b7876e23342b79110876f31341db899d14650ede46680c112b60edc25488e6876f167c397872d0d960edc23988d688bb0ce47de84da87531b7c42d8e85003e095c0188ce702321b94155811501820ea433780c50166031c15f8e6b1f0e3e0c329807f044e086422e90850b3111762c4854112ae11742e185d506b60d7422286db1ab21db44b5445d92ae0aac2e985cd0ac2112462583350b2e23c44ab899510ea27442b6845c8cdf00bc15584db09c2117c269850f0192109c7c18f868c6717e438b86dd1ffe238222ec5f91aaa1c5c5a3887487531b7c42d8e85003e095c01780310dca0aac08a80c10fbe0ea41b28fbd06b6136c270845c87533a1400f811504ae00bc15586df10b6046437280c1075217042f58eef06ba1bcc319807902b23ef42458e9309b613a47558f2d0f661cd48588fdf216219bc23486dd0e0a289c588851c8e6b090c29e46f38182007c08a86e51d0a095c42d83a900621f7c36f802f05563ef426d84e109a612040af8f371bd61c322b6cfe30ada1bca36dc73508d21b6c6538a330c3e18744a3896f09da1cbc4a6473593ca19bc4ef84ed13e51b7e42d8e85003e095c01786e50556045406082d907b63e1c06284da87533a1401887df0556174c7998db10906488415f8e931d5618621d2c3a507521b7c638839718d50e9663a83a518de0e6463446df87460e4463d466f93ca22a44b389f324e224ea329c8cb032219622cfc935126e13cc49e43cba57e307a18bd1c304b10b0e11a90890461047e04880bb0795007e060801f0586047c1558ce703f2363433782f3057e06441558e9d0e6907d64778a32823f0b0c00f8ce703f20c5c08f82ab1b1a0bcc0fa8577205a0c1c329883a823f156c36f8317003e339c0fc80c105860aac33782bf0aee40b4063811f01823dac66585c10c1e217c82383cd039222642cf8bb08dbf0c5c67381f9058617a46ce85d30a763c52329c82f10661b7c418431799ce07e416180c1055619bc18b82bf0916123c3294745834e06944ba465383923f72161c01f19ce07cc0fc82c31d0a194a39ac8130a61194e38c8c8c8c73171c8e687188b3f22647f08a09142e3b7451042c399ce07e40f9801f01820b0c0898e850c421c6405883671d22136c05980c70886167a0a2c0b111a501ce43f81a91095007e0a2801f22663cf403980ef0c7238440fa8653199a234a31cc01f226601cc057863919cd19be1558d8d1d25007e0a280c10556339c0fc801f0c4649b408f80ff1d260bcc05980c7057e064429892110a65007e155831719ce07e4060866f023e007c6b680ff1d260bcc15f8191091647d41f590df10ad19be67381f91d0a18e60f987190c4202c442d44f189ca3aea0a2ce850dca051447d43e581923c6a0a2c6e519ce07e446982ab028a047c08180ff1c9600bc66781f30182072427890851d260bcc6ad80b3057e4b4c2fa869107ca3b1c43091f5161918162f5927c89e3030467381f9028a194c1558ccf023e03fc0e48e9301664b4c76391f5166e215a1f2cf8d0fd90f461b489ad1c31051667381f303f218842a0802f0e3203042e983d1055617340a291330166376c26d84df09e1051601785410e32051426f83e51f8613c48d7850e828b00bc0a281c909b6031406392d30c0a)) (q (ReplayFast.packedGroup 6 0x414450c8167218928663d5921907c628624f2c5c313c90fae3078ee6841b0c4c19e8e3902420cf45a581bb07d60c0c106833d16ae174465d83c896af086c7f58cf30e810fae19e83eb1697063482843eb867a0d1410489bd046a08346798741038e03cc809857b04360d620ddc31303750d6646f89ca83772d2c3138359169606ec1f585f104224a1c87b814287d733bc5a581bb1a7e2d5c96485791f2e0fac56984e31c552d5e3138e5916ae0b6c1158143005a006c0fd4b57841215e44de823496ab2f6420b8be0969734fc0968dcd25911fa60998cac83ab01740ea426d900e1fa43ed88110dc2205a11cc5db206907560ea826d04712d262768d351df92d1e84584991b2d2d1674a855d08a600740f2c1dd03c92d0e270901a967f3a246998efc84b71a5c12d4a278be6289a59dc42110bd0fb621a84e523ae0fb496f89e70a212cd627181ce964713bc28ec51d1d3e3e2258fc4a31fad1c1e158870705e52c464d984ed134124c62c58a308c73150449886388adb17c42b64b0d9dd218448e946a78d4e10f2391d05f0be61c8a513c2b5224d276615989d887c30a5c47e435b87c20d9c1ad4a19913a39a24f9c897041d279e05b83d908623d024f2c5c70b96384a34fc4531cea376c663869e93870ad407e89c293c7006c8b785cb2211216e215885a93bf0ac472e486788ba387a09bc1370372057a18bc60f10cd07960f2831693b307c4890488f89ce223c32b49d18aea3c624e1c21120c526f602881fa8adb418c07e910889ff04ec2b689910372394c10680cb09fe40424dcc2b3248d26b621b83c28fa70ac43e9459fa34e0192233c01900560de488143dd8e321744019846706d20f742cf49a981224aaa4cec02d05660824884499ba56e35424cbc719200d264e00f836b1aa248cc86892b492eb14ec4ba49898a7615d44bacca1208525be8a48c2092d707ec0ec8df2913b22742c0496796660f6c5b042ad855a279a438c1d9045506160c2887116c906160c0818516f1258e79e840292b73e0c2c182450065255e3138eca929b316c2a78be8928f139c5aa9006927b0bfc120893b0b1e14f415c869692770bfc1208f2f247e14f404680a10f061e9433787c891af07ac46b4937a47e235c05087828d3f114c34f8d1087ff091417b43ed886a13941b591d71d2e14dc1f6872907fd0a6e2728f0919ea16fc2dd829a926b0c0c3138cb51d2d23d603f829706060964921909a8d433df43508f1c8a430f7c914868b0b8e148214dc2411cba4b7414d87908b1f0904153858f105923c60288df70239157e2e884510abe04442f781dd022e00ca473c3cd1e39237e00f8915139a23c409988b312c2229446f89c10562239c46948f19166258445288df138224cc83589cc91bf007c48a89cd11662584478893311be2722478cd7b1f410b2e15b82ca91df3e844a448e783520bfc2eb8d951b36319c38b8307051619b47a3826102c240e246fc2b111a648fc8e28e791cba3cbc3e4801b032e05ac8b992dd09f60f8c6f248d79cba350c79747bb8a761eea465c8cb123921fe099887e919734bc4a448b391a60a5c79789c89163234c1818297209122be00f8914894312846a345658382189c03f8564915301fc077844090eb45bc237910f02390b2e2a1927a801f0b2c007453d8a8214f2058c455016102fe02580be90d30614860463786463ada034c04b00d1148631b852090b717847ae427189d22efa007c271001d1f2607387c890af137c63245b1895216c21f3d22925ba0f9a425c5d119b9206e15f850e8c370c1c2c48dca81ef186c1c1407b887601ec07b409b81aa026a406d1130a6d1a862c486a08fbf3b8c95447d3841249ea172c5f305c91e16271862705f60c4c828834303764bbc8b790188e470ac417d83130dde344c17246e588a245bc761811c8d8f0ee429745b18b6240042fc4681877a373c8f546338c4e14cc19e819f0a21159689586cb0c2e14ca24dc3df24510f6e8df8e1a852309a4192829087a3185c130437d87be3ddc42f845d08423d02156c4a505590c164348993095a216217ec6271cc90b6626e84d4858b126c84142af816642e212bc14306fa47d20f9cdb103e5091e3c5840483f323f447984a511b507ce0ee8e32839f1c9429b4113a08a27b2087ca1f117606a44be40c1886a493200fc01f210a030200fc10f1d0a339c0f981f90fbe007c8ba80c1021e17ac1558ce7022618cc16241138182043c68a885b09ce181c7058451022618440588ef3039d043e060801f0bda339c0fc81f305563a7417e8e8510b6174c363810f1a12091c42580ff09c20abc40683db0fa61a04269410f821e030400f85ed19ce07e41558e9d05fa3a1442d85d3060a095c16c85411f061c8c42f845d084226a2182c10f0182007c67382fd0ac9043e00f8ce703e60aac74e885b07a203042f682a9060a216c08981192212082408786331c4d0abe2e981f303f220342a282af0b991b1e00f90eb01811a066ed9117135118e612082f68183007c18280c111f918ce10d860885c302bc04042c5803e0aa467382e1058a333a2b2c5ed0552333c170821b23a9156e4f684a7143d030637280c08a4f47d442e436580721a02087c5d30236044c08742e5963e0bca0a2d2bb0195030647d8ce703f207cc0608e850c720514310411f877a11ba060c0c1003e) (ReplayFast.packedGroup 6 0x1b4c32480cd05da265404e426b8d522f742068845019a485c006c037108a18fc46a400397b22f843548bdd01ce2f4c001870d01c62c743548bdd17c22114135800d17ad09ae206803b1be100365ed834f01ca2e840bf80e717a6017c3548bdd081a2114066800d17a24b046c2838308e62f7a006c04f17b6038c58e86a917ba0034128824f03f5094658e8365178d00363548bdd0c761afc0068db880071aa45ee840d108a03346d786a917ba103442280cd000610b2006c54708b9000e0728ba101c62c7402f86a917ba103442280cd0daa1b446c282511192000c6d2800d029649e45c7838308e2225a128c0e717a6038c58e86a917ba02dc135826517ca2f442be88b307d23efc1a482510e16151c2cd48b381c62c743548bdd07e622ca4cac16d171d23569048bde91673fdc5eb48b1908a1aa45ee80cd0859000e02c86d50da218fc464800300d5222e58e80370d522f742068df1108b1aa45ee8bdf072e2f62386c5a717c91bbe3498bda8d5303bc58e86a90dde2f7a380c2ed171d1bbe1cf8bd88d531aa40778b1d01d23bb45a8469382da2e3c07f86928d573f145c746a981de2c740798ba10ccf054c5ef46639bce49e231bc01f122d16860ce9116860318dc180457f876237c2171c78f05c5134610f81ec899305f436644a79f5242ec2c243cb88ba32f475841a7834e129a1bec3ef177237e48878f30867716441438c9b1af90c461e58b80848711cc121430f8b4232a2172c4ef1bda2d1a121c3910f7a1b1435d84b8845f133c7c74207883e199a0f0c20703c220b20d1c01f1249051600e9162825b12ec28340c38f560512054c2b105f60c4c8ec801f025a02a4061811f0be60ce411740a9803e1bbc12291ab062602a419e8345034626f445941a3825a0ac48ec8dcd0dde090c8d581a30b021704187822f0e7e1c340728f408347083422e8f40815346ac69f88fd05ca0a7409682fb056247646e686ef048646ac828831302660c4415f8ea30e6e0cec2648f41015222cc10b8223044a2f8c1d98b3318aa30dc0d18b60867740147408506862304cc828831318a2089410f88df05b60cec80242e5825a0bec1588dcd0dde090c82883131a7e13a41888217044a0b9416d90b5243a39ec80284d31cd2183c2c08341041a0df40998d2d25d10c4627491ab20a20c4c188818d1af2052c1be813311be0cec802816b05b6006c10f821d1e6e259a19dc12d1b9a0cea1bec2b1062641446bc8e7b09d204b46e691ab1a7e0cd446a833b89c20c3c24d431189d20a7409682fb1b9a1bbc12191ab06260d04307830f0b0208347a088b2861f171c2e084d3045d04b66e686ef235641441898d3f064615fc3bc888b0c1e189c7c284d1025a0cec1878311025a0ac48ec9051062622c2188c2c9043e087447e813311be31546108bb316660df40c5831101ae4014355814d0cc62dea187c2c9183e314c5e78bb102fa09d418786a90c7e1a1c1ba8be1043e08746288b310e0200e486e412d89a2414415891d9003e1bbc1218313067a04b4740811f037a25741ec88b289a3414415891d9003e1bbc1218313132a0cf40968e81023e06f4422895c825b222c313860f0c1a1bbc2bf82b1048641448028f0109a20f8c09681bd12b9265615891d920a20c4c10b88b185ca0b6c762900507c61eaa445c31305f60d04828833f056247640c687ab108b0f8c90f42e586260bec15882e5211d20fe0e083eb1abd20960cf874a8dff113c27986fe859b178c16690fb1a6d129e2538b3e90470c1c4ef47cf88e611ec5c542e180320b823cdc78305f1042e2e681dd02161f3a026c0e500991c3e2a784190e1d1e1602f808b0822361a391c26706e91c1e07e8db10fe918de0a588250c6e069c4b9469f912223cc0d488c68d1b2cac59884bd162907ee0ec801f03f5126e270849b06f917c673c85c9245115ee17f8a3904c115c638b87150de2329c35045458cb61afc23d841723ca2c2a1eec9cd12660c2c4b0432f910220fc185884485ef145c43642d7a23e3d1a12bc01b05ad08c642c888b070221ca096c18f13e501860309085025a15c44e1868c80c3208c03081210bda349c30789e304333b6c08e878f1c2906ee27388d2830b2654391406180c2084441191d50422208c2f685cf0412087c10d812118fa012c38c811d1e5e06ea030c211104647540908061023e234c1048719006a114c2838457042215e42f682210592139c1b8804b1a4e18442028707207a4b4c353825705aa0bb4066887916622de46b98b9880c3234c10885790bda41c410d821f0442082408f81c91db6151434f82190afe018432b804b111d018628382c906e20f7407c80fd01fe47d40c288791662302c5e7806116f1086615885ed05ee1844693420d884216620ddc2b51a35047e090820d0c4e06ec2e884e3043227948b7811d005a03f416d831906362cd4199832f023e08c4116432f845608c642589bc843306ec1188077044208644cd88b0846308340dd8785043e0f1c1b7811d01fe4142106c1210ba206ec106807d0af608c42f8821d109a0cbc16d45f1841a0c4c19e8fcf20a108c6273823104460d62118cd0507d508360dd820d0be208444e88575133a0a5c11881fb00361e6c884420d841a0482391cb3117622f846298c3501ae004a106c20d20a20c4c17d8707112e170414b87230626))))) (q (q (q (ReplayFast.packedGroup 6 0x1af4001409b96a2225c5ef40998b462f92027c40f081a2f943cc8be0804702643338b1d0296011407e800d803e0472003c01f0241000e3229106800302bc05980030b8a00340038b5101c600040a586630552012c10c4001800e2d440718b1d00b2039c5e9800117c200345d0817f0d522f7428c840d000621140668dad052218ec3208bd50cf20bac0da8b8f051a3692003c00117c200345d086a917ba14642068845019a10b43698649013a00345d08007016605b43854017a37e441a006c0b3016a02dc3a08b5101d62c7401b8845019a3d8c88340078976001c0068b8f002e2d440b68ba101d603c401180510455008e001800d020200043aa807a802f0004001800d0eaa040415591ec801b1aa45ee800117c2103400180b305d62f5417782b103162f440068b5101c6039c0728b1d17a62e840568519064a19e488c814b0cc5003600182eb17aa0bbc5e8800117c2062c3548bdd081a033400b8bd301e203b45d08b1d00b20034850401780060bbc5e8808905d62f54137800117c2062c3548bdd019a005c58e80eb174214640118325036a052c0228d00802f1aa45ee800117c2103442280372405001e3548bdd00022f8413580171742001c5a8800106ca2f8200bc6a917ba00045f0840d00060334059851902fe013c5ea801716d6026c27a86ad0cf606c40a78bde8137000489e404f80022f843548bdd004606cc1928bd301da2c7419b8bde804700045f086a917ba14642068845019a481433d40078d522f740008be1081a000c06680b301c6039c0728b1d17a62e8402c8519000e005c5ea833d064a09a40d98675243614c43d84017820e05fc7ba82d308e2050427a814b0d5a19ec0d840078d522f740008be101ca2e8428c80e3019a2dac93c92570cee18fc027400197be042c58e80e316a203b45e98003002e03dc5d08349108a1aa45ee80cd0166146c011816d0d262e3c5ed840901360bbc0008007046e2f42011c0230006005c07b8ba106921aa45ee88b50cf61b647048bd8869305f40bd8bd51eea2daa011c0f71742005c00185c90b8a02cc54b814b029e008c5b5410b81ee2e843548bdd02162dac5ef8bd904a311dc388410b8006005c05981070562052207bc0b7016a02cc3a08b5101d62c744228eed016603ac58e8017000617242e28a970296008c3ae4071a43e12ec26783d317b5005e038801717b102665ef814f16d5005e00b8bd701c62d4401f86a917ba11c48b386c10d9e19242be407188e2005c5eb86a917ba2c745ec803b1855005e3548bdd0012005a027cb1d108a36b200bcbdf002e000c0388b1d009e054c3ae8ba105a635a2038c0030b8a172c24480030b8a172c169810702b243ba027c01708e2000c42286a917ba2c740278ba10a3601c45b5810717b2014c7a586bb096e118c03dc01f024901c60278ba1108a01c467486411b5901c623880710005013e2388003108a02dc05980b50e822d4488d863b0cb6013c5b580718d0a0bac5c7404f80060b4c0838e21037a43a200bc471000617242e285cb108a1aa45ee80b7016a02bc54b8bd5002e2d440278ba101d61d3458e8bd304d201c40c18187171e2dac5ec807b223618ec35f877f17b6042c128407b82960ac48864071963a00dc0428845019a1f12027cbd50342013c58e80ed00920cf45ef804f163a03b45e9832504d205f400b8b51010a11c400188450d522f7405980af0a3601c40a5814f16d6379c5ec878f00be0d2407b4071810a2fcc3d787a900f61cf2027c17d002e2d440428003108a1aa45ee80cd00b200dc5ef851b02a6482431d86410d9a19e4137817905de2e3a00bc6a917ba038c07380e5163a2f4c5d0832502fa01c45ef40038d522f74001800988162f62001c09916a22f7c0048b1d01ca2e843548bdd0a36211406680031b5e4822001c01708e20fa45eb809916a203945d08009163a000c3548bdd015e2a5c01c8bc717b21c445b5848108fe1c1a00bc09916a21aa45ee80e717a61c3404c8b5117be002458e80e51742054c4228dad0d522f7404c8b5107d22f5c0278bdf00122c740728ba102a6146c0738bd30006033454b86410cf216bc5f18017241e2f5200bc0b7015e43649158def22da137429b85510c22133400b43e997be002458e809916a203945d0815307d2000a04ccbdf0d522f7404c8bd70fea225e7378bd88feb002458e88451dd902660048b1d108a3bb405780b7000602d404c8ba10e9a002458e86a917ba02cc54b814b0eba015c07e848108fe36c43fa825117b102660048b1d006e2f7c00188450d522f7428d92090c7a191432486d9108a1aa45ee80cd01660264377c42d08121bba004cbd90d522f7420580eb17422f7c00188450166382436a86d31b0a1b3c324857d00120e0c238847716d6056402b457d81c62d440758ba1019a02cc04c857d111705b425d870ba4322e3a2cdc5af17c509465e98bc704a2368c639457d819a02cc04c83cf0ddd0fa60728ba101ce2f4c0718b1d0d522f745ec840b00be211406680b7016a00ec71f806b0a8e18ec31f86b70b4e2f94700859517aa05f485091ff17a215f45ed40038d522f745f0800304d714545ef400397c22f640018b5104d62e841b2c0eb111509ae042805f0d522f742068845019a09ac4648dc284d71aa45ee840d04d62c740768bd304d209945ea8bd11162) (q (ReplayFast.packedGroup 6 0x51c5d0421999de3b2458e8b6b075611d44cc414781362f5c011851704862f62056c02307ee0fbc5a8810b17b5026e04d8053008601ea04dc04304ad026600f91ea80872f645ef804317ba000404c81470a3614545d08be10326055c0e34099815a026c228847117be010c5ee8397013200045b5848b091213a42f981cd163a33bc02280811742046428d8415121e26ac495830d05460b320e6c0231e9609446748ba103671a1490f8b8e815b026c2388bdf00862f741cb840b0132008c00085e7015a2dac24585050a06032c1318415174233bc58e80db0c9e3b540c38b8f17aa0c547e640ad9d22014c2f3809b17be010c5ee8001028e146c28a8ba117c2064c0ab8d690a06073405680cb06320b8a0a3c09b08e22f7c0218bdd072e0264231802310a612dc0ac86bb1e962c7204dcbdf00862f741cb809900022664239847702822f845b581171d9206745d0851b0a0e3a4426f850f0846109c4d3915b0a423d0204ccbdf0086051c04d8bd9078602640a1c4771bf6050204ccbd901362f5c1c68bdf00862f74231802322ce0f0c36286bb096e146c28a8ba117c2057404c409b828e050c1c68bdf00862f74231800106d60d9c1de8b1d17b2026c0528b508137008c88d86450db2026c23b8b6b1d9206c67048ba08137008c88d86410d7618ec32d810b096e2f6c28d851517422f84764822f01362daa0a3c04302862f647058471071a2f7c5ee8463004600040528b51028e2f5c1b383bd163a3d2c0858ce90d762f6c25b851b0a2a2e845f08193045e071c5c781570d0a2daa0a3d167007e167a0a1cbe3008616a45ee414188e611dc5f08f2316d502660c9912e80b715a4443404380b610f404c8bd702822f6c1a6805b08c6008c000838d17be010c08c80a516a200fc1b086b90d7a1afc322911b163a21345ec92c316d5010e04c814117b6050c748804282870e345eb834d08c611c471483f916a200fc1b086b90d7e1dfc5ec414180b6030600080c08087008c28380428133016c000809901831074221409981320eec58e838d00b600045ec8bdf08c62f6c0608be1083e110a060c34f004611cc8d6810b174249145a84099887a016e5ec8bdf08c6008c04c8ba101822f5c8a28e9107220d2c22891ad00b62f84217850902ee06640ce8b8f16d603ec23b812f0cba19f41af40c181322e845ef846300460fdc1f78b5117b60d3c0608127163a0e7c08591ad08e216845f0412782b232e2085c39f013903061f78bdb08220fdc5908b5101322e8402f8bdf08c600045b5847701820e745f18101073e341c58e410197422dac0bd80d10046057c1138229178e2f4c01e8c730c96191c341865f119e09943428bd50e022f42060c477069e008c8d6877f1b8e2f8436284bb083e1434674819901371a145c7409997be008c04c83f706d611ac1f78b5117b6026c6778157163a2dac1cf8477013b372488d409b97be008c0008cb9163a0e7c0e3818d0326063c42c875517c21214435409997be008c5eb91451d22114466c921f1d922f845c78b6b08ea33ac3de405b97b20e444cc847708e62dac5f0819d2185013e31e867d00c9010e43c8be0804700040a580231742013c5ee805b163a2f7c3ae818f1d9235a42f980430132073469f880108a21e747ed409980462e8402d8b1d0eba3b2402180010296063c07e81c500424a9a021c0231742016c58e875d1ad2013c5ee8001013210cc04d8043011e32aa021c09d17a6008c5d0805b163a1d740c7804f17ba0264219800101361d2c5e882650a522f842898ec908e235a40218b51019e01640a58a97171e049c4348bdb1c4a030204dc04f17ba008c5d0809b013103de0c781c6813b008c5d0805b163a1d740c7814b00020264718804f17ba008c5d0809b8a52016c58e875d1d923c7c6b4409980462e8402d8b1d0eba063c0a58001038d016e0278bdd029632e40118ba100b614ac022801f00c5016e0278bdd029632e40118ba123c2011400f805b00c7048408e810308dd016e00f860f0c2e0724679812113362e72021c04f17ba008c5d0814b0002010c58e805b038e1d7492284350131016e0218b1d00b2013c5ee8e4917ae008c5d0814b02ee06340c98191171e2f845ea808704a649145e983f101b209a45ed834d0826194475e404382963cf40218e3b003e018a027c04f00462e840a5805b1e7a007c0344099809638740108cfc80b7013c0118ba10e52012c9228b1d0132052c000805b031e38746688935038d026602780231742000454b814b248a1ca41fd87e5031e1d72027c0f7009e016e3ae8b1c809f008c5d0804f03262f840c68b8f018e03dc5b5809b17ae052c000804901022f7c00f838d08ea2f64090836b0eaa3ce45ac8bda809f03dc5b5809d01362f5c5a880231742052c000810117be1d7458e8d0719de2f8c1c6804f17aa09ec1998320809f2f6423b8807009e016c06a8085030e02645f0879917ca0d5c9058d85210102665ec80d50a2a02648af8cbf17b504060a5800100462e8471882da81ef03dc0a580231742063c0a18027028e000400f811f038903de0118ba1031e052c6f38a2700462e840c7809d01362f5c0a5800100a6071408e83330552274a056c05306a60d544278cfc813b2f4c04d8bd70296000404e8d070b35027604d8bd7003e008c5d08b1d0456015467e875c8007) (ReplayFast.packedGroup 6 0x2d542948ba100ce132c5c74067a53605e2004c04317ba2f7c0088bd7072200140118f91163a446c31d86bf0f7a2f84294819d17421a4c004400b97be00445eb8391000a144c01184771c0e1b1467486bb0d0a12e45c788df01fe002a021cbdf00222f5c1c880050a26102c06a8067085a2c7436a8f911b0a1e4c5b5401197be0014289802300022f6402f801117ba39245a8808500f62f6c208809b00862c7488d80cf021618ec320847108e611dc0a0867917c22dac20f8529033a2e843658179171e023c0658cab04c613245ea404381362f6403d8bdb082200445ee8e4916a22f7c002851300460eec0938cef16d62e8423b80d1008626640b6833909161404385409b97b201ec5ed841100222f747248b51010a017c5ef838d073e0e7458e8be3024e32e46778b6b08ee040203dc01117ba2f645ef800100f62c741cf800100222f7403d8b1d06a20fbc7248b5117b2014c011911b0c8219e435d809b08c60dea04dcbdf000a144c0119157096e2dac238847301fa3b245f08fc501ed01ee1dd8bb880232f645ef80230002102c1cb807b015a1b54368863f01362f6c0608b5122362c747c8800702ba2dac5d0847702f60042060c3f3014902b65ec8bdf072e102c0028513018202b458e40f7971e05e45d040c197b201ec5ef800702ba06c2056c0db0859026e5ef8397000a144c0118d850c7e1dfc238847702862dac58e8ec922362e840c48b5080f72f645ef8397013602b458e80db00f6036c5ef839708161b0c00240ad88c62f645ef8397081610a400285130046050c4cc84b7077a0dac3738be30d7e16bc3bf838917a62f6c1ab886f22be4af40ae84fc813711ac2318bd917be0e5c2058429000a144c0118471096e1b9c37486bf0daa1dfc5ed927f09f2108c79d8b5101aa10b203dc1b30da9019e0028513004603da021c17b24ae11dc0088674801300fc01183ab0e35001600280090002010c1f880a48087026c0218067163a01fc003406796a2019c04d400b803e3e62002c00500162d42038c0fd003e47b2002c043000a3e4404d8b1d00cf0e340118eec8017012c021800501fa01ea002cbdb00162f5c004809b071a008c5b58005077e2f7c5ec8b1d08ee00ec3bf86c50d9233a432286852412371c5c78219174100165ed800b17ae026c1c68bdf000a012c0228b5122d22c72002cb6b045e2dac5ed80670046026c1c68bd90efe1b146748685171e010c6c6815d174205ec097800501360e343bf86c10cfa002c5eb834d06c5019e00583c70135002e004809b071a008c1dd8bdf163a2f640338b6b08ee002c5ed809d1c922d42005cb1d17b22f7c5b58477015a0302004c04317ba2f7c0058bd700a6002428d8ba119a22dac5ee8bdf00e22f840058bd701360e340118bd908ee04c41de8b1d039a3d2c25d8ce90d0a2e3c2678dc717b504c65ef809b17ba002428d8ba100e22f840c98001079205740e3400980162f5c5ee8043026208dc5b5800902ad08de0298cd082af2f7c0ab822f88ee2f620abc13100e22f840008a9717b2055c0c3818117aa2e3c7e68eab0661055e5ef8bdd01360e340118ced002218ec37384b902ae3d5458e41578262002c5eb8bdf0136010c01183bd02ba2f8c436801f0266349451b88648263026c117813080231afc32d8383002204ba098cbdd1742037c0388be100162f5c029809b071a008c58e818916a204c488d815702be19140ce86d90ddd062606f8023000202941f98bdb081237fa0abc0df004600dc669407197ba10345ef851509d2002c5eb80530136010c0118071174233445b584750312055c58e815d091621b20abc38d0046055a0c4c4750312008c32d86f925ae13d45c782198976487a0abc0db0c7636aa038c09b008601c400381a11e2104c602180231b1a2654410407180162f5c033c04301fa0262005cbdf17ba026c1c680430046019c5f08515081a01c45d0800b16d63e4458e80f78e4238f2005c17f01be103428a802308ea03dc27b84f50976002c5c7866525ad002e01180ff02d610b40cb86d500162f5432f830d026103de06f86eb0dae10b2038cbdd00ce2f842068bdf0a2a008c000807116d611d407b8189171e487c0c684bb038e13d40ae86fb163a18fc71e40f780ce2f845ef8bdd00e22dac23a8023028e2f62038c00102ae03da033c0671742064c038815d225d01c6000804301360d740338ba1046e2dac0c98bdd00462c7471e81c70c76196c35b8071171e1a14238821880cf0d7404d804300ce2dac11bcf910785019e04d8067163a08be03f8043000d019e09481a10086019c0af800683672c740118de2828f33ac8b3409b80862f7c1d48bdf01362f5c0218001028e06cc4308cc717ba0e8c4cc821902862f6210cc5070976008c58e8e3d0c761adc1e98bdb084643d447b850e8367051c2fb8bdf01362f5c011800108e23ba43128cc717ba0e8c0d98b1d1c7a190435d84b90a362e840c981ca83672f7c04d8bd7028e00046638bdd074633bc5d0851b1349051e2fb800117c2051c77485eb0c1e184431281b3163a01140408159091506ce2388be117be026c5eb802300022a5c01d83ab04322e840d9851517ba1a9c9698d828367008c5ef8be108e2026c5eb803b075608645d088530972055c3738b6b090e196c0d942198a2e1bb490441478bee2f7c04d8bd70432))) (q (q (ReplayFast.packedGroup 6 0x8c415d85cf23d611b416c83310cb10b6631282fb067d070e7db83190c4a3ba40e182d9039a0b6c50086db11010b6e69f86251dd20d240e182d9039a0c6421582db10e612c46218cb925a6452c6f091f485b70e0424b8c32830b189477490871a4e170c6658d3f0d9619647f8815f062e0cf406392d31d5232f426a821f125e061216cc349057608c48f5846d203623fa118c2db221d070e3128ccb038608a411882fb196508c615d91e1024233bc89a41c3866e1894774908706920d3415d8d270b86332c69f831500a6452c08e80ff186608c48fa8b77172e070c0958999125e14a490a82d9189630f425e89fa862b18947748d3f062a0704365433786920aec3128ee91a7e0d3c18a81c1066e1b2c12b804902490d3e3128d270b860aec77490f309c621d48c3888911d2127c468434d9a7e25521a4cfb7069214b40e643498c4a332c1148625068f33bc17d8346851b18946658229051a20fc18a841f11510c668438a2d0c4a3ba48438ccb063215dc50d88f91406073472c8307092e216a18cc319066f138c2e792508633421c3128d27066e271c18c90870c4a349c7748d3f230e240447288c3051a112c41b4337936e461c46e428d862a18947748d3f03821b2c69385c1210e332c8c384e509360a3411486328633007c843891e862b07043128ccb1dd234fc299861707d608a4895430f8e920732175ca05093a0c3c82d89af05d62722187ca0509322872175c99301ed0b8e8c289ec80b7016c4414115822a207441581a91065045608a88c511190a6e24b829a85b700b40138c5704ad0b4e0db907e80c317dc44d8060859b04cc2fd42ab8c1e181a14dc42b164500fe00d803e852311541ad428d89ca279a13ec84b053509c62a187d284df02a482f40058756001211cc56f047109b62c68d6482df14fc0b7426b8e720d1a132c04b13fd091e881824684c7116c24442538c2e20ba128d1f70ab5090e29d8704846f0e3426b422f826636520e6c219039a24b210cc22f12be0bec11b82c90f8226c4466898704322d0c58889a4846f08bc4af8021122226cc2f18d2f0d36233465389af1a6e186c30e422f845e26940e6892d003e2284488906b136508be0e687c11362233417f821989e2261a0e6c1cd119a261c4d789b305620bfc29089df048239e441389a1094e0c1c10c8161136242fc2f68999200a328c24641cd919a261c0e682ff09e226c20e6c2b1039a08664d981330bae17ec38a8ca7060e32b476885891a7107364668e5d135d071e4a58a25061625ca0d9c5d91f7506c665589de81ef0dac70584351d2e03dc91e84531aea1ca486a41938ade36220c4ca5315de0e54572417988de172c22a83ff0fdd055e6078bf1170a2ef462d843f1681051e30c85bf05e1050e0588d6e82833d9c76d41318bde32bc64f412799420a9a080c04901d6020207bce9507d903462268570818340940519031111d01ee05680f700f6040c06080d1003e395448540d1818204cc0688a310dc22812068c0a900f50306060807b01ee02b44ea901d13de273c06889e080f703dc03d893901ab353c4a0407b8182040403d896513de01ae411806a80f70404099801f018217dc13680d5219e262c67890a309264a7c03d891881ab395406a4101803e41cc49040f7803e03dc2ee81270bfa1c5c38f869d0d6a427c1878100825f0f34914412781ee433c09381a121460c2c6bd8d9a824f262c678843501ee433c29884e921460c2c7d2410393163d2467840f781ee0304056801f139e33c4080cd47124903de06080ad003e273c67880f71a8e247207bc2e513aa413448c40d5a4b22462068c4ef168d030600f88bf11b61dcc056904d1caa353c47984a911c6233447f84350bae4a4c47c85691f3e13fc46040ad813622bc00f809b107a248448b8925095a175c69d87170e3a1b7437e8d991e061194234891b123211241ae8e8721562472052c4491ce9026e15d812080f7090429e82ff0f061e94183806b1276163c0f5807a80d704cc035407b8b2e01ec6c485fb129e1c546538ed112a901ee2b485ab10fe37f44bc407181b21a3a035c7e91b2a1c7c35a902880cf0644897404f89ca237a021c271178a2f0a01fc027005a22aa011c00117124382008c0b504fa46ca005c01b057239e4051400989c60dca000c00117b1001601d9208800300445eb8bdf000a144c01183910002118c271846f020600245b5847722ae1b9c35f865b0a8a1dfc3428be10d562f6a004c0050002138c008846f02064a642318bd706962f7c1c880231d922e848d68be12126056458e803b01ae013c035400180122d44000807116d50006005800509ca2f7c0088bd70722008c23b8001133210d45ee83fd0786051c0038b8f02ba03fc7e2853080032f7c23b8129000200245a88d7500222f5c0028023152e122c27c850105fe486465b8b8f028e2f72004c00b17be00445eb8391000a144c011804317ba10d40048b6b08ee266424584f90a0214a490c8ba100ce2e3a004c00b000a004404a84e50012100a005cbdf00222f5c1c88023000202945a8800b17b600fc5b58f91163a1df488d810b0c7611c423986b71d922f841e78ba1033a222a01fc00b17b6104400080a516a200445eb803f06962f7c1c884771c0e250c360400b800202945a8804317ba2f7c0028513004600245b584770016) (ReplayFast.packedGroup 6 0x20243b882a720ba2052041c01f01062024044808703d60214045822f059a0ac43f085db05b61fc2045c08703d61dc404488df101204a4191893a810f021c34e82b2810f020c34e8089045e0b3464e8794810b022c04386f11ca21dc4041880902520c8c04481b304721fe4117893a8107007c04280830ed1021604180850e2a329c3368129003e05c4098891c82e320241208129064602242fb808d0f0e1e542ed82a9060e0c2c4ef877a81071dc4094871f0d6a1a744048083048205c429e893703d60b020b8c8090d3a022438a8ca7010605c446f81eb00a20af41508e791cba05a418386e30b123d6c40a4171811205c40f588de82e31a7437882bd0b6a021c04584c50fe502163ec81710de219b4043808b010a3944155823902e61d7a155c0870cda02140b9875a847314844044171810e19b404281708367237c044412981121ed415581b3059a04a404180870bfa17ec2b385690ade20143f987c1047201fc3b889cf0ffa368425287e70fb2157c47a423981121d1c65284ad0fce3ecc3ec41b38112175c40a412981120aac09481b3100904a616c82bb055608e422c80890f3e20542ee82a31b2a159c105853b1e0a403c4248525025213a42c481fd05a108e604487b505760aac3f38ca50472497c3a387c10aca1ff216cc01f0f190aee04482ab056b08bc40a42b38f3e41643c642a98c3e3b4415442ab8ec61c5c336808705650aa62c49179100905c60b9874e81131dc404487fd056a1fcc0b88087010a0aec043808b1ca20bfc40786230b9e186427884e30f8d05c60448761101e0bfc278875a81130ad415480890a2605c43ac87670ebe0bfc27682ab0eae0ac43b282411cba129c600417185520ad440780870116021416c87f90f72395c0d4866b02e2348c226844f09861f843f884e91ff90b66043808b05b2395c3358d231ce60ad43f942d9856a0aa4043808b010a1eb473982bb8dee19cc0b942b5901214843e642b3810a05ca155c30b010e022c7398d9322590aa6095880e8523090434585f11b161612129cda1193205841e685f0827b17444008ace8263395c3a9405380a611e2085c091012602ec05e8e0e811b041c662929900ce11440468f4307de042c1ea927e82174a64083808d07de3314228927f0a024864359408d801a041c662810b0262140490c82ff220a02c404687ec8263041c94c83f708a249fa085c10705fe138c2e88401196e041c662910505fe4a5407e90050216024405c80bb1c2d042e08380b10279041e006810b1ad2019c2458deb19de041a085c067001a042c83a907706aa272c91490b08217042c94c8899021e3a4408c9299001a237c44981eb05821a6c65383dd138226fc4e6912d1265042e033810b039a019c83b9299087a04c45d6410b80ce042c5d6816b839a04c65d48397175d042e5d48bab00ce094c21e8131169e019c00682ff08e24a648828baf221e45440b582911636042c0a58d011d250a468f0815901de37442204253867210f2098cfc11c76019c083c92f0399019e00685d11c16023c033836f04a6327c098802d004e041c41c89c884a7094c00f8e0b001a272c48a8cf91f4224ca129c08f001a1144302423f943a22146a688b880cf007c047823f00a2047407e8067001a38a468182530915019e00f8067011e08fc028811d01fe340c0f58e790551019e351871f253204ac047823f00a2047407e80ff028a0a446818e290c1e00347d982ff00ce3b8487f85d51cf2159c2fd8a2e85230a5c14842a985822482148c08f047e088c02892991c16072400f811d01fa149a11fce290c1e180c7058358811f3d4c11f808f012617c211fc23f1d22382c14882a90fdd0a4603f823f2532382c3fd82911c520f0c1fc8ed725b10aa62a182a8847f3d4c1b381171c160444121823f0aba00cc0488314847f3d4c1b38e0b05fe174411f92db0b0e0c541f18b450bde0f2a154c23f062904f6019878322ed00360068ee305520b641598f26801b04f40fb82a9001a009c155400d9dc6003209ecee302790ace00f9254827b04f494b42ab88a2174476790cc827b0aec15582d91d2204f415984e7212d04f609e800c85573b8c155845122de007c767811c8567237c51742a985521f7c15982b505b227242288e0b09ce3bcc0a142d9803e0b6c15a92a300a60144025910505b2382c2738657080a0f642bd42d980a60b640288358862b160c957858685b73c9c767824308a2014c028914506b20b66714860f1dd101ce3a280728577007c14dc12108da1b92146cc0518320c945d4416f8bde00740b78ead1211019e1a2806707d508660228062838712c4215836c830b116465140a39fca028a095c01f030a34fc4858fb70c4a3ba40958185123104ae0e1821906320614095883d0536247418a828d1241070e0c2892482573edc0a58185063218947748d3f123207340958381093e452c5c1418585b206141a482bb0c4a332c77485cf038613a42bb821905b60c5c928876c862f189466585771a4e170c269837d06a224bc024885706f10b6e27482db0eda139400442db90ae13841b941c38632070c7c4872b0d3a34bc16ccfb70c4a3ba40c283191a7e073442086db128106163128ccb0aee06141148346830b1894665857706920aec16c8231062a173c8f5846d1c56061216cc6251dd234fc1a48ccb0aee)) (q (ReplayFast.packedGroup 6 0x2ac1398ad50f9638045668a750afd04de309860d0a661b2c09b81ce827b16e42df82dd1fe1039e07383630296011c1c6801100fe15d410f8225148a000454181d1007201bc31d8d71027e2b14100813c827f03c42dd87431d7238b416492dd06ea16441398ad481cf0d8c0e081b70b720ccc0a58047071a004430985bf0b7a2b140ae8a45043e089416e80011506074401c806f0c7635c41008a671d52083c28380e6827b3b2453340ed84522912023c04706c502262e78a2e808f004402380c7016e03242dd85cf1a5a1f2c3ea8581145e0bac1058b00808f011c2dd85b90b7e02248be80ed027a17d471686f31b820d3a09ec08900fe184c3068bf7037223dc8f140ed811245f4023860d0b9e03b45fb81b91346272a076c5bf0c2a17d471683608113173c0448bf711fa00442e88318811316e47fd80b3018a004430985bd01121d344ae80d189aa1db4068408980fe004468f808881a316fc30a82bf15a102262df861502be0654179404780fe004430a860d01121eac0db8341063615940234089852a184c06380890e4a357a044c29700fe052c2dc826f018e0a7414b82950022184c2de808901a21f5439b84d301cf1db456840d1948a0e345668b130c76031c5698ac9078a0344016814914ce168c2a28ad5084e2b42068c5d320ae0b0a044c0c70022184c2dd85b90b7a151c2b09067042e1f2c213905309a61db45288b0515da2a3457c845f15e9011e14b83230296004430986150c1a16f43d581b7068248ac0cb84d50eda29e45288a6d035e09945304011808e004410f8ad3100e039c5228ac90742073413b8362808f039c02385bb05b6073406880bd018e02241a640d1802216fc30a80d1223a1eaa068c5bb008e0b6c0e680e7002202e4068835b25a60d32068c5bb008e0b6c06885cf0279039e02385bb0b7208741148560802316fc30a813f0fae011c0088575039a08a41a64011827e17d48e780470a8e11c42dd815500220a7c07680e70a4a085c5668a4514b62a0c564803d1d7d00462dd85b9019200420aac5f5239e16ec2dc80f50f96317c14f413f82aa04fc0f7819f03362d4a0f7c2930641072e1128ad282ab011c09f8155158a072c2e7873512f9072e2df81ca82ab16fc0aa81cb9cba42c20aac5cf0b7e18542c78958827f055409f80470b7216fc2de82111f3a45ea0aac0470b7e05540788211219607120aac0470b7e173c1089003219605548e0813c82ab184c2e880f5011202f42338440811316ec2dc8e36808f011c02dc5bf0c2a09ec85740478b9e016c044804702aa0d8c1148579068e07bc07881ca83df0d8c1a385d10ba6184c6e7868123da091c2e789ca82ab173c02d822501120d242bc80d106da0d92068c6130c1a46348ce40478b9e016c1128089069208a410f85790c1a034402388df134646341b68cc0808f173c2bc85bf008e432c0618ace808f17441c685671506000452280470072074438b869d159e47dc834806f1a5e07ba068c5bb0b7216fc13d8356811317442e980890241030e2e88e6c8113022402d829d052e0a54114821f044a184c2dc85bd05a63bc406184830e6e108c7a088de81130a5c1b3405b8b9e03441f08ad301a2016c2e78a2b0b7e185404480010a9a2b2202dc36f05260a640aa8ef10b7216fc2de805b019604fc8d48e831f360b7a02dc5cf1f2e05542dc85d10b7a460c241917504460874751841f00b607b21b7c5cf01a223f20aac15506c50db614c82930f7d0d9e2e788fc86cb184c3068cc1039d0d8e2e885d3024105562e78ad31f2e16fc30a807f233e05548be91831d6a0d863b782f086b7184c30a895684ef01fc16991830f550346778835b06c22b4c2dd82770ba2173c7cb80d106c602b42d4859d233e33e43c58afc86c7174c8a991b5209a286a068c5d10b7609dc09985cf03ea454c7cb86130c1a16647518425018e14d47528a1101a2286a1b0c56915a50346068832a86bf07446b18e3486b7082c2c88b0906b324c4514435784ee0d3e16e90b0869b2914566839b15910d2630a8efb239d0d1e8c6907e810b13b40424345844a134219ccd8912650cde48e8949143615a47d04331856e4bca195c5970bfa17dc421431980f6234a18bcc87192612f45cf43159b9e0492182c1eb11e90b6e2ba8524859b237c0f589151a8a24ca0b7c16f07150ab615187f6808f00fc023421385fe2fac73e895d03960b5c18f82f282df194c4a6403f8266365401f8713059900fe01f800d0266365447f403f859a17640998d95145a04cc2ff8d95007e352c182403f9ede04cc2ff8d95055a0b6c01f8fb905fe3bec16685d50276404428f8caf0a020c540198213256605ba18ad29f11bd00fe0998d9505b6400c01f88170d2d0ab609985ff1b2a352c15642db859a17640998d9512060b6c09985ff1b2a14ec47084a91efe234216dc1331b2a241a16cc5d103ba26f2168c5bb2371020e041870e8577020c31742b5810636fa159c08324350aae04187c48553020c31542798106361a128c0831ab908e6213922a845f0a2410641b39cc234aa0c7d179145505ce26e8cb082e319bc9154131831e1e9a094c0f10edd016e128805a81170a04048877710a9022613c8c9b1059021e25581cc810b3974120830706564982041c08901061c5c15a808902521e7c04187170bba17ec2b488050e56) (ReplayFast.packedGroup 6 0x297c1ed814b046d00de51f8a87073e2a2a012c1cd0ba2464c8cb4005800a005400b8025006e2c1456f818b14a62a3c01c8011158209a406c8b0100762bba04ac071156100ee1cf8094806f18342dc80150022184c2e785bd0af20e3421a86c7090614cc0208037014e00ec5468abf15da09a40558177030e060c3928a6914da364475440ab80222afc06c806d0c7e0aac3c2841915ea2c1c3168071155d00ee008818b00762ae45708ae301b209a420b84730569029e0088ab7015e0364721403b8022062c01d8abd15d603641348095882e0aaa01dc18b00b2004401d806d0c761afc3de8abb150e09a40878ed315e22ba43168071155500ee92280ce806f00445218a49148e293c5258a5104d2017c20b87bd0316361413c80d3248a28ea012c5b9000a00542e785d10b7a009421e8bc1071a08340898483006e011c5274037802a10f41dc8041178208341c68037171a033c036863b0d7e02bc0538275021e2b4201bc0e71391009600a80110c2a173c01b826104b203a41fb8b8d01ce03b42dc80050b22005400885bd071a10bc08984830076025405d80d9004a2b0a04ac27f19363fec4c740378c1a16e400280150022184c2df86150b7a00dc0a382f310a203341c6843702260ee402084830156290c04a8557007502ae2de85b9090600442e785d101562ae455d8abd157e2b0c20c847313ae2bfa055c0d900da18ec31e86bf0c9202bc0538269021e2a3406c8c7314c202ac5c680e71a25044e0088a5315822a3c56f8b051612036401c8269021f062c20d82aa819b001400a80110b9e11142bc80cd01d2294c5608a8f15be2c145318b0900b200e4134818b1f9503b60e68579031100960088ab915762a040128a94819f004406c80cf14b102ee1c68591002a16e42e785bd07720104241806d0c761afc0538a3505d62bac0098a9e814f2bc45818ae7160e0d2c6de4037800a00442e78407085e07342bc80a714a62b0456f8b05006e034c02c826903161a0a01dc5910b9e293c01d8a54815f2b5c56c8adb0f7a2b7200bc0110b76024405d89a90409001600a86130b76173c2e8841f000a024404980af017202ec2c387b31e12237c40c4005800a1cfc29480110c2a183419f8bea800b004400b8ac114a6005406c813715ca010453d80050c861a64076400580da001408940ed80222b046ec8ade802f04dc00b80ec812b173c0088579086a005451e8a47149628fc06e8e8d04d205f404a805f14760fc4526841104a103b600a80410b9e15e41c680ed027a291400886150c1a0d0c53985cf0af20e3406c806d0c8219e4562815301b2173c2e8817d064a06d44b28513094a043a09eca4f15b629dc06c8b3d00d903b60088ab4802f173c2bc838d002218340768a43032a005c52c40ed8c1a04f40768aea827b005409b8041027903b60af813e808303b45248041147d04f62e78579071a0054306813d147e0364036863d0c921c2452b819582be1ca209ec73f0a52173c2bc838d026e00543068095027a2e340af813f149e2b8c57980d900da236431d84710d6e3c8425d83ce82bf14a439f8e5917d504fe29485d10b9e07e209ec5cf0af20e3452e8a3b069603647bd806c812b17442e78579071a004430a809518e60984325863f220e07e452741378b9e04dc1dc8578826f00540088a5315822a3c56f8aef01b200e40988cc90e7e14a41c68bc100da0fdc31e8fd114c504c6529803900222b0413485d114f605f4098841115ee0d441f7908c8263294c0088ac101b204f415540e78b762cec2c040d18c261834144819f039e08e200ac015002218542e98a45158e0154068821b03ae2b4c82b8ac90742039c2a3854922a62b542108287227216540998131234618b412e4131959e29140088ab501b216ec2e785d10ba62b2c2c3824f14b600dc9248477092a299c44381310629039e5638ac90742004455a85d10ba6039c8f783511596455436490170c8a052c8e540e780222ad406c8ac707de055477c8aca81a300545638a45002208cc1dc81cd15920e7c5674015802a004455a8ad501a2169456940d1948a005410d800100222ad406c8ad50b7616e42e792eb15920e34009403b85d628d200ac01101a208cc2dc85bf0ba2174c55a8a4500022b2401d8267072a0d2c0e687270aea18ec31e8acf0d7e1ef45688e0105ba039c3168aa7002a03e47cc40e7959e29141ca803b00222ad406c8acb08222364155847102ee11dc7028a6681a3086c05ec011156a16ac5694011817a039c2b380110b7616e42e780d0817b02f409b40e7817a039a09bc21d148902f65648011039a0e6c5668011039a0e5409b80bd236e1f2c8a8813f07b6055656383f714b504fe0a58362826f00440e6813715de04f61cf8b00826f00440e683b507422baa089cae3075a2c02076c03b00722a12053c0ed014e062408987331495044e1c983a1149103b65318a5f074228ea073c0ed15a503462b08f96817b00442e8861308ce1dac05e80110ba2184c2338807015e073430a8efb088208941118afa80231854008880701a2072c77d40d1802202442dd80930ee902ae5838aa100262bb202dc07f06c5011e67881128023016c0238225043e15d41b1807f01ce0e3400881370022184c2de815f015606740ca80d0815700447f8813d059229cc0008a4515062b3c06b835f0072)))) (q (q (q (ReplayFast.packedGroup 6 0x7342578f951a75013e04b81cd000a15bc31383030c32013c0f584e50671025e0028021039a242c2ee809720161c5c36e80a7060602ac42582fd122e3bf402c40ab921617744928921123a354c27484ef09da246402c84591cea2452053c021117d025e25a84af107a24744e788be812b30dc3e78c50811315ac0e6407189620732034c5890b16063a02cc8eb00b201a40388623142901c6044806880b3284c02c8071007e285c475882301271c5438f8ca70d6a40a47ad4091816233da044c06d137d016602c8039128901c602c896c80d3283450b806900e222b402c896d03520c2c6dd9085142101a6034894480e301a44a28a1500b200e2037c42b095e3fba034c8ad00b225b450688eb142600148e882ff0352285c158805913be39e41208307063a0c7c70b8dbb1946006c01787bb1421016602c80a900d223b2036c005250901a602c80690c4e0c4c72c4069941a0164158831320a240147408059015204ac50a8a1705ca27da02cc12b142a2514475801f123601642b781cd00d22774852904d10ee273c5064069942e019c42589f505ca283202cc01f12360a8c91b403d91be07ac01f8715194e1c5c378869d007a23fc47989bf0d4216d42278912807b0bfc4ef824107ce0c7c18e802f1c2d00e601e803912c100f600f82c9007200f44b4890d1fd225943db90b10942211c62b80590c22016e2a1802d048a0adc19892232075016601c803d12d224347f489651c320bfc46340418a8600b400e895a807b00e42ee803d12ca007c48682a31e164134783884712e235fc2548569039a25e421a9292807b382c0e6856f1f42007c4864039807200f42a385dd0bee07d42fd8717003e00e47c98924807b00e447f8041059200e4858803d145a201c49e40418072273201ecfa1034600e62ee830b1af618d201bc03705fe230201bc5d72162249c46082411cf20bd42e483071cbe162465685ab1ead009600f890a802b1a6c34e8ca70d62317430f40118ad24a22002c01100b60012008c1cd159e2b241ce8ad3002200142dc85cf0029005e2a48a02802b088416840118022005400285b90b9e17442e985bd159e005c247848901fa048a00bc07f000900460088015839a00545668ac9072e2b3a008c015159a162400286130c1a173c2e9801115a60ef45648537159e14bc563815d09d2005c4438e6f00d2296a00bc005159e16e42e885bd1fce229c7c884888023004455a80150b5e2b3200ac005002a0efc05e4015884200140778011156a173c0e68441002a089c2bc8a83159208842a38001040605541c88ace802b07345698ac9073a2b3a009c3a3039900160028acd002216b455a4005802a00142b38088800b00142dd841d004a10842c0842f139100165678a45004a0e340028015002e00e41dc804100b2004c04a806f00221afc6b88037007a46940388a92806f29f46bb8a7e80270e3400880970c761afc6b8803715022a1c53e806d01b2004c1448a90806f0e340088037007b2aec54a8ab9069600f201bc38d234a00dc54c834b22aa0e1c3de8385153a11c45508419012603445524059802a00940028a45002e00e41dc8041071a01640488095012e18ec35f8a7301ae054c5648ac71c7e0e1c3de841908e22b440688ad4812f0044904872714e10256079877680b30164037c63b071a1c9c0374059850a0ee41c686bf00da01645548aab070e1ef41a5915508e22abc1c28aad033e1064049872504722aca036c38d150e2a141a59155070e1ef41c28a8908e22a3420c80930e7e034454840598d7e01641c6801103a601b455d8ab906960e1c154847108ee03e453282d5240101b61c6807080730e340088ac1151e036401c806d0c7618f432d8d710c9246945518095050a2a3c0088ac1014e03cc0748a7b14c60bb404b816d14dd029e04882071c461ddc3f58b0514d6053496b8a6e802f005c00a8089802208d200bc5cf0ba202ac02380ab002a00142a380a70b7616e42de84830912005c05792cb0112077c2c140af802208aa00bc005002a185430685bd0186005c7cd9175015e43a485881b3088502be30a860d24ca1e42055c015000a00942a380a7087602ac0cf874b0b76160c0088615231102ae012843b148a001400a80110c2616ec2dc860d0b9e16f42418533002e06443bb87250b060a1405d82eb01b228d456140a78a8e37ba012c005002a173c0e680ab0af2151c0538a4f1f4628fc52780111486073430986150b9e17441b983f708ce098451d802518e610c421c82370c96466c34380cb234a0a1452040a7802a029c56740ab94a6029c580403b833e0c8201bc0111576469454d4005800a005401b803b0aea2a3a01dc037000a00ec2ba8a52807700dc002803b0aea2bba01dc039000a00dc055838d0a8e00442dd85b9015e0ee45608adf0ac2419c06c826902620a1c036803b01e618ec58286bf0fc6455457b40af800a3c3401b403b831600ea037c38d0022174c036920900de033c538814b00d102ae1c6854700222c045278abd15d60ee401c80d915c601b41a5863b0d7e35c41c284191606155454f803d83a23cfa01bc015039a00dc56781cd002a00442e880a71486291c525826900be0e44524837307de0fdc5268a3b082200f4069868302fa062c51e8cc914a1029e0e680110c2a173c2e883ab073e2b841b983f704c2) (ReplayFast.packedGroup 6 0x27400c8e7d0562021407280eb05fe04cc0a590cb004e086c4b340279f92237a00cc0251372027400c81f7052e237c0508c7c803300947678025003200cc22d91748033007c0478019004e049204fc3a50399027600f8e63011f3b8c012c025038200e44608021004a06e40df81c1216200e43d081a1003e25544c485d71216249c43f8d7f1b360236150808c804b0094010808f009f000c469402580420e340d0814b004a013c0de81b7003e027c04e8789122e242c49284a50bba17f483c871d09d213b437e805921521164807891f00fe2cbc06d8b13002218ec18682b2813b009402781bd036e007c04f809d209a24e204ec025009e06f40db801f013e027482687da813b008403f8025009e06f40db801f013e0e34238814b209a02f494985751e1e25d48bf820b0aa630dc5b08c41013a2cca05ec5f700420b8c6c4830511b5027e4a4891d0ffe34bc7d086a30ace082c38f8975065500961918039127225248268024812318a4025408d860e3972034c4910399002e05e80bf146601640058887003e248c45d8069143e069c4f688fd00ce00340e689531a320232034c01f013e248a005c01f145e02fc005897d24d2254c02c8a330186024464789ed089a287c49182a31466178c47e824100d2187439586f10b6e3c7429c812e8187002c4be82fb1022189c0e0826b09ca272a05fc8fd145e007c4918a07001625f40548953054602f488880bf109627b468e89cf110d02fe02c82411466178450f80bf0b1216141e68e5f0a721bfa05fc44f20ca3b0439581610de2239c2f8400b817e23f451980bd00b2002c4e540c18d5e0b3a04fc09f017b23f451785211395027e02c88fd145e272c13e897d001628ca048ca33191e3b8c4a985e311fa02443818ca71a6e187418385891b9628ba048ca33143e01644088067117607344e5808d110e024415b8f66811b12c4935400b945e0bfc408824100d214f406080bd0516096496c81eb03ee027c34b8d310f4a002c086810502ca254c18e8161024e02346be8ec10b82123450340c1860e0c2c4ef8952817b090440883271eae1ac42d985e30bbe1a7415e8953017a09b40f582b113be1f2412f40bf803e248a05ec26d13be4b6404f8caa817711ac6b640b1966e0f0c0e640af86e6015412b86de8013188c685800912ed001600281f2815700140f240a7800a2792052c00505f9025e0028e02811700144cf4073800a399a032c00503c5018e0028eae80b700140ee404b800a186201ac0050b99000e0018d510b863daa001ce9506d6000c07b8e9701620bfc919909d08ae012c05f40039d2a382c283836b09ce440c0018335006a016c4a3909d11f9016e03981c9176100d600f80348097046c27391030c42016c84e80c0806b139c17d800306d600d4031805100963fac47e403589ce0dac8818e95128e05e484e8904800700142738e950006382c01a8f2900721db444a89491282249c0d481ac806b000c705864d09ce0dac8818e9500b20194175820b0bf21c5c34e86f10eda022c01a8947213a23ea045c20b023208fa032c6110006139c1b591031d2a382c02d89470c9a0164273876d1f62029c38b869d0de2007c01acfb11196343421483fd079a12fc64b85b512321f44437401ba4be3484129400386d6139c8818003003601fc748811108de02c404b8c57204a170c2e385cb041235d41e182dd0d2e10bc04581e88037007c1b584e7006a006c0314035803e139c1b58003023a012c41d90370805000e273836b220600d421b842f015606c40018035086a10a401f871d0dfa139c1b59103003e382c08f889911e6148c2598834806b00d41b584e7003e02ac031403586d601dc1e14003803e02940558e0b09ce0dac881811f1136118c1c6899b043200d4025883100e607245d38ba9169e2c6c00180648157139c1b5910300fe1fec08b8c5708de025c10489d9216a2ce46ba888f10760f646ef808b0b05029644d8a2e812f0dac03e89ac811b47444ef824103621cec1fa4085a3a232ac933403787660732010c021006e013e01c8926806f013c4608021012e073401c89550bae1e8444a90b10bee090401b8941020e023449d85210a7a01444a480590f06021201bc03912aa42c424e828f0e2e1bc41488037079a24cc0b08521098e016204bc021039a007c01c890b217a24e2027c0390043073404b8021009e029479280a70e2e3f1c46d40a5814a00142719250814b025c02780a52046029c7a68d4700b2252484884ed05f616d415084c0814b013c04b81cd014a408c053871d0dfa351c420894903862252053cd3b23e5029600284df24a1014e4aa894905ca2502027c04f0042029c04b404f814a02ac22985e7009e025c0e684af01623a44029820b05d6331447740ab814a0734055919302e6262a055c0971a8e025c72a8938814b02940108097039a029c25488da814b001402780a509ce4942053cd471181029602c8021012e073447984af1a8e367c4aa404f91a6008604b8021039a013c05288df03d60b342578193129102960108097009e029c0e69015232602ac6a389551272175c2b7842b1aa62d2477584e9014a0162055cd471291029e0278097039a029c4a4856f1f41029e0e680af014e367c02c40a7815e175c0e6809708a6029c0558d52815f07342578f4d012d02ae8dd8950814f)) (q (ReplayFast.packedGroup 6 0xd2032ca0309e63a82006c00d0015013e0c6915c80432dd46218151029e2cb46778bac802300b415b81db03b2209c8ae400d8bd600447d68d1500ca0bfc088811708a2013c00f85eb0256004403384e7001a1224779813900423ba40f881e704b23ad43d24067802211442f58ee90c1e38a4032812b022e044417f80ab0f2e0a444e44065822e1144027801f0bd6004477490850c1e0b64714806700ca0ddc83b848906aa0564115833b0b0223ea032c06708a2007c2f58ee905b2183c68a8111009e3bcc244802102b2019411540679dd217ac84284510256044408b91cf10ce234c01081e7058d013e033804e8023007c076860f1dd203b4273801081db38a4771829a81230244299406b80d614ba048c80d012103a607f915c81cf2d344518b1881b7159c0058cd500290136026809c802b00540738f96811343a43378444802b159c00a8089000647544994089802a159c04491d5129d005606d8089003e247c0958a2d12f2178c18580151a5d036e06d812b000622bc4b08003138e000c2b38bc1041a0b24157812b06420a8c4e6858b06160edc0fe816e81b7036c94180e78006004206dd2831f2d036630b82e90119035e1bf81cc81ab0e3c0e640d387320732068c3970399033e1ca81cc819b0e6c0e640cb873e0732061c3a7039902f61d581cc81770ebc0e640ad873a0732054c42b0399029e1c881cc814b0ec40e6409f8702073204dc4970399024e25181cc812312ec288405989aa0162046c4d900b1022e1eb8058810b0f7c02c407b87c60162037c16700b101ae27d805880c705a402c405388c20162026c4df00b1011e26e80588073116402c402b83be00e2006c02b001900fe1a980ba807b17b4723403984120782013c2ff05ad0086273814280372c7c0e640198782027a006c0310281002e006800a8023272c006c00d0032004400f8021000603340e6803f0e2e19b434e8027007223ec46388910036021441a81a505820a940ba867f0fbe434c196401b80420044001801b039900e600680a4804f003400f88bf0022008406681eb0ac600fa010c00d11a5006e00688f300321a7c037400d808e004426f80270036150400c800d004200442fb81070072007c01e80528037016400c800d11be0084013824105fe00442fb8107007207dc3d283e7060e14ec43f89c100363fd4504404780420bfc00c85f7012100860138021001a237c0fb81f10022007c271810b132e403468080ff1cf1009e00689c8804300840138019002200342fb88df020e07dc0f882ff23a61c64158806304221fbc2b6402785fe004401091d30562073400c800d0bee237c08381f1205e0bac86986390fdd00360088003019a00340998027008e073486985f7189a086c681856d2591011e00880cd004e07c48e88c56804f0044273807300220334013821123b6011c1b883690f1e00342b68011019a009c8ed804706d2000c62b80bb0115009e008804706e2184401391db019a000c00685f7009a020462b89d905d64b22026c011000617dc0358579009901ae0088003019a003409981cd0bee434c963404d802203340998003039a052c1d98e4912cd011e30891db004e0044066804713b201340088003039a17dc62b91331025013600880cd008e27648ed800d0422451462b80a6808f004402391db09ce451474890971415011e00880030bee15e400880cd001a0bac0998c4c804b114c02c4019803200444258019002200940108067009a3ec40238f4d0345013600880cd11be07dc0f8802100ce0a5c17d855d0eda141c62582eb25b23bfc026871907d6401a023c011019a237c0f5801f00a619347d885fd0e2e1c7434e86fd1196217406780c2804b006414b8011007e003405483130e3a0cf437e81a11462287473f8a048033006405488fa8033004406688d2802301ac04d8011008e00940548021003223d40f5801f139e01ac826902b12920cdc4e08103026a3622012c011015a00e4023801900d60094010892701aa01fc826894900f6159c43f83c90a760f1c7ec850b245101ee2eb801900d636546bf808d01250096008813300d601ec01285b1039901ee01f87170dba202c03d89ba815b00e403589551a9e42f450480250399011e858803f0e2e007c06590148023011c0088020808f011c01280ac808f034400c89cf052e27bc2eb87db00fe01ac2fb8939054602f42ba9243046607ac0f881f703fa41646a2869b008e1a9486b880281a3004401c89388023004415880d0802327bc00c87e9002227ac2c482a713d1034600c83071cba27aa056c07b1369006646d80d111a617dc0fc80ad0952073400c807f003e20c418a4019815a124c00c88e281a33954035c06b014b007c45f406b8c6e068c2eb90e300d60a5c18180d1003e029465980591b3220f2068c01f123a034402c8521122901ae00f8039121a01ac48540d1894a34ec38b86dd2561033e16288a4819b000c01040cb939227ac87184e50dba1a741058d2f0b62202c8528951039a281469e8885086a17cc00c813b06ba343c298826319c1030e82c8918817f498c02c40a1852608ec12c853d0d2d02762698058811f1d5402c4085821609c462b402593220066012813b007e1c5465382b11cf60c1c00c8d4909d2122a00cc02500320ac473d8307038200fc38f86b503420ca44bf4019804a) (ReplayFast.packedGroup 6 0xc4014801d023e23ea002c147024a0014097813d04121844008822a808300b4014801d088e09142c1400581ea02dc05f8005016600a45fb800f02ea0d1401bc0a501a22ca2002c30f000a02dc05991df1bf200340558037024e0fbc2878025008218440a98031003a00a43c180b3005a45740a14041817e00c41878df923be003401b83ef016602dc00280ab024e143c01280b50052166406d80f5003a1e0c016813d028e0524020915d241a039c18b80cb02ad049e21c8150824b007c016801d0249039627584f31441001607980eb0062049c00680b1003a02fc01b837701e203943088131032608244ce80050455064e07580f1028e064c018801d0f49039601880bf01e203940168029027a065412d80b50b26028a0cac0bf01d603c40c9cc9b10e1049e07980eb23be02c205fc127017e39da086d2a51ad903de08692e08077043401d400b821a03da002c00500150226086808880130024005418f821a084a0c5c10d060106260868d6682e304340b84187821a0a42030c0610015061608681c6805704340154183a05a002a0c0c10d065d05e608683dc804f04340134177821a41520bac10d10cd05ce837800a82df2c34005416d821a25820b4c10d1c59059e086866e82cb04343974163821a39f20b0c10d16dd057e0868cc082130434084415ba51a002a0aac10d1c5d054e8ea800a82a325dc005414f8f86002a0a6d0eb0015051e08690e88287043474941419d76002a09fcd15001504f6753800a82733ba400541378c16002a09acccb001504ce311800a82631804005412f8bda002a095c5eb0015049e2f4800a824304344b9411d821a25ea08ac10d13010406086896881fb04344b240fb821a25c2076c10d053d038e08681c481bb043442340d9821a24a206bc6090015028e693800a811f04344bf4083821a261203dc10d130501de50484ed13f9018e08683e480b7060434280fb1b51015e08681c880a7020c005402f821a25e2010c10d013625c2007c00b021a016c94780a30392002c007805b01ba01dc947906f0146015c00f80630239003e005800f00b64a3c83780a300ae023c06b400f80162eb401780dd00b64a3c83785770146015c0108c472456143c60d8177033206745ca8b7501f6058c334800f000208742d58c06805f002c02d889b021a002c02d80dd00ee4a3c83785770146015c6238807004219bc60d832f005e20a440f8c45084e30c4624854906021f7426d402f819200b4017806300a60ae43c0879b0ab201ec06c40e19136002a06ec0b900b5035e00f80a3024102e67b8800a8147002c02d80838aee34b202dc00b210a310c02d8c31019602b40538b2d188e309c1148c07017208841138f4300022f2c61d80e101061c8c06b8c1b05120a046248bfd0a9e18c2041c00b1862310c0658b2d00b602b46238221044e2f2c0538c271e8630ec07080c9018a00040e8823101c608a46038049059205745d680090106052400685eb1dd2025c30785cb0906375417780a2810703740008b75138a05ec1448083189103860868c4301962cb402d80e1059203b40ad8eb3138903b608680e10592104462180ad188e032c5968229180e0004133805b00422eb406e815916ea271423b8ed50642065c5ca40e1988602b462380cb165a08a4603800100b61c8c3448ce902ba2eb48f8815916e9035e13380d701ba05745d640d79ac21a1c2088785057605f45ba815b175902e662180ad01962cb4623822901c22d74603805f00b6089c5e582210002099c0e88203216e0dd466180d7189202e4141828917fa306c0ea83090d2902e608682c90002099c2cc8e8f0cde311460d89c50316056c32a83251759021e842800a80b730c4086805b175a021c62180cb015a2cb46238f3d0452089c63e8114810f002c02d801f12ee138c090405b988630c406580a7165a04046134057804203b402d40218172008400580b900ae003468a8c4300e3021c03889e080af015c7648bac80af015c0938b2c8173002c02b8b2d029641bc2bb928f188e201c05c80fd16ea054462140fd8016007c0308b7e8173015c59681271759015e005801f02562eb40a58c43029e2dd407e8123001a02ac02b914b12ee02e4030412b801603ac0a5812b251e44ca095c10d02960722093c1531885047e3c1823d18c5044606380b70192107c088411b9d16002a08cd28f0015045e2bb800a822702a428e41118faa0092087d15d0d19041e50e810d12e2041c395873105621a7435a82c111ae23ca086c12b0015041e7688307143a277c479410596fa314c23a8c4e8207313c28b8c5281ff00043388f5f08ea2632076c0ed21fa2202076c4f301d903e65928c1d0196306207bc1851d2503b6276886c8157002c0dd860f1a4e170c23680aa819f0a3405389da817f15cc00540ab9d2e11bc8a280ab0016183c66580b11c76089c11483d08157002c3078ccb0aee10f204cc09b1865021617f800b0c46007c693800b0c46138c2e18e1910e9016e0968c44809b2cbc61480cf18650096012804c80230044012805a80cf03146a04055a332024201fc4e909da02fa01ec08510bd00d62f2858b10be0f34042902709e61bd2002d1d50ae6475410d803d00aa17b401a85c70b92090c002403580aa43ac01a803f20da1e3c2738ef2807f475410d803d06d2026201ac5ed007e))) (q (q (ReplayFast.packedGroup 6 0x23ea016c019002e033c00f802b046247aa015cc1718060c945d34029803a01d400f860f0c2e02ac05185c51faa0bca011c009001e007407780870032005c14689db015a033c00f8025088a00a4016802304423032011ca03001e1074210802b0002008c088809d0a9e04c42e58097185900b623b809b08e6027c510891d127e061415640298012003c00e80ef003200942228421010e005c14689db014604d42e1822100d600a4015847708e62db45b4402b9406000403b8f5e805300240078019004a009e9698e04804b04cc299401d8012003c00c801d0d963fc405980c725a6484409991e2803b005c8a5801913b60a3406591f510de11dc5b68b0e802f0024007808701ea005c21e825522a204cc10687d5014617048d040178012003c07a8017045204d40a7860f0c221074031801d00ea00941fb824b0f45009609a860f026e002400780d70b8601ac0a7841d25a61714201823122ba3d1a00eccb912c5005e00e80190012003c9698ff11c0a005a00ec0190266139429986cb0e5a005e8fa817701f1004e04f8c3280130074004813f0026005c51080fb0616252200bc00902e602a2009c009027e10a400c80870026005c4fc8a1a802f021c00e800902e604e430881830852051c0b380271bde00dc00082271f1a07b43a580d10c622fea009c017010e00740b38def001204e43088027027e05cc00c8671002603447d38a20802f00240b98028802719c428d816a8013002408c801301f6006400e8009022e10a40298017003e0464009887b004a24744a489fd054616bc060402592de1a42009c01d0012045c2148017004a004c09a86110032021c021889f02ce37bc01380010a96040c5da4027805649d2009c01d0012021c08c801302e2005c08b8030804b005c00481170232007421480530032021c013802502e2004c0184027a292062c5d24025810e002400e8a03002e0094082831102ce37ba012c42900a6045c08c8019010e00942d18690804b10a443e85a30085005e00e8009023200640438017025a00940c280651896146c5d8402580120c1c08b80d70b8a04d430882f1003a021c64d81170852007c81f83c900fa00b401185910506061c4b580ed0459005e004811701ae17142e181350c1e007408c8087002e02740128026805b326c3bc8022804f0c1c308802d0c5a0bc2012c117026a183c06b85c300b2027421480b900fa0c1c2e28611003a006402185af02f2022c178806f0ede2e8a00bc009022e04640438013004a0074214800900a6453c04381190026045c06b85c5026a0064013802d0a362ea45da8b6708ee005a016c3070c2206141788c9b0045009e5d986910a360602012cc4d0b46313a009c0671d1d002600e84290032021c0098009004a02ec06880a5186e2ca41148c0500420a342d381671bde30e2010c0210201009600c8087002605ac06f801d085230cc02f80d30816009c62682290092089c1108c09179a07b400081d108ba02040a58231004a37bc4288c1d13b62ffc0be90e6804b031c21381670292312c60e8b7708f61982009c01300490076070801d008a004e009802c808b0074070802598520354619401d82a6021c07080370442000402e812f003a391c03a822704520b24214801902d6037c012840b01a230245e681ed04ce1c8c2c88687216e042c223827916be05fc7a1889d1895009606f805d059230145e482670e461a1c85b8b5b1e8630bc204827902f605645b9401d803a0534070801f00c20b8401b401d81c23b3c006801f003a283c0918024803b00648a089b9027605bc0228b1680330064026801c804b009400980a5164d009661480c3165d007600c8163003e014408b801d021a33bc09980a30b8a170c00c80c701623324295841d013a03a4012401d8032013400e402781a20334597401d815600640278163023643b400c80c700a2045c08d85c502c208c4012801d22ba0442012c01902ce031c064808705f2050c0138c9b004a057c115404f80a2045c677404d829a058a012c24d009d006600c8051022e007c02b8fdb199206e402680850196057403c823106fa47ac0878024810b014408b804d037233240ae8c35003e2ca405e8c2504620df48f58c2f004a12f48ae8b9280f3029c0658b26809b06e402881171992312c00f8cef009a08c41be91eb187a009425e915d172d015e00c8051022e003c0ae8037806e2cbc0668c328033015c03c81330146171400c813303224b7c0c6861705e500660438051022e021403c814d0032055410a80e30e8203c4075822b015e02c2042c079010e014408b801f0156015c0aa8133029a059400280f101d6021410a88f1045501e60288117010e007c0798fdb242204cc05185c30b8a1704003846f06fa042442f8155031205142ac406ba5a6445c222841d0139014609b8153026a184406b85c500a201ac04382f119360924075818e80d7051c0c7405182a604dc028814701ed014606b85c5026a18440a9808705e20bcc64d818d009e08b40318128809f01440fd40319842168c61140299832034460e4019a3be02c400c822704420b2c0588019001e08842c8802903da00b60688c248053164406a801306b2320200ec133018e45cc027806a802301a404d89e0800b001400f8079028900160028245003a00a40168447017e02d46be4005800a) (ReplayFast.packedGroup 5 0x1849699117003a006c62b800504121114000842102223d7c072807680370034005814d13c2006c00e800d1866027c4ea401d8012003c005814d25a6003488b80871406007400889e108fa27c200ec00d010e280c005814d027a183c004800f087a3bcc00f806125a6445c62b8005088a108408880e50082312c04d8a22802f002c0a68087027a183c004800f087a3bcc00f800d00c24b4c88b8101002e03f462b8005041211140008421022203946258f5f0136048200bc00d0202021c0348c33013e00ba006c087002e00bc00b800b029a021c50d8017001a021c4f48017010e00640498baf035222da00bc00b029a00745108017001a00644f78093175e06a445e401d810e0024005814d001a04f4307801f0032003c21e8021003a3b3c779861111b627ac4ec803f0142044c10680711f06218c019807522810086083891c802f002c0a680090041002e00480870016005c09f802f0043023c00680fd01f6007609580930a3a13a427680390905005e0058009001e021c080801d25a6445c00b812100f6026c23e40178012003c00e92d30016040404f80230b16009400b80ef088a10840108c80804b0024007801d004d008e00e800b02020264510401d80160404004800f0032021c09980a30b86170400e80c50166031c9088025033e06740148023011d00a60058009001e021c06c81151afa227464d837d0ea211bc03480fc803b056c0158137002e0884004800f01de04cc05185c10016040400c808700f6036400e81150052059c20f9130805704dc00b82210012003c0778133014617040058101010e006401180830052108420f80fe805304cc9088441012200f2011c16d023a10c401a401d89d213cc0238024802f002c00c8ff123ea0372005c009001e0064005814702ce0224908813f004a067c00b8e050039005e00c800b028e0024007816724220224012813f033e3814004800f0016051c0b3814f044e00649088089004a04fc0118d8122b204cc05185c30882015400b806d010e37bc2e088250b0600ec14281690052052c0438001005a00ac3388bcd182a2d7a016c359187100ae0538b71172211dc02d40298012478400740238016051c004800f02ce484404481330146170c00c813f00aa02341738140803b006400581470012003c0b38089088204cc036813f0cb206aa00bc37d011a0b9c025400b803e005c006810d002e04e43088009001e04fc969812b003a107c24185cb00150076004800f003228e4067802a802f00240078019002e033c00e8023197200aa011c009001e0074077808700ea00a40118cc70266046c2e185c1005a11bc1be889d00e6)) (q (ReplayFast.packedGroup 3 0x4600a89d48007000408b80d70b8604d430780e1023205cc004800f0032021c00889d5000611bc00a82af1db238141dd8bb318a23d947f882f68023000408b80d70b8a04d430880e1023205cc004800f000a2784005800d18a2107c40d400d93de03f47ac8938801713bc4f740058002045c070811902e600240078003055e3b6470280db01290006004800f00160534969800d222e021c0008463000a280c0088c4b145a13bc50d400580020034005814d000a288485980131411001600080170012003c005814d010e006400f858b0042024c627822f03fe276a000c00b029a04f43078009001e10f4779801f001a) (ReplayFast.packedGroup 1 0x40018463000d000600184630002006400f807f1b9e47ac0008117218d000e000811701c204640b98009001e021c0018c4d002200144f0800b0019))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27145 : (runProg 6 (evenMask 217) (s27145,get4 s27145 0) p27145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h74 h78 h84 h92 h93 h99 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27145 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4670 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z938 u20 20),(R Z5801 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1974 u118 118),(R (R Z7649 u28 28) u92 92),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3102⟩,⟨⟨Z189,(R Z4888 u127 127),Z189,Z189⟩,⟨(R u71 Z1169 71),Z6358,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2234,(R (R Z7829 u99 99) u108 108),Z2234,Z2234⟩,Z3495⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z5303 u22 22) u53 53),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u126 Z1539 126),(R Z6694 u108 108),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2434,Z3757⟩,⟨⟨(R u7 Z716 7),(R Z5643 u53 53),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,(R Z7261 u108 108),Z1773,Z1773⟩,(R (R Z2766 u118 118) u125 125),(R Z4270 u38 38)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4744 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1006 84),(R (R (R Z5842 u50 50) u114 114) u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2013 71),(R (R Z7739 u28 28) u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z292,(R (R (R Z4996 u50 50) u78 78) u114 114),Z292,Z292⟩,⟨Z1235,Z6438,Z1235,Z1235⟩,Z2252,Z3569⟩,⟨⟨(R (R u74 Z489 74) u78 78),(R (R (R Z5404 u50 50) u53 53) u114 114),(R (R u74 Z489 74) u78 78),(R (R u74 Z489 74) u78 78)⟩,⟨(R Z1604 u127 127),(R (R Z6829 u28 28) u92 92),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R Z2478 u46 46) u64 64),Z3866⟩,⟨⟨Z758,(R (R Z5681 u50 50) u114 114),Z758,Z758⟩,⟨Z1828,(R (R Z7413 u28 28) u92 92),Z1828,Z1828⟩,(R u56 (R u54 Z2882 54) 56),(R (R Z4348 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4807 u50 50) u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1058 93),Z5978,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2079 u120 120),(R (R Z7757 u28 28) u92 92),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3355⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5216 u22 22) u50 50) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z6526,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,(R (R Z2318 u46 46) u61 61),Z3644⟩,⟨⟨Z540,(R (R Z5475 u50 50) u114 114),Z540,Z540⟩,⟨(R Z1655 u92 92),(R Z6867 u99 99),(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u121 Z2550 121),Z4010⟩,⟨⟨Z803,(R (R (R Z5732 u38 38) u50 50) u114 114),Z803,Z803⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z7483 u108 108),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,(R u121 Z2955 121),(R (R Z4492 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1128 u118 118),Z6090,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2128 121),Z7788,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3427⟩,⟨⟨(R u7 Z344 7),(R (R Z5276 u22 22) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1391 u92 92),(R Z6602 u99 99),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u126 Z2382 126),Z3713⟩,⟨⟨Z599,(R (R (R Z5602 u38 38) u50 50) u114 114),Z599,Z599⟩,⟨(R Z1734 u38 38),(R (R Z6999 u28 28) u92 92),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2663 u99 99),(R Z4095 u78 78)⟩,⟨⟨(R u65 Z851 65),(R (R Z5768 u50 50) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1909,(R (R Z7594 u28 28) u92 92),Z1909,Z1909⟩,(R u57 Z3030 57),(R Z4587 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4679 u50 50) u53 53) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z945 84),(R (R (R Z5806 u50 50) u114 114) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1981 7),(R (R (R Z7693 u28 28) u92 92) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3121 u92 92) u108 108)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4893 u50 50) u114 114) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),Z6378,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z7843 u108 108),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3503⟩,⟨⟨(R u65 Z428 65),(R (R Z5312 u22 22) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1559,Z6710,Z1559,Z1559⟩,Z2449,Z3762⟩,⟨⟨(R u7 Z723 7),(R Z5661 u38 38),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,(R Z7287 u108 108),Z1790,Z1790⟩,Z2825,(R (R Z4289 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4750 u78 78) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1015 84),(R (R (R Z5853 u50 50) u53 53) u114 114),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2030,(R (R (R Z7744 u28 28) u92 92) u108 108),Z2030,Z2030⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R Z297 u78 78),(R Z5019 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u121 Z1265 121),Z6462,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2256,Z3609⟩,⟨⟨Z493,Z5438,Z493,Z493⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z6841 u28 28) u92 92) u99 99),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2489,Z3881⟩,⟨⟨Z774,Z5691,Z774,Z774⟩,⟨Z1832,(R (R (R Z7446 u28 28) u92 92) u99 99),Z1832,Z1832⟩,(R u56 (R u54 Z2890 54) 56),Z4421⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4833,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,Z5998,Z1103,Z1103⟩,⟨Z2083,(R (R Z7762 u28 28) u92 92),Z2083,Z2083⟩,Z3373⟩,⟨⟨(R u71 Z332 71),(R Z5248 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,(R (R (R Z6542 u28 28) u92 92) u99 99),Z1341,Z1341⟩,Z2325,Z3651⟩,⟨⟨Z545,(R (R Z5488 u50 50) u114 114),Z545,Z545⟩,⟨Z1659,(R Z6878 u108 108),Z1659,Z1659⟩,Z2619,Z4030⟩,⟨⟨(R Z807 u78 78),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u114 114),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R (R Z7524 u28 28) u92 92) u99 99),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,(R u121 Z2962 121),(R Z4518 u38 38)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4867 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1137 7),Z6222,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R Z7799 u99 99) u108 108),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,Z3445⟩,⟨⟨(R u71 Z364 71),(R (R Z5284 u22 22) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u93 Z1481 93),(R Z6630 u99 99),(R u93 Z1481 93),(R u93 Z1481 93)⟩,Z2401,Z3727⟩,⟨⟨(R u93 Z644 93),(R (R Z5619 u50 50) u114 114),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1743,Z7199,Z1743,Z1743⟩,(R u56 Z2671 56),(R Z4191 u22 22)⟩,⟨⟨Z859,(R (R Z5774 u50 50) u114 114),Z859,Z859⟩,⟨Z1920,Z7603,Z1920,Z1920⟩,(R u121 Z3046 121),(R (R Z4600 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4688 u50 50) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z952 84),(R (R Z5823 u50 50) u114 114),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1990 7),(R Z7723 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R Z4931 u22 22) u50 50) u78 78) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1203 u20 20) u22 22),Z6398,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2244,Z7848,Z2244,Z2244⟩,Z3519⟩,⟨⟨(R u74 Z470 74),(R (R Z5357 u50 50) u114 114),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R Z1579 u29 29),(R (R Z6754 u28 28) u92 92),(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R Z2453 u127 127),Z3837⟩,⟨⟨(R u71 Z739 71),Z5670,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1820,(R (R Z7354 u28 28) u92 92),Z1820,Z1820⟩,(R (R Z2872 u120 120) u127 127),Z4306⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4775 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R (R (R Z5859 u50 50) u53 53) u114 114) u127 127),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2058,(R (R (R Z7749 u28 28) u92 92) u99 99),Z2058,Z2058⟩,Z3320⟩,⟨⟨(R u71 Z319 71),(R Z5037 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6486,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2260,Z3615⟩,⟨⟨Z518,(R Z5453 u127 127),Z518,Z518⟩,⟨Z1635,(R (R Z6845 u28 28) u92 92),Z1635,Z1635⟩,(R Z2502 u108 108),Z3886⟩,⟨⟨Z780,(R (R Z5696 u50 50) u114 114),Z780,Z780⟩,⟨Z1836,(R (R Z7450 u28 28) u92 92),Z1836,Z1836⟩,(R u57 Z2940 57),Z4443⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4840,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1110,Z6018,Z1110,Z1110⟩,⟨(R u121 Z2112 121),(R (R Z7766 u28 28) u92 92),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3384⟩,⟨⟨(R u7 Z336 7),(R (R Z5257 u22 22) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1365 u28 28),(R (R Z6558 u28 28) u92 92),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2339,Z3689⟩,⟨⟨Z555,(R (R (R Z5495 u50 50) u53 53) u114 114),Z555,Z555⟩,⟨(R u65 Z1692 65),(R (R Z6961 u28 28) u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2640,(R Z4058 u78 78)⟩,⟨⟨(R u1 Z814 1),Z5753,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z7568 u28 28) u92 92),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4550 u38 38) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4874,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1146 7),Z6306,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,Z7810,Z2189,Z2189⟩,Z3456⟩,⟨⟨(R u71 Z368 71),(R (R Z5291 u22 22) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z6650 u99 99),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,Z2409,Z3735⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5632 u50 50) u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1756,(R (R Z7249 u28 28) u92 92),Z1756,Z1756⟩,Z2700,(R (R (R Z4231 u22 22) u50 50) u114 114)⟩,⟨⟨(R u84 Z891 84),(R Z5782 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1954,(R Z7616 u99 99),Z1954,Z1954⟩,(R u121 Z3059 121),(R Z4619 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4716 u53 53),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z999 84),(R Z5837 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1996 7),(R (R (R Z7734 u28 28) u92 92) u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4985 u50 50) u78 78) u114 114),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1220 84),Z6418,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2248,Z3550⟩,⟨⟨(R u74 Z482 74),(R (R Z5384 u50 50) u114 114),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1584,Z6777,Z1584,Z1584⟩,Z2463,Z3860⟩,⟨⟨(R u71 Z746 71),(R (R Z5674 u50 50) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1824,(R (R Z7359 u28 28) u92 92),Z1824,Z1824⟩,(R (R Z2876 u120 120) u127 127),Z4330⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4782 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5871 u53 53) u127 127),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2071,(R (R (R Z7753 u28 28) u92 92) u99 99),Z2071,Z2071⟩,Z3341⟩,⟨⟨(R u71 Z324 71),(R (R (R (R Z5043 u50 50) u53 53) u78 78) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6502,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2267,Z3632⟩,⟨⟨Z526,(R (R Z5467 u50 50) u114 114),Z526,Z526⟩,⟨Z1646,(R Z6859 u108 108),Z1646,Z1646⟩,Z2507,Z3986⟩,⟨⟨Z791,(R Z5718 u38 38),Z791,Z791⟩,⟨Z1856,(R Z7457 u108 108),Z1856,Z1856⟩,(R u121 Z2949 121),(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4848 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1124 u118 118),Z6058,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2121 121),(R Z7779 u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3390⟩,⟨⟨(R u7 Z340 7),(R Z5270 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1386,(R Z6574 u99 99),Z1386,Z1386⟩,(R Z2346 u125 125),Z3696⟩,⟨⟨(R u74 Z574 74),(R Z5504 u53 53),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u65 Z1704 65),(R (R Z6992 u28 28) u92 92),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2657,(R Z4071 u78 78)⟩,⟨⟨(R u65 Z843 65),(R Z5760 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1900,(R (R (R Z7590 u28 28) u92 92) u99 99),Z1900,Z1900⟩,(R u57 Z3020 57),(R (R Z4567 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4882 u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u71 Z1161 71),Z6338,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2204,(R (R Z7823 u99 99) u108 108),Z2204,Z2204⟩,Z3472⟩,⟨⟨Z387,(R (R (R Z5298 u22 22) u50 50) u114 114),Z387,Z387⟩,⟨(R (R u93 Z1499 93) u125 125),Z6678,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2428,Z3750⟩,⟨⟨(R u7 Z707 7),(R (R Z5638 u50 50) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1762 u114 114),(R (R Z7254 u28 28) u92 92),(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R (R Z2713 u114 114) u120 120),Z4254⟩,⟨⟨(R u84 Z904 84),Z5794,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1965,(R Z7628 u108 108),Z1965,Z1965⟩,(R (R Z3092 u58 58) u64 64),(R Z4647 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4674 u50 50) u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),(R (R Z5802 u50 50) u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1975 u118 118),(R (R Z7689 u28 28) u92 92),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R Z3118 u108 108)⟩,⟨⟨Z194,(R (R Z4889 u50 50) u114 114),Z194,Z194⟩,⟨(R u71 Z1171 71),(R (R Z6362 u28 28) u92 92),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z7832 u99 99),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3498⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z5306 u22 22) u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u126 Z1541 126),(R Z6698 u108 108),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2438,Z3758⟩,⟨⟨(R u7 Z719 7),(R Z5646 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,(R (R Z7274 u99 99) u108 108),Z1787,Z1787⟩,(R (R Z2767 u118 118) u125 125),Z4274⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4745 u50 50) u78 78) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1008 84),(R Z5843 u53 53),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2018 71),(R (R Z7740 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z294 u78 78),(R Z5000 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 Z1239 57),Z6442,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2253,Z3570⟩,⟨⟨(R u74 Z490 74),(R (R Z5406 u50 50) u114 114),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1606,(R Z6835 u108 108),Z1606,Z1606⟩,(R (R Z2480 u46 46) u64 64),Z3868⟩,⟨⟨Z768,(R Z5686 u127 127),Z768,Z768⟩,⟨Z1829,(R (R Z7434 u28 28) u92 92),Z1829,Z1829⟩,(R u56 Z2884 56),Z4350⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4829,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1064 93),Z5986,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z2080 u120 120),(R (R (R Z7759 u28 28) u92 92) u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3357⟩,⟨⟨(R u71 Z329 71),(R Z5217 u22 22),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u74 Z1322 74),Z6530,(R u74 Z1322 74),(R u74 Z1322 74)⟩,(R (R Z2319 u46 46) u61 61),Z3645⟩,⟨⟨Z541,(R Z5480 u127 127),Z541,Z541⟩,⟨Z1656,Z6872,Z1656,Z1656⟩,(R u121 Z2551 121),Z4014⟩,⟨⟨Z804,(R Z5736 u38 38),Z804,Z804⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z7484 u108 108),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,(R u121 Z2956 121),Z4506⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4862 u50 50) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,Z6094,Z1129,Z1129⟩,⟨Z2136,(R Z7791 u108 108),Z2136,Z2136⟩,Z3428⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5279 u22 22) u50 50) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1392 u92 92),(R Z6614 u108 108),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u126 Z2386 126),Z3715⟩,⟨⟨(R Z625 u29 29),Z5608,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z7031 u108 108),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R Z2664 u99 99),(R (R (R Z4099 u50 50) u78 78) u114 114)⟩,⟨⟨(R u65 Z853 65),Z5769,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1911,(R (R Z7595 u28 28) u92 92),Z1911,Z1911⟩,(R u57 Z3031 57),Z4590⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4680 u50 50) u53 53) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z947 84),(R Z5810 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1984 7),(R (R Z7694 u28 28) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3123 u92 92) u108 108)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4897 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R Z6386 u108 108),Z1182,Z1182⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z7844 u108 108),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3505⟩,⟨⟨(R u65 Z430 65),(R (R Z5321 u50 50) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1560,(R (R Z6721 u28 28) u92 92),Z1560,Z1560⟩,(R Z2450 u127 127),Z3763⟩,⟨⟨(R u7 Z725 7),Z5663,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,(R Z7288 u108 108),Z1791,Z1791⟩,(R u56 Z2830 56),(R (R Z4290 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4771 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5855 u50 50) u114 114),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u56 Z2047 56),(R (R Z7746 u28 28) u92 92),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3317⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5023 u50 50) u78 78) u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z6466 u99 99),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,Z2257,Z3611⟩,⟨⟨Z503,Z5447,Z503,Z503⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z6842 u28 28) u92 92),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2495,Z3882⟩,⟨⟨Z777,(R Z5692 u127 127),Z777,Z777⟩,⟨Z1833,(R (R Z7447 u28 28) u92 92),Z1833,Z1833⟩,(R u56 (R u54 Z2891 54) 56),Z4434⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4836,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1105,(R Z6002 u99 99),Z1105,Z1105⟩,⟨(R u57 Z2086 57),(R (R (R Z7763 u28 28) u92 92) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3375⟩,⟨⟨(R u71 Z333 71),(R Z5251 u22 22),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1358,(R (R Z6546 u28 28) u92 92),Z1358,Z1358⟩,Z2332,Z3654⟩,⟨⟨Z546,Z5489,Z546,Z546⟩,⟨(R u1 Z1663 1),(R Z6879 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2620,Z4042⟩,⟨⟨(R Z808 u78 78),(R (R (R Z5741 u38 38) u50 50) u114 114),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1870 u108 108),(R (R Z7526 u28 28) u92 92),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u121 Z2963 121),(R (R (R Z4530 u38 38) u50 50) u114 114)⟩⟩,⟨⟨⟨Z163,Z4868,Z163,Z163⟩,⟨(R u7 Z1139 7),Z6226,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u74 Z2171 74),(R Z7801 u99 99),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3451⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5286 u22 22) u50 50) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u93 Z1485 93),(R (R Z6638 u99 99) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2402,Z3729⟩,⟨⟨(R Z647 u78 78),Z5623,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1749,(R (R Z7217 u28 28) u92 92),Z1749,Z1749⟩,(R u56 Z2672 56),(R (R Z4212 u22 22) u38 38)⟩,⟨⟨Z864,(R (R (R Z5775 u50 50) u53 53) u114 114),Z864,Z864⟩,⟨Z1921,Z7604,Z1921,Z1921⟩,(R u121 Z3047 121),Z4602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4690 u50 50) u114 114) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,(R (R (R Z5824 u50 50) u53 53) u114 114),Z958,Z958⟩,⟨(R u7 Z1992 7),(R Z7728 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4946 u50 50) u78 78) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1209 84),Z6402,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2245,(R Z7849 u108 108),Z2245,Z2245⟩,Z3524⟩,⟨⟨(R u74 Z476 74),(R Z5364 u38 38),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u93 Z1580 93),(R Z6760 u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2454,Z3854⟩,⟨⟨(R u71 Z740 71),(R Z5671 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1821,(R (R (R Z7355 u28 28) u92 92) u99 99),Z1821,Z1821⟩,(R (R Z2873 u120 120) u127 127),(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4777 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R (R Z5862 u50 50) u114 114) u127 127),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z2061,(R (R (R (R Z7750 u28 28) u92 92) u99 99) u108 108),Z2061,Z2061⟩,Z3326⟩,⟨⟨(R u71 Z320 71),(R Z5040 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),Z6490,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2261,Z3616⟩,⟨⟨Z522,(R (R (R Z5458 u38 38) u50 50) u114 114),Z522,Z522⟩,⟨Z1640,(R (R Z6846 u28 28) u92 92),Z1640,Z1640⟩,(R Z2503 u108 108),Z3939⟩,⟨⟨Z782,(R (R (R Z5697 u50 50) u114 114) u127 127),Z782,Z782⟩,⟨Z1837,(R (R Z7451 u28 28) u92 92),Z1837,Z1837⟩,(R u57 Z2941 57),(R (R Z4446 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4842,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1114,Z6022,Z1114,Z1114⟩,⟨(R u121 Z2115 121),(R (R Z7767 u28 28) u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3385⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z5262 u22 22) u38 38) u50 50) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1379,(R (R Z6562 u28 28) u92 92),Z1379,Z1379⟩,(R Z2342 u125 125),Z3690⟩,⟨⟨Z564,(R (R Z5497 u50 50) u114 114),Z564,Z564⟩,⟨(R u65 Z1694 65),Z6965,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2644,(R Z4059 u78 78)⟩,⟨⟨(R u1 Z817 1),Z5754,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1897 u53 53),(R (R Z7578 u28 28) u92 92),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u126 (R u121 Z2998 121) 126),Z4554⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4875 u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1148 7),(R (R Z6310 u28 28) u92 92),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,(R Z7812 u108 108),Z2194,Z2194⟩,Z3458⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5292 u22 22) u50 50) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z6658 u108 108),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,Z2413,Z3737⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z5633,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R Z1759 u114 114),(R (R (R Z7250 u28 28) u92 92) u99 99),(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u84 Z2701 84),(R (R (R Z4232 u22 22) u50 50) u114 114)⟩,⟨⟨(R u84 Z892 84),(R Z5788 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1957,(R Z7623 u108 108),Z1957,Z1957⟩,(R u121 Z3060 121),(R (R Z4627 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4730 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1000 84),(R (R Z5838 u50 50) u114 114),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1997 7),(R (R Z7736 u28 28) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3231⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4986 u78 78),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1222,(R Z6422 u99 99),Z1222,Z1222⟩,Z2249,Z3563⟩,⟨⟨(R u74 Z486 74),(R (R Z5391 u50 50) u114 114),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1585,(R (R Z6783 u28 28) u92 92),Z1585,Z1585⟩,Z2472,Z3861⟩,⟨⟨(R u71 Z748 71),Z5678,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,(R Z7388 u108 108),Z1825,Z1825⟩,(R Z2877 u127 127),Z4334⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4783 u22 22) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1053,Z5954,Z1053,Z1053⟩,⟨Z2074,(R (R Z7754 u28 28) u92 92),Z2074,Z2074⟩,Z3351⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5045 u50 50) u78 78) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1288,(R Z6506 u99 99),Z1288,Z1288⟩,Z2295,Z3633⟩,⟨⟨Z529,Z5471,Z529,Z529⟩,⟨Z1652,Z6861,Z1652,Z1652⟩,(R u121 Z2544 121),Z3990⟩,⟨⟨Z794,(R (R (R Z5719 u38 38) u50 50) u114 114),Z794,Z794⟩,⟨Z1857,Z7458,Z1857,Z1857⟩,(R u121 Z2951 121),Z4474⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4852 u38 38),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1125 u118 118),(R (R Z6062 u28 28) u92 92),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2123 121),(R Z7780 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3422⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5271 u22 22) u50 50) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1388 u92 92),(R Z6586 u108 108),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R Z2347 u125 125),Z3707⟩,⟨⟨Z577,Z5588,Z577,Z577⟩,⟨(R Z1706 u99 99),(R (R (R Z6994 u28 28) u92 92) u99 99),(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R Z2660 u99 99),(R (R Z4079 u38 38) u78 78)⟩,⟨⟨(R u65 Z845 65),Z5761,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1902,(R (R Z7591 u28 28) u92 92),Z1902,Z1902⟩,(R u57 Z3021 57),(R (R Z4568 u50 50) u114 114)⟩⟩,⟨⟨⟨Z185,(R (R Z4883 u50 50) u114 114),Z185,Z185⟩,⟨(R u71 Z1163 71),Z6342,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,(R Z7825 u99 99),Z2207,Z2207⟩,Z3475⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6682,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,Z2429,Z3753⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5639 u50 50) u53 53) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1763 u114 114),(R (R Z7255 u28 28) u92 92),(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2758,Z4255⟩,⟨⟨(R Z915 u114 114),(R Z5795 u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1968,(R (R (R Z7645 u28 28) u92 92) u99 99),Z1968,Z1968⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4650 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4675 u50 50) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z942 u20 20),(R (R (R Z5803 u50 50) u53 53) u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1976 u118 118),(R (R (R Z7690 u28 28) u92 92) u99 99),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R Z3119 u92 92)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4890 u50 50) u53 53) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),Z6370,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2237 u99 99) u108 108),Z7835,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3500⟩,⟨⟨(R u65 Z424 65),(R (R Z5308 u22 22) u53 53),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1544 126),Z6702,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2440,Z3759⟩,⟨⟨(R u7 Z720 7),(R (R Z5649 u53 53) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R Z7276 u99 99),Z1788,Z1788⟩,(R (R Z2769 u118 118) u125 125),Z4278⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4746 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1009 84),(R Z5846 u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2019 71),(R (R (R Z7741 u28 28) u92 92) u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z295 u78 78),(R (R (R (R Z5006 u38 38) u50 50) u78 78) u114 114),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 Z1244 57),Z6446,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2254,Z3572⟩,⟨⟨(R (R u74 Z491 74) u78 78),(R (R (R Z5407 u50 50) u114 114) u127 127),(R (R u74 Z491 74) u78 78),(R (R u74 Z491 74) u78 78)⟩,⟨Z1614,(R (R Z6839 u28 28) u92 92),Z1614,Z1614⟩,Z2482,Z3875⟩,⟨⟨Z770,(R (R Z5687 u50 50) u114 114),Z770,Z770⟩,⟨Z1830,(R (R Z7444 u28 28) u92 92),Z1830,Z1830⟩,(R u56 Z2885 56),Z4362⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4831,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u93 Z1067 93),(R (R Z5990 u28 28) u92 92),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2081 u120 120),(R (R Z7760 u28 28) u92 92),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3359⟩,⟨⟨(R u71 Z330 71),(R Z5240 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u74 Z1331 74),(R (R Z6534 u28 28) u92 92),(R u74 Z1331 74),(R u74 Z1331 74)⟩,(R (R Z2320 u46 46) u61 61),Z3647⟩,⟨⟨Z543,(R (R Z5482 u50 50) u114 114),Z543,Z543⟩,⟨(R Z1657 u92 92),(R Z6874 u108 108),(R Z1657 u92 92),(R Z1657 u92 92)⟩,(R Z2556 u114 114),Z4018⟩,⟨⟨(R Z805 u78 78),(R (R Z5737 u38 38) u127 127),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1867 u99 99),Z7486,(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u121 Z2957 121),(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4863,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),Z6190,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z7796,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,Z3430⟩,⟨⟨(R u71 Z362 71),(R Z5280 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1393,Z6622,Z1393,Z1393⟩,(R u126 Z2388 126),Z3716⟩,⟨⟨(R u93 Z637 93),(R (R Z5611 u50 50) u114 114),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1739,(R (R Z7178 u28 28) u92 92),Z1739,Z1739⟩,(R Z2665 u99 99),(R (R Z4107 u53 53) u78 78)⟩,⟨⟨(R u65 Z854 65),Z5772,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1914,(R (R Z7596 u28 28) u92 92),Z1914,Z1914⟩,(R u57 Z3032 57),Z4594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4686 u50 50) u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z948 84),(R (R Z5817 u50 50) u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1986 7),(R (R Z7695 u28 28) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4924 u22 22) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 Z1191 56),Z6390,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2241 u99 99),(R Z7845 u108 108),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3506⟩,⟨⟨(R u65 Z431 65),(R (R Z5346 u50 50) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1571,(R Z6727 u108 108),Z1571,Z1571⟩,(R Z2451 u127 127),Z3823⟩,⟨⟨(R u71 Z733 71),Z5665,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1818,Z7290,Z1818,Z1818⟩,Z2863,(R (R Z4291 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4772 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R (R Z5856 u50 50) u114 114) u127 127),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R Z2052 u38 38),(R (R Z7747 u28 28) u92 92),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3318⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5030 u50 50) u78 78) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1270 121),Z6470,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2258,Z3613⟩,⟨⟨Z514,(R (R Z5448 u50 50) u114 114),Z514,Z514⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6843 u28 28) u92 92),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2500,Z3883⟩,⟨⟨Z778,(R (R Z5693 u50 50) u114 114),Z778,Z778⟩,⟨Z1834,(R (R Z7448 u28 28) u92 92),Z1834,Z1834⟩,(R u56 (R u54 Z2894 54) 56),Z4439⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4837 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,Z6006,Z1107,Z1107⟩,⟨(R u57 Z2089 57),(R (R (R Z7764 u28 28) u92 92) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3380⟩,⟨⟨Z334,(R (R (R Z5252 u22 22) u50 50) u114 114),Z334,Z334⟩,⟨(R Z1363 u28 28),(R (R Z6550 u28 28) u92 92),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2334,Z3661⟩,⟨⟨Z551,Z5492,Z551,Z551⟩,⟨(R u1 Z1666 1),Z6881,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2623,(R Z4046 u127 127)⟩,⟨⟨Z809,(R (R (R (R Z5742 u38 38) u50 50) u114 114) u127 127),Z809,Z809⟩,⟨Z1871,(R (R (R Z7527 u28 28) u92 92) u108 108),Z1871,Z1871⟩,(R (R u121 Z2964 121) u125 125),(R (R (R Z4531 u38 38) u50 50) u114 114)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4869,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1141 7),Z6282,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u74 Z2180 74),Z7806,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3452⟩,⟨⟨(R u71 Z366 71),(R (R Z5288 u22 22) u53 53),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u93 Z1487 93),(R Z6642 u99 99),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2404,Z3732⟩,⟨⟨Z654,(R (R Z5626 u50 50) u114 114),Z654,Z654⟩,⟨Z1751,(R (R Z7238 u28 28) u92 92),Z1751,Z1751⟩,Z2674,(R Z4214 u22 22)⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z5777 u50 50) u114 114),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1923,Z7610,Z1923,Z1923⟩,(R u121 Z3048 121),Z4614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4691 u50 50) u114 114) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R (R Z5826 u50 50) u114 114),Z969,Z969⟩,⟨(R u7 Z1993 7),(R Z7729 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3206 126)⟩,⟨⟨Z247,(R (R (R Z4960 u50 50) u78 78) u114 114),Z247,Z247⟩,⟨(R u84 Z1213 84),Z6406,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2246,(R Z7851 u108 108),Z2246,Z2246⟩,Z3545⟩,⟨⟨(R u74 Z480 74),(R (R (R Z5367 u38 38) u50 50) u114 114),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u93 Z1581 93),(R (R Z6769 u28 28) u92 92),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2459,Z3858⟩,⟨⟨(R u71 Z742 71),Z5672,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,(R (R Z7357 u28 28) u92 92),Z1822,Z1822⟩,(R Z2874 u120 120),(R Z4311 u127 127)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4778 u22 22) u50 50) u114 114),Z35,Z35⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5864 u53 53),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z2067,(R (R (R Z7751 u28 28) u92 92) u99 99),Z2067,Z2067⟩,Z3333⟩,⟨⟨(R u71 Z321 71),(R (R Z5041 u78 78) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R (R Z6494 u28 28) u92 92),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2262,Z3619⟩,⟨⟨Z523,Z5464,Z523,Z523⟩,⟨Z1641,(R Z6856 u99 99),Z1641,Z1641⟩,(R Z2505 u108 108),(R Z3974 u78 78)⟩,⟨⟨Z783,(R (R (R Z5711 u38 38) u50 50) u114 114),Z783,Z783⟩,⟨Z1838,(R (R Z7452 u28 28) u92 92),Z1838,Z1838⟩,(R u57 Z2947 57),(R (R Z4447 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4843 u50 50) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1116,Z6026,Z1116,Z1116⟩,⟨(R u121 Z2117 121),(R (R Z7768 u28 28) u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3386⟩,⟨⟨(R u7 Z338 7),(R (R Z5266 u22 22) u38 38),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1384,(R (R Z6566 u28 28) u92 92),Z1384,Z1384⟩,(R Z2344 u125 125),Z3691⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R (R Z5498 u50 50) u114 114) u127 127),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R u65 Z1695 65),(R (R Z6982 u28 28) u92 92),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2646,(R Z4062 u78 78)⟩,⟨⟨(R u1 Z823 1),(R (R Z5755 u50 50) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1898,(R (R Z7588 u28 28) u92 92),Z1898,Z1898⟩,Z3018,Z4562⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4876,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1149 7),Z6330,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2196,(R Z7813 u108 108),Z2196,Z2196⟩,Z3469⟩,⟨⟨(R u71 Z370 71),(R Z5296 u22 22),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6662,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,Z2423,Z3739⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),Z5636,(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1760,(R (R Z7252 u28 28) u92 92),Z1760,Z1760⟩,(R u84 Z2702 84),(R (R Z4240 u22 22) u53 53)⟩,⟨⟨(R u84 Z901 84),(R (R Z5790 u50 50) u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1961,Z7625,Z1961,Z1961⟩,(R Z3069 u127 127),Z4642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4734 u22 22) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1002 84),(R (R (R Z5839 u50 50) u53 53) u114 114),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2007 71),(R (R (R Z7737 u28 28) u92 92) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4989 u78 78),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u84 Z1225 84),Z6426,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2250,Z3564⟩,⟨⟨(R (R u74 Z487 74) u78 78),(R (R Z5397 u50 50) u114 114),(R (R u74 Z487 74) u78 78),(R (R u74 Z487 74) u78 78)⟩,⟨(R u93 Z1590 93),(R (R Z6808 u28 28) u92 92),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2475 u46 46) u64 64),Z3863⟩,⟨⟨(R u71 Z749 71),(R Z5679 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1826,(R Z7392 u108 108),Z1826,Z1826⟩,(R u56 (R u54 Z2879 54) 56),(R (R Z4346 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4793 u50 50) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1054 93),Z5970,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2077 u120 120),(R (R (R Z7755 u28 28) u92 92) u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3352⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z5046 u50 50) u78 78) u114 114) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6518 u108 108),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2310,Z3641⟩,⟨⟨Z535,(R Z5472 u127 127),Z535,Z535⟩,⟨(R Z1653 u92 92),(R Z6864 u99 99),(R Z1653 u92 92),(R Z1653 u92 92)⟩,(R u121 Z2547 121),Z3997⟩,⟨⟨Z801,(R Z5725 u38 38),Z801,Z801⟩,⟨Z1860,(R Z7472 u99 99),Z1860,Z1860⟩,(R u121 Z2952 121),Z4478⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4853 u38 38) u50 50) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1126 u118 118),Z6070,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2125 121),(R Z7781 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3424⟩,⟨⟨(R u7 Z342 7),(R Z5272 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1389 u92 92),Z6590,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u126 Z2377 126),Z3708⟩,⟨⟨(R u74 Z583 74),Z5589,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1712,(R (R Z6996 u28 28) u92 92),Z1712,Z1712⟩,Z2661,(R Z4086 u78 78)⟩,⟨⟨(R u65 Z847 65),(R (R Z5762 u50 50) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1903,(R (R Z7592 u28 28) u92 92),Z1903,Z1903⟩,(R u57 Z3022 57),Z4582⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4884,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1165 71),Z6350,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2212,(R (R Z7827 u99 99) u108 108),Z2212,Z2212⟩,Z3489⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R (R Z5301 u22 22) u50 50) u114 114),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6686,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,Z2431,Z3754⟩,⟨⟨(R u7 Z713 7),(R (R Z5641 u50 50) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1764 u114 114),(R (R Z7256 u28 28) u92 92),(R Z1764 u114 114),(R Z1764 u114 114)⟩,Z2761,Z4262⟩,⟨⟨Z917,(R (R Z5796 u50 50) u114 114),Z917,Z917⟩,⟨(R Z1971 u118 118),(R (R Z7647 u28 28) u92 92),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4651 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4676 u50 50) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z944 84),(R (R Z5805 u50 50) u114 114),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1977,(R (R Z7692 u28 28) u92 92),Z1977,Z1977⟩,(R (R Z3120 u92 92) u108 108)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4892 u50 50) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R Z6374 u99 99),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2238 u108 108),(R Z7838 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3501⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5309 u22 22) u53 53) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,Z6706,Z1553,Z1553⟩,(R Z2448 u127 127),Z3760⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5657 u38 38) u50 50) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1789,(R Z7283 u108 108),Z1789,Z1789⟩,(R (R Z2770 u118 118) u125 125),Z4279⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4749 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1012 84),(R Z5848 u53 53),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2023 71),(R (R Z7743 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3306 126)⟩,⟨⟨Z296,(R (R (R Z5015 u50 50) u78 78) u114 114),Z296,Z296⟩,⟨(R u57 Z1245 57),(R (R Z6454 u28 28) u92 92),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2255,Z3575⟩,⟨⟨(R (R u74 Z492 74) u78 78),(R (R Z5437 u50 50) u114 114),(R (R u74 Z492 74) u78 78),(R (R u74 Z492 74) u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6840 u28 28) u92 92),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2488,Z3880⟩,⟨⟨Z771,(R Z5689 u53 53),Z771,Z771⟩,⟨Z1831,(R (R Z7445 u28 28) u92 92),Z1831,Z1831⟩,(R u56 Z2888 56),(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4832 u50 50) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1072,Z5994,Z1072,Z1072⟩,⟨(R Z2082 u120 120),(R (R Z7761 u28 28) u92 92),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3372⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5241 u22 22) u50 50) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1336 u92 92),(R (R Z6538 u28 28) u92 92),(R Z1336 u92 92),(R Z1336 u92 92)⟩,(R Z2321 u61 61),Z3649⟩,⟨⟨Z544,Z5486,Z544,Z544⟩,⟨(R Z1658 u92 92),Z6876,(R Z1658 u92 92),(R Z1658 u92 92)⟩,Z2613,(R (R Z4027 u50 50) u114 114)⟩,⟨⟨(R Z806 u78 78),(R (R (R Z5738 u38 38) u50 50) u114 114),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z7491 u28 28) u92 92),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,(R u121 Z2961 121),(R Z4515 u38 38)⟩⟩,⟨⟨⟨Z141,Z4866,Z141,Z141⟩,⟨(R u7 Z1135 7),(R (R Z6194 u28 28) u92 92),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z7798 u99 99),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z3437⟩,⟨⟨(R u71 Z363 71),(R Z5283 u22 22),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1476 93),Z6626,(R u93 Z1476 93),(R u93 Z1476 93)⟩,(R u126 Z2391 126),Z3725⟩,⟨⟨(R u93 Z641 93),Z5615,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1740,(R (R Z7192 u28 28) u92 92),Z1740,Z1740⟩,Z2666,(R (R Z4119 u78 78) u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z5773 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,(R Z7598 u99 99),Z1919,Z1919⟩,(R u57 Z3034 57),(R (R Z4599 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4687 u50 50) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z950 84),Z5821,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1987 7),(R Z7716 u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4930 u22 22) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u56 Z1202 56),Z6394,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2243,Z7846,Z2243,Z2243⟩,Z3517⟩,⟨⟨(R u74 Z469 74),Z5356,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R Z1574 u29 29),Z6749,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R Z2452 u127 127),Z3835⟩,⟨⟨(R u71 Z736 71),(R (R Z5666 u50 50) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1819,(R (R Z7322 u28 28) u92 92),Z1819,Z1819⟩,Z2864,Z4294⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4774 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1019 84),(R (R (R Z5858 u50 50) u53 53) u114 114),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2057,(R (R (R Z7748 u28 28) u92 92) u99 99),Z2057,Z2057⟩,Z3319⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5036 u50 50) u78 78) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1271 121),Z6482,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2259,Z3614⟩,⟨⟨Z515,Z5452,Z515,Z515⟩,⟨Z1634,(R (R (R Z6844 u28 28) u92 92) u108 108),Z1634,Z1634⟩,(R Z2501 u108 108),Z3885⟩,⟨⟨Z779,(R (R (R Z5694 u50 50) u53 53) u114 114),Z779,Z779⟩,⟨Z1835,(R (R (R Z7449 u28 28) u92 92) u108 108),Z1835,Z1835⟩,(R u56 Z2897 56),Z4441⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4839,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R Z6014 u108 108),Z1108,Z1108⟩,⟨(R u57 Z2095 57),(R (R (R Z7765 u28 28) u92 92) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3382⟩,⟨⟨(R u7 Z335 7),(R Z5256 u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z6554 u28 28) u92 92) u108 108),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2336,Z3663⟩,⟨⟨Z553,(R (R Z5494 u50 50) u114 114),Z553,Z553⟩,⟨(R u1 Z1672 1),(R (R Z6936 u28 28) u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2632,(R (R Z4055 u22 22) u78 78)⟩,⟨⟨(R Z810 u78 78),(R (R Z5743 u38 38) u53 53),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R Z1893 u38 38),(R (R Z7528 u28 28) u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4546 u38 38)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4870 u50 50) u114 114),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1143 7),Z6286,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2183 u108 108),(R Z7808 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3454⟩,⟨⟨(R u71 Z367 71),(R Z5290 u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u93 Z1490 93),(R Z6646 u99 99),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2407,Z3733⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z5630,(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1753,(R (R Z7248 u28 28) u92 92),Z1753,Z1753⟩,(R u56 Z2683 56),(R Z4218 u22 22)⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R (R (R Z5778 u50 50) u114 114) u127 127),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1951,(R (R Z7614 u99 99) u108 108),Z1951,Z1951⟩,(R u121 Z3058 121),(R Z4618 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4692 u50 50) u114 114) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z997 84),(R (R (R Z5827 u50 50) u114 114) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1995 7),(R (R Z7733 u28 28) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z268 u22 22),(R Z4982 u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u84 Z1219 84),(R (R Z6410 u28 28) u92 92),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2247,Z3548⟩,⟨⟨(R u74 Z481 74),(R (R Z5376 u50 50) u114 114),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R u93 Z1582 93),(R Z6775 u108 108),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2461,Z3859⟩,⟨⟨(R u71 Z745 71),Z5673,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,(R (R (R Z7358 u28 28) u92 92) u108 108),Z1823,Z1823⟩,(R (R Z2875 u120 120) u127 127),(R Z4326 u38 38)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4779 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5868 u127 127),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2069,(R (R (R Z7752 u28 28) u92 92) u99 99),Z2069,Z2069⟩,Z3337⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5042 u50 50) u78 78) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6498,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2264,Z3620⟩,⟨⟨Z525,Z5465,Z525,Z525⟩,⟨Z1642,Z6858,Z1642,Z1642⟩,(R Z2506 u108 108),(R Z3982 u22 22)⟩,⟨⟨Z790,(R Z5712 u38 38),Z790,Z790⟩,⟨Z1841,Z7456,Z1841,Z1841⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4448 u50 50) u114 114)⟩⟩,⟨⟨⟨Z88,Z4847,Z88,Z88⟩,⟨Z1119,Z6046,Z1119,Z1119⟩,⟨(R u121 Z2119 121),(R (R Z7778 u99 99) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3388⟩,⟨⟨(R u7 Z339 7),(R Z5268 u22 22),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1385,Z6570,Z1385,Z1385⟩,(R Z2345 u125 125),Z3692⟩,⟨⟨(R u74 Z573 74),(R Z5502 u127 127),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u65 Z1703 65),Z6987,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2652,(R Z4063 u78 78)⟩,⟨⟨(R u65 Z840 65),Z5759,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,(R (R Z7589 u28 28) u92 92),Z1899,Z1899⟩,(R u57 Z3019 57),(R (R Z4566 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4877 u50 50) u114 114),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1158 71),(R Z6334 u108 108),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,Z7817,Z2198,Z2198⟩,Z3471⟩,⟨⟨Z386,(R (R Z5297 u22 22) u127 127),Z386,Z386⟩,⟨(R (R u93 Z1498 93) u125 125),Z6666,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,Z2426,Z3741⟩,⟨⟨Z705,(R Z5637 u127 127),Z705,Z705⟩,⟨(R Z1761 u114 114),(R (R (R Z7253 u28 28) u92 92) u108 108),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u84 Z2712 84),(R Z4246 u22 22)⟩,⟨⟨(R u84 Z902 84),(R Z5792 u53 53),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1963,(R Z7627 u108 108),Z1963,Z1963⟩,Z3071,(R Z4646 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4742 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1003 84),(R (R Z5841 u50 50) u114 114),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2012 71),(R (R Z7738 u28 28) u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z289,(R (R Z4990 u78 78) u127 127),Z289,Z289⟩,⟨(R Z1232 u120 120),(R Z6434 u108 108),(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2251,Z3566⟩,⟨⟨(R (R u74 Z488 74) u78 78),(R (R Z5403 u50 50) u114 114),(R (R u74 Z488 74) u78 78),(R (R u74 Z488 74) u78 78)⟩,⟨(R u93 Z1591 93),(R Z6814 u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2477 u46 46) u64 64),Z3864⟩,⟨⟨(R u71 Z751 71),Z5680,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1827,(R Z7393 u108 108),Z1827,Z1827⟩,(R u56 (R u54 Z2881 54) 56),(R (R Z4347 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4806,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,Z5974,Z1056,Z1056⟩,⟨Z2078,(R (R Z7756 u28 28) u92 92),Z2078,Z2078⟩,Z3353⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5202 u22 22) u50 50) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z6522,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,(R (R Z2316 u46 46) u61 61),Z3642⟩,⟨⟨Z538,Z5474,Z538,Z538⟩,⟨(R Z1654 u92 92),(R (R Z6865 u99 99) u108 108),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u121 Z2548 121),(R Z4006 u38 38)⟩,⟨⟨Z802,(R (R (R Z5726 u38 38) u50 50) u114 114),Z802,Z802⟩,⟨Z1863,Z7481,Z1863,Z1863⟩,(R u121 Z2953 121),(R (R Z4490 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4859,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1127 u118 118),(R Z6074 u99 99),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2126 121),(R Z7787 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3425⟩,⟨⟨(R u7 Z343 7),(R Z5275 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1390 u92 92),Z6594,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u126 Z2380 126),Z3710⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R (R Z5592 u50 50) u114 114),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R (R Z1733 u38 38) u50 50),(R (R (R Z6997 u28 28) u92 92) u108 108),(R (R Z1733 u38 38) u50 50),(R (R Z1733 u38 38) u50 50)⟩,(R Z2662 u99 99),(R Z4091 u78 78)⟩,⟨⟨(R u65 Z849 65),Z5766,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1905,(R (R (R Z7593 u28 28) u92 92) u108 108),Z1905,Z1905⟩,(R u57 Z3029 57),(R Z4586 u127 127)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4887,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u71 Z1167 71),Z6354,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2228,(R (R Z7828 u99 99) u108 108),Z2228,Z2228⟩,Z3491⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R (R (R Z5302 u22 22) u50 50) u114 114) u127 127),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6690 u108 108),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,Z2432,Z3756⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5642 u50 50) u114 114) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1771,(R Z7258 u99 99),Z1771,Z1771⟩,Z2764,Z4266⟩,⟨⟨Z935,Z5800,Z935,Z935⟩,⟨(R Z1973 u118 118),(R (R (R Z7648 u28 28) u92 92) u108 108),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z4652 u50 50) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27145 ok27145)
