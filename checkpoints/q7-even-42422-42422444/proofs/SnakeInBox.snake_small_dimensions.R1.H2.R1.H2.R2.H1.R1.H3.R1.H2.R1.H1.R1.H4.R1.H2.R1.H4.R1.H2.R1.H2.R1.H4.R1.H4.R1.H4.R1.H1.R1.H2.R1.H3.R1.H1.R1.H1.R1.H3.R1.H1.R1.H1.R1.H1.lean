import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s44476 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522869) (lf 8191102048734865047574) (lf 90117)) (node (lf 3422904355) (lf 963870381587218472) (lf 3422904355) (lf 3422904355)) (node (lf 15503777987) (lf 1117015860944044090) (lf 15503777987) (lf 15503777987)) (node (lf 127008828350631) (lf 1103500665357533196) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000834017453136398098442) (lf 3408231) (lf 972868784883367974) (lf 81000834017453136398098442)) (node (lf 7046766601) (lf 8456585256) (lf 7046766601) (lf 7046766601)) (node (lf 14966972619) (lf 954875277229064268) (lf 14966972619) (lf 14966972619)) (node (lf 110621361574202983892762670) (lf 1130522264061280282) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10182981059645083369476) (lf 16644104312) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12148170915) (lf 9150404814656219037748) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 8855446079352376918102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800663) (lf 1130534359763107882) (lf 8523800663) (lf 8523800663))) (node (node (lf 10604470418) (lf 7822338307344378200092) (lf 10604470418) (lf 10604470418)) (node (lf 12685058205) (lf 125356540198966) (lf 12685058205) (lf 12685058205)) (node (lf 105785658228184424664121374) (lf 138002266234954) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3482023) (lf 6125057697579801018376) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3195205) (lf 972859989864153110) (lf 1335443)) (node (lf 55528894341157) (lf 737320) (lf 55528894341157) (lf 55528894341157)) (node (lf 14497120392) (lf 126457528238156) (lf 14497120392) (lf 14497120392)) (node (lf 66528037642341) (lf 1130496974890811412) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 385035) (lf 3457393) (lf 8191264192615101841456) (lf 385035)) (node (lf 33538393350187) (lf 819749697295401004) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107603027) (lf 8855446073854818779212) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488510795824) (lf 1103500666699710496) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117110136283269) (lf 126452293746699) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 136351522422836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272277) (lf 123153758814298) (lf 15101272277) (lf 15101272277)) (node (lf 1153058410315284696) (lf 1130522266477199422) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 103914654638221) (lf 9150539909450900865052) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819284126) (lf 8412670160794827784246) (lf 12819284126) (lf 12819284126)) (node (lf 53332287299617) (lf 1130494775062216712) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211535) (lf 8191246156226359771144) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000343173) (lf 3375445) (lf 747685506053357600) (lf 10000343173)) (node (lf 30239321546787) (lf 1008922871206674472) (lf 30239321546787) (lf 30239321546787)) (node (lf 13691871426) (lf 125358687682646) (lf 13691871426) (lf 13691871426)) (node (lf 109412288167125515646877738) (lf 1130488178931875862) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 2214731785) (lf 3219847) (lf 8781560015069509140550) (lf 2214731785)) (node (lf 8707709976289488486564) (lf 8412634126500250615852) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102762974726248130400632852) (lf 8412679184486756958292) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 679987) (lf 1103492970386636836) (lf 679987) (lf 679987))) (node (node (lf 10805764245) (lf 8412490002516081475612) (lf 10805764245) (lf 10805764245)) (node (lf 135801968320663) (lf 1008905279020679220) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961290) (lf 1035951068054077536) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105589) (lf 1130534361642156102) (lf 2105589) (lf 2105589))) (node (node (lf 6375596055) (lf 9150620974244193681436) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 1026920777712959542) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 1130525561388253192) (lf 15504023779) (lf 15504023779)) (node (lf 3244315) (lf 738667311682322444) (lf 3244315) (lf 3244315)))) (node (node (node (lf 145136608681988) (lf 3211615) (lf 792723701350400036) (lf 145136608681988)) (node (lf 22542605918217) (lf 1026943867054456872) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062962225558880396) (lf 15033417824) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906676909) (lf 1130534358420930582) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 327691) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672361) (lf 9150611975841031946284) (lf 62125695672361) (lf 62125695672361)) (node (lf 65427317907527) (lf 1026937271729553492) (lf 65427317907527) (lf 65427317907527)) (node (lf 1728691) (lf 137999850012710) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 8486322014807327686684) (lf 1269787) (lf 1269787)) (node (lf 33539064422427) (lf 1116991672091082804) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101305037) (lf 1117019159881777254) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902529086) (lf 134704670769240) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10625756950164884652048) (lf 94566456066088) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15369674949) (lf 1032250) (lf 15369674949) (lf 15369674949)) (node (lf 1099008066820260036) (lf 1130494775330652172) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3260711) (lf 693635713455046676) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286731) (lf 3359035) (lf 765694407004733462) (lf 286731)) (node (lf 12013838499) (lf 1035927976698888232) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 1080990361923141690) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720846534) (lf 134699570495500) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 112711552868493) (lf 3228009) (lf 8781650069469870669862) (lf 112711552868493)) (node (lf 58827831877675) (lf 6715425585324827770924) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 954875278302806092) (lf 16040845519) (lf 16040845519)) (node (lf 16108085454) (lf 1103472079396962336) (lf 16108085454) (lf 16108085454))) (node (node (lf 99516339626131) (lf 1008922873824018516) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 98963160514612) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 1026938371241181270) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130775) (lf 138000521101360) (lf 16712130775) (lf 16712130775))) (node (node (lf 51129505521691) (lf 8412634117704157593628) (lf 51129505521691) (lf 51129505521691)) (node (lf 34638576148527) (lf 136351656640566) (lf 34638576148527) (lf 34638576148527)) (node (lf 123160269340878) (lf 1130480481410842632) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211529) (lf 6272640657369000624136) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3260743) (lf 747682207518474266) (lf 1089541)) (node (lf 125905692565667) (lf 868392) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 13691240524) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282160193960349040680) (lf 1103489670777962516) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1187975) (lf 3391859) (lf 999895881279586352) (lf 1187975)) (node (lf 24741897609229) (lf 94564040261676) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 1026932872340865100) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731837104) (lf 137999447556128) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1252047977422446610) (lf 819740897712603164) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 4228309015) (lf 8265060178308352278580) (lf 4228309015) (lf 4228309015)) (node (lf 16711885013) (lf 1080990361923141722) (lf 16711885013) (lf 16711885013)) (node (lf 1040507) (lf 1130512371275055172) (lf 1040507) (lf 1040507))) (node (node (lf 8117414157133615939724) (lf 1035913683048022044) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5033746499) (lf 963870381855916086) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179297) (lf 1103486371437723656) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326223) (lf 972852293282758664) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074117765) (lf 3490133) (lf 8191264183819008819232) (lf 11074117765)) (node (lf 10847144907794660253730) (lf 1080980466318344232) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 51132727140427) (lf 136353804124246) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315742797) (lf 1130493676490096662) (lf 7315742797) (lf 7315742797))) (node (node (lf 5436088337) (lf 3441021) (lf 8781650087062056714310) (lf 5436088337)) (node (lf 3288719403) (lf 8486457131592242069548) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406084) (lf 1008922871206723668) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007267) (lf 1103500666968145956) (lf 2007267) (lf 2007267))) (node (node (lf 14563942551) (lf 7822230220953321111580) (lf 14563942551) (lf 14563942551)) (node (lf 1107986125593821334) (lf 9150593965840568942644) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810525) (lf 1117015861346893920) (lf 1810525) (lf 1810525)) (node (lf 2007277) (lf 1130525565817438282) (lf 2007277) (lf 2007277))) (node (node (lf 12819112095) (lf 9150666010240467468316) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 100064014712886) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 1130534357481406472) (lf 15504007331) (lf 15504007331)) (node (lf 3522845) (lf 7010555458514021908492) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122437) (lf 3318163) (lf 7010555472807673069606) (lf 1122437)) (node (lf 57727649128487) (lf 123153758814248) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 136354743648356) (lf 1695823) (lf 1695823)) (node (lf 69826572574827) (lf 1130493676758532122) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10134659219) (lf 12080701492) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795094032) (lf 1080958476085968940) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038939215151126) (lf 1117009263874359380) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958565) (lf 1130534359494672422) (lf 958565) (lf 958565))) (node (node (lf 50031738724379) (lf 1008892084880883740) (lf 50031738724379) (lf 50031738724379)) (node (lf 32439015923739) (lf 100061598400566) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832738461) (lf 137997837049864) (lf 14832738461) (lf 14832738461)) (node (lf 17248952545) (lf 138003608305758) (lf 17248952545) (lf 17248952545))) (node (node (lf 123705863954589) (lf 954862082686615592) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289221) (lf 1117004865827602490) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099008066820014244) (lf 792710508485935116) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3244331) (lf 7010555462912068419604) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 9518817198302440800260) (lf 3506491) (lf 8191210135125922136086) (lf 9518817198302440800260)) (node (lf 15235080355) (lf 475176) (lf 15235080355) (lf 15235080355)) (node (lf 13356277897) (lf 1117024657037197370) (lf 13356277897) (lf 13356277897)) (node (lf 1108016365720617126) (lf 1130488178797658132) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112711552966797) (lf 3391851) (lf 792726999885283370) (lf 112711552966797)) (node (lf 90068884532267570048622602) (lf 8412526040109193527340) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396716473473078771788) (lf 963882476483821644) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129856946257) (lf 1130500274231050272) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12147990677) (lf 1008923970718318603) (lf 12147990677) (lf 12147990677)) (node (lf 4094074901) (lf 116560312827956) (lf 4094074901) (lf 4094074901)) (node (lf 136903762043093) (lf 1117010363385987158) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577650871) (lf 138000521297968) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280084) (lf 9150503880653881835548) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 69823216672815) (lf 918834385582129206) (lf 69823216672815) (lf 69823216672815)) (node (lf 1008928926440472734) (lf 1130485978969063432) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326217) (lf 747672311913824264) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 7969849208440028119066) (lf 4630585349)) (node (lf 125905692565637) (lf 954875276826345512) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 125358553464916) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 59930565173323) (lf 134700107169812) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1695879) (lf 3252619) (lf 8191246185913173721150) (lf 1695879)) (node (lf 90673421238059478307602444) (lf 11543461932) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430134419) (lf 8855473095452583051340) (lf 14430134419) (lf 14430134419)) (node (lf 140753663525040) (lf 1103475378200330276) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10671546515) (lf 963856087935942684) (lf 10671546515) (lf 10671546515)) (node (lf 34638307680279) (lf 8265096207105371308084) (lf 34638307680279) (lf 34638307680279)) (node (lf 2040025) (lf 8456585306) (lf 2040025) (lf 2040025)) (node (lf 893021) (lf 1130525565414785092) (lf 893021) (lf 893021))) (node (node (lf 2214846491) (lf 8412724189696705167388) (lf 2214846491) (lf 2214846491)) (node (lf 6644392003) (lf 963870384271835190) (lf 6644392003) (lf 6644392003)) (node (lf 9445746397716005191840) (lf 1130512367248523272) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162391) (lf 6493929530858903093260) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 6494001601647080685604) (lf 13221798021)) (node (lf 127005875298467) (lf 1026938369496236072) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928820162629) (lf 15435874394) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194605) (lf 1130507970141470742) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456909) (lf 3359103) (lf 972888577166475338) (lf 11879456909)) (node (lf 3154468903) (lf 954857687458938924) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834291348) (lf 1008922871877861460) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023651) (lf 137999715991588) (lf 2023651) (lf 2023651))) (node (node (lf 14563844233) (lf 8855247889082935050268) (lf 14563844233) (lf 14563844233)) (node (lf 8120623157) (lf 9150611980239078457396) (lf 8120623157) (lf 8120623157)) (node (lf 6241869853) (lf 1080989262411546724) (lf 6241869853) (lf 6241869853)) (node (lf 1941693) (lf 138003205521488) (lf 1941693) (lf 1941693))) (node (node (lf 14966579355) (lf 819749693805658152) (lf 14966579355) (lf 14966579355)) (node (lf 14295802051) (lf 14362001466) (lf 14295802051) (lf 14295802051)) (node (lf 57731139018789) (lf 1130485979237498892) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277089) (lf 7969849200743446724620) (lf 3277089) (lf 3277089)))) (node (node (node (lf 352267) (lf 3490145) (lf 7969849215037097885734) (lf 352267)) (node (lf 3288670245) (lf 1117018059967332392) (lf 3288670245) (lf 3288670245)) (node (lf 7449747535) (lf 136354877866086) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574799) (lf 1130507970409906202) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403111059) (lf 475147) (lf 10403111059) (lf 10403111059)) (node (lf 131953275011216) (lf 819754092120686644) (lf 131953275011216) (lf 131953275011216)) (node (lf 119311441649815) (lf 1035945568885227606) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007269) (lf 1130512369530224682) (lf 2007269) (lf 2007269))) (node (node (lf 85232590831888008332066826) (lf 117658213859356) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1548349) (lf 100062672142390) (lf 1548349) (lf 1548349)) (node (lf 53332690034767) (lf 137999045009434) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195139) (lf 6124949611188743929864) (lf 3195139) (lf 3195139))) (node (node (lf 15100813457) (lf 1035926877187244072) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 117653784674362) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 1103489670241091596) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440941) (lf 81370840432660) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1597573) (lf 3309887) (lf 909809595080851478) (lf 1597573)) (node (lf 1351717) (lf 8456192040) (lf 1351717) (lf 1351717)) (node (lf 118760544960648) (lf 117661435084876) (lf 118760544960648) (lf 118760544960648)) (node (lf 57731273498665) (lf 1130493676355878932) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918828892453732493) (lf 3309935) (lf 7969849220534656024624) (lf 918828892453732493)) (node (lf 11544125602) (lf 100067101294636) (lf 11544125602) (lf 11544125602)) (node (lf 12396716473473078771728) (lf 112158642487372) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129722695761) (lf 1130512368859136032) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295670933) (lf 126452897726554) (lf 14295670933) (lf 14295670933)) (node (lf 103915996881045) (lf 125356405981236) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272279) (lf 1035951066443415642) (lf 15101272279) (lf 15101272279)) (node (lf 8121032793) (lf 1130512370872401982) (lf 8121032793) (lf 8121032793))) (node (node (lf 86322065875085) (lf 8412670146501176623132) (lf 86322065875085) (lf 86322065875085)) (node (lf 96114251522628260181950494) (lf 918834386655871030) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690051153) (lf 1130491476527284232) (lf 53332690051153) (lf 53332690051153)) (node (lf 3260685) (lf 792708308187611144) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483200005) (lf 3178833) (lf 972862188887408666) (lf 2483200005)) (node (lf 1026915284114751620) (lf 112157300195368) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113263389532354) (lf 136353669906516) (lf 113263389532354) (lf 113263389532354)) (node (lf 61030076604459) (lf 1130525562193559572) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1140957193) (lf 3449251) (lf 104460584615998) (lf 1140957193)) (node (lf 103915728511141) (lf 131952938975276) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933972369429) (lf 1117004865827848268) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007715) (lf 1130507971080994852) (lf 1007715) (lf 1007715))) (node (node (lf 14429708439) (lf 1080949679992406044) (lf 14429708439) (lf 14429708439)) (node (lf 105015642841255) (lf 963869282344288308) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909905995) (lf 8855464099248444571744) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105595) (lf 138001997496390) (lf 2105595) (lf 2105595))) (node (node (lf 2080595991) (lf 1008892086894460956) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 100062672404534) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 137997836746760) (lf 1859683) (lf 1859683)) (node (lf 3293463) (lf 6125057699778824273932) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1368199) (lf 3473755) (lf 7969759141945038684196) (lf 1368199)) (node (lf 126456052375686) (lf 123151745499176) (lf 126456052375686) (lf 126456052375686)) (node (lf 112713566560397) (lf 1032282) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177957) (lf 137998776270870) (lf 16175177957) (lf 16175177957))) (node (node (lf 792721505079361672) (lf 3473791) (lf 1071978764487688286) (lf 792721505079361672)) (node (lf 7449468967) (lf 94565114265644) (lf 7449468967) (lf 7449468967)) (node (lf 52232775720983) (lf 8486529211176512684116) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056403) (lf 1130500274633703462) (lf 2056403) (lf 2056403))) (node (node (lf 118757994446996) (lf 7822239228152575868956) (lf 118757994446996) (lf 118757994446996)) (node (lf 171531867439156) (lf 1080962874132480052) (lf 171531867439156) (lf 171531867439156)) (node (lf 6241820749) (lf 1117019159479009382) (lf 6241820749) (lf 6241820749)) (node (lf 69826975227967) (lf 16845176912) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 8191210140627843104918) (lf 1035922479140667432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377182403) (lf 15435874362) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678058756990325784612) (lf 1130491476795719692) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3260709) (lf 8191327223218675843084) (lf 3260709) (lf 3260709)))) (node (node (node (lf 42334217805837) (lf 3424613) (lf 7453376409769309945894) (lf 42334217805837)) (node (lf 57727112224777) (lf 1117019159478976552) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989319) (lf 1032298) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324271) (lf 1130514567479771162) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7748434236364146507923) (lf 15033491552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 819754094268170292) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 117656200626262) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147495) (lf 1103500667370799146) (lf 8121147495) (lf 8121147495))) (node (node (lf 86871888846994) (lf 10469851164) (lf 86871888846994) (lf 86871888846994)) (node (lf 4094074925) (lf 116560447045686) (lf 4094074925) (lf 4094074925)) (node (lf 53332690001951) (lf 138000118751274) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260675) (lf 6124994647185017716744) (lf 3260675) (lf 3260675))) (node (node (lf 2885984291) (lf 100059450884136) (lf 2885984291) (lf 2885984291)) (node (lf 1468229559387799623) (lf 126450683035706) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 108203214782563847118798918) (lf 1103492968776024076) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244337) (lf 6272631657866327261206) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155653) (lf 3178809) (lf 747680008495218710) (lf 155653)) (node (lf 6644129827) (lf 100061598367784) (lf 6644129827) (lf 6644129827)) (node (lf 14430101703) (lf 123153758814266) (lf 14430101703) (lf 14430101703)) (node (lf 135805726941351) (lf 1130522263121756172) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 95117487743109) (lf 3424615) (lf 8191327237512327004198) (lf 95117487743109)) (node (lf 1400875) (lf 1117024657037197352) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 8265096220299510841420) (lf 16040714443) (lf 16040714443)) (node (lf 132507192058063) (lf 1130525562596212762) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10537312403) (lf 1106046) (lf 10537312403) (lf 10537312403)) (node (lf 12148170899) (lf 819754096684089396) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 9150593984532266614870) (lf 1777753) (lf 1777753)) (node (lf 8523800631) (lf 1130507971886301232) (lf 8523800631) (lf 8523800631))) (node (node (lf 1286173) (lf 7896125283639350624284) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 126456051843126) (lf 12684992669) (lf 12684992669)) (node (lf 105785658223678075989245982) (lf 16845283408) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3514795) (lf 7969732104954111623176) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3162439) (lf 999881587628425238) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 15033172008) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 13691076684) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 1130500273425743892) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 647199) (lf 3482023) (lf 96764003221552) (lf 647199)) (node (lf 26941055131661) (lf 8855256905078282829868) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933395) (lf 9150593979034708475980) (lf 5704933395) (lf 5704933395)) (node (lf 132507192107185) (lf 1103503965234642976) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7822230220957683957892) (lf 1117024658043895920) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098981675319459988) (lf 12080627764) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101272277) (lf 125351439925338) (lf 15101272277) (lf 15101272277)) (node (lf 136905708437720) (lf 1130525565012131902) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 6936696433977169445004) (lf 954848891365916700) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1597507) (lf 8855392018564662329398) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 1103475376321282056) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244303) (lf 909801896888844296) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 7969849211738563002400) (lf 11074084997)) (node (lf 56627600613411) (lf 1026937269984591912) (lf 56627600613411) (lf 56627600613411)) (node (lf 13826089154) (lf 126458199326806) (lf 13826089154) (lf 13826089154)) (node (lf 1941613) (lf 1103469879702585366) (lf 1941613) (lf 1941613))) (node (node (lf 3288473609) (lf 3375485) (lf 108858631127110) (lf 3288473609)) (node (lf 8707709976289488486540) (lf 918828889097732140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974726246480931749908) (lf 8486466160781729382484) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 111830139851395718072385586) (lf 1130514568150859812) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10134659209) (lf 9150359765465805717532) (lf 10134659209) (lf 10134659209)) (node (lf 855784546461073558) (lf 98963160776756) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608357357961242) (lf 123153758896224) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105581) (lf 134703731048522) (lf 2105581) (lf 2105581))) (node (node (lf 6375858207) (lf 1035913684658733084) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 1035927976967716918) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 134699302060040) (lf 15369789635) (lf 15369789635)) (node (lf 3277083) (lf 7969741114352389636108) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1188972292932182020) (lf 3244383) (lf 7969849213937586257956) (lf 1188972292932182020)) (node (lf 57727112241189) (lf 1035951066443415592) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472097464460) (lf 126459138850916) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906480301) (lf 1103469879971020826) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570224147) (lf 116557292929064) (lf 5570224147) (lf 5570224147)) (node (lf 11215841098488869093392) (lf 1026915281496997932) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641372183) (lf 1035944469642133588) (lf 52232641372183) (lf 52232641372183)) (node (lf 9224480056518695862450) (lf 1130522264866586662) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 32437673631771) (lf 10469457948) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576115755) (lf 12214288438) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101304989) (lf 1117024657037197418) (lf 15101304989) (lf 15101304989)) (node (lf 14093884496544902398014) (lf 118755511042136) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10625756950164884652048) (lf 98959939239976) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14295801989) (lf 112156226453562) (lf 14295801989) (lf 14295801989)) (node (lf 1099008066820260004) (lf 1103475376589717516) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3309863) (lf 720657311219318804) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 792716004769005590) (lf 286739)) (node (lf 15235063971) (lf 100062672109608) (lf 15235063971) (lf 15235063971)) (node (lf 127008023109831) (lf 126452293746746) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108016365720846502) (lf 1103512759985618956) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 95118293049477) (lf 3309929) (lf 7010555475006696325162) (lf 95118293049477)) (node (lf 58827831894059) (lf 810742494819418156) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998051014) (lf 8855392030659290234956) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 131957436235982) (lf 1130493677161185312) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 117108525670547) (lf 1026937272333533268) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187621) (lf 1080962874132086836) (lf 3557187621) (lf 3557187621)) (node (lf 66526963769429) (lf 1035945569153761366) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130743) (lf 1103500667773452336) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944730714125) (lf 8486421093999130017820) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705591) (lf 12214845494) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926440472734) (lf 1103463281693196296) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227913) (lf 6494001586253917896712) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3293511) (lf 7453250302382673575962) (lf 872488965)) (node (lf 125906229436579) (lf 16107044904) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979639883) (lf 117661971955796) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860044840) (lf 1130512368053829652) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1302673) (lf 3424627) (lf 8781650074967428808752) (lf 1302673)) (node (lf 33538393350181) (lf 112161729380396) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916739) (lf 8855464088253328293964) (lf 14295916739) (lf 14295916739)) (node (lf 132507124990128) (lf 1130534359092019232) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1252047979033059346) (lf 10469310492) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 3691307031) (lf 918833287144243252) (lf 3691307031) (lf 3691307031)) (node (lf 16711950553) (lf 126452293746778) (lf 16711950553) (lf 16711950553)) (node (lf 1007723) (lf 1103492972534120516) (lf 1007723) (lf 1007723))) (node (node (lf 8117414155484147122316) (lf 85769021243420) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5570617411) (lf 8265105215404137693238) (lf 5570617411) (lf 5570617411)) (node (lf 141302345490593) (lf 1130507969201946632) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178773) (lf 1071931485487693832) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3539285) (lf 909815092638990368) (lf 13221601413)) (node (lf 10847144912192706764834) (lf 1117009263874179112) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 59928820162635) (lf 14362329174) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742765) (lf 1130494776001740822) (lf 7315742765) (lf 7315742765))) (node (node (lf 5436219409) (lf 3473789) (lf 1071965570348154950) (lf 5436219409)) (node (lf 3288719399) (lf 954857686116761644) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406036) (lf 1117009263874228308) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007251) (lf 1103503965503078436) (lf 2007251) (lf 2007251))) (node (node (lf 14563860617) (lf 810733700873879580) (lf 14563860617) (lf 14563860617)) (node (lf 1107989974220062870) (lf 1008905281033994292) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321755) (lf 8855473108646722584676) (lf 6510321755) (lf 6510321755)) (node (lf 2007261) (lf 138002266128458) (lf 2007261) (lf 2007261))) (node (node (lf 14966595743) (lf 1080949680932519964) (lf 14966595743) (lf 14966595743)) (node (lf 11953868503918561476612) (lf 1080963974583681078) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1876069) (lf 1103463281961631756) (lf 1876069) (lf 1876069)) (node (lf 3178785) (lf 7969786150348663422988) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1187977) (lf 3342687) (lf 7969786164642314584102) (lf 1187977)) (node (lf 2751782921) (lf 1035953265466703912) (lf 2751782921) (lf 2751782921)) (node (lf 5436465227) (lf 15301853284) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929871) (lf 1130494776270176282) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10403094675) (lf 963869285364187188) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 1116987273641803820) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511405016791359471638) (lf 116556689129556) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958549) (lf 1130500274902138922) (lf 958549) (lf 958549))) (node (node (lf 50031738740763) (lf 1116978477548388380) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550665770) (lf 1008906378532044854) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008927826794610844) (lf 137998105485324) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 141303889133792) (lf 1130534363252768862) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 15100813471) (lf 963869282075574312) (lf 15100813471) (lf 15100813471)) (node (lf 125907840311429) (lf 112158642372666) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 1130500272888872972) (lf 1892455) (lf 1892455)) (node (lf 3260715) (lf 792714905257377812) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 855766399552307222) (lf 1106053)) (node (lf 12013887651) (lf 123151745237032) (lf 12013887651) (lf 12013887651)) (node (lf 14564253833) (lf 131949851967546) (lf 14564253833) (lf 14564253833)) (node (lf 9076870067985174806694) (lf 1103469879568367636) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 774704907479523460) (lf 3441003) (lf 7969849217236121141290) (lf 774704907479523460)) (node (lf 90068884532267569981440010) (lf 810742498040643628) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396644407632502292496) (lf 9150548943038434689100) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129856913489) (lf 1130507970812559392) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295474325) (lf 1026938371845161046) (lf 14295474325) (lf 14295474325)) (node (lf 3557072917) (lf 117659824472116) (lf 3557072917) (lf 3557072917)) (node (lf 14564384981) (lf 117656200757334) (lf 14564384981) (lf 14564384981)) (node (lf 2039929) (lf 1071953476190060592) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736230924) (lf 918820094346887196) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11732412989545260630046) (lf 8265060179407863906358) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122609909481630) (lf 1103466580228128776) (lf 122609909481630) (lf 122609909481630)) (node (lf 3178765) (lf 7969759126551875895304) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3260747) (lf 891797395594592282) (lf 1409392645)) (node (lf 125906229436549) (lf 112156226453544) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385855918090) (lf 126458065109076) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 59930564976683) (lf 137998642053140) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1695903) (lf 3375481) (lf 891817186803892286) (lf 1695903)) (node (lf 97318390292645) (lf 123156845821996) (lf 97318390292645) (lf 97318390292645)) (node (lf 963886882651390098) (lf 9150621000632472748108) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1007735) (lf 1130496975964553252) (lf 1007735) (lf 1007735))) (node (node (lf 12282159251) (lf 1008892084880736284) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 8855392017465150701620) (lf 34638307581975) (lf 34638307581975)) (node (lf 52233044189259) (lf 131949851967578) (lf 52233044189259) (lf 52233044189259)) (node (lf 892989) (lf 1130534361507938372) (lf 892989) (lf 892989))) (node (node (lf 2214846487) (lf 8486511165991677591580) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 1008906378532306998) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214564941984) (lf 1103492968507588616) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211543) (lf 675616916899020812) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7231862348606289805445) (lf 3359067) (lf 7969741127546529169444) (lf 7231862348606289805445)) (node (lf 100066766635142) (lf 1080981565829988392) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535388872717) (lf 868442) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 1130512368188047382) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715081) (lf 3383707) (lf 1071967769371410506) (lf 10805715081)) (node (lf 4228243499) (lf 963864884297777196) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 8855446078252865290324) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 1103512761596231716) (lf 2023635) (lf 2023635))) (node (node (lf 14563942537) (lf 9150395794262824747036) (lf 14563942537) (lf 14563942537)) (node (lf 8120623145) (lf 8855473082258443518004) (lf 8120623145) (lf 8120623145)) (node (lf 6510321749) (lf 1117018059967381604) (lf 6510321749) (lf 6510321749)) (node (lf 1810621) (lf 134705073340496) (lf 1810621) (lf 1810621))) (node (node (lf 12819095703) (lf 94561892663336) (lf 12819095703) (lf 12819095703)) (node (lf 15369543875) (lf 737338) (lf 15369543875) (lf 15369543875)) (node (lf 59930162274341) (lf 1103466580496564236) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326241) (lf 891789699013197836) (lf 3326241) (lf 3326241)))) (node (node (node (lf 614411) (lf 3514795) (lf 8191210143922015158310) (lf 614411)) (node (lf 26940786647049) (lf 125352782102568) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302214727) (lf 15436071014) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324327) (lf 1103489671180615706) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161207443) (lf 9060433978) (lf 14161207443) (lf 14161207443)) (node (lf 131953275011216) (lf 100067638165556) (lf 131953275011216) (lf 131953275011216)) (node (lf 122609976631495) (lf 117654858448982) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007253) (lf 1130514568553513002) (lf 2007253) (lf 2007253))) (node (node (lf 85232590957989897477251082) (lf 10469720092) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4094124085) (lf 1116992771199549494) (lf 4094124085) (lf 4094124085)) (node (lf 69825498701915) (lf 137999447662624) (lf 69825498701915) (lf 69825498701915)) (node (lf 3219847) (lf 7453115184498247565320) (lf 3219847) (lf 3219847))) (node (node (lf 1008894837821505680) (lf 1080962874132037672) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56630687883331) (lf 1008923970718318650) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029808365639) (lf 1130511268005314572) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457325) (lf 693636812966674454) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 972859988790345750) (lf 1204359)) (node (lf 29140078370853) (lf 13690830888) (lf 29140078370853) (lf 29140078370853)) (node (lf 13289160840) (lf 13690945612) (lf 13289160840) (lf 13289160840)) (node (lf 66528037642343) (lf 1103473178103300116) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 918828892453707908) (lf 3375473) (lf 8191210149419573297200) (lf 918828892453707908)) (node (lf 1400994) (lf 7527091331768779194412) (lf 1400994) (lf 1400994)) (node (lf 12396716473473078755344) (lf 8412724216084984234060) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129454063665) (lf 1130514567882424352) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516339626117) (lf 9060728922) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098981675319574692) (lf 126455917625396) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711885015) (lf 123152416637018) (lf 16711885015) (lf 16711885015)) (node (lf 13872496543863466164312) (lf 1130514569895690302) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 121506572230805) (lf 8486457122796149047324) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564854) (lf 8855355989767643299894) (lf 1564854) (lf 1564854)) (node (lf 53332690018385) (lf 1103472077786349576) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293453) (lf 7969849198544423469064) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 6494001599448057430048) (lf 4630683653)) (node (lf 1026919682161262724) (lf 1080976068271767592) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 113263389532354) (lf 14228111444) (lf 113263389532354) (lf 113263389532354)) (node (lf 58830516477995) (lf 137998642249748) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214731789) (lf 3473785) (lf 8191327250706466537534) (lf 2214731789)) (node (lf 97318390243469) (lf 136350985551916) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 9150666036628746534988) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007699) (lf 1103489671851704356) (lf 1007699) (lf 1007699))) (node (node (lf 14429905047) (lf 1116978477548240924) (lf 14429905047) (lf 14429905047)) (node (lf 100617327796375) (lf 8265105214304626065460) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909905947) (lf 9150612004428334268512) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056429) (lf 1130522267014070342) (lf 2056429) (lf 2056429))) (node (node (lf 4228112411) (lf 9150611967044938924060) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 100064014581814) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 1103500665089097736) (lf 6913040483) (lf 6913040483)) (node (lf 3326231) (lf 6493992581253686394892) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1630343) (lf 3490139) (lf 765702103586127908) (lf 1630343)) (node (lf 1035927981061849222) (lf 7114276904) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793800333) (lf 125359358771296) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177933) (lf 1130522263792844822) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 8486529189186280128556) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 1026937270387376212) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056371) (lf 1130507971215212582) (lf 2056371) (lf 2056371))) (node (node (lf 118757323341960) (lf 819740900128636956) (lf 118757323341960) (lf 118757323341960)) (node (lf 1405189058061565992) (lf 1116991671688314932) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 6241820701) (lf 126452293779558) (lf 6241820701) (lf 6241820701)) (node (lf 69826975096895) (lf 138004682096720) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1318945) (lf 94565113888808) (lf 1318945) (lf 1318945)) (node (lf 14295867589) (lf 868410) (lf 14295867589) (lf 14295867589)) (node (lf 107598678076771388835266596) (lf 1103472078054785036) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309861) (lf 972854492306014220) (lf 3309861) (lf 3309861)))) (node (node (node (lf 80999653353768227677749252) (lf 3457381) (lf 8191246172719034187814) (lf 80999653353768227677749252)) (node (lf 3288670217) (lf 126452293746728) (lf 3288670217) (lf 3288670217)) (node (lf 7449731143) (lf 136355548954736) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291535) (lf 134700509823002) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1220629) (lf 15301927012) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 8412535051706494795828) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 8412724221582542372950) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 1130522265135022122) (lf 8121147479) (lf 8121147479))) (node (node (lf 86871888846994) (lf 131951865233436) (lf 86871888846994) (lf 86871888846994)) (node (lf 4094074909) (lf 117659958689846) (lf 4094074909) (lf 4094074909)) (node (lf 69825498701903) (lf 138000521404464) (lf 69825498701903) (lf 69825498701903)) (node (lf 3318163) (lf 8191029983444245594120) (lf 3318163) (lf 3318163))) (node (node (lf 3422855203) (lf 12214255656) (lf 3422855203) (lf 3422855203)) (node (lf 12027736550504854511682) (lf 7114276922) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 108203214782563847118798886) (lf 1130514566540247052) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309873) (lf 6493992586751244533782) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 286725) (lf 3227961) (lf 8781397859094644441110) (lf 286725)) (node (lf 11208532131) (lf 1008906378532012072) (lf 11208532131) (lf 11208532131)) (node (lf 15503843527) (lf 1117018059967332410) (lf 15503843527) (lf 15503843527)) (node (lf 131407143297191) (lf 1103503963892465676) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 95118293082253) (lf 3457383) (lf 972868785957175334) (lf 95118293082253)) (node (lf 32438747504683) (lf 131949851967528) (lf 32438747504683) (lf 32438747504683)) (node (lf 14966972615) (lf 8412670172889455689804) (lf 14966972615) (lf 14966972615)) (node (lf 131957436235982) (lf 137999044902938) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12147925139) (lf 1032203) (lf 12147925139) (lf 12147925139)) (node (lf 12282388643) (lf 12080070708) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 1008923972731666518) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 1130512369932877872) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236565) (lf 918820091930968092) (lf 18143888236565) (lf 18143888236565)) (node (lf 103915929829532) (lf 12214681654) (lf 103915929829532) (lf 103915929829532)) (node (lf 123710025162959) (lf 138003608412254) (lf 123710025162959) (lf 123710025162959)) (node (lf 3383707) (lf 8191093033839028895752) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3211591) (lf 720660609754202138) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 15301640232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50032947060803) (lf 131955086458956) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500738601) (lf 1103486372243030036) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 647215) (lf 3506545) (lf 972874283515314224) (lf 647215)) (node (lf 59926672416811) (lf 11543199788) (lf 59926672416811) (lf 59926672416811)) (node (lf 6107619411) (lf 1008918475173527628) (lf 6107619411) (lf 6107619411)) (node (lf 141303419363505) (lf 1130525562998865952) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1237015) (lf 774704900767809564) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 7822338320538517733428) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 1117018059967332442) (lf 16711885013) (lf 16711885013)) (node (lf 140754200461528) (lf 138001460822078) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 8117288054694580748428) (lf 963856088204754972) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4765294659) (lf 9150539923744552026166) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600517664) (lf 1130496974085505032) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260687) (lf 972852292208951304) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 891800694129475616) (lf 13221568645)) (node (lf 56628540153895) (lf 1035944469373550632) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 14362165334) (lf 1679437) (lf 1679437)) (node (lf 7584194667) (lf 1130491477466808342) (lf 7584194667) (lf 7584194667))) (node (node (lf 5435957257) (lf 3391869) (lf 972886378143219782) (lf 5435957257)) (node (lf 8707709974640019669132) (lf 8855355984270085161004) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400518164) (lf 8855401042256591503444) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023669) (lf 134701180911652) (lf 2023669) (lf 2023669))) (node (node (lf 14563860629) (lf 98966515908636) (lf 14563860629) (lf 14563860629)) (node (lf 1107989974220161190) (lf 98964502954036) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 104576584825608357357895706) (lf 9150666047623862812768) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105565) (lf 138002265931850) (lf 2105565) (lf 2105565))) (node (node (lf 10805829787) (lf 1116978477548781596) (lf 10805829787) (lf 10805829787)) (node (lf 8338874188302428700867) (lf 1035927978309894198) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 137997836943368) (lf 15369789603) (lf 15369789603)) (node (lf 3326235) (lf 7969759128750899150860) (lf 3326235) (lf 3326235)))) (node (node (node (lf 145138219294724) (lf 3277151) (lf 972867686445547556) (lf 145138219294724)) (node (lf 3288670247) (lf 123152416636968) (lf 3288670247) (lf 3288670247)) (node (lf 8707854107422429315212) (lf 15301689444) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1130491477735243802) (lf 1957999) (lf 1957999))) (node (node (lf 3422773267) (lf 117656804573224) (lf 3422773267) (lf 3422773267)) (node (lf 91882494582086001678942224) (lf 8855473077860397006892) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 65427317907479) (lf 9150621005030519259220) (lf 65427317907479) (lf 65427317907479)) (node (lf 2007157) (lf 1130525563401519142) (lf 2007157) (lf 2007157))) (node (node (lf 32437539397651) (lf 918820090991296540) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638576115739) (lf 918834384642457654) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832804045) (lf 136347898544234) (lf 14832804045) (lf 14832804045)) (node (lf 17249018097) (lf 138003205652568) (lf 17249018097) (lf 17249018097))) (node (node (lf 1297089471455674384) (lf 12080021544) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15369543813) (lf 1035940071326974010) (lf 15369543813) (lf 15369543813)) (node (lf 1099004218327990436) (lf 1130496974353940492) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162411) (lf 7010510426915794632724) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548883) (lf 3440955) (lf 7305766419586253045782) (lf 548883)) (node (lf 11476983971) (lf 1116992771199516712) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 131948912394298) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071983720075411622) (lf 1130534357749841932) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112710479093893) (lf 3342697) (lf 7969786166841337839658) (lf 112710479093893)) (node (lf 90067113590792198824411146) (lf 98967589650476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192783) (lf 9150539935839179931724) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040902862) (lf 1130494776672829472) (lf 16040902862) (lf 16040902862))) (node (node (lf 117110136283283) (lf 1117009264881107028) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187605) (lf 1116991671687921716) (lf 3557187605) (lf 3557187605)) (node (lf 123709622509781) (lf 9150621006130030886998) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577781975) (lf 1130525564072607792) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888187405) (lf 918820093004709916) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705583) (lf 7822338321638029361206) (lf 69823216705583) (lf 69823216705583)) (node (lf 123160269340830) (lf 1130484879457419272) (lf 123160269340830) (lf 123160269340830)) (node (lf 3260681) (lf 7010510420318724866056) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 8191147086930162090010) (lf 1409359877)) (node (lf 99517413499013) (lf 16643981352) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979607107) (lf 14227816532) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030211084363) (lf 1103492969312894996) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1695889) (lf 3473779) (lf 1071953475720249392) (lf 1695889)) (node (lf 26941055082509) (lf 116559775957036) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 9150611993433217990732) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011731837104) (lf 1103473179177041956) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1252047979033116695) (lf 918820090991149084) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 7986405415) (lf 8855355988668131672116) (lf 7986405415) (lf 7986405415)) (node (lf 1843417) (lf 131948912394330) (lf 1843417) (lf 1843417)) (node (lf 1007707) (lf 134703328395332) (lf 1007707) (lf 1007707))) (node (node (lf 8117414157133615890572) (lf 1116978477548650524) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 6644359235) (lf 8486466144289054965814) (lf 6644359235) (lf 6644359235)) (node (lf 1153045214564942040) (lf 1103489669972656136) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195157) (lf 6051207673089068548108) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 87967910199328) (lf 11074183301)) (node (lf 10847144912193109426215) (lf 116556688949288) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 44535388921869) (lf 15033172058) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194661) (lf 1130496975025029142) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731940489) (lf 3506557) (lf 111057654382666) (lf 9731940489)) (node (lf 4228259887) (lf 8855392013067104190508) (lf 4228259887) (lf 4228259887)) (node (lf 9002984002601856041108) (lf 8412724220483030745172) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007219) (lf 1130525563267301412) (lf 2007219) (lf 2007219))) (node (node (lf 10805747849) (lf 8264952078723155656732) (lf 10805747849) (lf 10805747849)) (node (lf 9076653868811560468630) (lf 1026919678201331764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869909) (lf 9150621013826612281444) (lf 6241869909) (lf 6241869909)) (node (lf 2007229) (lf 1130534361910591562) (lf 2007229) (lf 2007229))) (node (node (lf 10671579287) (lf 1116978477951549468) (lf 10671579287) (lf 10671579287)) (node (lf 11953940561512599404548) (lf 13690830906) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 59930430972003) (lf 1130484879725854732) (lf 59930430972003) (lf 59930430972003)) (node (lf 3211553) (lf 792710507210866700) (lf 3211553) (lf 3211553)))) (node (node (node (lf 106507) (lf 3408225) (lf 8191147093527231856678) (lf 106507)) (node (lf 7046766631) (lf 125351439925288) (lf 7046766631) (lf 7046766631)) (node (lf 5436465223) (lf 15435907174) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929839) (lf 1130496975293464602) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12013707411) (lf 12214919222) (lf 12013707411) (lf 12013707411)) (node (lf 11879678096) (lf 9150666019036560490540) (lf 11879678096) (lf 11879678096)) (node (lf 122610110881991) (lf 9150666041026793046100) (lf 122610110881991) (lf 122610110881991)) (node (lf 958517) (lf 1130507971483648042) (lf 958517) (lf 958517))) (node (node (lf 50031738707987) (lf 112160655638556) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124558541550665754) (lf 1026920777309962294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 134699570651148) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 138004682096744) (lf 3162371) (lf 3162371))) (node (node (lf 10805813393) (lf 1008905279020367912) (lf 10805813393) (lf 10805813393)) (node (lf 125908377182341) (lf 116554273030202) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 1103486371706159116) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309867) (lf 891794097059708948) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204357) (lf 3244351) (lf 8781505945485701529622) (lf 1204357)) (node (lf 15235113123) (lf 126450682773544) (lf 15235113123) (lf 15235113123)) (node (lf 14564237449) (lf 136347898544186) (lf 14564237449) (lf 14564237449)) (node (lf 62129454243941) (lf 1130491477332590612) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 918820095555379332) (lf 3457387) (lf 93465468338218) (lf 918820095555379332)) (node (lf 11544125602) (lf 8855247897879028072492) (lf 11544125602) (lf 11544125602)) (node (lf 12396716465226540220432) (lf 1008918473160212556) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129856913457) (lf 1103489671583268896) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12147925125) (lf 1035945568885194763) (lf 12147925125) (lf 12147925125)) (node (lf 93091568025196665124454420) (lf 12080332852) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101272279) (lf 1080981566769725526) (lf 15101272279) (lf 15101272279)) (node (lf 8121147497) (lf 1130534360165761072) (lf 8121147497) (lf 8121147497))) (node (node (lf 88521223397525) (lf 954848888949997596) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732696719070832476190) (lf 8412634131997808754742) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1843297) (lf 1130488177992351752) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 7010555456314998652936) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3457357) (lf 84669375315994) (lf 2483134469)) (node (lf 810742502000967812) (lf 1008918473160097832) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99740291233317385788735498) (lf 14227947604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801099) (lf 1103500665894404116) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 113260302041222) (lf 3408249) (lf 7969903271426765963326) (lf 113260302041222)) (node (lf 97318390292621) (lf 125355869110316) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 1035940072937799756) (lf 1744981) (lf 1744981)) (node (lf 974947) (lf 1130500274499485732) (lf 974947) (lf 974947))) (node (node (lf 14429642899) (lf 1026906483658653724) (lf 14429642899) (lf 14429642899)) (node (lf 65425170161703) (lf 9150539922645040398388) (lf 65425170161703) (lf 65425170161703)) (node (lf 52233044189211) (lf 136347898544218) (lf 52233044189211) (lf 52233044189211)) (node (lf 761917) (lf 1130514570432561222) (lf 761917) (lf 761917))) (node (node (lf 4228128799) (lf 8855446047466539712540) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 1026920777310224438) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564909216) (lf 1130514566271811592) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227927) (lf 7969714092754625363980) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1122439) (lf 3391835) (lf 747687705076613156) (lf 1122439)) (node (lf 126455045701766) (lf 1117010363385823272) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344827939109294114947084) (lf 16107044954) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693613) (lf 1130514567211335702) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456905) (lf 3408255) (lf 118754235842640) (lf 11879456905)) (node (lf 7449468971) (lf 8265105209906579554348) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721043) (lf 9150593983432754987092) (lf 52232775721043) (lf 52232775721043)) (node (lf 2023603) (lf 1130534359360454692) (lf 2023603) (lf 2023603))) (node (node (lf 87970997764232) (lf 100066027552796) (lf 87970997764232) (lf 87970997764232)) (node (lf 8120606761) (lf 9150620987438333214772) (lf 8120606761) (lf 8120606761)) (node (lf 6510321741) (lf 9150666049822886068324) (lf 6510321741) (lf 6510321741)) (node (lf 9445858999802391134396) (lf 138003608223824) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 14966579351) (lf 11543085096) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 15033172026) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076773038304280644) (lf 1130488178260787212) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178789) (lf 909804097522712588) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155085) (lf 3375461) (lf 855775195645329446) (lf 1155085)) (node (lf 2751766537) (lf 126450951569448) (lf 2751766537) (lf 2751766537)) (node (lf 6375989323) (lf 16107044970) (lf 6375989323) (lf 6375989323)) (node (lf 61030076833871) (lf 1130511268944838682) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12013756563) (lf 14228185172) (lf 12013756563) (lf 12013756563)) (node (lf 16107577488) (lf 7822239241346715402292) (lf 16107577488) (lf 16107577488)) (node (lf 122609976533143) (lf 1080981565830021206) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007221) (lf 134701583564842) (lf 2007221) (lf 2007221))) (node (node (lf 85232590957989897410068490) (lf 123155772080156) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094124077) (lf 100064014319670) (lf 4094124077) (lf 4094124077)) (node (lf 53332690034719) (lf 137999716098084) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227907) (lf 630578719991365640) (lf 3227907) (lf 3227907))) (node (node (lf 1335331) (lf 1116991671687872552) (lf 1335331) (lf 1335331)) (node (lf 1468220762757849154) (lf 117656200593466) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 65428391780423) (lf 1103490769752735756) (lf 65428391780423) (lf 65428391780423)) (node (lf 3522861) (lf 7010483406417541988374) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 82470352060438) (lf 1335431)) (node (lf 55528357437477) (lf 14227767336) (lf 55528357437477) (lf 55528357437477)) (node (lf 118760544960648) (lf 123158993305676) (lf 118760544960648) (lf 118760544960648)) (node (lf 62129454243881) (lf 1130494775867523092) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 253969) (lf 3408241) (lf 855780693203468336) (lf 253969)) (node (lf 1417261) (lf 7822239236948668891180) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 8486511192379956658252) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 134700912476192) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 117108525670533) (lf 1117015861950873696) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098981675319574676) (lf 12080463924) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1777879) (lf 1080987063388209242) (lf 1777879) (lf 1777879)) (node (lf 1153058410315284696) (lf 138001460625470) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 121506572230797) (lf 954848890023739420) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564830) (lf 918834387998048310) (lf 1564830) (lf 1564830)) (node (lf 53332690018337) (lf 1130493675550572552) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326221) (lf 855758702970912776) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 7010510433512864399392) (lf 4630814725)) (node (lf 1026919682631049348) (lf 1117004865827602472) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 113263389532354) (lf 14362034262) (lf 113263389532354) (lf 113263389532354)) (node (lf 109412288176133265261609034) (lf 1130534358286712852) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 3288473613) (lf 3506553) (lf 972881980096708670) (lf 3288473613)) (node (lf 103915728511117) (lf 11543756844) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132995510293) (lf 963886874530332756) (lf 51132995510293) (lf 51132995510293)) (node (lf 811091) (lf 1103490771363348516) (lf 811091) (lf 811091))) (node (node (lf 118209782145171) (lf 6641602571436743295004) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 963869283418030132) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 1026943868799320160) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056413) (lf 1130525565549002822) (lf 2056413) (lf 2056413))) (node (node (lf 6375596059) (lf 1035913683316555804) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 8412724203990356328502) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 1130522262853320712) (lf 7181475939) (lf 7181475939)) (node (lf 3162395) (lf 7010501415318493364236) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1122313) (lf 3539291) (lf 7010555471708161441828) (lf 1122313)) (node (lf 26940786663461) (lf 136347495645224) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062970472097464516) (lf 15033253984) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175177901) (lf 1130525562327777302) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 963856091224653852) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 1026915280154820652) (lf 1450033) (lf 1450033)) (node (lf 52232641470535) (lf 8855464092651374805076) (lf 52232641470535) (lf 52232641470535)) (node (lf 1859795) (lf 1130512369261789222) (lf 1859795) (lf 1859795))) (node (node (lf 118757994446984) (lf 8264961085922410414108) (lf 118757994446984) (lf 118757994446984)) (node (lf 34638710399019) (lf 98964503085108) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241755165) (lf 9150666050922397696102) (lf 6241755165) (lf 6241755165)) (node (lf 69826438225983) (lf 1103503968992739416) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 53328528777233) (lf 1080958476085461032) (lf 53328528777233) (lf 53328528777233)) (node (lf 15369609413) (lf 16107044922) (lf 15369609413) (lf 15369609413)) (node (lf 107598678076773038304034852) (lf 1130493675819008012) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3162407) (lf 1071933684510949388) (lf 3162407) (lf 3162407)))) (node (node (node (lf 81000833945388945089052676) (lf 3506533) (lf 909818391173873702) (lf 81000833945388945089052676)) (node (lf 7046832169) (lf 131948912394280) (lf 7046832169) (lf 7046832169)) (node (lf 7449862223) (lf 16107159664) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332567638062) (lf 137999044706330) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 46732801187861) (lf 15436144742) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959873587) (lf 8486322028001467220020) (lf 3959873587) (lf 3959873587)) (node (lf 9076770979996205891734) (lf 8486511197877514797142) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147447) (lf 1130525563669954602) (lf 8121147447) (lf 8121147447))) (node (node (lf 10604478619) (lf 136349911810076) (lf 10604478619) (lf 10604478619)) (node (lf 4094009373) (lf 12214550582) (lf 4094009373) (lf 4094009373)) (node (lf 69825364451415) (lf 138001460928574) (lf 69825364451415) (lf 69825364451415)) (node (lf 3350935) (lf 7969687068957837836296) (lf 3350935) (lf 3350935))) (node (node (lf 6644080675) (lf 918834384642424872) (lf 6644080675) (lf 6644080675)) (node (lf 13893165251) (lf 131948912263226) (lf 13893165251) (lf 13893165251)) (node (lf 108203214755541699262988326) (lf 134699570298892) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424565) (lf 6494001593950499291158) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 548869) (lf 3277113) (lf 6494019608349008805910) (lf 548869)) (node (lf 11476967587) (lf 1026920777309929512) (lf 11476967587) (lf 11476967587)) (node (lf 15503909063) (lf 126450951569466) (lf 15503909063) (lf 15503909063)) (node (lf 135805189808295) (lf 1130525561656688652) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112710479126669) (lf 3178857) (lf 999890383721447462) (lf 112710479126669)) (node (lf 58827026571307) (lf 136347898544168) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040714439) (lf 8486457149184428113996) (lf 16040714439) (lf 16040714439)) (node (lf 16108085478) (lf 1130534358689366042) (lf 16108085478) (lf 16108085478))) (node (node (lf 14295408787) (lf 963886877550231636) (lf 14295408787) (lf 14295408787)) (node (lf 12282388627) (lf 1008905279020417076) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 8855464093750886432854) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 1130514568956166192) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236557) (lf 8265060165114212745244) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 131953610063926) (lf 1564735) (lf 1564735)) (node (lf 123710025162911) (lf 1103458883646619656) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178761) (lf 738665112659066888) (lf 3178761) (lf 3178761)))) (node (node (node (lf 873787397950718084) (lf 3227975) (lf 7969741122048971030554) (lf 873787397950718084)) (node (lf 99517413499043) (lf 15435874344) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829040083011) (lf 136353133035596) (lf 58829040083011) (lf 58829040083011)) (node (lf 66528037642281) (lf 1130507970007253012) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9961593105864873607178) (lf 3359091) (lf 8781623053369664536624) (lf 9961593105864873607178)) (node (lf 33538124898341) (lf 918828887084318764) (lf 33538124898341) (lf 33538124898341)) (node (lf 5839151123) (lf 8486529206778466173004) (lf 5839151123) (lf 5839151123)) (node (lf 140753663541484) (lf 134700912672800) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1252030385236402194) (lf 810733698323644444) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 4228309031) (lf 918833286070501428) (lf 4228309031) (lf 4228309031)) (node (lf 1777877) (lf 126450951569498) (lf 1777877) (lf 1777877)) (node (lf 2056315) (lf 1130534361105285182) (lf 2056315) (lf 2056315))) (node (node (lf 8117414157133615939732) (lf 1008892084881145884) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5033730115) (lf 954863185017077814) (lf 5033730115) (lf 5033730115)) (node (lf 12986944727638820388896) (lf 1130500272620437512) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3293455) (lf 8191327221019652587528) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000375941) (lf 3473749) (lf 7969903254934091546656) (lf 10000375941)) (node (lf 10846928735012546469922) (lf 116555346772008) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 44535388921925) (lf 131955757547606) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742821) (lf 1103472078725873686) (lf 7315742821) (lf 7315742821))) (node (node (lf 3288604689) (lf 3416479) (lf 999907975907491910) (lf 3288604689)) (node (lf 8707709976289488437388) (lf 9150503889449974857772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 117112149942421) (lf 9150548947436481200212) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056437) (lf 137999715794980) (lf 2056437) (lf 2056437))) (node (node (lf 10805764233) (lf 7527082315773431414812) (lf 10805764233) (lf 10805764233)) (node (lf 1107989974220161174) (lf 1008905279691817012) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 104576584816600607743361050) (lf 1080987064327864416) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2105533) (lf 1130522267282505802) (lf 2105533) (lf 2105533))) (node (node (lf 10805829783) (lf 85770363551772) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 1080963973644107830) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 1103512759717183496) (lf 15504007363) (lf 15504007363)) (node (lf 3490077) (lf 765688909446594572) (lf 3490077) (lf 3490077)))) (node (node (node (lf 145138219352073) (lf 3293535) (lf 7969759143044550311974) (lf 145138219352073)) (node (lf 26940786663433) (lf 1117015860944044072) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970472097415308) (lf 131956697071716) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856929895) (lf 1103472078994309146) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5570256915) (lf 123154362794024) (lf 5570256915) (lf 5570256915)) (node (lf 11216124826914795126800) (lf 9150620983040286703660) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038939215151174) (lf 1035944470984310868) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 991349) (lf 137999850209318) (lf 991349) (lf 991349))) (node (node (lf 50029725442067) (lf 85767947239452) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576050203) (lf 963870381587251254) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832803997) (lf 1117024657439916144) (lf 14832803997) (lf 14832803997)) (node (lf 17249018081) (lf 134705073422430) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805829789) (lf 918833285130780712) (lf 10805829789) (lf 10805829789)) (node (lf 125908377247941) (lf 112157300195386) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074083391570215076) (lf 792710508083281932) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195179) (lf 747678908983590932) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548899) (lf 3473723) (lf 7969849206241004863510) (lf 548899)) (node (lf 12013854883) (lf 100064014286888) (lf 12013854883) (lf 12013854883)) (node (lf 14564253893) (lf 8456585274) (lf 14564253893) (lf 14564253893)) (node (lf 1108012517094375590) (lf 1130485979774369812) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 112711552835717) (lf 3359083) (lf 8191147095726255112234) (lf 112711552835717)) (node (lf 90068884478223274941366282) (lf 7527082324569524437036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192781) (lf 954875279644983372) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 1130496975696117792) (lf 1974385) (lf 1974385))) (node (node (lf 10537312389) (lf 1008923973335646294) (lf 10537312389) (lf 10537312389)) (node (lf 4094074917) (lf 112162266251316) (lf 4094074917) (lf 4094074917)) (node (lf 14564384981) (lf 1035945570495938646) (lf 14564384981) (lf 14564384981)) (node (lf 16577781943) (lf 96765278486576) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129505521677) (lf 8855355975473992138780) (lf 51129505521677) (lf 51129505521677)) (node (lf 69823216705567) (lf 7896125297933001785398) (lf 69823216705567) (lf 69823216705567)) (node (lf 123160269275294) (lf 1103464381204840456) (lf 123160269275294) (lf 123160269275294)) (node (lf 3293449) (lf 7969741112153366380552) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 792718203792261146) (lf 2483101701)) (node (lf 125906229502117) (lf 1032232) (lf 125906229502117) (lf 125906229502117)) (node (lf 99739700883462732043010058) (lf 123159530176596) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030211084331) (lf 1130514567077117972) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1302663) (lf 3506547) (lf 7969885257028256448574) (lf 1302663)) (node (lf 90673421238059478307651620) (lf 117659287601196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134467) (lf 1035940071595622476) (lf 14430134467) (lf 14430134467)) (node (lf 140753663541424) (lf 1130494776941264932) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10256777044239291965458) (lf 954848888546983964) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 34638307680295) (lf 7896161325630509187124) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711950553) (lf 136347495776346) (lf 16711950553) (lf 16711950553)) (node (lf 1007675) (lf 1103503967650562116) (lf 1007675) (lf 1007675))) (node (node (lf 1302559) (lf 85770363420700) (lf 1302559) (lf 1302559)) (node (lf 5570650179) (lf 9150548930943806783542) (lf 5570650179) (lf 5570650179)) (node (lf 1013431976714764448) (lf 1103490769484300296) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277077) (lf 6272568601973985820684) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 972865487422292000) (lf 13221666949)) (node (lf 10847144912193109418018) (lf 1008923970718318632) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 42336231399437) (lf 15301640282) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194637) (lf 1130500273559961622) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715085) (lf 3539325) (lf 8191327257303536304202) (lf 10805715085)) (node (lf 7449485359) (lf 9150539918246993887276) (lf 7449485359) (lf 7449485359)) (node (lf 9003002017000365523092) (lf 8486511196778003169364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056439) (lf 134701181108260) (lf 2056439) (lf 2056439))) (node (node (lf 14563942549) (lf 8412526031313100505116) (lf 14563942549) (lf 14563942549)) (node (lf 3691421737) (lf 8855464075059188760628) (lf 3691421737) (lf 3691421737)) (node (lf 6241869901) (lf 1035953267077333092) (lf 6241869901) (lf 6241869901)) (node (lf 1941725) (lf 134704670638160) (lf 1941725) (lf 1941725))) (node (node (lf 12819095707) (lf 810742494416699432) (lf 12819095707) (lf 12819095707)) (node (lf 13758931139) (lf 14227767354) (lf 13758931139) (lf 13758931139)) (node (lf 59930430971973) (lf 1103464381473275916) (lf 59930430971973) (lf 59930430971973)) (node (lf 3244321) (lf 8781442889593360089100) (lf 3244321) (lf 3244321)))) (node (node (node (lf 221195) (lf 3440993) (lf 792724800862027814) (lf 221195)) (node (lf 57727112241161) (lf 1080989262411497512) (lf 57727112241161) (lf 57727112241161)) (node (lf 6376005711) (lf 131956831289446) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574823) (lf 1130500273828397082) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161191059) (lf 12214255627) (lf 14161191059) (lf 14161191059)) (node (lf 16107577516) (lf 1116987274044571692) (lf 16107577516) (lf 16107577516)) (node (lf 122610110881943) (lf 1117009264277127252) (lf 122610110881943) (lf 122610110881943)) (node (lf 2040053) (lf 1130511270018580522) (lf 2040053) (lf 2040053))) (node (node (lf 85231410240267290920763402) (lf 116558702215196) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 94905178115550791936065562) (lf 1035927976698921014) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690034775) (lf 137998776573974) (lf 53332690034775) (lf 53332690034775)) (node (lf 3187075) (lf 6051162634893771505672) (lf 3187075) (lf 3187075))) (node (node (lf 15100813469) (lf 1026919677798285352) (lf 15100813469) (lf 15100813469)) (node (lf 8412670172895966150788) (lf 1117009263874179130) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616103) (lf 1130507969470382092) (lf 61029942616103) (lf 61029942616103)) (node (lf 3326251) (lf 909808495569223700) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335429) (lf 3277119) (lf 891795196571336726) (lf 1335429)) (node (lf 8338730055520019054755) (lf 136347495383080) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14497136836) (lf 116561923440716) (lf 14497136836) (lf 14497136836)) (node (lf 66527500755045) (lf 1103472078591655956) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918828891648401540) (lf 3285391) (lf 7231979457584931782704) (lf 918828891648401540)) (node (lf 1409195) (lf 9150395803058917769260) (lf 1409195) (lf 1409195)) (node (lf 101553901350691461298487312) (lf 1117004865827717196) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856716849) (lf 1103490771094913056) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14295408773) (lf 1117010364392734806) (lf 14295408773) (lf 14295408773)) (node (lf 99517816152213) (lf 123157382692916) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930391) (lf 1117010363788755030) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147481) (lf 1130511271360757822) (lf 8121147481) (lf 8121147481))) (node (node (lf 88521223397517) (lf 8265096193911231774748) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732696719070564040734) (lf 8486421108292781178934) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332690051161) (lf 1103469878763061256) (lf 53332690051161) (lf 53332690051161)) (node (lf 3244301) (lf 7969786148149640167432) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3490125) (lf 8191327230915257237530) (lf 4630618117)) (node (lf 1026919682631049378) (lf 1026932871938015272) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 113813212455107) (lf 131955623329876) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076801067) (lf 1103503964429336596) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1187857) (lf 3424633) (lf 972881979022901310) (lf 1187857)) (node (lf 95119232770189) (lf 11543593004) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972369477) (lf 1080976068272013388) (lf 48933972369477) (lf 48933972369477)) (node (lf 974931) (lf 1103486373316771876) (lf 974931) (lf 974931))) (node (node (lf 12282224791) (lf 1035913683047612444) (lf 12282224791) (lf 12282224791)) (node (lf 65425170161687) (lf 954862085505450036) (lf 65425170161687) (lf 65425170161687)) (node (lf 51133398212635) (lf 8486529217773582450784) (lf 51133398212635) (lf 51133398212635)) (node (lf 14020074998952721350716) (lf 134703462613062) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 6375612447) (lf 9150593952646429409308) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 1035927976699183158) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214430691488) (lf 134699301863432) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3277079) (lf 720652913172807692) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1237127) (lf 3440987) (lf 7010528450110397169700) (lf 1237127)) (node (lf 1035927981061849222) (lf 117656200593448) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939107644646129676) (lf 16643981402) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315497005) (lf 134700241387542) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879587985) (lf 3441023) (lf 999917871512141912) (lf 11879587985)) (node (lf 4228243495) (lf 963864886713696300) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721031) (lf 1008922873220038740) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056419) (lf 1130496976098770982) (lf 2056419) (lf 2056419))) (node (node (lf 972865490509791368) (lf 7527091322972686172188) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 171527438237736) (lf 1035926878798266420) (lf 171527438237736) (lf 171527438237736)) (node (lf 6510321693) (lf 1080990361923174502) (lf 6510321693) (lf 6510321693)) (node (lf 69826975227999) (lf 16442523728) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14966841503) (lf 918828887084204072) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 15301640250) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280612) (lf 1103469879031496716) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195173) (lf 76972793921548) (lf 3195173) (lf 3195173)))) (node (node (node (lf 24740152582149) (lf 3391845) (lf 8781505954281794551846) (lf 24740152582149)) (node (lf 7046766629) (lf 1080990361923141672) (lf 7046766629) (lf 7046766629)) (node (lf 7449731147) (lf 16643981418) (lf 7449731147) (lf 7449731147)) (node (lf 69826438324303) (lf 1130512368456482842) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161240211) (lf 14362402902) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 7896026217641687826484) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1117010363385856086) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523817079) (lf 138000118448170) (lf 8523817079) (lf 8523817079))) (node (node (lf 87421711769747) (lf 125354795368476) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094124061) (lf 112162400469046) (lf 4094124061) (lf 4094124061)) (node (lf 69825498701911) (lf 137999850315814) (lf 69825498701911) (lf 69825498701911)) (node (lf 3252619) (lf 7969624018563054534664) (lf 3252619) (lf 3252619))) (node (node (lf 2617548835) (lf 98964502642728) (lf 2617548835) (lf 2617548835)) (node (lf 1468229558850871362) (lf 123151745499194) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 61029808136231) (lf 1130512367516958732) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178801) (lf 720658410730946582) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 8191327228716233981974) (lf 1597575)) (node (lf 55528894308389) (lf 14362001448) (lf 55528894308389) (lf 55528894308389)) (node (lf 14497136776) (lf 125358016593996) (lf 14497136776) (lf 14497136776)) (node (lf 66527500754985) (lf 1103475377126588436) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647185) (lf 3441009) (lf 891809490222497840) (lf 647185)) (node (lf 26941055131685) (lf 8412535047308448284716) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 1008918473831350348) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510992432) (lf 137999447359520) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 117110136348821) (lf 1117019160485757030) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098977826827436180) (lf 131953475846196) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711885015) (lf 1117015860944044122) (lf 16711885015) (lf 16711885015)) (node (lf 140754200477940) (lf 1103500668712976446) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 88521223348365) (lf 8855392004271011168284) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819284126) (lf 8265096208204882935862) (lf 12819284126) (lf 12819284126)) (node (lf 53332689952801) (lf 1103473177297993736) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162383) (lf 8191237149027105013768) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3342673) (lf 7969741125347505913888) (lf 9463472261)) (node (lf 1368103) (lf 963886874261880872) (lf 1368103) (lf 1368103)) (node (lf 13826097355) (lf 123159664394326) (lf 13826097355) (lf 13826097355)) (node (lf 109412288176133265261609002) (lf 1103466581167652886) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 5435957261) (lf 3187075) (lf 909835983359918150) (lf 5435957261)) (node (lf 103915460010125) (lf 7822338316140471222316) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400632900) (lf 8265105231896812109908) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 811059) (lf 1130512369127571492) (lf 811059) (lf 811059))) (node (node (lf 7896026205551422750854) (lf 94568469331996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322663) (lf 963869284760207412) (lf 135802505322663) (lf 135802505322663)) (node (lf 50033349713947) (lf 9150621011627589025888) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056381) (lf 138001997692998) (lf 2056381) (lf 2056381))) (node (node (lf 4228112407) (lf 8855473069064303984668) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 9150593966940080570422) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 1103503963624030216) (lf 7181492323) (lf 7181492323)) (node (lf 3195163) (lf 7969732107153134878732) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1188972292932182020) (lf 3162463) (lf 7969786163542802956324) (lf 1188972292932182020)) (node (lf 2751782949) (lf 8456454184) (lf 2751782949) (lf 2751782949)) (node (lf 990904631520952460) (lf 136354475212896) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906676941) (lf 137998776467478) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 1105960) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688745) (lf 8855464070661142249516) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232641470487) (lf 9150611997831264501844) (lf 52232641470487) (lf 52232641470487)) (node (lf 1859763) (lf 1130514568285077542) (lf 1859763) (lf 1859763))) (node (node (lf 118757994430600) (lf 8412535038512355262492) (lf 118757994430600) (lf 118757994430600)) (node (lf 34638710399003) (lf 9150666023434607001652) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101305045) (lf 1080990362862747750) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902529118) (lf 1130525566756962392) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1297054836638056464) (lf 1116987273641295912) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 13758931077) (lf 16643981370) (lf 13758931077) (lf 13758931077)) (node (lf 130307497435301) (lf 1103473177566429196) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227943) (lf 675621314945531924) (lf 3227943) (lf 3227943)))) (node (node (node (lf 81000834017446539126980612) (lf 3359079) (lf 8781559997477323096102) (lf 81000834017446539126980612)) (node (lf 57727649128457) (lf 136347495776296) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893198023) (lf 16644030584) (lf 13893198023) (lf 13893198023)) (node (lf 110621361578709332299202606) (lf 1103500666297057306) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10182836931262867980292) (lf 1106026) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282405043) (lf 8855256909476329340980) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061472918) (lf 1008923971389489238) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800679) (lf 138000118644778) (lf 8523800679) (lf 8523800679))) (node (node (lf 10470252690) (lf 10470015004) (lf 10470252690) (lf 10470252690)) (node (lf 12685058221) (lf 123157516910646) (lf 12685058221) (lf 12685058221)) (node (lf 105784551419033653416149022) (lf 138001997799494) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3449251) (lf 7969714090555602108424) (lf 3449251) (lf 3449251))) (node (node (lf 2886000675) (lf 954863182198259752) (lf 2886000675) (lf 2886000675)) (node (lf 14430036163) (lf 8456454202) (lf 14430036163) (lf 14430036163)) (node (lf 131407143526567) (lf 137998105182220) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473717) (lf 7969741119849947774998) (lf 3473717) (lf 3473717)))))))
set_option maxRecDepth 524288 in
private def p44476 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7248ba4a198e761ce453a8a810cde1ab453e4a15851228643398a1493b3276c4f0867313b145d67478eeb1cda3bf477980c7059e01bc0708a1388fa45d2142c73f0e760a148e691d114260b04532c20d0535284e1cd8f5b064a474419e8e6110663aac8c291d5024e1ed43bb87a323a60a148d082b51e0201c439e873901920e740eb8f6b0b6645bc2cf80a714ca0a2c50951d98bd60fea8ebc1cf0739475606d80e1233e3a1a8e9d1cd1daa09dc7b651d1873a074c8b051cda3420a1415b82bb1e023c5403882c9073a06bc0eb81c91ed63aac8b780c7014e1e8c3bb87df239a3ba41329187239f0c941cd51cd873a06bc8d08285056e3c0403882bb1e2a0b240eb8f6b22de074c73081c91d56031c05387a30eee1ed40e78e8701c202bc10291cb84a647261928126a38f45e47ad51c5828638f28e1c1b9024d47060cb817ca37b22fc3ee51a19c1a20cc75580bb00da1cfc39e91bd1e0247041ce80af03ae074c0e78f6b1cc23a1c0d4818701c245bc8c291a1014e0b447748253064a049c3d887b30ede1dcc3e587bf03c205c40b785730516271a8e0c39d1c1a0a144198eab0042467c7438187237a3c0439f873b058a081477482d1004a02ec8c2806d0166075c0e984431ed639847a6916f01c245d629e9174a37f23043df51bd9c1a0a148dd88331d5602ec8c2806d053a0acc14d8ed50042009401a919f1d0e061c03d87930ede1ef41ce80b303ae074c2218f6b1cc23d34070853d02e146ee39f873b236e0b0a8dcc0ab073946de16391b5840e0a6a8d9c46b1eb546c634d8f6ca20b111465584591e823ccc7ad846d074a46b47b584810b1e164c2ca84d3220946be45f8822a35b11b40de80a70f3e1e8c3b787771072209c249856f07e946ae3df91a991821e828bac1710f7e2b4e3b987a1014d0a16142883383920e723e1c32507410a1656982971e023aac8c2839d0156075c0e981cf1ed63984743916f22e645d414242878f86225c419428581c201c48d080a7050a0a1c607816f17f61ef42b9876f0f9607828d0c0e12341469e03882c9018e469a8c6d18d0f4d469e0ef80a722f61f2a8d2c76f0f0e017a8d1c0e1014e46863cf87a10f461dbc3b987770f961efc3da81e102e215bc094519f839e06028cec77723371e2c03351998f6e465644b87e0a313049c02f91778f6222fc3c34ad583be03fc3e687ad91821eb2569c39d15a62b548ca4ad3a3120a5c78086d90d9e02ac0eb81d3039e07247b58e611d0e03848bb8f4d19563d0428084e315a545868b0839aa32f234c45351958db21b3c0eb81d3039e3dac7308e870a7a3d346558f410a02138c56b47d58faa464e0fc9191862600e4111518f8f7207fc8c6c2470ef61f8a56ac73d0e721b6436781d703a6073c0e48f6b1d0e15f42b9853d1e9a32ac28085b315a9462e65585009123231c448423d8fc6029c3bd87a6846f08dc00b823ca31306bc1ce5185835e06c40d99184a30f07fc12351859cc23a1c8c1c0f103014606171917f814e45f63fb917b917e1e7a8bcc0cb05c61fdc3b7879f014e11ac236916ca2ef3a1c755917322de01bc29e8ad915520a2c0b887bf0ee61e84053917581923d6a8b9c183030a061c71e8e0d22e3011c049516f88f211d48b6cf4119563d328b5c51909f545a605583a0a2cf01648b2c20504a5228602c820504a91e063c088a0a1cf1bdc3b0889ba1ce1c6a3c2c019004a08d23bfc8d111ae1e143bf889b11061a7c13285faa2c712142c951618db61b3c1a4515f8d1a4576059839ca2b71bcc1ed85650991144637985110e41456610782110dc5455e37791558a4a1c723c1c7831179454e09d8348a2a3021c233514f82d206428a6c6f70ff9452e1c0811122931bd417f831ca28f075c1ce513fa27e16928a2c6ef0eca1c728a1c209004d45063818762a27f210c463886ca27b1bcc25485130ace044c26547fd8e521d8a105c73704161ff2455c8ab0d85211645c8844a2771bbc383871ea273216c4398810a26f2104429c8d310a544d606b82eca2671bbc38e484d91a62132898c8b90ff944be394875f0d3a2344469889a90df22dc45c886e99631bc42f0874f099113fe1dd84fe995711fc1dd8442994f329c65586150c4232ca655ccbb0c2e32c2653ccad1956186c6534c85946232343128c848e4b1d9c392512d8fba22fc3fb511da23a1c8a2c5c48503aa13d42c5512b905244a644b87b6a24f02c401351258c9a448e37485dd22431cdc43c820b91722322104c20904161b8a88fc481088544763848588a2371a9c88cc4890169445e07784b2a22b158423151138da21b7427d51118396162a887c7070e4544362358496a21715842335109815202bc0f951078dde1c92882c3f50926440e4119101917e20e287fc105044e009a27fc47f087513e627f86d309f143f639c873d0b6d16366da853d1b8116262c680b30b1143ee119822b004d43e62a7872d0852192487bc5410e6e214c87ac8d3118543ce45a8877918e21da878c2af21df1cdc3f988a3119543b636c86cb0cc643ae2b08754a1d3152c2a150e79166439646988d0a1c71b7436982530c1d33166628cd30a0e3402662c5090a163312870c97b06ee2f7286fc4ab095a009a336c66b0cda029a86ec54b0e5a15bc2528540a1b7436c1a98b7b0a122dfa86dca1f0a12288a38dc6e70e35) (q (ReplayFast.packedGroup 6 0xe7294bc2651cd516362c68d94a52b099477252938e721cec2449274a51f1b3c36c80b303a6075c34691610c0a1404947529181c24962947cabd13aa2ac4557857d251b09f47b4528b8db61b3c944d20f06914a1e36b86cf250b183c34652838912163a940c3a90021496e23c847524b549fe1398eaea4fb0334913527b81d6467a93cc0ab22e149de93b92791b9a06146ea5279831a061c70852779c2a39940c58dd8a4eb1ac434452738d0e1a34347846905cd2f265e48e41036239128eec1af1d1e06c40d98e6d2306393233dd1dd0cf549c609380e101ba384233dc7a50fc2029c33d824ea3530a3c05391a90fcd49be9288f44a4db3bcc6558ef0a4d707fc2fb824ea4d3461c12685f71de1499e0938e4ca4cb09741338d9ca4c71f3c930c8b10f154936133924ca4bf18e476f525d88ee11ec92dcedf19563b7292cc0a723c204ba92bc4d309c6164c77252558196029a404c8d31011494e1958bc2a4a332ac79c524f818e030c6cc51e598da47943378c78979306cc0dc8e64978f2f245e3866f17854936016805ea4971b6c36781c906920e82924cedf0bee3cd2923c8c10f2945fe8bf82e4a48b17dc2f78f3ea48739ac73c85f7195639da920cedd0bda3b9a87ac6c30e6e43d4453523fa4761d8a91ec6e7229a48ee39b90f511a148e68728874a46f3ce49178f54a46b175c8cbc6c3232e21d2919c66f0cce34c2918c0490125476e8ed87dea45f12148fb522d8362061c053807d24571e7c45f8792a453012c04b5227807e024a912cc0b0cd2301a4dfcd29181205a44df52239dee488634b91e48edf00ac90e806304921e1c007876f10460fda572c66915c9487e23b847b1e691dee90f92050fc648743bd8db51056480a90fce6b1dbe18e41d48c071a4e0fdc0b5877d905a029c3be87a8a43b1f743f1876f0ef61e1c41591c8a437018c00282488eef1ddc90cc7a3014d45768ae82cf22f639b47788ef71b4a11ec34b8d29181205ac90bc0a70f3e1e8c3b787770f0e209c8e4d1c900c54856053921387ee1e8c908c8b1104d483e0e9839ca41b0adc14b520b9dfe1c6477d4d5780e20b3c90584710d2e355c6948c0905120b943fb876f0f3e1f74053920502d639aa905cee11e72481423d87e30ef620ac1fb83f90752134c7a292098902164a903c1f5053548160ff8248a4070ea41fb52018752138c1fd51ff8bee0fda8fec021053547ee123918703ea0a6c77551f9a3823a428fbc4f50b2547d623b847b23e73c1c6558f04a2eb18e41d4853d08691dce6558f3c850f0a1c8dd8297050a1dcc6f2883322e947b606d80e1233e39b28baceeb017a01b41678e8f07360e7419e81af03ae073c7268efd22ea39b23b9c285050e46ec39f873d00e20b548f6883307360e74192833d035e075c0e781a923e60a8c8fb847d017a0a8c3b98e4523ea39028fbcea51d0647d60c3893e8ee70b5403880a70f461ddc3da81270ee603847414773824e04b400580e109c61dcc73b8cab1cf147ce6ec8dd11c0e3754063847d23e303848ef51ef80be000c09351d5819611c48ea42e785ce029a8f6c285050e37ac41982d500e23a441cd839d01760cf40d781d7039e393c7868e6f22eb11f40c391a2850f0a1c142839d035e075c0e981cf03920e6c1929174a3d7478405351dfa3be029a8f4c8b10f69479e7b4869523cb31f463a867318dd45d68ba87390e761aa45148a2f0cd228aa8f1c73b0e721aa28f0c7b523b722c43d1517594ca0814024805904aa476c8ba51df8f4a47768948126a3b71b5c367860923b609ec13e8dc4a3b71cec36b86c70802104c208802702b21784082823aa2eb45ec7488e6f1dd6393c78682d501c211f409387b50eee1e8c8ba80a6a3ab029c34b82e78f4e0b9c3fdc77b0ff5474e8e68e83038239028e6c1b9037a39728e4c00707ed468631c8e54a2f701bc0388e6ca2bb032c0618db8850f0a1c1ce49d9833e45c23f2c8bf0f610a1e143873f0e7629941608059050a1cf436b86cf015606bc0eb81d3039e07244ec807105aa45ec3f2825522ba00fc04981a70206009c8c2c4010c1145ee75a8e491cd23a2c76680c708fa468c0c181850126011c70c47e5850a29944ec82d500e207240e781d303ae06bc055873f0e760b043f28e911cde393c786847d15b2369c01f80930306468c8bac0c91e112b6601780c11433017c50ac0a7142745ec3c347e5850a29944ec81f9039206bc39f873b05820a7c3f280c701963a7a3f2c2d500e2284c3fb876f0f3e1f941478abd0cee029a509c2d505c527660e481cf03a6075c0d78eeb1cda393477e8e8f059e01bc070847d018e029c3d187770f6a47241cd42878e7e1cec53282c1050a005c0108025233e27641ce80ab016606bc0eb81c9012e024c221844503060a1c0e98a14850f00848cf807105aa286450982711cde3c3478380e108fa14f431c8433050e05c23b9c2d500e211dc31c8ad9051e1f9c3b987a1014e031c732853d1d49284e75a8e691d163b3476180e1018e284a8aec27104ea369a50cc73f0e7629941608a1907420cf472782711c912866010919f004a02cc0eb81d30886393c7248e411caa397414f86390a7a2b6250ad1751c99276639f873b14ca0b04142839b067a09444ec8a19142a39348dc915d004a110c010919f14ca39b40dc801700b2024c05a818303ae) (ReplayFast.packedGroup 6 0x230445887930ee21f7c90382611c924bf472681ff084e093c0bf85eb03061a3403d8e6105121d745ba5207a30e091c9038e4ca58b460c0e78bab1ca20b5c0e28e450182028436d86cf047e0d340b092cb1c9e099c47792c49757071402e8bab26364c8e060924f1d214c6e5d580a102c24b2c0e281d1035e02cc98d826704c23a4475a91b5112e1edc3e88240a63702840d7932305ae46228ccd187048e481c7475189a3de21a43f18247001600148c44bab814207440d7931b26460b5c8cc8bab23de21a43f19187048e4cde9038efca3df1e3c3dc91eea3334c6c99182d7014207140d780c10172376494e930b1c2a3a3c06e91872332049a5d5d31b26460b5c05081af01662eac44b87a50fc2091c12680090bd6029c346933388fa45ba5d5d31b264602848c181cf0db61b3c11f834d26664cbc5d58a0ea66b476c1264bab8142460c0e786db0d9e08fc1a681c503a202cc39e86d70e721d742be85731d561a3430785b3080e2eaa999c0a12306073c36d86cf047e0d345be53238142460c0e786db0d9e08fc1a681c503a206bc94f8e931e46030402f87870f161e3445f88b1112e1ec43e7932f024e04b45dd80db0aee4c8a998ce9b19563a62997c7d10f6e06bc093812d01b615bc991c17f0306078298dc1c504c209bc991931b26574cac768532d8eba0e5a995d2fd1dfd4ca605383970f4a4c9e44b8816a64b3a3c97e8e8aa6470304754531b8142058496581c503a206bc05991b5112e1edc3e88ea9048306bc09381df01b64c6a050c1cf04820ccc05088f184de3c92120c161259607140e791831c8a394406082d704824c4c13392c511e20e2c48252c5a306073c72881d11cba4c5c0d780a723021e7c14e88bf052e1fdc72682e905121a3c9628be08483460c5a18dd10056074472e9317039e394416b81c51c8a03040d7931f014e1e8446087710f3e22fc3c3879302c24b2c055805f0482109c0bf818300f64c8614e82ec884f460c0e28e450166008c06d80eb088600447078e55084e063403e4b43a306074472e9317039e394416b81c51c8a03040d7931f014e1e7c45f8787253a383c016805f04c239245a19230a63f01c40368e4d263b4c2c6e8531788ea11e472a8cab1ca502860e281cf06664a7c74980c100be1e1c3c488bf11821e7c3d88795262e028416582d11e063bb414b930b05360a746f7802100f64c6e0c1817ea62f073c0e28e930182074479181af262e389c06e812909c63c646558f1b00e64c6623a80a6a62f073c0e28e930182074479181af253a37bc03680a7262b11d4237847924a23c6a989cf030666393a5a1d183168639228dac2d103fe01c43d287e1014e093c2f586750d1a45bc7b54eb59d6a46d47755311a6223a1a97ec20725f94c461b38f00a61f110c783530d903620b2985c2b5052d4c2691580a6a60f081c11a51ab86ce029c8d5816ea60b029c24c91010f3d4a8606080b91d1a4a846f0530381be037473591831c954c060d7817d17914bfe77583671e054bf61598298a4c7498c0ef52fb809a081411a52f986ce05ba70cc0b925f13736015802d1c3237349188e22a5f301ec97bc06125eb49843cb52f381c2049a978c36705194bbe2a584a50ade150a976c071051933fe67f80a6a5d71a0c974c7390e761a9a973c73f0e7a0bb405580d102fa060407581aca5cb0a6c162480b918e202a971c0c10366077c09392e1a3d21f3a965cb5d23062cf436d86cf23ae0d1a964c69718e92d769648e11167a1b6c36792cb02a2050c5ae8346a5974b2c6ca52df8f6e225c41483f8a5bb22c441383f6a5b71b6c3678344a5b320fc3cec81b0f392d76740873d0d9e1ce436c88331cca0e740e981d71c823a0c27d85b116b94b2e9658e848fdb1fb496bc8690f354b56015802f1baa4b4e73492d181a24b3e15d82eca5970a0451452c981f62cf4514873f0e7a4b241aa92cb259e069c63b89790a5203f461a523181a20aec91852cf8db61b3c0a492cd90660d1a965c6c70d9e1ce43908c76a59303ec36d873f0d8e0c7458e52c78a5a14742c452c5a30602cc0e88689258739743ae8e60a5831cdc45a88c711894afe36786d90a02052427b52bd814e284e5098060a577005401f81ad02fd33fe44b87a496bb13642ce8cfe96b70ea41fa4b478a2a16c259ed2a316791e0e3c1884896871cfc39e80ab038a2d1c1764b3d970a2d741cd8e710e7e1b1c36d8b3d16860c725a3c2bb03592d0e082811102fd2cf651486c70d9e1c9c39c8353069e2d0c5ad87210a3e14bc59e8b47094a15f43b190e91a27235442ac8c710a92d765148b5d06a635925aecd3114521cfc36386db0d9e1ce41a7872116ba147c297831d1a2616246a18105022215bc0bf8e82916f22e445b52b99ce2460c728485190a221cc46d4843918e210a95bc4431e354ad639c873b24e94ace79386971e394ac614d8eeca55f1a5c60652a3a5462f6a956d187048e481c73652a3a5462e123b1c7010aee1d8a955cf1b08ee3c9a954c1f505314a9e0188062a54b0c9c73552a3871631e2950c1c52381460e0e69182a53f00ac0168def1c4e4a76075819902fd4a6623c847508de494473c528f85fa0e2c1b649e1819e2762468c8d311a245324edc2dd251e0a1494c89e113b619a48f189dca53739b431c8e78a5330b74947828704ca09f4773528fa51e))) (q (ReplayFast.packedGroup 6 0x109a9a0d1ef03b6049405081d9018206bc7358edb01c24bcc9a092e30f6a37840c181851162387440a927926923b5c169935186ce0e4a8f7c32b23dd4d2614e930b056e3b6475782cd04e600bc171805f24c21fe29a0c0a11cd601bc06081af030e077c99787d106ce225c76b8799052e0a74015807aa65f0384037932302dd1db60508e7101c201bc0ed812503b203040d780b30e7a1ce40308787117e1db43d8801102520e8c26984430b123c6c2db83a707523c5c2078f18a65707d40ff92b0a6471f043df88b111821ed43e692d382520784950c4d30b2a16228f7c3291db53856017827500bd2eae01592a0884f030405081af25a6109c7378bab1cd24bf473682d1231209bc7424bab818202840d780b304c207dc8c491ef05b221a474387e32645109e0d792d3084e030403792f30f621edc45f88970f0e1e943f08bab1bd63854015826100bd4b4e0608267059646225d5c1af25e61edc44b87e10f6222fc3c380c101662eac969918900be0b64002802f236a4c8e12593038bd61a32969c26104de4caa950c18700f546d678092fd1da92eae0d792f30f6e225c3f587e10f4a01bc06080b3015607fc16880a7049e17ac176868d053a0a3c14691b50cea0d9c0eb8f26884f03040d7842700de4bcc3d887b7117e225c3c387a50fc22eac133826104de38549688ed09c2b06bc0598eb503fe0b44053824f23ea17ac682c68d1e292eae06081af0166462402f82cb05a20b64002802f1d6a092c98585eb0d1a3c02213c0c1014206bc213918905960b44737930b1cd9109e050826704c209069698e6e814306bc05981d1038a02842138bab04823b9474693491dae0a5c14d829d004200940bf844303063b7c03993472542077c97187d12606225c70e8799253a01ec6f04241884e07140e89183016629949a8891126820902488c73d0d9e1ce436c807100e63a3c779926d1956138c28085b31dee167c4884241a6a2299421381c503a2073c8c181af1c2a3bb474780c11a0a09040534d0594ca3a3c059873d0d9e1ce436c82db1e021a3430285b31dee1404778859f09c634141c68bf28483109c0e28a651d1e03045d582409c2b4d645d58427039e06bc70a8003253e049c16991ea9c2b4d649a88bab084e073c0d780b3015e38540bf80210046036c22181270f6e225c3d28829014e0b4c16a82551e363c9c2f5860524023c6270ac1c500ba4cbc99181cf265e4d4c0c193511756109c0b092cb038a06bc053879f0f461e9470a88bf1162225c70c87cb0f6a205c1518289025a3a4478181e10aee0e629a9c2d305923c0a997c18326a2109c0b092cb038a07440e79183035e02cc39e86cf0e721b649a993591c2a029c16982d505163a4c793868d0c0a16cc78e85011e32167c2718bf29c2b2eac21381c5039e460c0d786db0d9e1e7c3d187a5117e22c444b87cb0f6a049c09680dd1c2a4cbc0f08577068e2eea70acdd9253a38529acc1c526af03049aac0c51d3d4d4e0c181c51c320a74973535194ca2eac21381c503a2073c0d78f231d4a3bf4060807105a64d4405382418f3e1e8c45f88b10f961ed4120535183a24d3c7a48cab1e7a11b47aa4bab884e07440e78bab06523c8a9a7c0b308e611dc79e8f6b269b1814346534b8c723d225d5c0a1038a073c0d780b317564a8476d8e8d24b64d1c9a48ed7052e0a6c14e8021004a081c0bf84431d5e060c76f8073269623043ca807b1bc24c2c76c82cd04e646029a5c7cd03bd4d26050934724b6073c76d92a1035e01c416992bca68f00ac0168de1253a38729a2c03100c12eae0598bab268311f4237847922de4cfe34686051e712eae0e281cf1756208c45f8787267e00bc9a08e930182017c13c8f24a6870b6c78053418652109a99fc427039e4cfc1948eb8a67f0c940579164a67b0ca478d533b8e724ce639d86b097570c9421381cf17560ca48ec531f81663b0c65584431d7e0e8c27183f4a3b302cc0578f1b1956110c78c80250746138c8ec825a9757299421381612596073c5d5863926370ca47764bab864a109c0e78bab26364c7c2f59201265a18141948f18a65b0ca4793531f816602bc12d868d040a3b5298dc07314ca109c0e281cf035e02cc98f868d00e629942f592010c0a3c6474c931b1de14c7e7938eab1e024c6e1698ad8975702bc1298259040a17ac9008b431daa09e47b64b438c0a3afc13c8f3e884f02840b092cb038a07440e79183035e392c7228e511cba299406093171c9a01c416980a70f3e1e8c45f88b10f0e209c21383252636395431c8e6116862eaa98dc0b3015e32ac2218e53004a0e8c12d85eb07ed109e8c181d11cba4c5c0e78e510142392c5328e4d05a6071472280c1035e01c405387a5112e205c3d188b1104e1e7c45f8787084e2eac9968e60a39317ac12a4bab81661a3430285eb2392394a213d183084e393c13f8e5e884f460c0e88e5d262e073c72880a11c96299472682d3038a391406081af00e2029c3d3886911321e7c45f8839016602bc2138e49040a09542f58bab1cc21a243478e59258b167c24c4bab81561d7433f868f05e9109e8c184269687460c0508e4b015e4594724842784f2397a050c161259607140e881cf230606bc05986db0d9e08fc1a680a1175639147288e5d01820b5c98b92c5263e2d0c0538dd10f3e1e843d1802b117e) (q (ReplayFast.packedGroup 6 0x2eae3ae806f08fa31648f2853d1e0d241633681d308fa02840d78e6b1ce239bc736875d04ce0a6c48281f523c90626213847d014206bc03881891cd639bc0ff826723c9109e23e879b014206bc0598bab259639ac8c7917b1cda4a6c05386391956110c3d19243084e39da8c7c0a1035e4c2c97e8dd51cd201b40158261143145868d2879e975711f43cd866d038e06bc03780a70f3e22fc3c3818917563a348f79324975711f43cd81af00de029c3d188b1104e062433a87a5112e21943cf88bf0f0e1e4c33681c703a602848b092070eba463c29e8ef3052e4c2c14e8bab1bf5481e0378eed052e4c2c14e8bab1bdd463e3cd866d038e06bc2c0859f1dee028439f873d26164bf40d489af030e47bc6ee51618e7e1cf476d8edf1dae1d7429e930b035237840c389ae8ceb02cc2118443004a0e8c14d8ed723fe49b20c4c79b016619b40e981c708fa06bc03780a70f4223043df87e7105e1e9444b88170312110c1d18cab0f4622c441386751d1a47fc74c46758cda071c05981d308fa06bc03780a70f4223043df87e7105e1e9444b8817031210fc222879f117e20e46b78f1d0b3e124a0c4c06f08fa06bc39386751ade3b6c9958d7d1e3614f431c8bfb051e34c4219843506c20da43ab81889adf1d741b383948ceb19d47494b6b8c722fea3cdc66d038e4d5a33ace9b06ce18e429e8bfa8cdb093400080a1035e39047258e5d00de19b498b86751c9a0a6c1038e4904c21e6c73082d916d608f406180b9263a393a5b5c5ef1cbd1e6e00080a11c82093472e80b30cea393414d80250886395429e8e4b040e392413093170cda01bc0d7873d0e721a342f58a33047a0b5c728924b1c8a39642d9859f14b108f611e82488ceb00041268e5d262e392c33680a11c8201bc0d780b305a21e6c730868d0bd619d412487e310d21e9c0538a33818a39623cdc0011c960b441268e5d262e19b40508e4100de35bc0d787270f36395429e86391a622fec3ab875d06c20da4728924b1c8a030405387a111821efc3f3882f051e10cc21a81898cae00341d783b121ea06240b8479b8cda02cc65584431ca60e8c2fb83f7105621a43f1826b0491093600081d51c96093433ac26f1cbd109e1d192dc849b00040ea8e4b0cda0284720806f03ae394416b81cb1c8a030436d86cf069a06bc059824d049217ac33a868d1c9e39842fb8e531956395423b80a70f3e1e8445f88c10f261f9c2138e4d06ce18e414946758cda0284720806f1c8a030472881af25464d84730867523c919b60fa81ff05363932126c00103aa075c72880a11c82392c0e58e450182093403782d70db61b3c1a681af01661f8c3ee8869117e1e9c3fb879b26260ba4951868f0cda1a24730479b83aa00040e58e4501820284720806f1c96075c72882d7035e1f8c43487a7014e1f7c45888150fd21e6c05986d70d9e109c72681ff06ce0e5414986771cc21a343078e59195611ac72a442781420754720806f03963914060829726160a745d58dd0849b01bc16b81af0166481c3f187df10d222c43d38815014e0e4c1b38e4d053600942218e5508d63962000c6db0d9e0494213916114660e1c199834d04d60004994936501724d7419982d7035e09347868e0726164bcc8c78efc849b038419982d701662dac1b39367049a091c2f581f50d1a0a6c780875d17154d9e0d787e30fbe21a445887b9102a04bc1cb857d23154d96199826b05ae06bc8c4535f88ee11ec9985329884e45845198333024a1b6c3678387069a09ac00082d7018644b4994935d26be3daa9aec33304d64d74000535f80de0b5c9b28efd06ce2da45ba935f16e14d960d780b305360a5c012829d0886460423b8f48a6530b5c199826b018644b4000806f014206bc5b593650eba11f49945365a38e4c448cac29d052d44b6059868d0d1217ac347912d0499000616b80a122d64ab43f188690f4e1e3c05081af1cfa031423780a70002018a5b5cb6b16d128ce8b0826b014228cc7389161024a1b6c367834d2329479616c80c3014e1e7c3d188bf11621fdc3ef82e904921a3c33385eb23c94d8616580b30d1a1a242f5868f049244b689682e894670494213919926c24584050924b1cca09ac519536385363a3a8ccc1cb03ae3a4a8cac32b232922a646388a90d85465699581af232a4d8c123519581661cf439d82cb05a23c0c776829b261600946f784431e3a118c78d844d13f928ce0709161084e049439e873b24960e6c19291951d3614f48cc82cb05a23a44747930b1bb23a7c231844d146546660d7919926c71f8c43487b925e546560d780b31956110c74c802509c60a6c0978e8f0f6e0b448ca9186a6c33c8c9258ea4a6bf06bc059935f049a1f8c43487a7014e10ac33b8f491ed632ac943535f816617ac339868d1ed54b5e03d92d70fc54d76037833305ae06bc05581cb25e61edc44b87e10fd6466413382611d224c94176935b83fe0d9c9acc29d051945ae74181cb1cc92dae2b681250d9e1b645ba85730afa2dac8b58b66a2c3109c74681cb1dca04949258edb0db61b3c1a680a11cd602cc8b08ed7053600942218edf269314f48c5cb7d18b20e2c5e95161884e3a340e58ee5024a492c76d80a11cd61b3c36c836717c22f4c29e857d1dbe462c5e84427884e04948b05341853a49e28f7c261005e017a213d34123de) (ReplayFast.packedGroup 6 0x487e0d781c903a6391414080e109c6019c8bb8128a40f466479181c91d491db605986890d1e1a342f581af240e15b40eb86751e3a03843b683f7104620a445f889710721edc24c92a102511db6003800f0ed9481e059868d0bd6481c14080670f0e22fc41183f707521392903c0b30d121a3c34685eb035e487c0e9920723ff03848ff521f81663c742cf8499107a22c441383f707460ea495b520781661a243478e590b3e0a0424c80671a0b498441e42a5800202840d780b3054a39bc6828f0303a6075c1438e4f1e1a1a349a680e10bd63c1423c91ff89c64b7c0944d05854a02cc39c873b1a0a47d493a8f149a0b000453282a51dd60b4c0508e6f06ce35ec8bd81af01661c9c05387a111821efc3f3882f1a0a3c146558f0722de4d3478a8639181e2fec149829108621d6429b853f0016080c100865702de47961be90f4a2df0b4c1b3800d001e05d421682929a0b02840008a6522f60a9477582d3035e029c3d188b1104e02cc7888d0507ee0e8c1d4930e9a0b02cc2f585ed1a0945ae070866b8652049a23ec75d07290e5e271875d17e90a9605987390e7649d4152427f84fe485a152c66b01420004532917b035e1c9c1438189072e46647498e711afa3c9c7768f23038e0cdc72880a701c21e848c788c10c7214f43df87e7105e05d40b884331a6210d41b483610aba1d5c00783b1075e0a9414743978002299414381890cd602848bd81af22de0cdc05383970f46399474788b106ce2f845ed88270c7211f219bc477066d0e5e0e581c70cd600041438a65031245bc050917b035e029c3d28897102e0e5c3ae916b1dfa39741b3832907250e5e050800114ca45ec1438189035e029c3d28897102e071c1ca83971c9a0d9c720439781420004532917b050e06240d780a70f4a225c40b8329072d45be050800114ca45ec0d78eab2622071c0e58e611ed645bc05387a5112e205c996839288fb0cdc059875d0ce613940e58e9b1956110c23e8e9889cb02cc7a48cab08863cf423ec3a307ed0cde9af847d23c90cc619b833121e9137e3ae80e10a7a18d4316817502e216042c183650aae139426f90f4a3cb11ec0e58772a3b332ac7a442a5854a43d28c7c1af262a029c3d188b1104e3c6c8ec8cab064a3c6463cc4e324b119c60008a651dda02848bd80b3005e07e4008828f074618e495b466ba67600040598689050e463c8f28a65031202848bd81af0cd609ec8e3466b81420004532917b035e19ac13d91808cd719ac3388c78a3cb02cc34492b305c228a4059868923ca2f843348f6d0d363d6a8f2c0b30d1202840008a6526220a2434a8efea31f0004059933b0d120a1c53280a1231e31f462a8bdd18ea0a247808e6d1dda1d740b6816907163bf40ea92e31c99463e0008a6501664cec3448287031202840d7917b05ce31f45ee8c750cee4c447934ed1a43e3d042398f4c8ceb3c8c0ea8e508cdb1e7c053424d86ce2a920c4d353059a3bb2000c66d038e000474680c1014239ac0378675035e0934772925b014e1e7c45f883901660624344868f258a3b82000c6750166062434685eb0cda071c12680a100023a0c752806f0182463c76891a581661a3436b86cf0c1e3d54655846b1e91463e000824d04de3da2768c1af014e1e8c45887df047a481499b40018cea02cc0c4868d0bd619b40e380a1035e00047688e6501824a648be829b004a07d4221823d00e639e28bed17b1cda07fc11e4ed1800219d405981890d1a17ac33681c7035e01bc768917d26aa08f423a8479266145f60fa81ff26c53b4603780010cea02cc0c4868d0bd606bc36b86cf0182183c1f88cab1da207d400281ff053649b423a8a189da308f42378bab88ea3d12482c0a722fa0ba2000c001031219b40e3824d0142099c130826f1d523a1478880b30d1a1cf436b86cf0e72183c76885b31eb232ac97e859f1e963bfc29e879b86ce2fda000c6750166062434685eb0cda071c0e9824d000206bc95c8e9326563c8c03780c1262a23c411e46758cda071c0e9824d0002028439f873d0e721e6c16b82cb05a24ae47498f231dda3c0c9858f25035237bc2d98f1d04de19d23cdc66d038e074c12680a10e7e1cf439c8e6b1d1a3b6c77282d3059a3b5c76c930b25fa3b9c0d48de11d5e16cc77082790ceb061c2cf8932831319b40e98189084f109c16c82db1db5109e77482d71e4d06263cd866d038e074c12680a1035e06247748e871d563c9c7b5916f00de029c3cf88bf0f0e109c780829b040e47bc76a442781423a1c03781af22de029c3d088c10fce1efc05980ab06ce07fc146829d22e605bc0b9800d0a7a3d34655843f1e8211148d68f5a83131e6c33681d3049a02840c48ee51e463a0c2138efd06ce19d423b847b0ee71dcc7a44675884e3bf40ff80a11d0601bc0d780b3014e1e843d188c111621f9c41382930c723d2465584431e7a0e8c8ff442781423a0c03781af01660a6c012820708863b347a48261005e11dc50c41898f3619b40e981af08fa109c0c4890500de029c3d188b1104e19d45d58edb1dbe1d748c74baba34a2eac13382611d6946960e981f526560a6c3ae8ef3231f14f462c4bab88fa06bc03780a70f4a225c432879f117e1fdc0e9823d0bee2eac2f5847d035e02cc0578f1b1e323bb4781853d05360a5c012829d081a0b94269866f0b05)))) (q (q (ReplayFast.packedGroup 6 0x22c43da9175014206bc0ec9315239f473c9795315a2ea4acc00080b3015e397429e93051ca945d617992b3072202840008a6522f606bc09281d30cea3bb479382d5014e1e84460882f231e45d478d518f81420004532917b256606bc17983911e4e3bb416a80a7016602bc982416585e60e441f880a1000229948bd86cf0db205a40b2931503b6071c0e481cb240e39442808eed1e4e138c16a8cf30c72463a98ac67103ae0e44338828503a60fc40008a650d9e1b6428092c30cf30b547268efd09c633cc33c8cf8a58719c40e982a50002060c17992b3014229948bd81af014e1e7c3d188bf11621e1c3da92c3030e4c5409484e31c0e48c4766935d84ea2b6298acdd12462385472452c3835e481c7228dcd89c604a2338c18305e64acc1c882a501420004532917b035e3bb47938e9305aa06140c380a71c4e37bc3d0923124f2230475c829d0ee21f9c33842f3a5660e44050800114ca45ec0d780af070e4c3c05387a10f461e9446088b1112e1efc3f3882710ca4dd46e681c7039637cc17992c302de4dec00580df01c20a34707829d26f2278472482a91ba14b0e0e581c70002299405080b326220d9c98a8e4d1dfa3bcc271844307460fd26f9d17b1be62ffc0ba80e1258537ce98883671c9a3bf43ae84e30b050bce0c180a1000229948bd92b3035e0e4498780a726ea37340e581c70f4a225c40b87a31162209c3d088c10fce1efc15280af02d24dec1798df326c24d749b6829d051a4c7c0fc8e48a6db02cc055873d0e76024c04c80190096110c22e535d8db21b3c1f8850126ba38341cb8dd0a6c32994987923122ca4d7470683250eba0e626f9c6d90d9e0fc4280807503164d7471e83971c1d0bce05780ab035e00040508a6522f60a949598391261e029c9ba8dcd038e072c9bd93610f4622c441387a111821f9c1c380b30e7a1cec9bc82f326da4dcc9b7931f053a49e46f9936ba6d6118a98fc0a1000229948bd828d052207e476a8ecd0c724c7a179c0af00020a941c88387014229948bd92b3035e4c3c05393751b9a071c9bc80ab0e7e1ce439d8075058a1a9c179537b8db21b3c1f885011e0239341cb8efca6f31b6c367834722c94dd69598391000202cc0579337260b4c142214dcd81420004532917b256606bc1c8930f014e1e7c45f87cb1b9a4c746e680a1000229948bd92b3035e0e4498780a70f4223043f387bf06ce4d969b2816ea63b4c747475371888a10fa9b3c04b01254d0674781851c4137366e680a1000229948bd92b3035e0e4498780a70f4223043f387bf26820d9c0ba936580160a3414e9364a683060c050800114ca45ec95981af07224c3c053879f117e1e1c1528e8f030e37949188e151d6537360c180a1000229948bd92b3035e0e4498780a70f4223043f382a505ba05a49b3937126ea00140178dcd1d6637749a0828ca6ef1114249537581420004532917b256606bc1c8930f25794dce7268dd11c9249e49acc1f926b14dc60c38e8f1d1607e4154828ca6df02cc055843f012a37ec29e8e06a6db00045328391261e4acc15280a122f606bc05580af009e011c6f293611be54dae1da8442a6cf00041f880af0dae1b3c1029366a6d3138487a53678c1209529b2c2a526c702ac1765361814e1e8c45888270f4223043f383a507ee17ac12a81f526434c84146535f802e09529aece5d1c72381c070818b02dd4d5610182012687195c87a533b8db215b436783f10a022ffc5fa853d09c6395299bc00114ca0284998d2cb25363a1a994c63908694c961b2835f21e94c760d781dea62f1d7429e89aea62b06bc0e381cb1c9a3bf4271875d0a7a160a987c2d326854c163d188b1104e0e8c01291c907ed4ade9a28e74a5670e443b6c47b08da3d6a1c8c3f1016601741c8847308da3d14272c443076a106a1c8c0b30d121a3c34685eb00020284532917b035e1db41c88eff1eb20b4c053925b0f4612544588445104e10fc1fb83a91e950e463b680b30d121a3c34685eb01420004532917b035e496c95984e507220fe41fb84e307460ea42218e55038e3a6a1c8d17b035e02cc41388291162225c3d187b7014e0b4c7478e6d1dee071c24a8e4d088a0384271843f025e3bcc1c883890a7a2ffa272c0b3035e000453280a122f61a342f5876d24b61a2434792b703963bf42728f54a56f4acc05981af00022994050917b0d1a17ac3b6925b0d121a3c7478e9f09cb0b4c24c80a70b2a1ea498684e4a56702cc0d7800114ca02848bd868d0bd61db492d86890d1e4acc95b84990b2a139441388291162225c3d187b7014e0b4c7368efd03aa162472692e389a64b7e070812889cb0fe41fb84d30752162427252b7a5661db415280b30d1a17ac050800114ca45ec0d78f551dee39f40ea836705a6396490b8279265e3b1c0c18187246237fa959c0b3035e000453280a122f61a342f5876d24b61a2434792c51dee0b4c1409216a4b720f441f88b11036209c3d483f7014e0e8c1d482d32497110c779521fa2f639b473e82d323ff167c982476d81661a342f5800107e20284532917b035e1cf436787390db21db49658e711cda3a1473e81c903a6075c73285b30a02390474182810b3e138c90b828b17e51db6059868d0bd606bc3b68f2503a6075c72f91ff1ed11db6059868d0bd606bc3b69207243e3a4c0e391ff1ca1) (q (ReplayFast.packedGroup 6 0xa149ac8171001a03847298e4d19564ca472a5359a6c232ac152935901420004532917b035e029c3d088c1105e1e7c45f8787014a4d7474d936da6ca4ca29aeccab030602840008a6522f606bc05387a1118220bc3cf88bf0f0e0294152818726ca4ca46fd923126ba3b0a9b2c00700c14d860c18165054a02840008a6522f606bc74c81871bee48c49ae8ebea6b3060c050800114ca45ec0d78e8f030e3794918935d1d654c7e3d088c1105e1f9c3df917b035e4c7c0b98171001a4d541b38f191e4e32ac9948f1aa6ab1e9444b88651dda3a3c77e8f010eba16042cf8ef6a63f06bc0558183263e4c8c9aa8f191d2632ac0c281871e36389c6f78639008e10cc2228094a6ab0d9c8ce8bff17f632ac9a5c75d26954c8e7558f2722e60d9c14e817500160a3298fceed1dfa19e6780875d18b10cde3d480a6814b0594050800114ca45ec0d780b3014a071c0e481cb07224b4c17992b306ce029c3d087a51182225c3df87e7105e205c19b86791956468497c931f01c205ba98fc367263a11f47a4531d8aa20d9c39386390a7a14fc8b78c0f05220a4c2188d850eb20df49aa52f99cba14f472a51a19ed614f48b6467994ca0bcc1b38f411e7a394c3ae832907310cde050800114ca45ec0598165014a072496981af03964acc053879f117e20e4344934d0d1e3cf479c853d092a4dc479a40a582ca00040d780b30cf2075c0ea80a525a6468497c8ad919564d349558367262a4cbc19b53159cc211dc72a4ad983aa075c0b280a1000229948bd81af1d32394c56c80e126454be65328ef1269a4662969d2d305a60b5478c934d1e4d4b4e5328eed1de24d3498751a1814a19e40ea81d702ca02840008a6522f606bc05980a70f4223043df87e715b232ac9a6919b25a605bc00580e10526468473052d38cf202948cd87a311621ed43cf88bf0f96075c2b681af02da0d9c9698e92a3371e7c45f87cb0002299498e4ad99ca63bc478c80e125f102960b48ad9014a2d0c8cd8337866e3aaa8cdc00114ca05948cc80a502d2060c15280a122f606140c3919b08e211dc9288e2f1bf648c493c8ec3053a00bc0fc828d0fd222c43c58060a33746cc8b6477591621dd28ccd26d08ee3c025a1c18302ca0a94050800114ca45ec059868d269a3a647788187233a37dc3f4923111622d0c8cd4ad98cf2075c0008a6515b246648d1d30f26dd466633c81d703aa2b640b4818302ca0a94050800114ca45ec0d780ab014e1e7c3d087a3117e230445887cb0f7e1f9c41787b519e6467465591a31d56466474d916f0c7210c4148844500f20a7404c8dd8a347059c0b4818303aa0a94050800114ca45ec0d78185030e468c09484d30b1216540f251a39c1e37449189372a33b060c74c8185030e38ac6fb923124f24d6475f4cf381420004532917b035e029c3d188b10f6a393498d92f295b3060c0b282a501420004532917b035e02cc346934d1d323bc478c818705a637dc9188b4315b23afa33cc16501420004532917b035e0bcc959867903b219c414282d5014e1e8c45887b519e6473c72e4cf399e60004532816505e6028433c81d90ce20a1416a92b322f606bc29e919d19563a6c8d18e54a33b0594050800114ca45ec0d78e992346394a679c0a1000229948bd8165256606bc179867903b219c414282d5014e1e8446087e7030605a48ce8cf31e7946760b4818301420004532917b054a059495981af05e619e40ec8671050a0b5405387a311621ed441387a111821f9c29e919d19563a6c72a8185030e38bc6fd923124f20a7498f519d82ce05a40d7873d0e72394c094856f0afa16cc60146718002059495980b3269a19c479f883d0502467233cc00102ca4acc53282f3014245ec0d781d307220d9c16980a70cf21e8446087bf0fce4d92959c0b3231e4ccc79e934f23b1463e9a68f3d08de3ce233cc183000229940b282f303a60e441698367014245ec0d780a70f3e1e843d288bf1182225c41c87e7102e19c433c8f3d1ed633ce7528cab030a061c7a48e391c0e18e493c829d052119e61c882d306ce14f423e916c8ce3059400080b30d124d343478f3d1d324b1479c43919e323c8c655853d1e350bce936853d1df90596050800114ca45ec0d78391256605947438e6d26ea0b54053416585e60e440008a650cf205943388bfb19e6075c7768f27231e45d631c8f1a99e719e40b2867117f62ffc8ba839107e2028436b86cf03b20a14339860917f119c633c816522ea0bcc0d7867119e6075c8cc932f1ca133ce33c917525660e44050800114ca45ec0d781d9050a33cc05382d526da4b0e0708e4c99e719c433c936101c24c52338c67922ea4acc1c881670ce2075c9b692c28cf345d4179839107e2000453286cf0db2076c0e481cb240e3bb4793918f1ca214042718f1b0c7214f4679416582ca45d417992b3072202840008a6522f606bc9bd937f014e4de41f886cf0db214040ec867905094dfe050800114ca45ec0d7879f0f4222fc46087870f7e05c49bec00300c14dee0b2917505e64acc1c880a1000229948bd81af02da4d84053936d26f3075c9b7ceed05aa3c9a9b6c00114ca02840d780b303b20a1416a8e4d1dfa138c29e81291de61edc2218897074620a41fa536185e606bc3cf87a3117e22c43e587b526c215b40eb919925a74b4c33a53618f46) (ReplayFast.packedGroup 6 0x4d66137823ca6af11ac90153438d1a17ac23580c500de0b4c05387a10f46230445887bf0fce209c3ef916f07ee3cf49a68ee526863da299dc68900021ce439d82970536007405a82eb0d6105b61528f491eaa00040b6932ca65f0c947a4846b018a01bc41388291162225c3d187b7014e0b44772931f867a4bcc97c416d854a121c79e83a9015a11ac062816d00de06ec0508efd05a6029c3cf87a10f4622fc46088b110721f9c41383f70bd61a1c3478495088a10a4223844d05223cc47039229853a48a2050ca6505363b9410382d701423b32961c0c3017237aa940c2a121e9472641c8494a35b099c11e42a580021cf439c873b235a1a24152843f2392110a152c2a5263d46b60b682a5250214f40de806f0e7a1b3c39c86d9090e120c79a8f1b235a140497c933b09c615cc5f988330b654a0629e80012586473c8f6c39d1dd90a96000873d0e721cec1528483087e110c34491c9803e0ed48f680b4854b0a94169932f0a7a06f40b6806f25f23d1407080c508de029c3cf87a10f4622fc46088b110721efc3f388270fbe05bc8e486890d1a1a3c2f593371e6a4d3476f833303fe093a8e4cf4508de031405880ad090e3cd48e4928105190a9629e81bd00de45841528483003e110a126c2a304994cbe02b816d00021cf439c873b054a0b4c9978483087e110c05a8689076a47b68f68466a65f14f40de806f1e8a031423780a70f3e1e8c45f88b11072209c3ef932f0d121a3434785eb266e3cd49a68edf1e964d0e1379204a66f11bc06284990ade0fe2997c06f0a7a3d1406281bd08de029c3d188b1104e1e8446087e70f7e1e7c45f88390f0e015c05684871e6a4724146928126fa05ba8e4c1f5001e07fc1fb91c91dbd4a060c1873d0e760a7494080930132012c22e52819e8a11bc39e873b08c637ec03c8beb0ae6124a152c53d037a01bc8b091cf054a49b28b0cf4508de05920b6c16b02da45840009281265b0e7479152b38d1e0ba28b0c73b22c2120c21f873d08860ed4233801f256545868b0931f8a7a4b0e000924b873a3c6a8b0c53d06ce458400e801f01620a6c925528180de0d9c77e8a65239e0a6c7728f4903ea081c16b8ecd04c200bc7aa80c508d608f405385eb0f421a3446084870ee24a0479e51ad9e8a11bc8d652b380021ce434480b523db034435851ad80023c6c7a280c507420c9419e8edf05a246360ff826b231a029a8b0c53d02d601bc1b3916105e6299414d81f5040e46b48e7c29b004a120c22151ad9e6a3d1476f8ec3090e031423782d704c21a342f5823ca2c30d9c0b582a5854a11e429e806f00021cf439d8165090610fc22183b508ce33ce06780b482cb3bcc7a28a65018a0592152c4790a7a01bc000873d0e760a94241843f0886111401283a3076a119c679916122eb0a6c77b516180de03148d64cf3859a02d414d80d11dd50a9674d8ef3018229940b2c29b1dbe081c16b80a59d8602860538261005e4582000c0a1014a031473e80a5018a000405981650392072c152925119e64cfc8e791751e463d247b5836716d545d68e78cf3014a0314152925102ca07248f68bfb17fe4acc3ae9174a56702cc00080a5018a0a9499f8f5aa3db05940e480a5018a473c1b38f1ca39f000405280c52337299477b4cf3854a029406292511e8a0a940b281cb0166000405280c5267e468453282f303920e445a1c3670c722f6a56ccf6b09c63982519c6d90d9e0fc42808eed1c9a3bf478084e30eba33e2152c6d902ca072c36781c707e214040e480a5018a00045328a331dee0a9478e8f5506ce138c5f842a582ca029405981cb07e2031405c805d1eaa37fc29e8f45087e116420d4165a6ae029600080a1016605940528e7719564d3499b40a582ca02840008a6522f606bc05980a5054a071c0e481cb25a64acc05387a10f4a230444b87bf0fce20bc4328b43269a2b640b8919b25852b665a18cab0e4e33cc56c91cf01c205d41bb836706d235f47918f1b0c724ca42198d31001e0ebc1d8855d0eae4d0c1474ad99cc22b647934cf38e4e35e4776926d1c9a3bf478080e10eba05d4698837709bd2d0e7298ef11e322b66070867186ce05d2152c0a502ca02840008a6522f606bc059867103ae07549698b43054a2b646558cf323361efc46087a1014e4c54955836717fe2fec99786771d55466e0b8817301c20d9c7284cf3816600040b281d725a60284532917b035e46648cd80a6854b2d0c33881d503ae02940b280a1000229948bd81af19e60a948f68cab262a4aac070836717fe2fec0ba86770f8222c43da932d25e547b67a08ed1233b11c492842a599e62d0c059800102ca19c40eb92d303aa029415280a114ca45ec0d780ab014e1e7c3d088bf11821e1c3df87e7105e4c8c8ce8cab239e03840ba836726da3c6a8e7ce511caa45bc994519d9e320d9c8ce4cf3968602cc00081650ce2075c96981d514ca46646794b43816600040b2867103ae4b4c532934d1de22b6478c8367168519c6052816501420004532917b035e02cc338931f25a6074c14282d51c9a47b49ac81710f8222c43da91cea6b30004532931f0ce202cc0b292d3050a0b5474781d31c9a0a940d78183030e37949188eb3005e09d402f8787117e1ec48e7531f8ce200041528165256602940508a6522f606bc05387a111821efc417931f03a6))) (q (ReplayFast.packedGroup 6 0x4d941fb510582da0a947b5839919563cf423d806f1dfa441429a8f23037602821ccc2a5073245560628f549ab717b46034c039dca3dac36b86cf1e7a2fd630989058bee301a1ccc2a51e920e6429a8f228d2b01bc000883307423a9419281b1231914d6000839c873305b41528f6b08ee01bc0dd82db014e1e8446087bf0fce20bc1cc8a651dfa18e41b3931d0526002c0b7439982da0a947b5847700de06ec16d80a70f4223043f38ee507323bf431c836703fe0a4a1ccc2a51dca05b47b5847700de06ec16d80a707323c3413385350d2a3da23bbc63521e914d616d890487331e8446087710f3e22fc3c982a500de4c2c14b829b1c0e0a740fa802b072b4dcc03d842502cf059c00842a582da0a943bb839526fe1ddc0b682a507320e5479382d5266606f403780a70f3e1e8c3d388bf116221a441c8827113214d41438f0307223c7433ecd5b0d2e14ec33e453582da4ccc03781bd0eee0a941cc83951e4e0b5405387a311621ed4413879f117e20e4000853517ea3c741d08325067a4bcc72c4bf599561cf439c937b181e300c29dd3770cce455229ac00100de06f416a85350a760da41b0931f195600045fa80a70f3e22fc41c87a31162209c9c193810bea17cc3489155893212542b7844507ea0e8c22046918d8e1b3c39387390cce1a4487a86e70dd635948aa8ceaa70700049bd931f873a3c721cac1bd00de0d9c6558395018a3d6c3ae931f018a32ac79c847d8bda3d621cac2d32666029c3d28897102e11f41ca537787ee0fe41d1856f26ee11021cad33305a6029c3d28897102e1e8c45888270f3e22fc41c8cab1e823d6c6ad8394a63f1b5c367931ea703029c3d188b1104e1e7c45f883907ee4cdc1d1868f08860eb605682f487330e641d6937f818203149b0cf1d181720cc74f43ad82da4ccc03781bd0eee0e6479382d5014e1e8c45887df104e1e7c45f88390d9e0a9465586d70c261cf439c936126f60eb46058c0f0cce4dfc601cf1910663a642d98c02a6ff17dc9628edb10663a321d6c06f037a0b5405385350a760da41b083ad26f14dee65580011ab62fd29b0d3611e710eb600083ad17e94de60009375873a3b6a1d6c7a710d222643d188b10fbe209c16a80010e4e07fc2fb83ad049e1f0c6be536185aa00047708f1d03fe17dc1d08325049d2fd61ce8f18873305b436782a519561b5c3098777037a01bc1b382d326c21d746058399018a4dea1ccc75d2666029c3cf87a5117e225c41c881717ea0e629b6c3b501a2119a5fac75d0d9e32ac36b861318164ccc9b685f717ea3b829b6c3271db92fd660786670bee1264962856f1d1a4afc5fa5361a6c203147ad53619dd20b4c99980a70f3e1e8c3d288bf1162225c41c8827102e32ac7a0933326c23d6c6adc57d0ae60fd424983a3088a11023bbc0011ab61ddc4dfca6523d91dde3bb816d1ab63c9c1528001220a26fc1ce8426937f0a6c0128441088a081c14b829d0d9e32ac36b8613266606f403787390e76029c3cf88bf0f2620e49b9936d08b24c2c04886ad26ea15cc9bc89bf092e4dee77085f71e714de6334866f244a05a44de4f27850a3c9a3bbcd5b054a32ac0b69333037a01bc7808ed71dda0b6488287770fbe0b6400083a1064a09ac93453758e7a1ce439d84670d5a02444e58169181e302c3338c12a54f3ba478a8f3304ce4a9a6adc2a502da44146ad8a6505e614d429d936f94ca3c043ae936f26bb32ac39c873b0d4e4d729b7ca65266601bc0de930f014e1e9c43488990f4622c44138f010eba35e4393836506be0eb4340c5ed1dfd0eb634083ad0cfd441606180b9018a3bdc784930b1bfd356e0b68387084e1b3c1528cab0dae184c99981bd00de1ce439d80a70f3e22fc3c991050eba356c14b829b053a00941038441088a4dbc0b48c0f1816199c60986ad26164db49b9c02b00fd4dbe222829d014e1e7c45f87930d9e1b5c30987390e7602049b6930b01221ab44e5c9cb138e199c4e1536d9bc237dc6ee93698bee098490b4d5b8eba05b4999806f037a0e1c21380a70f4e21a444c87a31162209c36782a519561b5c30985350a761c9c1798d791dae17dc6ad8c0b0cfe0d941af83ad8c8a0fdc1fc83ad26d1441603780011e020a5c14d829d004a081c2208ed5088a4414017807f1c194d861938398a6bb303c36b86cf1826199c98fc609181535be7a686d70d9e184c9248c0a854b14f47a280c502da3d3499981bd00de000415280a51de60b5405387a30f4a22c444b87b50fbe205c6b7805926ba3c6c1d08325263d4d767a28f4d0e721cec1b3875d016a4cec06b86ad1e0e1a5c609533b9e8a1cf439c85b31d36300e2cf8c029adf0b540008edf1ade3c6c1d0832526b935be16a81bd1add0a9629e8f45018a05b47a69333037a01bc000848b07e20a9477982d5014e1e8c45887b50fbe4cec1c883a1064a4d7498f8edea6bb09ac8c3533b8a7a3d347a287390e760d9c3ae86a718261a4c7a5532f864e3b7a152c16d0a7a3d3499981bd00de0296532829b1dbe081c16c80a482db0a940b68cab090610fc2218f3d088a0e8c7aa846d018a1a24346868f0bd6125488183f6a65b17c47b4427f818611cc13f416d854a3d54000816d26763bf499781bb26594cbe34685eb054a3d2423580c500de00049a18f2307424cbc9ab8f3d269a3b947b482d103fe) (q (ReplayFast.packedGroup 6 0x18e45b85237a70e0e1c2b686db0d9e3ce47a29237273e3b8402d834d06663c445b886391eb54e1e2428f38813f05b417180c1017203146ff80c31e1235ac1b380b7000201741f8809f0b1e4e8c9c3843f1d3e11642d48418a747016405a409f82da120404f538787e24a1c5facf451eb618e45fa4d6b9bfe4c2c77b447d9e024c2c706409f85c6031405c80c3013e05b48ce8f451e1237fc1d4930b1dee080c460882508fa0fda101c7bf0fce20bc1014bf587e21b5c3678bf51dc10b8e0b680011ad6108c240858f05c64e1c971925127431ce439d847124ea45b29c3c2e302da00046b584810b1e1ce439d847b08da3d6c93a92e388860ed400f843f0e7602d4068910a85c735ac0b68481088600042c7843f088a0e8c2c984d305c60b4c03781bb014e1e7c45f88390f4622c441383f50b2a124c9284d6b85c60d9c0dd816d00de00046b584690b26134c9c392e31e6a016c9178e5501c204a43db88970fd64e849a68f4d08e23d129d0ce5508d20b4c1c380010db61b3c76f834d03fe0ccc1498b75231219dc1338f4d1e223c1a971c2e31ad60d9c2158bda9e231b5c367868d220a183a6b5c2e305a606ec0b6806f0002029c3d087a3118222c43df87e7105e1ed46b58f1104063cd4917848525c63952788cd6b05c60b4c03781bb014e1e8c45887b50f3e22fc41c816d000235d42c984d3250a4e649ce8f1107323cd49178e54a73300042c7859522194a160008d750b26134c96f9398a21b4cfc344868f09313c460b680011aea163c2ca859309a60b8c169806f0376029c3d188b10f6a1e8446087e70f3e22fc41c83670ada4e740ff829308520e649cc92851e221a14347910d273f48dc72c4f118bd608f4133826f1e214e667a0922f1cc10e660dd806f07314a166ba80a70f3e22fc41c8001250a4d647a0805b22094d6634685eb26b23d62942c0011aea163c2ca84929aeb12142448f409ad70b8c169806f0376029c3d088c10f7e1f9c4179285040601bc0dd80a70f4622c4413879f117e1e1c9b283f70bda3d2a101c36705a606ec03787270a7e14dc8b7863908620a4c1488c0f088a195c00581f90406080414e875902de060c1be807921ea35ac6ba935f8092026a942c2e305a601bc0dd80a70f3e22fc41c816d00024a149af8f4d09121a242c7868f1e8a4dee2ca8498a6bf016417182d300de06ec05387a31162209c3d088c10fce1efc3cf88bf10720d9c0b6800122de4dec9ab876d07ea17ac2228429089a134c9af82910b260a740568489012e3832942c3f102da1b5c36793991e9a1224942539985c60b4c03781bb014e1e8c45888270f4223043f387bf0f3e22fc41c836702da45bc9bd80010eda0fd421484d30526164c0ff84891dd14dee0009399233b12247ad476d87ea4a8424942e382da0b8c211937b273e473c3b6919d22d94e7e211926d08da3bda9bdc4810886009414d80010902163c2ca8443074610fc222842324da486c41188bf1072124c77b42e3a6f60b8c23884771e890b8e9bd82db037605b40378001014e1e8c45888270f6a0b8c5328ef30d023bc4917848525c6393290dc00127311a065328ef70d024d5a171d37b05b606ec0b6939102ce486c0b681bb05b601bc05387a311621ed4171939d80023b7491784851c964b8e9718592a737134c09442e385b60b8c0535397a62604b472742e380021cfc39e87390e760a5c14d829d003a081c16382e3090a164c2c780b509da033c2db42e38f3e22fc3fb82db1e0a099c171521b85b601bc0dd80a70f4622c43ef879f117e1e1c1f883951dbe4924783826724350e5603780a7072a4e5c76c53998b26134c1fa53978f3e22fc3c3829b040e3abc139c02f04e6018a1cac0a70f4622c441385f726ae0a6c78481f52359059e03780a702da000497e930b052e0a6c14e801d03ea059c88283951e69441639e8739090a164c882858e9bbb035c2db43958f4223043b8879f117e1e4c0378ebf1bee00bc1ca416780de029c3d088c10ee21e7c45f87931bba00bc9ca8edf1bc20ea40b353958bee098411e4ddd8f4223043b8879f117e1e4c0378ec31bba0ea4015816782ce01ea9c8c2db00de06ec05387a31162209c0008ef31dae4e4c778922f090a4e4472653938bee4d5c77b537b82da4dec7a691b31e0229947748387084e06ec03780a70f3e22fc3c393811e2a4836133920ca723164c070833309a64962906c063005600bc706920d1da94e063cf88bf0f0e3c045328ee923de46d29bdc1bb00de0004244858f0b2a4dec532934d0d123bc49c5868f2702208c45f883909323bda9c7c267271b0ccc8c4538ba70e3cd49c4c46b1e714e1e239846d1e894e1616682d71db14dee000937b25254e0e76e8ef11e0a0a6c13381f504914e0600084890b26134c5ad8164a6f7122498fc5930b1e1cf436b86cf0e721a34307915580b6441627685b70d2b035c05a439981c20a96199925882db05b4152839919563cf48829155263a3c8c34a81b110663a9234acf6b05aa11ec0378001014e1e8c45887b50d2a3b941d08325067a4bcc72e469585aa11ec34a531da2aa01bc0dd83672639304e39c873b0d2e1ab4609867318194c766558f6b1e7a11ec16a80a70f3e22fc3d188b1104e1e8446087e710723d5498e83f70bda3da298ec2d50746003c2208293088a4d743348494a31b) (ReplayFast.packedGroup 6 0x230445887870f7e209c0b684d30f3a10e40a08061000e00b41fb8e3d0bee387221cc0b1013e000421c479d80de06ec05387a5112e21943d088c10f7e027c0b08df315b2028497e829b09c639240fa93951c9505b63d188b1104e1e7c45f878708da304a0b2c1bb08da01bc0b681650f3a029c16b8ee509c6135c416ce4b02923b8a3cec16502da120c23683f100ba1e843d188c111621efc413816707ee47c40a4841e82cb120c0dd846d00de489405382d305ae059476b83a926160a5c1fa8de1053a20b4226879d26e548963d087a3118222c43df882702ce0fd20b6c483037611b404f806f0e7a1ce439d85b302da029c16982d702ca3b9476b8e8d2616167c2318de1089a32520b6c483016211b404f80010db61b3c3d087a3118222c43df882702ce0fd41fb84d302da47c68f885f11dca138c72551f19ed2138c72f4ddd816210e636d86cf02db05b41a2813e82db06ec037802101b603a414d817502e20d9c9a041678376027c037800d075205d41b38164813f027c9bf8535013e3c7404f816702da00042c9858f087237749128f2708e22994269806f0e7a1ce48f883a110660c9419e8bc90b6e13b47788e5305aa4a428f8c09f02ce05b400085930b1e10e46ee92251e4e11c496991f0a44b000436786d9269a3c641d0833d2437145427e4ddd82da00040b3809f1bba3c9c238921b244948de41c8498a44b109c8f8521b8b1e164c39e86db0d9e1ce441983a10b6e13bc1a451f1887205b400081670b26134c04f806f23db3c649178e5101c206e48edc0a723c204a26eec16702da1ce439d9275137f000498f443982ce027c6ee8439137e4ad41438f1c9827018400383f48f530e8c1d484431e8910e66ee816d0002059c2c785950b26134c04f806f08da10e45328c091e4e0a1c7768f0305aa1a5c24c883d107e22c440d88270f520fe4053816b18252f260b081b117923a4c8aec33d0741440e28a85b69bbb059c0b680010b26163c4df873d0e724e8c28a8ddc9aaf03449d14c0988da1a24346868f14eb17ac53a49bf87e2059c04f816d00de4a1c793847b087226fc3e1882711621e8c05381b126c12fae4198f1c8f8711ec1f880010b26134c3e183a30752110c92483f8937f0b6477047c388f6486a21cc09f07e2059c9438f2708f605b4000858f0b2a164c269806f137e10e43e185f718123b6c16a8833014e06c474647c382ce05b4000859309a6163c2ca809f07e24a1c79389bf087211ec36786d70c2601bc3e18bea98130fc492485f708863b5c012829a97d711ec9128a7587f2440c24c443988f60fc43cf87a3117e22c441c882709260fd41fc8445074610e492449bf813e0fc40b392871e4e11ec36786d70c2605b4000858f0b2a164c269806f07520fd44118827117e22c441c87a30932124c21485f30f8705ac05382d926f117ce3478c0f0cde0e520b3c09f02da1b5c36787390e7612142448f270be63c649c381671e0a1ab414386971dba184c133877b94ee29f43398a8482cf000404f816d090a17cc78c83a1064a1224793846900de20cc74c81b102ce299419e8ef10f86394a0b3c16d090a17cc04f8f1910663a640d8800107420c942448f27090211a40378edd05b209ac0b380a723b649a22f9c09f02da122479384850dae1b3c39c873b0be63c743bd8f090d5a0a1c77086130bee099c53a8a770cd229ea3bdc001013e05b42f98f1d07420c942448f2708d201bc4198e9f03621dec532833d1dee39643e1c2d523e11dee2f9816d013e3c744198e9f03621224793848108d201bc77082d90bee09ac0b3823d03fe3bda348c0011e0e3b7c92482671aad17d63d188b1104e1e7c45f883907524d5c1fa85f709a63b642c4869726f517ce04f816d09123c9c4df82d5090211a4037816100021dec2f98f1b074220cc19e8325179247c472a45f38be6027c0b684891e4e26fc24287390e7618e460785f5180e19bc3538c0c8beb1b5c36786088be705b4240809f0002492c234806f013e05b42448f27137e0b540b580a70f4622c4413879f117e20e41b083690a7e14dc1d4935707ea17cc2fa84d30b12165424c866f0d211dee04f816d09123c9c4df82d509021214234806f02c2017436b86cf0c261f0c5f58edf249209ac3bd4beb82da122436784850dae184c04f8f27000218e460385f726e91f0e04f816d09123c9c4df82d5090211a4037800102d6029c3d188b1104e1f7c9bc81ff0bee4d5c12787c31e3526fe0b68489013e26fc5f58a65050e3bb25f5c16d09121ce439d89bf0d5a027c7938481090a11a40b086d70d9e184c5f38297053a0b3c0b583950bee304c76c4395a44a3022167c2cf00de0e547838edf04ce1a5c8bf42cf859e0b6476c4be780ba3bac76b82670bee45724dfc09f000226fc04f816d09123c9c240848508d201bc00086d70d9e184c8f6924b17ca2f9c9858eed1dae20cc16c939323ba1df25f3c09f1bde48dc41981b11bb12f9639e873b00ea11342318be717d619cc5f251ed813e05b4234806f000205ac0b493a905c648dc98591eca46f027c0b684891e4e12042348de5246e37829d4c09f02da1224793848108d23bcc76f923785b2059a171c02b0752113403e87970f2a22c4460882710761db204fc16d00020b8c05b80c3017203147848d6b06ce027c9c393a324a248da9d3c333274b))))) (q (q (q (ReplayFast.packedGroup 6 0x2960dd80a100de0004052876d263e109c05387a31162209c3da8c130f864e7405280a10eda06ec0378001263e109c05387a31162209c3da8c130f86164c269856d07324e7a609c0010b26134c21c92848edb027c36b86cf090a12248ce93871dc2184c2fb8c50814b028477081bb00de02843b68c13013e45546558f5b014a0d9c5fd934b17fd029665583f1037601bc7aa9217014a49b290bc05b000202d40b0873f0e7a034406b8d6b1d3e06a40c39316a3db016c36b86cf0746182c20651558142027c00086d70d9e184c48d8f5b0bee24646938bf91a560d9c3ae86691dfa3afc6944c1380024a1c344805b1d7e3b8477b82d703fe4d623b6c1bb0142027c037876d084e029c3cf88bf0f0e3d547708f5b0eba2ffc1b38ef725fa47bc76349bf885e18cc31d875b0aba039c07291e48edb06ec050806f0906121c7a28ee11e720ea416b80a70f4622c441383f702cb17c47ac40a181420594234846d08e211ac4df916c82cb059476d80a1013e01bc000876d0b26163c4df84d30b2a109c79391ed0dae1b3c1f884390bee184c4118d2b1a4e22fc33492368edb027c03784850912120478c8f271e3617dc1d4935711e2209421ac8c1105d0596050800102ca11a4236847108d64c7c8b641658142000439e873902ca164c2c7931f084e4554000859309a64c7c03781bb014e1e8c458882708721e84460882f0fce1efc3cf88bf10721e1c2c785951dba3d042498445086a10fc79a4435813e01bc21a844d265237dc9858ef082cb06ec050809f00de12142448481084e029c3cf87a10f4622fc46088b1107220bc41381651dba3b7c77483a924d21db20b2c06f0376029c3d088c1105e1f9c3df879f117e1e1c24484850902027c0b28f35182610d4217416580de06ec05387a111821efc3cf88bf0f0e027c0b2882d86ce4df40ba416580de06ec05387a31162209c9c093910bee4bf490b935704c23b0a050c09f00de0594050935b24663c8c76d8f19037a016c6558f1b26ca109c79380a70f3e1e8445f88c10f0e20bc41688f0a6cb0004344868d1d7e17ac77682d126c14d6e237846b0ee548ce0dd80a102ca027c037800126ca109c05387a5112e219448d805b24663b94774875d0b02167c34a8e8ca46701bc0dd9233014d49d6193824ea4671e8446087bf0f3e22fc3c381bb013e01bc93a935b06ce05d40019232a6b732ac02d87a5112e21943d088c1105e06ec04f806f00024e049ad875d0b02166c9ba80a51d7e10bc2478d32a6eb49b477d842f081e111c777491b8dae1b3c79e8f410c261d746958bff1a62246c33383671a663afc77853658376027c0378001250e1a24346805b0d1e17ac75f93651dca3b5c1698367014e2ffc3cf8407117e2fc441c857709314d960dd806f05ae4d861358f29814e1e7c45f878700c6001411e4ebf852e0a3e17580b48143059404f806f0e4e11a40508f231afa3c640de8cab090e3c6c2138f27014e1e7c3d088bf11821e4c3df87e7105e23c4003800d001e0ebc1d8817502e20ddc75f8eed06d218e4698828f08661d5c32b844921e93afe98582971bde0a74226807e91e34ca42178eed089a4c2c6f7482d800e23c403140a188d2059404f806f03763ca421380a70f421e9446088970f7e219475f8cab014220b29adcf491dfa10bc985844d1c0d3cce3d088c10fce1efc0dd806f22da4e048b78f32905b06ec234806f0e4e35dc7728edf1dd21d745ff8d310b020d7c2cf859b09be20b474640a199561e84460882f013e1ce439d92751e6602843ae8d31080a34ac33386a71a6502860dd8469013e01bc0504f338f42230441787bf037611a4056809f00de45b49c0842f06ce1114223844d02e63ccc70681832683012c04a40a181423d249948efca5231d742c152758f3e22fc3c38007246709ac0314ebf813e3cf476e8f410eba2ffc1b38ef125fa3afc1308a5e9e5306ec234806f0906121c79a8edd05ae029c3cf87a1117e23043c987bf0fce20bc609842f000e45bc778930b052e37dc14e807e98270b5c056806f088a111c2268f291bee4c2c0258ef126b6025a21ac1bb00de001c8b780631de2098497e8ebe82cb027c03786d70d9e0fc42368165250e109c30984351e463b6c79381bd0bee029c6958d270f3e1e8c33488bf116220e441384990aee10e221ac3f102ca4a1c213846d00de00040dd80a70f4622c44138439086a035c6098443003e02d2609c7a31162209c3d088c1105e1b3c1f886d70c2611b404f806f18260fdc91992490bee10bc934d329089a492e76b930b1bc148ce3d188b1104e11b404f86cf07e21b5c3098c1307ee38767748df38be23db2609c3a907e63d247a6879d8eba34aa21ac46d07e24a1c3d188b1104e1e84460882f0f3e22fc41c8787013e1e6c21a843f088611141d1849524660fda21ac46d07e2027c037936507ee49242fb84351dca3a3433392c48f371ce439e85b3013e3dac75593810b3e1e6a21cc3f107ea0fe41d183a9088649247a6416588da0fc404f806f0dae1b3c0b28f231db606f421c8f27084e184c2fb80a71a56349c3cf87a30cd222fc4588839104e12642bb83f8887311b404f806f09063c6c1d4843926ae17c47924439904a209c46088b1105e1e8c21780a7089a0b440b6cdef26163bb20b2c46d00de06ec0b28427014e1e7c3d087a3117e) (q (ReplayFast.packedGroup 6 0x4d4c053879f02ce22fc2f588390d0e1a3c24c849522aa111476d8f1b1e061134223826722fe37bc9148f168143120c056800d013e01bc0008eeb1dda3b5c1668267014e3ca43cf87a1244a17ac45f88c109a6138c34387870fee1efc726868f00c60b946ee802b005a0a746f289d91c41003600080a100b22994006846902c620c499f933313563c9c23b869493574ccc04f80010d02441479c483182c611a423984790d2b3d547a292e30b1d058e234846d08e211ac9ad916d0b1e4d349718f34801b02840008163001a06ec5f58bc8801b00041ce800d02c60284532809f00de0ec499f92d3014e1e8c45887b51e3a20c434a8ef687634e1c1d88ef70ce23c7434087a986ce1d745ff46719eb60ec62438f38801b14d40b180a114ca01bc1d887a92346029c78e800d00de02845328163076219c43d4c68d1dee17ac78e87a905a648521d8c1630142299403783b114be468c0538f1d0f422304417816314be0284532809f00de304c4d58481233a1d5c7a24a5f89123d521d8c1630142299404f83b11e3a058c338c09f0ce21a561b38bff0eba3d6a338c163233602821d8c06f0e4e120c7a28f1d1b063bdc1d482d306ce029c5fd8bff0f4218cc31d875b11821efc3f3882f02ea297c0b94163814201640008163076206ec34a8bc889cb164c90d858e876314d40b180a100b201bc00084e525a6029c3cf87a3117e22c441c87b5076219c44188f23220a3c62418ca6500b2027c00086810b26163c94292e30f360d9c5fd8639220a3cd23cdc4d31de213d496f8e4c8d033cf477e8f6b19560d9c5b58f488ce34d349cc8f3c876301bc0b180a109ca4b4c05387a1118220bc3cf88bf1072299404f87270ce21e6c6be8eed1e4e3c6465583b11e3519c60b180a100b200049a6910d0b3e1a5474c44e582c60284532809f00de000441884e52346029c3d088c1105e00347768f271e461d5c2c792e31e3500363d188b1104e1e84460882f0f7e0284532809f00de00044d585930b1e134c97183f50d02003433849ab813e01bc7b58efd263a1d5c7a444e587e2028453288f109ca3c8a478c0010b26163c26985951811139602e8efd268613947a4483182c602845328059013e01bc41891a3014e1e84460882f0f363bb47938757260a3c6a3cdc1630142016400086950f4a225c432856d0142299404f879b0eba2ffc2c083670b3e3a3a418c1630142299402c809f00de0004344868f1062217c34a8e9290bf15b414591fe906302840b1868d0bd61a243478a6500b2000434a83f100de01744168bab014e13940b3482da4b64b120b1c001073a058a3abc3a9265110ce5ff8bf70aee2fc20b1c163086606ec48d84851e3110ce0b180a114ca217c8d1809f00de1c9c05387a1118220bc4168d7d1dda3c647938cab090a3c6c79183b18c7223c45fd8d3108660ebc1d8836906c21d5c224844b21e920b60508a6510be468c03780a70f4a225c43287a111821efc0b1809f0e721cec79984df0f160d9c5fd8bff0cd21a9c5fe478b9dfa121477844df94ca01bc393875d17fe34c42c0836706be167c2cd926d1af2137c74792171df5058e42f80a114ca027c0378001105a06ec5e4891b1dda3c9c2408f1b075218e44788bfb1062058c45882e313561e2c6f7819f1c4e3bfe0168060905b0284532885f2346027c03780a7105a1e84460882f1dfe3c8c79384811e360ea44784eff8142299442f91a300de029c3d088c10fce1efc41680ad013e304c1b3817500164c82609ca651dfa1204340c7a31162209c53293810d023bca416c85f00de20b47938c130bda3c92609c0a70f4622c4413879f117e1e1c8c6482d80de029c3d088c10f7e1e7c45f878707e215b4245809f105a1e9444b88650142027c9c0875d2522160426e859926dd217e0508a65013e01bc39384890906121c48d885f1e3235fc7788f3d1e6a0d9c1698bfb17fe029c319863b0eb61e8446087bf0fce20bc0b9817522de297e217855d0016039c07291e50519246e0dd81bd1e45217e24480a114ca01bc52f80a7123601bc52f80a7090612240508a65013e0a2c5d5885f05a63c6c1d48f250502304c45f882307ea138c26b8e5102923c8242fc0a114ca01bc52f80a7013e12241458bab09063bb48b083a923b21a1c3478eff0502217c2cd8efb00ce1e1c45f882307ea138c90bc1491c99217e0378499107a20fc41c88b1103622fc3c587c510be018c2c08003071a05d2145c73d0e72076c2cf85b30515476653285eb26ae3bfc4118281117e304e3c3806694bf120c24480a114ca027c037879f0f42059c45f88c10bd61e1c41c87bf0d0e1a3c24c8a5f1e463bf47b48367050205d4001806294bf120c3d188b1104e027c60991551e363c941d4828114be0fd28aac09f244a0d9c2bb8bfe9827120c04f8eed1dfe48941408a5f8aee297a5d5ce9305a63a3a48dcf2305a63bf2145cbf71a42346c145838d1dd9059e3d188b1104e1e8446087bf26ae0fdc0b38f1a814300041ce80a092334cd405340a585a2461a050c0a1014a3c723e1cf271db61b5c36783f10bee184c48c80b48edb3c9c1d485f724290296050809f00021b6c36780a508d21db498f87c31e7232ac917834d262a3d6c92e8333177619dc5dc47c388f63d6a3b6c4690eda4ccc7b5847b08ee476448d476d88d24a1c6558bab1ea9) (ReplayFast.packedGroup 6 0x59e07380a11dc23bdc78e82d7052e06ec14e867e81cf02840068f088143003439c873b01421ac4238846d08d645b4234868881cb0d9c1998b68814300340728287001a1ce439d80e50d5a028404f806f0002039c0b383ab14ca468c2fa81bb014e1e8c45887b509be1a5c21c8bfd0d020d9c3cd859289bf03941d58a65234601bc04f80a1001a1ce439d86ad01ce17d40dd80a70f4223043f387bf0f3e22fc3c3816114310eae0b380e7001a1ce439d80e50d5a028404f80010756137c0dd81b90eae246a26fc0e5084e039c00687390e761ab4050809f00de137c7938edb0bea1a5c5f582670bd645fc11e89d9853a4aa226fc0e5084e01bc05387a311621ed43cf88bf0fee039c00687390e761ab4050809f09be1a5c21c82e904ce4e7477244df81ca109c03780a70f3e22fc3c380a101ce45b4774826700c601bc05387a1118220bc3df809f0052001c001802b085e05c433f8e0d088a060c14e809a82cf039c00687390e76039435680a1013e059c53291a30bea06ec26f45f59e4e3c647768697195617d226fc06f014e1e9444b88650f4223043f387bf0f3e22fc3c38a65001a1ce439d80e50d5a028404f816113b2121434084df14333c049888a1893b33d04778869706ce2ff20b3c0e7001a1ce439d80e50d5a028404f83ab090a246c04f80a101ca003439c873b0d5a039c1d58cab084e01bc0b38f271db63c6c34b82671a5a45fc31c829d052e3bb20b3c09f0142039400687390e761ab41d5848502ce0a5c14e867f1dd210e4772467f80de13d6133918082cf01bc05387a111821f9c3df879f117e1e1c00687390e76039435680a1013e058434084391e024c440b344398d2e1d7469943ab8dae1b3c7a0861317d5039e00687390e76039435680a1013e01bc7818f051e2a27640dd8cab05b6299478380a71db21e8c45887b5075613d4786875d01ce10e227ac0010b2613d42699396887306ec03782db014e1e9c43488990f4a225c43287a1118220bc072809f25221d7426985810cfe123c8f6842e875700345328ed905060b6c0dd809f00de121414d8eb51e1a07d4130875d047a039e69886671a65039629a80a1001a027c0378727075610e453292b5031212242418487123635fc79a8f3d1e323bc405383670f422fec5ff88c10c6618ec3ad87bf0fce20bc8b78175085e002c07380e508924a041464757a3ee394221cc00d01420eac95a800d00de1224243891b1dba3c6416b8267014e1e7c3d188bf11621fdc3ef84390bd64acc34344399dba48149c143ab801a3c1424392b4814300345b580a1050f0a1c8e840a1801a1ce439d8b6b0d5a028404f8001075629944ec84390376246c79385930b1e1a5c5f584d30b2a29d221ccb6b075629948d1809f001a1ce439d86ad13b2028403780a70f3e1e8445f88c1107220bc21c8f271dda1a5c3ab849526e23c6a21ccb6b075629948d1806f014e1e8446087e70f7e1e7c45f88390f0e027c00687390e761ab44ec80a1000210e41b38a1888733c0434b8d3309321d742ca858f1df90eae00687390e762dac35680a107e2027c03786d70d9e109c30983ab014e06ec7938beb1e050eae1f886cf0dae184c39c873b0d5a00043cf87a3117e22c43c388270872134c2c98be707562fae34b883087570eac7744be787e21b3c36b86131e063b6478a8f0d17931d742fb8d2a96d7003405092b48757099c0334167801a1ce439d86b114310286006809f0e721cec0508a6502ce0a1c35689d9075606ec48d8f271dda120434b85f59e3618e469643ab813e00340508a6502ce0a1c39c873b0d5a27648d1806f0e4e029c3cf87a10f4622fc46088b10f0e20e43df87e7104e17d450c836706d20d847938d7d0d2e34cc6968499092a18dc31786730aaa0fdc1fc8701075643d250cc09f00de05d45fe80030016018c170828c93b34bfc78a8bfb17fe1a463348bfc8beb1ce439d86ad1dda3bac78086971a6634b43ae86731dfa4d5c2408ef282cf0284000848902ce246c8ae91cc82cf00041ce8166859f3c342718e4e82cf120c006806f0e721cec167935302cd0b3e24180a114ca003403787390e763bb477582cd02cd02861f8800d013e058436b86cf0e721cec05086ad0c26276416781bb037a3c9c41886971e063b6478685f50bee120469386390d2120c66998d2d0ce634a22faced91d6a20c42fb826124390b3e8e8800d01422764167828300de029c1f886cf0dae184c39c873b0d5a027c50c8bc916d63b9476d8ee909020d9c2fa924907292f261f886cf0dae184c76c92ff1e2a17dc5fc4a19850600344ec809f14322dac76d87a91dd12dae03780a70f4223043df879f117e1e1c04f816104ce3ca403185f700063c9c988817494333c0c3d48f1493b3474421342cf8e761cfc00681610142286414b829b040e0b1c14e802500de029c3cf88bf0f0e20e44ec8b6b059e48347744b6b8882111422c84950d2e4a9a50cc3f10d9e1b5c30987390e761ab45f38f0093b33b6475a93691e290286000848901420e7448d40a180020e74050483180020e841928ed91d6a09848fd40a18912003403780a11dca3c3479182d704ce4cb479440a189060034037883101420a6c10389d91db63c0c75c82cb04ce00bc50c49d9801a01bc39c873b270a059e05381670bd626ae35886869063120c056800d00de))) (q (ReplayFast.packedGroup 6 0x19ec5e24241a61e031400692cb0482166403880a70f3e1e8c45f88b11072209c249853b0ade39841528ee88b333c042fb8ed684830fc436786d70c264c3c062858100e209022c0cf011dae3934270c75d06662f1216dc0c508d2003496587271ae23a1c16d876f14ca45ec736929b0c6e18bc24087571d06029c3ae879f0f461e9445f88b1112e20e441388650a764d742c0929106ba0d8c2cc84dd89c2137487a476f801a3a1c16d83f1018a11a496586d70d9e184c73585f70ede4a6c2408e8311e21e723b7c00d25fa4c2c7348dd504c21dba478c00d1d0e39ac2fb83f10d9e1b5c30982db018a11a43ab848b1d061d744908241814e1e7c3d188bf116220e4413937682c70034000873f0e7a31e40b18e7102fa060400d80eb0efa003495c8e71253e11a42418489090e3c6c7918f190752302a0b1c00d00021cfc39e82411a52090400088f114ea4a1c0b1805b220a4d6a53ac689001a00049a693a31cee035c17592e682c70904344868d0bd6058c63c800d00021b6c367928700b6441475f875723160d348c18e6b1d0a0b5c137917c91e31a2463c83f108da4a1c478800d0eae29943478c7900024e8c06b82eb25ce3a0c90f8e648483058c63c800d00021b3c36c84690906122424387571a62090473e8a5f1e8a460c0c080731cb2140406d84e319f22fc41c68a749a6300342448757090e11a40588c7900022dac73b807105a6460c0c080a71ca6036c3d188b10f6a049c69883331db9090600684890eae121c241846902c631e400086cf0db2090450c8e791e9201c416991830302395428080db09c633e45f88a7587164962120ca7514ca0034244875708d202c463c80010482460c0c0802101b6304c2f59357013e20a416988971dfa39343db8dcc98271b6c367834704b509060398a7514ca0034244875708d231e416e8e6d05a61a54053844d0f3e375445f87871d0a4b54120827900c529d600684890eae120c2348c790002304c76f8a191cf23d2416b807114e9304e00684890eae11a40008c1323060604010829b1ad60b4c6bfc2d71dad35ae1d4807318f2027c05387a31162209c8f883f498270034244875708d231e473582d7013e05962f88e8482c731e400680010e7e1cf40b18e7102fa060400d80eb0efa003495c8e71253e4b2c23484830912121c78d8f2318263c620b1cc79001a000439f873d02ca058c694ce7d1a4f05f40c0801b01d61df669480b482c731e40b2800d00021cfc39e877d02c64d3473b817d03024e8c0758d2882c731e40b292871956016c3be86890d1a17ac0b182d300e200340008f110eae4d6c053879f117e20e469393611dbd349e3478c79001a4b2c21484948efb31e40b286890d1e1a342f5816305a601c4006846d11e21d5c053877d0f3e1e8c45f88b11072209c99b849526e23d2263cc00d0002030405c80c51d3e37fc8e08e7c82cb00342448757090e120c23480b102c60b4c0388001014e1e8c45887b502ca34c46938e7d14be460c0c08c791cb134c600680011cee460c0c08e530042036c8e54d2d864a094a693c00d00021df473c8f492306060472a8c7981b637320b2c16300e20b4c00684890eae11a405387a111821dc4243848318f22f9c77081651e8931e6038800d2596000473b8edd1e6a06040ff842d01b603ac008802d1c552f9e00684890eae120c23480010efa39e47a48edf14eb460c0c08e5501b60ccc63c4163801a000439f873d17ce29d45328ef71cda058c0be818101d6349c9d18d2981a2035c0d64d27801a39b48c18e4d000206040758e21005a4b2c2418489090e286477e8b6b182710b4605c4e300c230261fa8bfda35e1e1a479c00d000239c44798eec94eb2f9c006800114ea4a1c346868900b60fc42f58ebf24da3bdc76b807308d60b5c882875726c129d65f3800d090612242438a7516d628643ab82d702c92f9e05c80c51ad505960398469001a029c3d188b1104e1df473e8a5f02ca460c9008e5896d700340008e7711e63bc253ac00d000239ac4798ed6943300340008e791de623ce8fe81808efb003496584290d291d5e0df81c31cba460c741469580e6027c05385eb0f3e1a1c45f868f2391039e77992fd1d85027e039877d26ad003604f800d018a030460540a19db63c9c36b86cf0c263c642fb8d26813f000404f800d018602e406280a11e123c747ad8d6b06ce1ea45fd8f550c723d1424086948143003406280b9018602dc04f80011e123c746b5836711e602d4244848714be003406280c11d3e027c39e8739257e10cc29685ac801b14d404f8757050e039c00680a125563c9c655847b1e711e6e96d918a8eaf039c050809f00021b6c367800d26661a4423d8477233229943b98f39195648bc1a6918b1e351a4636d86cf1e4e3c04532867f868a462a1d5d1f51e290036073800d02cf11a495a40e78a6a028478e80e70cfe0284006809f06ce2ffc5fd87390e761ab43488f5a81cf19fc05083ab00de039c006816714ca0624053879f117e1fdc04f8f01031209ec6298c590cd20ba233fc0a1075601bc073800d02ce29940c480a70f4223043f387bf23363c74050800d013e01bc1b3817502e6002c06f8183051a0a74151829f1c6637fc76392b5009a02b404945f5a4be3ba226fc299053a45fa1d5c1bb1e39059e0b380a1013e3c74143c36717a5) (q (ReplayFast.packedGroup 6 0x3d2403884e323b50f2e7838eeb0c723c5213fc3f1013e058c00684271432460c13f87570f3a020453a427f82c6027c2138a190002060406d80210d9e460c16d83f10db228cc272809f084e058c50c918305b600040c0802101b628cc1f88ed10b02029c3d188b10f6a1a5404f8163084e28648c185810002060406d86db0d9e0d3416d83f11da209fc1e5829709eb0a7427a45818db21b3c1f885010dae184c0398f4d1caa3d2492484e312290f2e78393131c9e0b3c039925884ff28648c182db0002060401080db14660fc4768827f0b020f2c783807103fe49248d64a33853628ca50cc3f10d9e1b5c3098ed1001a1ce439d8e871cde39e473585f714321ab473e83950d2e0e3c6af4a198bee01cc0068e6f04ce030c193891892434e3472945338a7214cc87a48f19dbe4e3c72a479d801a000436786d9037e06d43ab8e450b26163c3b7c5a909f90b6e00080c1018647e4961427f875211cc03993850002060406d9183014e1e7c3d087a3117e230445887870ee21ed43ef827f05b61a56725925702510b6e000818101d6036c8c181ff002200b47118e0f04ce0ccc8c3427f800206040758eeb1c42493476b409f813e058c95a409f82c6003400080b108d212242438c790eae027c8c181810042036c075829b031209fc7828f351ca638ac03980a70f3e1e8c45f88b10f0e1ed492681271a5a3b7213fc1630002027c0c08021053606240759183001a12243ab80b105b6304c2f5827e83134d4c0c48eea84ff1dbc7ac8ef71e8a3c24038827e866b31e4197ceff1c410b6e0008163013e0604010829b01d6036c8c1800d09121d5c63c8469270a23c403880a70f3e22fc3c382db18f23b84719924d1e110b6e0b19385001a12243ab8c790002027c0c080210536460c06d88f100e21b6c367834d17ce462a04fc00d09121d5c63c848708d202b47378e791cfa39dc16680730d2a027c2228447089a17ac73a8dd50096025c14e927282c70034965800102c60b6c73892b91e4e060494f8023065e01c416a86391e36110c234848118f23c8c0e092bc865f23cc16dc16300021cf439d82db065e29943ce8671087e110c9b693a2865f0b6c0068001065e0cd465584431cee20ae0118180866b0cbc0b1842705b600043ce8334903f39847808ee9037e0ccc50c87b7112e1f848c3826f1ed9128e000818101b6460c00692cb00e611dc31c8ed71c9a0ccc09387b7112e1e9405380c101723a3c8e08de4879700343ab80010302036c8c18f011ed6286403893330f6e225c3d28cf9014d0cd600692cb000239dc7438e6b1cf219c402d807308ee4bf49858ebf220a39a46ea87571d0607dc13080b90eba08f43338a84865f058c21382db001a0004490859309a62dac211843f08861114012802307460ed40c08e751d0e39ac921803108f60fec4118825105622fc4608869103e1dc43f183cd07960a6c00692cb0c8e16f46b8872722f639b40ff920524d600441378261066a0cbc251923496d70b6c00089210b26134c2c783f102c6109c36786d916d6460c90d4b6b87e23b440068e871cd639e433885f707524bf41fd8e69105607dc13088690fc60922490c6cf02c61b5c1f88613084e0b6c00680010eae2dac211844300460e8c0c08e871d06490c23d875d07ee248441388b10f4631e40534b6b85b60004605879d16d533e606080b90c6d302e0b1800d0eae109c16d80010f3a03141f88ed1001a3a1c7358e790bee027a3cec73f0e7a349a338c00d26610b6e00692cb05b61e745328c0b0ce23bdc31c926e981702c40b18b6b230600040c0802118261b5c36783f10c112dae0068e7c8f3b003416d8a750eae058c00084270f3a39f48c181810042036c14d925118f228ca53ac00d259600048ce84811cfa3d140c08639004245d23cec6cf02c61b5c1f8861305b6003436c8f5b1cfa3b847aa85f723061d7472c850109c6343a2c0c6cf0dae0fc43098efd0b32160216dc0b102c6003400086d70d9e0b6c5b5875714ea2994987879d230606040108c1317e232ac3044bf1880a122a53ac00d05b62dac3ab8163084e29d25b5c0b1001a4b2c0008d75220a12045b586391e6929d6062846900021e748c181810042036c14d8a33084632ac9368edd1ca601c419991de946711a400692cb11e201c405387a311621ed450c86391dbe0a9472a4a199cc20a9477448f188d2286476b8e4d00e60ccc05391e124cd1e760628469001a4b2c73b8e8719564a6c73c92fd26160a5c0398e691baa0a74053802f089a48ac03f476f818a11a404f8a190cf738bc317c071005a4af216dc6cf02c60b6c8c18081016200040c080210dae0fc43048c1284830d1c129408180020604010829b01b6460c00692cb0db61b3c1a68081090209042fac1bf1cc2395429dc6391c99090698780c508d2003496582410b3201c405387a311621ed42fa85f71cc20a96199812684830fc436786d70c260314234809f1e9a3b7c50c8e5503fe01c41524081a3061b6c367834d07e21b5c30980010302008414d930f01b6008c0be8183018a11a400692cb0db21d5c24585010882111429d8241146601c4053879f117e1e4c41c8495092616542cf84330512020431786670c6f3aac8e08e0c8c5f34ac2bb8cf08a7700343ab83f10d9e1b5c309930f1ed63bf47728e5d00e217dc0ff82a58666) (ReplayFast.packedGroup 6 0x3da40ff846b07f709b4064823c865f48bc02b8001065e0e5c2c6432f8e721cf491785b300ae000419783671b560e5e06a80b4865f015c0008bf7086602d427880d51b7a166c6dc407d80c6028c244848700fa0b6c19a832f1d4a032452f43359e8a032474d432f86ce0a9439c873d0b661b3c36c853d08660b8e0a584f685b73c740648e92854b00046cc80c91b71018e0008da5028e018a13fcefd04cf14f43cd40639de6099c78084771cda028c8bd8e8f00c60a9413f42cf8286069a152cf0108ee1e8c4588827054a48bc2c98ef109a60ea42cc83fa854b3c0423b8efd0a7a4d52031ce8f1de63c0423b80a300c609fe05380c91ded018e78084770f4622c441380630f160ea42cc83f680c71e9444b88650f4223043df84771dda1d7429e80630b05099e0008da501aa015c05a8ef31cda3bb436d86cf09123bf429e867e82c7032403e80b48147028c16982d11db5028e6bf8eec80fb1224234917b014e01f40518163254a39c20b2c32523164cbc29e83271dc9058e23480a70f4223043f387bf0f3e22fc41c8489015a0bd4176868f053a027c1b38f1d1d264b1479140a388d2121c05387a311621f7c0518e6b1cee07fc0b2824e814711a405387a311621f7c3d088c10fce1efc2438489015a0bb414e809f06ce3b6c78c8f2503fe17c4127409f851a002c0ff81751dbe14f4772407d8f4a225c43287a111821efc2348eed1de639b477b8efd1d1e14f42cf857f00c7134c6ee400d912e1eba004c489250d000629a800d0002058c0048e711e064ae48c1818105b6008401180db00c63c6c655844308823c64234848309021114479829b23463c9c791807103820b8c0534063801a002495c8e710002060406d801b0042058c16d92cb00e6018c76d8a651dda062431c8f27010201f40e092931e4501f603e80a6810311a4239934d1e3101f63d188b10f6a472a031c073001a002495c8e71000206040758e2702fa060c0b182db253e3c0c926878911821e5403181b31d263c748e08def089a01f2031c16300123c0c00692b91ce200040c080eb1c4e0b6c9268787117e1ec43cf82cb00e6036c053812908d211d426985931e4500260b1800d0002027c655800914ca06240318081013a028c3ab84810b26110c21f879d09a60e8c22291831cde39dc74383f51cfa208c88082ce810332ac211800d00021b3c39c873b0db202048b691f31cee49b40619183030201c40118443088211a42408445014e3ce435687730a021e7c34b84390eba22fc68a88390ade125a040ccab00021b3c36c8267010205f40c082db0046036c0758443088211a424084450a0209fc15282e3014e01c40368e4d1dfa37948e0891085c71e7c3d188bf116220e43da82cf1cb237347aa42cf8d2e1252152cf010c5e38f213fc183001a4b2c7868e4f059e388c7758f150eba0e5c01680710512386456b80911bd5020600680011cde39048bd8e87018611ec053879f0f461e9c45f88b110d220e441388990102110c1d183f509a6138c2c98e8284cf00348c18e6f22f63a1c061847b014e1e7c3d187a7117e22c443487871072209c44c808108860ed495b4081801a3a1c23d8e6f01861ce439d84811cfa1ab4741867d0871018e24192b48013027c6558163001a0004004809d01461d5c240859308861e7426983a3076a460c73a8e6f1cee39ac01882671812018a004c163270a027c6558423001a00248f98e771dba030c8c18267124100260b1809f270a09fc65580010db61b3c36c8009230606041a68023088602042408e591dc23d6c7aa850106661d742718bb080134e1413f8423001a3a1c7378e6b248611ec06182671e524874004824884ff32ac00680010906473c2218023076a060473a8e6f1cee39ac73680310186099c0318787117e1f740b29204813f0034965809f054a299433891830bea027c1528a650ce200040c080eb02c60b6c987827f05c638bc779802d00e2284c053846927423d12171c09f054a29943388001030203ac0b182db261e01cc17180a708ee46ca171c00d259629943cf88bf0f0e0b8c31c832e85c71e7c45f87871dfe38f2152c27f013e058c0068001084e0b8c8c1817d054a06fc0da87571ca6391424281ef0b1d0a960b1809f04fe109c17182db23060a9447891f2854b027c213816304fe0b8c00692cb066a0a0c152847708561a42152c297053a01cc000818101b605f40c182db2306029c3cf87a3117e22c43c987870f6a0a94251934700f6378402f82b724fd128e03984f4854b393c1528ed8866b00040c080db2306128c40f42e3801a000474386711cde39e473b8e6b00e611dc17181bf0eae48bc72042e384ce030c00692cb014e1e7c3d188bf11621e1c3ef82e31c820ccc48c82470cce07d426f42e384ce030c00682e301d2493470842e380b600348f7805f1cd200a40188207004e0ecc73a427f813e058c00692cb04fe2994338918305b617d43388001030203ac98783f11da21394171867b1de50b8e000818101b6460c987800d259601cc29d80a70f4622c43da82e32736164a171d30f00e6029c3cf88bf0f961e1c00692cb00020604075817d030629d419a82e30c72077c31b44e58ce200040c080db23060fc4768800d2596139403980a70f4622c43da853b0b0218e456c81288b03373477e453b8a763982272cef31caa)))) (q (q (ReplayFast.packedGroup 6 0x4fc0a1814b028e16140d5927712aa0c9c9258ee31dc23a342d08987089a4cba03bc00900c60a6c17186cf0dae184c0008da11b9236c42c68bc91b810026031829b2616000439e86db0d9e1cec36c846300ee122424380091d0639dc7388e791b2a39ac73e8dd505c611341a68e410a020ccc2718b8e8013018c03b848709121cec39e930b08c60a6c14180010d9e1b640048dab1e363c740b68f231e320b8c226853d1ca214042718c9080ef0a6c00e8ebf0d110026037807700c60a5c14e829b26164bf4004938b09da0b8c3388edf1caa3cd47a28dfb1e920b5c19980e10cf7138c05f92588ce3002436786db069a01bc985829b03ea0a5c14e92fd0a6a03849a48f551e7a3b347038637875200d422680bf00fe0044317c7750f2d14d639d873d08c64be472c8dd1089a2f8c64c838b172113b6000812f1b690b8e010801d0db61b3c36c834505c604fa097c0011b4236e46ce8d8905ae00d422680bf00fb4c2403f40638dae1b3c0318077266206ec0dc891b1e363b6c7768f271ca248bc31c86131e3202842fb816b180d01de03e8e71037e1d5c03b8e4080fb06ec0dc891b1ca201de917800880c7028c8bd86db0d9e018c1a6807d266213b429a80771e363b6c7938e510c720cac09745f587e20e44272412f81c207fc1f88bb9072212142c984d3025e1edc44b87e1049e17bc79240778db61b3c1a680a306ce01dc76f8e551e9a07fc070833316ea2dc43ae86731e92093c24285930fc6134c43487b9025d01de36d86cf069a028c1f8836709ea035403b85f3864e160a2ccc42d0d021ea4245442d8a7a4be41998ee480ef0d9c5b48b71085614f429d8639085a03847748f6b1aea07fc2c984d3073204bc3db87b5112e22c43bc87eb0f820044146816f005201dc14e81830126383229ac4ed00fa1b6c3678063069a1b5c30985351e363b6c78c8f271ca217dc31c92528a6b1b3c03e86d70c2613b499886db00c60d341b385351dbe39547a6924906662dba29ac4ed00fa4cc436d86cf00c60d341b385350d9e1b5c30985810b070ca472545818666394c730853b120914d636786d70c262dc45b786391dd237cc7a044f5800236846c893a71b9113b603e93310db61b3c031834d01463bb47798ed71c9a3c04199847707620fc421c84850b26134c1cc84850b2613b42c780011b4a1cf439c873b1dee16dc05f8de509ea14ce208845c89eb00fc06a81ef012910e677e82f30eba2eea1d8cf011af21b5c36787271de2184c2cc8b6f176e2f145e1809f86ca0d7c29f85370eb218d431690f480fb1b6c3678063069a000403e8e711cf23654736805501aa027c7358e4106662d7431d86331ae21b3c39386d9001239dc2808e8309c62ec45b38ba901cb1d6c1ae83630a6501f6031807d0762016c243868d01ca101c2c940e5872e03921d8c6db0d9e0d3436c80090a0203941d88f1b1db63c647918e5109c614f41958ba887631b6436780090a020d9c8c592f907623b7c79a8f490666138c5b343b18db21b3c280873d0e764be429e8ee51e7a0ccc5b88b670852136c5b28f5f02c7105422e40e58db61b3c1a680011b4236446d5858d01c901f636d86cf069a00046d28eed1de63b5c726805501aa0ccc03e809f890e02d203ece4d0d9e1b640048ef10a023bf4271853d1751018e031807d2662027c0a3806300fa4cc41d88163245e0fc405184391e360e44278cf270c7213967918e930e7a1ce42d98f1d0b3e346a21cd22f07e24cc48bd836709ca13c421c877289e30d9c91783f1024a11dc31c8bfb0a7a080c75288c10f42029c064939e89cb48bc1f891a1065f3dac39e8739065d058e04f81470d9e1b5c309809f01aa1cfc39e81631e363b6c78c8f270f8617dc31c8c0702d20b3c4de41638e7a1ce41b381631e9a35bc3ae84e51e91058e39e873902c613962c7859309de16da0b1c36702c618e4607875d1805058e36786d70c263d047b5853d02c50cbe2d9832f1eb50ec603e8063013e051c1d844df8c72128e2f98c0c89170c9c77443b180c601f423480a322f60ec4917848b1e363b7c79a83351e9a029c3d188b10fbe4cbc935448b80fa45ec031809f076248bc2b684690146122c76d8f1905b61db2245c469015a04941b384a309162fec31c8eab0192029c3d088c10f7e1f9c991817289472fd49cf448b86ce1b3c36b861308d2122c31c8203180e23043d080a701923a342fb8e98891711a40568ee91d5607fc06480a70f4223043df87e7051a0a748b9816f01be47121d8c48b07e20ec478d8f491e9a0d9c21cc75d26750ec639c873d0b6611a405183b11e463dac7528f550d0210ce0648ad304050ec629e83b1065e3a4c793859f0c72346a197c3670f522fdc2cf8eaa82c70d9c3d48e1d17f1027e00086d70d9e36846d58db51b920d9c31c8bfb0b1a48bc30989051b6101f602b807d01ae02d403e8001013e051c6ca409f891201f40008163013e051c6e041638002051c6da409f80fa018c051917b013e230441281470a7a121c244846900021cf439c8dab1b620d9c1d48bff02c62fdc0a485ac82c715dc1fa409f891211a40a3882f0fce1efc29e80010e4e36846d58d6903fe0d9c8b78293013e2ffc0ba89bf02e501f602b80a3000201f46ca8e7d1cca03540b1407d80c6028c8bd807d250e1a3491785eb065e3b947a48ea51eaa) (q (ReplayFast.packedGroup 6 0xd9c2cc832e87633c0476b8e4d066610e2197cb7116d218e48d04165801207540e38063084e02841f881af0e7e1cf439d92db065e4c2c23181a902ca0ec2197c06f0b020bcc7b586811d4a3d5423b843285e714f43d4832e80c702840378009035e02cc36d86cf0d1a1a242f5868f00c63b7c7a582d705e60d3472a833301ce07fc12787df116220549a840e781ce098c4fd42f39e8a0fc40d781c703aa3a6c19a8f4926b647fa031c0090e7e1cf436d86cf0e76018c1a682f325fa4c2c231918b085a072c0d483b10b060ccc7228e5f1ba239240c3826312550ec68c583b102d22552216c53d01661a342f5806f035e3b34703842d234a3b947aa8f6904c60b5c05f891885e71b6c3678063069a0024050806f035e02ac000873d0e76028c17981cb09ea19c41b3867f1c9636847708e8d01c200fc23580c9014e1e8446087bf02de060c299c533012919fe0e5832703fe02cc34685eb035e1cf439d83b116e22da4127845d08561f8c43487a7014e1044152467183961cf439c8ef71d1e3b5c726846b01920e6426985890c5f14b42db44f58e7e1cf439d8463035218bc1b383b10c6e0ccc7708e8d09ea378231bce451cb213d46e8462f9dee3a3c76b8de51c9a11340c3833312ad0bce36d86cf00c60d3405083f100021cf439d918b0b1a0bcc216836707f714cc1d840638012028439f873d0d8e1b6c36b86cf0e76071c0ea83fb25fa4c2c2f181a900c60d140a18411231649dc29e89771ed23b342e88f3080c701bc0008da11b1237046dc8d99054a367416b8475089a018a1fdc00903aa071c05083f100de028c96d858126923b940ff81d5038e02cc34685eb035e46947528f5507f63da22c0c7390e7a16cc77b8e8f05e63bf42cf8bb31a420e2c5fb45359c0e3a947aa84f5830e11344b244ed8e721cf42d980010b1a37046dc8d990b3e2fda1d8cb7116d210a45b240a180de00240d780b3250e3b4421383b11e363b6c7938f1926560ea42fb80a11ca2038427686391dda05b497e8eb9006a00443b888c10f42209405392010176481a276c0a11ca21b6c367834d1db602cc9438f271e3217dc36b861324a5028676d80b3250e3c9c78c85f70d9e1b5c309873f0e7a04940e386751d2614f405086391dda05b49858187035226a21d8c6cf001202cc94386d70c261b6c1d88edf1e9a492429a80b3250e3d3492486cf0dae184c39f873d038e07547a4875d1ade34ac1b381691de6270c98581a8876300240599287084e1b3c36b86131da201bc0d7873f0e7a1b6c276834d0b02072c31b83b105064bf49858297053606a414e81f509ea19c476e8e4b1d1a492c75783a901c2061c01a80bb002218bc03d46718666394c7228e491ba217dc05d8e5f04c608f227ac4f52482491427acb6f176e05a44b043b18d9e1b5c30983b109ea3b7476b8ee706ce18e46ad46378d9e1b5c309873f0e7a3ba47308f4106663db42f88b6f176e4c440b4930b035225822c0c6db0d9e13b41a6800901664a1c33844ed8d9e002405992870dae184c36d81d5068a462c29e8ee5064e13b229ac34d1caa0ccc5c144f5866616041b38e4c87630ec4270c367274901de0008da506ce13d2031c03524590026000873d0e76018c985829b003a002403b8e711cf236547358e871baa035405a84e1220a101473e8e8308c63a14226875d0bde32d2270c6cf00121b5c30980771d0e39ac73c8e7100c64c2c39e86db0e760d1423183270cfd01de00480630536007400087390e7601dc6d58f2701aa02d427083f1220a10141c88f1d0d4e3c94349883089c3018c141807702da4bf475c803500124aac78d806f084e0a6c0fa8f190752138472880e1037200443b888c10f42029c05f8f1c89c33b6c0048f271e3217dc36786d70c2600046d58063050605b478d930b0e7e1cf439d84631e3a050c0a3844d035649dc4c5407780de0024031829b003a0a5c14e930b25fa0a0c36d86cf0e721cec0dd807707e2441431b80d509c202d41a684050d4e11f47a58edf1e9a3d143b986930bde1d746af447d8e721cec353873d08c614d423e867d085a0ccc4188ee10d263b9a33ec67d178e19cc3338bca88fb3ba41998f5b08fa46842268b908c6f00040978db489c3018c14d801d00ee4414985873f0e7a1b6c36783450286051c0d5927702ca2552097c0011b9211dc0974077837601bc004842700c64c2c39e86db0dae1b3c39d8ed10c2601dc1a684e10ada118c31b8d811dbe39547a692491e8a37ec1998bb717862dbc5cb80bf06be0e6425290f88c6f1cec39e930b08c60a5c14e829b0d9e1b5c30981f5050618dc33f85830e761cf423183331cb23744729844d17ca17dc1c58cb48cff4c2c141867d0d22492c33f8ee08cfb19f45db46918bee3ce46fb867f889a2e643398b9c8cfb2f0c2148b968c6f01bc7308f5b08fa46d47a080e10c6d138636d86cf00de06ec03b834d00121b5c309867d1dbe39547a6924909c23d2233ec00900de06ec36780770db60d34338c671085a462a338c6cf0dae184c3388ee91dba3b94773853d0bda2eda338c6d90d9e14042768bb71752491456c8f4089db1c9c29e853f0a6e3dac6c2924517862dbc5e286350c5a0b8e1b2835f0eb243d203bc6cf00123b44031829b0042007414b829d26164bf4141873f0e7a1b6c39d807708c613b406a80b5068a) (ReplayFast.packedGroup 6 0x184c1268367079610cc3d088c10f7e1f9c149800b03fe05d41018ee885270a4c31c91b117b909369118f0081430024031873f02ce1cf439d82c303520bcc126800900c61ce439f81670e7a06a4179836717a605cc36d86cf014207fc1b39385037601bc234848506ca23043d0832f07972fd479c436586ce01bc3f38203051a0a8c70642f38e7e1cec16193850e4e3c046bc8e8f1bca061c2168973127e258c4bf89790a9614fc325837506ca1d643bb427f80023724103cb431b4905ce004806302da09fc03b938502e60bcc772416787964bfc5ed406380124e140dd806f00c60a5c14d829d040e13d40b385331dbe3c1c7618f4504ba14d2299c73b0e7e002403182970536081c1638533019e007414e9385037601bc0b380b509120ec43cd853d14be4a5429ac0cb230114ce031829b040e0a5c14e8009270a06ec03785331dbe3c1c7618e9b04ba031c0b391808a670024031853301664ad2299c73b0e7e0a5c14d8207058e07d400e829d270a06ec037800102ce14d424480b5019a14cc6d345358e721cf409785b30a6a3b8474681651dc914d603781bb270a0e443d188b10fbe1e7c45f87f724ea17ac343868f04ce3a9476680c704ba0ba2299c0011b42493c9329180825f1cf439c8e911e1a14f42d9812f1e11018e03184f5816613d4344424d849a378227ac73900124ce2031c6db0d9e018c7798367068a4cbc5b144df819611bc053443997a62f8439e87391e9215f42b98bd1168e2f52216c1bb00de3bac6f28e8f030e02f40f1897912e61f442158cfe8763099c786427f8e7e1cf439d82c3035209fc1b383b117a614f41268e0687633a446f58f0d030e14f44b3427f9bca3a3c77e81870a7a25ca03bc0011b4a1634143406380124e140dd806f0d8e1b6c367873900c601dc7708ed71db211ac065836704fe0ec4244858f0b5210e4216829d068a1c848c08b6308fb0d4c5ef44399db23b5c770873f0e7a1cec16184631bc211341518aa68763099c772427f80ee3b5c1b3873d0e722f4c29e83b11dc901de004806300ee4a4c13f443388d64952216c03f01a61cf436b86cf0e721cec04b845d08220fee358860f0d0909fe9c281bb07f609fc1b381ff04ce3d5423580d300de3c3406580a70f4223043df87e7051a0a7491389e1030638e4213c0df02dd0fee39f873d0e760b0c23183fb06ce10b42138f091eaa0a8c29e8aa8885b099c7034427889a2a9c5f182a30a7a3c321fdc6db0d9e379477e8ef70a7a11345f18c9907160d145c840778012018c9c2873d0e7201dc0b983b189120b3e2c791030b2505ce06681bb00de05b41b381ff07221e8446087bf0fce0a3414e9227059e060c0b9816f01c24be21c8c32f1e123a7c7aa80c726310cbe23580a70196032474842cf819a1cfc39e82cf244d05b639c873d0b663a3c77e8ef702cb14f4097c59f189901de39c873f0e7a1b6c367873b08c606a403b84890143163c2c985b709de0d3427a407780ee0d9c29a853d17a501de39c873d0b6637947478efd1dee11342cf8c1c80c74e140dd806f000236846dc8da51b4e032c235836703fe029c3d087a51182225c3df87e7102e0a3414e82a3053e36246ce804900c627840678d8d0126037c0c1816e80c70d9c0dd80010e7a1ce427684890b1e164c9a885b7066613bc6c84009801206bc0318e711cf239ac03982d700ee4cc474392fd26160a5c23b8e691baa0a7401a80a100fa02fc73e40a1889a39f203bce6b05ae39e403981af01661a347428e7d0bd611ac03b92fd26160a6c7348dd503ea098c09740779cf239f423580b30d1a17ac74292871cd600046ca81af00ee02fc0648dd5065e399203bc2d704da45f2031c009035e01bc0318edb265601dc2138f2725560284776816d25fa3ae479285ef04c63c74097c0bf0479028603180771e4e002476d8f1b01421b6c36b86cf0c7204bc1a68e510c163c942f79252825f071c0ea85f480ef018c76d8f1b000236ac050873d0d8e1b5c39d8f1d1e4a01dc14192fd261605b475c85e308c611341318a370822174478b407780c63c6c78e846b001202cc34685eb1e4a3b6c995806f035e028c03b81cb05b604ba03bc0a300c601dc00480b30d1a17ac7928f1d1db63c6c0008dab014207640b28def065f079c01f80ab0e7a1cec299416588d64cac03781af017e04be136823c80ef018c78d8f1d08d6002405986890d1e3c9476d80a107e201bc39f873d0e7604940e381d50cea3a4c16d839100ee0a0c97e930b02da3ae423181a9089a061c131892c80ef06bc42f40638db61b3c03180771dbe04bc1a68e5506660594073c0e71e9505967a686d70d9e0d9c5ba8b710ce6182c5b7412f80c601dc7a680090e7e1cf40e381d525b63a6c7a4875d025e0d9c779930b1bf606a40c3932f12a904be9978b7480ef002403b8297053a1cfc39e832f03964c2c0d492fd05061b6c3678165069a018c050806f035e1b1c36b87390e7604bc23186a70c16178c209871d076219f41fd863706663b845f2924a87f71cfc39e81a90716272c0b4918a87631ce439d86a71eb638347b6844d194d01de004832f0db61b3c0b2834d00c6109c05080770dae1b3c39c873b0d4e182c338836709be1cec39e8ee91cc20ccc1fd432f8db61b3c0b2834d00c602841f8832f05064c2c1f886d70d9e182c23e432f8762))) (q (q (ReplayFast.packedGroup 6 0x122434685eb0d121a3c0508a6522f606ec0ba8ef31e8a0cd479a82d308da029c3cf87a3117e22c441c882709324a841fc41758376002403184890d1a17ac344868f014229948bd817301aa091c176829d04ba0b4c0ba82671d3e3a6405f83a91bb20fdc96888251d1623040fc87e725e1099e169829d0142091c34685eb019202ec99f8267075207e497887ef261a0fda0bac36705a60a7412381bb0d1e029c3cf87a1117e230441c87bf0fce0a44978800b000a07e40ba842900fa1254133cec7057637fa12ec24714ca3a3c77b8ef101920ea41fb8823117e20e424c84950b42111c77d84151ddd09361268e9f017e3762126c0c9017637fa123c473271105ce0008da5054a36e46d882d308d60ea490a4063801229948bd891b00c63c6c7768f230a7a13c47918475000236ac7498a6501423c7416d8f190516167c05387a5112e21942bf84e309ae39440a58f2080c7002453280631e923bcc1b381731e9a1d745f04173800236d47a48e9b0e7a1b3c39c86d9014216cc7a2933b0b3e2fdc2be8bf309ee052c280406380122994031817302d63bf20b9c53d0cf205ae1b3824c80c7246c0048a6522f6018c06a80a102d605cc17682f5053a1a3c133824701923a3c12e8ea484cf3d5477b825d8a7a0a1a123c0a70f4622c441387a111821f9c3df879f117e20e436387390d9e1c7c1238efd1ed23cf41b3916f17be0fdc30f8a10848f14f412392c51d1d091e1b392f1001605d20b9c2d317563bf477b853d051505ae2348473231d0286243934c80c700046d2836709d9002600480631cf202847378e7d000236540398e71270a05ac21981bf028e39020b5c7a311621f7c735816b1ce102860318e6b1cf201cc0048e71270a39bc5ae8e65036a031c0b9824726623a1c23b80a70f3e22fc3fb80a123020ba414e8667053207d411e4247818e39c47358b5d0db61b3c1238473085639dc8c580a1064a0d34896922e848f01cc12e82471cf9097606381b5014e1e7c45f87f701420ba2123c69b1d0905ce00480631cde39940638e71036a39ac73c8073270a3a0c94c80a70f4622c43ef816ba52e0c9c95640a184d23a12031c00900021ce439d806f00c636ac78d8edb1e060b2c12380a104ce072c78e86ad02d60974219416b9e4e3b6c36b86cf0372394491786131e322fac2fb816b0729028676d8f03059601bc36b86cf0e721cec13381cb0912099405081b91ca248bc1fd40a18912072c2c785951e3a032c23580011b56034c219879f117e20e4050917f092e07bc14e844d02e5099e7818edb1e46246c0008dab059601bc78e84df04bb1e8c45887b5028e3944070832b024d091e03180091e363c0c74981b11db60b2c03782651e3a3c0c74980c7065e1e7c45f87f701420ba20b9d2271bdd028634d8f2480c701bc004800103764e1403180a102e636d47838f4d1e8a11c406580a70f4622c43da81471caa4cbc979417380c6002439c873b01421ab436d86cf048e05cc1a282670d2e0974770426797ba31f41c58b8684bb4a8c3348327171505ce36d86cf1db235ec0b94247a70a06ec0378f151dd23d6c23580cb014e1e843d188c111621efc3f387df04ba122c13291c713b2091a12ec0011b92034c0dd806f1e024c440ff828d053a0a8c706922713c2060c2138e3c83c700046d28db906ce18e49574173868a0c9c1494165800236942c687a91b8102860318009270a06ec03786db0d9e02840b28edf1e0e3d3474d80c703c63d240ea834d1caa4a8c1998b6317160d9c33b86691de6465417341658142002403186db0d9e05940ea834d04ce0a5c0b982b704ba3a346b98eab1c8a0ccc149425d853a1b6c367834d231614dc29f9385037601bc39382cf018e4a8c21582e30c6a18b412e8d771c960a4c173866906620d7c5f0425da5460b9c8c0866904ba2e2c1998e4885c73ba476a825d23010b3e36d86cf069a3b646bd8f1526260a4e8c585370a7e1c9c17192a284cf1b6c367834d270a059c1338e8d1d1e3aac722833309c1099e8c585370a7e06ec0378727018e4a8c215853b014e1e9444b881704ce18e431a862d1af23b5c199839916c62e2c380932484cf06ec7748f0106664d420b2c00902ca0ec2126cbd317b614f431c8f6a81431ce40048063270a06ec037873d01423b7c7838f4d1d36031c12681e31e9205cc167846904cd078e74d8f4d037601bc999875d014e31645f0879f02d222fc3e581e30b3e3d12126cf4d0e721cec779836717b62f84101c6690d5a2f72050c00900c60284101816502e609347558d731d1a1b6c3678727052648bc1a68e4523164a8c199853f0a6e0b8e31a862d16c60b8c5c542939d5635cc74686d70d9e1c9c3098e990bee31445ec8c73013e31b2126d3850e7a1ce412682cf1dd21b5c36787390e7612143568ee10c264882126c0c7037601bc126847704cf0a5c14e82b723aa460412e8ec6849b06ec037873d0e720b3c8ce8297053a0adc8bc825d1da9059600480630dae1b3c30587390e7a1cec35685b302ca3aac7528e9f0a7a2faa0b2c7390e761ab40b2826723cd05967ad81651ed5080e39c9385037601bc39e8ed907563c541338f0d059e12147848f05065e0ea42fb921282e71cfc39d91b7052d028639c800900c64e140dd806f0dae1b3c39d816702e609fc02a80a1019a02d423484850d5a) (ReplayFast.packedGroup 6 0x104c28e868f02ca395499e8f491e6a138c5bd416582c22cf48c58073085601dc19491831cb2391472e8e53019220b2051c06314ca00240008db51b4a028c31c8dc8825f008c1f740a3800236640da807314ca01648c180a102e617ac3468c13016600840c040638012018c0e2818100420a6c0048063038a47040b091830db61b3c1a6873d0e76028c09792b91e363b6c6f7832b1e3a118c2268f2504da27f2097c1c50302036c06b91c102c22cf48c185f302ca1cf439d8463025e3bcc7a68e551e8a37ec03881bf024e11c405f91ea82cb060406d801b02c22cf48c1873d0e7602d423184690912121c3ab80771de639547a28dfb1e923cd4038867a80ef07fc8c540638012018c78d80011b563a4c76d81612572460c36d86cf069a1cfc39e86c70e721b6403b930b053600840c0817f03a206b479181511e421c842d884fb0656436c2ce8bbe80ef01cc7498161257206cc76d91830db61b3c1a68b3d01463bb431c8f271e3a0b6c23580a70f4622c43da87df065601da073c1652315018e00491830db61b3c1a680e700c5059e020816680c7097403141678e7e1cf495d412fa31614ec2148b7706663b5c31c8ee881cf00248c186db0d9e0d340b08b3d0e7a1cec09782832616118c8c580e702cb10a40b3832916ed039e76f932f01cd04be00491830db61b3c1a6806301aa058459e873f0e7a1b5c39d86d9014604bc0388165042e0bb48c582c5253a00fc0ac8415258e104c1e2845d0eae4a1c893846901b6078c19481270f6e225c3d280a7066a07fe2148b7683c701c47258e591c8a392472f8e5303fe032413185f10479059600491830db61b3c1a6806301aa028c097807102c22cf439e873b05ea0bb4968868f053a118c0b28edf1e964cbc13689fa82cb09348c5842b0852059c0df80a702ca1e7c00188bf00fa20e424a8dfe82cf392c1938b7682cb029c3cf87a3117e22c441c87b5092a049c1998ee0825f460c7798ed71d1e47747268ef700e60ccc23580c9014e1e8c45887b50fbe01de09380db0016060412780b32605018e0b08b3d230600046d08db51b32364416b8073036a0ccc0318dc908ee18e46d2829725fa4c2c14d829d1b3a362401080bb006a01f40c0842903a22eec3ae8dc080c701cc0008db9054a11ac05387a311621f7c031824f03ea07fc14d8da480c700042f5868d090e37142f88db08013018c73c800914ca4cc40508e77075211cc7388e6d05a600046ca917b0e7e1b1c36d86cf0e7239f474280771cca059c7348153029a3a04390831b1c221c6413b831313e901de0da80c9014e1e7c3d188bf116220e441383f70bd61a1c346868f09124b14741406380ee002403180011b561cfc36386db0d9e1ce40b38eb902a6053479087210636389c1898f2504ee1c644fa4077825e0d9c03b80630db61b3c0b28147068e078c1238b4304063952123ce6106522d8a0f1c6db0d9e0d1c8c5929325f2078c101d33d16c5078e29e82031e1a4a344fc4165825e0d9c03b800914ca05945e98001252616320b2c0011b4e36d439c873b1b921ab40f1412f80c600040048a651b4a1cfc36386db0d9e1ce40a38e4d068e054c0a6931b0e420c745c489fb06aa2bca03bc1bb00c60024532917b00b21b6c3678077234604bc0b29135053a051c1a3825303ea4bc43f488b10f6a091c5a18e55267a4bca123c1bb22d639820b2c36714ca016400086d70d9e1ce439d8db51b92059431c81cb220a1a9c30484a2825f018c0048a6500021cfc36386db0d9e36940b38eb3028e39340a680e126364bcc18d83471c421ec401c8313117e2bc457c87ab02d203fa03bc00900c6035c0dd8a6522f6016436d86cf00ee0b4c0978147029a0d1c129825903ea0bb417a918b053a4bac97880b50fd2072c45892f904061ed4938420386524be20b6c1c7016905ae01283ee82cf016436d86cf22ca051c1a3412f86ce035c0008bd30b1a072c24493a280ef0024031800114ca36940508ef10d8e1b6c36787390db2051c726815326363bec39084fd068e136c9058bae80c701dc78d800914ca3bb48bd8063025e3c9c31c8f030e721cec35692c91e3904be0408e9303623c0c0638a650312028478c80a70f4a225c43287a1118220bc1d48eed1afa1ce439e87271e3a4ad424485b31e4614f42cf84e5085e2fdc2bf86330c7611241b0836909b901de39c80630012299439d80771de60d9c5f08bdb08724a4c1018f4c813f081411c40778012018c39c807714ca04bc0b580590e7a1b6c367809f258e16dc2c4858b080e0d1c12c409f9da2299439c809f02d606ec39e86cf0db24b1c2db858909fa050c0b38b431d5638f40c291a6813f1ce439d86ad0e4e3bac7808d791dee1a5c63e8c7518aa027c5ee416b82d605b20bac13909f904be00480630e7206ec532818922f61cec95a848902da04bc1c887a10f46230445887bf0fce209c8b789ab14ca02840dd85eb048e0fdc79e8f391d323cfc29e80cb0d36217a03bca6500ee4a4c13f406382ea018c000825d1b5505d60ba80011b6a018c12e41758012018c12e817484cf101c27e425d8e721cec353820781aa0bd20bac0011b920004532820680c7018c004800109120284344868d0d1e17ac0ba8dab1e363a4c0408f1d05b63c641d483f7104622fc41c8499092a16842238f21082a3c5a0bac00900c6)) (q (ReplayFast.packedGroup 6 0x4fc277815e8eb303ac0e2819502f11d5e11b8381046e08e4180828c806f02fc01b845300fd1cde1ed845c877f0efc1de86e28e4b01c416991aa8e470e0414347218a76215c2a0471f85fe0a1a38ec0df00711b1e24280bc8417082c18a46c380ae074c05a469584d6019a0b6c05702d91a4e1b381bb00dd18f6184863c8c8301ec32087988d23075c88c46858a1e12a48ad40ff81d204fa01cc039062603fa340c5a103c119fe10482388cfb167426c81e125c204a233dc445092919e61d980bc8cef0e941fb42bf8092033c15f81a18342024a33ad12102dd0ee61dc83b70dc519c602f9177066119b63b291068c830f2c0ef463f873213742d1463d853a08d21a5c71106890d0e1a186d5069518ee3f59327072518de930805e8c6b1ca491f462d822a43fa2fac07125e117ce23792c48bd31ca491e406d80da38622f3c6ef2239179606b82f4814706cc05145e380da4dca2f0c72f251d177639490e68bb71ca48a045d98e5619022ebc72b0c7d1756395863c8a8b1cb42a245418e5a15022d4c6e90bb105be37485da80df01bc0b7407f80da01fa0b8c06f02e101ee036807a886301cc218442f80e610ba18ac6ed0629131637584c489871bac26144c18dd613022ccc7290ebd0dae397836a8a8f1cb42a345438e5a150a2c6c72d21d10dbe397836e86db1cbc1b644bf8dd612fa2c5c7290ec1160e37485dc8b031ba42ea453f8dd2175a073c6ef01cd14ee45c88aa8a6f22e444145359172213a299c8b910f10e5646383948a2322c444444f591622012278c8bf0cd913b640e881289cb207440044e1903a1fd226fc81d0f911376439887089a321cc42d44cf90e62122266c873106d132e43987c68993228c44a44a39146221224bc8a31069122e451887a8667234c199447791a6223a21cc8d310fd10ce40d888c885b206c435442b903620fa213c8691115103643487da87f7225c40343cb912e1f42008c8c100210f164608820876323043eb43ab919e1cda1ccc8cd0e6d0e5646287368723230c39b436591961cda1b0c8c90e6d0d7e45786c2866b22b43614333914e1b0a008c771002106260608188866303848e14173836205ca197c72d25dd0c8e394876286431c24288431f8dde1c9218ec6ef221d0c6e37885e285e71bd418f42e78dea0c82129c05904a5095e02c825684ab016412a425980b20962171c6f3099504fe02b813e85b71bc42f042cf8de217a2166c6f10bc90ade37885e6854b1bcc26842998de61332149c6f309910a4637984ce851b1bd418e428b8dea0c8a143c6f5063509fe377871e84d31bbc3914077884601da12ec46d26b5096e3839144800300046e0424f800236f2123c0011b7109060008db4847b00046d842178002369a101c0011b4907fe0008d90834b00046c441a3800237120c4d26300bd05ce03780df030a05ba0b3c8a30fe5058e0d287530345039e28d87090e390396331845c817b016c20640a78396164a040c869103101f60dc832b231101de004839b25160022031c8bf0f79002636d86cf0012460c031834700ee3c1c72a933d13f609f47a540778012058436d86cf23060d1c59e8063000201cc05381c5238205f40c08183032a008400d8077257236ac7818def1c4e034c05e803300fa2994776863905463c9c03d80a101021e5c05a825b1e3222c424485eb104e4804791407d8012029c0e291c100ee37bc0be81951c4e00cc0b092b900c63c0c0c08021030601cc76d832b04ca4ac416580bd230e0a8c96b40778012460c03180a7038a47040be819502c21b6c3678347167a462c215842901ca29940c4807d03fe0ca403b407d8e7e1cec53282c300e6393c7078dd11c9a00cc05e82a3157a2a941c7807c81cb00240b086db0d9e460c1a38b3d014e07148e0873d0e7617cc2318076814f002403180e5014e1b6c3679183068e058495c8e931e0606cc0738edb14ca080c776818102fe07440c18173234d039e195826513f503960048063014e058c0b3805502c21b6c3679183068e2cf439f873d0e76039c03b8a65040606040bf80ab04a608141608097035a054419480e484070154010825282c700248c1873d0e7607fc94e816283ff1cf439d846282c7058c0ac40a78db61b3c8c18347000236ac6d38d91059a0ca405389fb14ca09946d041e389b2167461f417388ea4d3a072c07300c629940c48009230605cc23993150142394a053c073230600046d3924f1b2236640df80e51b1a03740f181d11b8211d4053879f0f4622fc45887cb0f6a07940938129064a15bc8c541e38002460c6c8807302fa060c0ef87cf0fa222c444b87b50f4a04a405384d308d211d42c98dc081cb00046d28da71ad21cfc393873b253a03ac6c482c303020a8c55b8ab103a22af455286330c7603946e04173a306391472781b5018e029c3cf88bf0f9607940ef8e5b0b3a060c72e816583a205f2051c0dd024d018e03180590012460c36d86cf014607140c080210481028e0318a6500b200248c181610e7e1b1c36d86cf0e76028c95c8f1b1dda0d1c9738b3d22ca094c16286391d720c6c010929d1e4a3c9c0c081591c4e09dc05081d10a3a0c4c78c8f2309c627aa051c06314ca0164004918302c21cfc36d86cf0e760d1c9738b3d22ca094c12c82c5014600842f5929d01a206040bf815905ea02cc0d781d10122) (ReplayFast.packedGroup 6 0x17d22f9c0c90be501b6015806c8bcf0c7c2f347c78abe1f1a658c1d102f51dd62b487749107191c44149cb8c8a272a178c0d505e1208e1c088229113185444448358aa620d2653c17f004605f40598443039e002228bc7670a2d00162fb800498fb120421f4c798a62441a636c50f052513e628e84f89827008400a823a975703445d541a1819e0682607c20504ad3036326858098171b7c3074c098dc20d22124c0ff02bd00160028248980f1224601c1d70b1d2ff6026812297f72f3c1bb896e97f30ddc4b849858a9a26125fbc3c9110526162ad855913092fd61bd837d152d2fce2af82e297d71c1437d87011ac12f9e06b85ae97cb1c3c2e0860897c303f44124bdb99ca0f246594879805621e25e5c4f322c52f262d084988ec303343b04bc78aa2453a4a7c6e3077225062e4802691371bdc44d8598927b083414a4879817221e402f49258182017a400c37f1001086e492821b127a087c4a0421b843608744a74925924a24d41108926978b0bb432e82f496e3158c1c1876916e12f0e02b83410676456437183c3004d2efe5bd8b7f0a0a2de2418c5bb111219bc418490f8ca61602484c90f12121424483490f8a16141c4874bbb8aca0a425dcc54d094212fa439c8730b4d2ede0c68641817619025d8c4b30dc52ebe0e08dcc97570af41764ba980b6004c00e87711d792e762b387d097330b6c5cbc6dd05212e3e02d80590e1a183a216c57f085a1eea5bac66f0bf11e0e3c1871a96e319743aa42418162016402a801f088601de03b824096df3e8c2278f7496d7228c2fc48cb8a9a232a5b4c84309892d9e2de86470a7d2d962e0831a96bf1b7436884fc8c2316ec2c042d785ae4e32306c6110da218325a8c6f70b311dd6331809108cd003e2a985a4800b003c0028774968f11141f74b438cb20b6a59ec49f097d1d8e1d2876295f3016c02b84a909f92bc602d805700aa3e9c7bd84db1f412b6629882690a622bc438391070eca2b6447e4af1816202bc2c74ad98162016c02c85eb0d162b64843907b0bda422256ccad9218e17bc8644ad98be217dc86c484987062122400c661045e20041434ad78b82183a31bc74d0ee20b12124d21d0491124e249863710792b4e00c801f004a437c14c4aa9815a1a32553c3b508751abe8ac82528d571aac3a186ae90b3132442c4a8580ae02d253ac6f90e35297e25487110dc528de292915a946716f42c04a198dee1c6a412c5531049284e2e082da93b30c0c08682e69397199c2df85d493870f4c1f28026825f005409749bf8096026a4dec3c7053126ae42684e893534054193900492cf154c37582fd07160852464c64911912596808832b20e52586247863e924321cc2d2452b8a5644ca28bc5170fe90d7e1af891b899e12fa48cc42921b924562b484629223149c17149058cca162a3ffc48b0ffd23ce386826691e3157c28687d091a70aa414f8fc891a33ef4151905c919f16f429f48cd88521502465c4a1098123262de828908521762463c4e51095203e264880e918b0d942458580918713242eb47a58b7e192c14487a50bad230691d858a842b1cbc1ba8214917f15cc2a148b9a062410c0c38fd08bc700ac03092f50bc522c63c184c0915f14ec46b47a98f520d82456c7f7097d22ae373871b116a21dc1ca86b90a7d229e106825491471ad435e84e690db1ca43258673072a235444b42158c960a241c8880906d5084e10982150dc5098642a886d0b4907de13081f70445226644c90cf0b3e411a44cc59b0b42412244bc6ff0b15225606b8893839202d2447c0d7111b072c05a488b91163e64135906e911709f4132827b1f2122263268836910b234445948838b7a05ba43fc69f0f0222ea43dcd130a8521e697a807a90e713741cc487181ea0602435c051004d21a62e388658e1e1b8a42fc47b0bda0fda0e6c1cd01e204fa42dc1b323d604b2427c4d111b6216426486690baa1ad42cc48498ad202440d6483f907e21244fa862316a12126313862113dd20fe5af89f30c4a2d3a297c52f063d20e61948ffe906f16ec29f4835893e141426048318bf610e443a4825893e2092417c577064620b62d2882789ba236a412c5050646130442288d69047044414648218abe0a4a40fc70b103b1d9413f481b81d605e240cc6690b15205e14988138dba0b6a403c5331125201632c86b090031b7c15b47f7899e0e623fac70922651fce42188770b021af425f47ef845e0b9a3f5c13b0fd31c4428047e785fe1f023f1c711068d1f861f087df89520a623eec3e105491f6e06b85ad0396446a3ebc7690b6d1f4625482e28f930bfc17947c78a420a4a3e1c3e7056d1f06388813b068d1efe26583988f7b1c4409d851d09f51ee643685a28f6f1c4409d851309f51ed61f08cb08f63171401347af8ea21d1c35347ab8ae615123d4c84509811e9e2e285c3004d1e9623b83908f47142c25f83c708cd151e2a685468f43044c171479f8a4216b23cec39105f620241b7479ba5821c6a3ccc2fb06dd1e5e08f828a8f2b16f42ec45478942151a3c9c01504691e2e3a8875308b91de62fd84a306691dde21f8443076a442a3bac3f717fa017a3b9c18d00f51dc637a86f104751db62b181ac8ec700c41fb8bfd00c11d8601f80948ebf073407881788ebb198c23245b58a5a16be2da87450b5d1d6e0da818889df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ec1464bb990ae21145dc4e798e0215dc73c48a589ba22927bdcf7b009606aa7e4c3e5059932862ac8ca08a37146c1344fbd87ba11727d3c39511aa16627d1c481087922ee45d84a30bf53e86203841e9d7f3ca461c4e7d8b820b32595c65916c92b2e75f8c82957f2afc32b864915952afe644864b157d2a4e73e8b2b15253e66250858c9ef7069c0d580cf012d320e64185550a963202641cc830a9e33227bac6b71159219637885c110c922fe25088be9df70f5c15b4d5f9df62c82046c5690cbe02346af4ba5974a0d3c5254f6d86a228127b5c5530a9a347a7b4c6f919cd3d9e7ae8f5f97120d3c5164f5d86aa0d444fd4f5b86aa28727aac54b19953d362e182da968b16fc33385d6967f3d345a2856f167d3d362bb857316712d4e313861f16a53d2e334889a9657195c5954f4183da06b406681569e7b2e1c5c289cb17053cce37e86fb16f534be396872b1a5d314e396872b18a53cc62aa854b172125862aa896098db19a45a84ac5895231b2561cac30c92192c3228ac49e530f847904f279e4e19243258ac69e4f2bac32b8cb89547192c3228aa29e4715dc2848e0f16a13c862b381131e3b149c1524f199e323c6e324864b15553c6655b865718453c5e2bb8c3c9e2b12741494f118cde186c34e4f0d98be0d445bf4f0987c23ba26cec65f1b393c1e1f382da9e0b2ecc2a78b929e070f04221451f8a3e0c72780c53106393b1e3848268996f1cb47634ae9891e01e422a4a758442448a469c5bb111221d424590e5087222ec6c688d309ae29d2561cac3196e195c5744d51876a1102561c64f0ca22b0a56ecd510ca2193456e4d519aa219545744efd8cb20b3a35fd1310d7e0c524a1c37912853bee1bc8aba9def1c3c2e486e29de7011c06880929a0715f42b98d029297252c4a685511681252e2a5855712953bc6879871a9ddf25cc2a589748f371b9c3cd4ee78abe3b9a776c5510aae3132772cee518bd3bae1aa88de9dd319645094cb58dee1be465a4eb98c8e3ae2773c7690f3d3b962ab897c9937326c2aa855713113b8e7718c1d0aba25d2771c5550aae25b264dcc9b0aba26c2770c70f129d2ca67708b290aba2532770c5550aae251a6d2c6591b4939d632c8e749dbf19743534d7d8a9a35f248dc91b10f93b7624f8cf69db7088410f89d49ce339c44a24e9f86f63a7a749c55b1d253b662b491509afb0f246be4e799cf2166276bc655156d3b5632983c9115937966f28c7e9da315342a98c4c9d9b19cc37f85989d8f12844564ec387921fca75fc54d0ab2154c64a4eb98c962ad275ac35514493ace2b085ac9d5f1b0418a4eab8aee16624aec55312b91ec6167831b07d61ec2752c70f06913a8e3849144801f15dc00748ad8dd622b274fc379127d3a4e2a989749d231c4409d84fa9d1f1c3420384f69c97392c5914e8d8e1e09fa742c36509923a12745cb650c1a2f948b34e878a0e142c67d4ac18c8e2b02742c5bf0ce6175273ec64b0c922a3a73cc6650d4d39d63b286a6920b24143534e7186fa2a32654cca90caa194c5614ca995ba195c6544ac18c961924560445780f20e6426684569cdf30bc2ab896e932f39bc73889810aaa265a738c5570aba320a737c5590aa6156c4c34e6d80920252735c9851cd532364d0855d191939ae60b855d12dd39a661c8e659bba2c42730c6491ca3191c60f4e4f86aa288a694cd291639393630f8b1a9c9719cc58d4e498c92191c4c44e3d86a22e2a71ccaf306a62792719c355143538be24186ac9c57270c16d47f78fee1312713c70d0c11011620b8045083d388e241868c9c431cac2de86471c3b448429f4e198b720b6a708c7010afa18d2707c8270b45383624186aa90df1694437871a9bff008c22147b990aa1ee26fdc37317a537ce1b98bde9bdf0d545104de586aa28ba3cac4c90f29378600c823a9bbb0d445bc4dd586a22df26e6c3551499372625780268f2b191c3ca4dc5827613e26e0c0fb109136f60f380b48f4715a445a88430f4536e61e387749b6b2d646904db184be17ea2d4d1970b5136ae2618da7899e21f26d2c3c3076a0b6a6cccd9916413686258802694eb186c53a4d9d87ba284a2eec66f0c3617726ccc37b12f936560a384189b23145427b4d8d8dfe19bc2cc4d8986f625ea6c2c5730aee32f26c1c6690ce62d4a6c0c4b10dc535fe3b486a69afb12842a39137097d35ee2be8cfc9af312c409e87e89aef0d4c5144d758ed216ca124c24902b91e661b98798801f0c8c413800e917b133c45e8a189ae70fac6b8c231056d35be1ee841a9ad71b9c3758b349ad319bc44b4d5f87d6119a4b4c37306f625a26adc66f113534c628182689a5b1ca41ca88b514312c2e4a883771615201e403853e9a5331dc1aa8a289a4f22d438d4d21960a0ddc4a24d1b82b210540aa4d1386a22e025fbcea71ece167c7ab4b4d969a166c2d08ea28f3b0dcc397879c96b30dcc1bd8962969f0d445c24b4d9d42167c7ae4725838a07ca33ec67d169a19145a7467d8c9a191c5ac4493818a124a277c1d509dd06de0db867c837706ec392407d84d601f25bac0c5179120c630a88308c6f1d2431b48d38dfe2dd2468c8d311a12f1e3238bf694bf0ddc5e3484f8de6297a3b9c645109d07de01781f68cd700cc3b941bf837e19aa3d5c54b0f5533fe3b486b099f3196c35845f585a6) (q (ReplayFast.packedGroup 6 0x2442071c0e301ba130292bc2fb06e60db292ac49f09cd494e1f08b42a0030ca41939000a4a3156c262524f85ee0cca458c8b10e350a0e749821905060b02926c8431679492e38792170dbe0d3248ec3e11425134e2698909121a141448e51b38c0a09528bfc23b0472440e1bf914890631bfc418475d81221d72802c38123653a7e323917e9d27191c88147378aca1cda738c381200939be7498e6e9ae73a7c7384a338cc635ca3e1c647146519ae32f87c288c302ec33542298cc208a222fc4610e9e117a924c043228549162d188270ff9490e203851d083d49062a78360a21f22d40b4910ea47f148c5f951998c36466270cc68d0d4d0c361b08845098222b418683c71c3243d2442c8851431176e2b985da83d31da42d685b703d2446a91ec7470d6148de09e8348a3cb47448f2523582660d223f1c13b1d221b843f14e2788161a0c71352338da61b5407c522f819a025a916c5c307b20b6a101c203183615646164f0d9e1a2c5a65bc54d196d48ae4198008a4531b7c3688346a44f14645af51bfa37e1e22912c345244704dc1ce51898dee4622301c6030dc5488625084c2a43f15b42d8521d9066055290dc3b323a1485e387860e84531714114831a9b0b07140c04d039a06361468f50498b8a3f127afc71120912fae5f58f5ea3cf08cc8f352159c662c3a909c235241b0814710520b9bde2c528e2c2ff10d1423614482ae840715342a78c16834b085c10181a49c5f0a5c7174bff8e5a1cbc5ff50598cae192c6114d818e1a36027e5c74703593f1632c831a99af2aa43554ca5a38a335c2ac8ca48d531d1c3544fbf9f7e42347e582a920bd3efe7df829f055a3f127dfcfbf05464162902c0a905d936966d2843ca2fb46e417649db95520bb214bc0ad05d9080e14b89db0546080a3c9c0210f25344667b917d1a21090612081a9035a4814075927b009e0024903c3b5004d04a606e8128a40b00940108181233e02cc900c443001147fe370828c8ecf02ac3b34d6b8dda35aa8c4cbeb2311479e1c091e6a3fb0954710417782ee069c0e380f8a3d747ac577516d96fa15cc5bf4edda2da3b7466551e7a1f647648f351fb8e1e474437147a58ce61e928fcd1cf13f513be2778154a3ef12fc24f91f5962647ce1aa8a1ea3e33d6c58851efa132418c14f9092a3db0d2407986e2a3d735941448c14a3cf042414651e58e2236028f0c31b0dbe0a1a8eec31b0dbe170c2e282e723b7042401351d986020c0c01351d1860a47428eac13302ad47461838026a39f0e2c50851cda2be00228e5c5990dfe31c28e4cbdf07162e226c2c57719ed32fe6c28cbe93b327641738301004d392e7258b1ca38f393c58b51c58aa615546474de59bca2c8a8e1c71109620c1c37151c1835a06ac0f38180a36f04dc0ab4915812224528dac13b068546ce088828aa3631b841a2479d8dda1e72664c1ef0b5d32fe65f857d199146b65e7838b16f146ae62b857318bd222e445828104fa09b47c551a781da03bc3714dbd83da36f23aec5690eb946967d4806d1fb5468e48088df0c3e23f28d0c1d5068546761aa8a2a9c9f393c62f519b8a9e38428ccc64f0f353d7e37c8d0e9ebb38e47af8b209c733d7471c4a7586f229d23bbcc350a0e311221bd1150eee10dc88f51958942153480a518f839a055a8c6c56307b6456c15284ab231a1d0c233845d033e447c2d7518d8ac616dc2d6819f223e117a2ecc2830bb1462e0a68418a3131bfc68645d9884617628c3c221043e277a8c0c1ef0b6d45fe2de85d4a2fb10a464949058dee2354482517b8ed245ba5a7cb4f163945e6387860a99d71ca43958ceaa1bb128486e487f8cd221fc50c51778a5a1f5a80ad015072145d62968420a2e71c048a8859890f71c042be84a510f616623b3c0ad0b2514ae38587670a5545be2b181ef0c5d45b625084a5198d45ae2b382e2a2cb14246604d139a262c625d9c54d176524460898910a2c7152c62b51618e1a1b8c4a0c5c712811cde32d8736a2bb3bdc0134f15878e3c528aac62514d10f561ea8290a2a32144274514f8d82150a8a0c0fb22810a8633482a0997b14242858cbc935726ac45951458a0645061e382a4a26f191c879511d8c8e4472896c50f0fa1449e1e38f209c7b38f45914a818c4a2a02890c65b0d4d388638891529bab12bc43448cf8caa191c57542a18c420a82153cdd516290a8632a86e905420e541c88e21113a11dc34f829f22050a86150889d10ee224446782a72205298e30b862514c5447631290f38e3643cc467510d90ee210c467910d09811ee6252856f091e10a43dc510f90aa150a416c82d0ff93a363b28e8ca21b03ec10c82e690e71adc2c64807891e21ca155c219050d0a862de869f05420aac40391028a371c2428d4add95ba1914325864715bd05be1e3816ea20b14c41344cf58ae615dc67a4f178ae63c5a881c5bd0bad2b963398ae4a2031b4c13450ff8e56448451950f98e1609a2691c72d0e56348a461c3650b7a230a654c3db1e41216642c85d497732ee47cc4ac1958232a2874c3bf0179439e3748e20a1bb127c61e50d989f613f4242858ea19f0f1c5a150c98c8a192c55c508986a62a6283dc2e1143939e646a8e788f73152c3dc8540a09312bc3714fff908a3ffa823c423078e11727ffcfff098140564298542a00b046c11982e69fff) (ReplayFast.packedGroup 6 0x1e8448b4a63880613f2530c0dd0255292609c81f10a061b3437786f514923d7447387c094a7337c10f8a4a949304e40f791be948b1bbc37a8f5c93d70aec11b413982723a9c281874b0e821bbc37a85b71eae24e62d091c6926f168476249318de21bcc37a8ccd1482087c598491fa32e1602489c503169a3a742ce85a11ea5116622c83ee918b16ec462490d8de630aa485c50b189116c60f585870b61241e32390fe91cf239c36587db1d22161405a48e78e961d040f581d70b61239605987410e92446a471cdbd016a07446a6483f8d8a1b2c0e581c709f51f6e36286cb00ae016c27e477d8e821d243538487083d11fe3a587410e921b220f4d07f0d4d04e6281874b0de21bbc3a486f5027211fc3be88e513d6295452880fd0a1618844988a4f03d2294a3bec77d0dde31220f4c90703d11df6281874b0de21d043a4850b0c4e189467d8d0712261b2667f87db0fad11fe37786f31982331a09cc50311c611fc364850b0272238c37886ef0dea1df407e883f13de243430b89f08efb1bc449a86210c2e24e4486893682731d2c3a091810de2239c530813914c51b2623f86ef145904e607d874b0d921b143a686cb080e13f427b86090272291223fc50308fe238c30c86250c4603ec36287410dde1d2437a86cb12461a9c358890d16aa247c07e89c112161df4201848909ed1df63a5874d0ef924363a087490d4e1b245c792430d0601ac48649238de21b2436286ef0d96248c4e58407248613f427b860900d604e488c490b8d8a1b2c09c81e7121613ea486c6c50d96101c27e8139016911fe23f890c948b12245428a451b7a06b2522c0cd083d243637786f118d1242e3a5874d1e821d043a48d4d03a2446a23fc50311c6142c30f86271216243402d85030c3e1bc43a086ef0de61d24203847f1396241c2c3911a921b140c3a586f10e821bbc37984070b5a11fa485c6cb0d8a140c27b84fd03aa015c3a586f10e821d2420f81470b6e34e4035911a91c71bc436486c50e821bbc37987490d96238c4868cdf1216187c3138cd9238a479466e490d8d921b143a086ef0de61d2436586190c4a188c672890d240e33b2471c6f10d921b143a086ef0de61d2436588e31486292c310861714922914903c40723cb13f430484f703aa122405a86b101aa107a8e2c6f10de6101c66c4cc18de21bcc6608625147d241e3a5874111d707c42db48dd8de61bd448388dd01fa23aa8dfc6f30dea30ac58980fd12e146c6387834c91831c0c394838b06ee230216ec81924722d9a141c2dd0505454610e8b66a273469c013508d86ea42323f9c7f31a4d026e023809aa25f0c0414350d38cc208bc5b250c18cc20c6a854c56507ce0a4a841d1e5004d41fe244888e9dc347447705023837206f4811507d895241e6388813b09f91ff638091510ff941be24f8701064615dc2829150807f00fc9175051939642a281bd201076a00223dbc4a90f6d233625288cca04b1224344501f8cbe0b3a7ecc56705213c4630a866f0dfe44ba6a6c74d0e96069a6a5c6f5051a1cfc3714d378da646c2541c205067a094a002c47b000929e605c805e90e721cc13e827704da4142439c87304be09c48374873a0c2099482a45998ae6439442988730b3129ae2b282a48bef1bac2ad83948bdf188487f45ed8bda41f485f85f721a517b62f790790bda41fa2f7c5f10bde430209fc023027d272e53589ca94ef06340c590249397272c5388a830c2a29e2535cd3714ee29bc30d8a6a94ef185c3108a769a6f187c31286271a95272e4e58d550c3a35324e5c6190c463572469c481154d22ee17e836c915f010c11d82350cc20b6a455c34f162d1a06064868091130834129447f9a6e33642858d4c877711fc1dd80bc8bfb185c2fe487f96ee0d44587486782760572431c1190515218620286c2902b11ac24a477fa3b2009c082828c8ef30a1c3a8831a8c77171c204860e8bf3127c28388bd0981165e17f857fa41a47f229cc6210c9a135637488ab0d6a1acc70e44758232149c14c4449915e1ff2217c6e10daa13ea1d7c38102223d021c9c6f52389090e418832704850d8e30d88d286bb1d4c17142df896213f2121cd6924722222100c52d1991070e1bb8394810316fc33486f70e561b9c1a9877f10fe206463681c301021a7c44e889f112214dc4e585d70bf217ec16984d704860804144839305be2052100c2d303860804454853906c60e541ae863a86c7135c23a85970afe218c16fd21108e5020637b86690b7e1dfc40c8c6d038621fc1a9872b0dce0b8416f82650bf6220429b8891113e272c2eb8f1108ea166c100877909aa0ebc29c857f10c2219c0408435072610bc1ae8449072908061b182010c7718ec976487f8b7e19a437b887f0e36099445d4b5b86a22822141c5bd09161324141853e95e301449034ad9a272150a461c6e9118524263278a3891f328bc591834f171519c60b891bf00c111ce2398b5a89a70f843308a12815f3bac480853100ae01540ad8903016202bc2c888f90036004c484812311ee15dc5788ad909a6015c80f8059210601540ae826b065606540cf90371fb202e40158670921302bc054805700aa044c0f9815c8f43140c3d08908a4b73bac92cc8f912022b6438488f70aee240a775ceeb11d1129e06e84a709d11e862b387a0865f05a419749118ace))) (q (ReplayFast.packedGroup 6 0x10ac2f98e05026212240b5843b1bf105ae22388148263382c2388fa3092a111c6fc409d80220a740188131013a3b12098c0310de61bd4030806d0f12060c0c6924717fa00dc718412f80623a2474e92d11bae027697b8036800b3b3c7698ebd1d5a0b64137800480bf1bc4379801702d5004604e80e90dea006c36286cd0dde0bac7ae8103068e04c424880210d8a1b3404e80e90dea1bbc7ae834904aa17ac1a38325020603ac07d801100ba1bc4609801b0e820bac32e868f02ba06e4097802f04ea017c3c7842704ea140c2f583870dea1bbc02e87410de61a3c296841b238e1a9c1e38f0b0d2237945fb862b23e22da4482412f8de21bcc7238e671d8a3af4198846d0ec61eec75d842b0cf604ba248c6c50d9a027407486f50dde3d741a38325020603ac00886f11826006c17580c10262390c7318e89066200bc13a847fa2521e3403241318392053c23f81f2813b004402e86cd0d96027409880f9038a05520dcd1b30d4d027637a86ef0372036c37a86f118260044248801b051e02742348023002a1d04379865d0d1e1f547628e171c8e00b459a80611d7a1e1c3c887e508562ebc24a8ecb088a12041f78ec1088e3aea3eac0db0dea1bc460980110922006c147809d0faa0044017846900ba008c00a86f10e821bcc32e868f166a01843c8842b092a111466c47d58022036c37a86f11826124400d828f013a1d04175865d1cae1f543c387e5166a3cdc5d790ff1ea52cd624386a68fab3854008409d8dde1bd414e809d018a030405c8e311d3a37f40a482b51cae3bd47ae8325024e1f9476282750fa91246008805d0921294e099815a9263031424c8d0500c1124637a86ef0372056a131c6ef0de61bd413184910a0a142459a449184c61bbc37a91531261098e37886ef04c624c42838d3b043e299a131c6f10dde1bcc282850914a5089636286cd0dde1bd47b0401185d6004437a801b0e821bbc32e86a7044a1a0c05a81310922098c7ae44918e821a9c09886830036008436286cd04a6124423f834700361bbc37a8691112a244e5a68913238d2d3637786f51e9e2d348e3449182621b1436686cb02a20d1c0e780f884c71b143668348844b008412a8a450d8a1b341a486ef0dea06e60998f5c802300446db403d912a0d1a008c6f30de20044097844503720bac52281331b1e0c9406d801b0e82197434786a720fe36fc23781c1024e1eec2158495092202fc2cd8d871b7602440a790f8802306e452281331b1e0c9437a86f11826366c06d801b00421d0432e829d1b5a00f46e186a70ba241fc6df81c1024e1ecc92383b1006e361c15a8da300e207e40088225074a098c6d791b31b3d06e66cb80c9148a0c9417580db0d1e46fc07480eb0206363c6c981b9024e1eec21591191b7e040c8e280e90192006c36286cd0dde1bd424a8469016a075c8f2c3471eb9471601180150de21bcc22283ef012a36b42298d86a37f0bac32e90ff1b2e1d2c3a085b31b7e167c8cbc6ef0dea471a8a9c507169144662378023002a1bc437985f3092a111404a83ef1bae114c74a50ff80361b343a086cb223607540e880f8a1f3006c36686cb203e071c0e280f8a0ab4b6424a501f83e614b423f5001914e22841624637804a006431b4f81864a3d727b0c3491eb93d5e7ab905505023e027abc27504ee3e424b2d00112c93d060f585ae9e17154c2ab892e9de3279476d8a249ddf156c2ae8c869ddb0f745d24ddd87ba407a403c555100d169e24785a6861b127c1864d71893e141c2604d4d87c239f23ebc5210fad204e1f088130f8d34e61f08ac49a0f157c29087dc90b3192445645418852192442c854099f71b5436f860899cb14c487c4c0b8daa302a66fc6ab178a1a9a66ec18703c133661f7841a8f63197c3d84cc18ea61d1c3a883dd08ce0b3c9188cf88ef31b4436a877882df127435e816f1fb12e9632f82da972f041c09a851302b52e3e2b283e7172e19aa5aac72b0c9215741ca4a858ed61c2c1cf4a499de21f0a4dbc9a10aa626da4f5c5570aa62662491ceed1ddd245e241843a921b19841f68d7092170b14068809491c70df42ab83948a7316b43a786a68273142409c40d781ae14e4471890c8a7314e448b890b06aa0d4418980d70f421bbc07e883f01f61d2c3a6869b124624a229cc9170a72242e06b80fb0dde242c62448e38d36238a491c1ad1246147476449238de21bd44f5469b81f61a6a48bc6f51626035c07d890b8dde1bd47ae869b82761a6a46ec3c90f851a6e28e815881af23743778c490e82035c3a486b112161e8434d851d1e9d1a6e46e80d70f421474785869b1245242e3d0851d1ec1237648580d70f421bc437a8b131632147446e8b1f0c423d82485c0d70a731d043a483550a721ac4515453986aa1bc451283550de628743d08311062614e431085531ec214742968c3e91bb1d043a486b081af035c46e48e78792279a46ec6f516261bbc41fd1f31891035e06b80fb0a3a07b636286ef0dea1b347ae915300b21f0447381ec8f4303ec281813914921e8446e81ed83da20fa471c6ef0de61bd44718ba51669238e3798ddd0de61bd457a835313d120fe41f86ef0dea3d740f9813b01a6056a0f6c6c50dde1bd436581ed1eba04ec74884fd090a238a46eca490dde1f6e37a890d1216471a3d0ca490a061bbc36587db11ba) (q (ReplayFast.packedGroup 6 0x125422293410835002e37a86ef1eba0c940018275000a0ad4017805d053a060c016800b02aa066401b8e631c8611fc198403784ea00bc01b8e3f0362062201bc1b30311002e13a802f028a01943c38789237a1eb41d880371c3e46440058038806f0c9413a802f03f202948c88e1b1c260cf43ad8e2480633bd48c98e30805b060c37a86ef000609d47ae802f00ba057409b813b003a3a843ad839d1e3d007637782630fb50016001802f0e961d0437786f505d6197400280c500c21e1c3f2801d005a09d401b8e01125600c46eb85b7127100c60f786f50dde3d7419291c704c6166c06b8e051b96072c0a081f31b9e0654018403784ea031401780610f2210ac3c487ad0dea147429680af006e375c0a781491b96373c06e8038806f1d0434785f30eb638146f681d7223500c61988dd2805b060c00e8005018a000c01780610f2210ac3c483b10f5a1974008874b0de61bd414e868f04ea00b41e3816b08ce37e40188dcb0246006422040318de21bd48c88313001627bc4738100805b060c6b686ef0de61b9437a8df1013a372c8c8831301ae002c0fe81fb020227d42ad849f0df6141c1af401d800a0314001802f00c21e341fd8789248e1bbc37a829d0bc601b401b8445089a060c7ae8275064a00b400e831306ad00b637a80110de6048c00c804f08823caa00ec29d000a03142f1844d088a000c01780610f12491c01b8e291aa238b2002c00300221bcc37a82eb053a001400e802d0246006402780310172178c222804a80631bc46f88e0904f21744512402d805e1d2c3a68183035201b46eb8e0904f2475c3ad8dec803b053c0a0802d003a060c0368dfc803b1bcc37a81230026013c00e402d8d8a1b3437786f523c900763a58741039202d40f98dfd0b5a02e42f1848100610016718800305d60a7437786f30dea37f40368183031a062c74e8e7b0e4a0c4c06b827513ea27a429685071e9d000e03780c5000a00b4159863700061a3c0978131003a37c49a2879108561254234846f08da38145d4888e803b197409787410d4e001401686f10dea014411d82051bbe1974037874b0de60acc31b83ef08c60074062800305d6120c704816d051e22541378dcf035e0b5c6f641318de21bcc222813100a20fba098c445018a1a3c6f88447268a37e43c387910856245c8d78de300e2382c09884ff08e20b547028df5093213c41d2857907e904be0378005005a0acc31b86f50006017400886f305d60a74097817308a601b40c18bfd1c52062c73991750e4905ce06285e2825f031437886f300a204ba037c005005a0acc31b86f10de60a74037805107de11146fe81718172178a037c0051bfa0a7405c85e3000a37f42228005005a0acc31b804b888200c67a1844f1e5900b676280051bb600ac05c80610f2210ac14e806d0306178c22280030de21bcc175868f089a114c7608ebb076a00b41f78ebd009e11b470b8499031616543928e66805b016c0028ddb0056197400187410d1e103c3538ec920fe3b2c237859b12610016002817100620aec15a8eb100e2000c175865d0096060c0cb819f1cce385c01680df00b61d04353848720fe0184679816d112a3b2c3c381af1c8e3adc23787e500c613c40378389024d012e002805b02e200c415d82b51d6201c400180110de61bd4347801f1c2e00b40dd8017011e012c75d8173090e41fc8d98cf31d963ab403081af08de0b4450a41739d623b4c27f84711d820e9c0b941bb85d60254002805b02e200c415d800300221d0432e868f05b21a9c237907f1d9500160b880310576000c02e801105d61a3c75e81bb000a106a00fc0470245001623682bb0de21bcc02580051d820b641f79341003e060c0cb819f20fe399c70b8ecb01be00b429e81bd0ce10b6637986f5088a024424a8123107a385c9308efe83771d0476f400580961bc4379800482e7111c0b58639107610d4218417185763b12018c2bb018a3b12001c003018202e474492d11bad000e01886f10de60a740018ec51e5a4b4415980511bfa18dc097cb470bc5000e01880110de61bd414e8003025e05c474a8df100da060c0c68bfd1c5105c615986370e961bc4379865d053a01441f7844508c605c42f18dd682e31bc437a80510476081400e86f3056618dc1f7844500220a74347817117fa178c6e5802d00c21e4421585f3223e38120b8c6f10de618dc1f784450e961d3414e8183035201b46ef8171107a498434a41718d1e17cc24a8e0508d20744147412f8de61bd47448ebb1bb601b40c1818d1c2e02760278122800700c437886f305763aec0258003000b0ed422c400380620aec75d804b056a3ac40388e8900221d2c37886f30dea1a3c760846b013a0184001802d1c2e048c0cc81830122399c0dd805f07de06c475b9177076600143e2833702e20b5429e8ed3180e3b2a002cebd261a10ac9ab85f30bd63b2c12a8c070009027623587870f2246bc2158b75092a3b24222840f00be3af49ab8ecf0bd617c412a8eac80630a7434783c7006204bc04e82bb1d8a01849308791107a05cc0b58ec082e70aec030878700c63b1415a8eb100221bcc37a868f085617cc7658481087e11143ba808f093612540918cb10b2a11c470b8e671da605cc60383671d6d027614e812f00620f1c3a5865d0d1e119c04e8dfd1bb60acc31b80610f22) (ReplayFast.packedGroup 6 0x8400a82388c0f1e9c1664441891e1a721e1c3c30881180e32d876921d517f632388c28be31de413445e386fe476417345d1859a0b3c36f875105cd16c61e4890e8b3f0fa45dd45798b823f222a2c2ff022a0bca27fc383034d13ee09d851908ae094424d8491095e102427e449b85fe1f0428c871f073a124e3a387530b611246234847f809a010c0ad4469804e04148bf445986361d4438f445785fe3882227c40715ad11168dc86c288770dfc3f74435a6d6119a218c1f10b690a7e240888c84c7098c7e68fc1053e3f1a213c56f1a29104e67885771a31103668e8cf51a65100e36986e1068d0fd621487730a890a168128284875301640fe410986fe0c0c08487ee874f0df432b8456874b19145a2439787b629aa1c4c661056d0d5e3128a4e866f0a2417e838b06ea0daa16cc50705af127c1e48559097d0b5636a882285a3455469e42b5936e156c2ab8cd485673dac7aa8cd484f31cb4375919484e7198c48a426f8dbe1b441a2426384c64244154906084c70ab4151905a844b1d147e541fd840a04c20fdc5090a1630aa0f6c09f220608ea0f0c88922ce0b120e3c40d0f1d06f68ac825483770ea496e41b981aa4e8a0cfc46d0ced03d607a80f70333180430386e2832f17fc3014195824a05620c6c21305350626061827282f744ac096417389c60fe20b6c1db024a055205ec487017905ae064800d001610ac3dd415380b20cec37183b901e6437c259413980aa0e5a098c3b910d504be2408f0282031a3c10340e18ede140206ec01d01722a3206bc751050d031662d850b186102e600e8375160902be5c0838b17ad029654c8aa507162af2032d1c918fd01862dd85fc80bf30ec630850b18fd012e02582a9053e3ec2025cfad05463fea01ecc3912fa03f4590402d955a2acc2858aba80531c4427d401d86f20dcc55240118ad21172002c0bf089a11ac82a807a80071b14366800300522914008834900ae00146cb81c7051e00f43be4011807a001400180291b2e2914008874105d6197400e82510372012a00ecdbb148a1d2c3a687410de61bd480088a7114200b46d18d9b02b6362c0f6801d0626071c0b6833d0b5a07bc6d48489090205ec6e38db31b2618e41b38b08809700a420f803d8052000c0028d97148a1b1436687410cba053c0a48d8b06920d1c6c7805903920a3c06b8b351b5e138c6df848900631d0435340298dde1bd47ae8029000a1bbc37a803d00be051c0188e1300963a8202fc03d00521b14366815906920d1c02a87410cba1a9c0e4828f0d960bac32e8683015e120c80f8255122a017a01ec03d0052015400286c50d9a1d04175865d02a6052c7098e971c860d241a380a51d12105406b86a71d4e138c06e403d8052015436286cd0e82197420986a7090e0a3c09b803d02b100a602a80050e961b1436686ef0dea1b2c0a6814302a245dc7508f5d06920d1c0528e89003a13ec27e840303ae0a3a002c6ef0dea3e04002401f874a217a002c1db005200140aa8003000a00a46c78db7148a0194030805900221b14366874d0e820bac32e8347017203148008255003e0094234851d0179031612881b881731b1436680290006001452283471b1e36dc030805900221d34175865d1b5e11b400f900104a202e4026877081730184522865d0e9a400412892e4803f06cc06486f30dea0ad400f81991b46060c6c9807101c20cc48ef91e905aa1f3c6e381e10d22167c6df400580ca054437786f51eba018405280650052016436286cd05d619741a381db0e961d048bb8413082a1a9c00286910202465c06280b882031bbc37a8bf7238d037634880b8818b167c7188e571e6e138c06b40b984ee1bc437a8e371e5e0c4c2e889ee800b1bbc37a8ec5238e167c00240a5808601ba014c06500c2000c14e814b148a051419e8d8b1b5206d40528d9b25a201bc6c38029176d029637a831313ca09dc6e140658e82076c3a585b700ca018402c80a5018a1bbc37a806900de3d7409d80b8818b1d040ed874b0b6e0bac5228b4d026e239414740a580c21b1436686ef0dea0bac32e91e503b6029205cc6ef0dea471c00e8936815f016434884171d2201b2052c7410e9616dc02c86ef0dea1a9c348891280db121c036406f8de21bd4102823a80db46cc30280250179012e02591c680c3076c001874b05d6089402b8061148a04dc14791770dde1bd48e38db70b3e23946df40658006076c37786f51b7600c449c8db680c308940ed86ef0dea050c0a5803100c238d48e385a11c6101860ed8225029600c409286c50d9a1bbc37a8f5d238e0d141c380d70dde1bcc37a806100ca47c2030c6ef0dea0184032d06f1bc9018637786f31871012e37786f30f4204e401cc505187100c63a587410b6d00360d984db0259002e2368bc8800b1a4476540038dea1bcc0088005001600b415a80030dde0bac14e8f5d04ea00e40a4816d038e04ec0188183032e07bc00e8ef91c6a39fc0fc91910e3a00343ec403188d209d4017874b0e8207cc2ca85ad090a012c9a0844500ca124c3c483b10061012e02e841880731bd43778f5d0d8a1b349664037802e0252016c19f003d002e005874b22ed002e00282b5000600bc02e80110e821bbc37986f505d6197414e868f1eba09d4005801f02aa015c09b828f08d2019459a87890f220ec42158031018a)))) (q (q (ReplayFast.packedGroup 6 0x150c2a387f70f8a15c42ba863303ba07e4038436d96160db2268c6e9120d0db61bf801316410646009837f161606445904211901621541b686c10b1906461a5801307062c2c772819106fe1d441b886ed17be315c62f872f02d2084401e8c39094216647cc885709a244c442287c5098608645b283990ba631a22ccd1ab18fd147e4068811108a132c26888cb0fee16747cc4279894205a439782790f521674362421180262c2c5ef819118ae05a41a58c5f07063b943a88c7f0a3e084463b451f97be1cbc37683710f3a0e641c884d10b321eac31c8c7684c31a1461342118c8e19246348c270b823c1a0c8c3830026147c4be401b9a3222d2009c34b0e260dfc3a9873f00263d742878af90421004e0c8801306aa2874318801306aa0e0c00d82610e260dfc34d884b09be213c0ed8f5d01db147409d81591a7a008425880ed04ce47f2427c38314be24aa318cdef00250ec632482ac83230d2c1bf8713238d006e463801386960dfc1c181910026006c02a8057221205540ae8513024506461bf8b0507620d2c1bf8383129609843a9873f06e2147458b8b1502d218c41088b110d362104425885309be3e640c8856d03b61ef42588d3c8c630ec41bf8b1502d20d2c58b872f0706252c38982610dce0dc457986fd05fa213c73484a10a161a6c3d4884110a60ccc2a386311639213e389837f07622c540b4872f06960e0c4a586e70ea60dc43428d39161e2c6432983ab09da3454435469b8a16232a108c4a9225a2b144f783d1109e045c8e882111c410ec61bf8383128909861a5838306fe36246c383b104c225121d8c713238e142c8f8426184c2076c34d8d5c84c3361c1bf834b1b12359c58b8b15162205a425082611645088e1d882229abb0dfc6c48d5d15e536261c18d8901fa0d544954d899eb6361e3a980fb225935b63a387510d61359e1c1875306fe03ec4b18b0501fa44b45e74d5d86fe0c9471c476f8ae61dba6acc407181134ce69982da9a7b04ec0ac88670082048a427cc092436213a69dcb8b06a628ba699c7a704620b3a696c2291c552b660738c569177156c0b484a115b222ea3b7c1690aa21dba1a5c519092634b4699813b0e22016402d84fd073a1b841a54d3389261d1c3a985190b5a16dc2c281f1016925fe4bf89629a5b0dfc3a385190fea3d72249c519092525fe4bf838b12a9347625488209a33210c4654d15960a17845794d0581f225024a6c553129933ce36f83071c5505c67d581711fb933c6021815499bb04d45af4cdb90fe309a57cd25b15f133668dc81f2918f0d545084315918e0c52585c74701cd02be0578c6a831b1b5436686db0dc20632583cd89161525a64b4894d12d20ddc5834cb19a0634d208bc107022e009a5b5c1331dc124560d88b6a8f3f157c3cf47ff8ca624523fbc37b0ffd11e637f87f684cf1c34133417388f205ca005c0c9001531e63808eaa98c3192c84648cd8a9e2332030c6f900c1304e3268f1094f314848c649ef8a4e27ba05cc29d01710f562b283d4834b46ec0d2402b805629e2604c51320f918ee386863a8fc3143c3f04b978e262e5a5fec6f923312fde02a924897d70e048ee4bc996a2472a1afc6eb06bd2ede18391ec975f197497242a18e520a82574c55715d12ea63738d2c84831cfc1204b978dee2faa317c5610c5d22fe2a688be885b0c1477b4129885a04a25bac04d22852dae05d8cdc82a704ec1a0815296d31b4c6044b4d8cb21a0c2028e8a968f158432f8fbc968b1da475949138b76185c28389128fe715541e4850b0fe52cd608c912c948f291c3128cda9613154c7ba86368fbb149c3ee401188460042535c49d0dba433c25f45a78aaa169a522c2551142171418d491392262cf2042c06b010a036233cc4210cf2107a50ac76518f127d6986819e93df045c1f182988883193c22049d98b82409430449b78dd61ea24d5c3d1052524e6089815e926f26ac38d49318aa205a480a49158ab23b0a27bc4070e1a12a427b49139b4e1602473c3c71dd1239607e92508fff03f42ad81908a7f14fc3ff87c491872c7c5c3835118f5223e4468d5d0ce6358a446c6690cde3562435ce3d18fd199e6b08d670cce359242fc70d09f920563238ed6901f1dfc08a91488fef16fc33985fa85630df403c855d21de0ac23f7c5c905351f6e32b88e28fb30f745a141e983d21ac203ac565052501c603891a8809701d40258fae87eb153c1fa47d58f262ff23e2c2fb06e60c520dec1bd06911efe0b488ba8f0b04ec3c2847f23a2484a3d6c4b721e91e8639782fd11511df62b68d8c8ef3452438f8115013d003e282800e8d4b14248794677a1aa09b484046718cee19c2351c6a50d461d523b9c6df060e0c144e18b428ee31c14426843916d51dbe8a688d5101621548a7836c8ec724fc1ba8962855b1bac3fb407580ea012c7fc82ad200d1d6e82e82751f290266067809883871cbc0e1474d8886117a3a5c6691d25011e0d48047034d1d06026804903550e9614483a48e4b03bc6e445d78b0a16ba1b5c5d7101e0daa38ec2ff07264572372c3ff0e2212a437983e3082247440d18b971c42456401346cb8f4e08bc1c446c586ee1efc52f46c386fe08bc4ec4695808e0252133c51d04cd09862a5857304c2150a33dcd031a9119de1368f568ce33d5c135825f1f0d18de285879a8c57) (q (ReplayFast.packedGroup 6 0x54c0ca81b3089a065c70189ad197a269a0d9c981130620944c34197885211342128b5d1ba203c419841959d3639547a481b71e8d054e4e38993137226bc21488988257141c2858a4e8253452c4078105068e1d1c3a981590d2216b40e481f2820301540218411000a459c06385ff19ca1c3c19285eb00c601ac20a806f040a027c11d917f06fe0c5c8a58491029a15c41a383a3079e0ed41db8ca726021a4434a885f0196097407880df1c82396c72e8e451ca6374497c84d7030e2692078c7bb23d24c343e783f71d323cec6fb8e77030e1a0206fc331025a3a0426c8e8281973ce47a88e591e8a136c38c8d10818f1c3c1028be50c12027c11d85c706fe203a031c205008601540a1806304a502ee102809f04760dfc146407386a62e1a031d17f0266270a019c27d145900364fd8a11071628ba005cc6718f618945154005840a010c02a800d0252001480e800b206a03c44e1809f04760dfc8a482528017010c0a3904d150642e40da8ff100de08140c2800b1fae033401980630f96077c06392cf214500ce0c280df1eb21a4c84a88a711121fbc0a9400b830a037c05d803315aa18f43204005801a459c0f68a6507a604048b3820504aa17fc002800b0822105400681290256010c0378055138601cc54180f3001247ea039c9c304aa17fc2f5846d1cbe40648059009238606ec039920301960b247f99211243206bc81184890b250406102810080170034102800b0203094c102819504a9002e8b3827907ba07b2002c00d040a010c450916722fe06541e983dd122e010c094800b22ce0034102917f01aa0bb414e88a1032a17fc15d806f020201540cb814724563f7c7d99019037600cc7f9818b0009065e7548fe31f6e412c0dd803314ee0012005d167001a010c102917f07ba0f4c06a82ed053a22840ca85eb0576104420a8129025611b406482070d1e1a0c21e8197001612642f9902121ae165409d81370b21065e41e883b2422491c9018fef08c23f52095c04300de015486190c51fda405c0a38a83208a42cc06485a1036a07943e687d3248e10ac09580d505da0aec14e84611fa504ae82280c922ce0d0419d8f3f040a427c09590cb04aa065c07981fc825711c434b849882530814129800d082a10440218205064a04a47f890d52186136c530917f0f760f749868473219a09e45f282548253081412a812b082a01542f5812908da0cfc3dd930d036605cc1fc84db209e435c069829e867f06542ff8325001a1054021806f040a0154198917f067e298426d8f65037640e219fce3b03763f82094c1950bfe04ac00684150822010c037820500aa41148628fed01a645fc2ef812883770f4c4e180f723f504a61ee83d31e7e1c3c092891719e6270c8fd90bf068e03dc23586912066408c86384d90a7a166c09441b388da174a0cac70f001a1054208804317ca1b24304809f0e9e198c36e85c705c60fba095c415001a076c0ca400d840a010c8b3800d060e04ac7ac80ef04a904ae00680eb01b6008c09581bb0366459c1928415082208140218055024e47a43e7833f218a40cc2d08681122a060c7e9927d019a1a5431683dd04750cfe06d81b3064a049c3dd930d060e010c102846d04aa17ac1fc84db1eca03ba006c1bb22ce0c9409584150822081402a8af1067e3d6479f8009233e11b412a85eb00190cfe02a8205008601bc19f8798801b174c4149129001a0cc481c45d387f2480c26d90d0867f1e748b341bba2ce04ac20a841102860cfc0da8387008601bc10280551cbe407480b85d308da032445085eb0e1e48a48d38af103ca40640dd87ce867f010c037820500aa1ea472f901304aa0cfc19c813101df03bc082886504751ea6021806f00aa0cf4074833b06823c940fe479d8e1e2282095d167082a05348278411208a050c7fb84db209a11b4021806f040a015412a83251d5217ac38783f9105244a409580db0f3304c44e1831704751b2636481ed840a010c0f646c997ca170420882da8d8b45243a882da8d3709d449246678b6e072c2d64285850a002231cc4c7222d18ce2ac850717f9116e22d93408c632d243e28c008bab2d2c2be8b3a88a3114422385d48ba740842d0901c8b3b0cac809459980aa010489c41638206058a2c6d149073515d6646855b0ab226422b8c6e3051a03bc0984547940a283428589fe8a87223c333453f8cc234cc11489c28903135c26c900c830312046ff81808a3f1b5436f860a896b118c9b3845c8907120c656865715c1120e32a8653158d0e5e4678ae10c96354a1b6c6550ca62aaa1a5c7470ea22cac15c86b085a71d4c3a387510a5a1b2213cc483154d098685486dd0cd5077629383968323140c0ac405f80260d2c3a3805f01ce317a02fc05f0e8e004c56c405f80262c2c02f8c390ea634e40098b0b18d2017c61c81910ca609820c8cb0b0026017c61c8753032231c489680fb03ba186451641dd8322004c63885bb17be0db429f8071843e28b202fc74700e2140c3fa84b506da004c1a5838306fe2f7c4be816900be16647cc885d09be1fdc0ed80ec80bf004c5ef836d070625f40b484b506fe00f428f92570696472402f407186da004c1a5838306fe0a740388b0b17be05a44be407192461d1c07384a1096a1bb41b88bdf12fa00f428f88cb04f2495c3cc884110960b4c42984df09ca) (ReplayFast.packedGroup 6 0x1fb436f826f06920e1c092906e8fdb1bdc38792170c160fc433284e710a22d4202ac13d00a91f5e2038dc50b0e161405a806b24851f4e32b82b08f9b043401344eb87e2049427547cb8ece10c23e2c30724691ed632780b08f67319c3138a248f63193c40347ab98ca206463547a98e1e182c90b8689880a1a223d3c9eb0ab626c22e9c37f05fe440c2e982868f3b1d3c14945db895e1a72108c3770716176c2b9816904222352277c30309dd14362868d1c8edf0ddc3b747998ed215842db44ef8ac607bc3b68b710c0600fc2778d74850719a414147978ac607bc3cac1a7230605623c2c04904751dfe1c087968ee700140aa445382321f22223cb6f088e114c7b947658c620d2224cc38309311d8616082c501a3034417a40ef8ace148c8c0405580aa03ba065c055019501be02a806e832f01540cb412980aa04a23a4c05516e9045e02a81168a7f015429f42d380aa0b4a3a0c05516d51c9e02a8d2c8e4b0154679471d80aa1e12372c055101d07a602a81e88d97015437246c380aa1b0a303c0550c0d1b2602a877289f7015427d45e380aa178a362c0550d9511a602a84688d6b015439246a580aa250234ec05522c11a6602a871c82630154098469780aa224a34ac05523f51a4e02a87a68d2301543bf468180aa36f2338c05517d5190602a91e68c7b01548ec463180aa4742316c0550f61181602a894e8beb01544e145f380aa2252147c055051d175602a911a8ba70154316459d80aa43ea05ac0550169009e02a80268b37015486f457180aa438a29ec21921cd13f610c8b6689cb188439a83c909b61ad435b891b1819138e088884880b315641e480590d6a1adc48d890e89b71ffc69344d7896a135c04940cf8ac2196c5a285b7086e033c0d084b509af006488f44998cc6024416242838f021934141869e892b0dfc143436984320bca0f6c5bd085212841e4854f03da0b5c1af884706d21e52220c8a508810aa600a808b058a1d040268d85035901ee39690f6806b00d415481f900f61fb42fa449180aa046c8ed447d84a245e20c7c18f0f3511ce117866123c111ae429832e88c30ddc45d445182e20b9a1fcc3770bed05c63708bf2818f1b8414840b18e5a4902054c0c72021016e1c180910cc60b1a02cc6530fe5015e08f838123fe3f6202ac0570152016402a88df05ea222a02bc0b10432237c0b8805711fa016402d88ff07f2240c37b805511164814869841f11f6140c88e41719dd60fe2058c05900aa19c446f40578bd60fe438991a308a223b402b8059068602c42f583f900aa237c1aa8671111623a490292d10b2e0a741bf822f11ee163447d88ff12060464323867311ea05c41e48559122511461fc835311bd11361948327200502c62f580b08857157c2d640b181621a32212c59d20e90fe648087650a5e496413f43f78c8e44321e6c0c7201d0f162af87d6876b1b7c36a86db0dc21abc30743a38cbe0f9c2b28b9887270f8429291330e861d1440b43418e16455a19fc56705490cee228869c86731b4436985250f690cc62e2820506350c5e28c8f40862b3c5c6f240318e9200c214fcb3f0baa2d02142c55f096509e65d48de484bb138463041c191ca03f418a417b824e27d43dd41738382138c0bd8172849b1bec37b8c4a8483188c51640ef8e2213f45af86d90dc203ba0fec7b3078a0f320f6c4291af9077e6248c7f0afa315a05fc0bf01923ed206dc0db133d06ee32e8cfe836f14842af82a481df3d7c84140c7818e138c26c90ae818f42c426d90ba80c72dec6248353143d001600282050086018c0a180c7036e03ba063c143040a010c02a8c0f026645fc3d380c680c708140318254818f1b144574063840a001407780630366094a031c1bb040a0014077804300aa459c19c80630632031c200877e837706ec0028605082d06ee102800501de010c0a881b780c60bfc12941b38e1e06520cbc1170531065617f834682d712946164163987e141c61741538df61a92094c267095e3682080c551185903e61bb8b6308fa284207acb8118d20d4c51240f1925625541a9897c81df010c11d85c1115d037e1e083928197100407a802680df1b74682406381760a343a88a12800f198c8854005840a09540318415040a010c02a916702020f4c1ee89c323a200143b081030e1e037c1a34005800e081402a80050202010c8b38411018e0f4c1ee891723a217fc672870f00c601ac20a806f068e1a4427c80cb0b32037e419815881b726142ae8c8a800f459c080805500c61c3c02183d323a24b34003407f85360b0a003c043040a015420a800500d6018c8b3870f0822031c08083d3138647440948235053a0f7448b83e10bfe1994672832500de08640b5816301de001c2cc8d1a800f1a643478d6b01b617ac36c8727001243f4980824d050a217c07c8387132e03ec0a98007091e25a41d584e50c62189c5348a592336293a003c25d00120e1c0cb819501be1ecc3dd80f1248e4c34003807f1bee05cc7034195a5f239020b5c1bb0e7a090465340ef80aa010c10291670822031c08083d307ba245c8e889c30e1e0c942f5806300d610541a381590d2203bc8e9825d049a06540b5844d092a20f490891e92406037c7294197964e324464a8c9917c232020b5ce9b1caa3d1c0b58f34832b37446ec8e0302d637da0a9c25d23a6))) (q (ReplayFast.packedGroup 6 0x154c3fe882502da20b2007c82520de003c0b6c0fb02d90a3e32e828f0d61000e00182398336318c30f8a24835f1d8c1bb837d1549067601280190471066e30b8625144d05ee0bd8a730c3e353a0bdc6170c4a29ea093c27705023e12036c06d06f20dcc4e940cb8d06102c3044087a4521822037c5530ab228d2036c9e306ea273a018c6830c11000e38787b300061bcc01882ff0232149c88187c9229218ac39f875305c60a941d4860d008f0d142228b68808b01b420d403180061ecc6ac80450062075c06581d7008d00c602280030a4e1ecc6ac803100de0944036833d010e105c0e483d1022e0562037c7b30006011401886830a4e049c0d7841f242e302c352806b0266041c03780b4824f000c02285270de6100404381c91956049c20891b7022e131c03b842c824f000c04381370802149c387842100d21d92043c39d008900c6293870f25d2021c05586ab178a1a9c3a2883b006211f40ce40878a4e4ba438786ab02f6149c35592e90de61c3c306860b0be604e436e85c90b8e10844f78741022e055a022c0030f66356402281270d06021c2c94127808e021e0e583c50b11011600185270f6635640938683055204dc0cd8045082e492c1e8903704a217fc04342a98f66000c6ac81270d06149c37980b500d6107c210840100da066c1f190371a6e1d020f6c9330c4a26c20d7c52700d20f8c20e419b880201b48d886e113de18c2093c0030a4e1c3c3d992e9024e09440cd80ab0d562f143538745107600c40cec6090802021a0cdc12725d2149c38786ab02f705ec3048417083e0f6c09c83c3094d05ee1288401080a180408b828f1aae04e4043823707c6014a093c70f0c16147c36e834d13de04cc35240878de6166c34a403187c6108402082a480071ecc04e80030062021c0eb80cb010e075c2c98405033a1832043c2ff0e1e06541a281d50336164c341819c8063000c3d9809d010e075c01880cb8d06164a023c0470b25021e0658251000615b43d9809d0e1e17ac38986e7064a1f3401886650d0601b42c981af03aa314c043835723e2379442591c7068e127c5a8855305ee45cc46a88d71e4622a4421853511462cf4071817a810f02ac3b482d30a5a45ec3338417083e1d3c22d800519fe2ebc9b140318f6602740018031008f20a42c440318f6602743e680cb04a2000c38787130b2602ac0e581d10f5e1aac9b18bc51afe1a9c1ab8745008e00c48f88de51096021c8e3404789fe011c08186a5230a009a065c0030196075c3d9860d013a164a065c7b30c1a000c04e91a10b25000e3d9809d0e1e000c0f6819b033a1a0c06591b9108e1c3c00181ed0f6602740cd819d0d06032c1c387cd0cca162c46a884321ca1ca419e812722961b9c34b81b501f639bc4258d71148e2fec1c886471861032e0ca8137016a01ac20d9037019507b600182ff03b31c3c9448344836b1dcc3e4419f800a106a0cec2510e1e18242e3881683370944200806d102d032e09982ff0dea106c20f83a9028a1f22001c7b3013a21743e685eb0e260c94001838723e23794425849f024e471c2bb906f0aa620941919245105a028c46a88d70f76210c29a930d167a067c27340038f66027442e87cd0e26049c8e391f11bca212c0018031010f1c4c1928d290c8e0aa400f40319d6a20f2001c7b30fda1c3c00180ad0d064bac20284a70d5600c467d8609052e2f141a386dd0d4e04cc5e18045021e022c0a4822480071ecc8f8809d10961fb442e87cd0005021692688d480071a043d987131bca1ca409391c70aa6127c2bb82510e1e1b9c6948a650006196c04380b5026e07641a3816105ee032c3328b5110f6235445485bd189d000e3d9870f024e29943898d290d02471c2a98de50aee0944192843f001212cc0da865d0706000c04282eb026e07641a380cb0d4606740cd8773058906d63948ac1003e02e400e8aab15622a2c0f68a90803f1ca42a985770dce0e441cc86351242439442684cf036a007c63c44b38e521b9c35587850cca2b0441e8b51003a48ea154cb591079032e36686db0d56032c17640878ad2021c9b58ed881970e0c32e8cfb0d4e032c3a282a8894f1a0c5f840858d0202d41478084824f1da42968538803f35c424f8b3d094e139c27481272256007a0ccc4010966066242ec50306ae1da429cc1290d0614e23c2c65d247a1e123f6c7b30c1a04a43898de5013a1c4c8e391f10fda212a42bca4d0c4a33821abc35709e61894428d165199913ce51f8509148110c665f8b5086af3a1c283850b06ad04a629684311e8202d204ec70f080e04ec28e87d71b8a099c5af84b109e6485c603928304a21f9c0e5812900d246dc20e810f0139213e8d391488d531d4435447cd8dee1f32425ca1f0c4a3102423ca2f0c4a31aa41ec9e50c4a2c623e6c6fb1a12189452b412182421f321f4c5650956166c08b83e9054920ee2e486dd0b8e045c17148298ed202b466f478585821e1416144f38dba13cc30448178f5e1b920e7c681021e0552037c1cf00dd20465aa80b11329140636e86010a01203e3b49120901b07ac0ae48078ed2196c3fbcb4503d21e623fac7490521183634184050c191fce2ad894c8fdf101c388813b0a3a099c6e28b5f0806301c30447b38f661884005417f83de24e2075c0eb02fd002e389800a8fdb127c2bb85090e1e) (q (ReplayFast.packedGroup 6 0xa7e16682cf0dba1e7214ac0290002073e0958a2a83930b342e881b58b86171409041738cc21c9a095c61b144d0276118809d05b503de313861f18dd0006014800300020f840cf8527084101de1ba89d4800300a40018155024e01dc1f283d3078e36742e0870f0de2000420a841103f62f9456b831b21821164332825105e2190c39d874f0ea20a5401f80270d2a16647df80f71596314c24e8f7b039e189c58388ad1599049e6628627008f04ac2794001800600a4000804681b31f142ce40478e1e2b5c2e080d88003000c03b83e507a6170438786f104a2009c09981f5000601dc1f283d304a200a40aa8589004e04cc2f58325081e000402390d30e1e000c2e086f100ee0f941e98027234e1a546ce8acb026600a40aa87131a3605cc20140478e1e000c2e086f100ee0f941e98251004e0c9401481550b1217ac0998001234e049c11a8047036607240da4127800601dc1f283d3004e1bc42e08325005205542c485eb0266000434a849d17ca19946ce8acb078e0c6c22c864318a6073c2c48355053e049a0e7c6e700da0e5445688d50862293203bc0290006067c210850300ed067e2e082cd0e1e001456b80d98d12182a03bc0030b8200a43d480030b820b3412882db0cc21d4420d84010dca08d40248405084200a403b8137029202d417780d880ef106c00185c105b61984166875108020944372802902aa08d42028d9d064a073c6b9807682ab1704387840715ae09440aa85f513b235e20aac19f059904f620789d880ef1c5429c40478b3a452c0998105032a33640aa4029800601dc29f80230ba6011c00186591afe01dc29f8023027a00a405e852d082e0f1c0998769148a0a8c40987130e3237948f88343242a0e1c2ac82ba827b000c02380770a7e1b243878b2b0b82000c37887190a5a07fa014c7690cb21454258813d0052118e2c28e1880ef000c32c8077008e0d2e6bf89db19fd01de0018659008e33fc3b482ed01aa44d403b86f114261c3c59585c107a6167417287670b661cf43a9884e85cb14547d04077800619640238d7f19fe1b241769135052e035455487690cb23674509870f16560f941e98793046a3694198807715ae2194203840f050a16da164c1210d850af600a83ed08c648b437882db0dba1b5c36887f48577241442191f683d707ac0aa42a38ed21964378880f19f20a8c7119115239a0af430142a3901e1bc47748b2b0d060d2c1eb8603057648020e0c10b1fb1011e0018047038219641648233045602745a185f50266041415142c98636151404e424b8bea1a4c16d41c18382000c79481c100060c9438984b3008e1444125851f0a7e040c099823105920b9432c91f1238e47d404e8315093e2d0c1e38d1b097e076c89f451f85922e5c28f85398e2637948f891c71a5247d400f8a930c9238ca172c2e5058a154c2aa861f1461147e036801d1c990b96172806f0ab2187c64e447d827a06f20e0c0030cb20704222c3e10a4e11f20e0c0470382092c164c4450592142417244458a16141c67e861f149d092e02384450005070602380030382111405984b3073a147c1258b428a3f171412a826e888b1b2432c84448a23000c0238659059e0c6c1f2809c8867147453141c18382000c25980470d921964222824b878e0c9412542a384aa0a8a125cb97132e1c4c6f291f1242a471c69491f50c92007c59e857716b2210472590e51791070600181c10a7e04cc023865908b60b6a0e0c003008e1b2432c844504960f1c1f2809d03823f12172cccf0c3e2902164ccc30c3e28fa151cd1b049f20cc1a141c18432000c2598d7318a647c44cb87130382485442c8d288497011c00186590d92111437882db1dfa1b7436b86d10b861e4c8748bf708350706250849f16721b04250849f0382269205bc61f06aa2d5a04ec45b02661a4a023c0030cb2284c1e98b2b0e1e011c2ce81050266346c4198194808f000c2e0865914261c3c59581fb169a027405b8681047a1c9c38c80030cb2284c3878b2b03f61b24127804710c908f608191d4808f000c32c8a1307ca2d34595870f0d9208d41988046816f1c6405b41fb8822001456b416383f6058a05bc0030cb21b2438786f10b8202dc393809d165607fe0998349000a07d612791a702b502de001809d1e122cac32c8a1307ca2d3438784b30d1e172c4df8235260e1f540fa833115ae10440ad8137016a02dc2f5832502be44d44458629110e144421991bd0ff21e4412580671f123dc47c582c905460b9204ec0031e12027432c8a130b821c3c2f584b30d921bc41928503082a103c56b82510bea04cc2c48001234e1c4c56583471a3605ce1c381db1bca1c4c37b91c71e2e20b2000c1ff047a05cc000445f88be1d3414b8e0c898f024c9188cd689671f642e186d10dae1b741ee8ddd0de212cc21080050f8a2fda259c7d91bba367432c845b0a3a1f642e285c31b3a0f74099814b004e129e6b780490776117a161ce6d058511f691682db0dba17140cb445b8dbe116a231c2cf06360fb4349445b8da229141a443a3a45a0f9c1d182db0b8a045a222d1fd066238820f9c0ad016607ca15dc6590e721cf4221839d100a118c15d9362885b26fc01f8420883b15644c5440b8c9210a474243c3800a10721bccab506ea2f5a162c5530aaa321a154c37b01fa26da0b6c49f0aee) (ReplayFast.packedGroup 6 0x42d485b8625072a112c3238a388497004c00fc01f108d05d61bf888904a6089c160401f803e000438980f50c4a288a00fc7a906ae0004799801f00021c4c37380f101ea018c07c8577064618d446a85cf0c8e210c59e8a46802716cc00e801302ea14fc0e0c22f0e9a04141734175803a000400985b30472147420381c102ea02d20e0c6f5076a15c4113828683371b341da417b8f3a27e2046c5c7174100c67438850803f27ac3128f0a803b00c48bd803102f607040cd808d194a007c3c2801c838319642b3925307c20af436e81c10d25066e018917b02f600c432c819b0e9a39c4338822b0496008c32047858e9a208a209c4130ae635ea3a6c6df06020c0c39bc5f51685066e06e808d18a6000400f8acb0dce066c5a782a7081621fa046c17b0062377404687d90dbe171411ac823046900c600f80310ed205ec40286590e4f276c6bf42b18e260ac2344ceef133518063448976806300c40bd925307c21b7400084751c7105ee000801f0e2605ea2f9c72b19d6142c6a144c799ce142c6a042c58c1224aa0cdcb8306a22c6a0bdc19b01e902de493837d139d00c60d7801f000202dc01889971a76007c0bd4031858a00c46ee417b800218040bd861f170505ee3738a2723f2282c43689d0816f007c0bd8e6f0f4d00c602484c6803b314c00086e70be6007401880b71412282c4fc87a513a102de000861f06aa2bf2018c001016e283a00fc031003e16cc38ac11f0702015c2ffc28d07c60f4431e401f806245ec00f8d9d0bfd007e38c803122f6007a2ffcacb0bfd0b4673485531e19007e2ff82d100621cc439a85b30e2a1bdc000871301ea018c30086250e4e007c50247158dea000420383b510450b46168855310ad17fe018917b0bfd1b061c087230516046c31e4491870212422ffc0310b660e042ff8ee916560f4c32045ff80021ea42ff44918c7a124414640b996c60dd454c401d803a02e454445ff8bfe180669d83530f3a28745148a2312ce27522ffcc5300021b9c38a874d0f0a1c9c3e6821506ea0d8436082f70e323ffa0bac70d080e05d22f9c35106a617cc4f441ed83da268c2ac899283db156c2ae8c8e819725542ad8b78814b17fc5cf855712b100c605285490b66032c784860103da148401841ed993618940f685570aaa24b20f6cc9b0c4a07b42ae8a348c03196c39b40cb814a00043008d9d01950ac619286250561180605280010e2603c407a855b0c4a2872158c2b1190a15744cc42b18ab615644c440cb88620d4c19240a580021c4c0788d3b014a18241be9088814b1b9c3d98f091b3a3ba41e387190b662cac00087130196018c39482b111aa03c479982190faa19942c5860104fa0292158c843072a2cf455f40a58e521b9c8fc80a506a641641588b768fab16cc3d98b2b1dd20f4c1f2822b0cb21a9c3a38690866f0cdc55647cd8f9a2a7c3238aa08f9b192c32a8bc0866f2f3c19b8c348f77205475c8c648f531ea44234031823200c23d4c0010f5247e23d9c7a7108d1ea631280ae8f4f1e9c3ce87848f4f000438986e701ea18948fc87a705fa28a410a89d48f4f189400089fa8f3b0d4c508479185160c041da840102411e1600089f90c4a2db2053c019012500c63b483c51dce157c333923f11e2029c5e586d30dba00c23bdc0fd06f60d8415491311d5d1dce32d85650e6f0f6c39b846724fa32ac20d443188622e342ae89588863156c2ac8956864b10c42ad8324889f1c342274765983e15744bb476393d61e9c666460b8c163c2c520474d80022a7c31289d08e831ca43958a811a451c9e0008ba10c4a27fa38ac0011782189450546e586fe11ca148c21905210b0e16182c0895b12b42ce436f85fa0a240b4836e8d8730942ae897a8d471c4c4614697822e44b2347c55d0aa22e421aec35d05191a261be8ab48d031c4c07a462995720dd45ee45998ab615644c740cb965608ac77480510b821bc4386859901960e6c81b86e3096204c230bc6bb097d182e2ad8553126518261be89d48c0347e42c542ad915a0ab424f80fd15ed17fe2ad895c8be72c744e789f713c6259c4f644ef8dea208c1c081110db613ba2f5c3511631171e2a68bb48b67000471c45998dea0ed4204863c888b1964222453987c20a4228fc03f035914561eb8ba481e703cc1a34511809201340d644f3925628440b48a2089671fcc4a4855716610a8e5a982a288bf1b7c0de42c58fb20f742e1845e85230b3416786dd0b8617143a7811705210aee22c81050d25073e2838c46833f31d43248c2481ef0b1464e8559199d00a60148cd30aaa322a014c553194100060148001000703dc0e7400180061704387819f05fe00040148459045608cc15d873b0e861d3c3a88865051a1a441de89d90b660bc60a785ac8577067c00185c108b208cc115870f00020b6c296824b03f60414529419f833e189c0148b1f06aa067a0ffc8190ef6162a0cfc029039e0bc400181ff0bbe00a40cf9175000107fe17880010a5a000c50983d300a218c42e0870f00521bc415d87270e3207fa15dca1300a2170415d8234827b2d943a787431cfa16dc09e85b2886328c42ae892e864b156449642f1800600a45b2873b0b8239f438786f10af20f4c34a82bb0bea04cc8d38d1b1066100a15dc2510f510a560a18b68800300a400080f705290a8e4f8861b13e5))))) (q (q (q (ReplayFast.packedGroup 6 0xe2231bc0fb02220d445888835162518d660c87ff18550cfe86d833e8c5b349c79083c710ee21543e1862c867f044c37e80030e3622d442a8527067e0f1c524862d99523ca4314cc1f18b6310448c8c4e859308bc164462185f2188208fca6d0c9a29f202bc057023d124631e828687b3288c50e89d514220dd42a3405b8bca016a02bc05707b212421fcc92b14220fe450e43ed8e561b9c4958a2307da2752085c11d02161a4a08fc77f023e015c028875685d71974175818d0581189e76d8ef1043a2a3216ccb13161e0b6458846259912155466840d781ae2c6a310c2fd1609187e30087bb0bee25da30dc54718390dbe626836f17a911ce32384728c1b19245cd45fd85ee0a1a2f7c72b08620e542ecc64b0c922a6a239d1370b7a292410c83c708e517461c089628b9f0ebc09345c9821214fa2e3c7c70e8e1e2c097879e8b671a3c4ab80b112b50fb632588e2836b19ac0da8b8e859319849168229059e0fb416445118dd21442090c6e1024113be8a584ee82ff148c0bf45018da2140202cc50b00b1020632280808b3f12ac31643178b0e0c5a2ccc3b70c711456017869a8957170c28a43d589560f522bcc5530f4515c6397893089f7142c58444698e1a13ea11dc469047511263948448874f15741d345478aa618da2a0c6f50d31144632385ee89ff1cac2fe41d783ae2a1227bc54f0a81133617f91fc8103187c04044918c821b02239c4990bb21d72225c11f17390fde19b8330876b25541be8a98875f2abc1be8970866f16f419b43a396c60ddc4aa437b97f22f421b9cc5d186a20d46224337893e493c1fb4331955a0df44b742b1956e0df44bc42a9854e136c5fd42a7979a0ddc4b640b78dce0e4440480b6839f073c61b41c989fa40120b5c95f0aa22ed2090c3010242167c31e412b8aa62eca093cc2b0bee25c208dc16b1855043605787aa80ef0f8c1e881210b3648fa009c2a50ea60a2a005c4ab0241000e005800306e20004389810d0026000c31480030c4e01da086c4731eb901de03b8a1081af0dcc5ec40978226159c27f401d97ae0ddc4bb40038016000c06b80971e52007204bc0d7012e0f8473e82a90456166c23a40d781ae16ca037c06f1482155451840d78002025c15481750006208c0934097854e189c09540038b66000c03fc3e11a0e1f1c0e4810d09561672001c013000201fc00183810ac607bc08881a70eda046c2968d9d01ae434c04b81cd075d01fe009807f00050ab608c88f082370f94288811b0ba10a8e252857d126106ee28784f680ff16cc00980010dce002c8698d9d1586035c153862703760c941b0871900fd035e154817501ad049e2d9800100160aa40ba812701af035c22741758dea0a8a093c0130b66002c09382a70c4e36748698ac302ea1b9c03f81bb06c101fe50e884505521bd4000871300c6127c59e83c7142639f43a8822b1ffe01fc34840d784a608ac06b8330855308cc2bc42a780260004039c0731455002e00087130016188407a400b8026002a151c3b5080218f2125c2f721e906ee396872b14b502de19b8c3a803b004c15886270376007412582a70546134c05b42a7803a004c15182b1003a2c74322872b0376092c1d18b290dce0e64266862709a627b44f38927054e273a125c83d003b0ac4313861b00022d6c00e81bb123a1d3c6ce82b10c4e00047b68d390c4e000438c835113fa280450587b9140506ee0dd82b10c4e27920ddc1bb06f60ac4313800106a224a20ddc0130006092c6ce81ba8497004c00181bb02ea0ac4313861b00020d4412587130dce28144fe8a0b1252151c4ff848f0e5618fc15682a90ada127428e8e8e8377000415886270c4206ea1d1c65f074510d62a88c8082eb004c4cb843502ea36743108762854f2c740008ae908520a9a21ac1750c3610d42a9855b136510d66678557133510763448eef08390d5e1ab89490ab2251a1abc55b0aba2c92191c323133a15644c643238ab6157464440db8b32036a163c0fd1ae10af6285850716750ab63738399099e0ab407e877b078e35c410c8e7d17590ac600080130d450a3e5de855712bd092e322890883770d44503417582ea267c2ab8cd282eb154c2ad89b481d308a4066c253089d00de0af80e902b9007600980010e26230c3108d128027007400980370b6502261f08efc8027007400985b306fe0224113822d0b361a441e8847481131bcc0008791050d020e1f1804d0549007e2cd852705c6149c4d581168027004c2d980370039004e00e85b30026007c11682270dea0004411849100ff10041da401f8dea00741c18001050e0c041da8baf0802022c31e4013803a197400980ab015a0a3c3a2801f011210d200fc013015a007417586ab0d1a00046b6865d0b661b940ba8083003e1c34203863b0c1e0fbc2e4841b019a01fa00fc013003a0bac0dd85b30dca007a041c22d01060b1a11cc41f084210041f74013803a16cc00980378dca08e2009c01d002616cc372837f0dea00dc00092eb0c1a180c12985c91c4e007a01bc001003a00dc3728e38806f000400e801304721974341860d0f5e094c01b81e08027000400e80131c72070629f837f038104a662585071875004e00080131e661d04125852d100e04a43d4839b18fa211c40382b1003a19746bf86650b16235400087130dce1c6407880f501f2) (q (ReplayFast.packedGroup 6 0xaaa07cc6fd186e03e461d88d9235a2062070c51900be1bd43cc8769168a180c876839b0b0a1b3c00490371956365407042ab8dce1c6c45a833705550a0e62a828318b10cde45a84a1066d0d4600180af016e38e408482a90dfa0d4c0018713143a0dbc1a880f486df142c51143518c8e1cac38d83f911690cde4b981c317a50aa62b28b348213042411781ac82131c4c180913d0dfa0d4c07a90051446287410c850b226d03e61fb8c3081af14642b08799168a07c426b8436816f02bc05b8e390552035c16e810915861cac07c80af016e38e406b81af05bb14640f7856302220e043b681a7007e460c0ab42a9815e02dc06b8e3909de0b741568e6b0e561c4c37383530552288469d80f113aa286c214840b074e239c51342a981ae3c6c37382dd016e02bc71c82ad09de39ac39583610a66000c1a9871305510b7605b8e3901ae13bc0d742d98c922042084c2ad1cd5035e71c86e501ad03e637383ab06a634ec276817b09e6178206bce3901f2035c05b872b00061c4c3738e61021239ac1b083530a660aa607a8a1d11ba286a084d17b055103e607c8e390222042405b8e3922f6000c154c6fd0e2634ec1a9807301ea40148e7821905b9035e06b80b7015e14341e3913d055a000c1f082a8859315742a7897285530d4443f85eb128a157426840d7816e02bc89e82ad066d02de16c80d706de0b2478d82a91dc606bc395850b016d0dbe1648f1b05523b8c05780d7035e0de44ba8ab30e561b9c1d584ed06dd0de678d85030e56000c373835107560d9426f849706f2046459a87df0ea617fa1bccf1b128a2c3c546807906f20f1c1f084d116310de628187df01f62c540c984290b4211520e4c0030e561bf40e442c986f238e415480af00be035c39586fd00061b9c77182c906a61b9406286470b7a1344873836104320a1c17b853b096e2872164c50300061c4c08c82c90fbe0f1c26880f486f30aa407cc71301f203c219bc3511a410aa606b82a90a160b661a98a22855302bc89e84c481af1cac37e800301ae3c6c1548ee3035e1e6a154c0d71e3602bc39586fd000644f40e4c35307b103a63cd82a91905035e0e48e390592035c77186fd00061b9c38d83371169035e0e485c9015e44f439586fd00061c4c38d88b501ae399407482a98dce0e542a38559183903a63248cda81af1bf4001871b11660724057872b0dce0aa431082d909420ccc2df80e901ad0b666fd8b14855344f473241c98e561bf40018e3905521eec0e48c5b183e15541bc879a83931bf400181c91dc606bc1f341c98dfa0722154c6fd00060fac77183e707d602bc71c8003003a1bf438d88b5226e0864154851305b10fae71c86fd0d020726001871b116a21dc0e4405380d2014a1f3c72b0dce1c6c3cd88b508e6392219fc1ef02220e040d381cd067d0c060f784e285b30dfc37381190bfa11420d6c65f07020a1c36f830306020adc1eb83eb004d01de2af8523023207bc1c081ad034e01dc01f918e857b04641ea812110450a6632f852d1b3a0f745a3910b077649f420c4139857a2cbc2848b30815f1cac37e80030e261b9c16c8299015e04e471c807f06a628ac03180f1143a19142ad85070e361e6c45a83370c1109262a6897282730a640578e39038219642968cff26c60a5c89a8139049102be25e83e71862310416c85070dfa000c38d80af116913161a98a1c824f191c39582ab093e0dec09344bd86a60f9c71c82d90dfa000c389859f0ba213f42de86470e561b9c43b85cf0b022d9c0d784c5097a0e522e8c35307ce28722cfc7130dce0dfc08d8a1d055613f645a871b0a0e018a155c5bd0e5621dc4548b6705ee0aaa057c80b12ee313c057801d0f7e2f5a262c84304321bf4373849f1ae21e84454855b05ee174414344ad877610621fbcc37050630ea08dd0dd02350f9e71c82990dfa000c38986e70a46157c08c82e3054a127437083c7051a0dfc3dd879d05fa0f9c07a43ed8e5616f42c08f1506650f9e39585bd123d0cde421837f045e2004143828b078e0c0c18080fb022a009c26283d712de2fec5aa8c16836b0f9c0da83d5095a2eea14cc2d91c721bf41a983370026058c001871b116a1b941f640138232149c1f0829915a612b40094337800613f40b18e6f0e26018c001871b116622d439586e7066e1eec1ca837107ee180219bc72b0e261b9c1bf80f5066e287227ec1190a4e077427e88b521b61c6a27ec87710aa18a43e18b67078e086400944738e560e545aa8e5088a316f4395887711521f0c24e89bc85b30b640f785631c7204441c081a7039a14b40ac443b895616742cf433f8222158c0f78381034e06b4296810902ae00fc5a385b503a3074490440ef8e8e03ba03bc1b700ee089c22842d986a6288c1a9833f02c61cac37e80030e261c6c45a887710860b6431b843b143a151c3258f5d0212275221dc72b0dfa1c4c21d85470c8e03d221dce6918620e0427e828a85b31bf419f816300061c6c45a884306a61cac3898a1d05b211cc031883501f610ea239c73300060f6221dc1091eb90b6637e833f02c6000c38d88b5112221dc16c868116ce11cc10c900501b90b6637e833f02c6000c38d88b505b218d462042d9867e0d4c50e873506e21bf40b180030e3622d442188b306a21cac3738681066e0b62084c22f021210ec36f83010bea) (ReplayFast.packedGroup 6 0x3e4c7c18f7f017e061c01a41a19b02176c01341918c8e191453741818afa01ea0bdc5c110ca1cec16d416b8b12435a095c1c703ed049e093826504d63e5a093cf8f04f641aa090c12106560c9c8074121907241c207cc3770545013e02780510515038607080f8821b40942d7410985122b3a080c55b0a9a26b207ccd011a8e15f420640e199ea109c20640d78e6a0b6421a8980817302e461840c78abe20843b48ee7082e199c5e540b98a0e3102052c2c9183615444b64095820225ba049c87711221f0c8238e9e811b0f6c2e3407f90d21a9434a40778df21bdc26340738df614243cd401980322e14039801900fe024c0654073814a38e403980770cbe024c00c80950e561b9c6ce83dd168e442c211808d076a2a8c1b284c91e7902361bf80f9011e041436240738032025404680931c7201fc03b80030dce01cc37283b50bde227469d86690d3e2a6417089fa8127024c05280771c7217241c082dd03de04442b181a7168e0c5c0c08200812b029403b8093012a196428c834b0e1a3ba459581fb1f4102560528e3900ee45ec1bf822f021241241458287022a0252049c07f00ee029400c8e390172024c2188299021210c205cc07f0e56006400180931e6602e41da817b024102e671c86e500ed02561758095175d024e71c8077014a158c19f407f80ee029403f8e38811b19143064077814a38e4049808d003201dc065851902220e043cb408d803202940498e3900ee032c00c80a5012638e403b808d1c720e0405280031e66038203bc5490e621cd400186e70a46046415283c700ee05ac3e1853303ba16ca03bc2ad14f201da049c0191702029405c8e39018e1cac00c80030c8e16f408684d121ce0f1c10c900501ae049c049812b03220bdc0d086f71a75068637387ad0f35064614382f30ea21d1c08a910b034218ba095ca9d174e0a845d14127a1ce086426886e70c8e1cac1c885bd06fe0a1c17b8b7903ce12dc38b833281af000c08686e70c8e1cac1b2848b018e006406b410d817238e4052801906e20e8c28c81ef0ac604443ca40b98e2603d40868e391e66031c39580190006191c05c81218f362de42838b7a81733ccc052801900061b9c1b880b916f22dec09385071a4d043600c8b810032043471c8f33018e029439580030dce04841b2848b01ad04861b883a301c307bc2b18111200a069c10c81cd032244da05cc3010171035e5bb88dd16f1031e05280031c72046491f86e1051a0dc438980c701e9029600c871301c206ac09080d7014a0b4441183030875035e06b8f5c8243038400c81c9024202dc0da412183560064090812b035904860e481ab01c2006400182a902323ccc1ea82bd051e44dc0908368839306ac07080190e260b447868557195225520d5c0e1003238e40d580d7036a038471c81ab021200640e480031532192c5d48b8a82130dfc08441ab80321cac00186e703561f3405c83610a661a045b38019153208744fd41ad80322de20d5c01916fe00640708e39035a000c0d58b7906fe142c5c081e78e56191c873879b04321adc14580fb136d06ae1d1837f012204442b48849104606ac0f38870835b38e405b80e082f7192c54c40e1803205ec00c81ad036a000c00c81f101c217645d48d3a81c3006407081ad03e238e4395837f045e200414583c701f608545cf83b11725085640083c70032000c3958b7716f2192427d41f181c2006471c81c98746172405c41b596fe142c5bc41ad81c2004c71c40e1803203840bdcf311e09038600c800302f600640018e3901c20e8c38981ad0369031e08c90e709a208641e3886305e61d4c06341b58e561b9c086836509922ddc5c08a9916c623245be41ad86fe218c29e80f482f72dfc5bb8b8100b22de2070c01900062ddc0708b80821b191c3248b9481c32dfc02c8b79227a2dec79985090c59035e08c81b4819f18942ac8553193d02de08c81dc815f160435e84c2803300646bb40a78a0e136a049c65b01ad006605b80af0e261b9c71c82a901c200641a98a1d13aa03c43ce855b05fa08541c58d3a8033006471c80b7015e15a40888381012614640f781a70bae2d1c22183171055024e07080b71c7200640d68093219205ea049c22b04661d3411a401981c202bc05b8e3905521cac37e82830392029c1a98a1d0032319c30f88d5021900662b08519014e06bc3dd8003019e1d443a385b70b5a07c42c28437096a024c00c8442819f09242de872b0dce439c3cd8219066e092c14340a78ac2146437a865b0f321da45a280cf073607c43aa8585086e029c90042839c7202bc0888381039214643cb41c99c7202dc07087bb02f702bc15481c881c302bc05b8e3900be0384084c22f01f2045408286c507ae124207cc22f0cc60b9c07c86df1df503e611782e70bc61b7c51940e1800602bc05b8e390212198c02f82a90dce0d4407080f902f6319c4bb8c6b0c8a156c33488c117ad05ee0018e39015e02dc154805f0cc60d4408480e101f205ec124c55b049105ee71c80b7015e017c00181090cc60d4407086fd055203e40bd85bd0e561b9c155833705060cd4245836e82f70d4c17e817a86df16f42b0866300be1cac5b387c304320f1c143845d0dc20bdc36a842319561c842b68d90850716f4395828317a60bf419a4337894212dc62a8bd312e60ddc28842ab8c8e))) (q (ReplayFast.packedGroup 6 0x5b20ccc40703310c5618a91c68647193c4b042e18d963022101c5c108b5079e1bb857082a7191c0a9419fa42a309a0bbc3050e49055617087d2821f129427b40818cd20cea014c0290982014a03bc76717cd014e0148d4d003200a419187131a521cac59583b100a61c3c0018e7d00ee0f1c06e82ea80ef2cac0f7813c80a700a473e802916562b0c1918d730032000c1e38e6b23e20554067826e805300a403b805300de0b32029c3e10053014c014801906461bc40678711027604741664053805201dc00c8efd010219841c1838900a6114436887c50d2502061918713000600a477e819f23e234a46f280dd14322ea445a8559112205dc6124029805201dc0f383830cc2006419183d307ca0cfc2288203019d00a600c807703ce0cfc1f283d3070619841e383230006043c01484510102080e3188e20821f006403b81e7067e000c191810f078e080c040433f9f8a412436885f5066f09543e242eb8e2647c427d91c683cf079c19182eb18a6037438b850306463c6400c8003019e1b9c101833685d70c8c06e8c531e320f1c001820306ad079e1918f19078e00648248c5301ba079c56582eb1f8a1b7c8fe816285d7000c5d480e904de3da20f3d17b00ed03a6074871a82ef2f3455583a51841043e1c186610ac60bac22883890da21b7c36e838300a61a4c081813302ee079a029c08b021e014a175c52d03de0f9409d90c1244e1a4c208823c853f144c14f410b9b6a042a03bc53900ed065e51383551635042e19f879a81b712a4289819681af467458f40778646035c0cf80771cd6000c0678db504f1035e1918077000612f4085407780ee0c8c735801900061b9c6da8c5301ae067c1ca82790a061c5c0ff40d780be1bc48248baf069a036c17580d683ff235444081fe833f067c3278645184509be373826f116a1c6c3598f74869b41248fe426f90861252085c0cf0215079e1ce834c81b70954388811d241e09ba06bd341071101de1918d7300321b9c06b899701b62b0c22f850300ee079c1b28391094643940b18323000607fa22fc0030646035c06d8ac3132e35cc13c40db81ae265c00c832300063f1477e9049078e036c5cb80cf1ae61c6c45a884308be125c3cd445f957e2a4c59e88e512e1036e36f91fc81af0c8c06b80cf01ae000c19180191ae6117c56187170a5a1b9c62980db066f0d941c884a321ca07fe3898de51a520cdc1c381ff0b160d546c14337a36a1f8c11f856d08f231b463740d788be2b0c1918d730006314c19b80d688bf1964393843a84f31c4c13c410b9cd6020207bc3551519033e8f8850723e9020638991f123ea379445e8b3c80df1b740858fd8805300a40678ca500de020407b411d8dba1b5c22f40158ace005408e91c086af1b9c5d483990f36133c35b84bf1b9a2cda192c32506aa0d5a256c4a90a261c4409d90d8876312b41aa83b0898319845b244ad895a2a5432b8b2c897b0f1c77e44b78a4e065a256c64f0ca22a3a24bc6bb097e33aa24ac617072911464538760883b094475292231a6d0c8e228801883db218c3a98b3481b710740f6832501b602041914473949a08745684405880a28b222ec23307ad064637d8936823f064408f4455a4fa278443344518f920aee2a282ba887b067488b843c8887014478e44418e8e0a3221ec6f50cfd10ee32c8cfe886b1d4435644318862187465d807915d910c6659807915cd109e49d8a3d00f2277a202c40518f510666568d250852354a209c105022a009a161c2f5058510366138c770852315a205ca7f0c46358a202c2e115750fe61e3847487ef090463d43eb942e30443118c0487cf0f9c4d6854f13210f9e2ae8551192d095e12b8c0f225d0f66117849487770eec20b43d784560f5a1d8c3b113ba195c51d43d78d261cda1eace2f08790f0e30e89c086df0dbc563864f15d90ed622085a68763194432789d6875f25f41bb8bde874f27242ab8d44874733dc41a8d1e86fb331c665832f19a90dee0f885bb18e10a7e1f0829e86f31ba433a42d98d720b62155c2ab1aa50b66396872f0d76348c5f182d917d90dbe32b86511975035e373879b0e360c8c4c288b5116e035a1b4c3b917610d463dd879a85af1c6c45a884310ee44dc41b8d0b195e0b5c67143338dce0e643cd84cf0d6e1be419942f185e235d21a5c3310a0e0eba19fcba917fd0cde37c86f718e50cd62dd85fa866739bc2608c32860312b422e40e981d222d2173c61b182d0b8e32983aa8497092c55d42dd8dd2231216cc3c91b5616c216ac5591da90b4607c8c5683ef07dc87042c9a12e12ec7f441f797f607dc00e41ab83562bb43268ae085830064032422384461e2215ec52d0ea61d1c47542ab980a0a2457042a99fea0cac81e410999d204245f742a785aa09a20dac7291f4d06b60da81ac85470ee420c42a197f6141c1bd428f8c9a194c65d428b92160b02124c64d0ca63092080c101199615444d04095849202520b8c523023205c2141c01918e109ee29482e30e8a44ca125c37d12f908d632a864d157108566b08d3f0aee34320fbc4e5054d05c60b8828c83e31ba470e41e78e5217ca0e4c0b5080a107a0e3c40107720f0c30741a18a0206820dac4131a5615bc68741ad882635020d5c6510caa35520d3cd030cf632c42b78d16817f421413290a4806b3df47cd8fa51eee) (q (ReplayFast.packedGroup 6 0x1c4c00380010b9608dc0018f21238e47d41e386fb0a122924694400780b6001c1bf871f044e440c02682ff0dea000408285d300b2021c00fc5610a5a0f3c00f8182810f0004003910306fe1c7c11380590ba604148a5805b009a0bfc37a852d018a007e38786a50802071c00f921681071c3c0e3405b800e440c08c837f0e3e089c10c80fb00020dcc02cc105009a0bfc37a859708ae1ad434e801f800a068a003c08d000e1f5c00387ef0119001e00f80070e2645ec04781a8803f1c4c0468de523ea00048e385090aee226c4428665070e016400f91f080b3000437d871b11662134387849f24aa06441f88125010d007e293816a800f01648fa86fb011a0004389852d00b6198c2b08007003e033c8f8871b093e22d443b8d29012636e43e1401f87b6007c210825100e9016e02c852d23ea023400087130b96067c04091f10abe1f2c02d8003070606da02dc83b0e1e08fc041823b0c6209441a4834510c2485a02cc00123ea1bec38991c70a121c6c459884d116a210c04680590116054c8f882c700b6370441a408b8aca149c8ad883b093a0fa41288b6909d6485a02cc00123ea1bec38991c70a121c6c45a8877011a0164056808b0005023608f808d01da1974182915f1afd03b60cb86f90b76172c08f808d0a320bac000871301da44f40c691f1033e16c443b81fe81db000c3428305106603b2046c11f011a45ec0cb85bb023e02340d4c7690cba00042968c530fee06a20e8c1e9168906a6389819f0006029432982191b6a07c2046d1f5023e02340f78563070614b41248091035233240e882728493047c296838300021c4c0cf808123e206de0898796811b47d45cb811f000206dc3318561011a033c8f8849f0125060e1dd80e4811b198c29683db030602344508450836f14b48fa80010e26067c0018249010208648f8855f0106007c1028de50e52060c1e3819706c62c1c361912283071f1c0db8295084101d603a82950549047e0008713023e0a8489e91c700b247c433180910a16379450c8579093a02440c1829d0a3a469483c84110ee90636331805f093211440c68e208543047c16b82a0860b1f048da830504a90b5e38991c70d0a47c428582c30002147407681db1bca1bdc437856d10661f8a150c0010b960164001851305d509e600187b71812121428984ad1806072c8da800510cd047e0008713238e47d42848b970e3622cc8728d291bca31e43398196811734a489387c2802b022c00a40c58432046407d80c50eee0a8473590e6818b2e5c3c182d7226e1cc41aa8c3481271c4c6f287290e3647c426d819f116a1ba42e5811f1a5216f4049913711522c1c18580c504f1023e2de8d28800f023c1ef8006872722841a44373849a058c38d9137116a210c1b94355919635c461e42eb827608fc23f86310afd0b1e161804700021c4c8fa91c723e21bec38d88b5108635c41638de5175215dc58383111e962c72161c60b06aa12ca08fc11f06aa19f20fbc3871a6d02b6389821900020bac02c914b0ed6265c056864302c6172c0fb84d4815b0dfc8a582ff0dea15ac3aa81d914ca0b0c05691b9087e00221bbd2251d490166389819f238e01648f842eb82a6046488141538e26086400091f5238e054c69440938cd2024a173c0b30d1907ae09b81ea85b30e7420140e982c603a2163ce6f0c9a2c7c4bd8c47058e30da137cc2d0a9630ba09cc3610d7e07c2023c04706aa04e211fc0251bc1043e0b488be818f099441840c592a2156c59940618dd2195411090f080530f6c29080c6800700a40308c1f000600a4030801c800700a4030810f018a000c3b2868118d600045d4845301710316324806100523192001c10f00060184014871308a603d2001c02900c21d940878c6b0e521bdc00c800318ca1924062879b06e21c7a062c49b0189043e0148061014f3ad458c406180c20dc400c871f1b6a018204dc57d021d020637d80a680c3006404084531cd6020400c806108a61f2407d80010136046e60c8c290bf2305a04dc08100320184229871f06fe000401487e70936451c6e2840718a632d456082e68103018490a401b80362862030c0811dc6020400c800102361c7c3e4845306fe026c03081630ca609bc5d4847309a901863e480fb0e3e0dfc2298653000200a437387e708ae45f411f893d228e0b641ca8361110221146e287bd07e2101c24e806106ae098c564411b82360204329801900021c4c39482eb06ee393c03991f486ef2c5c0398b1285d71b9c3298729072a220400c80011752140c09d82eb095230243db83f10ada17a41c391b5047e0184479819685d71ca40408653003200048f883c905d50206052801901020ddc229811a86ef020400c86530002046c24d8c3b025209ba08dc7131bc9020600c808108a639ac00c808109361ca432986e706c2211429980010f9203ec38f837f02360ddc1ab8389955a454461a43779452237450e43578792130a040c0a506ae157c37b87290ca6006400087130dce2ea41ca83610722140c44e853308ee34a42de84d121ce0fb404083c70616031c58f43578032194c73580010e521b9c1b085330e2647c446e8d2885c30b84286433f8b7614cc29b8db1106d09be1e4826e867712940f3421b8a5a07220c7d065209e3d8c7ed818f043505d617f817486730ce41c9416d8e02) (ReplayFast.packedGroup 6 0xd143af809f127a01247e68feb212242748178367031625aa030c5cb00b20864177800719ca10140d5824b1e1e0dec0ff8201074d0166177800719ca10142e581ab0496005417f86f50dd21c7c3e487510e7e1d4c69780fb00b201848dc914722e204640828545056a023c2a0839106c2009c2cc83c1034e214c4228465214200a41d18c77085201aa030c70f002a339400382ff068a0d1c49e875f17be16240d3908f21360d9c8164059802a1f240038ce500b246e48b8811905de172c202914720a2085412582b500c20e1c453826315de2bac572815280b3339400380150f920bbc2028bdf00b224f4030c8731459016684e909106ce40bc40d80b30d16015e2a190ac805326841be8bee802b001c6728b21002a3394003802922f631ec1208ce5000e0054014917b18f619346f2872900ae016461c8061033e15641e480af01020c3c1888c710b061f5c43e883f099e127c1ab40618a5a198c0488437199101668bd8c7b03de32a489e8097033e20fc0b08c571a5215f41fa405799ca001c00a917b035100b607780588053005467280070dd236644be80290a5a00b432e8807033e315c1f386530162211409b8c3901fa0f24910402d99ca00b4026c00707ed00b600a852d0052001c672897d1b323794394802d1872156c057819f0ac2198c0268c7b0ed207448bb404d8ab603f43948ce5000e1934038804c805b00a40038ce51bca00540168c7b0ed2197408f402d802a157c296800719ca25f46cc87290dd21934016819f0aba015c02691412249015e672800700e100b62af852d07b61a148ad80e518ae20fc24e84230aa20602014c00719ca25f400a85cb046e461c55d80610a5a00a4403842d033e01e4516827d04da0a047dd8fb91ede4d8c14b81b880532aec32a897d1b32379439480570caa3794394855f005200b42ae819e80c3001c6728c7b048206da02bcc3901fa156c02b401599ca00540038b20802b339410f8007047e001c6728df31bca1ca48e3823b043e20fc3808061044218645ef8c7105f600541598c39093e141416a819f0eea0f1c45685cd06bd00561c18911002a1b8420e859a80c333946f2883f0e02001c6f987290476087c374918715761954110827d17be0bec69485bd18c20a243f880610a6614ec159811302dd08ee10f8ce5000e08ec11fc2210c321fbc638423b99ca3794394800712fa1ba441f8d290c8e0b445ef42358fde272a10fcce5000e2c8467291c7000e37cc6948a2d043e458c87340f99a5e1ba449d8a17150e295453f8a5d0c8e03e2110cce5000e28b2100c2010aae273406389c0840335240638d3e83ff299c2ab893a83cf30040f38d1e838f30540f38d3483872fd44a141b799ca001c0d4c5cb046e461c177840520c102be32980ae83231414526418f85fe0e4a057c3c9015d06367808b1a818f193431186ff0cde0cfc44f869f04e2031a0c1c45701ce1d1c3bc417f85fe0d0408c844082d715cc52b41539a5e1ba42e58397072a235444b8d6523d613fa084c10919de33b43a58ce882730c1c91b41378ed2047e1e281e91dcd0406374864d01d903de8b78100815f1ba48918361062614cc42280ae810b021463c40ed8e0a19bc2bb81b4815b0abc08483c9197231845f440958aee304a043c137101901ae6498ca313222fa464b856f0675016e6498ca317d226441978c96805b088401691410099015e110804d8dd204e2016c65514e9001e02680070b96015c3f384570ef20e74249800700ae01343f383872296021c035802d0caa24fc5598abd154a1dbc558402da29639bc22b85cb0ef224f438987e722fa0e741b8813b0002016c04a87c9005a49e413140959752135410e8abc80d701ac32a89d480d7021c8a5860b058a115c3f3813b0002016c3e491b922fa24f48b8826313a9016e2e58219015a027a02bc007009a021c000805718a601ac6b9809500b6031432a81f10b7603b2035c057009a14640f785d710ce01ac18b80b481db1f5c0cb4057800e013404391f10e26471c2a9850b0002016c062865500ad031607b89d4816f3b4413740ad89aa140c23f408d81ba2ea2043c685227a00041708278809b0234126914b000e000402680870e6219545568aaf157a24fc24f850715622a9438d857d221d021e046804d049a452c00380010dd2021c094834b0e52024c04a836509160e242838aaf22a23112049ca1d0a0e287a043c00700021c6c45a8093012a021a049ca1d058a24ac51787290bed023e20e807e810f021c374821d154a070c49f404d811a02dc026408d8002001c04680cf0e2647d437d805b226e34a2046c04d000e02343b98007011a35cc02680010e26172c11a823723ea1bec29381dd07b6108493e814d031e14248e3862f0e86442a046cca90099016e2e58626809b001c000804d00b6452c735800304320db412680870696439c3bb408b92de2ab460b907b0fa5021e89b82b109a9016e026800100b50206308887521ca1df4100405b8e2647d40cf808123e1015e06e84d4809b001c2e586f3009a148c2af805705fe114c08c81710c5648fc15287470e7e1b4c1d48667073a0d1202bc04d000e172c02b8059046e000a02cc55f03de044c28f817e80af013400380ef070901360038001009a0bfc02b824d08a6046410c81af051a1d4c629892306da1e6c8a29122809b)))) (q (q (ReplayFast.packedGroup 6 0x1f5c008806100e210ec89a809880e30124387801100c214ac6f2872912fa2aec177840500fe01c40cf80790a5a04f421682191bce1f4a03fc0110a562aec63d8651080a0bbc6f2872912fa35cc0ed807f00e3004414c80608093004403086f1011a1c4428c813b0e3a04747e280610de20044046813b0e22047402485190a5625f46f28abb05de101463d8071033e0204216807910ce05646f58041234e048a046c01100c214ac046808f013316d404bc43b26c60a5c2c9408f957631ec328840505de37948c4897d1ae60a640cf80790aba14b42da842d0ada379c44681b4811b0184008852b011a44d421d408d9bca0bbc2028c7b0532020655d865103b61ca44be8d7300ff02640cf80790aba379c1cc87d30996064c1898b2080ef2bb44e487d3197501d61f087c680c30044003852f18d100460038ce50022000405380c500b247d437d8075088a016c030819f0cae037407440758022339400380a700b2471c06b807723e2154c03a4077802233948e38007014e01648fa850900021bec38d88b70dce0144794819f1ae61ed49054075818a035c32891c723ea1424000808d1bc9016628e80710e3a014a008cce5000e0044634851d0e3a01643648b2b069901666728011000e31a40248d6b157601c40cf865700b2357c8e3840518f6123c69783650f021a843f7854280e30f746ce865f0de21c4409d851d023a1c7415b401199ca001c8e38d5f157631a402c80110d9211146b58c3900b6067c32b806116420e642678659107e141459e830d14d60f1c382817b18e101863948de480b71bc46ce83dd1bba1f6425587930dba1b5c368869317ee129a02cd1c71dca154c75f401199ca31ec6af91c700b235ac61c8011033e2c8441f850518ae1cb42b78322802330e46b58abb18f619448e3805b1642001c634865f1abe20fc62b85050ade004202dcc39157631ec32891c7164225f46af883f01fa127c2828d2f136d01666728abb05de10140038c6907c23ca4293805112fa067c21680791bce37a414887d280a3149c1f0865f04c207742b28d9d25f601d4180404d81da31ea00dc01b189d012614f85130e3900a63f280a28023128465b807b078e004200fcce5000e31a200ac5770b46209c6c64007802a172c0148007093611a42cb4007802a00a400f800706fe1c7c17f852d0f96076400280870391001e00f870f0052005417f8ce5000e172c024804d0ef20dda026c2d30b9618ac0ce914b04961c3c17f86f5080a0bbc026817100e24522026c5cb072e34bc10c914b05fe1bd4374875306320134028857507220d9423b848b02ce042402c840b07d62f1c6308ac680b3172c1cb86e906ca059c89190e7015a2baa028cd2f0dd2148c1f382a506ca0f1c24591231106102a026c7530e7e1d1c3a885cb0c561c3c29682bd0c5e0afc2d684b5221604bc1ef860480930054014801f05fe1bd438f87c90a8a1cfc082808f00fe009c1de83b700b5007e00a8029009a012488185d3003e197429688a10ed235fc70c82e707fa0e7420f81430685007e6728007002a00a402680491a5e440c08c8105045a174c10c914b05fe1bd42e589cb003e0ebc2e589cb051e0162024c04d002a00a467286f5000e172c0ce80510632045408c85cb00661da4024868d017a1224178856107de14b48c585b48093172c01980610ac2180c02491e280c31da42e583ef0a5a01843a786ad00ee0bb2030c52d0ed2016c36385ac80b714b420b40598aea448c0f885bb17b501462e58ce5002a00a417f828d000e0b4c019404d8052339400a80070b961c7c3e4837f00661d4c3a38049086a1a3424482f0809344d48bb403393961014177805680530054014910306fe1c7c116822700661ad42e9813b0fce165c20491470fd100ce00a8029220603ec67280072296046462f8c4912fa30e45ef8835108211ac62b4029805200542e5803302761f9c22b877922fa451c35480a109f100ce00a914b009a025c10c804919ca001c15a824b0dd2172c697808115760e5c1d58bdf09c200cc63040498b9600a40268061012e06746728007002a452c12582ff0dd20464697828d00b23b942c481a701f20e5c3a887470ea60124028804305020e442338f9f10a6016c1ea8446812f339400380152296092c37485cb08a634bc0408abb056a0e5c51683ab17be09f413b825c80c301340038ce5145a1864638404d80c208646728007002a452c125804d056a439c040cce5000e31da026c21922960bfc2e58119051a1d4c026806b88860162026cee51a5e092c026406199ca00548a5800708a60ad41258a2d157608748738c76809b2aec32a837a8053005467280070b9600a409d8235009a0dfc2e9871f095e099c2cb404d8fce115c09d82ff0dea101417787790e7e451c419805704a237540d0841319e21512014c02919ca013202cc70f017602041a24029802a452c6728015000e0164881837f01f61c7c10c811918f6193476e81a71a5e0ad437483af17be439c1c8836110a621144e280290746071c08781e680af1a1c02b405999ca005417f86f5000e172c20282ef00b2067431580610e1e01ac18c811900e31de47528143042e445c3a4406b8b960164030801505fe01ac040804300e2024619e921c8103027c038d20f1d4901ae00a82ff19ca001c2e5840505de0164030870f0366) (q (ReplayFast.packedGroup 6 0xc2e98049009a007c7528145028210040868612803f00448a5801d023203ec024804d0036000c1bf871f000a007c04387cb0391007e8a5811901f614b402640038022007408c80fb2296006c17f800705de012401c804d0a5a000c75281430061000e008810500360454352811922961c3c17f86f5000e09443bc809f08261d4439f82bd01d60da406f893d22e2442c001801e803b004417f801b0e1e00741bb4031807a049a00ec01122960124029801d05fe0a34179801b000a07ac15e821a803b001c8818d23003a1d8c634800100622b7402340538022440c17f82f300360a343a9806a80933c0400dc0112296004400d804900a608cc038801b0022014c024803704320164037805b1cd62e5c00086e701f6018409487290126046c0e7808b0a0e2abc0aa897080c339ac030871b116a210c1aa406f8022006c0298233009201bc038c10507ad01be008801b006e014c02c935f0432339417784050d0e150c69780571e263f3c03b842708620f0a030ce6b06622afc5d48c3a80b30124008801b01f600dc02d806100022e5c14c81630e3622d4421805880c3006c024801100a608cc6728037020a0a641eb82ef080a1a1c2a18589034e42aa02dc0490232004202cc1af18a639bc1998355186a192c55640538092004415d801a80a31bac3e9897c80930044024805105fe0bcc0ac815b000a093a024c01100360bfc146875105e608ac03080490da2014468d82da80a3004400d82ff00921b44179822b051a1d4409985f505b50126008801b05fe0a343a882f3046608ac02c83d31e99011e126879a806f0dfc117871e803700440038037008e012488180fb18d2000405c8c6b003630c201cca71000200e2026c0070ec631a40008c6b188217e46184049800e00dc30080471a4631a4000824d017225dc618855b06a1011e008803705fe114c08c828d22061d1c3a980470a46228491f8d370cce0e72023c0071a460074634800112ee316c62085570f7601ca01ec0b918d100e6528893514e629c4521855b0bf100ce38f873f0f920bbc4e582ff0dea001c2818145032a0d240de82d9070e229c93c826300662b8c56d85dd15bd00de008870b006e0dfc38f818f0ba61bd417f9103028a44cc39c83bf02860a8a01bc17f0e1614c489987390e8e452438f81150879007e4dd8c051a4a10641558169205500460038011003e14ac01c852d006e07bc01e86610e1e284c5b285c103f608f40b9403d803e14ac0038039006e004403783830a5a08a42fa81030f2d00de00f852d0022001c2958039006e011c01e40378cc21c3c5098b650b8205dc0fd817302664b3401b403d803e14ac028819f0092004400380391bca013401e806e809b007c29580790022001c01c86611afe19940268d290b7e026a01ec01f0a5601440cf800700720f8402483c71bca01e4038864f00fe156424f8d6b0e5236d43198361108a00f42614051803e14ac003803900220f740374039814e31a200fc011003e00e43f780478452198402382cf05b608c4029404780a217d201cc011003e1984023807b0b8233948e3804905b60f1c02d8d9d00fe00e40cf804d016e2cf42b7884110a62334694407b8022007c3308047045201bc1e38ce5238e016c1f283d30bea01fc01c8059020604cc919804d062a05845dc406f8cc20274167405b87c201bc16d404780b61fbc02d801f008e0044364822923f9016e00f8047103e471c008866100921114364853f007201fc099820316863f1402d870f03f60d1c03d8de480b7007c023881f088a00e403f805b00920044330853f0266080c5a183c7167a210487291c700f237942bb8ecd1a5101268fa8c48808f004400f82290022007c33086f1008e1c3c2e08ce509a636745b28a13238e01c46b5819f0fde05cc0fd848f007204cc024804d081e1cb45f282470cca469c68d81db0f620ed40008d9880ff47c461c404da416315a024c13303e9011e008801f0cc2011c0bb91fc808f3394024804d0073471c0238039189101366728049009901ee1c3816c809b37948c4805b00f201c46948645009a0004085404d80b635ac8e38c491b320132024c01f0022198402483e1245a12da03cc19718e101c606b8c7a80c3052412a824e80a71bc436e86d70b86014a02dc2c30569016619b802680a71c44318847d004d014612a803e80931b74486859a803f001c053801e807f1c4409c402d81e61b8a008c007005a004402c80a68023004401f917b005a012400887131bca031490a865700a1012601f8007005a016c053403f805a47d437d8007014e0004008852d0092485402985631e5207bc8f880cf0ab2127c458871b01f622cc0af8159109a00fc0928225243e13a2029c02d0092004406280d70ca21c4c6f280519ae647d40008051019e0c945d440519ae6001c05380530a5a1b9c2af87dd07c24bec052920b104207dc7084049802214b401680d7000e029c0008713053201446ce8cc9019e065c2b68d5b1bc901063b88840805b01240308011005a145c6978d5f157645ec28c813b0e3a07bc89e8c7b10ce315c0ac8d6b1872194402084a10a9a03ec0818399099e130c1e38606805b0124008852b22f6357c55d8de5189231ec3288071005a35ac61c849f033e156462b857d081a01ea038c01100c214b46ce8b4707ba0eea024c0110092) (ReplayFast.packedGroup 6 0xb9c73a40478ed244ea020c02f012d00d63b385d4805f19643b484630b0e19643b485d50d620354172402b963a19cc5b040118a5a19643b481e90cb21da400886a680431bbc37a8030803f00045c4401982220e6c00c800d003e00d47cd401f8736001400c800d20e2008484c82cb0186010482189fb145e23844958121065a04643af8a1d2062156c0d8801f0f0e1e343c784f107961fec0f282e90af61234922402180320e6c002802b02820082015c05d0736001400c800d20e20c248218047005e00ac38980f102ba1d7c45c402f9fa2002c177881b053a22e443c402b803200341cd8309000a41c482180471fa200ac3c683fb005e04841ad402f801a0e6c7e8875f117200bc43c8ea3053a4d8c07f4047a4623bcc831829d02561452020c0c3059605043ac900f00fa40c201ac39b000a050c010c12113f500661cd80050042049c01a804f028204842f2866d00322e2201ac0050736008401a811103b6049c4bf80411f1e09d4829923102ba3f0c3af8187204d010612f832704d62d8c7c192fd1f260d9c7be875f02b900861cd8005004241c413690bc804305340108041209d00860108111073600140a1812116c609b413b905325fa419c1b380eb204d01060028041008e032433b4047873600140a1812116c62e2c1c7838d02322de408880cb11de03ec18480572042015423d804680af11b402a90208083050c0028677019240841cd8005028604845b18b8b071e0e3408c8b790222032c47780fb061201540208676808f0e6c002812101962e2c184804700320d62023c80309ea1f943e7812d008e0792020c47108de226c1ac8b8910063c043f28b83037e04b402080e280430014010405590b613c42fc880306b1013e81f826b1efd00d6838826b1f3500be1cd80f100ca22e2010c0bf04fa09b48354005800a0c7412c4005a2ce00144448f5d073600347b3900500ae03c401a8f9b005e094c00b8021004a083c248837f17564d8c89a804f117100be017909303f242648f78223031100d67ae800511120e6c006803523de094c00b802509220dfc4ea403584a6035400b802505da0dfc2484005911201547ae839b000a459c1298057002e0084012820f04ea12441bf8bab26c60bb489a804f01aa00d202bc2c120c5015602b800580aa001202bc2590e0e096c068913305de1d0c3a381e0800b015c002827704e24292002c00520be09f483240579f2e09f47d4405584ea0a048b3906480a716fc33980398c960a2417e803880870004066403f807e146c02182cd059e1b7c3a882870061010e01f851b07ca0f4c0218751092200c2021c41507ca104401f831b19ba1a4a01fc04307a600fc2ce851b0061010e28d803f0a3a105c1ff859d006100fe09a803f0822105428d80050de2113c1ee805300ae13e446986870bda010c02a80190819015e0218411082a0a0c02ac02100a9014e01f84110bbe008c01080430a3604d427c80310d22104c3a381e91a3500fe25880230042146c28e8135007e2d0c36891130866014c0ac84130061014e32c81cb03d216ac2c7403f8a360014227803f0046008406d851d006200642a1868718e2008c010880108260bbc2028057214e0e6c03282c919da1874525404f8e4605e2026c6e90c9a0e42024c00101e900463b485ad0e9e1ac400880490ed216b43a9842b168a2f9c20f842105da0ecc02786e507dd004600e80490ed216b43a985af01a605340a39149051a3d0421786d50736207403280b5090e018c00883cc809314bc01840478aee383c63c4045889a109201ec1c317ea254a01dc66f0e06439421c8d69064e0cd2003c119000e09ea01cc38b06d500de8b482f4800f1b843698007051900ce0008e38806300047ae402d84da0a047c6401f8182019a00ec0010031006e24f86ff0aa615dc2828c79010a45cc46a88d711b6210c29a84dd106a139c2d2803b01460fcc0fe400987360022008c4810151002e05582f4800f1d1c89940038ace34e2000c01105fe00043888003000e1b6436b8d4b0fce115c1289147082610243f540078002004417f86f5000637543f3845704a2104c00582f2800700040088003099a165c2e28458800700040088003099a165c3f38457004a1c7c2e9917d228e371405086a8800700043888011000e452c266859708ae009410687c90ba60bbc0c1803313962ad422a82628003004400d8003000200dc774801d0e724bac81b917d1009007600d870f0002170400882ff0dea000c5958ee9045621940988599176e00b4005c00501210006008801b0e1e0bfc1bb8011000e006c0018e8d00161cfc38f8005000231a2005c0110036000c746914b05fe1bd400580fb022a041408c86a50a820134169852d0e3e180c0418239050a05348bb400b8022006c001870f05fe1bd4179828d220618ac0ec83a9000a01143d74003803a0044001803705de006c387914b00161ce439f827f0e3e007c0028217080a000600081a2803f1c3c17f8ea5068a050c8dc91710349002e00e800300361c3c00882ff0dea219400f841307720efc73e8ad7000a002a00fc2ff0839002e38785c105fe1bd41288865234e002c2cc81990835007600882ff051a1cfc3a8800305e608ac00d85c10e1e1bd450983d303f617d406c80910059000e008801d020a006c08a86a5023203ec8a5870f05fe))) (q (q (ReplayFast.packedGroup 6 0x16e410c8057008a012c01b801c8047007c28784a9004623cc0dd81d5005a23c43e8874f0e8a00ac2c7402d804612a428788f302863e82011c0270062143c225800900a200c4011821903d9008e28780310896009c02480570b76005c004804d09520fe4019804b06f10076011803f005a00d4020801d0071007e00f81190063009c018401f8a1e00543968027095245ac01987df078e1f840048017009e014400f804900ae272c16e401f8a1e1f4439e87df07c60004254840711e6066c09a801e806f1bb401b820a800b000400240558a0a0152021c00b008500e61ba803880ab154c042403380aa005c007855b006500de17d82f9006d0096005802480571a0c353401d803a00aa02bc01d18e100f600e803c80ab00741f34051803a092a027c01d06dd013600e8482809700746974045803a3c9a021c01d06b5010600e8b0c807f00745804037803a2dca01ac01d16c100ce00e897c805b007454b4025803a28b2011c01d18ed00860058a1e803f008434e4017802e14948808a36802f077408c8030801b002c006401580162882007ca1d0017003c011800b0002459c8978252801f000400580230dea1cfc00786e10daa1aba007c0010016094c0118001001600541a9820505e6003c00f8064801f002c102802500460dfc000839b002e003c00a835304b23c04202875a804b008c1bf83810e8e0004005839b002e222400a835302a249f40a1802d00960ca44688024805b441c55d4025802e00040058889211609c482b40178046002c007800122ce094c00b802500b21242011c031003f002c00080119e020962005c00107360054005832704ca09b4007802d040e4272005c01100ba222c007800100160e84008805d002a0d4c000802d00ca004402e801505020114445800f075a002c1778f570082146c29780231626164458b8b230aee421a008c0410022007c018851b0a5e2c8c5898b170aee1624843401f80220054000801f0066004400a83530002073428d839b00ca41d2019c0111f2200541a98001205200cc0a3814320823f9c1cd818520ea01944bf814b054d00ce00880150002007e1cd80448023004400f801506a609f413b800f00822c8463d86230c3a31fc0248c710e52004c03486e51b3a05d461c8abb184e208c028401f801e0104019827d0a5e146c0078015000214c47808269220e1b543a3828d0286053400c801f00160eb41cd859100aa259200fc00f002a3ff481d832920d2075c0f1906c802300547ab888b002200b41948f79003e003c02082ef0016008c019cb1f0c3a0632011c2b90002089c116851b027e1a4200fc011005a00541a9800100c90046445800f000200da007c01f002a0d4c50a800f0046004461c402385a605c2008c01506a62854007801103be2f7c000806522f625f4230804c802300541a98a15001e45ec1d78bdf003e0004032897d0ed214b463f8729002231a41568c39009a03dc0b484610bc215b42768b4500ae309a007c011002a0d4c50a8c690dd2007c63f87030e521bd40008c5f004630e4019838102224014411858d04320bdc1818065001e31c412b82450b7618647f280351892147483884bb097216a201ac49f0aee1122007c6d50db61b84000819b080e10040278bf7001d00ce50a801506a625f45ef8a15002a0d4c62f8c7f04220132011c01506a631fc38a8bdf009a08444be401f942a00c2008c01506a601040088a15164100460e08015142a0d4c55d8c7f0cb200445b28c7118ee00d45ef4011802a28541a980010022007c607839b00ca00fc016401f8456010a008ca15009e08ac119801506a600443a3869100461172008c22b04662aec63f87290022317c32c84450e9a117461c882300461bac73c897d0d221f6c6608c26802b005400e801e80370f745d286d104d100560008531002a001c297851b220e09a43a386d5051a2efc00c4015808200040198b011e0214c457e866d16062bfc063866f15f60ce428d852f016e2bd457b8b170a0a0054247801a80b30dfc17740078a52001c08c86d30daa0d72020c04100b216541a78001171600048b68f010a622e0c28d866d0bce2e1c063861d1702435c19c8bbe80b30c24297802e809b00045be804d069e2c5462c835318ae3c042988c510be2313c063866d18a901361a98c57220a08641a78b1518b20d4c62b86d50da2208c4b98059189e0f6455887290a620ce43368eed185a31540268c1a80b30d4c62b870718a231640638a1518a9015e37482e2804f143c763400989520024562874508ea039c0184009804e0f4425489ef001204642f14009a27a1a1402b8027095227bc004805f0de60164109828b0e860c8401840598e1200c202bc3d10d2e009c25489ef227a1a1402f874f05360a2a013c00907a212a44f7850f0de601641048027022e04d402b815a80b344f42878059026a041c919816502fa13e40e2841102ad016638483d1095227bc01382270061002634280010e7a2b146a8800880af104420a82de80ab038430e81ac809b1bac0aa403b84860c3c394803b0099014e2a48293016d013e0008062808f000447c404180023d9a01ac37500a500b60168f9d04d641d2017ca23000222ac5bf40078a52001a008c02f002216d2017c02f0cb21da401a8047008219643b480b31c32434c0184047805e19643b48035008e) (ReplayFast.packedGroup 4 0x3c01085051445001e0128531001a001c13491070daa1d1c146814301fe02cc33c400d9e020092003c02500220094006801f0062009400c81db0016001c006802300550066012800d003e0064013828d0daa00b4018c531201d00b669880248053002c5174019804a00c400f800d1fea002c00380230222053c0f98019222200b480880290322295a014c0250aee28547808a2b0d1600a462140318016008c51140298cde26a2013c0230016003400f8ff5070207cc8888026803f007c012800b000e0034011830903b600a4018802b8a06056407d802b144500c60188024805728bc0078825004100a60058a01140a283c02189ff100600a4412401f804a008c0058007016e003400f802b004a007c018c5310241007e012801f0016001c0068023005a0aa401280230016001c016832b001a07cc888896509b2295c50a8f0114561a2c621866f20ed00b65008a050a0a27fa00fc02510461b5469880250046002c00380b7001a007c015c02b1409007e011800d00160cac00a8589003e41ca015ca01105e283a013d011003e0052006c0010019008e2978024803f007c0b58a4e803f15bc2be8a68803b0ce40124013863a0092004c3c700a9000e01380010952005c004850f003e008c009807507c2000c3f0925301123c2401e805301f6)) (q (ReplayFast.packedGroup 3 0x9c017806d1456123c0028017003602dc0808022800b002c50d4001800200640038013004e002c0148a2b0cde00140118011005e00242a580148013009c30a800b00490016003801f004200a400e8661000a004400786d1005e002416d40278016289a012c9e5001627ec01d8a268047002c512401b8036009200fcec700490066336802480230c7c012400d8a620092002c2690049000e01285310006002c00089fb000a42041958327203642dc0e9839e8007009429780250a36000c005800c800700947808011000e000c19c80210016289c5128047145602540174011942a0092003c001004a146c1cd8006801b) (ReplayFast.packedGroup 0 0x68013002200640018001003e00a4003800b0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44476 : (runProg 6 (evenMask 217) (s44476,get4 s44476 0) p44476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h28 h32 h64 h69 h76 h84 h87 h93 h96 h100 h104 h109 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s44476 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,Z7224,(R u1 Z4 1)⟩,⟨(R u1 Z828 1),(R Z5093 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1794 100),(R Z5570 u93 93),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2655,Z6086,Z2655,Z2655⟩⟩,⟨⟨Z271,Z3786,(R Z7623 u104 104),Z271⟩,⟨(R u28 Z990 28),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2018 71),(R Z5709 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2851,Z6280,Z2851,Z2851⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4462 u32 32) u96 96),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1270 121),Z5325,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,Z5799,Z2241,Z2241⟩,⟨(R u57 Z3030 57),Z6492,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z5002,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨(R u126 Z1545 126),(R (R Z5437 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2425,Z5930,Z2425,Z2425⟩,⟨Z3335,Z6793,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R Z7288 u116 116),(R u65 Z31 65)⟩,⟨Z882,(R (R (R (R Z5119 u32 32) u84 84) u96 96) u109 109),Z882,Z882⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R Z5603 u32 32) u96 96),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2677,Z6124,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z309 7),Z3829,Z7720,(R u7 Z309 7)⟩,⟨Z1078,(R Z5218 u117 117),Z1078,Z1078⟩,⟨(R u57 Z2089 57),Z5735,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2902 u64 64),Z6334,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z486,(R Z4707 u127 127),Z486,Z486⟩,⟨Z1339,(R (R Z5350 u32 32) u96 96),Z1339,Z1339⟩,⟨(R u100 Z2279 100),(R (R Z5822 u109 109) u127 127),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R Z3120 u92 92),Z6588,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z692,Z5019,Z692,Z692⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5467,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2472,Z5980,Z2472,Z2472⟩,⟨Z3384,Z6866,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R Z7421 u116 116),(R u65 Z63 65)⟩,⟨Z919,(R Z5150 u84 84),Z919,Z919⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R Z5619 u32 32) u96 96),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨Z2744,Z6172,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z339 7),Z3868,Z7822,(R u7 Z339 7)⟩,⟨Z1124,Z5262,Z1124,Z1124⟩,⟨Z2159,Z5755,Z2159,Z2159⟩,⟨(R u57 Z2947 57),Z6378,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z573 76),Z4931,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1387,(R Z5390 u109 109),Z1387,Z1387⟩,⟨Z2316,(R Z5846 u127 127),Z2316,Z2316⟩,⟨(R u126 Z3200 126),Z6652,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z723 7),Z5049,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),(R Z5495 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),Z6020,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3445,(R Z6957 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),Z3752,(R Z7520 u116 116),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨Z973,(R Z5172 u84 84),Z973,Z973⟩,⟨(R Z1973 u104 104),(R (R (R Z5637 u32 32) u96 96) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z2816 126),Z6232,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4139 u32 32) u84 84) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1195,Z5301,Z1195,Z1195⟩,⟨Z2206,(R Z5778 u127 127),Z2206,Z2206⟩,⟨(R u121 Z2963 121),(R Z6432 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z599,Z4961,Z599,Z599⟩,⟨Z1455,(R Z5417 u127 127),Z1455,Z1455⟩,⟨(R u126 Z2388 126),(R Z5868 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R Z3233 u64 64),(R Z6694 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5072 u84 84) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1752 100),(R (R (R (R Z5520 u32 32) u93 93) u96 96) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2607 u116 116),Z6052,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3503,(R Z7066 u116 116),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,(R Z7236 u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z5097 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,(R Z5578 u93 93),Z1805,Z1805⟩,⟨(R Z2660 u116 116),(R Z6094 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z289,Z3795,Z7631,Z289⟩,⟨Z1032,Z5193,Z1032,Z1032⟩,⟨(R u71 Z2023 71),(R Z5713 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6294,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z472,Z4562,Z472,Z472⟩,⟨Z1288,(R (R Z5336 u93 93) u117 117),Z1288,Z1288⟩,⟨Z2248,(R Z5806 u127 127),Z2248,Z2248⟩,⟨(R u121 Z3047 121),(R Z6516 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z656,Z5006,Z656,Z656⟩,⟨Z1564,(R (R Z5441 u32 32) u96 96),Z1564,Z1564⟩,⟨(R (R Z2448 u109 109) u127 127),Z5956,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3352,Z6806,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3647,(R Z7330 u116 116),Z35⟩,⟨Z897,(R (R (R (R Z5123 u32 32) u84 84) u96 96) u117 117),Z897,Z897⟩,⟨Z1879,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1879,Z1879⟩,⟨(R Z2689 u36 36),Z6138,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u71 Z319 71),Z3835,(R Z7730 u116 116),(R u71 Z319 71)⟩,⟨Z1082,(R (R Z5227 u93 93) u109 109),Z1082,Z1082⟩,⟨(R u121 Z2112 121),(R Z5739 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2926 u116 116),(R Z6344 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z4906 u84 84),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u28 Z1347 28),Z5366,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u76 Z2284 76),(R Z5829 u109 109),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6604,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z702,(R Z5031 u109 109),Z702,Z702⟩,⟨(R u1 Z1672 1),(R Z5473 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2487,Z5994,Z2487,Z2487⟩,⟨Z3390,(R Z6879 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,Z7476,(R u65 Z67 65)⟩,⟨(R Z940 u3 3),(R Z5154 u84 84),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1926,(R (R Z5623 u32 32) u96 96),Z1926,Z1926⟩,⟨(R u62 Z2780 62),Z6180,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z343 7),Z3876,Z7831,(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),Z5272,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2183,(R Z5761 u109 109),Z2183,Z2183⟩,⟨(R u121 Z2951 121),Z6386,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z579 76),Z4942,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1391 u92 92),Z5401,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2348,(R Z5852 u127 127),Z2348,Z2348⟩,⟨(R u126 Z3204 126),Z6664,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z739 71),Z5054,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,(R (R Z5505 u117 117) u127 127),Z1729,Z1729⟩,⟨(R u121 Z2548 121),Z6028,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3458,Z6983,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3756,Z7579,(R u100 (R u76 Z182 76) 100)⟩,⟨Z977,(R (R Z5177 u84 84) u127 127),Z977,Z977⟩,⟨Z1977,(R (R Z5641 u32 32) u96 96),Z1977,Z1977⟩,⟨Z2827,Z6240,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4262 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1207 u32 32),(R Z5307 u117 117),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2212,(R Z5784 u117 117),Z2212,Z2212⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6448,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z609,(R Z4972 u93 93),Z609,Z609⟩,⟨Z1464,(R (R Z5423 u93 93) u109 109),Z1464,Z1464⟩,⟨(R u126 Z2394 126),Z5874,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 Z3304 126),(R Z6704 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z788,(R Z5078 u84 84),Z788,Z788⟩,⟨Z1756,(R Z5540 u93 93),Z1756,Z1756⟩,⟨(R Z2612 u116 116),Z6059,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3521,Z7119,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3595,Z7262,(R (R u1 Z18 1) u3 3)⟩,⟨(R u65 Z853 65),(R (R (R (R Z5102 u32 32) u84 84) u93 93) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1848 100),(R Z5584 u93 93),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2664 u116 116),Z6108,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z293,Z3803,(R Z7641 u116 116),Z293⟩,⟨Z1047,Z5202,Z1047,Z1047⟩,⟨(R Z2051 u36 36),(R Z5717 u109 109),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2881,Z6308,Z2881,Z2881⟩⟩,⟨⟨(R u76 Z478 76),Z4595,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1300 28),(R (R Z5342 u32 32) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2271,(R Z5812 u117 117),Z2271,Z2271⟩,⟨(R u121 Z3060 121),(R Z6528 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z675,Z5010,Z675,Z675⟩,⟨Z1571,(R Z5456 u109 109),Z1571,Z1571⟩,⟨(R Z2452 u127 127),Z5964,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3359,(R Z6816 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,Z7366,(R u1 Z39 1)⟩,⟨Z909,(R Z5138 u84 84),Z909,Z909⟩,⟨Z1894,(R (R Z5611 u32 32) u96 96),Z1894,Z1894⟩,⟨Z2725,(R Z6150 u104 104),Z2725,Z2725⟩⟩,⟨⟨(R u71 Z329 71),Z3854,Z7779,(R u71 Z329 71)⟩,⟨Z1102,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1102,Z1102⟩,⟨(R u121 Z2125 121),Z5744,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2930 u104 104) u116 116),Z6354,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4912 u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1353,Z5375,Z1353,Z1353⟩,⟨(R u100 (R u76 Z2288 76) 100),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u62 Z3191 62),Z6620,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z707 7),Z5036,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1678 1),(R Z5480 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2503,Z6004,Z2503,Z2503⟩,⟨Z3422,Z6906,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,Z7490,(R u65 Z71 65)⟩,⟨Z958,(R Z5159 u84 84),Z958,Z958⟩,⟨Z1936,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1936,Z1936⟩,⟨(R u62 Z2787 62),Z6200,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z363 71),Z3880,(R Z7838 u116 116),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),(R Z5276 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2188,(R Z5770 u117 117),Z2188,Z2188⟩,⟨(R u121 Z2955 121),(R Z6396 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4949,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1398 28),Z5406,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 Z2358 62),(R Z5857 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3208 126),(R Z6676 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z5058 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1740 100),(R (R (R Z5512 u32 32) u93 93) u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2576,Z6036,Z2576,Z2576⟩,⟨Z3472,Z7005,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3762,Z7601,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z981 28),(R Z5181 u84 84),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1987 7),(R (R Z5645 u32 32) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2833,Z6260,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4371 u32 32) u93 93) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5313 u93 93),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2224,(R Z5791 u109 109),Z2224,Z2224⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6468,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z621,(R (R Z4982 u32 32) u96 96),Z621,Z621⟩,⟨Z1500,(R (R Z5427 u93 93) u117 117),Z1500,Z1500⟩,⟨Z2403,Z5890,Z2403,Z2403⟩,⟨Z3319,Z6718,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z802 76),(R Z5083 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1765,(R (R Z5551 u93 93) u109 109),Z1765,Z1765⟩,⟨Z2623,Z6070,Z2623,Z2623⟩,⟨Z3530,(R (R Z7165 u104 104) u116 116),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3611,(R Z7281 u116 116),(R u65 Z23 65)⟩,⟨Z864,(R (R (R Z5114 u84 84) u93 93) u127 127),Z864,Z864⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5599 u32 32) u96 96),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2670,Z6116,Z2670,Z2670⟩⟩,⟨⟨(R Z297 u69 69),Z3824,Z7701,(R Z297 u69 69)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z5209 u32 32) u96 96),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R Z2055 u36 36),(R (R Z5731 u109 109) u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2890,Z6324,Z2890,Z2890⟩⟩,⟨⟨(R u76 Z482 76),(R Z4630 u109 109),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1331,(R (R Z5346 u32 32) u96 96),Z1331,Z1331⟩,⟨(R u76 Z2275 76),(R Z5818 u109 109),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u28 Z3091 28),Z6576,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z683,Z5015,Z683,Z683⟩,⟨Z1579,(R Z5460 u117 117),Z1579,Z1579⟩,⟨Z2456,Z5972,Z2456,Z2456⟩,⟨Z3376,(R Z6837 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,(R Z7393 u116 116),(R u1 Z43 1)⟩,⟨(R Z913 u84 84),(R (R Z5144 u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1918 u109 109) u117 117),(R (R Z5615 u32 32) u96 96),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z2735,Z6160,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z335 7),Z3861,(R (R Z7789 u104 104) u116 116),(R u7 Z335 7)⟩,⟨Z1113,(R (R Z5244 u32 32) u96 96),Z1113,Z1113⟩,⟨Z2140,(R Z5748 u117 117),Z2140,Z2140⟩,⟨(R u57 Z2942 57),Z6368,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4918 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1378,(R Z5382 u109 109),Z1378,Z1378⟩,⟨Z2306,Z5840,Z2306,Z2306⟩,⟨(R u126 Z3195 126),(R Z6636 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z5041 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R (R Z5484 u109 109) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,(R Z6012 u104 104),Z2507,Z2507⟩,⟨Z3428,Z6946,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3738,Z7508,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5165 u84 84) u109 109),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1957,(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),Z1957,Z1957⟩,⟨(R u126 Z2809 126),(R Z6216 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z386 u104 104),Z3884,(R Z7852 u116 116),(R Z386 u104 104)⟩,⟨(R u7 Z1148 7),(R (R Z5288 u109 109) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2196,Z5774,Z2196,Z2196⟩,⟨(R u121 Z2959 121),Z6408,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4956,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),(R Z5412 u117 117),(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨(R u62 Z2365 62),(R Z5864 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3229,(R (R Z6684 u104 104) u116 116),Z3229,Z3229⟩⟩,⟨⟨Z754,(R Z5068 u84 84),Z754,Z754⟩,⟨Z1746,(R (R (R Z5516 u32 32) u93 93) u96 96),Z1746,Z1746⟩,⟨Z2584,Z6044,Z2584,Z2584⟩,⟨Z3493,Z7031,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z267,Z3778,Z7612,Z267⟩,⟨Z986,(R Z5185 u84 84),Z986,Z986⟩,⟨(R u7 Z1995 7),(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2840,Z6272,Z2840,Z2840⟩⟩,⟨⟨Z436,(R (R Z4442 u32 32) u96 96),Z436,Z436⟩,⟨(R u57 Z1239 57),(R Z5319 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2237,(R (R Z5795 u109 109) u127 127),Z2237,Z2237⟩,⟨(R u57 Z3020 57),Z6478,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R (R Z4987 u32 32) u96 96) u117 117),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u62 Z1518 62),(R (R Z5433 u32 32) u96 96),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2408,Z5906,Z2408,Z2408⟩,⟨Z3323,Z6751,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5088 u84 84) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1790 u3 3) u36 36),(R (R Z5561 u93 93) u109 109),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2634,Z6078,Z2634,Z2634⟩,⟨Z3547,Z7203,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3581,(R Z7225 u116 116),(R u1 Z5 1)⟩,⟨(R u1 Z830 1),(R (R Z5094 u84 84) u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1796 100),(R (R Z5571 u93 93) u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2657,Z6088,Z2657,Z2657⟩⟩,⟨⟨Z285,Z3787,Z7627,Z285⟩,⟨Z1023,(R Z5190 u84 84),Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z5710,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2857,Z6284,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4466 u32 32) u96 96) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1271 121),(R Z5326 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,Z5800,Z2242,Z2242⟩,⟨(R u57 Z3031 57),Z6500,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z652,Z5003,Z652,Z652⟩,⟨(R u126 Z1546 126),(R (R Z5438 u32 32) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2427,(R Z5934 u104 104),Z2427,Z2427⟩,⟨Z3337,Z6802,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R Z7290 u116 116),(R u65 Z32 65)⟩,⟨Z885,(R (R (R Z5120 u32 32) u84 84) u96 96),Z885,Z885⟩,⟨Z1871,(R (R (R Z5604 u32 32) u96 96) u117 117),Z1871,Z1871⟩,⟨Z2679,Z6128,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z315 7),Z3830,(R (R Z7725 u104 104) u116 116),(R u7 Z315 7)⟩,⟨Z1079,Z5219,Z1079,Z1079⟩,⟨(R u57 Z2093 57),Z5736,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2908,Z6338,Z2908,Z2908⟩⟩,⟨⟨Z491,Z4722,Z491,Z491⟩,⟨(R Z1340 u92 92),(R (R (R Z5351 u32 32) u96 96) u127 127),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u76 Z2281 76),(R (R Z5824 u109 109) u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3121 u92 92) u116 116),Z6592,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z699,(R Z5020 u127 127),Z699,Z699⟩,⟨Z1659,Z5470,Z1659,Z1659⟩,⟨(R Z2475 u64 64),Z5982,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3385,(R Z6869 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,Z7457,(R u65 Z64 65)⟩,⟨Z921,(R Z5151 u84 84),Z921,Z921⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R Z5620 u32 32) u96 96),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨Z2772,Z6174,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z340 7),Z3873,(R (R Z7825 u104 104) u116 116),(R u7 Z340 7)⟩,⟨Z1126,(R Z5264 u117 117),Z1126,Z1126⟩,⟨Z2161,Z5756,Z2161,Z2161⟩,⟨(R u57 Z2948 57),Z6380,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z574 76),Z4935,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1388 u92 92),(R (R Z5393 u109 109) u117 117),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2318,(R (R Z5849 u117 117) u127 127),Z2318,Z2318⟩,⟨(R u126 Z3201 126),(R Z6654 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5050 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),(R Z5499 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),(R Z6022 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3446,Z6967,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3753,Z7535,(R (R Z164 u3 3) u36 36)⟩,⟨Z974,(R Z5173 u84 84),Z974,Z974⟩,⟨(R Z1974 u104 104),(R (R Z5638 u32 32) u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z2818 126),Z6234,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4150 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1203 u32 32),(R Z5302 u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2207,(R Z5779 u117 117),Z2207,Z2207⟩,⟨(R u121 Z2964 121),Z6436,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z602,(R (R (R Z4966 u32 32) u93 93) u96 96),Z602,Z602⟩,⟨Z1458,(R (R (R Z5418 u32 32) u93 93) u96 96),Z1458,Z1458⟩,⟨(R u126 Z2390 126),(R Z5869 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R Z3234 u64 64),(R Z6695 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z5074 u84 84) u93 93),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u100 Z1753 100),(R (R Z5534 u93 93) u109 109),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2608 u116 116),Z6054,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3505,(R Z7080 u116 116),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R Z7246 u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R (R Z5098 u84 84) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1808,(R (R Z5580 u93 93) u127 127),Z1808,Z1808⟩,⟨(R Z2661 u116 116),Z6098,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z290,Z3799,Z7634,Z290⟩,⟨Z1038,(R Z5194 u93 93),Z1038,Z1038⟩,⟨(R Z2024 u104 104),Z5714,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6296,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z473,Z4566,Z473,Z473⟩,⟨(R u28 Z1290 28),(R Z5337 u93 93),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2254,(R Z5807 u117 117),Z2254,Z2254⟩,⟨(R u121 Z3048 121),Z6518,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z657,Z5007,Z657,Z657⟩,⟨Z1566,(R (R (R Z5442 u32 32) u96 96) u127 127),Z1566,Z1566⟩,⟨(R Z2449 u109 109),Z5958,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3353,Z6807,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,Z7337,(R u1 Z36 1)⟩,⟨Z899,(R (R (R Z5124 u32 32) u84 84) u96 96),Z899,Z899⟩,⟨Z1885,(R (R Z5608 u32 32) u96 96),Z1885,Z1885⟩,⟨(R Z2691 u36 36),Z6144,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u71 Z320 71),Z3837,Z7731,(R u71 Z320 71)⟩,⟨Z1087,(R (R Z5236 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u121 Z2117 121),Z5740,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2927 u104 104) u116 116),Z6348,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R (R Z4908 u32 32) u84 84) u96 96),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u28 Z1349 28),(R Z5369 u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u100 Z2285 100),(R (R Z5831 u109 109) u127 127),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6606,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z703,(R (R Z5032 u109 109) u117 117),Z703,Z703⟩,⟨(R u1 Z1674 1),Z5474,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2490,Z5996,Z2490,Z2490⟩,⟨Z3412,(R Z6883 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R Z7477 u116 116),(R u65 Z68 65)⟩,⟨(R Z941 u3 3),(R Z5155 u84 84),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1927,(R (R (R Z5624 u32 32) u96 96) u127 127),Z1927,Z1927⟩,⟨(R u62 Z2781 62),Z6184,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z344 7),Z3877,(R Z7832 u116 116),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R Z5273 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2185,(R Z5766 u109 109),Z2185,Z2185⟩,⟨(R u121 Z2952 121),Z6390,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4944 u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1392 u92 92),(R Z5402 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 Z2351 62),Z5854,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3205 126),(R Z6668 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z5055 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1734 u36 36),(R Z5507 u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2560,Z6030,Z2560,Z2560⟩,⟨Z3469,Z6988,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3757,Z7584,(R u100 (R u76 Z185 76) 100)⟩,⟨(R u28 Z978 28),(R Z5178 u84 84),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1981 7),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2828,Z6244,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z418 65),Z4278,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,(R Z5308 u117 117),Z1224,Z1224⟩,⟨Z2213,(R (R Z5785 u117 117) u127 127),Z2213,Z2213⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6452,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z615,(R Z4977 u93 93),Z615,Z615⟩,⟨Z1469,(R Z5424 u93 93),Z1469,Z1469⟩,⟨(R Z2396 u109 109),Z5878,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨(R (R Z3315 u96 96) u127 127),Z6708,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R u76 Z791 76),(R Z5079 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1757,(R (R Z5541 u93 93) u127 127),Z1757,Z1757⟩,⟨Z2613,Z6060,Z2613,Z2613⟩,⟨Z3522,(R Z7126 u116 116),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R Z7263 u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R (R Z5108 u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1853 100),(R (R Z5585 u93 93) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2665,Z6110,Z2665,Z2665⟩⟩,⟨⟨(R Z294 u69 69),Z3805,Z7656,(R Z294 u69 69)⟩,⟨Z1049,(R Z5204 u117 117),Z1049,Z1049⟩,⟨(R Z2052 u36 36),Z5723,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2884,Z6316,Z2884,Z2884⟩⟩,⟨⟨(R u76 Z479 76),Z4598,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1302 28),(R (R Z5343 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u76 Z2272 76),(R (R Z5813 u117 117) u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3071,Z6529,Z3071,Z3071⟩⟩,⟨⟨Z678,(R Z5011 u127 127),Z678,Z678⟩,⟨(R Z1574 u32 32),Z5457,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2453 u109 109) u127 127),Z5966,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3372,Z6825,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,(R Z7381 u116 116),(R u1 Z40 1)⟩,⟨Z910,(R (R Z5140 u84 84) u109 109),Z910,Z910⟩,⟨Z1895,(R (R Z5612 u32 32) u96 96),Z1895,Z1895⟩,⟨Z2729,(R Z6152 u104 104),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z331 71),Z3858,(R Z7780 u116 116),(R u71 Z331 71)⟩,⟨Z1103,(R (R Z5240 u32 32) u96 96),Z1103,Z1103⟩,⟨(R Z2131 u109 109),Z5745,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2938 57),Z6356,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4914 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1358,Z5379,Z1358,Z1358⟩,⟨Z2297,(R (R Z5836 u109 109) u127 127),Z2297,Z2297⟩,⟨(R u62 Z3192 62),Z6628,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z710 7),Z5037,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),(R Z5481 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2504 u104 104),Z6006,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3424,(R Z6915 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z87,Z3733,Z7497,Z87⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5162 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1937,(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),Z1937,Z1937⟩,⟨(R u62 Z2789 62),Z6208,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z365 71),Z3881,(R Z7842 u116 116),(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),(R Z5277 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,Z5771,Z2189,Z2189⟩,⟨(R u121 Z2956 121),Z6398,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z590 76),Z4950,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 Z1403 28),Z5409,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u62 Z2360 62),(R Z5858 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3209 126),(R Z6678 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5059 u84 84) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1741 100),(R (R (R (R Z5513 u32 32) u93 93) u96 96) u109 109),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2579,Z6038,Z2579,Z2579⟩,⟨Z3475,(R Z7020 u116 116),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3763,Z7602,(R u7 (R u1 Z207 1) 7)⟩,⟨Z982,(R (R Z5182 u84 84) u127 127),Z982,Z982⟩,⟨(R u7 Z1990 7),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2836,Z6262,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4390 u93 93) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5314 u32 32) u96 96),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2226,(R (R Z5792 u109 109) u117 117),Z2226,Z2226⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6472,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z623,(R (R (R Z4983 u32 32) u96 96) u109 109),Z623,Z623⟩,⟨(R u62 Z1507 62),(R Z5429 u93 93),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2404,Z5894,Z2404,Z2404⟩,⟨Z3320,Z6725,Z3320,Z3320⟩⟩,⟨⟨(R Z808 u96 96),(R Z5085 u84 84),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1779,(R Z5552 u93 93),Z1779,Z1779⟩,⟨Z2625,Z6072,Z2625,Z2625⟩,⟨Z3531,(R Z7186 u116 116),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7283 u104 104),(R u65 Z25 65)⟩,⟨Z875,(R (R (R Z5116 u32 32) u84 84) u96 96),Z875,Z875⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R Z5600 u32 32) u96 96) u109 109),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2671,Z6118,Z2671,Z2671⟩⟩,⟨⟨(R Z298 u69 69),Z3826,Z7702,(R Z298 u69 69)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z5211,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R Z2056 u36 36),Z5732,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2897,Z6328,Z2897,Z2897⟩⟩,⟨⟨Z483,(R (R Z4646 u109 109) u127 127),Z483,Z483⟩,⟨(R Z1336 u92 92),(R (R Z5347 u32 32) u96 96),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u100 Z2276 100),(R (R Z5819 u109 109) u117 117),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z3092 u64 64),Z6580,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z685,Z5016,Z685,Z685⟩,⟨(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127),Z5461,(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127)⟩,⟨Z2459,Z5974,Z2459,Z2459⟩,⟨Z3378,Z6852,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,Z7412,(R u1 Z44 1)⟩,⟨(R Z914 u84 84),(R Z5145 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1919 u69 69) u109 109),(R (R (R Z5616 u32 32) u96 96) u127 127),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2738,(R Z6164 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z336 7),Z3862,Z7791,(R u7 Z336 7)⟩,⟨Z1114,(R (R Z5245 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2151,Z5750,Z2151,Z2151⟩,⟨(R u57 Z2943 57),Z6370,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4919 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1381,Z5383,Z1381,Z1381⟩,⟨Z2308,Z5841,Z2308,Z2308⟩,⟨(R u126 Z3197 126),Z6640,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z719 7),Z5045,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R (R Z5487 u109 109) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),Z6014,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3430,Z6948,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3739,(R Z7510 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z969 u87 87),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1968,(R (R Z5632 u32 32) u96 96),Z1968,Z1968⟩,⟨(R u126 Z2812 126),Z6220,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z387,Z3885,Z387,Z387⟩,⟨(R u7 Z1149 7),Z5298,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,(R Z5775 u117 117),Z2198,Z2198⟩,⟨(R u121 Z2960 121),Z6416,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4958 u109 109),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R Z5413 u117 117),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R u62 Z2367 62),(R (R Z5865 u117 117) u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3230,(R Z6688 u104 104),Z3230,Z3230⟩⟩,⟨⟨Z758,(R (R Z5069 u84 84) u117 117),Z758,Z758⟩,⟨(R u100 Z1749 100),(R (R (R (R Z5517 u32 32) u93 93) u96 96) u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2585,Z6046,Z2585,Z2585⟩,⟨Z3495,(R Z7032 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z268,Z3780,Z7615,Z268⟩,⟨(R u28 Z987 28),(R (R Z5186 u84 84) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1996 7),(R (R Z5650 u32 32) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2842,(R Z6274 u104 104),Z2842,Z2842⟩⟩,⟨⟨Z440,(R (R Z4446 u32 32) u96 96),Z440,Z440⟩,⟨(R u57 Z1242 57),Z5321,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,Z5796,Z2238,Z2238⟩,⟨(R u57 Z3021 57),Z6480,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R (R Z4988 u32 32) u96 96),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u62 Z1519 62),(R (R Z5434 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2409,Z5910,Z2409,Z2409⟩,⟨Z3326,Z6761,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1791 u3 3),(R (R (R Z5562 u93 93) u109 109) u117 117),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2635,Z6080,Z2635,Z2635⟩,⟨Z3550,Z7204,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3583,Z7226,(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z5095 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1797 100),(R Z5575 u93 93),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2658,Z6090,Z2658,Z2658⟩⟩,⟨⟨Z287,Z3789,(R Z7628 u116 116),Z287⟩,⟨Z1025,(R (R Z5191 u84 84) u127 127),Z1025,Z1025⟩,⟨(R u71 Z2021 71),Z5711,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6288 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z469 76),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1276 121),(R (R (R Z5327 u32 32) u93 93) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,(R Z5801 u127 127),Z2243,Z2243⟩,⟨(R u57 Z3032 57),Z6508,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z653,(R Z5004 u109 109),Z653,Z653⟩,⟨(R (R Z1547 u93 93) u96 96),(R (R (R Z5439 u32 32) u96 96) u117 117),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨Z2432,Z5942,Z2432,Z2432⟩,⟨Z3341,Z6803,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,(R Z7305 u116 116),(R u65 Z33 65)⟩,⟨Z887,(R (R (R Z5121 u32 32) u84 84) u96 96),Z887,Z887⟩,⟨Z1876,(R (R Z5605 u32 32) u96 96),Z1876,Z1876⟩,⟨Z2681,Z6134,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z316 7),Z3831,(R Z7728 u116 116),(R u7 Z316 7)⟩,⟨Z1080,(R (R (R Z5222 u32 32) u93 93) u96 96),Z1080,Z1080⟩,⟨(R u57 Z2095 57),(R Z5737 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2913,Z6340,Z2913,Z2913⟩⟩,⟨⟨Z493,(R Z4904 u84 84),Z493,Z493⟩,⟨Z1341,Z5363,Z1341,Z1341⟩,⟨(R u100 Z2282 100),(R Z5826 u109 109),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6596 u116 116),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z700,(R Z5021 u109 109),Z700,Z700⟩,⟨(R u1 Z1663 1),Z5471,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2477 u64 64),Z5984,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3386,(R Z6874 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R Z7472 u116 116),(R u65 Z65 65)⟩,⟨Z926,(R Z5152 u84 84),Z926,Z926⟩,⟨Z1924,(R (R (R Z5621 u32 32) u96 96) u117 117),Z1924,Z1924⟩,⟨(R u62 Z2774 62),Z6176,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z341 7),Z3874,(R Z7828 u116 116),(R u7 Z341 7)⟩,⟨Z1127,Z5265,Z1127,Z1127⟩,⟨Z2162,Z5758,Z2162,Z2162⟩,⟨(R u121 Z2949 121),(R Z6382 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4939 u32 32) u96 96),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1389 u92 92),(R (R Z5396 u109 109) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2319,Z5850,Z2319,Z2319⟩,⟨(R u126 Z3202 126),(R Z6656 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z5052 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1706,(R Z5502 u127 127),Z1706,Z1706⟩,⟨(R u121 Z2542 121),(R Z6024 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3449,Z6978,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u36 36),Z3754,(R Z7562 u116 116),(R (R (R Z165 u3 3) u12 12) u36 36)⟩,⟨(R u28 Z975 28),(R (R Z5174 u84 84) u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1975,(R (R (R Z5639 u32 32) u96 96) u117 117),Z1975,Z1975⟩,⟨Z2825,Z6236,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z404 1),(R Z4154 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1205,Z5304,Z1205,Z1205⟩,⟨Z2208,Z5781,Z2208,Z2208⟩,⟨Z2965,Z6440,Z2965,Z2965⟩⟩,⟨⟨Z605,(R Z4968 u93 93),Z605,Z605⟩,⟨Z1459,(R Z5420 u93 93),Z1459,Z1459⟩,⟨(R u126 Z2391 126),(R (R Z5871 u117 117) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 Z3301 126),(R Z6696 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R (R Z5075 u32 32) u84 84) u96 96),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u100 Z1754 100),(R Z5537 u93 93),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2610 u116 116),Z6056,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3517,Z7098,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,Z7258,(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z5100 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R (R Z5581 u93 93) u117 117),Z1817,Z1817⟩,⟨(R Z2662 u116 116),Z6100,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z291,Z3800,Z7639,Z291⟩,⟨Z1044,(R (R Z5195 u32 32) u96 96),Z1044,Z1044⟩,⟨Z2038,Z5715,Z2038,Z2038⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6300,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z476,Z4582,Z476,Z476⟩,⟨(R u28 Z1291 28),(R Z5338 u93 93),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2269,Z5809,Z2269,Z2269⟩,⟨(R u121 Z3058 121),Z6524,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z663,(R Z5008 u117 117),Z663,Z663⟩,⟨Z1568,Z5454,Z1568,Z1568⟩,⟨(R (R Z2450 u109 109) u127 127),Z5960,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3355,Z6809,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,Z7350,(R u1 Z37 1)⟩,⟨Z907,(R (R (R Z5125 u32 32) u84 84) u96 96),Z907,Z907⟩,⟨Z1888,(R (R (R Z5609 u32 32) u96 96) u109 109),Z1888,Z1888⟩,⟨Z2722,Z6146,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z322 71),Z3839,(R Z7732 u116 116),(R u71 Z322 71)⟩,⟨Z1088,(R (R Z5237 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u121 Z2119 121),Z5741,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2928 u104 104),Z6350,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R Z4910 u84 84),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u28 Z1350 28),Z5370,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R (R Z5832 u109 109) u117 117),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6610 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z704,(R Z5034 u109 109),Z704,Z704⟩,⟨(R u1 Z1675 1),Z5476,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2501 u104 104),Z5998,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3413,Z6903,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R (R Z7481 u104 104) u116 116),(R u65 Z69 65)⟩,⟨(R Z942 u3 3),(R (R Z5156 u84 84) u127 127),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1928,(R (R (R Z5625 u32 32) u96 96) u109 109),Z1928,Z1928⟩,⟨(R u62 Z2783 62),Z6188,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z361 71),Z3878,(R (R Z7835 u104 104) u116 116),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),Z5274,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2186,Z5768,Z2186,Z2186⟩,⟨(R u121 Z2953 121),Z6392,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z583 76),Z4945,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1393,(R Z5404 u117 117),Z1393,Z1393⟩,⟨(R u62 Z2354 62),Z5855,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3206 126),Z6672,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z5056 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1735 u36 36),(R (R (R Z5510 u32 32) u93 93) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2561,Z6032,Z2561,Z2561⟩,⟨Z3470,(R Z6990 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3759,Z7585,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z979 28),(R (R Z5179 u84 84) u117 117),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1984 7),(R (R (R Z5643 u32 32) u96 96) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2829,Z6248,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4318 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z5310,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2220,Z5786,Z2220,Z2220⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6460,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z618,(R (R Z4980 u32 32) u96 96),Z618,Z618⟩,⟨Z1470,(R Z5425 u93 93),Z1470,Z1470⟩,⟨Z2401,Z5879,Z2401,Z2401⟩,⟨Z3317,(R Z6712 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z795 76),(R Z5081 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1758,(R (R Z5543 u93 93) u109 109),Z1758,Z1758⟩,⟨Z2619,Z6066,Z2619,Z2619⟩,⟨Z3524,(R Z7156 u116 116),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3609,Z7264,(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R (R Z5110 u84 84) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1859 100),(R (R Z5586 u93 93) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2667,Z6112,Z2667,Z2667⟩⟩,⟨⟨(R Z295 u69 69),Z3806,(R (R Z7680 u104 104) u116 116),(R Z295 u69 69)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5205,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R Z2053 u36 36),(R Z5725 u109 109),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2885,Z6318,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z480 76),Z4603,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1313,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1313,Z1313⟩,⟨(R u100 Z2273 100),(R Z5815 u127 127),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u28 Z3080 28),Z6532,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z679,(R Z5013 u109 109),Z679,Z679⟩,⟨(R Z1577 u32 32),Z5458,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2454,Z5968,Z2454,Z2454⟩,⟨Z3373,Z6830,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R (R Z7390 u104 104) u116 116),(R u1 Z41 1)⟩,⟨(R Z911 u84 84),(R Z5141 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1897,(R (R (R Z5613 u32 32) u96 96) u117 117),Z1897,Z1897⟩,⟨Z2731,Z6154,Z2731,Z2731⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z3859,Z7783,(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨Z1105,(R (R Z5241 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2136,(R Z5746 u127 127),Z2136,Z2136⟩,⟨(R u57 Z2939 57),Z6360,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4915 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1359,Z5380,Z1359,Z1359⟩,⟨Z2299,(R (R Z5837 u109 109) u127 127),Z2299,Z2299⟩,⟨(R u62 Z3193 62),Z6632,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z713 7),Z5039,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),(R Z5482 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2505 u104 104),Z6008,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3425,Z6942,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3735,(R Z7499 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5163 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1948,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1948,Z1948⟩,⟨(R u62 Z2790 62),Z6212,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z366 71),Z3882,(R (R Z7844 u104 104) u116 116),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),Z5278,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2190,Z5772,Z2190,Z2190⟩,⟨(R u121 Z2957 121),Z6400,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z4953 u32 32) u96 96),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 Z1409 28),Z5410,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 Z2362 62),Z5860,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3210 126),(R Z6680 u104 104),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,(R (R (R Z5514 u32 32) u93 93) u96 96),Z1743,Z1743⟩,⟨Z2581,Z6040,Z2581,Z2581⟩,⟨Z3488,(R Z7025 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z247,Z3775,(R Z7603 u116 116),Z247⟩,⟨(R u28 Z984 28),(R (R Z5183 u84 84) u117 117),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1992 7),(R (R (R Z5647 u32 32) u96 96) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2837,Z6264,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4430 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),Z5317,(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨Z2233,(R Z5793 u109 109),Z2233,Z2233⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6474 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z625,(R (R Z4984 u32 32) u96 96),Z625,Z625⟩,⟨(R u62 Z1509 62),(R (R Z5430 u93 93) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2405,Z5898,Z2405,Z2405⟩,⟨Z3321,(R Z6726 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z811,(R Z5086 u84 84),Z811,Z811⟩,⟨(R (R Z1787 u3 3) u36 36),(R (R Z5558 u93 93) u127 127),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2630,Z6074,Z2630,Z2630⟩,⟨Z3534,Z7193,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R (R Z7285 u104 104) u116 116),(R u65 Z26 65)⟩,⟨Z877,(R (R (R Z5117 u32 32) u84 84) u96 96),Z877,Z877⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z5601 u32 32) u96 96),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2673,Z6120,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z304 7),Z3827,(R Z7703 u116 116),(R u7 Z304 7)⟩,⟨Z1076,Z5212,Z1076,Z1076⟩,⟨Z2083,Z5733,Z2083,Z2083⟩,⟨(R Z2899 u64 64),(R Z6330 u104 104),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z484,Z4666,Z484,Z484⟩,⟨(R Z1337 u92 92),(R (R (R Z5348 u32 32) u96 96) u117 117),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z5820 u109 109),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R Z3118 u116 116),(R Z6584 u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z687,(R Z5017 u117 117),Z687,Z687⟩,⟨(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127),(R Z5463 u127 127),(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127)⟩,⟨Z2461,Z5976,Z2461,Z2461⟩,⟨Z3380,(R Z6854 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,Z7414,(R u1 Z45 1)⟩,⟨(R Z916 u84 84),(R Z5146 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R (R Z5617 u32 32) u96 96) u109 109),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2740,Z6168,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z337 7),Z3863,(R Z7792 u116 116),(R u7 Z337 7)⟩,⟨Z1116,(R (R (R Z5246 u32 32) u96 96) u127 127),Z1116,Z1116⟩,⟨Z2154,(R Z5753 u109 109),Z2154,Z2154⟩,⟨(R u57 Z2945 57),Z6374,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z535,Z4921,Z535,Z535⟩,⟨Z1384,(R Z5386 u117 117),Z1384,Z1384⟩,⟨Z2310,(R Z5842 u127 127),Z2310,Z2310⟩,⟨(R u126 Z3198 126),Z6644,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5047 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),Z5488,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),Z6016,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3441,Z6950,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z141,Z3741,Z7513,Z141⟩,⟨Z971,(R (R Z5170 u84 84) u109 109),Z971,Z971⟩,⟨(R Z1971 u104 104),(R (R (R Z5634 u32 32) u96 96) u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z2813 126),Z6224,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4086,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,(R Z5299 u117 117),Z1182,Z1182⟩,⟨Z2200,Z5776,Z2200,Z2200⟩,⟨(R u121 Z2961 121),Z6424,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4959,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1449,(R (R Z5414 u117 117) u127 127),Z1449,Z1449⟩,⟨(R u62 Z2368 62),Z5866,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3231,Z6690,Z3231,Z3231⟩⟩,⟨⟨Z773,(R Z5070 u84 84),Z773,Z773⟩,⟨(R u100 Z1750 100),(R (R (R Z5518 u32 32) u93 93) u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2586,Z6048,Z2586,Z2586⟩,⟨Z3498,(R Z7036 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z269,Z3782,(R Z7621 u116 116),Z269⟩,⟨(R u28 Z988 28),(R (R Z5187 u84 84) u117 117),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1997 7),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2849,(R Z6276 u104 104),Z2849,Z2849⟩⟩,⟨⟨Z459,(R (R Z4450 u32 32) u96 96),Z459,Z459⟩,⟨(R u57 Z1248 57),Z5322,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2239,Z5797,Z2239,Z2239⟩,⟨(R u57 Z3022 57),Z6484,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R (R Z4989 u32 32) u96 96),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨(R u62 Z1520 62),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2413,Z5918,Z2413,Z2413⟩,⟨Z3328,Z6775,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z821 1),(R Z5091 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u100 Z1792 100),(R (R Z5563 u93 93) u109 109),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2637,(R Z6082 u104 104),Z2637,Z2637⟩,⟨Z3566,Z7216,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3585,Z7227,(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z5096 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1799 100),(R (R Z5577 u93 93) u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2659,Z6092,Z2659,Z2659⟩⟩,⟨⟨Z288,Z3793,(R Z7630 u116 116),Z288⟩,⟨Z1027,(R (R Z5192 u84 84) u127 127),Z1027,Z1027⟩,⟨(R u71 Z2022 71),Z5712,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6292,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z470 76),Z4554,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1277 121),(R Z5333 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,Z5804,Z2245,Z2245⟩,⟨(R u121 Z3046 121),Z6512,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z654,Z5005,Z654,Z654⟩,⟨Z1553,(R (R Z5440 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2434,Z5954,Z2434,Z2434⟩,⟨Z3351,(R Z6804 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3645,Z7328,(R (R u65 Z34 65) u69 69)⟩,⟨Z895,(R (R (R Z5122 u32 32) u84 84) u96 96),Z895,Z895⟩,⟨Z1877,(R (R Z5606 u32 32) u96 96),Z1877,Z1877⟩,⟨Z2684,Z6136,Z2684,Z2684⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3833,Z7729,(R u7 (R Z317 u3 3) 7)⟩,⟨Z1081,(R Z5224 u93 93),Z1081,Z1081⟩,⟨(R u57 Z2099 57),Z5738,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z6342 u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z4905 u84 84),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u28 Z1346 28),(R Z5365 u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R (R Z5828 u109 109) u117 117),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨Z3124,Z6600,Z3124,Z3124⟩⟩,⟨⟨Z701,(R Z5029 u109 109),Z701,Z701⟩,⟨(R u1 Z1666 1),(R Z5472 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2480 u64 64),Z5988,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3388,Z6878,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,Z7475,(R u65 Z66 65)⟩,⟨(R Z938 u3 3),(R (R Z5153 u84 84) u117 117),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1925,(R (R Z5622 u32 32) u96 96),Z1925,Z1925⟩,⟨(R u62 Z2777 62),Z6178,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z342 7),Z3875,(R Z7830 u116 116),(R u7 Z342 7)⟩,⟨Z1128,Z5266,Z1128,Z1128⟩,⟨Z2171,Z5759,Z2171,Z2171⟩,⟨(R u121 Z2950 121),(R Z6384 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4941,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1390 u92 92),(R Z5399 u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2320,(R Z5851 u127 127),Z2320,Z2320⟩,⟨(R u126 Z3203 126),Z6660,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5053 u117 117) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,(R Z5503 u117 117),Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z6026,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3456,(R Z6980 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u36 36),Z3755,Z7574,(R (R (R Z166 u3 3) u12 12) u36 36)⟩,⟨Z976,(R Z5176 u84 84),Z976,Z976⟩,⟨(R Z1976 u104 104),(R (R Z5640 u32 32) u96 96),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2826,Z6238,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z405 1),(R Z4162 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1206 u32 32),Z5305,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2210,(R Z5782 u127 127),Z2210,Z2210⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6444 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z606,(R (R Z4971 u93 93) u109 109),Z606,Z606⟩,⟨Z1461,(R Z5422 u93 93),Z1461,Z1461⟩,⟨(R u126 Z2393 126),(R Z5872 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3302 126),(R Z6702 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z785 76),(R Z5077 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1755,(R (R Z5538 u93 93) u117 117),Z1755,Z1755⟩,⟨Z2611,Z6057,Z2611,Z2611⟩,⟨Z3519,(R Z7105 u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3594,Z7261,(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R Z5101 u84 84) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1846 100),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2663 u116 116),Z6104,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z292,Z3801,Z7640,Z292⟩,⟨Z1046,Z5197,Z1046,Z1046⟩,⟨Z2044,(R Z5716 u127 127),Z2044,Z2044⟩,⟨Z2878,Z6304,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z477 76),Z4594,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1299 28),(R (R Z5341 u32 32) u96 96),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u100 Z2270 100),(R Z5810 u127 127),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z3059 121),(R Z6527 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z667,Z5009,Z667,Z667⟩,⟨Z1569,Z5455,Z1569,Z1569⟩,⟨(R (R Z2451 u109 109) u127 127),Z5962,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3357,Z6814,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,(R Z7351 u116 116),(R u1 Z38 1)⟩,⟨Z908,(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),Z908,Z908⟩,⟨Z1893,(R (R Z5610 u32 32) u96 96),Z1893,Z1893⟩,⟨Z2723,Z6148,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z327 71),Z3840,Z7778,(R u71 Z327 71)⟩,⟨Z1098,(R (R Z5238 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u121 Z2123 121),(R Z5743 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2929 u104 104) u116 116),Z6352,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4911 u84 84),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1352,Z5373,Z1352,Z1352⟩,⟨(R u76 Z2287 76),(R (R Z5833 u109 109) u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6618,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z705,(R (R Z5035 u109 109) u127 127),Z705,Z705⟩,⟨(R u1 Z1677 1),Z5479,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2502 u104 104),Z6002,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3417,Z6905,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R Z7484 u116 116),(R u65 Z70 65)⟩,⟨(R Z943 u3 3),(R Z5158 u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1931,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1931,Z1931⟩,⟨(R u62 Z2786 62),Z6192,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z362 71),Z3879,Z7837,(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),Z5275,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2187,Z5769,Z2187,Z2187⟩,⟨(R u121 Z2954 121),(R Z6394 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z585 76),Z4946,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1396 28),Z5405,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 Z2356 62),(R Z5856 u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3207 126),(R Z6674 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z5057 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1739 100),(R (R (R Z5511 u32 32) u93 93) u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2572,Z6034,Z2572,Z2572⟩,⟨Z3471,Z6991,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3760,(R Z7586 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z980,(R Z5180 u84 84),Z980,Z980⟩,⟨(R u7 Z1986 7),(R (R Z5644 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2830,Z6252,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4319 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R Z5312 u127 127),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨Z2222,(R Z5788 u127 127),Z2222,Z2222⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6464,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z620,(R (R Z4981 u32 32) u96 96),Z620,Z620⟩,⟨Z1472,(R Z5426 u93 93),Z1472,Z1472⟩,⟨Z2402,Z5886,Z2402,Z2402⟩,⟨Z3318,Z6717,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z797 76),(R Z5082 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1763,(R Z5549 u93 93),Z1763,Z1763⟩,⟨Z2620,Z6068,Z2620,Z2620⟩,⟨Z3525,(R Z7161 u116 116),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3610,(R Z7276 u116 116),(R u65 Z22 65)⟩,⟨Z859,(R (R Z5113 u84 84) u93 93),Z859,Z859⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R Z5598 u32 32) u96 96),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2668,Z6114,Z2668,Z2668⟩⟩,⟨⟨(R Z296 u69 69),Z3823,Z7697,(R Z296 u69 69)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5206,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2054,(R Z5730 u109 109),Z2054,Z2054⟩,⟨Z2888,Z6322,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z481 76),Z4614,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1322,(R (R Z5345 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2274,(R Z5816 u127 127),Z2274,Z2274⟩,⟨(R u28 Z3081 28),Z6572,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z680,Z5014,Z680,Z680⟩,⟨(R Z1578 u32 32),Z5459,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2455,Z5970,Z2455,Z2455⟩,⟨Z3375,Z6835,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,Z7392,(R u1 Z42 1)⟩,⟨(R Z912 u84 84),(R Z5142 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1898,(R (R Z5614 u32 32) u96 96),Z1898,Z1898⟩,⟨Z2732,Z6158,Z2732,Z2732⟩⟩,⟨⟨Z334,Z3860,(R Z7787 u104 104),Z334⟩,⟨Z1108,(R (R (R Z5243 u32 32) u96 96) u117 117),Z1108,Z1108⟩,⟨Z2138,(R Z5747 u117 117),Z2138,Z2138⟩,⟨(R u57 Z2940 57),Z6366,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4916 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1360,(R Z5381 u127 127),Z1360,Z1360⟩,⟨Z2304,Z5838,Z2304,Z2304⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6634 u104 104),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z5040,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),(R Z5483 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2506 u104 104),(R Z6010 u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3427,(R Z6944 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3737,Z7503,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z967 u84 84),(R (R Z5164 u84 84) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1949,(R (R (R Z5630 u32 32) u96 96) u109 109),Z1949,Z1949⟩,⟨(R u62 Z2792 62),(R Z6214 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z368 71),Z3883,(R Z7849 u116 116),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),(R Z5284 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2194,(R Z5773 u127 127),Z2194,Z2194⟩,⟨(R u121 Z2958 121),Z6404,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z594 76),Z4955,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),(R Z5411 u127 127),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨(R u62 Z2364 62),(R Z5863 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3228,(R (R Z6682 u104 104) u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u71 Z751 71),(R Z5062 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,(R (R (R Z5515 u32 32) u93 93) u96 96),Z1744,Z1744⟩,⟨Z2582,Z6042,Z2582,Z2582⟩,⟨Z3489,(R (R Z7029 u104 104) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z259,Z3776,Z7604,Z259⟩,⟨(R u28 Z985 28),(R Z5184 u84 84),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1993 7),(R (R (R Z5648 u32 32) u96 96) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2839,Z6268,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4434 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,Z5318,Z1235,Z1235⟩,⟨Z2236,(R Z5794 u109 109),Z2236,Z2236⟩,⟨(R u57 Z3019 57),(R Z6476 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z626,(R (R Z4985 u32 32) u96 96),Z626,Z626⟩,⟨(R u62 Z1510 62),(R (R Z5432 u32 32) u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2407,Z5902,Z2407,Z2407⟩,⟨Z3322,Z6727,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5087 u84 84) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1788 u3 3) u36 36),(R (R Z5559 u93 93) u109 109),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2632,Z6076,Z2632,Z2632⟩,⟨Z3545,(R Z7200 u116 116),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,Z7287,(R u65 Z27 65)⟩,⟨Z879,(R (R (R Z5118 u32 32) u84 84) u96 96),Z879,Z879⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R Z5602 u32 32) u96 96),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2675,Z6122,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z306 7),Z3828,(R Z7716 u116 116),(R u7 Z306 7)⟩,⟨Z1077,Z5216,Z1077,Z1077⟩,⟨(R u57 Z2086 57),(R Z5734 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2900 u64 64),(R Z6332 u104 104),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z485,Z4702,Z485,Z485⟩,⟨(R Z1338 u92 92),(R (R Z5349 u32 32) u96 96),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u76 Z2278 76),(R Z5821 u109 109),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6586,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z689,Z5018,Z689,Z689⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z5466,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨Z2463,Z5978,Z2463,Z2463⟩,⟨Z3382,Z6860,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,Z7419,(R u65 Z62 65)⟩,⟨Z917,(R Z5148 u84 84),Z917,Z917⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R Z5618 u32 32) u96 96),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨Z2741,Z6170,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z338 7),Z3866,(R Z7821 u116 116),(R u7 Z338 7)⟩,⟨Z1119,Z5258,Z1119,Z1119⟩,⟨Z2157,Z5754,Z2157,Z2157⟩,⟨(R u57 Z2946 57),Z6376,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z545,(R (R Z4924 u32 32) u96 96),Z545,Z545⟩,⟨Z1385,(R Z5389 u127 127),Z1385,Z1385⟩,⟨Z2313,Z5845,Z2313,Z2313⟩,⟨(R u126 Z3199 126),(R Z6648 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z722 7),Z5048,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),Z5492,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),Z6018,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3443,Z6955,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z3750,Z7518,(R (R Z162 u3 3) u12 12)⟩,⟨(R u28 Z972 28),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1972 u104 104),(R (R Z5636 u32 32) u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z2815 126),(R Z6228 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4138 u32 32) u84 84) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1189,Z5300,Z1189,Z1189⟩,⟨Z2202,Z5777,Z2202,Z2202⟩,⟨(R u121 Z2962 121),Z6428,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4960,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1450,Z5415,Z1450,Z1450⟩,⟨(R u126 Z2386 126),(R Z5867 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R Z3232 u64 64),Z6692,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5071 u84 84),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u100 Z1751 100),(R (R (R Z5519 u32 32) u93 93) u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2605,Z6050,Z2605,Z2605⟩,⟨Z3501,(R Z7051 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z270,Z3784,Z7622,Z270⟩,⟨Z989,(R (R Z5188 u84 84) u117 117),Z989,Z989⟩,⟨(R u71 Z2016 71),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2850,Z6278,Z2850,Z2850⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4454 u32 32) u96 96) u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1265 121),Z5324,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2240,(R Z5798 u117 117),Z2240,Z2240⟩,⟨(R u57 Z3029 57),(R Z6488 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z4990 u32 32) u96 96) u127 127),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u126 Z1544 126),(R (R Z5436 u32 32) u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2423,Z5926,Z2423,Z2423⟩,⟨Z3333,Z6789,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z823 1),(R Z5092 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1793 100),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2652,(R Z6084 u104 104),Z2652,Z2652⟩,⟨Z3568,Z7223,Z3568,Z3568⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44476 ok44476)
