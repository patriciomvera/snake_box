import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s35915 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 10846892702916925472774) (lf 981870486713860124) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 50032947060803) (lf 8412634134196832010298) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315497005) (lf 104464611000356) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046286980775231620) (lf 1026915282100977708) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 8486484144393913319452) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 8486529204579442917448) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583272) (lf 127556905664586) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 47830836387863) (lf 13422878792) (lf 47830836387863) (lf 47830836387863)) (node (lf 16644571321) (lf 1026940568519524392) (lf 16644571321) (lf 16644571321)) (node (lf 6241869901) (lf 139654620758136) (lf 6241869901) (lf 6241869901)) (node (lf 3244303) (lf 828750302701420570) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 85767678558232) (lf 6375612447) (lf 6375612447)) (node (lf 7121298999747529801888) (lf 864793387331960884) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029942616103) (lf 9395798028) (lf 61029942616103) (lf 61029942616103)) (lf 3260743))) (node (node (node (lf 1597603) (lf 119852807421963) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 864776894657495068) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 119859250413626) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 118758396592166) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695919) (lf 116553870114827) (lf 1695919) (lf 1695919)) (node (lf 35737416622121) (lf 94563771711528) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400518164) (lf 8412697194487219961932) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1007709) (lf 7305604284502109274124) (lf 1007709) (lf 1007709))) (node (node (lf 85231410240267290920763402) (lf 1144026464598868044) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844155546) (lf 1116987273641361452) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 17114587295) (lf 16443375696) (lf 17114587295) (lf 17114587295)) (node (lf 3375389) (lf 6494001601647080685604) (lf 3375389) (lf 3375389))) (node (node (lf 8191210140627843104918) (lf 954857684640038936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55530505150531) (lf 1026930672914726964) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608413863) (lf 114359142055956) (lf 128108608413863) (lf 128108608413863)) (lf 3539285))) (node (node (node (lf 581639) (lf 954848891969896476) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 102265050841116) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 954868679890862144) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 114361021104176) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 864793387331960843) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 864793387331960872) (lf 3557187619) (lf 3557187619)) (node (lf 66526426882133) (lf 9371927890719907987540) (lf 66526426882133) (lf 66526426882133)) (node (lf 115457101795695841518534718) (lf 1044936278015803404) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8043618172539877081226) (lf 136348502523990) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405487) (lf 105564659515436) (lf 106115691405487) (lf 106115691405487)) (node (lf 140752388227232) (lf 792714906532446228) (lf 140752388227232) (lf 140752388227232)) (node (lf 3375405) (lf 828759099868315690) (lf 3375405) (lf 3375405))) (node (node (lf 2617548835) (lf 105558888153112) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 14227767348) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500754985) (lf 118757322850326) (lf 66527500754985) (lf 66527500754985)) (lf 3342691))) (node (node (node (lf 81000833945388945089052676) (lf 126453166161960) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 8412634117704157593628) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513254010252525584) (lf 918844280918343752) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2007253) (lf 118760007204926) (lf 2007253) (lf 2007253))) (node (node (lf 29139004465171) (lf 1116994971229945914) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819308695) (lf 13422362664) (lf 12819308695) (lf 12819308695)) (node (lf 1794139) (lf 15435874390) (lf 1794139) (lf 1794139)) (node (lf 2105537) (lf 101165002424340) (lf 2105537) (lf 2105537))) (node (node (lf 86322065875085) (lf 1144039659006836836) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 116559775957036) (lf 1581121) (lf 1581121)) (node (lf 59930430971941) (lf 134705745166440) (lf 59930430971941) (lf 59930430971941)) (node (lf 3391803) (lf 1044949475108126800) (lf 3391803) (lf 3391803))) (node (node (lf 29140078370853) (lf 125351037157400) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852101) (lf 15435874356) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040960227) (lf 90170691190816) (lf 16040960227) (lf 16040960227)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 1144000075715117084) (lf 15503515811) (lf 15503515811)) (node (lf 120410282221763) (lf 9371864826031473524794) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676941) (lf 114360215797796) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187975) (lf 11543830572) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 8486529180390187106332) (lf 11879702699) (lf 11879702699)) (node (lf 981901281160872082) (lf 126457259802696) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136905775325369) (lf 130855843250256) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10671546515) (lf 1144024265575612488) (lf 10671546515) (lf 10671546515)) (node (lf 32439015923739) (lf 1144039658134208552) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241755165) (lf 16442982432) (lf 6241755165) (lf 6241755165)) (node (lf 3162391) (lf 8560027925209495666714) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 1116978477548142616) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933327044768) (lf 981886979388424244) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 65428391780423) (lf 118756651761676) (lf 65428391780423) (lf 65428391780423)) (lf 3195211))) (node (node (node (lf 2483134469) (lf 139647037456408) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 85767678754844) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082829) (lf 9150611983537613340730) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007735) (lf 96768432144426) (lf 1007735) (lf 1007735))) (node (node (lf 3288473613) (lf 119852807651339) (lf 3288473613) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 1116987273641295912) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134154714497172) (lf 125358016593996) (lf 134154714497172) (lf 134154714497172)) (node (lf 2105581) (lf 8781343810401557757964) (lf 2105581) (lf 2105581))) (node (node (lf 102815008792731) (lf 981901273039798283) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107373) (lf 7822257251347178405932) (lf 12685107373) (lf 12685107373)) (node (lf 17248805081) (lf 16443621486) (lf 17248805081) (lf 17248805081)) (node (lf 3522845) (lf 7453250307880231714852) (lf 3522845) (lf 3522845))) (node (node (lf 35736342732817) (lf 112155286732824) (lf 35736342732817) (lf 35736342732817)) (node (lf 42336097181701) (lf 1144024264971190324) (lf 42336097181701) (lf 42336097181701)) (node (lf 135805726941351) (lf 130851816718356) (lf 135805726941351) (lf 135805726941351)) (lf 3178841))) (node (node (node (lf 1138699) (lf 1026906483658555403) (lf 1138699) (lf 1138699)) (node (lf 11068262641749675245580) (lf 8412580074508629049372) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448519) (lf 12885606464) (lf 14027448519) (lf 14027448519)) (node (lf 2023635) (lf 12752191550) (lf 2023635) (lf 2023635))) (node (node (lf 5570224147) (lf 918836583665713163) (lf 5570224147) (lf 5570224147)) (node (lf 1466531) (lf 1026922976333217832) (lf 1466531) (lf 1466531)) (node (lf 66526426882073) (lf 126458065109076) (lf 66526426882073) (lf 66526426882073)) (node (lf 140204310257855) (lf 8560199054298754662412) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 15944730714125) (lf 1026940568519524363) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575583) (lf 900814489246040108) (lf 12953575583) (lf 12953575583)) (node (lf 13060754226330580041762) (lf 1103496267847827476) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3506477) (lf 972878686393663536) (lf 3506477) (lf 3506477))) (node (node (lf 11476967587) (lf 109956934729752) (lf 11476967587) (lf 11476967587)) (node (lf 927851487757353094) (lf 125351037157428) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 57731139051561) (lf 90170288537626) (lf 57731139051561) (lf 57731139051561)) (lf 3457381))) (node (node (node (lf 112709673787525) (lf 136348502523944) (lf 112709673787525) (lf 112709673787525)) (node (lf 6936768500368374268044) (lf 9371864809538799108124) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027432137) (lf 112163608428616) (lf 14027432137) (lf 14027432137)) (node (lf 8121147479) (lf 13556596804) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801155093) (lf 954868679756480523) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819259559) (lf 13690830888) (lf 12819259559) (lf 12819259559)) (node (lf 104576584825608357357895706) (lf 17046683734) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326211) (lf 1044936278552674324) (lf 3326211) (lf 3326211))) (node (node (lf 103914654638229) (lf 16643981319) (lf 103914654638229) (lf 103914654638229)) (node (lf 175926222913568) (lf 1116987273641639980) (lf 175926222913568) (lf 175926222913568)) (node (lf 107598678076773038304280612) (lf 1103509466550960216) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211583) (lf 1044943972181000260) (lf 3211583) (lf 3211583))) (node (node (lf 55528894341157) (lf 14630469656) (lf 55528894341157) (lf 55528894341157)) (node (lf 99135754527527676485877828) (lf 1144050653250650164) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040878283) (lf 104464342564896) (lf 16040878283) (lf 16040878283)) (lf 3473785)))) (node (node (node (node (lf 1204359) (lf 85770966892568) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 7527046286976412385308) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698537163) (lf 116560715481146) (lf 14698537163) (lf 14698537163)) (node (lf 69826438291535) (lf 93469628776486) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302667) (lf 102263641554996) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 136349911810076) (lf 11745452199) (lf 11745452199)) (node (lf 51133264076869) (lf 8043735291414593568844) (lf 51133264076869) (lf 51133264076869)) (node (lf 9445854497302812360920) (lf 127558247841886) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 48930482233367) (lf 112159514869836) (lf 48930482233367) (lf 48930482233367)) (node (lf 11585104749883086422042) (lf 1144050653250650152) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364418591) (lf 16443113520) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326231) (lf 999900282681540634) (lf 3326231) (lf 3326231))) (node (node (lf 12819112095) (lf 112155286634520) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 1144016568389681204) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 87970862596116) (lf 131407277777123) (lf 131407277777123)) (lf 3178833))) (node (node (node (lf 4630814725) (lf 85765396856839) (lf 4630814725) (lf 4630814725)) (node (lf 12550791339) (lf 10469408796) (lf 12550791339) (lf 12550791339)) (node (lf 1062963875027697804) (lf 9372062984415078187066) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1007715) (lf 108863060230186) (lf 1007715) (lf 1007715))) (node (node (lf 5436219409) (lf 425991) (lf 5436219409) (lf 5436219409)) (node (lf 864788446912544912) (lf 112155286732840) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106488855) (lf 139651667968076) (lf 48934106488855) (lf 48934106488855)) (node (lf 1941693) (lf 8560027917512914272268) (lf 1941693) (lf 1941693))) (node (node (lf 120409073885339) (lf 1117009265149542484) (lf 120409073885339) (lf 120409073885339)) (node (lf 12684992669) (lf 9150422824656682041388) (lf 12684992669) (lf 12684992669)) (node (lf 17248805025) (lf 1103478675124649996) (lf 17248805025) (lf 17248805025)) (node (lf 3211559) (lf 792723698934480932) (lf 3211559) (lf 3211559))) (node (node (lf 106113677910173) (lf 426008) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681079912863791333380) (lf 1026932871938015284) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 91269531746326) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440987))) (node (node (node (lf 614411) (lf 94567328481320) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 7822320292945868685340) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 9150566950839874437184) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 13960151120) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 102260353220619) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461703204) (lf 954868679756480552) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526426767385) (lf 9372062998708729348180) (lf 66526426767385) (lf 66526426767385)) (node (lf 1153061708849987774) (lf 828750302298767380) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10477894764999764770828) (lf 1144034160575987723) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819325103) (lf 7822338316140471222316) (lf 12819325103) (lf 12819325103)) (node (lf 15369789603) (lf 1103509462390210586) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 8191246178216592326704) (lf 3244337) (lf 3244337))) (node (node (lf 12013854883) (lf 1026932871938015256) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 139646433148980) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835915977) (lf 12349292570) (lf 136904835915977) (lf 136904835915977)) (lf 3408231))) (node (node (node (lf 95118293049477) (lf 837764092583575563) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 116558702215196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 941365585509941392) (lf 8412670170690432434248) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114800375) (lf 15570108484) (lf 17114800375) (lf 17114800375))) (node (node (lf 117108525670533) (lf 12886007872) (lf 117108525670533) (lf 117108525670533)) (node (lf 16577454231) (lf 1026937269984591912) (lf 16577454231) (lf 16577454231)) (node (lf 122610245066907) (lf 136354072559706) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 828747003898052630) (lf 3383707) (lf 3383707))) (node (node (lf 846764701413228692) (lf 17046757502) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691323553) (lf 9371927868729675431980) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108474425509) (lf 84671790792716) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408193) (lf 1071984262045827140) (lf 3408193) (lf 3408193))) (node (node (lf 94569074278532) (lf 16643981336) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668906183) (lf 9150449853951027707962) (lf 128107668906183) (lf 128107668906183)) (node (lf 130857723248842) (lf 114359947362336) (lf 130857723248842) (lf 130857723248842)) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 109960223064088) (lf 1335435) (lf 1335435)) (node (lf 10920940892388331929636) (lf 8412490002516081475612) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 44535388921925) (lf 12482953274) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718439) (lf 11140628518) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433735) (lf 109960223064116) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 837764092583575592) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632900) (lf 9371900864724097204300) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1040507) (lf 6272586616372495335436) (lf 1040507) (lf 1040507))) (node (node (lf 1261056276323049492) (lf 13691314252) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 105015911276699) (lf 954857684640104492) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070927) (lf 13288513606) (lf 14967070927) (lf 14967070927)) (node (lf 3522841) (lf 7969732118148251156512) (lf 3522841) (lf 3522841))) (node (node (lf 14966579355) (lf 94561490010136) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 12885426228) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777095) (lf 12349243412) (lf 131407277777095) (lf 131407277777095)) (lf 3391829))) (node (node (node (lf 90169886736517) (lf 864776894657298443) (lf 90169886736517) (lf 90169886736517)) (node (lf 26941055131685) (lf 7822257242551085383708) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 7822338327135587500096) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 104465416306736) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 136348502523956) (lf 11879587985) (lf 11879587985)) (node (lf 105564995960976) (lf 125351036878888) (lf 105564995960976) (lf 105564995960976)) (node (lf 103367511405016791359471638) (lf 1117009263874195540) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 14093884496544902529118) (lf 8560081960708442816524) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6862900449933387776138) (lf 125353386082390) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823350956079) (lf 7822284272944942678060) (lf 69823350956079) (lf 69823350956079)) (node (lf 17248690337) (lf 1103466581033435156) (lf 17248690337) (lf 17248690337)) (node (lf 3457321) (lf 8560081973902582349860) (lf 3457321) (lf 3457321))) (node (node (lf 10805813393) (lf 12482723864) (lf 10805813393) (lf 10805813393)) (node (lf 56630687899719) (lf 1144026463994478644) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 10066886678) (lf 66527500755045) (lf 66527500755045)) (lf 3277151))) (node (node (node (lf 1663115) (lf 105562444922920) (lf 1663115) (lf 1663115)) (node (lf 130303739125901) (lf 9150485866255372320796) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 136352327729216) (lf 16040845519) (lf 16040845519)) (node (lf 958549) (lf 15973417070) (lf 958549) (lf 958549))) (node (node (lf 12013756563) (lf 1026922978950807610) (lf 12013756563) (lf 12013756563)) (node (lf 12819308723) (lf 1116998268757737512) (lf 12819308723) (lf 12819308723)) (node (lf 16711885013) (lf 1144034160575987798) (lf 16711885013) (lf 16711885013)) (node (lf 2105599) (lf 8560027921910960783380) (lf 2105599) (lf 2105599))) (node (node (lf 10478164982626875768844) (lf 15301959780) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 140200551866527) (lf 9150503889449974857772) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859779) (lf 134702523777060) (lf 1859779) (lf 1859779)) (node (lf 3473717) (lf 114361557975108) (lf 3473717) (lf 3473717))) (node (node (lf 8338730055520019054755) (lf 1026937269984591896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259987013) (lf 1144034160575987764) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542600) (lf 114359544709146) (lf 128108541542600) (lf 128108541542600)) (lf 3482023))) (node (node (node (lf 6346382602072256233604) (lf 954857684640038923) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 1026906483659030556) (lf 4228259887) (lf 4228259887)) (node (lf 5704933395) (lf 1026930672914841672) (lf 5704933395) (lf 5704933395)) (node (lf 2089207) (lf 122059079008326) (lf 2089207) (lf 2089207))) (node (node (lf 954848892909928580) (lf 954873081225707592) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1107986675349635222) (lf 125351037157416) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122060489244826) (lf 139653278580836) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293453) (lf 8191147084731138834454) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 774704900767711256) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 126455380754476) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099008066820260004) (lf 93467883945996) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3227973)) (node (node (lf 1026915284114751620) (lf 837755296490520604) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127557845983430) (lf 109963645616186) (lf 127557845983430) (lf 127557845983430)) (node (lf 130857051963562) (lf 91270471270436) (lf 130857051963562) (lf 130857051963562)) (lf 3441021))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1026906483658653724) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 8486421110491804434490) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941733) (lf 11006410788) (lf 1941733) (lf 1941733))) (node (node (lf 385031) (lf 1026915282369413164) (lf 385031) (lf 385031)) (node (lf 4228243495) (lf 119857237147676) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 125357748158536) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583256) (lf 118761215164496) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256524826167014998022) (lf 13422362635) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1531963) (lf 14630469672) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 16442818572) (lf 6241869853) (lf 6241869853)) (node (lf 3260687) (lf 6272631660065350516762) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 1026906483658555416) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545776) (lf 918836583665713204) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 57731273252903) (lf 108861046964236) (lf 57731273252903) (lf 57731273252903)) (lf 3293511))) (node (node (node (lf 7158066364012550996100) (lf 1105944) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994466657705893576714) (lf 900805692213329948) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 100344827939109294114947084) (lf 9150566947541339553850) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773452495) (lf 122056931524646) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7600842271574581133446) (lf 9060401204) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416605737) (lf 981879282806915112) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307530389) (lf 119860458373196) (lf 119311307530389) (lf 119311307530389)) (node (lf 893021) (lf 7453178237092054122508) (lf 893021) (lf 893021))) (node (node (lf 85232590831888008332066826) (lf 1144026463994478603) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 846779546229620890) (lf 1144008871808237612) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 140202699612319) (lf 16443441240) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391773) (lf 7010510435711887654948) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 94563771711512) (lf 1318945) (lf 1318945)) (node (lf 55531042021443) (lf 1035937872303685684) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143526567) (lf 118757188632596) (lf 131407143526567) (lf 131407143526567)) (lf 3359063))) (node (node (node (lf 1237127) (lf 954848888546885643) (lf 1237127) (lf 1237127)) (node (lf 59926672416805) (lf 9371783744745506291740) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731143) (lf 116561118134336) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 118759067680816) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 900822189115768890) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 918836583665713192) (lf 3557187603) (lf 3557187603)) (node (lf 48934106603545) (lf 125358553464916) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304358953199) (lf 909804095509397516) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1286173) (lf 139647037456470) (lf 1286173) (lf 1286173)) (node (lf 106115691405471) (lf 9150449846254446313516) (lf 106115691405471) (lf 106115691405471)) (node (lf 140751985574048) (lf 134702523645972) (lf 140751985574048) (lf 140751985574048)) (node (lf 3391789) (lf 8560081977201117233194) (lf 3391789) (lf 3391789))) (node (node (lf 2885984291) (lf 12885426200) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 1117009263874179124) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273269289) (lf 122055857782806) (lf 57731273269289) (lf 57731273269289)) (lf 3375461))) (node (node (node (lf 81000834017446539126980612) (lf 1105960) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 8486421093999130017820) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858317001) (lf 8043699260418551283784) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023543) (lf 127556100358206) (lf 2023543) (lf 2023543))) (node (node (lf 46732801122323) (lf 1144016569262653498) (lf 46732801122323) (lf 46732801122323)) (node (lf 16577454265) (lf 954875276826345512) (lf 16577454265) (lf 16577454265)) (node (lf 52232909840411) (lf 1117019159478976598) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 891813891221798932) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186389) (lf 15435874315) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356162593) (lf 9150539918246993887276) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139018789) (lf 127555697860712) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440955) (lf 1044953873154637912) (lf 3440955) (lf 3440955))) (node (node (lf 55528357437477) (lf 704536) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729796874309) (lf 1144040757645852724) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960203) (lf 91270202834976) (lf 16040960203) (lf 16040960203)) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 774704901304713244) (lf 15503581351) (lf 15503581351)) (node (lf 13758980291) (lf 954865381355978810) (lf 13758980291) (lf 13758980291)) (node (lf 15906676909) (lf 118758262374436) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302673) (lf 11543085067) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 125354795368476) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 136352864600136) (lf 1744981) (lf 1744981)) (node (lf 141303956185273) (lf 122060286967896) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86871553228934) (lf 954875276826345483) (lf 86871553228934) (lf 86871553228934)) (node (lf 11585104751532957909034) (lf 15435874344) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1826911) (lf 16443015204) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 7453250302382673575962) (lf 3211543) (lf 3211543))) (node (node (lf 6375858207) (lf 1144000075715018776) (lf 6375858207) (lf 6375858207)) (node (lf 9445602263833815416992) (lf 1026922976333217844) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029808136231) (lf 127552744914956) (lf 61029808136231) (lf 61029808136231)) (lf 3260747))) (node (node (node (lf 4630618117) (lf 139646432641035) (lf 4630618117) (lf 4630618117)) (node (lf 11611234467) (lf 981870486713958428) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323533) (lf 9371972912422530613306) (lf 130306155323533) (lf 130306155323533)) (node (lf 974947) (lf 12349423658) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 125351036878859) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681342992) (lf 1144008871808172072) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 134154915848340) (lf 9150611993433217990732) (lf 134154915848340) (lf 134154915848340)) (node (lf 2105533) (lf 828750301761896460) (lf 2105533) (lf 2105533))) (node (node (lf 120407194837147) (lf 1026937269984591883) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107357) (lf 8043618180232095678508) (lf 12685107357) (lf 12685107357)) (node (lf 14967054497) (lf 1103472078054785036) (lf 14967054497) (lf 14967054497)) (node (lf 3178785) (lf 8560054952304818077732) (lf 3178785) (lf 3178785))) (node (node (lf 35736342700049) (lf 116553870114840) (lf 35736342700049) (lf 35736342700049)) (node (lf 55531042054213) (lf 954875276826345524) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 84672461881366) (lf 131407143297191) (lf 131407143297191)) (lf 3211609))) (node (node (node (lf 106507) (lf 10469212171) (lf 106507) (lf 106507)) (node (lf 11068532859376786292772) (lf 105563585773596) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966989007) (lf 1116998268757917760) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 1507396) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 954865384644313146) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 12482723880) (lf 1466515) (lf 1466515)) (node (lf 66526426865737) (lf 9371981933915436531796) (lf 66526426865737) (lf 66526426865737)) (node (lf 140203773386943) (lf 828744804740546580) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143888187405) (lf 14630469643) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114341567) (lf 8043681230626878980140) (lf 17114341567) (lf 17114341567)) (node (lf 15504023779) (lf 1103503964429336596) (lf 15504023779) (lf 15504023779)) (node (lf 3522861) (lf 1044936280431722544) (lf 3522861) (lf 3522861))) (node (node (lf 12013838499) (lf 1026930672914726936) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 126450683002932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 91269800181786) (lf 66527500509225) (lf 66527500509225)) (lf 3506533))) (node (node (node (lf 95118293082253) (lf 136348770959400) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486564) (lf 954848888681562140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724066449) (lf 9150503904843137646664) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523800679) (lf 13959299140) (lf 8523800679) (lf 8523800679))) (node (node (lf 29139004465157) (lf 981890281211904064) (lf 29139004465157) (lf 29139004465157)) (node (lf 12013854871) (lf 1117004865827602472) (lf 12013854871) (lf 12013854871)) (node (lf 104576584816600607743361050) (lf 1144050653250650198) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3350935) (lf 972858889278619668) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638221) (lf 16644104312) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421857) (lf 1144008871808516140) (lf 106115691421857) (lf 106115691421857)) (node (lf 107598678058756990325784612) (lf 1103509466953613406) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3277119) (lf 1044946171204288580) (lf 3277119) (lf 3277119))) (node (node (lf 55528894275589) (lf 15301640216) (lf 55528894275589) (lf 55528894275589)) (node (lf 12101532535098593321028) (lf 7527136375461634375738) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16040878251) (lf 10737975328) (lf 16040878251) (lf 16040878251)) (lf 3506553)))) (node (node (node (node (lf 1335431) (lf 85771235328024) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 7822194192156302082076) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698504387) (lf 9150539925943575281722) (lf 14698504387) (lf 14698504387)) (node (lf 69826438291503) (lf 96768163708966) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433739) (lf 102258474123275) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 139648446742556) (lf 12819226795) (lf 12819226795)) (node (lf 51133264076821) (lf 8412670172889455689804) (lf 51133264076821) (lf 51133264076821)) (node (lf 9445854497302812360888) (lf 130857453863016) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 48930482233365) (lf 981896874993221643) (lf 48930482233365) (lf 48930482233365)) (node (lf 105016045559979) (lf 837764092583641132) (lf 105016045559979) (lf 105016045559979)) (node (lf 12913148743045081579550) (lf 2007224) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3408153) (lf 1044936278955327514) (lf 3408153) (lf 3408153))) (node (node (lf 14966595743) (lf 116553870016536) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 918839882200645684) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643271) (lf 90169885884436) (lf 128108608643271) (lf 128108608643271)) (lf 3211601))) (node (node (node (lf 10000375941) (lf 85770967089180) (lf 10000375941) (lf 10000375941)) (node (lf 12550758563) (lf 1116978477548339228) (lf 12550758563) (lf 12550758563)) (node (lf 129756131049612) (lf 7822320312737077985344) (lf 129756131049612) (lf 129756131049612)) (node (lf 1007699) (lf 118758665027626) (lf 1007699) (lf 1007699))) (node (node (lf 10805715085) (lf 1105972) (lf 10805715085) (lf 10805715085)) (node (lf 105564995961004) (lf 116553870114856) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232641372183) (lf 9372062994310682837068) (lf 52232641372183) (lf 52232641372183)) (node (lf 140753864851644) (lf 828755799320117260) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 120407194820755) (lf 1144030862645379156) (lf 120407194820755) (lf 120407194820755)) (node (lf 864795044787617948) (lf 9371783753541599313964) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 17248755921) (lf 792710508485935116) (lf 17248755921) (lf 17248755921)) (node (lf 3227943) (lf 7305703376888051138596) (lf 3227943) (lf 3227943))) (node (node (lf 10805829789) (lf 136347495333912) (lf 10805829789) (lf 10805829789)) (node (lf 1630279) (lf 1035940071326974004) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 96767089967126) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490139))) (node (node (node (lf 1155211) (lf 3489988619) (lf 1155211) (lf 1155211)) (node (lf 103915460059301) (lf 900805693153017884) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714443) (lf 8486529200181396406336) (lf 16040714443) (lf 16040714443)) (node (lf 1108019663920054450) (lf 14497022040) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403111059) (lf 981886982408585274) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461703188) (lf 981890277923356712) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12691900403601495457864) (lf 1026940568519524438) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1153061708313116862) (lf 720657308803399700) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 10478164982626875818004) (lf 1035953267949748324) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12819325087) (lf 918828887755554860) (lf 12819325087) (lf 12819325087)) (node (lf 1892579) (lf 1103475378200330276) (lf 1892579) (lf 1892579)) (node (lf 3375413) (lf 8191327243009885143088) (lf 3375413) (lf 3375413))) (node (node (lf 15235080355) (lf 13690830872) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 1026940568519524404) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 10335322138) (lf 136904835899593) (lf 136904835899593)) (lf 3457383))) (node (node (node (lf 112710479093893) (lf 837764098019508268) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 9150539909450900865052) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 8486457146985404858440) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 111063962566726) (lf 16712130791) (lf 16712130791))) (node (node (lf 85771907383428) (lf 12885426187) (lf 85771907383428) (lf 85771907383428)) (node (lf 855785096216887446) (lf 14227767336) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122610245001371) (lf 139652607492186) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 6493992586751244533782) (lf 3178765) (lf 3178765))) (node (node (lf 846764701413228684) (lf 17046683659) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557171377) (lf 125355869110316) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307766132901) (lf 87970325725196) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440961) (lf 8191327255104513048646) (lf 3440961) (lf 3440961))) (node (node (lf 125355869642914) (lf 17046683672) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107668971721) (lf 7822320309438543102010) (lf 128107668971721) (lf 128107668971721)) (node (lf 130857723248810) (lf 118757993938976) (lf 130857723248810) (lf 130857723248810)) (lf 3375485)))) (node (node (node (node (lf 1597579) (lf 112155286503435) (lf 1597579) (lf 1597579)) (node (lf 1333122667058085924) (lf 8486276978811053899804) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 44535388921869) (lf 1116994970223034426) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 108862791794726) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695879) (lf 112159246352436) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 864785690750451752) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632852) (lf 13690912844) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007707) (lf 828747003226963980) (lf 1007707) (lf 1007707))) (node (node (lf 1269787) (lf 13690830859) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 94563771777068) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114587355) (lf 16443293766) (lf 17114587355) (lf 17114587355)) (node (lf 3195163) (lf 7305703374689027883040) (lf 3195163) (lf 3195163))) (node (node (lf 12819095703) (lf 864785690750451736) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 918844280247222324) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777063) (lf 104463537258516) (lf 131407277777063) (lf 131407277777063)) (lf 3424597))) (node (node (node (lf 1105927) (lf 918820094950866972) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 837755298369716252) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 8412634137495366893632) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 11811717168) (lf 679987) (lf 679987))) (node (node (lf 14027071633) (lf 139647037456436) (lf 14027071633) (lf 14027071633)) (node (lf 105564995944592) (lf 426024) (lf 105564995944592) (lf 105564995944592)) (node (lf 103367511432038389123694614) (lf 8412697198885266473044) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14093884496544902529086) (lf 101164465553420) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8043492070650799079562) (lf 125353654517846) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823350956063) (lf 864785692227010604) (lf 69823350956063) (lf 69823350956063)) (node (lf 140752388292816) (lf 1103469879568367636) (lf 140752388292816) (lf 140752388292816)) (node (lf 3162411) (lf 101166076166180) (lf 3162411) (lf 3162411))) (node (node (lf 12953329821) (lf 900825483422728216) (lf 12953329821) (lf 12953329821)) (node (lf 56630687883331) (lf 116554004594740) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273498697) (lf 108861718052886) (lf 57731273498697) (lf 57731273498697)) (lf 3318163))) (node (node (node (lf 1155085) (lf 116553870016523) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 7822338307344378200092) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 139650862661696) (lf 1712209) (lf 1712209)) (node (lf 958517) (lf 12751241278) (lf 958517) (lf 958517))) (node (node (lf 14161240211) (lf 1035930178205564986) (lf 14161240211) (lf 14161240211)) (node (lf 12416606375) (lf 918844280247222312) (lf 12416606375) (lf 12416606375)) (node (lf 136903762026697) (lf 15301640278) (lf 136903762026697) (lf 136903762026697)) (node (lf 17249067201) (lf 7010555462912068419604) (lf 17249067201) (lf 17249067201))) (node (node (lf 88521223397525) (lf 1117018061242564708) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114325167) (lf 9371864818334892130348) (lf 17114325167) (lf 17114325167)) (node (lf 1859747) (lf 909817292937314340) (lf 1859747) (lf 1859747)) (node (lf 3506485) (lf 127555697705028) (lf 3506485) (lf 3506485))) (node (node (lf 1351717) (lf 14227767320) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 15301640244) (lf 48933703852103) (lf 48933703852103)) (node (lf 1117020816129425608) (lf 118757591285786) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359091))) (node (node (node (lf 7526974222789667537028) (lf 94567060389932) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 10469687324) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 13422477384) (lf 6107619411) (lf 6107619411)) (node (lf 2023655) (lf 127556637229126) (lf 2023655) (lf 2023655))) (node (node (lf 116558702747780) (lf 954873077803057163) (lf 116558702747780) (lf 116558702747780)) (node (lf 1107989974287171734) (lf 704552) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122060489179290) (lf 136354877866086) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326221) (lf 101165136642070) (lf 3326221) (lf 3326221))) (node (node (lf 2214846491) (lf 864776894657298456) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695665) (lf 136350985551916) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099008067021611172) (lf 96766418878476) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3162439)) (node (node (lf 125355869642884) (lf 864776894657396764) (lf 125355869642884) (lf 125355869642884)) (node (lf 127557846040777) (lf 9150485882748046737466) (lf 127557846040777) (lf 127557846040777)) (node (lf 1941613) (lf 93469494558756) (lf 1941613) (lf 1941613)) (lf 3473789))))) (node (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 10469310492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175202411205714526218) (lf 112162668904506) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1941709) (lf 108862657576996) (lf 1941709) (lf 1941709))) (node (node (lf 81605370723245044590002182) (lf 1035922481624170540) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 9150566931048665137180) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 9150611991234194735176) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988130267224) (lf 122059750096976) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 84023517438318590189256710) (lf 13422911560) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576115739) (lf 15301640232) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241820749) (lf 16442884116) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 6493992588950267789338) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 1035913683047514136) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545760) (lf 954865381221548084) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61029808365607) (lf 111060070252556) (lf 61029808365607) (lf 61029808365607)) (lf 3342663))) (node (node (node (lf 1089541) (lf 196619) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 918820090991247388) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344827939107644646129676) (lf 9371927876426256826426) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203773452463) (lf 127554489745446) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187857) (lf 5771788299) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 1026915279751708712) (lf 35737416605713) (lf 35737416605713)) (node (lf 134154915848402) (lf 9150566957436944203852) (lf 134154915848402) (lf 134154915848402)) (node (lf 1711434936395595868) (lf 8191048000041778364428) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 85232590957989897410068490) (lf 116557292945492) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855786745484361882) (lf 7379535393577343860780) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1144036915530023070) (lf 16443490398) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3440925) (lf 6494019616045590200356) (lf 3440925) (lf 3440925))) (node (node (lf 35736342749209) (lf 11543085080) (lf 35736342749209) (lf 35736342749209)) (node (lf 46734412161093) (lf 13422362676) (lf 46734412161093) (lf 46734412161093)) (node (lf 127008828350631) (lf 122055723565076) (lf 127008828350631) (lf 127008828350631)) (lf 3473751))) (node (node (node (lf 1368199) (lf 981870486713761803) (lf 1368199) (lf 1368199)) (node (lf 59926672416781) (lf 7527136358968959959068) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449862223) (lf 981890277923536960) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 127555160834096) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 900822189384204346) (lf 1812127763) (lf 1812127763)) (node (lf 3959840803) (lf 954865381221548072) (lf 3959840803) (lf 3959840803)) (node (lf 66526426882121) (lf 9150611997831264501844) (lf 66526426882121) (lf 66526426882121)) (node (lf 141304358887647) (lf 7674755338759085572108) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 18143888236565) (lf 139646433148939) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117051) (lf 7527172396562072010796) (lf 140200686117051) (lf 140200686117051)) (node (lf 1859683) (lf 1103486372243030036) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 1044928579018194986) (lf 3440941) (lf 3440941))) (node (node (lf 2886000675) (lf 918844280247222296) (lf 2886000675) (lf 2886000675)) (node (lf 127007083520195) (lf 1144030862041055284) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500738633) (lf 127553416003606) (lf 66527500738633) (lf 66527500738633)) (lf 3391845))) (node (node (node (lf 86321394720901) (lf 327691) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915460010125) (lf 112160655638556) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448525) (lf 8412634141893413404744) (lf 14027448525) (lf 14027448525)) (node (lf 8523817079) (lf 130854635290686) (lf 8523817079) (lf 8523817079))) (node (node (lf 29139004497941) (lf 900825487650652224) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416508055) (lf 981896874993221672) (lf 12416508055) (lf 12416508055)) (node (lf 104576584825608357357961290) (lf 1144040757645852758) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260675) (lf 936849887495585812) (lf 3260675) (lf 3260675))) (node (node (lf 103914386186381) (lf 1117019160754192486) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028272) (lf 1026915279752052780) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930162274341) (lf 134705744511044) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506491) (lf 1044957171689521246) (lf 3506491) (lf 3506491))) (node (node (lf 29139809902597) (lf 139646433148952) (lf 29139809902597) (lf 29139809902597)) (node (lf 57730333745221) (lf 16643981364) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960171) (lf 96767761055776) (lf 16040960171) (lf 16040960171)) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 9059893259) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 6862963500321660567580) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698520779) (lf 8043735281518988918842) (lf 14698520779) (lf 14698520779)) (node (lf 15906480301) (lf 122056797306916) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433745) (lf 1144008871808172043) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 9371972895929856196636) (lf 12819243183) (lf 12819243183)) (node (lf 48933972369477) (lf 139651399532616) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303956054201) (lf 127557845188696) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 18143619768341) (lf 112159246434380) (lf 18143619768341) (lf 18143619768341)) (node (lf 11585104751532957909018) (lf 16643981352) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364451415) (lf 16443031590) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 828759098794573850) (lf 3227927) (lf 3227927))) (node (node (lf 10805829787) (lf 94560953106456) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 12482723892) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 82473304375316) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391821))) (node (node (node (lf 2483200005) (lf 774704906874748956) (lf 2483200005) (lf 2483200005)) (node (lf 12550774955) (lf 1026906483658752028) (lf 12550774955) (lf 12550774955)) (node (lf 129756332400842) (lf 136351925076026) (lf 129756332400842) (lf 129756332400842)) (node (lf 974931) (lf 104465013653546) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 125353654517812) (lf 3288604689) (lf 3288604689)) (node (lf 106114751783085) (lf 102258474123304) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775721031) (lf 9371972922318135263308) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007277) (lf 828752500785184780) (lf 2007277) (lf 2007277))) (node (node (lf 102814874558611) (lf 14227767307) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559213) (lf 8412553061706957799468) (lf 12953559213) (lf 12953559213)) (node (lf 17248805073) (lf 1103475376589717516) (lf 17248805073) (lf 17248805073)) (node (lf 3211553) (lf 828759099465662500) (lf 3211553) (lf 3211553))) (node (node (lf 10625473221738958618640) (lf 5771788312) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 55531042086981) (lf 112155958018100) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 87970996813846) (lf 135805189808295) (lf 135805189808295)) (lf 3359067))) (node (node (node (lf 221195) (lf 1116978478555529244) (lf 221195) (lf 221195)) (node (lf 11068532857727317475340) (lf 9150449837458353291292) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040730831) (lf 8412697187890150195264) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 13289062470) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 954865381221548043) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 1116994970222805032) (lf 12550824099) (lf 12550824099)) (node (lf 48933972287513) (lf 136353669906516) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153061708850118878) (lf 828747003763834900) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 51129505521685) (lf 14630871130) (lf 51129505521685) (lf 51129505521685)) (node (lf 140200686117039) (lf 109962706092076) (lf 140200686117039) (lf 140200686117039)) (node (lf 1876195) (lf 1103509461987557396) (lf 1876195) (lf 1876195)) (node (lf 3178801) (lf 7305766433879904206896) (lf 3178801) (lf 3178801))) (node (node (lf 15235063971) (lf 13422362648) (lf 15235063971) (lf 15235063971)) (node (lf 1035937878814244998) (lf 704564) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835916005) (lf 93468823470106) (lf 136904835916005) (lf 136904835916005)) (lf 3539301))) (node (node (node (lf 112710479126669) (lf 139647305891880) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707655931444491223180) (lf 8043735265026314502172) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027432081) (lf 954873077937373256) (lf 14027432081) (lf 14027432081)) (node (lf 8523800663) (lf 14496235588) (lf 8523800663) (lf 8523800663))) (node (node (lf 46732801187861) (lf 1026926277485690944) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819161239) (lf 1144026463994478632) (lf 12819161239) (lf 12819161239)) (node (lf 104576584825607806998102042) (lf 125358956118106) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3449251) (lf 7969930269934786052116) (lf 3449251) (lf 3449251))) (node (node (lf 103914386137229) (lf 16643981323) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389105) (lf 8412697176895033917484) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076771388835266596) (lf 81373255860236) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3350935) (lf 999917870841004100) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565667) (lf 1144039658134208536) (lf 125905692565667) (lf 125905692565667)) (node (lf 119311039013063) (lf 8412580091001303466042) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040681643) (lf 108862389141536) (lf 16040681643) (lf 16040681643)) (lf 3539321)))) (node (node (node (node (lf 1597575) (lf 9060122648) (lf 1597575) (lf 1597575)) (node (lf 57727649128485) (lf 774704903586414620) (lf 57727649128485) (lf 57727649128485)) (node (lf 8043708269824413548682) (lf 9371900854828492554298) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1648378493358686254) (lf 12349390886) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1695883) (lf 105557411659787) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 9372062967922403770396) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 116561923440716) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445854497302812229816) (lf 828743704692031500) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1261025489527685140) (lf 1026932871938015243) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 105016045559963) (lf 864785690750517292) (lf 105016045559963) (lf 105016045559963)) (node (lf 12913288357382309134366) (lf 16443228222) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3424537) (lf 1044919782925172762) (lf 3424537) (lf 3424537))) (node (node (lf 10671579287) (lf 125351036780568) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 105558888153140) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643239) (lf 91269397528596) (lf 128108608643239) (lf 128108608643239)) (lf 3342673))) (node (node (node (lf 11074117765) (lf 85765396856843) (lf 11074117765) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 1144000075715215388) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129756332400780) (lf 900825484362317888) (lf 129756332400780) (lf 129756332400780)) (node (lf 1007667) (lf 127554758180906) (lf 1007667) (lf 1007667))) (node (node (lf 11879456909) (lf 425995) (lf 11879456909) (lf 11879456909)) (node (lf 97318457409680) (lf 5771788328) (lf 97318457409680) (lf 97318457409680)) (node (lf 103367511432038939215151174) (lf 1026937269984608340) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089087) (lf 8560054939110678544396) (lf 2089087) (lf 2089087))) (node (node (lf 120409073901723) (lf 1144030862041055243) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 7379562415175108132908) (lf 1564735) (lf 1564735)) (node (lf 14564335777) (lf 909804098797781004) (lf 14564335777) (lf 14564335777)) (node (lf 3309863) (lf 7969786163542802956324) (lf 3309863) (lf 3309863))) (node (node (lf 12953329823) (lf 139646432870424) (lf 12953329823) (lf 12953329823)) (node (lf 47833655337027) (lf 13690830900) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870067985174806694) (lf 12349259798) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539291))) (node (node (node (lf 1269899) (lf 9328558120) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 8043681221830785957916) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 125357211287616) (lf 14966972615) (lf 14966972615)) (node (lf 991349) (lf 14899675230) (lf 991349) (lf 991349))) (node (node (lf 12013723795) (lf 981886979388424203) (lf 12013723795) (lf 12013723795)) (node (lf 11363716796102272647188) (lf 1026926274868150312) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12691760790363645214744) (lf 14630469718) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1148553160883421374) (lf 6493992585651732906004) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10478164982626875817996) (lf 15301640199) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 17114325179) (lf 8043699245025388494892) (lf 17114325179) (lf 17114325179)) (node (lf 15504007363) (lf 1103478676735262756) (lf 15504007363) (lf 15504007363)) (node (lf 3391797) (lf 1044939579503476798) (lf 3391797) (lf 3391797))) (node (node (lf 12013887651) (lf 1144026463994478616) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 14630469684) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020816129425608) (lf 108861986488346) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3285391))) (node (node (node (lf 112711552835717) (lf 864785695783780396) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 9371900838335818137628) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 116561655005256) (lf 5839167571) (lf 5839167571)) (node (lf 2040055) (lf 114362497499206) (lf 2040055) (lf 2040055))) (node (node (lf 116558702747794) (lf 1116998270033264704) (lf 116558702747794) (lf 116558702747794)) (node (lf 1107989974287270054) (lf 1117009263874179112) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 120410684874907) (lf 126459138850916) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 7305703369191469744150) (lf 3195149) (lf 3195149))) (node (node (lf 846763051944411276) (lf 1144050654123114616) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557171361) (lf 9150611975841031946284) (lf 106115557171361) (lf 106115557171361)) (node (lf 1099008067021611234) (lf 90169349013516) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3522881)) (node (node (lf 1026915284114751620) (lf 774704900767809564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118761216090310) (lf 900822185827434554) (lf 118761216090310) (lf 118761216090310)) (node (lf 130857723052202) (lf 122056528871456) (lf 130857723052202) (lf 130857723052202)) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 116557292929048) (lf 1335443) (lf 1335443)) (node (lf 1333122667527872548) (lf 94568469331996) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 42336231399437) (lf 1144016568389910586) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 111061815083046) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433759) (lf 112155286732811) (lf 1433759) (lf 1433759)) (node (lf 8781505959783715651750) (lf 918828887084204072) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974708232082422267924) (lf 1117004865827684428) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007675) (lf 7010456379322219577356) (lf 1007675) (lf 1007675))) (node (node (lf 50029859676187) (lf 1117004866834595916) (lf 50029859676187) (lf 50029859676187)) (node (lf 855787295844221098) (lf 981879282806980652) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14967070879) (lf 13288562758) (lf 14967070879) (lf 14967070879)) (node (lf 3244315) (lf 101165807730720) (lf 3244315) (lf 3244315))) (node (node (lf 14966579351) (lf 900814488306286616) (lf 14966579351) (lf 14966579351)) (node (lf 1017928978064261315) (lf 954873077803057204) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 135805324288199) (lf 9932668948) (lf 135805324288199) (lf 135805324288199)) (lf 3473749))) (node (node (node (lf 188423) (lf 918820090991050763) (lf 188423) (lf 188423)) (node (lf 59926672416811) (lf 8043618171436002656284) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449747535) (lf 8486421113790339317824) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 108863462883376) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14027202705) (lf 139646432870411) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 136347495333928) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 119860995244116) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902398014) (lf 909828289194442764) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8043618172539944263818) (lf 1106006) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732696719070832476190) (lf 8043645201829859950636) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122060287901856) (lf 720657312494387220) (lf 122060287901856) (lf 122060287901856)) (node (lf 3195179) (lf 1044936279626416164) (lf 3195179) (lf 3195179))) (node (node (lf 12953329809) (lf 918839882200645656) (lf 12953329809) (lf 12953329809)) (node (lf 98530627489893313900199942) (lf 981901273039798324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498665) (lf 111060741341206) (lf 57731273498665) (lf 57731273498665)) (lf 3342687))) (node (node (node (lf 42334217805837) (lf 119852807553035) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 918820091662532636) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396576851988690042896) (lf 9372062987713613070400) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2040053) (lf 108864402407486) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 12482723851) (lf 1220629) (lf 1220629)) (node (lf 12416606359) (lf 954873077803057192) (lf 12416606359) (lf 12416606359)) (node (lf 16711885001) (lf 1117018059967332438) (lf 16711885001) (lf 16711885001)) (node (lf 2105593) (lf 7969786154746709934100) (lf 2105593) (lf 2105593))) (node (node (lf 88521223397517) (lf 1144039658134208519) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114325151) (lf 8043735273822407524396) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 1103509463061299236) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 1044943977549987910) (lf 3522869) (lf 3522869))) (node (node (lf 29139809902627) (lf 1117009263874179096) (lf 29139809902627) (lf 29139809902627)) (node (lf 57729796874311) (lf 1117018059967332404) (lf 57729796874311) (lf 57729796874311)) (node (lf 136355080093896) (lf 127553684439066) (lf 136355080093896) (lf 136355080093896)) (lf 3391859))) (node (node (node (lf 7527046280383705464964) (lf 94563771711499) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 1116978477548617756) (lf 3154468903) (lf 3154468903)) (node (lf 5839151123) (lf 8412697192288196706376) (lf 5839151123) (lf 5839151123)) (node (lf 2039929) (lf 130855172161606) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 109960223178824) (lf 1237015) (lf 1237015)) (node (lf 1107989973884518550) (lf 136347495612456) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 120410617757850) (lf 139653412798566) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162383) (lf 999900282413105174) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 918820090991050776) (lf 2214846487) (lf 2214846487)) (node (lf 141300197695649) (lf 139649520484396) (lf 141300197695649) (lf 141300197695649)) (node (lf 1892455) (lf 12349177868) (lf 1892455) (lf 1892455)) (lf 3211591)) (node (node (lf 1368103) (lf 918820090991149084) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 7822338323837052616762) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 96768029491236) (lf 7315693645) (lf 7315693645)) (lf 3506557))))) (node (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 11745419427) (lf 1116978477548240924) (lf 11745419427) (lf 11745419427)) (node (lf 13893214411) (lf 9150503897146556252218) (lf 13893214411) (lf 13893214411)) (node (lf 1941677) (lf 111061680865316) (lf 1941677) (lf 1941677))) (node (node (lf 1187979) (lf 11543085063) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 9371927859933582409756) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 9371972920119112007752) (lf 14698569875) (lf 14698569875)) (node (lf 136905775456441) (lf 127557308317776) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10256777031044682629126) (lf 1117002667811340360) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576050203) (lf 1117018059967332392) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820701) (lf 16442900502) (lf 6241820701) (lf 6241820701)) (node (lf 3326223) (lf 738675005847797786) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 10469212184) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595480224) (lf 102260353220660) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 56631493189671) (lf 114358605185036) (lf 56631493189671) (lf 56631493189671)) (lf 3408201))) (node (node (node (lf 1409392645) (lf 136348502523928) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 954848888547082268) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323595) (lf 125356808634426) (lf 130306155323595) (lf 130306155323595)) (node (lf 1144045712428351662) (lf 130853024677926) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 2214731789) (lf 119855827861556) (lf 2214731789) (lf 2214731789)) (node (lf 35737416572945) (lf 11543085096) (lf 35737416572945) (lf 35737416572945)) (node (lf 1098997070630109332) (lf 9371927886321861476428) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2105589) (lf 8559982881516640485388) (lf 2105589) (lf 2105589))) (node (node (lf 87421711769747) (lf 116554004594699) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953559227) (lf 7527109346167288709164) (lf 12953559227) (lf 12953559227)) (node (lf 14967054545) (lf 16443572328) (lf 14967054545) (lf 14967054545)) (node (lf 3490077) (lf 828755800930730020) (lf 3490077) (lf 3490077))) (node (node (lf 35736342732825) (lf 1144008871808172056) (lf 35736342732825) (lf 35736342732825)) (node (lf 55530505183301) (lf 1117002666804314164) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941383) (lf 127553281785876) (lf 135805726941383) (lf 135805726941383)) (lf 3490135))) (node (node (node (lf 1630343) (lf 1026906483658555399) (lf 1630343) (lf 1630343)) (node (lf 59926403915789) (lf 7822284264148849655836) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448523) (lf 1026926274868330560) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 130853695766576) (lf 2023651) (lf 2023651))) (node (node (lf 3422740499) (lf 918836587625283642) (lf 3422740499) (lf 3422740499)) (node (lf 1532083) (lf 981886979388424232) (lf 1532083) (lf 1532083)) (node (lf 48934106505241) (lf 9371972926716181774420) (lf 48934106505241) (lf 48934106505241)) (node (lf 140204310388927) (lf 7969903243938975268876) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143888236557) (lf 1026940570868416602) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575599) (lf 7822320301741961707564) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 1103492969312894996) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 101166881472560) (lf 3457325) (lf 3457325))) (node (node (lf 11208532131) (lf 954873077803057176) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 119852807929908) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500738601) (lf 87971265249306) (lf 66527500738601) (lf 66527500738601)) (lf 3424613))) (node (node (node (lf 95117487743109) (lf 1138728) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 9150503880653881835548) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448521) (lf 8486421118188385828936) (lf 14027448521) (lf 14027448521)) (node (lf 8121147495) (lf 13288128580) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190542357) (lf 918839882200645643) (lf 46731190542357) (lf 46731190542357)) (node (lf 16577405095) (lf 1026932871938015272) (lf 16577405095) (lf 16577405095)) (node (lf 104576584825608357357961242) (lf 16643981398) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3318163) (lf 999900282278887444) (lf 3318163) (lf 3318163))) (node (node (lf 88521223348365) (lf 1144040758518464614) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028256) (lf 11543429164) (lf 175926223028256) (lf 175926223028256)) (node (lf 107598678076773038304280644) (lf 1103509465611436106) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522875) (lf 1044939574134472766) (lf 3522875) (lf 3522875))) (node (node (lf 55528894308389) (lf 1026940568519524376) (lf 55528894308389) (lf 55528894308389)) (node (lf 57730333810761) (lf 17046683700) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906463915) (lf 12349341728) (lf 15906463915) (lf 15906463915)) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 9060401163) (lf 1138823) (lf 1138823)) (node (lf 26940786663461) (lf 7379472334386467536924) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198019) (lf 8412670162993851039802) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 127554355527716) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 1144008872681259052) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 126454307012636) (lf 16040468655) (lf 16040468655)) (node (lf 51132995624981) (lf 954875276960628812) (lf 51132995624981) (lf 51132995624981)) (node (lf 136904835801273) (lf 130856380121176) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 48929945346069) (lf 112155958018059) (lf 48929945346069) (lf 48929945346069)) (node (lf 11585104751532957843482) (lf 17046683688) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364418639) (lf 16443064362) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277079) (lf 855785094605422618) (lf 3277079) (lf 3277079))) (node (node (lf 10805829783) (lf 3489988632) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 1116994970222805044) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798886) (lf 84672327663636) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490125))) (node (node (node (lf 4630683653) (lf 774704900767711243) (lf 4630683653) (lf 4630683653)) (node (lf 11745452195) (lf 1035913683047710748) (lf 11745452195) (lf 11745452195)) (node (lf 114362968260748) (lf 139650460008506) (lf 114362968260748) (lf 114362968260748)) (node (lf 974899) (lf 11409063978) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 126453166161972) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766673) (lf 105557411659816) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775720983) (lf 136353133035596) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007229) (lf 738667309266403340) (lf 2007229) (lf 2007229))) (node (node (lf 120407060603027) (lf 1117009264881107028) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559197) (lf 102266124582956) (lf 12953559197) (lf 12953559197)) (node (lf 14966988961) (lf 765688910721662988) (lf 14966988961) (lf 14966988961)) (node (lf 3244321) (lf 7010555471708161441828) (lf 3244321) (lf 3244321))) (node (node (lf 10625612834976808796176) (lf 125351036878872) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042021381) (lf 981896874993221684) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870068535266394310) (lf 90170020102166) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391835))) (node (node (node (lf 352267) (lf 1144000075715018763) (lf 352267) (lf 352267)) (node (lf 11068532859376786243596) (lf 7527172387765978988572) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13893198023) (lf 119859653066816) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 13557497930) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 102263641784378) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 918839882200645672) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 139652204838996) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153061708850118846) (lf 6493974571253223391252) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 51129505521677) (lf 1117012563684425818) (lf 51129505521677) (lf 51129505521677)) (node (lf 140200686117023) (lf 9150485875051465343020) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369789635) (lf 1103512760522489876) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 7969885249331675054128) (lf 3211569) (lf 3211569))) (node (node (lf 11476983971) (lf 954875276826345496) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177416278150) (lf 136347495612468) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 128108608659657) (lf 96767358402586) (lf 128108608659657) (lf 128108608659657)) (lf 3359079))) (node (node (node (lf 112711552868493) (lf 94561490010123) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 8412670146501176623132) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027399313) (lf 8043735289215570313288) (lf 14027399313) (lf 14027399313)) (node (lf 7986798679) (lf 14898937924) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525670547) (lf 1035933476740448320) (lf 117108525670547) (lf 117108525670547)) (node (lf 16577454247) (lf 981901273039798312) (lf 16577454247) (lf 16577454247)) (node (lf 122610245066955) (lf 126458467762266) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 8560226080294565445652) (lf 3514795) (lf 3514795))) (node (node (lf 720662262378037388) (lf 16644137080) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691389089) (lf 119858310889516) (lf 106115691389089) (lf 106115691389089)) (node (lf 107598678076773038304034852) (lf 82472767504396) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3375425) (lf 1044957166320730180) (lf 3375425) (lf 3375425))) (node (node (lf 125905692565637) (lf 15435874328) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035271) (lf 105565599039546) (lf 128107132035271) (lf 128107132035271)) (node (lf 15235375275) (lf 111061412429856) (lf 15235375275) (lf 15235375275)) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 102263641554968) (lf 1204363) (lf 1204363)) (node (lf 1333091880732508196) (lf 8043555121041219354652) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1679437) (lf 1026922976333447226) (lf 1679437) (lf 1679437)) (node (lf 13503584176538181550126) (lf 104464745218086) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1302663) (lf 105562444922932) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 94561490010152) (lf 12819226791) (lf 12819226791)) (node (lf 51132995510293) (lf 9150539935839179931724) (lf 51132995510293) (lf 51132995510293)) (node (lf 9445854496202495295672) (lf 6125012663782550487052) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1261056275853262868) (lf 13690830855) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 103916399583387) (lf 918828887084269612) (lf 103916399583387) (lf 103916399583387)) (node (lf 105785658223678075989245982) (lf 2007108) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3490073) (lf 6493992592248802672672) (lf 3490073) (lf 3490073))) (node (node (lf 12819095707) (lf 327704) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 1026926274868150324) (lf 15235342531) (lf 15235342531)) (node (lf 135805726957799) (lf 96766955749396) (lf 135805726957799) (lf 135805726957799)) (lf 3375445))) (node (node (node (lf 11074183301) (lf 837755296490422283) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 7527109337371195686940) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 109964048269376) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 12349472816) (lf 811091) (lf 811091))) (node (node (lf 14026940557) (lf 1138740) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 119852807651368) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151126) (lf 14227783764) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438225983) (lf 828759097855049740) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120409073868947) (lf 119855827861590) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956091) (lf 7527136367765052981292) (lf 69823350956091) (lf 69823350956091)) (node (lf 17248755873) (lf 1103464382010146836) (lf 17248755873) (lf 17248755873)) (node (lf 3408169) (lf 8191147092427720228900) (lf 3408169) (lf 3408169))) (node (node (lf 106113677893777) (lf 918836583665713176) (lf 106113677893777) (lf 106113677893777)) (node (lf 47834058006599) (lf 1117004865827602484) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 104463671476246) (lf 1908841) (lf 1908841)) (lf 3244383))) (node (node (node (lf 1400971) (lf 102263909990440) (lf 1400971) (lf 1400971)) (node (lf 103915460059277) (lf 109961632350236) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714439) (lf 126456722931776) (lf 16040714439) (lf 16040714439)) (node (lf 958565) (lf 15570763880) (lf 958565) (lf 958565))) (node (node (lf 14161207443) (lf 1026922976333217803) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461588500) (lf 12885426216) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14564368585) (lf 1117012562409111638) (lf 14564368585) (lf 14564368585)) (node (lf 17249067257) (lf 828752501322055700) (lf 17249067257) (lf 17249067257))) (node (node (lf 10478164980977407000588) (lf 15301640203) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200551866543) (lf 112161729380396) (lf 140200551866543) (lf 140200551866543)) (node (lf 15504007331) (lf 792723702625468452) (lf 15504007331) (lf 15504007331)) (node (lf 3424565) (lf 111063023042628) (lf 3424565) (lf 3424565))) (node (node (lf 15235113123) (lf 116554004594712) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 1117012562409111604) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355080093924) (lf 111061009776666) (lf 136355080093924) (lf 136355080093924)) (lf 3309935))) (node (node (node (lf 112711552966797) (lf 918828887084204043) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 981870486714236956) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 9150539933640156676168) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 118760544075846) (lf 17114783975) (lf 17114783975))) (node (node (lf 116558232961156) (lf 1144019866924613643) (lf 116558232961156) (lf 116558232961156)) (node (lf 1107989974287270038) (lf 1144030862041055272) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122060489244874) (lf 136354743648356) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244301) (lf 7969786155846221561878) (lf 3244301) (lf 3244301))) (node (node (lf 846764701413179532) (lf 85764591550488) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115557105825) (lf 9371972904725949218860) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099005867797004452) (lf 91268860657676) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3547567)) (node (node (lf 125355399856260) (lf 85765396955164) (lf 125355399856260) (lf 125355399856260)) (node (lf 127557309112518) (lf 8486403096093294919738) (lf 127557309112518) (lf 127557309112518)) (node (lf 129757540335786) (lf 127554087092256) (lf 129757540335786) (lf 129757540335786)) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 9060401176) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 837755296490618908) (lf 1400875) (lf 1400875)) (node (lf 51132727140421) (lf 8412697184591615311930) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718415) (lf 114360350015526) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695903) (lf 116557292929076) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 954857684640038952) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 1144026463994560588) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007725) (lf 693631312992616460) (lf 1007725) (lf 1007725))) (node (node (lf 50031738724379) (lf 1117004867103031372) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844221082) (lf 11543150636) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 17114587343) (lf 16443326538) (lf 17114587343) (lf 17114587343)) (node (lf 3277083) (lf 1044936279357980704) (lf 3277083) (lf 3277083))) (node (node (lf 14966841503) (lf 918828887084204056) (lf 14966841503) (lf 14966841503)) (node (lf 46734412128323) (lf 109956934729780) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805324288167) (lf 108861583835156) (lf 135805324288167) (lf 135805324288167)) (lf 3490133))) (node (node (node (lf 319495) (lf 954848888546885639) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 8412553052910864777244) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 112163071557696) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 111062486171696) (lf 2023669) (lf 2023669))) (node (node (lf 936845490254913676) (lf 139647305891892) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 3959857203) (lf 139646432870440) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603593) (lf 9150566961834990714964) (lf 48934106603593) (lf 48934106603593)) (node (lf 14093884496544365527102) (lf 936849886958714892) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8043618171440365453450) (lf 1138774) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575611) (lf 8412580083304722071596) (lf 12953575611) (lf 12953575611)) (node (lf 140752388292768) (lf 1103472078591655956) (lf 140752388292768) (lf 140752388292768)) (node (lf 3309867) (lf 1044925280483311652) (lf 3309867) (lf 3309867))) (node (node (lf 864779649745649808) (lf 954868679756480536) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98531217785703672605851654) (lf 1026937269984591924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 114359276273686) (lf 66527500755017) (lf 66527500755017)) (lf 3514795))) (node (node (node (lf 80999653353768227677749252) (lf 125353654517800) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 8043699236229295472668) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396576851988690042896) (lf 7822338331533634011208) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007269) (lf 114361960628286) (lf 2007269) (lf 2007269))) (node (node (lf 29138736029715) (lf 12483387450) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819308711) (lf 1026930672914726952) (lf 12819308711) (lf 12819308711)) (node (lf 136354006204616) (lf 1144039658134208598) (lf 136354006204616) (lf 136354006204616)) (node (lf 17249018049) (lf 8560081965106489327636) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914654638235) (lf 1144039658134208523) (lf 103914654638235) (lf 103914654638235)) (node (lf 9371810785588751483038) (lf 8412670155297269645356) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 57731139264549) (lf 1103478677137915946) (lf 57731139264549) (lf 57731139264549)) (node (lf 3359035) (lf 936859785516154954) (lf 3359035) (lf 3359035))) (node (node (lf 55528894275619) (lf 1144030862041055256) (lf 55528894275619) (lf 55528894275619)) (node (lf 57730333745223) (lf 1144039658134208564) (lf 57730333745223) (lf 57730333745223)) (node (lf 136355080077512) (lf 130852219371546) (lf 136355080077512) (lf 136355080077512)) (lf 3252619))) (node (node (node (lf 7527046286980976582794) (lf 981879282806915083) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 8412697168098940895260) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 119860189937736) (lf 14698586323) (lf 14698586323)) (node (lf 13872496543863466164312) (lf 114362765934666) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 47830433718291) (lf 981894675969933323) (lf 47830433718291) (lf 47830433718291)) (node (lf 16711688377) (lf 139646433148968) (lf 16711688377) (lf 16711688377)) (node (lf 6241869909) (lf 9372063008604333998182) (lf 6241869909) (lf 6241869909)) (node (lf 3211535) (lf 1044936278686892054) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 954848888546885656) (lf 4228128799) (lf 4228128799)) (node (lf 141300197630113) (lf 9372062976718496792620) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029942616135) (lf 104463000387596) (lf 61029942616135) (lf 61029942616135)) (lf 3227975)) (node (node (lf 56627600613411) (lf 954848888546983964) (lf 56627600613411) (lf 56627600613411)) (node (lf 50033081294923) (lf 8043699252721969889338) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315693613) (lf 12349374500) (lf 7315693613) (lf 7315693613)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p35915 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1052040c053010101f6029807c841b0114106423580ae08d27c8c0571f211a4632e86908797011c1e5407b80a601ea03cc05300f101fe029807e8217010c08545758cbe15d22bdc65f0af515de32f85768af3197c2bc44ab8cc212aa253c661094d12a633084a88d27197434946958cba1a527bbc0551eed04ee02a813a8273015409c413f80aa04fa1e6c04707990f3e02383ce9f6b0e4c7da50ad8db21aca855c6090d6542a62ac8022a14f188414e47478fb21d1a7cfc0b300a601ec03c81bf1f3e1834196826a9f3f02cc029807b00f206fc30682651f3d3e16370832d1f094296306842c87a3011c1e846f9832614921c4c0bb08e10e061c486ab0701080613b80a9040208ec37c50a3809602a4120802900bd040e060810d02054286138909f816a0ae284ec1e71f1d426e0c780a28e07022c0478524810b1c0c0424121807e048284cc0bd0896028a81bd03700c5425e05180170215425614782b8a1272a6c54c833715551e2605b81768dff02143c486fea12309f410047898fe21e22847c0570512028a846c0450516028a821c185009a410a845c08f01420ad2844c44b0a49421e04782b88e0f1c1c04250858116027415a433d8d6e0cf2841c4b320551bf637e8084a0d70c1c19e41fb83f6080a3eec7f70fba18f239ac33505f91be602f86f90e691dae3ea876a8e3b027415c4121818a060c0278307024241ac386871ca1030a3417a50238006021481186e2a0ff010c085819b05e941f61b68300a0f3010c0ce810a8fbf010c06590788ef31f7c3bc507b808641e60c7810a8f0b1db43c25037a06e021283bc03504aa41d60e481f0a0e71bfc0425071a0b60da2837c36d05f941b633e8300a0d703140814221860e0882834c28d06bd418604e9060a0a319548285067819a05da832c2a306d1418e19b83648ec31fdc3b0506181160ae282cc0b520b1417e3478300a0bb02e415c473f8e7e1be63dd86f8a0b71f943b946eb8dd61e5282cc25d0569415e34090558d4a1f8c3fb87f4a0a71d6439cc7d90e711a0e32a8477099e13fc34146ef8dde1e7a828c6650d01413e40287af8fee1eba826c3ef08e11f963f387e48f331fdc3cc504b8cb604341694ffd8cb60afc169475f9ffa1d7a824c1bb070d411e15f82d0a08b16e47c7501f8166407a400c80310024022821c0c52055410622680a2a07b196c15f903c8e7b088c04290230e791cee3f7873a8e671f7c399503f807a040a815c03d010a40ac083503d85a2074c1864f9390061d7a3a7c65b05a2401c34042a98e7a1d3c15446f58fe21bd23a6c74d05511bc631e86a51f261f6a35ec6f10d79408631e90210f851cc6398903b8fe21cf281cc1bb071540de37e87ef0de540d6054824105512a2650d8a2f03d22a22375c0850dd61c1a380c70101091dfe3ef877ea067059c0df50318dea1d3e3f8874ea05f0164816c447014540a681480848e1b1f7c386502b8e1a1f7c38050298e061c3c0815027806a07c280fc05302ce407a384c7ef0e1140960f38b1e8e3f1f5438f471b8fe21c6a3bdc7ef0ef5408e3f886fe8f171c7c3ea878a827b015409e502190061f6a373c6e70e691c1614680b5056907ee39a80850dce1c120f9c1f3001607ea0a0c055028108060e282008283034c0a0474d810a1d343f786fca03f00cc03c501d808a0a5c0e3820c96d719a45b5501b8cca1aec80ccf7d0cfd405e006802103e11bc640086f10fe71fcc352501580aa05027bfc6651efd404e22a853a9feb027c1af44a58cc212920e9cff50ebd07460e881d30ca53f661978fd8a023197426d85d10d211a0e24d879f0d061bbe37787eaa01f1984359500d80da10d2805c11f02a540263328ff89fc73f8c3af50078fc61d563fb87548ddb1f94376877306c9401614f8364a00719bc1dc84b4a00319d432e86df05fe1a527ffcfb700453ff6378876e9ff700d40fa4ff98d321af23abc75706ce1bb43b94ff790023fd640187529fe70b4c7dcc6a51f721d5a7f8c6550d051e6e3f3879a8f5b1eb440187209fdf19c43674fed8eb6046438bc6ef0e2d3fae2638e769fd300dc0fa4fe78f661efc3b24fe590061eb27f1c8030fc13f860dd85428f47200c3d14fdf8e4a3f763f387569fb701b40dc81729fb306dc03681729faf0a4c11a4fd58c0a10342164fd38cbe12927e8c6d70d253f3e32c84bf08ea12620e5c1cb03920c8a7e6c1c904a608d27e5c0cf01e53e8e1c98fa28d2f1b7434b4fc981e600740fb4fc786520c8a7e2c6db1f870cb435943c9808e0f227e0c7810e1f1f54387459d8b2616743294fbf812a026c0114fbd8cae15bc7ddc6a50f8e3ee63f387f89f6f072c0e686529f6b011c22783c89f67011c348867307a13ec65bd832918593ebe22c80a29f5b03442444fab8cba1a5a7d4c65d0ce21a527d3c0b906f20ae27d2c28f0c4d3e8e02c844f082914e629c86b29f4314b43594f9f8dc21aca7cec6a506ca1fd43fb87709f370cc43594f998c863e5e19786b29f2b139435287ad1f27200c3f94f91839e08d27c7c6550d0215a43f187c58fee1f127c6c69b0a0218047c5c24b1f131a943a387d90ff53e1e3218f858c1a1aca7c1c46708de028a7c0c6550cca1a642d985b50b6e183c7bfc6810d763df63f08f7b900620027bcc6550cd213243414f7781b604ea7bac4810906008a33fc6550cfd) (ReplayFast.packedGroup 6 0x475e377849aa3ab024c04382b4a28f451c37451d3a2de12628e8c7ed0d01473e14881cf041947365788ae3074e2b72123c65b0eaa1e3412382d6a39707540eb8652a393071c10651c7a2e20cc403d51c586f20ac21e0c58b0781470e05480ad1ae5470601980b504a201f28dfc197063604e28dec66b0d7546ee05c91b98322028a8dbc379056546d605c91b38326028a8d8c457079d46be14482b4a35b072411a4f4d86f20dbc7a643bb818a060c01e90730e0240ac3718733077608128d5c5c5191146a62df85b91905200640087e0a09f413c27351a78bf2181420a51a5806e03da8d1c0570526028a8d0cfa3233f18142f9519d81b240528cdc6d90d9946662aa91978cf6194a8cac275038608e41115177889e45da8c9c31b1fad464619a821f06390aee13180b500f90ace15d808d0565463e7ee8772a31b0cfc8c5c2c70639462603b8176a30f2f9455d85c717b546162a38568a30712b424d51818dbe1aca8bfc6650d0503ee066813881eb03ec00480f4a2fb11fc252517b852a3f328bcc4d922d945de1c983caa2eb0b5431c856ca2e7196c3e05171816e01f28b7c79f0fe945b623f84a6a2d71e643e285670c6e12628b4c505075a10928b3c50d09d9459623f84a8a2c70cdc187516180ee04c40ba515f8cca153420684f70be2183c28586b8a2bb19342ba515b8ec63f747fe5159845a3f1a8a6c4c1229a126a8abc54d0be145560dd8384a2a70cd418f5151881a13da8a7c13109f145363cf914b8fd63fc28a4c7b1228f1e6c24d51458cca3fc28a1c29306bd450632f90aaa27f03c4254513d8aa2153c011513b88fe13da89cc64909ed44de19486b2a22f13fc88b51358cd23fc4899d05b06cd44c60dc81b3014544be23d84eca25b03b40ab512b8982446a894c33506cd449e11685f2a24b1a943148ff0a2471fcc15f8f930621448682a867ea23f08b418e511d857e0c4288dd0551fe14466364831ea22f11dc275511580a602cc0515113801207c27eccfd9065e028c0298172a2231ac4216510f806e07da886c6f50ef939967328e39050e391a384c027007a029c88681030e121bca886c14b00bd442e32f81f6a213154c2f84e6584f609e4732510780aa147c28d80a3002204ea882c19501a604e2881c60d086544062788f76a1ff023c2a99036a1fb0a3415a50c380be430c0d650fb819a06340ad8138a1f302ac015842100c542f630190bca1ef04e409e80db09ed43d615a90ef814211c2819c0b921de40ca879c5370d6543c605e82b4a153156c85450efa03e059c019826301f619841bb471d84c21aca1cbc71d037d0dfe1cb83950ca50dde1bf83770d6543b622483caa1d711dc27250e9817a0ae2873c01d01e543961b986b2a1c718142fb50e18c3e1b3286fc54d0ae943461af832b21a1437614782b0a1b70a3c15a509b8086426a86cc09d037d435e05e8470a1ab0dc4146905ca1a706440df50d1858e0c8a867c34301454336146819f21313ebe0cf8faea197189c864c5530bed431e1c683bca18b042c00f83c8a1871bd439650b788b242da860c45507a13ebe14d8faea17f11541e750bd8a9a17da85dc5530b6542e622a83c8a16f1b2c81b473f847e1cfa85ac2bf061542ce22483c8a1631dc41b250af8b320f42821c0b3037d40f613382650d6540de14d8626a037072c0f84fc9802607c27d9c38d077d09b6303826a84d309b435882689f5318143594f9f9f7615b27bfc01d03f1200e17186528fff181c137473f8052070c02f873f04450aa613a82a88ffb1a943ba83668ff7061c37e47f98dae3ea23fbc27504720aa60e182a904451fc6065810a8ed300cc0b38f9e85f740ec3b442f385e6192c17d4201809608023f7c04b206d07ee01f81fa8d7b1a6435e4221809e08823f3c28320851f6e34c8f7e8fb319747d947d7806e3f22081c17d02051f5634e903c8fa700dc0f847c78d32406a276c69b09d913a634d84e889cb1a6c272456b8cae15aa2b6c6570ad9018e02580628447013c1114123809a048a092c04d02490efe02083be80bf012c02f440580a210121dec04107790f0e02083c2878301041e04205807e0812101c03f0405041e01e8106820b00f4082440380a2100a030c04b00c10b5632d82d485a7196c16942d78cb60b5a24ec6590939128632c84a0893f196424f449b8cb2126a168c65b05a11a0632a86808d731a6435c430b8d3a0c2a275c69b09d5139e34d84e686231a74188430f8d3a0c3a186c69d06191a1632a86848933196424c46bb8d321aea360c6990d811afe34c86be8adf195c2b745678cae159a2b4c6570ad11c563f387148f7f1f9c3e3478d8fee1f6a3bbc7f70f191d0e3fb87428e471fdc39146fd8fde1bf23bac7770ee91d9e3bb87668ebb1ddc3ae474b8eee1d2a394c7770e511c663bb87188f671efc3d947a78f7e1e9a3cfc7bf0f3d1e3e3df878e8e4f1efc39347cf8fb21f4a3e4c7d90f9118f6401863c8edb200c3e745498eda15223dec76d0f791e563b687948f771eec3eb47b98faa1ee2371c7f10dc51a963ff86a48feb1ff435247db8fea1a923e0c7fb0d491ba63fc86a48c7b1f6c31e45498f821522001c6e900051b9637280028dc71b8c0015091807e4242823c65b208d404633990109faf015c7eb4fd18cba3f4234bc65d0d2d3f2e01b8fca9f9b015c7e6441580b2)) (q (ReplayFast.packedGroup 6 0x10c6dd80451c364bf47268e790a5637b40be80af1cf61a3c28d847d07a6138429480ff0e560c0402380431b7605f40228e1b1a360044002836110d222e40798143065e06bc359872d25e21c6c71e90490246083c19a833f0faa2382395c047008636ec25e80451c36393473c852b1bda05f40578e7b0d1e146c23e86690cfe1f8c3f087551ef61e8c9728047008a386c726872b050609dc72e907d1c791cae02380431b7639e428d872b1ff2412c45d472b808e010c6dd80ff1cf2146c97e8971008e39e444880af0d7210f43954891808e01440268e7309e63752395c047008636ec0be803b0dfa0214395871f09c2011c0218dbb02fa004400280f30286048c0d78dd5066e04c4169889088fb00ec4068827103e20a433490510fc23dec3d18ff90d7212d4141843d08fa40a2213c09b0112109c238520fa41e3ff2982c471260718242ef53018c5e0b4a97ec0471b3e36940218d8d25fa364497f8da30a4e4b169628da0a5ff0444258881ea5fb14ac2978da307b6368297dc6b3065e03ca97cc7590e72086a97bc3d91cd54bd697786b2a52b4a5471252f38bbe17742a58578a5e3026404485df0c160ad2977c0f325db0cbc18052eb8a8e159a974c75505ad4b9e0b68078a5cb18ec31784b4a5c7199435c52e1881a17c296fc26105610a1602280471c360a141418e7d0d96397296ec60d00ee10d296dc33720114b66324865105f94b5e195835ea5ab1f8c969c75505a14b460f39046a42b485434252cfa59e36446b681471b1d4b3e9678d730292371a967c14b028a35c2966c3d51c954b2e3ab8ffca593011c2e183b91cf53f463388fd0a5230cac94852238bfe488a963c47520054b160238d9f07aa3672918c67505fe48c2961c1f72583182c35952bf81d2368a95ec47509314aee0228e1ea573083c72152b7a40e0b4295acd93021e36ba959cdb3021e365a958c045008636c4022810f1b294abe0228df8a55b193425252ab808e010c7458dc3096239e2954c4b112794a9e72981111b694a966f38d9900864a8e0868db4a54336fc0868da0a53f004400280f6a53b010c6e18df5021a369294dc92501d2228a94cc365252f1dd44055295841e3912949c0050026182430681f8a3130cc48c45291826205c2947c75505a54a361098dfca517378c1098de4a513026404482b8a50f0d14420c327070d20464208810910307840f388809197232c44880e9102d4a168f88ffca50701140218355058e0bf2940c58b1c7949fe022804306960bca8f1c6af23c507ee13b81faa4fb193432881d8a4f70b1c93cc329063d49de0ca810aa4eb0e341eb83bca4e7129407b527188ae0f2a937c5530b5d49b633c86cea4d713c480a433d86561aca092c4e302490a1e0c58287067949a6059815d00f1499e1cd8652a4cb13cc7d1526384fa0812930c16101f5497e01b8578a4bb44cc342525982c603ea8c6c1bd08da150253dc33102e605dc06690148c5b1b6433386690cc633843168cd50a3629ea49fc46d00de10d2316c6670cd2338436c862f0cc618b43148655231a0cd41ad835d06aa306449f92590a161b2c2a9925d24be17ec35287f30ece3f9418584e5043e0ff42fc525f8aa618bc31691090be60ff410f84e51fce0c2a92ec50109fe326c65b925b8c0a403a92cc6d90cc629ea92bd1310a8124fe36c893f14f71864366493f8d620cd449f893d0a16147c36580a30aa644242f983fd043e0c2c3b287b309da139408f850114f6326c92ac06d24a711b421a518d8cd2198c3338ce1135f1b6430c86ce9307042c17e489f864e463240ec81d113e260c0748a6e913f039407689d8903b26bc51680e7177d2046408881d01da2052420c89f106603a4420489f81ce039444f50978086425a928c045041a0064051524f8fc61f142b347ad8f5a0552926c3270d65492e33b86cca48317f49204fc38dc23f0a924c6750bb21a42923c4db094945d61d59175093a18dc31d856d240e0b4a8bac79d0f421f243ae9174a48b18e416a52438c5a18bc8fa51e98cf20d2c8f45241874e17142b350498d621aa4824523f8322468a91ec6650cfd48ee358817302e200cc03e517b8a9a42f48bd85f0a473103421952298a9648a291bc6a9080e10c291ac3310c1a01dc13752338bfe078c151824ea193016402b90c8a40b196c90252318dbe1a4a917c7a3096d48b602c8053085d48ae28380e723ed48a62e78574a44f0904759522588363d62911c1e30add488602c805509f5436e86d838aa43f0e44811521d88d2150a90dc05900a648663028432a42f141488d4ed183d2411a766c60f0d753a567688ecd028e3a5290ac7e324271d547fe521185a6483e3ae87ed1fe14836029805704de09a430591dca417135c25252098ad2481e3e48758a3ff0cbc029805523fd10061ff8401204548167dc9046a4071f8c456c755208d217e45681e103d2217a456c85503c622b2900c05900aa146c27d51ff837605ca8fdc053002e001c02a91faa3fb11dc24d51fb81ee05d28fcc05900aa47b28fbc4750986126a8fac49b23e70b4c8f8c75d0f4147be029805502e547b623f84fca3d7001c00c81f0a3d31b6c36851e78b22194a8f2c32d00a6001c02b80191f8a478e8858270a3c31f043e48566a3bf024c04382b8a3bb001c00c81f6a3b7171c43351d18eba47428ecc2bf1fe5) (q (ReplayFast.packedGroup 6 0x51e37d809b011200ec008804b014e00ac383828304fa11c47248e2b082e01840a18147050b46fc6e8425b808e39340218db50966110404d80990f0a1ef41e185150afa162c35a86271cb103fe70f892100020f4c04c80470076004c49c80ff1cce367c12d8e7b11c2360c01588c70d621b24909872d050a38140a1832b1c7a08d410782011c61231e47081a30a16246429988c69233011c6c18e670a8239d43548421086a2462470c68f0346142c132847d0a821aa490992f288fb14cc6df86b284cb1b2423e425b808e0f8c73a853307a6096c13286b284b7026c044825a81ff248400080ff11c20eea6dfc09b011210ac2384d8f808636e41ea8dbe92730044002866101ee341243dc6a9220e15023f3c65d0d1e1b7426c8e71124a0eac1d28939215624321ddc3d30086341c6dc83d507b236fc6e285330d1e4aaa07fc043077603fc6c68dc50e5a1a3c97643bb87b23674132c72d25264a7a07fc4b30132004c1dd826510f6369c6c5872d01fe1b241958e45046a1f9a43dc6af0d620014009868f03e23f0c1804265800a004c13281f0877712cc35883d325061ac46d38e0f0af61b2443d88a303d224e2018c097002221ec19883290e5a04e46c98d6d1b1e0704018804b07751c7638e832b0e5a364c1208d6c9c3f248400083d3008e01140218011000a343470d8e151b62365470c84b307aa0f6470f8e250a661a3c97386b10d92484c079847d050a0cac43d871d1c254b9e0228d0d2557441c359529389b24bb2879c89121e54a0e34792f2a4271a3c00983011f861f4a883c09b01124c12872c24100c541f62a58574a09712cc40f4e359b2a162c6d446eb808606040c48dac86f70dec87244618dd61182717c36d2511347604b8011202a3466195813a92e31d7416b49478cd23fc24a1c681200e0b4a490c001008e010c4908e7711c23702490c921000124f61ef83e51ccd24860238043124236ec257893c924312b449e491d9c9a394c1eb8e4a91c312cc49e48d38bfe07a416b88cfa40e15ba463c09b01121acc12dc60508e103fe12d87d28003000402380ff07b70f6c73b8e7511770f8473343db87b6229e74183d51cd90f6e1ed83d71cd5226e400905091230044002816901e507ee0238e4d1ca60f6c72840ff800203fc02380430a5e07ec7268db51ca64bfc6f341fb87a6026c04481fb08e121a66ea883b865204e23f3ce35047621ea213ce7b07ae39c20fdd2fd000203fc21381fa88fb022400292e6884f011c69184019a360f5c68b41fb88fa14b40fd8fa91c160114710809906e6100472141fb88fa14bc2968099008e07ec70286051f42109c71e837386e643a2213c045008e386c200c20f10c507ee1e980990112011402183d707be38646dc8deb1c0639c40e0811102fa100435984270c1218342158e690bb20ad46c08051087e15f471d80a7041e07ea200c0431b7205f470180990112004c3968143066205b4197832b056e08d46c08e3b014e100401490c28e5b004400280f288fb0044002801325261f4c885847d1f411cae33886908e3b02640098237046a10046ba82391af11b26008800508fb0cc40794401847609046fd40ffa55624f2000d2fd07a6011c00085270a66395473c80ff1d220f6473740ff9a4a026c0448011000a417c238860525f5000600080ff1d0a0f5473740ffa5fa000406383d30a5614a407f83d508fa1004725447d808a3862200c40108fa099c00880051ce21acc34792ee88fb02240028e710d1e177c304860b0ae601f470180291b0110062008e710d1e10de30185de8803099c3598401086d099e008800504cd10de04c8011000a004c0798331065608d47174401887210dc71d8285080202ac0578d731a121c7221bc439016210060e2827d009e010c008800501ee03cc33086b31b72058c1dd8dd2850b026404482b484cf198407b40ff8a524bf400080c7002200146908e511d0e1a3c97a80011ca2031c743868f07a64c0c00092fd1ca2031c7438e6b0d1e14ac07f851b0d62004400280f304ce0a142798161075339fc20e8d86850b0224303923a84cf2474490889b20a21f8c3f087551ef63ff480488c7066a06be09882c7063d03fe97e80011ca2031c7438e6b0d1e14ac6f884bd0136025c00a8525082a39fc07f82670cf206ba133c09b002a105473f8051008636fc0be80451c3e022401d8005074e0ea420e8d8702c20aec03e8dd91c82099c30580c504ee02b47048947038210020d7c91d121a226c334867f25061f8c90988c681ff026404b8089000a441c03d8dd91b0e051c20e883a818f0f7497b4001808e39d400083e31ccd00060638001008e393473d868f1cf212f404d80970a4a25ac334867f0fc61f843aa87a3096a11ec4538ffd11a619e494140c78002011c0638e78819313fc8fe40c7808e14ac6f680af008636ec0be809b012e031c72e8525008e010c6dd809700220a1436586c9101e39f4941843d202a40ac0628dd4818f011c2958ded015e14a40228e1b008636ec04b8011066a031c93686792506233c80a8dd50fce0c1c21b8e310bda39ca063c09b012e1492000c0471c9a39ec3478e790a5637b405780431b7605f40228e1b1a3a346401d851b112203fc4a089430cca41443f187e11ef63fe435c8283087a40ac3808001018e032439987dd0b0a081207fc4bd008e) (ReplayFast.packedGroup 6 0x86c8c287c50e6d1c3600e800903ed1c1e20a90bc8dd715342bb46e7a34e17ca364c65105f1144e0e2926288fb1b6436840f9806e03e221bc4ff0a0e141452f44038cde19a43368cfe877727ac4e983ad13b50dee05e80b90a790c5e6fb8d8b1b8a1c246d3425b875a0eac56d41ad990a46a4640417d81b649aa0b5c47f09f103ee0cc80fa828f140c80541058aae008a081c66520321ae2080c6050ab2102c2f840ff81fe040450581e7143104060f081e3145903fe4fa8a0303d227da060c22d04d502be7e181be815717f42b340858cce151c9278680806317f47c740158a8e16e434087e30f8a1f7434f85668003000400a8085008637041eb8db8800300c429385350086005405780850002341c6d68dc30dd602ac0fd80ff035a03046b740ff8882010c0448005238e04146dc8417085236ac1c68dbd0186051427184030f16048a060c043002a00c404280af0a6a149c6e186eb088236b400083d3004e029c0a580c11b8a0f646dc40c1808601146d8803b02fa36cc13b90730dea10dc02f8daf046e0402055c6b1077500c60428d8f002b040c00080c1015e021406e8823021a02ac1e984df0cc212a423f814704b614ac0b583d51cde12cc07f893707aa026c0448015000a243420a8e690836138c0188dd302ba01ea0b5c52b0136025c00a80111d0a39ac259893701fe243420a8e7f09c610746ec803102ba04ea07fc0ff07a64c0c29b86b3086a0dd40b5414781560f4c04d801508b614d429985271bea37ac0a384b307b2379449b83170d921acc68e8dc709c637bc20a84291ae6470c1bd40ab8d1e02ac22d8535062e0f646f5446189fe11dc24c437b808a378c13b804b0a4e4a740c4844121050c5e74385351bed0a1e35c8f7d1fe1080e3738202850b13cc09d428386263f320fdc5330d6506b6026804b009e026404b8011002606b46b88d79062e08d41988138835b01340288089000a04148e384291bad05f604c80890d1e43a497885df056a197c7e1414787a602646848deb07b237dc34790e925e20dea081c10325520212081c085028e040c1db881e8207051c00081ad1be602bc042880d02fa011471080c10132022401d81030e1607ec81480a7015a36247218e6d071a00bc1438e3304a20ad20fdc0451c4209dc1418e431c5e39820d6c085114e051c042852f20963a2a0a3c085000203740868df31cda0f54741852f09563a2c259929a815f00040578147035a043c72941ad808636d20a3c00101ba02bc9528085028e392a057c0431b6a021482580af08c207ec2958e54815f11847288085087200040218db50076379c40680af0e0e010c6da817d008a385401d80110e5e1c040d6828304fa050c0a28e49050a38aa230c461010a14d42978e531caa12b440f4461808636d40428de725fe207c72984b30a4e395221bc24100bd05ae04b8089037e14dc0b2c16b0d65049633484b50f4e452a082c097011200440028165107601e2080c0051f910216023800107a6026404480431a3639346dd80c1010a040473b81251bda04340be81050e1a1cbc21b8e7508c2029c0568d831c7a11f46df837b25bd118602380431b7605f40868d1b035a11840a5847d1b0510de02380431b7605f4060810d020a1c3439787110f7a346c04b80890022001405781ad08c2050c0a581451b06375403d80790276183427086b30a5239e421d8512850f013c0e286e2824b011c0808e770a6a010c6dd872d01820494102c1bb0601049602280471c36010c6dd8097011214ac0df8e7906f214d40c48e3d1cea09dc058843b101e40aa080c047008636ec087881e810b011c21b8e75010a22ec73b4085808e10dc73a8001008636ec0608e4d1a360f4c411810d020237b429b852b1cf21cb438e86b3010a182c2ef80fe810b10ec02280471c3602640448769010a09dc1418e3d1e9a0ada042c7e7008a011c70d80990076004c04287010e3e1dac39982051c6208d418185e70bca39cc73e8125050e375418d8e5c8fcf011c02780511c62179c73947698132022402380b1238a38f2102c1c504fa0f4c84882050afa1774964472d8d1e03fa38ec3750601118602380431b7605f401d8461035a1cbc383c70d02051186023814b1b06025c0448047002200140a1814510d201e221bc047008636ec00084371bda04344114437808e010c6dd852f0a6a39e42578e76878715d4132c64d0951096e0238deb1be20f546f640ff808e031e0558e671cea0f8c73d40ab818e39c41ea8e868063361c1ea8d80800324840008099012e011c021803b1c3e03fc12d89390062399c6f68dbb1b3e14d487981891cea096421d8d83009602ac2108fa71c7a09dc230403192720f4c02180311b3a36e46f584b30a6a43cc44880c70fce10dc73840319272142c1e983d9078614d46fb868f00623794944887b06f500c602183c30a6a36b42598d9107b237dc3478533088224e41e982770d921acc90982650e3a470c01846c98a1621ea1e1c38d07aa110449c809b0132025c01d92c51b1e37c40c484b321e609646c38fa71c821b243c287bd078614542be858b0d6a189c74446c9809609dc054870684b340cc80f82590ed1096e07f8921008e39347258de7028f0f5429a8e5081ff387c490800107a6011c0c080ff1a2636647268e4b08820f541c68e5104b6051c6be826508f9)))) (q (q (ReplayFast.packedGroup 6 0x3e3c3f1863925a54e0e31792b6a70300cc03c537fa1221a129bec65b0e4a1ca47ee86a50c6a0b4a9bdd20723094de623d84e4a6ef19ec2ab8652a6eb07a40f38aa8a6e700cc05a8078a6db1934324936ca6e301cc21a4d4b8caa352a9b7c65522353366332866919b13396333866919c94db610485b4a2431954890536b8c9e0c729b4d36905a9352e97d86e90c5e352a9b4c0dd0951482690482d6a6cf0b1c1a8831c945b2ec42848a2ca6cb11fc9b1c0370951454e804811b22a53306660850119314d8632e82c70cea194a9afc65b0f194d760f4933c8ddb1bb4340535b858e0c92993c29f264d4d6623d8cb8a6af1f2439653558bfe1e3254dc1e903ce2a6a9a9c4ff0a0a32829a8c4ff0a0a2eba3ddc7bb0f054d3e074849aa68f1d749a3534d8bfa4d2e1d691d2994f13fc2828ca68ee71efc3b9534983ce45d28b5c3ad22d54d1e31782d0a68b03a48af5343875a44029a0c0b300f126d607389b4a67f18fc32085aea67b078457848bb868a22ea99dc1e715554ce609a835909f21924368476d8eda1f8299bc1a3225141162a386672089401619a9004a66b481c16b5333858e19ec17c47158ee61c5408c533189ea194a8e9c65923a54cb632c932d0fe94c7e1958131263d4cbe8c782d6a2af455c16a532d8f3e1ef2995d1f30f794ca608d81528e331e8438c8118a64f068c1b453258ce21b32982c66726094c8e01a808092730cac49c52678732499a4b8c9710d494c860f482d6a63f13e432186b2a63b114c051531b864e0b1c19f831ea6333e24126531781da457a98ac03500f54c4e61c8509148d4c3e3e587cd0eba1e7c98782d4a623111c29d515fa486457a987c63b093d4c3605b807aa00f401c33f530b83b60b42984c487026e13e2983c1e723094c162dc8680a6071d6c3ae879f0d4a18cc24f530186aa4bfe33c86d0a5fb36f424f52fb8cb6446a45dc8bb0da14bde16392f586a60c72978cfc725df0c740cb813aa5db3eec2b452e78ce616d296fd0911fe14b567ba84a4a593143427252c58b8a2e92955c66d0a1a1af2954c5c514ad4a961968feea53f195432b8bdca53b43ec29f529b8dae371a483c001120d4a4e979857aa5070a4c93bc19706bd1bc633786f0a4d7046c88e5263803e003407b524f803a4052909c0dd05a547c623580a2a3c7197436e86b2a0e341c47f8468381d21a0a8ecc0dd023605d28e3c6d92495471607691a883a7074c85a51c38d3a46fe32d91d8a3770cdc8288fe3216946ae3cf87caa3533ff48039050a34f19dc2da4e739ce6201a8c0c4c1099631ea7fbcff70d7545ee2608bcca2cf0654069813aa2c3076c2bc515f9fe236fe3f187550f3236fa8abc63b093545360ed914ba5aa1a12369c3450da5396634c8e58a2471e3437487e31fba4c04340510781da0b5a83ec5cd20f944068b7849ea1e71a3c6f350e586a60bda861cfdd05ad427607680e91315424697487e2a10703b4074897aa0d7463c1b450558b8a226a825c5c721393a2623a8e88a067039c3415029801a07da80cc63f0d65402e0c683869ff70abc13946d38db61b4a7f7c65d23013f2688e81d3208d3e464008ff09e9b0cdc60c4bd18cd22f42794c3ab1f9d3c2e2da85b10ba20f22781c46909ba14ea744c0ed0cd2453273cc46b086939d60f785789ce71f948284d4f952203b46664d4b9fba0b4a6a2cd4b1a8a1adc6a74e67831a028a72cc78d0fc6414271fc3370fa9226600088989c670a2415c4e2f8fc619fa70fc4a11c0f47c416b48f9800223e2369c5ed0da537be1f785b50bad371e33886d08fdf11143f74dbf893636f631d82d29b1f1a748914d8b8d32199488d4d87a0aa1a12053c0a7218535ce302915e840300fc10040858b7202126b8c6ad23c509fe13f906a8183181c0604029805243926b7c6b122f50f0622183c09ab716e48d54d35851a46ea697c47b22cd34761959160844309fc11047db8caa1f6a142c1990509240e0699276901b02dc8e3472f8db61cba3c7c60322ad05f60cc817c85070a4c141472b8dae1caa3a5c19922011d2636b8fee884b0a447c84423916a196c2fd80510096013c30386031116255c0f4824d0e9634742118d350d49108e68e860312ae22d4406804b00a217ec0278607111607a412687490f1e10941d38903075a24b43a08f93124223747f28417009a34bc7858f29084600d4285808109d204c44a54d2f9a3a180c4ab88b5009601442fd804f0c0e222c0f4824d0e823e4c49088dd0e96196c1198ffb1ab61a9268ec60312ae22d402585fb009e181c44581e9049a1d2c32d85e71a3a34bc3524d1d8bce180c4ab88b5101a012c02885fb009e181c44581e9049a1d243c78425074e240c1d6892d0e823e4c49088dd1fca1ac402684230a1613a44a584f31e0624660e58ffa8847014402585fb101a013c445824d0e921e3c211845b12312b6e31b84ea94bf04c427d4939826224de27c865106452486026804f22392466354887a921b1164470c2950145231e703820f1c7d22ee325831c914f07a412646ef8dde3de2448c4a901ba0b5a43dc4d70a7521a60dd8540907704c40b5481f9fca13aa407c5cd0d260b7c2d8480d8c0a246a3f3c2c705e91ef607491f68f4f136434a478b8cda1ae23b5c4d722f91da61a286ce8e5f0d2c936472d8b7a078c2ff91848e3f16f40f185ff0e3b) (q (ReplayFast.packedGroup 6 0x50e61cc8414a0ff41fc17c452d8a9a14b23abc75705a1338e328864f2871100e2018ce2a9070a5c10643cb88aa0f2aa40c33706cd51fe9ec918f208d51f6209878ea8f70f6473b5479825613e2a3bc67b28ce194aa30d4611bfd51d61518248a8e713ec244421983c20862a38c1e1208d51be17c946d81ae194aa35c08d01160d7aa34c3dd1c99519e164946691cb011404c88e49fc73f8c3425461a8c238da296c52d0be5519e1658022a8cb0a6410646ff8cca1bfa143c665050d518e09784fca8c3083c70a545f88f61434801545d8a16329a912d2251ead516e03b84309b1f196c6c75457866e0c2a605cc0b0a1a3032914c6752129485e06780d10ca5425616582f4998306441af4909a08e0cdc0e948c3a4064142296c54d0c0e15d4303854d0bee114c84a8c4103de07b40ed860f0b6e14b431392291185241e28092aa91cb010c04b835f05e5230e303833123c60164a2b88c3120e2394209945c91cb33c46808c2d19ce411c3368cc091870164a2d841328ba000448488e5242e230aa2ec3312262008ca2e812f00d605ca53dd131014601ac53d545da8ba028a57fc66915fd515e303833123c6515aa2ec12b0a3a008c867c48709f114b6303854d0bee114c32f83310d66425462090cf03de07b48f18099013a187414c829b0bba14b420a801f287933062868cc099cb1a048288ce4a8b7511c34087e30eaa411c6109459983251646175457a8ae2f92296c0590826008c097848709f214a429683d107e951662868ca6a8af2e345f38b99242f0cdc3ed50cf80ee48d4206828f0572022c0dc8a7aa12b0cc4138826b00d64252739c6550982485a660c7530eba3dec3f686b90d023402620c3310a9a181c11685f318663104098893706420a6c365819f21a1310632f854d0c0e08b42f985f708a6330420a839918813306619854d0c0e08b42fb80590be60cc403b8e75246a102c138828f03da0ae404480b9004604b40b94ca79ce64b8a620c22d06620b1c9c79199206e0c72619c22d113d0d061a090ce9383181c7e149bb986626ec26684bf138130ce6208c33098e26fa61acca7198126ee4dd84c31869515614786cea8a72f342628ba4a41307a4904545189823352a27c3fd0861513666689f10986339aa25c4cb09a2275aa24d44b289232daa25c4c1099e278aa24c4c913b5268e5d284bf099a26b24ced449134612fc4ce5449899a130c5a448cf919e0b42a23c665288b19a467454438a1a2f329c3c1e9270d51062808bb4a87f04c427e4ce38cd6338aa1ec10b06020bcaa1dc53b0a86147c8985439873a4efaa16d42d16b150de2dd8cfaa82f19b4a0b54358b8a171c5705433997a140464a54318b8e2b5aa0fc3ad283d50be28d914ea85b078c575542b96f607a45f2542988ee13fc08d84e7222e142c1fe853d02ba10baa13c2a31e694fae9f587f2a84b4a5c35d54238ce6508a3d2c7cf0f49508e36e84dd284317443484ca58dba137490e4c97994a13fc2808c96994b32fc2828ca486b30cac1ac8129063d507e1d58c6aa83b0e9c2e49222a8370eb41d58c62a8330ff4275535988ee4d629dbc357276e0c729c1c46d08ca028a2aad3830ad104162aa8104a82f1e8c7bd847b0a1a12dc7fc873581fa1cd28a9c50d22a5505631d84e6a8270b5ca08c0dd0955454e3f187e10f5e3dec8a984e69f2319947c8522fa45e1f82448cfdd1121260e33d8982a81f04c498d540d8162117a9f0c11b27c1502e10f824aa8134fac3a95407875a0eac634504f8cda11ec286904f1ff150163cc91f6a80701cc0bb533b83d24cea7bfc0371efd4cee99d8b22a18707a4861824ca803078c4c753ff852a1d229fed18f05a547c636b874908b2371a231c46323e147b609891eca7f707a45b753f986fe0f429fbd1ab0add47ce07491f2a7eb05c40b993f3806603da7bec5d30e551bfe7f88f7d0d75101637f8404901f152c40753f18cee1b3a9f7c77120c9362e32a8d8aa7db0ff488b53eb9fca139a9eac00b27a94c2e15e930aa7d30b7c18e53e78a964f963048574a7c700740108488a65703a499553ad80424eb29f0c0dd02e13f3e1d28fcea68b133c9a245778a9615da895c66922554f7e28586d0a7bb05c40ba80b300f9465e32f854b232d446e892875d05a218d4317911aa7b718249b853d985460d929ebc0011031003e02a800f27894f5600e80f6a75b007424493aca7a74efc18e53d1817640329e7c10b05e54f36228845311754f2e25286a922b94f2655d85c117c14f1e32a8d86a78b0c7c1908057277d4f0e02a805706414f060008900a77f0b341678022a77b015402981749e333c641b18f34a77704c419593909fe7196c7f953b9868a0e12892c7ed22494ede14a86cea76b0e7401153b38d521b3a9d8c5eb0ca54ebe36d83450da14eb632f82cd0aa2194a6decdbd09cd4eae0db8386a75312f425553a788e618ec9095299a5321aea4c1c33f058e260a9d2c1e105a11e2e286878aa747143497153a18b6616c49cfc45707914e763049228a737197c9ccc6090679484e90984a8a72f3edc0f85395a5a620129c9c11b09d54b2623d92c8a187430c3a25391858e0d5418f538f858e0d5418e538d8f1a4e2e3b88368a71318242bc532584820b5a45dc6d726491b4e19386d30db622ea908c66925f5352e6a586290c6a48429c3d051270b) (ReplayFast.packedGroup 6 0x48c40fb8e051b0638c615c82689b07014c6c180571c6208fca458851042a38f2ad2c95b0b7a21aa4a7d1f9129d4be697c82d4ab47136c25555a18b8e079c848905084cb09949c4559f89fa52b427b559d865209441468323032e028aacdc6a32ac3171cab042cf8a9a007c11682cf224e42f47e38453026e1052accc05700b242f273ac60b1ce9565e11683290182565613880b500f5564e2a881ed2711509619b94252901564619b94eb2901097632f825cab1f114c81b52d3a5a618e42b5558d8afa175aac5c5fd0aa9562684685b094132a340f38a08ab0f114422c85f084bb09740f955838c720b429aed35d0cbe1984ac18a9ea6bb197c330935cab0b197c32e85deab07079c5af552983c62c62101c9e30226197468983012a52080aab3c65d0602344aa94c1bb1a11408621480b72a5132e62ff9566935b06ec29f4783a042159a101c661135a32e42678a6b01ca2eea0e0c783038209dc10155818a8e478265cc65d197155fe0768a58aafb067c29f4cb9979e19743308cb901da29f2abdca7301d228caabcc4cf13c1275e07489f0935b19844d6898101da275aabbc67b05f955d630395738aa617caa5ec1e711854e2e8f491b50e5d47c61a291f125361d2419386db297a4e2aab8c5530c3217caab7c6611f3555b61ae810aaad71984ab4c2f505f2066ca37810a81f713f407d84f6aacf07a42aa55658ca60ba42da55638c3216ba768cfdd1da155860f38554aabf1864397480f8dae203c3a451b588b246d2aaec6191175556e2068a5eaab311642289108a9270664a4955578cee18642d85295a52a383aaa8c03d008236ea9c3c6b102e54cc60e3910ea19b19942ff9386962722ec866874895332cb458981e715313aae9988322829355440a48eaaaaab18242bd5553819a034427c54c580ae0a54a62555182963aaaaa7c449079d553636d94bb0da1552e29d80bb0a7d552632c85070f19551e36e84d90d213d366248f4d19d1550685d86269d573aac0a28e9a82930524780553faa8254fc5865545960e2af40f48aa8aa8707840f18bdcaa83550458285b9161555062e085c719e954fe67b85bd19f554f62e48cf6aa7736cc0888e42aa73382c0888daeaa6f083417381d0aa6b02342384123818a048aa99c32f02e554c68e58234aa5f065c18d90f6aa5b138409d552ba3963f5a6edc67d0bbd36ae6d58ddaaa53111c2385527872210fc1df4dab822236aaa92c08b013e11c2a91c4d92001548615e830caa3f423c44f54ad833204e21c0d4ad1b2d0bb617682e507015476198860723c5546e36e85428727113c1c983d0aa330a3c8438fa48c2b1eec30a54f58c0653d2a8bc40d09f94e1628d84f8a51f03a494753118a324c4427b4fdf9fbe051a2aad3850c5615529c2d3850d01457e283915eaa2b037425355138e321282a88c45108293fbe3028feeaa1f0d241c0550d882613daa85c5030f19542632a85091cb1361e32a85091b0d541e36e84dd0d215416195831f0c8a540e302833ca05b063402a80bb205954061bb81bea9ff063409c54fd8c1a0acaa7dc05700a609a44285275888249d28d0c3932342154c1e8429180ae0a4405154f9887e0e441de41d7846a075c2f854f7816e111c214807b001a1052a7ac54d0be553aea758770a7bf0cd49ef54f38cd2483aa78c553224d446632586490262453c1959118a9df04c4a76c32b063d53ae3b094e88da7192436984f6a9d30afc18654e78ec20c32a72c09700224934359832f0271538e3b0830aa9c33eec05554df821a37daa6ec0450086536e327864705f1536634e82bf0c79535e3aa869d057e4e9c31e51d7a3ae19fa88fc329223d535630582650af1534e893822d26d5449e3039126a77319ec2da427f8b56519212cc6ad04b106160c2827ea7171b6c9dc532580ee440a434c6e110d14a7e3068e7481830ca40604029815200a291cc6052471371e36b8dc6984b1a64612506b8cb64a7a00ac6570029203e339880e848b09149924247a0d63ff2122c69f048a091c9c553258f1a1ba43b88fdd264a0da29aac65726a9534615782ad0145533e28086e8a7fb1b649fe51f38f7a0afc8f94dc78ce21b3414d8dc6a99b03947fe54cb89ae14fa312c6770c4a1b3aa64c0ed1ff93f3e2828fcea98f14842a054c581764102a61c14729833f7c7fe54bfa2661a02a5ec383236b0a3c8da54bb869e0d3405154b98db20d34367828f20914ff628d8540a7730c9c9dc523da7fa5202400c80124793fee0358ffaa96f17cc21285b4a96b014c02c8432a8f739b4a3d8e8ca96745dc876842ca9630afc19b8756801f0cac02a80570122024c868800e8a9f153c2ba54af89fe1e32a56c10d1b6552ae327864705ed100e33284028b5316a432954a9865e06ec0bb54a78cf616caa52c47f09064052a51c18d202952860bb8173019a4692a4fc19102dd5276011812d27893fde19b8ff7208d524608d9490a6a34d445de850117554a8e6f392a31b31526e15f948ea9330c047ae41e583ca411aa3fc1e128fd525e34e8b90984b1a6c34e8c24a92b1204254522780aa015c1914f418d5605da793cf41244e3c9a927d24f0469524e0cf831ea923087c8b1548f866e0c32a46cac30a0a2b12a45c08701260ac2867c12f219d0a26144828f0be552260cb9014a227007488954879b463704a42c10d1be5))) (q (ReplayFast.packedGroup 6 0x1ebca0a830cabbf04e409f819909ed2b7e735841b1cd1096e12d8adf15cd577602d823b1e4d576e1bf83c8a1b3023486c51cd97422e6c1d68b9c95bf473412d83a515bd096e12d91cc80ff02cc03f55d98dc24932aebcfa307ea57562238414aba705cc0198170aba300dc01a817490bf014442f46318dd218c42b352f1865208b41678c4125e14a9630392a4ab9f033409d530d80664c32a3cc0cd031a04eaa1bc0b30b8b00cc03d45bf86fe0f322ddc5bb0b862c120d6c1ad286e17142df8cf4a86f50dc67b451d8a3a51e2970c60525c1573631f8f84ab97008411a8295020156ee0f395bb05ad57262ad921e9bc737846f2820f1bc5571e00e800903e95716303822d065209c2922c7c50eaa49142b455c383ce0afc3a755c1a636227c19f80d3239e0bf2872c2c721c902ae1d680aa9f1f18c47c7430b843e0c2aadfc1a724b956f61988170ab77481c2b54cd98c5a3362adcc60d04d217b42184d19a6b6346418e55b78a0e2952adac01f001a03ca98ed31d01ce03a4518531d94e203945e051b3a36629b40728bbca367039c0748a2a9e570164022829926393ae602c845123653ad67958eb91d6208e475a55b3952203945f255b188d210d2ad7cca30bfa33b2ad6c199202956ae163919c9b6b394c6da810f1b315696324865105ed558ea3285f2a2ab1b841979154a93f19d4a36c90305ed516e3068470a7634a9c6f353198c0201742849318a2a711ec8a9536d8c06437a94ac0ad0e994a36260928b88ea0eb42828498a47b181c11685f6a43f103487151e780f202dc7ea51db816e01e28dcc073086546be195900ea2931834a2d50c78c9e191c17a50b3853646e2858c0f525451c0605687009e870cbc1c34f2b9e563d0c11f8f389e57090411d8f2a9ab7065ca4f41ad835a356c645509b8c4e114c2fb504180a60cac8204251816a09448d75053885201fa820c07329393f9e2038fc78c0a44227e0cf8508e107460e8820c8e0309ec3804fb388720f547d94f9b8a9a15e274ac60704e51ee605e87b89cfb036406d85a48b5b120c25445a58b4a16b432945a9820e3f04a7c45a38b4616a2363c6c7276139ce1f790b29c730b249b693768f730a3c820478187aa431a28ac4ad24ea14543dc87809c5b0e5425446e789de1b9a70bc0b92135035606a946c9c23034c0854e01865605da6fdd15b29d10c4e18983311fad360e2cb91e69aff0cc403581769af74f648c793a49af317fc2fe8b5a8293052474a49df95ee0cdc56242fb86520bea4d0c9b513bd25e64bc89a1142603a450549a181ca039c58c4979934225e407689988fef02b43fb43d181d22ec213fc45704fe16ac01083d0931f263c4c980ed12ed26165788b0709822be218bc45707a1084672b8e15042237fa17dcfc7032e0c720a5c95b15ba0c5c0a582131b621c246bb414b87020bec6bd814b13092b769458df6936b42744da8a3495ab11dc8a484e492b7365c4ad8da692cf036409c495b842636524acd29512b625644ad8dfc92cb083417e4961955e2a6c56a495ba52a08541088e1292b3084c6fc49538c0209324a7cb470a0e283a498c5fd168923be3968adc91db19a473948e388ea130424d48db81ca352a0c2d5990309236626b84aa830b06144ac48c589ae129a0c2d1db030922fe18082f6830b061404a801b12de0f24a1183d0915f0c9c91342218a0a140411048978c0e4322442c60d1f35220e7f384ea90db432c2fa486b857e48f2430c2b92419217e21f921e90b311ec2734185ab32061242bc6092969215616392268b07160c73e4851866247ba3dbc05700aa0b1c7e34517a0a6411a17dce3d0b06384a158cd79056235d411c8d7a856308ec11f8dfc8443253c49841c380ae01540e1418580ae0154158818503870d549ad41858562225c6c187b72b4a15fc2c186b50126014c0038057003201542db8fd1041a07dc6fc8e111b9635dc71381c3047e145c70b818505f6088228bc6b505c21b2c6d885171c451ede049800700ae006402a85b712a6259446d923111de083443081f7115e079c8238dc91bf637e43aa8307042642c2158c897012602442db82b10f6e25944b388db24620d7c47783370126001c00c820d10c207dc70b82111c011ede15888971b0616dc2c187b70b7a21ac0498091003248c41af820d10da215c42c8e168f6f024c048801912b6258446c923106be23b419b820d1c2d0ac644b8d830126001c02b801900aa0b1c7e381f90562160c3db888310be08346fc47b79b06160c003801903f2225c2de80930032083442a885103d237e2158c0070032015c02a82c71f8e07e444f8093010e254c457888503d2083443082b1251a37e228bc0551b96060c02c8e1d072210fc25984e30a2e1edc3bf83bd07b2386244bc67b0b6e49bc2db95632176225c16f80950126016402b85b721961aa4349896e912f558c4b7805500ae4d6c2db92311afe22fc42c88d910ae1724a1188c490b3001c00c81f700ae015419b88ed112e38b442c48bf800e00640fb805700aa2584471886d117e38b60f395aa9aff001c00c81f700ae014c6bf8e2d1c0208fcad68e010126021c10a82b91c7156b60498087057253eaad5cdc9060e37eaad4c05700aa569e1938320aac716dca454d799af237ec1208e28a91719dc2a995629b0725bc0298093010e001c02b80190b6e) (q (ReplayFast.packedGroup 6 0x65c18c89668ad7151c0f3856aa407480c33f565d868a596e193831cacb341e417e5657aa862b3299dd33b157e2c8e0f181e716452946284850514a1595698e898701da26c235ec5090d79200ea338802aca7146427d51b58d9e46d436856518db60d147a1564f845a53d25abc5ff0bfa2d5a9bdc1e725a216f49bd564d83b6411ab25c3311521592633c851b08f9591e2068fc6ac8b576c2da5643890603ca2b5c5bd0ad55906252864d271158fe08d94ea83b308ac2ad81d8ac7b1a4425e89dc97131a6c34e8b88a06b0a24874503181d22772803d0071ff900a601490312069448e32a9122ac771864884430b8ec20c2a6dec3371b7958e631c858c8b83199c2e08680ac6f0cdc82d5635842a418a185c6ab0c3249b41859574ac670cc452b54eba9d60d9ab18ca4b173203944e1562f88a61052b16c1131b1b04446c6562b80a609a2b14c6ab0892404a82dc36720b641428a1c20d239e0a2c13449b586520cb48349142934326d44d08a7501ca2f12b13c01701e5589660285fd184d290e52182d6aaf733644a154c18a7e063c9425415823e03b4a6054098c3a4422982c11f28123ff26dec11f0a06505214bd5a5052e1b22521cb91148603b460a41538a06054c39287211fba3f946de5285aa9606fc29f4fdf9ffa069c7ef49dda50a03224d9c50701da4df49824989931255ec07380e5178526264ee898901da26ca8a1d14304d156cead989f0ac474b145f256219ef646f2b0fc64f21fd46fe28380ed237d58760d3886aabcb57948a254c1a9824c12b0dcc11148203b45c6561983b638fab0bc145290158565cc8be72c270cdc7c856118a9a1ac42ba531795162f6c661931719ed583e327864b0b620ba4367560d88f6143425a55eb8cd231eaa03c553280d45ae2fe916aab8302ecaf554bd8596570256ac4ff15a94eae19793aaa81b171ca5e51a1887a5032227c44f23413fee1978ffaaaaf182421a512d8a0e44b24d6c6e113591e0621c8780a1bb02f486e549d8aa6555a93ac4ad24e90a46022829088071ad4201400f8036003a781c6dd1e05188e36c8622a86f059ca1b547982b651e20a0c195028137be6f785dea2571964895548586565272a37c2cb28dd446e32d911aa24b195489253038cb24c0a785c6731e1500563338014914f17fc45350c38bfe430a99cc10f2909003e003800e8a47148c99c537785924dda8c6c6e1231939e60348e7891c317c42fb845711c1582e32a865b17ad3ffe01b8ffeac1345f407a5607806e4b548d2524f8636022c0469489249e03346bf46c98c921b22b02c4d90dba14ea082c0f101de0412af4c60908d210b22dcc5470b721304af456038c1a0cf2b00c55d0bad0e0e36d8382abff16e42ff9120abd357a495e55fda39e0c723b9c72d0ee64192afdc20903b11af632b86bcabf319b419b9063252e3fe2afbc4d9094d57d626c810b0196035c253522fa45e19faaf9c503023e4faaaf8c60d2add47f623b91fd27c2139aaf7c54b271145ae282916a9cb3195472c55ed8c1a44da960c65f258157ae22690b2abd346ac2b346ef8a0e039c37788e2abcf069c7bc95e5a0b65202ab6c35b24d955062e69230a9af552c238853a839b07342b8910ea60b03b42838152892f125c0425207a60a1f8ca6b87e0a32715a49039192881310242194f8980ba14247c4824ea89707840f18bdaa80f186488485f90c0e10929dac67905ea55b417c5349865604c49ee4c718cae19646384c6d8bee17c414a862693932724262944a9393272426484cf18d927264e384c113911cf6027873ca5af1dc48315225846607628c9c2bf05a9451e99a9184a1ff0bdc17c829703a11a5e26c8696a1b719648a3438387061b4282bc65520ad43461a28383275d3e6e3018f9aa0d7079c757430b866a0c2a757c65b0f821a943e4875d1d5d3b362ff81e90f8a1d54757d5830ad11b062a2862b1d9a17ca278d21f0c9a545a186d2032289040e08186610d5a13c4868829b033e1b2c96b95e5065e05dc06684590e0613cc86580f7234a002c7fd919284b7501c63a83a71929040e27890d10536067c36592d72bca0cbc0bb80cd01ba046c02a833508b2183c285833f02fa522427986e1216e1acc33d85fb0c0a43fc32982bd05d20b64164838b017a53443018543097a040c2db859921b6096c1868b7d196233e45f38ccf185e2c3c0f183ad119d0c363e38b7b17ca0c34586425b83e60374a1193b50d822aec5538b0504b641aa360c6c1169a2c7c5b9934916c11b061868ba5176a2f6c1d381e3244a3aba186c1e105aa1d4c7bd8f930d820c343368c18a76b32345be8cb119f22f9c1d388d2a0d707a47014103897a07cc918906b09ae040c1088b0d286a2c12835d06b03e608445868ae915e62c3c33285050d79040e1088b0d02062c3a86dc0f1276913c685b95e5065e05dc13395e50dc20a6c0cf86cb25ae0cbc04494e50c0e436c14d819f0d964b5caa084590a4a13c416c8d82aa8342dc02380450d960a6c22c867b2a81579614d819f0d964b5c22c835f02621492af1c43508294b5e0b9953325ad4346365819f053611647d791a300aa54cc8684a4781ca03a452348cf857e233aa80c0b92a01479e2a6921f0c123e6c91c803504aa479a311c6770a3e188c36655e18b72199c3a743838db60e141c191b50d9d505680488050ec2) (ReplayFast.packedGroup 6 0x205634e8bf88f0b528c0bb47818bb21caa385c69b1f29056e0c6815b037d034607980f501a2129237ec31b0279099e259878082cf02e47194107817a423206ac0d5021500ee2a986070bf21094973400595be3602000c00500760bfc000810710450006000800509b213740b38818813703744a1409988ea436a002c00510c5025e2fe8ef681131b841979038808f10642108ec8808b03a490740438a1626b2002c0052781004e1078d0c8023181c2f94005904600ec37e80430132022415a86e10022001445c884d01d206ec7a1892f0696025a002c01101ba1c2c06e8045002600140f8809901120ad44ac85b700761b8419781bb1e8605c46f188b311320cd419f811b0226135c4658fe329d10046009800503e2026404482b500761b84008804703763d0c1a5809701ee099c45940978076026c04b84d7135a0dbe8be852484cf011401d81bb1bc60cbc3708089000a52a46c9817111e201f4440860929c9011e009800503e2004441680f3106607846c9404380761e143708047008a010c40a86071f86191431f86410cbe099c17e833506de0db41a58de312b2175c47888271f0220a2478c0431a0e231e0868d04913301146f180432a7654e4a43820f2561205601d832d000a004c88592c28f0b00ec3708785102a222619688178c0e1aca40ac099011201140028013056a07c4a304785808a010c322863f05f11bf641186fd0f0a205440b80e51165205e002803b0022050c0798089102e01ec3068d051f85205e303803b065a01140218fc304e6191431f906e9023197c40847858f0a205637e8013000a442c01d81f71023182c7e1478582865a7c02282110b6e00ec0218011000a49fc1798371067e03cc9518827102e2054414870b23511c4634d90568dfb050c0088005002607c407986fd1b261c2e46c88108dfb22cc0f088888d9339644f645a9918e38721fcc6612159041e01d8005008636d4008810727610f0626e900082cf23e400088fd008e010c008800501ee22649eb8db501d214ac4924107837603ca01dc6c907f2417c480803b10c6382c89492891c8500ee04c910f10c6240482e8045008600ec6d980c59b62083c6d7403b8132443c4318097120244cc82e8089037e059c0ad814311e2011c022803b018a384c70d8dcb1aee4abc15382a1009a060c85186f30dfa10e4711852f2575031604c910f10c6025c480913320ba02240df816702b6011c706820f1c7a373c25880c50306011c71e88630002041c2d4870b0e22231c81d87850782391c2f682b12cc638a2706c099221e218c04b89012266417404481bf02b623c40238e051bfa372425882a7054201340c180c52056110421c8e0d0a5e3822899c82310c6026402192b120ba44cc10792b4a267010c959490180264f0400281f707f22404364510fa7820fe441186c90086004c9da910f2c5a44ca9dad2891046218c02280431bc654ec0889539041e36c2887d10f1203174c18043f98d9200044808047060213741fc41af865606ba953c33529dd47f627084149c47011c0228e230882386a89ac60b2add44ce0218dad021e3642406c171101a05ba894c045041e388277bc69b299d3b9e2a395ba9dc70cc403b860d04e53b2e198860b23c525ae2598ef692831b649f849338bfa151ca7046c98d92208a472c4ff23f9228e26091348d93239447880470086004400286c9091603dc6da92a30a56228c45c894101d224967658ee309663b9a451c0050022122c07b88a301d23662451c043000a004424580f72546068c02288a28d9323c4022804300220014364893301ee4a8c0d19129124924ce3648933278223c426b80431b6a03749538045008625ac451c8a322530bcc7bc8335226525ae022801112d60b4c15e93b492d7011402187550ee244a2364d3c111ca24bc26b804500861b22499c8e512d623c449980432782135c02286c98d921292499c0450086004400280f7126636d49518665097a068c7f887ed0eea44a689482f2a7af010c95193d691cb00044808043008a1b24a6e936111ca5a8626e87f8ad3f0114a30569d8aa6469e30c91a6ad374b843269150ad3313248a256978ca25a14a9ec23306454c0e1639158a1a30c9c1a293c321a10f0e30483c2a2034c0c16986350c7644029e5c5d309b64f2c3484e1f8d46387a7e9c64909b63f4aa1ac11f1b1d399e02a8e668b9754f4a1a8c830b962c12a9ecc8b2a7a2c32756c2391d593a8e02580511d455a5632984ef89de1144a1c56939a324052b48ca95150a143453e568f823e413ab46c4c1199d31465be82a318b5312e6258c5d0a1a3142b45c2a316f53d467ba84a8895f12c42578f50ad131b6431256878ca65a16243848500455a0e1e28e7d00455a0630695b094cf149436c86ce814f296c5338a5d086e44aa013c027014d50c662a943118b159fe2e9936cacfb150c0c9853aacf71534b3cd40918d9570636c847d0a7e570429d567781f215e2b3ad0c107e959ce91e8453224d59c601a81f6accf599c61b566f89a213144f1566d89924852b35c9f12b6630b462c8be52c3a3402b34cc2718aa4b6c67c5667991632345d291bb17f1599634c869d1861598e0e2827d04455986303855b045617cab2fc329045a1ffa886c65b0a0e03b44b847818f02443487c490d80ae24323fdc04d0ff5117e1e9845e92cf))))) (q (q (q (ReplayFast.packedGroup 6 0x20541e58a59174e2d3c0f4910c87ff181436c86b30c861e041ff8c7b19162e947448a568f03146c8a843cb8cd2130440a92fb2c4644820ebc86311de320c36c80ab07961e0425e8c7b03ae0ca45cd41d78db20f2c28d882310c623bc0eb43cb90c623bc64180ab18e2205463d8475173e0ca449883cb0fea23f45d3879f109a127a1e5c475098223bc1e58c6890c7000436c80ab0656218ca8186450c7e489c1ac93b72706137c49bc0010db250ea431c0ab06562e8428d91190262297c4318936974331ec055832b173f2e7c64180ab03ae1864a788b9b0982322a5cdc93108ea20541e58c6b24222e6a1e5c8152695075e6418c71102a06b42ea825b1aca42b42fd860703ae1fd47de879f03d20f2a5cfc4ff0a0a318a5cecfb50b6924c62ff893091df141c2828a4e8f7744e441943cb969e2d149468b48815702ac63a434f834e039496540ab81560f2c47787bb24020d3a5a3c40d09f51eee1e586710156146c23e833511de1b5c32e8bf9186e273463d87bb14ae22145a68ba528fe2b823ddc5070f75294687b84fa91df2fe463a8c690a0a31ec4e687bba3e62e923cec001013e549492b43cb8796322a378c00100ee462496e9325205a05d21e5c0ab0a3647a4055851b18ea02ac1e586f08f070d9410f829f24690f2e1e580010db230dc4828679106611f419a829b06ba4e0c9fe81a324ba208c0d647818a361e02378c6f118e91e0644094d70c924c42378cc8318e220546348c8b1b021414374879b251a31ea1a7c0010ce2146c6e3929b231a0d3caa69383279a594c43490f68d8f45ac7174617866201dc992817507fa4e4a2c4c553296d0ffe27f95b6815731d42c483ff0156185c64146c5865e3fba30bcc7f17f2185c5a684ff139a2e9415f80e903d20b543ad879f0f7a31ea30bc65d0b730cb430690ac8b1331d41ff86710dae16242db8bf918fe2e94b1e80e9139916261ff80ab17f2162463f84ff19062d345d285ff03d22054757458998fe1b5c32e8885186e2e9452b89cd034e50521ffcc7519162fe463f8ba5139a133c81843cb898231ea183c60d00ee09c200ac667057e1d3c2b2801483ab186464440ab98d231d463f8c83075a360405581d5060e19c432e955d0aa605f40cc919d0ca502ae05586430c92193432881d50dae0ffc1e5955d0c3258eca03803b06fe115478543cb98d231d464181d518e20f2c63f41d583aa177ca45949d1f46501a0eacc69035a36040ea8c6f18ee31cc33385010d890ffe324943909de43820eac505035a36046388c83075a2054ac08c88815702ac7d181d5279a10541cd858907fe31a22c4c65d0ce2194c30c92e705d21d221ffcc7518fe360464183ad060f32243c084bd08c21e743e492eb0b7a2b820eacc6901563e8c0ea85df29150c16196838a83ab31fc28081ad1b02205430b85011b02322c6448c8304b616e463d40ab8156075463483050dae0c1c63f8d81060a31c42808c8307962d1c63988150f821f2447743cb8a0236041d688150f0212f48b78460862717647e843098c3e22ea183c65d0c0e17dc3598545066231a463f8a511b0231c463a881508ee2fe46448ba518f60afc37841d5815631a418281d518fd0c162a986190bf107562808d8118e220540d685d51906185c28086b5102a11dc1d68f450d8e3c547b583ff03aa0c1c1848f670d9617e47b885450ab20a043c183cb1ed21624189952683ab0eb45fd8bf70b722fd2055c21f03aa02ac32e86d70ce21d2494d91cb0c42179428582350d660cc46348c7f14a236046388a57173a205423b95f317f102ae0ea87bb102a02ac1828c6318d6317c5a28c6518ce199c27f95ff09823182182c1d518fe0c143ddc6770c324eccb1d43058a0236046388815035a175464183050c2f31dc639866720ad0c1623b83ad1ece0c1478a43138f76185a182c81517f2322c64483050cce151c3c140ab98d202ac63f86072c76087c18940ab98d231fc303963b2c6636042ea81ad18e2320c28086072c7620540558c7718e6199c362c81520ad02ae2808607075a359436386b30d8a17c42a28fbb0155075610f81d518d231fc6c08b9e973b2fcca1a8b9c973f14245fc943517490c4e6c0850918e2075c189943517e50c4e6c08509102a11dc0769343035a321464086670625075614981d50d5a181c33c95308d8f3dbc7b584e31e290c4e63c8c850982475a0ebcba7173a2e8c8e68ba10b722e7a0eac293062608d40eb81d50d961864363865d18f90c4e1158d510cba1b5c1894d519b6a19042f886cb0c3231f60d685d51ace35446b58d6509c631f4a0d8c6e9b6b08ac36c83129b0317f464143138d660c4c52b4d77845a4dac91e4adf8bde0c8a19ed25f09510c8623f8661065604c48f6833d0bce0c8249cc081006a3e6a19ec001065604c4a1f833d082614c4ae993c4902b1a6440a8c8c925f24bc18d9516925f1814206921f0bea154c85b4925a2a2556c3268901881a487ca9784fa91fb31dca0f8c8491f30004b42950d004523c628d864d0c8e13dc2f488329197297c98f85e7127122e644c8652904f19c426c8880902b209c40a88b38a361b649804899800242a2440c0010a364804ae0883290c717b4419484daafe31da419c51b233520b61ab86210d9d20a629588ba904f1a6c63f46d38da64eba411c6192495206628d86d90a7d) (ReplayFast.packedGroup 6 0x146420884f6a0bf0b1c195939106aa412e48182fca0930824a535041808a1a0c613940f19d940e60778ec88dff0cdc37f5031a65249e273cce7918c940be1a480a298c70ca4a694b45866a1b0252aca0f0a122d12527cc63149e2952816d04b15c140ae13d92949fff104c2f84f5f80ee05ca022c4cf00893d66285811b02d53d5e37081bb1e853d4610f86c09e2b141472c40438086226a760c61b0c3a028a5cecb9d22113afe32b91e09c673ddcae784a88feb039480347ad8cc23e5a15dc4732a2907562a386670caa481a055c7ad09d5005600a87f50ce20aec4828c8314ae27345d280ab01ca0bfc1a5872f246238cc1c185b717f20cb45a681e92326151c0ea47f5802a0aec3fa8a570a0631fc6a5c51b23d1271606e93a88feb320c05582bb1916295c4e28ba4815700543fa832d015527164e688db0797132463d40ab802a1b6c05585fb201d00564e283cb0e56005405586710dae17641638355260249b4290859b2bea0bf21e5c0ab057600544e286d907963b046418ebf191627345d28c7b18fe039426485031a950f2e36c85230a364a1200acc37138a005415d80ab1e2a24145fc89cd14ae2e9463f8f75034e039408f850b02a500564e2801486170afc4a14015857602ac33088151e2a24145fc8c83191618b452b8c7b18fe11ec7a885fb079642b45d28f57057e1fd434080150fc60c2c6444e2f9c5e1b327abc5b7035a209e31188269ea3140c32a95f320ae142c0d691c70cee38ba78ac6d908fe45b49c2851b2539318e281850918c5271605584d913893afe2fd87f50652403a4e2cec119063afc25e80ab0cc2205436c8c8b0c5a27149b785030a1231fc634847f0f01293e2808a4e829b48540a6925c9d830aec52b4ebf8156136425e85cb19062fe464586850fc61d545d292d115c1209e30c88269d7b0234877482782020f24a4542679eba3b047b28f611dfe099c7ad43ff811e027c0df42bb87fe0aec05586db0cc2540c1ff82bb104e06ecb2883452b523d42635c12918ed209e1ff82bb068a56a419780ab0cc21b6c35988271d7a06ec0bb80ef01e2128c44c8679068a56a436d93af0d9e194c30c85e3217e31aa75ec1bb1e2a59426f0d5391bc1107687e8384883322642fc43a9883a0ea420d84191d750ea67ab84211d79001600283a9083210846c2441d9d7e3d7c20e8f589fdf136425542bb87fe0cbc05586610db61acc30282ba9fc7522480a852108f93f6633c94b88f0b1e140ba4fbb86963d0a15dc3ff0156209c33c82ba9b9f4054a9942bb865e198436d86b30376373c07780f11fb23eec29082bb202a128ca9991710a850aee7dd852123fe226419786db0d6606ec329919d06960aea7ecc51b1066178c89d42bbaa660aec8244fbb837621a423e9171291254ca6e7d1ff065e198436d86b329723eec28f8dce9f771b343ce861f03ad373e2908dce904f02ac1ff86db065e198441386b29f2b147c290834d14f5209e8ff834b23d2412428f852118ed0ffe41380ab07fe1b5c8d7832b11f924c6633893687ff209c05583ff1906322c4e687f50cc2205436c89310c5a540c7ca8c7a9f5f10348f643ff904e0cac1ff4f9598fe31a4264850126dd3e0e06e8f6a9e2f0b1c1aa9391120622fa498c47f285d209e61b8931015613643fc882719061b5c7c1851f0a4257d44828ba5139a49247c08ae11f2a2e8c0f38b4d03e60acca9c82a31e2d3e561988a7b10a23e9c9064f8389b224147ba4f8186b65a227bac6711c5e22ea7b5d189264e3b8a183c331060d3da6850826a9c3b193432896449b9f4ef42548ba3294a05c2498c5df0b961e261808e5683af373c5d18789014502ae0558931068a075cad482ff1c39075e0eb8c748da71b4c33c931b23d252f4290813a9ea31b6c4d68eeb0a86147ca9a4f45837a150a78ac6db04a202d4b2e82b50c9620b2775c9ad126e14845cd46d38a361b4a769c66920ad000600096969d9300047a8490d80022432733c0011ccd3ae600096869d130004b414e4780025a12719c00121a138be00095c09c5300047ff4e23800246d2401c0011005238600088e09c3b00048f84105800204121c1c0010705383600096069bc7000475c4dcf8002495a6dac00120813606000902e8f7300043dc4d6b800242ca6b3c0012b39359600094769aa3000489e4d358002547a671c00127153216000954c962700045894c8180024b5263ec001298931e600093d298ef0004a684c73800252ea638c001205931be000948498d70004671434180020d02633c00127053196000946694f7000453d44638002118a630c001277d317e00093c497f7000491f4bf78002423a5fac00123452fce0008d34974f000488a4ba3800244c25d0c0011fb12e7e0008fae9737000484c40a38002028a5a7c0011f05008e000802294bf00047ba493198ea24c461b49c58fea57b41e549319262075c36b865d0156320c52b8507174a03b44e295ed169a31ec0f489cd14b3381c3de49c5926202ac0eb8c8304b631ec52b8ba501da1b5c98089cd01ea069c2618eeb0a563b4a4a7c1a706d124c6055832b03ae478c47ec355271e17943a448ef875a2712431d46d2721213644c912687ff08b49c743cb8bfa31a20ebc0ab1906218c0eb83ff06521fd442683cb18f52136283894f14b2288c9548cb88feb17fc5a643cb8652)) (q (ReplayFast.packedGroup 6 0x194a9dbc39307e94bce30492f32aa94ed634293b38fd21ce415181e104394ebe0ed80dd04c94e4e1518b66a10746247718167060d291e2ee8f62937f420c52389be9aa303c40778d50a71709949c480f101de215c6a84b158c9211f254dca9b12c2078c58a5383acaa4c744ed536ba1b22e9a93eca5f045249f23cec09d0f393d761dc8f5ca6a70f341ca84a4a697196ca6c48fd8d6223f27c7c66d2c19259e3148f8e873311441cc464b8c96259a7f0c6e11fc11bf60cb86fc9aef0ca46bb4c87802a321a854c6d921513a8e0268ea2848b196c122534385fe527a318c6570c61217e020885ea66f171cae14d6780a6359a86fc60921bd3e3e34f8f8e8dcf0a7caee439987321b9a28ac4410a294c9e3039596a40b1a74902452d8c0e14b263cd3c318f12ebe2818bae9eb73d6c7ae83d51ec138763248e1ca63f3ed4216525d866a49724b3c65112ce4e1298acba302e1273e1d583a7139d40e60398038935706142db854f135640e40115313837652a40669532a6232fdc18e530593b6238c4f1519b89fe466a97dc0cd01ed4a3623d850d2be5328694685091941029e21b80a70a12140c6484ae58a062b9288cd119144e141451251198a0e14245d540a78d4210dc88c80a6a5d703b447152e7a2562f32501ca030a122b9a96fc50915154b565e684c91361495e92b8c950a1229c2965c135259613ec3289492a59704d427e52c3ad1a307295dd3531926140465d516b981e141460050ffa1fe45ac53752b5995a14146634a75a56a29d42828a68a56b141c2848c98a3474c4c2838505148943fe283850514c1431e87f8507218d45b68d1826a87970f2c4e640fb81f645b2958c60d201d4abe9568a650a022a0a956c5090a06328a4b3c51b12cd4aa6381854092cf259c23e529da8d2394294ad4e310094a3653f850114c132862818ca0a513199435d527f8cbe1824856526f81ea35b292fc46117a9495e283850514c9492e1d28caca47f240cad582fca44f14142808b5ca4230cc49604bcb8cd2199c5e54317862e4304366520fa9ea42f430f8414a40f586c16b51f18cf259648f451ed98ee06f41968386a3af035c17b4bbb8cd22eea8e6c035006e05da8e5c1e116c11bfe5c68be70dfe2e628e3cc3f0c022d027cbc6e11f2d466e2828ca291db23b45da50ff95c614244ff50c78a0a27f20cdc6470c9e193432f90ff0196042c04e819b218d2f8e9b78d8b17c50aee15d85b726d926ae004919b0b6e153c32f81850aea193432389aa87bb0f746d05125a39e558a5f1d1250c5e199c3ae82d117c5431e2a8820d218d46d634e8c14a3474c54137519b8b6e15ea854c67906ba14843684cb5a15255e465a519381ba42da8c7c337255542de85b81aea2df008400681f4a2d71424649515f801201f289ed471160144e6ad281d0a267574c03e9532a26306c41c240fb88fe03ea894c64d09ed44662808a6ca22b198423f8652a21f198452f8d64878b0f1424485a4a1fb0d6c05150f786a20d4c05141058c9a04142534a3b9476143451e50e189021292820c26b2ce209ba7a2c505268926ae71484a88ac345ec4d584c9177512e62839344861b1124aed42bb8cfa54fc18690990b8e19f40c285b70cf6172c57d82bb132e132425c8af309ae1584587914521ee1dac58145618dc2188c7c091e90a42157e5a78f45014512e618685c715f619f44cb91870992438215dc30d0cfa172ca1891870b8e2bec4cb8f790fc61d543f084c9213219f4870830115e6135c15d8acb0972281482085610a062c0a25cc2c709ae2bec4cb8f790fda1dd43f087a3099219ec84c81850b6e1dac1958b030972082c87b8b0f0c46157a87bc7e10f463dec9d1960d0c1e0ecc95685ae897319ec0c285b72ad60be425c8105120605c26dec50d1b7943be28692daa13318b4a23455f9746426215dc655241e0aec2af44b983460d9c19a84b92aee1f7c25350e188ea03a433489470fc61e6424e856325bd434686793f4a16f4cdc948455fa08e157ca6c48dba3d21164397456181ca236c2b092de9f1311ec4d7430d8cfa0c34a9f46ef8c023e22186c6ef061a557c67c49af8a064c12186c6ef19b60c3433e85cb13d6132454589af19da140c23d850d2d321f8c3d784e70236047c98d8c26935f27ac5458bdb208203948af8cc28ddf336c4f5867b061a2a2c62a8f79034e1fb43ba8367066a26bc1868cdb0cfa172c5458c5513d633e4af38c27058e1bbc66184c909ae4104676850318aa2c148a2915306522dcc15981f32896509a859c5032d1d42a626484c113b112e633d84730c9a1944a5382fd076603f425c508d8a0e13fc53f504189ae3e46b04916c9c5f411c45fd18f20c50c3633e830d2a7d228e36c8e2e861b06141868f810c462e8c66d86690cf619f42e59099211a27ac26b8ced19861a0c5ed430d99b619a433d867d0b6e33e42e5830d13d62f6c2648f7920821f8466187a309ae26b428582870c1e1dac676960d076649ba186cb050cfa33e4334867b13d613247bc87e11ef61e8c1868ced08f614347c89669096e0cd416380fd117d0c3662a89eb1ef21fb43ba84c919f20c3419581af02620cd47c8850b10764c2466193f50346228a186cc5519f2309c5ed96350619428634180451602503c56450998db224dc29f908f8a422d3a846c51b27fa11f41ae8b4ea0df) (q (ReplayFast.packedGroup 6 0xc047b156d58c02328ab69cc05176a501c5324b718d362dc27fac0a11fe95b465ce8e049aa319346a884a8ac3f1934b0f56cf801203c43c2515fa2be373a899c1bb065e44ca9e1d3c3199d5b3625580f1190157ee16495faa6273ad45535095a12a41e41794dcf83764c4c6e756cb840e426ab64c6e106961cbc46d90a923da5a3ab63d52502712afe72c8abead6b1b6c3d651a78a9a5ad48d356c59f8a2f5477b8bb4a4bf497c5e056c3a78e3f1658f8601176936fe07692431b7e19fa5e3c60b0cbe3f12514cbc7023e28a2b60cbc101922f52b37d3831ad90f2eb3783caad7f267c0728b16ad7b103497096bb98da5ae6226842cad6f0ff4b5956b58b323e8c3c74fff80d601c47608ffead67183c3c756b1935a0fcc43453e9a39e4fa24efc9df15a15abe28489fa88c3132c23056ad899e1b1a5abcb270a122832552cb5715495aae332869920a2415c3f18aa526aa17f454e4aa5954a18045735655acaa2cbab54c0c707ee0052b45d68b161953ee0488057010e024c04a925129f548be334922ead4f118c21a54fb830a014ca7d4861810e024c4304e3180ae014c04380931c6153ee75a895929f55a969db9110ad471864a7a569f806a01e2b31d5992d1d0d761ae90fc86b7149c633835b08f91cc639896629c37281c575805d15512e7670d820f1c7928562a98b9c941f284450a8fcf141d5a2eb458c58a14f0d5c11890a6ad33101c051569785f604eab4ad5d127b95a3e310861f01455a3664a860116c159563008c048c4b5954582434d8db60d343125689843e5a1e1fe90bca77b11fc47893bca98b173ca62568583c63c42b41cb4f0a8559a62fe8c9492670eb4499565d8bfa3012b2ac5fd15d1594e553860115d1591634d869d165558f62068d6eac6b558c5bd5633934a18044e955d588d25752b16c6770c0e154c41196952c75528ea518e40ac53319c218493d927a0052b11c0c7002957ceaf9853a9f3f195c7cf56178bee17c431091acac1b19e417b90790da1582626c87f8a86f50dc9868542ac0f064436846d5846a3f5c04e80a10c42299c36a55ff8be617d42ac8414827b04f40cb81990da1558e3008caea9af45640b095c49bcb4c9c01995c487030e046f243e7a9ae1c0c1f39562a9af535c04f9284a9a7534c18f524b874a0eac5304d799af2492aa97c8992a5e008a7ffd4b700ae22647ff8022abe71c0cab1559da3f25672af3c62b1e21519e22c8c6c96bb519c28384ff1505240648085070a062d72aeed3b70859572e08f84eaab87309c2ff8b2eab83087c2784b15980a14146084901942613fc50b47818a3623c43c08901162956de30290acab572d042ff8c54ab5317f4352524b995a18045bb4c87a496321aacec8992229565e285860f2d35565601994eea69b14149a64de99bd204446db55818a3a028aa26c553233e10942d85449a8925132abfc60529b955e6241813ea8f7149ca3d556b80ea008aa3dc5350342319a6e2d47b16f5271e6e28da691df271c47789caaac759f40df85429f7f156c7df42b785120adaaaad629079d397672d8e6107ae3972a04c553281246b42fb554d8bfe28727dfc8991f7e015ca5b5535999a13fc67855338262121420984fcaa1b543467b55318ab254beae594e2aa3f023404786269f7f22642f585e101263efa542ca850bfa17fc5a8550d8bfa32ba649d59504d52a165af8601192529ce5428cbf0a0629caa5dc60521c652ec2f854ef88d2181421a54e58dba1a52976c9d30bfa27aa788c65725d906260c48f109f7f1564a5b8fbf0c4d538e20590e288a311442fa54e18d3a30aaa6fcb5716e618046544e8d9d1a2692a3dc5ff19ed3a362ff89ea9d03181484d4e6b881642f249ec5d51eb50f9e225847087cb138c74043e187c23a341f283e71cd5109ea3d893d084d36566c9820f1b290f867468e7107c23a1aa6ec42d22ee031aa6ccec10b11066e2a5819a9d1b39b474183e31d193716a6f8dc48833549420c54d58a1a1c2aa69c90305e553467da91b10f1d389e252885714bd160e70d83d71c3115fe2c18e1b0afe389aa67cfb525991066238844d1b02025420c509ba13617caa62cfb50b321e3aa5ec40f0be152ee14a82349f4b52dc7d2909b0ab23efaa5bc5f30bea016444c52b99c424ae470545ab8b5646c22c1c5810b05528e71d83d51c79527e225853ea1eb02f487a54899ca2395c1f18e4aa53b339c678850d1a013d6e94e8f5aa59b39349668e50a90b18248075477a17e46c445d4a858a0e13fc54253f787564fdc79442f9a9060be2a34c739043943ce39b821c9bef37dc8798df2a8cf32f42818a70a88f19e44405433a33650caa1dc0f122c91db63b686808a7b1c0c29e5435942614245a85431acfa410aa17ccdf099227b2a13c4d1098a27829e0cba32ba52ebe9e08509175d507ea0f85090a02285aa0fca110a062d525decbbd0a12140451e4bbd97fe140c51b4a5d8cd23364281850114b928ae5de8a2b09fe289a5dec5070a062ef2846c679106532ee8468cbb0a0629baa0dca8b023e33b25d4c0151751501ea4d96171ff94fc623492dca7af0e4c21653cda79a5352318c6810fc61f943e286308c6f18dc24f53d384ca564c9e6c1ef1d91185e06e8616a78b331c2608cde814f1a8c05353c38a0a32c29e0ca250a0228aa9dfca310a062f529dec6770c96) (ReplayFast.packedGroup 6 0x298431581e3075a2c62506c5fd2ac22c9c51a8b230a1229824fac5fd05763e6c55d8cb90aaa27d4506866116ae1a740ea8b6b0a12507c9de8a8896d717f44e2ceeb138a4f1a5abc2bb197217f47cd8b570c563bac1d380dd11b20052506c2bb197217f4784862b075a2a7a4fac2bb0bfa32e4506869d166614244fa4b33997239645b59056941b2834a848b3296ab17f488c862b075a2aca593c5fd2a1228c2568c5fd22323964593862a9583287ca848b90955f010c55785fd057655845108b810a121a7482b866917292abe568804315821a7415d96af0bfa4f1c25e8aaf28223baa568c043234617f415d862b075a2b42516c5fd075a18aa2e3c5c7162e3f4c5164631843e515a315c6550c6218ac31491e08e2332e4a0f871116a927661d388ce93a332e450849cf94062f6a4e5c9d113b20e944e548ef939e23ba5d9d17d1bc91fd654689ed285e1fd46154a2f976614245174fd38bfe17f458b4f09a86a14142838a109dd7448c314863512853a260f4805d1d6137968288e590fc6507c7668bae94b303a452c4321864220ea6bcc6d9298d359e2ad92248de30cc43784af98c062be269ac5572bf50e66326839899c71564a714c939fa64f2a5d8c0551d112d2e04391ec8157140c0554b49869647c257fc67920bd24be8ff8eea91f3488447c403b80764422492c92f12492be6050967a90a3493c37e4383816a359a1a2c16b24b24592021c0432abe010c3978af9051e236c15d8345065e0e0c303885119c606c45d3805704e1214642896c88707010c57c872f051e0d2c15d83450cf20cbc15a91d5210a02d41c18aff1b9e0d2c33c832f058e4c6c9f4923e95ff352c0214af980861cbc30c80431f360aec1a2834b0db64eac3978f43036219f42eb94fb2d1d2bbe6e782631f2d0d160218345065a181cb648057000e324a573c0e5135d280e2fe8bb48da732e4553434580860d2c3698f9b2c92537c1a28a0315ce32e4a0f8aa12c8a3b4a573c0430da60d2cb248a031f36537cab04a039f36537c5d78a6115ce2ad43348a0295cf078c58f4ac3963e28b60f18a6094072ebc3888ab68da73e6ca6f86d3145a2b24501869d20ae19a457c4a2d8da63e6c0218bdb0cfa1b6c1a586792c92250409e85d7184e2dcca0d81e11e111b4e0218345868a1b4c4a0c61912811b1e51f8c0f182e13046df40438576010a312caff20ad010e31280430d8e2644ab08b0e936f558457649918bfa32c2312c0431f3633e2021c043153a3e6c3638a2d176218945a4866500862b9c5a589b7158601144c849b7a0a21f8ca0681e72dce26da573c9c10c86181c7fd90510fca1f8c34c8b5b15ce0ab45e88aee98d732a472c850519852ec65a486c700863e6c30389c11ff6190c57382ad17a24aec5d84bd1a3fe41bcac04ae795ce2702516cb49145a010a577c6552ac23bdc5774a2da3fe2704322864114592d6e2828bd08c4b17f45ad862498c708b49938de5001200348b28bc50c9e5a5c8ac4bc5a47a59cc20a4b4980862a743638f9b178a2d249c195a097a317f49af4bc59f3643fc5d8c6650d32415c976934519852d6ea068c04969318945a44b4b97fa50345714b49aac2431c72c4b27875a2f12516c6071ff60304ae296731ace28b2363c6c717cd2c965e890569603175c1fb46c79f3619f48c386c6945b08b46bb95a718c6114c63546c780861b1c5da8a9d0cca28b2573c67d1eae0cd444d8d270a165ac42ef4aab8c0e08b489382fb1d82426a54ec661138128b65e096ad13611b1e7cd8bda80873e6c02186c7145a35e415d8cb92ac22aaa530c9672bce415a516c6c717cd223e65c8b5a8d8f010c7cd86c7145a0aec86690510fc6223ca6f8a61153a50340f38b27248a0cfc44f80dd1eae0944a544a61865e0aec8668aa7219a41443f187c52b3650340f392450ade03741d3916511b212a45a58b49164a19448a9488fa19a298454e94df111d298686685fd14c254244fa4a618bfa43344474a2d80861b1c5da8abb163e0aec82887e30f8a1f9432a941d174a135c8be96c48d8f0aec82887e30d32010c7cd86c7219a28b455296e2945b0aec86694df2dbd1b1e36382bb2dca41443f187c524451b1e15d8665162e2c6436384cf133126562fe8a852b4203b450840439f3633e47cd916b16e628b4a6f8bdb1f36298415d90510fc61d543f286e10376265426b94cb00863f8419a844b08de2c147ab9471210a34d4613499583760cbc15d8f9b0cfa19545d88ae7132a3bdc580940f15923ff406e81711206177c4e34bb18bbe441a530c2bb20a21f8c3aa8bb12d5528b65b9867b057641443f187550cca1a6453094df20ae280c5168ca1274a0af4b74c5532229298653096aaa2d70aec7cd8b731f3619f42eb8bdb160a441e0f08e0e9763537c72c92bb281e45aca388bb10a0a2efa530d0510fc61d54332869921fe415c5428601176229840f09106adcf03a492256e5954a1a6482887e32d565b8c8668abaadc72a7454b8a9f0a0a4d7ab55cae715e21414b555223a4462f041d68bb4adc30eb45e056dfaac2396458c8505162d282eacd9118911f558472c8a0b0a122c5a43ac29b070d21ce4478873066e21d28fcd1f908fe3592913d22716a213fc5aa538f86564e3ab6ec1e11e595b6e3ef90790a7d412e163904b063d5b6628c84112275527ea4f8542adaf)))) (q (q (ReplayFast.packedGroup 6 0x18962ff8b1e8b8f01d491c4567881a48f46bb864d1249159623f84d5a5c24544307945c88c308b45a2438387561182162d1852c421f0a041cf9b010632a47cd808325be3e6c04182bb058a396426a85650cd2415c34d869d0ace3bac07286c919da19e415d80831f3622cc56183828acf2f7c5e988b31715159615d8bc91dd603944f044d58576396453c8a8d0cd2415c34d869d14fe22cc51f449f859a359a162cf9b093e0b14a6f449f9f36020c61382bb01063e6c54589cf21320afc4a180e525d9125e66f86690fe9123e3f187ed0eaa1d843ba9406886f19f465a931687071b1c5c5430b8d325382154c2c70741075636c814da15219e4b4786cd24da147c87e40e1875a127a041c0e1029a020c15d81d50616318c154430b8106053407081d505760c2cab089fd070619e456184370d3a2b944e24437977a271434d8bfe8707020c0a680e103aa26dc185c2bb17062ee434e867915862eb45d78ed285532ed465c888f0cf22b0c5a986690e2107567cd83831f3629944e782bb05521a043f1875503a90aa63168cb083ab5894a6692ec81c30aec82887eb0e2e0534041804303aa03841548c63061610dc65c8bb3097a267cb5f81a7023110de15d8b1720a21fb43ba89a9034e4194558430b972632e459b42a98576020c0a682a901c30aec0218a25061632e463180e083ab05347cd81d50707318ca6f41d5810605340ea82bb055341443f687750fc61d843aa80432da62e4c5f591a901ca26f20eac5ff0576010c0708c630615053604182bb0086075488c91a319723c2430382c5055229d41c185030a0e32445fe9649288e0cd425e814c87071a8c15d8a3714b610dc84694470c3212f4531849724290b1616382c4855341443f687750fc61d843aa82a90a0e501c5fe42a9a0a21f847bd86650d42195451b8a5b057e46a441f848f0c79075604182bb1f36075415482c7058a537c185838319723bac0768b508707171c558430b93a22892162d5c5264e456488f80c1070600240cb813b2ce61464208912885530aec154862b058a0c2c77580ed17fa1a7482b8669191d0c2e5d58b830d3a44ac5d642c5946e289452d869d1dd612549e342a9857629944e78c95180a32c431680ed0615075604182bb00863e6c3328e5920a217fc3f6877503aa0b1c15482c507422a944ca8b168743447c80280c0868b03b416b856525f90b1661c8b9301da568456742a980862914508911f01820cd414f86ec83ab0aec82887ed0eea1f8c3b087551cb217fc041804301c25b4c61c8b93238a2faa070d0510fda1dd43f18755148a28dc5129063290246eca069047015a0aa2041c1d501c2020c33c8ac3255d088e06e88d8810703847cd85fd057618ac1d3801503aa020c33081c306aa19e416390a90db211f426b851f128220b49fc8b4f07e9075604180e103aa14242808505116629b20eac1d5057617f465c9561010603841aa82c70c560eb488f8a9e83ab44642fe82bb2dc218aa070c083058e17f415d80e10a1214040ea822319720b1404282c718c6285c50d867b2dd10b1615d8cb90a0214241d38c63142e1dac52a42238a1217f415d8a35175e414423f87e30f8a088c0428567145e151433d911484470e9c9058a2283ab282c86340e181060aec7cd80e103aa0aec2fe8c631dd603748b28cb91cb22dc459941d58bfa396431583a717522c9434d876b17b1038615d8ad1057617f472c95610c560eb457b409b81ca59b2041c5fd058a558404d80830a121404863867915862802041c09b0bfa0b14ab089f5057618ac77583ad074e0e8406e808303aa1a7407041d585763bac06e91652ac2271434d8ac681c34ea49e3408385763bac2aa81df03d608dc32a8ac50d3a415c35293c70ece24844ff80e501c212f4334944709aa33643d5811f20761b8c6c780830445026e16282bb0bfa2abc2aa81df2ac227d411b83450a12140428286251062075404d89f9150e2a048dd8337043e1f6c3079574941b154c6b249f98bfa558441885090c0e0aec7cd917d097a1a143f187e10f8a3dec2b38a09107f46ec19b8f50813714241d382bf107e293c52e809b11b120fe23f917d22ca482c25e80dd29e6294a418c50913f1189653a8a39107e210c33291bb066e58dc37682750446226c3ed80ad207611140c09072868b17f4ab082bb1cb23bac06e834522ca309431243458bfa0aec31583ad1cb22bda162c9f50c0e08dc55782bb141a0b144188345141520c615d8aaf13ea08dc50682c50c0e17f47cd86550c560eb41d380151062298434e90570d4a4f1c31786690ece12f48be8bcb2ae2087c514831094c3298415d90570cd22e1a418cb850d3a2eec82b42c58bfa2b045688a890a122ebc41a8831146a11fc82883372c6e1f8c3f6889b0fb61d843ba850b088a060483184f9054e0a8408d9073291e458c81d82c504452a2634e8e59164928364fa8607155e0aec5068b5515120d165d790a907f2146c1a24a89955e27d450682bb16aa2ab434e85fd0caa415c35293c70c5e1d9c25e917d17961864aba821f062227dc08f8ab694c31dac5c44a0d846e17f415d8ac1141a142441a8831146a414419b96370fda226c3ed8775088a06048159062941b17f415d8abe93eb17f415d89f52ac2283433c8a6115122ebc561c8f10c964452544c5fd2ac22b0a530c5fd1416) (q (ReplayFast.packedGroup 6 0x4e94a9d87590ea61ce431e81d5043206e42c38f1a8de32e9457089cd066e51fc1a78b4d2a3a295a230c015191a320c5d2866505761a043f184611912151c378902d18d1118600a82bb191a199434087e319062e947c58b4d120a154c2308c6900ee468c0ed88c325d22fe406e8ac12ce6597c5f9918888c3320c00a8c8d1f162d3430382bb0cca1a043f08f7b0fc640b441f8bf908c22b0241fcc83102a00545ad8c750c0e323441f8a9d186d40b62fe902c8de3320c00a8c8d174a3e2c5a682bb2346076c46195e125d22fe415e80dd223e0d4437851a380ee0054646866519062e94ae28bf9266e2b828c8c7990eaa55241a2c507068945ae19390eca2a7076c021512985a618ec9a751258fc622b60ed88aca1db0b1c9f4904a9f430cd45604f8b857643327b8c0e5265e253a7b7d1911f153d3e15d8e589e57409462a498d931a27aa72acb6f05462c0a1ccd12915c1076631190a91f02028a0b4c4d70cc21b6425284690a8612ac7d494ef0ca214ecb3e9595222205a419980b3207a095c52f83991e560762727c7750eba1d9ca034b9783de07b40114ad98cea0c023bcc4af1e9d1bde56c8acd066e2c422d1c2992a6e0b6c2d143b187aa1bdc3bc877f071a3ecc1d8857d2c012a1e354843492c32a1c4b08b9703c22cfa5afcb5f267a2efa6e8ce4f1caa138c6e84f679ede3d9c35b8f709ea70f84876842694231814b5e46318c7218c4360499f86561814206899f2ab64b2c321864d1f42284257cd0bd15f246b277cc6e1228125c632d89709deb16648d84db1a39e5b2c8924daf863246726d6c4af1ea52e768a9916b133512be2578ef9095a3bd256ecadd1b5a083c5ce84b11b6136b670284b11b5d36360c881932535044ea438d8d2672044c6d64d8d9b1a36428b5c2a31349457e5b082a31885454e15189c29b670dfc18b4add95ba12c46d94de99bd239828a7c3f50a7611549fc5139a5361d24290968ea267089c138425f84be0aca80ed5db061a4072898cafb22574e4c6245129a0ca2d3250ac6191429448e56e83d71c75421e05090869b6f39846cd810f1b6d441e93384148b77441c2dd85c919e9441e2dd8b0aa1ff0ffc1c44f33851a1d2256ecb9d1e650e061c089c712b62b74109810d1b6143f633a94e4a18f42fc8d886cca0bf113445d473f84ea1cfa81cc0f1207140ee2268626a057474416b4ae58c922b92814c4a307e9071615d87da807f00fc0e246938b9a1a4a812cb0505462dca80ec4550a813fee15186ee84fb1544522920a845308a469a41c5838a09f439e416784e2059c1394fd3a90651943a44fa5a39e520c18e45518c1615440f68578948b193473a8a5e852f0a5c5224f518cba3d427cad1d70ca53d4636b88849dfb23c43258eb89de3141c975487b88d2135c43d967d16461492775d31f29453b4e33a86dd0d25379633c8de4872b42fc1c983cd072a13da716c3932a9e10b26f2c88106b64ff23d3c6750f4d363e94a86ba9aef180c7cb4d6783b63e6a67fc54d21353246206959e98c711fc3309365272d317e2a692e0987315345f5867516ae3e6a612c1c722492fae33a865d003a4494a374bd9858e51b418f4bcb979608325ddca8d17762f7a5e5d3e303a12ef632c865b17812eee0768cc69767196432d8bbe975f0a247d24ba982360ca49c84b95a61e15ba5c9cb110b7a33fa3d3c6dd0f4d2e1e30c8588970b079ca944b8383ce4fda5c0c06f017d2dc61518b1e96d72dac8128aa696d7078c0f48aba96af41fc80e91c905ee02740854b558ca212925a9c5ff154d2a7e2ca94da933319d432e913905e5263654f898d03ce26625a8d5b51c592d1600e82c92c192cce163833f26864c6a593d5b529292c9635486b10715100e2018ff896471814203846508592c660399238962f0cbc1a4913095cb1934328956895a30234302878100da1034b144acf8cae14144994ac788164c92561c69923692b06163911e957f00d48ed4ab79f6a10ca558c5532a624e82557ccb3075a33423f3c6790fcd2ab61638355223d2a961639152953f07a4a004a9b881a3f5491c94bb0016476a2d8cec10b612a2620694ba90c70b1c195835510c52a1e2ae8a9a94f33b048cf4a758c1a097c0414a63845616d2530c05700a609ba1add0a90cf20d6a52ec0712d9d29560da950e94a701d4b404a4f841241fa522c35f2b491f9e1aa87e6946f015cb154a2f894a590c2554a29865618149b8862b0c0a2896205842c94471d543b0883094373b047f34a17a99e10b2508c605086217c4871806d1219282ea3385f09403102c62f49fd8816008a47cc0770c0a0c1c771822721d210d22dad0cf11f111ae235900c87e316d41f885b093f3181420396b893eb1754a6e49e181e2500a4e8ca5f117106264e881891de127460c181871df927164928e28937b0fcc96e49b7833e065c86849a98202467c1198022933f1034a1f49958c0a467c2f882312d31250e206812b09f524be06593f4911f223c156892e924b0084814488f837647fc4d68f57103259447ca48319ffa4f84a74482d83b60cd43608568800304c48a795d3000118ae3158c6e900340f4a5047f588fe2f423e3d13322be40523e1c3f309491eae0f9804281f7103407d47118bfe5a12376ca310a0e2f02364c7c72b2e2002363c1db07411a86ae283a100ea3182315c23318f1) (ReplayFast.packedGroup 6 0x47340f84081867e00e4193889f04660b1c7d2813522d619e4324931b046222bc6198b330d52180c2f38605073207cc2eb953f0796020427b8519014606f41c382510e06106c707408183e6175ca9f813b2b9e0024040870308363b6471993828e0707cc5038b0715522af47448aea87330cfca078702826b0cfc19382c729a500e644f8231058e22bc619931b067e0c9c599813500720e6435686610d4e197c88483cb03e6186c760804313060e1c9d589049307094405e8430873330cc01c8135073207cc02186052bb10f169318176873319ec19f83270f1e4db42cd904a80731b8401c428581e2297a01cc0390aa619ec44f823104660b1c4578c3326360cfc1938b33079627342db936d0b960e64329924d01b63ddc2f289830b5e2ec41e283c701e20a121cccb33186627342db936d230e0e640f98d0a87334dd41cc49cd864e0cfc98d8c33079604d401c85530cf6227c11982c7115e2ccc4e691670276573c7bb82fd0012007c329910f0d5a2624884859b1a99273619f8c330072557c44f82310e073d5c0dd82b5017a4aa2142c0a3036e01940bb41358072557c44f8231058e22bc619931b067e0c9c59985e70bda0a1415a86e10d660f2c1c3865f014651e46f181f31436010c7ab813488370e64aa1937516410a1644f955f0bce00e42a9867b04660b1c457931b067e0c9c045808f050a1a9c329926728723ddc6da862b036e05dc4f08fac850b227c98d833f064e1acc330841b0e060a1220dc08f064e4eac0db8251017a05dc93195e2850b023c045813b003e463420a41358cbe07cc3308989026900e6aaf85530cf6227c1638c3326360cfc599940f222a04dc01c840d0bda0a1427a91970ca607cc041898901ea04d669f8d4526760e6201cc67b263604d416388af113e08cc723940f0e96190c2a99115046230cc19f83270dc203d43598fa90c0607cc20d807f0071106e1c382b5017a150209ad31b026a19ec1638553222a503c44f8231115e30cc19f8327166613dc8cb86530d5a1a9c0f991092ab203d4482838704a22e6c2188083131234fc6a38d491ada0e6420d942c920b03d43568c7d174e10c40418461931234121e5d08520150e66583954316e90866197865f0db642aa000c21919160aec10c8c8b174a0e645fc800103b6411c3ae87ed2bd61a02000c001191a3e6c00a43998732295c1958001191a005432f8603215900061cc8a570432322c2308001186e2e9410c8c8b20a21f8c3aa87e50732295c32a865f1f36076c8238bf9079631a47cb85fb1dee503c63f43cb800230dc5d28219191641443f187551f36076c8238bf90cbe1824aec40018432322c82887e11ef61f8c3d783cb00020cd41cc8a57066e2fe416394ed023606bc63f8219191631ec23d93a30de3183c35b878f07fa13b2000c3cb0732295c1b0821919161ad448287db1136416c307850b034653d410f96670656000437843cb8432322c1cc846114ad0e665d281430432322c1cc808303b62d344e680e507964dfa573c6a5268e415a1ccc21919160e645734b4d84320aec64543998432322c15d8399190608646458f9b03b62d3425e84ab18f60374334902a969b0864645839919063e6c0ed8ba926fd2b9e15d8219191631d42838ae683a7074c7fe4ae7939236fa570c2bb1186076c9c448158a9a4a7c32f83290ace08b4893923d1cd631e4630958f22b20bec7bb8a0c87330864645855d002a0aec64690510fc23dec1cc92892012183c285969b0de331fc2868c7a8733205410c855d002a322c64682bb20a21f8c8c88c7519722d3419a8a9d15822d6a10cc219187230da10cc21914ae0e645738c83139a2e9407281a715c20d9c0f3932e8433197436e86f12a0608645fc46f18de22b9c6418c690bfa0e6432b8c8d18f6322426c917d120e31fa644cc7b15ce320c634881518ea11d49a684c3139930e610c8b3317f12ea607289cc87330cd410c8bf915820b1c3788b33186e27345d28ba918f62b9c6418ae103ce195c6468905169a07cc15982a30732295c19581af02520c7463f821f0a1a3e3479b8c69211228a25d4c2c724f653b452b839981ca069c1cc4ae795ce27325adcc37066e2fe2349c6730d252b9e5d2865d04322fe436e8b5b18ea2ea45738c7b102a19d41638693265a17ec61c4ba98a0a141c634939914ad2d6e57387a687332b845a6839903c24cba573c6f105fe30dc4e68ae1174a32345738b4d054607847178bf916b60cac7b88a5696b7180c8f14ae78c16197436e8219226e2fe241fc367252e46f2378cba504322fe433886d7002a4c041aa82c715c2142c85488b318f6273463f86f118ea551cafa85cd05fa3f4c8e7801d1a311bc623d84c309fe4d3c52c879703c23f945a68ba909cd161e3aa87992251086663d858718ea548c10c4587974a273407482bf05a61d6c3cf87531f26161c64684c323e648ac4ee850514ae31fc63486f10d8a30da378c2bf2936515c08d95c08b0f2e9400a8ae1139a1b740748ffd0eb61e7c2c384bd13ba31ec63f922b1a96592452b8c37066a4844a3f8b4c8b0f27340748675110231fc4ee84c318f5086661b8c7b139a1b7433a89052a8e13642db8ba50de2323400a88812152228c2e68c7f2bea142c644947708f619bc10c8ae714ad086600a82bf0cb62b8461b8905102a48441598b4d0546))) (q (ReplayFast.packedGroup 6 0x10c4e081f2823b01a45da869b0a0204745f386650432273c9b7421980d204745f38bb50a02451410c8abd17322a945e64219823a2f9c8a287e509c201a432a8219153a5b1210cca31023a2f9c8a287ed0eea1f9403484e10caa2e64b6289b1034e57941b38fa1171904760348bb50a021a6c33086d90c5a2f3423d811d1462020c7f8936f0fc617ec7e289cf0f5e42b489b8d72823b1b6431684e100d219547f887e5023a2f6c90896c4823b01a45da865514063bda034c67d043201a4302811d0db25ad4af88d48823b2f9c45b80690cfa18143308f971cd610145ea92d520a21f843d18f7b04322e645e6811d21de14342348b8d11360cd4514440588fe30cc2b2913f113104765e68ba5173219f487793a328be2e343078be129e23522034c069164e22c2034c8b704322f6c84c8bcd087e4efc5ea82bb1b6a514c08e867f17c21f8c3d78ed900d201d40ec8625080a2f9a76cc605116e486421a83fd08da4de40ec850d17cd36d626b95950955047610c8bdb0a8e10fc5ea8bcd08f6426434d82bb0caa0472458c21917b610fc5ea8bcd08f6426434d82bb0caa22c45f08547142a04765d29453077219fc3f187e10fba1e8c9728f8f0a162f9c8f4811d173122c645b821917b6319484c8605087e2f542a9910f041222c450ac4d7145d22c633d8bcd0576514c50a867f17ce505c3f0421984322f9c15d88b125aa426433f87e11ef61f8c3d788b71aa24e245638bcd157a2e646da832b1f5e2f5423d850d2746226c30783350de20404315811b2ba136d65f38b8d18fa43bc5ea42198c1222c492a88b71aa24f9433e86d9043246bc0b481d90bb92a963f08f7b21de2e341958aa49163479c5ea869b277e426415d92d5116244826b9cd6f171a0ff4ae548b1a3ce2f547cd82bb0d4617ec518866111622f3484c86e1249a11ec3408fa9171a1f8c6b7811f0f5e5062458cb99023a2f9c84c8bcd0d461a043f08f7b0fc61ebc8f38bd50a1a11ec9d196b709c9220608d833524f510fe21f85fb08fe1984312856701f645445c684bd0a16146c7e19614887f10145f3811d1a962e62202c43f228a362c3f093bf1ef611fc2028d7317b5101644084d7258a10fc6c593bf08fe10142a984d4910310fc6c5917d277d10fe21f93bf1e9d10fe25e917c880b2f8433391451b161f849df8f7b08fe103489d876b1ae6142c5d28bdb20aa0cd46da439189fe11d43cc87af23ee139498e83fd22222392152c12514610476518811d024b069c4d8411d8cf204749df88810a360aec25e925d08f9047696a8bcd0c5a28c436c8417116222d47f890710fc61fb43d7877506ce0cd413c86d10a16146c5ea869b08f64de49b784e7024a10fc1c885fb023e04748078b8d06522c7c15284049d132dc455d4e6b85762f92719c033019a05840794e1f86aa0b1c68c4de38a96180cb5191ad0af136d615d840d0c0a4544a8b84d50a16240c32786470aa61ae417e860f239e17d2639d08b18e531ee198807718f60c1a3b6c6670eda163a137c07104dd35de19a904a9a9b0cdc0e24b1ba30a1f343ae82d10c6a3aba55acab503c62c6a6a4c1f31a922dcc5ed83011aed35266da8d4d03e62dac6f18d491c3e177c1808f3c9c3f2c7cacd8e1f0fc64ba406e88d916c24d144d24e1f8d0219a45b34d499a9a36d46f18b6b03e60acc70f8b9916e2352270fcd4d1b6a32e26f1c6d3157536d615d8d4c9aef0acc79596dd16093536159968b03e60cfc6a4c3011e59351e69f8ba29a8b3c14090cf211e4a3cbc0908ef29a7f146c419829b08f931ce36d82b518e65152592c6db1f751da636d8768883b1ac4354841d16493246046828f2b113236215945b22e1322e224904c938b47744e24c898e260462641d0172226122263fc6792cb24a6a1bec37d02e131f62068af898f705d410f926a98f304c49814b75857e1a1490a914b16ea1fb263acffd0ea63e4c15f8331060e3b8c10f829f0622091c08d81a31ebd31a67239463004530e615d889a986f068c5114c33825e121ca8b4a638c0e0cc4139826d00e2298a5fcc1f305663ce2559c2b303e63cb24ffc6730d21264e4ff8ab301ca264a5d9c4bf258d299e5fa890d14cd2e5eb318626958f0cc456395990cbe0cc47d48b9700ee182c85685390a5a48dc1138ba2972f0cc45d98ac7a3123d7c0668f9b2b322b1c5cb4bb38c16197c1bb81b7036248d411393251b024b7240acc4110292ec6a6487531fca3e4c88b968922392ea608d927a97370a248b64b9586022b925bac1db0eea3e0a3c1cb7501ba3ff43a987551f261dc43c190b496eb01dc198918902ea068cb1f4b5b88fe32425a6c1a310612c1e19b8077160e1dc43aa87611ffa4764a744b07a902418c0d1829f1ebe3b8c08d961895bb1964880446388c64b7216ac2d5261e1d6c2b686378f3e18da55ec65f1aed2aa610f968709d5295e0748e1f22e9200640081f2943743247604a0ba02e3e6a503c0ed1729273656e92b891c713747ba461788ee13fc4a387e30f321ebc30b88e2930713cca884905a2e24bec0bb489f8cae2eca381c00b21cd0dae370836b0a81106e3dc84590a81020650584f6807300e4301865f2bb100e60408c3303e6010c3028b330072175caec808107970aec6934081807230cc59980810cbe54fc2eb839983e6357419fc41b2a89020604095d8826b) (q (ReplayFast.packedGroup 6 0x175a17cc30105f1323630f908c98ff423433c920118fe187c6a3449d9c0e127263fcc5f288e14d4846851b0db24c048548d4b037e294405c80b318fe17b42f187ff0d66197c6a44c7f8db2192c33c94470d5e36cc478911507ee137a62fc6791a7e511c29a9649211a146c36c93012152352c900865d09ba51dc478861f1a8e2fcc5d3864b14a2194c2f685e3090e478c5f185752c452f8e347907f239209a41994bb1818e00025d2d2cd00012dfe0ae936a937f26fc5104b238cf20ca478b4b09848a05623f3c03906021f9a568d36106aa0b1c96c80d718fd2a9636d92868b9f173c9b649ff8b9a27fa54dd23908fe459471995169453058ca8b4a1b8512427a068c8d909ae00dc068480f8ce2541caa38fd10cba152c4078a010aee444c80b84890b464e82500c60b20f9251e26f881891db03b456e48b18cd64a6244dd1cf26b521ee28488418c021ba2383d01720ea1c1a37fc11f17611b261a188408c4f2cc45bf83371685185e99d8b0916ee07845ef43418682596a2b2c33f1e7913062838dbe887f1abc3294225844a118a202cec129e10e469f288571aa10e0e4c4926e869b135c8be887a86430f8c6ce428782e6574c05b8c8c843313d47bb406993620a1c316805b0c0601a45e0821917aa13fc34d865f116e133c819936f146242b41988fc5061f49540ea42cf869a378a143c287061e2f9c3328b8d00d22f0410c8bd509fe1a6c02d865f0c061534167833717320aec55e905706423f141fe8b23297631b49f19376859f2f9c02d8603061e2c7c32f82bb038a414430787ed0f1e1dd41fe83211f2e0b3c5cc430f97ce08645ea805b07061e3c307830e87070ff45f38287171a016c32f8321138214b45cc821f06623e6c12a82bb20a258dc3f181a30ec205cc08d916286432f9c3328287171a08645ea8069178228c408f91170f621f94152c2bb0d010a1e10c8bd500b6153414391270c1e0a945f3830f8576510c65342a5955a0a1e02d86030cbe0a1c19590ad00d22f048bd82870656016c301865f17ce1acc7cb8b990a9a01a45e0821917aa13fc45b91451b161f8c3f68fc50f321ebc3ba96c101ba3e6c92a82a5034614dc29c8367085a4f6ca14833514010a9619591cd02e2046c0968129222e26a450d83fd2d750a1e0348bc122f60aec34287ed0eea0a1c1528b98859f4f6455d42a5963e0a948328aba850f016c10c806917822f5427f869b0cbe1b8419390ab2d85086602d865f0c060a1c7e18bcd010a3f1410c8be70d3201a44768bc0850f08645f3869900d22f040428bb50a0a0a1c7e292e6850f08645f3805b010a3e6c45b814d171a0a1c5cc80691782142c8bd9612850f2f3410c8be7173222dc02d80851f3605345c681ed03de391c3328069178213047f886ff0fc6183c27c8761292253d210cc05b1f36197c45b86d9043207b40f792110cf23bf210cc6d90a36208c3168069178202145da85051f8a08645c6869d2792415a10ccb1f010a016c301851b0a9a01a45da8f9b27764c2451893232cee0174b37414d8a9a48f40f681ef059e104c011408580b6317c2a6921f052a22dc04287811bca187c5d14085829a1034042805b18be183c37f899f23cd053602d854d0c12197caec8f971f862a6a042c05b00d22f0426595e90001016e10c808500b62e645ed8bcd00d22f0426089470fc61e649458bb5057622dc4cf8b8d049e2f9c36c90a915a20532127c3370d9108665e68069178213044a387e30f3228c491589b0810b2f6c5e68069178213044a387e30f324a2c5da8bd52d821a6c27f9355163e185c9c1405b97b62f340348bc10982251c3f1879925162ed415d86e104322f9c02d8ba51e520eac35186ed010a497c5f085530c0a3e6426a405b84322f9c5e68069178213045ed89470fc61e649458bb505761d0c23489b1245628c49f881bb10d2189458f850b11360e4419a8bd51eae0a7c5b5824f00b648e210ccbcd00d22f042608bdb128e1f8c3cc928b176a47a46a5850b17aa5b041c1800108d226c49c181bb0721047619b8b8c80d34b540348bb5116e04745ea82191f364d9415d840517ce1a641878335087e0a1c0b5850b194e183ca3e94f50392008c2b28b99066e2e34b2783211f8a22c22b2ca9d222510fe9b2847f0cc2152c8cb91f922ca0b1cada8b8d066e2e643709211202d0a1e187840517ce1a6415d806904323e6c08e8bd5176a195421f860f050e142c2b281ed1f8a189c41d88b19b0e28c2313c65500d22ed408e8bd504323e6c2028be7061e10fc3078565003a5b64313809d0c061bfc09c86e10f59159608e8bd5080a0864301847f0a9a02042098be7050e142c34c80691f364d940ed8bb5116e008c2da930914621bfc2848be3153a3f1221fc78f0d324d940ed88b709e6104ca7a821f0392008c2da930914622e3498c8337163e2a745cc430f880a2f9c8a287e30ec204745ea82191f364d9445b81c51872183c285913b02d6046c20994f5043e07240119309061e2e32202c2bb023a2f5423f88f1270a592433c88b30d0a046c19a9115171a1f8c15e94e684332f6c08e8bd508fe0aec10c8b990d0a1f8c3e28761080a2f9c47893852c9219e4459811b066a4454a908b8c880b04745ea847f00d22ed420285450c72151c5f0867b222a0b1c5c696131eb2523a202d2412416000210cc0690cc2) (ReplayFast.packedGroup 6 0xa4180415380522a9c55d83010dba19d4aa385b702a62c140f98b6b16a60564574824501ba45e4581869b0a023aba122c8d305ae0e9c3ac80010f9240448c28b0a82b3265c26c86dd0cc200a456b88672d9a540c00e8acb0c0a12ac92a96db01ba0754a9c886b161d054e33a9547132e13642e985cd00022c2c57d8153098e0ee48708609296639da0a9d5470b9a2c2c26c85d30002265c57d84c70772054c0ac9605217e0f6a0acc389089a111c3c7415389b21b7429f90bf1ced00a60148245161a056425e8abb02a62bcc84c82bb0cfe1f8c3b080391596401c90180dd03b6010c1328c7b128505661228b0d00522aec0a98af305762bec4cb84c90cc24264255917d094a03743248651200e3e5c0ac8aca848b400426c8af302a62aea0acc9ad1fc2112c0dd832f0dc2524c292888f297243c49434029932e2414014415382b2054c3708279161a0914582865f0c062af49268a05237e2b2a13cc6d315d21b14502850704f11b4e2828278864b0e94000427996662b2c4788996848b056443382bb04f25b241228b0f1e2a2ba213cc2bb0da5091615d86e110ce0cb444496c91f0e190458784d51cb213fc58141598d4605645828b53254a2a745868af3268a265a0acc5fb0dc2197c408924d0d66594c2a68159160658f49c441598bf61b8432f924d15963e5c1228b0f140a056437f8b0d2a462bca122c8110bf6197c7cb96530a9a2814370924d15961a8c6a58b0315f6047c23d938903b6585c823824387fa207c3a941599022594c2a68ae082a71a6434d8b0f1a962c0a0a8c029140a069c36e815115e613641218acb04f245f45028b030a06090c56582c7161e1a641b08afb2be614340a9811b02b20d4c844928482b349e41928aa7043e09140ac90c30e4a4df45828fdd2ca60b5c0ed964084f31364433867100be1cac7ba8b030a161484163835502a657d43a4811b05fa166c8e78324848721aca61824282a328140d38151159621aca0a8243961e017c5814151940a090c3b8850702a2296457d4243940a1e649158afa82a328140d3836906ce0cd457d850724564cac18987a1057a090c3949031154d00a65028b0d157603944bb8af30576251c56b81a7161a00a43f190510d0218b4587402995ae281455d8b0d0e461d5416b82d303b618bc0418681297e105c3f6877506d209e4014815902a2140c08d8b0308fe545a4bbca05157612e45864947940a2c3457d84c921321b8415d867f15761f8c07290070eaa1e6456582d724560c9c0ed8af300864ac48a0894396d62c12482ca052a462ccc5798acb1576141c478d1f315f515de2e685769167076c9014631866e18c20a6c2c7029a4bc2441c65515cd20ce6b3904690470aec82848198e1a04ea3ddc11f1106458a3c0d0f715811cee15e86528de75a3ca7a42cf8c3219dc3b482ce8c970ee47f545e58a9a180c0068e75241e3e6c8d696170bc7028420a453d829a3e6a1a6c4692416135c1a68a8708fe4e0480f853c8b7731445874523938e0b84731451b973a265a27ad0f726210cf68439061017a43a45fb9366862b421c86b4313a65618d499642f99dca1a3c77641d79c6e1a3c722414b83ce0a8c76690f28273340419b8c5881e74e0c6cc405f80be146c36c882280bf146c19e929b05f2206426e92010ce2197484693fd00be352c47885230f7203540a58139002a0c4c34780f30d620b6416f86530b7613d44e385f7050625644cb40f3867a0be440c84dd0a364ff402f920101e64a6c291908d1b8e1b648f181d70bc622cc5284313867a0be440c84dd0a364ff4900929b0a46352c02f88f1211a1ee40a583130273197433880d52536180c8f183152c221a3c5f592a3027254744cb8b9d1c6d052e459833d211a146c17c93fd01e613ec2f191e30bda4e14243865100be48046e3881909ba4a6c29180a3016e05bc478865d0ce203543dc94771a960ccc5f1823704d245748e4801502964b3c2dd89c712ed148e0cb8b472a490cf617c93fd00be206490090a90cf234fc5a7916509bd03ce28d8447089a1eea02fc51b05f220649fe955300be1e0407980f509ae5b1c0b540f380be03cc23f80f481e723c402f864b01e61974338865281e71b64846851b09ee178c02f82f927fa1e0498692010a461ee4b2f8621169e352c4789553128e03cc19e8d4880bf1b6402f86490c7e19c49c281632032352c36c8603102e352202fc2f927fa146c9008d3f1066017c27b93850a3a058c5a785e3215a478c32f81ad0baa349a02fc2f927fa20cc2268d3f0a361b6436881431032554c900864308fe1cec0b1819702c21acc5a78c670f72028c05286030bca1ffc00a84df120a469401289b71c6e35f46ff86e70de6017a39dc6d90c8611fc17c93fd1066146c36881432aa620646a584fb0bda178c856833102da43744a1846f234a137c7cd80150e7626de16f868f0b762564989473b9c6e35f46ff90a30de71bcc39d91951c55250e69f82f927fa146c27d8d8108fe193436c86d12aa646949f989b7270e0cc42bc88331a960be49fe844d2402146c4a1847111c6352217cc51b0db24c0485492010cf232346a3864b2c9234fc5d38bf318fe317c6a58b57220a53fc00e82f896af146c36c9301215229443259649211a19e46a593850bd2190c24380d506020be483f8b57039e09a419986b30c06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20cb258be519e23ec4ad994c284af093c19686ab0d6255bc86c83ff06521ea4436825304ae10c404187968f530cb435586b12ade093c1ff85350712099e51780752431093e196826700b20c043d485dd1f361aac358956f0cc2094c0f694f5148a093c7e58d828f531aac358956f065a0ffc2a693e50f51099e19685df04ce0c040d68e568ff72fcc71142678bbe522c19686ab0d6255bc1ff83010b961fec13387a987121ea2133c32d0d561ac4ab7948b0aa601641ff82370cc2103459386f9030619ec88794a70ca6129403a82eb0a6a099a3fdc32d0d561ac4ab790d906523304241907b2b491ea67ad80008f232b64aa346cd83c22d9222ec9b11ffa26e221dd427000110be33c88d908d20f4c20b86d900be2c3c3d486450c9e035421786d10d9a3c0c2a087a121aa0b6414d953f0bae3c4c7a58eff1ec23d945e580b1007a10ec70a845d04ee1fec3c8442f88d21b645a58543085e02cca77442f8f5211a428f8b4b0db2150c1fd85d72d420b6c58786450c9e035402f8a67276e10bc21690a507ea2e9c0f990c1001a49a49a08143297253f416c8b5716a72d4c95c802896af07cc28d898d1a892d4e0628028969711a458787a90c8a193c06a88d909ba14aca9f85d716960c0416c85b922d654c490d86051cf207525a5cee916964b749c147a996a61ea423486b109ba57725a9c6d90f521abc6d985d708d25aa23d4c7a92b6d2d2e0f98eff1e3e3cf4774810d13191ea63d48b47aa7e175c6934b0f8db21484b038d788f531974adb477b80524e0c58645a98176044a269d2b92da2273426987a90ef653e42d440c5961a4acc08780c4961b36546cb4b0b851e3cca582c95900512bee1078e0295d30eac52b4ae78d4a3e7c570c75d2b052b5e31a8ace95a353a40a28ffc915f15340088cff2a3e2e6a0aec8af02ba0ffa565c673284128a626e86dd0ba61a4456c8faa81f7136432e86dd1f5245e423f8a2901f52aee92d84692d492a1e198881694bb18bc1524a518dba13648be83e6948f141c076863783ce0b5cadd86370eb528164fb89b0902b2ab440a489b8d560cac980835526c22b443a5889a93ef079c01449b7865a52124cbc7c503ce4b4a4c9c99301ce03a44fb4977903a0f4c1d383ab11de296c0728baa928f5184014415989b219c445185210a3e1b740ac808d03a9250e26e8f7c8d5344d430591a50af1059e35481671e8122b63f188ad1f3524ce1328d48920b190c70e453dab3214f2457c18d16fd0d06457834084df0cc413748f18c0e44ca469c33114b9038628280e0898b191c262488f8cc23f0a122c6e10489219e02f8fe28aaf02dc82940f989fe43aa067c0cf01f1060e2ab90488247060c091486390ae4f4a40fc06917c91e860cb8dae8c37186c7f3479d8c0e3ffa3cbd66b15211c9632b89328abf1b842af46d387a655fa33fc0cb2db51546a5a96a689e31a6c94644cf81221e72262c6412c3d0e568d3949c85eb0b6c9f442798aa63efa127c551279909160458b4a82a303b423b811f135e4f7c6fd4029932e2aec0a98a0500522b5c072815082a700a456b8153048a2c3c13c8af3049e2c3487e8afb097a19b423a82f50f2e3dec3d18395160614347fc84b7066a0cdc07e95a529564d84565439585ea1e5c7bd824f161a09145878afb0cda1b741ca8acb035e0cd47fc850b11950e5617a87a10eba09e45798997072a3ff455d42f5849e2c340a98245161e09e4579899721fa13740008afb1f9e2ba42788aba849f0914587899704f22bcc1ca917f16060aec26782f5049e2ba21cac0e915750bd67a28aba84f309e400082f5161a0914587815300522b5c4cb84d1228a1f847bd87a3072a2c0c4cb84d115f61434a2f90ef18722c2c56583350cf60cac5ec439582a6265c55d82f5161a0aec13c800109a20e5426285df1cad0e5657d8001161617741ca8f5c898b11fc15d91971f360af48a6427985ea2c3426b827922fa2c0a17ac1530f4d09e657d8245161e11ec286815300522b5c26b8245161e265c26482bb18722d54b09922f066a2b2c07e82f705e60cac33d95fc848b219c36c824504f20bd457984d70a8611bc0ea42f582a609e4b508b0d157618b402f8b030d06265a13cc05f16061b640008279161a18b455d82f515e613fc2658ff10fc62bec3aa87991e523f3c5828ae925e64e6c0ed904715950bd60148279161a18b432a800100be2c0c36c8afb098a3fc43f187e50eaa0bd42fd8ef715d218343048d4885eb2aec8d7956f159620cc6a4427980be2c0c0a986712c122bcc27f899715f62aec8f98863159509160a98867036606e412282790ff214acb4788ba84f300044cb81a30db200a456b8b0d0c5a13447f887ed0eea0d9c19a82790a564bfa13ccb0d132e0004268886703b20aec5234245932e06e40d1805f16061b640a9802915ae219c57d96a1161a18b47bc8abb0fda1a0c3ba836715e60cd426b8679168a07645aa926d28ca0bd20accba32d05054e0a98af302b22aec1228b0d132e09e458784f181d21b7432e802915ae540c56582bf1ffa21ac19b87530eb6068c6fd8f930f3e329408d94570002087c26684f101922c0a13cc0e90dba197402f8afb1606130c4ee95031595093e0148ad7049e267c56541599576054c5798159132e2ba4282965306262bea122c02920d9054e0a98159aa3a) (ReplayFast.packedGroup 6 0x13402587290ece05842538921106a04940aa44a7809a012c41b8155034e26e2133c04d00a2099c3908fe51f26129c05580fb1152248455688d484cf054c133884a894f445c275847b124d099e133892c8157129c0a9884f0ec623dc07d8951009a0144025894508f602ac0d3882a894f160425340fb81f6017c4b945e78cae56a20abc153109503ee303896d0cba054c3b1804d0096160441c86dd226e230444a89210eca1c9c89688e922f203ec06e88e70a12055a2c0c60712da160419491e28b03237419b88b502a6212c1a78824894f1d8c479415382a625b220fc4d71901101633a90ec87ab10a48b8439b809a013c6e6425985b21d220b1c3d50001058646089211129057e13c923c818301ac038807718f204a4096822d018210146468279175d054ea8e87630dba0134025804f02a61374253815f08460584a8d967d0372058c26e951b0dba14ec3589423095609649ee800d2ce90966025815d1ada096493283f484b301440258ec71d8a3b0c249841f121505860af84a702a611bc0b081b304b223640af842302a6129c0b088b50346246c28280490a5e238c358804d119623a449a959111990966026804b009e058e0ad82591d32179c751416188de137436e853f2476058c0b0858109e6260c1cd84ef019a4d84ad6458180a2012c6c2416389ba11bc91d86b102ee45c400486dd0a7e0664085881a82bf129c0a9942309ba1b748f187bf02be14fc2c081630332384440d45818dba137429f832b284616040b69171001241e440dc113104916064b1804d0096013c74c8ea3084a17b474b8ea90b16160475083ef1d4d057e233804923c61b7432e804d0096013c297816502be2e8c4718ea51d323a8c14985ed1d3a3aa435b89728f7f478c19589630dba1974026804b009e546c29d967d037205940af8e991d4624342128ea90e833a5c2c583931d41129e30286dd02a6137490e865d02ca56c20a9c8b5103621f48f184230dba19740a984a70e823624026804b0a0a140443c892b11f624a40f483a702623c1c48c8e9e8e831b748a08d86894f478c36e865d094e1d048a0917d123614044a5474192ae1b7432e804d00a2012c02788a72a061d048be8fe50f7e243c4898d2f11fa248a3dfc04b009e229c3a287bf0a0223fca0e885c894f540c43b917d0a0221fa0a9c81b10fa478c21186dd104a2f146ca8153094d2f162828d8a911b27fc795487d86562f141958d951b3a129e024804d00a221f4438892110ca1d9406e87b322f2129c43f8649225e34bc28588a311193676195815391ba01340278fc903c2054a40dc4d910360cac5e28d9511412f1645a882501d2219446e481b89b21b7432e91e3084622d45e28d950a0a362c7d4881a9b1703a44328871119245046c54d95809a013c43c88cd1f92078442d4d8b8096013c07490c310ca235a5e2d1e30846136436e865d178a14ac46585051b13540c48d48cba3c6108c36e8605121614044658928978b22d42118d8910f21814485850112522f14301892a9b1322d4211804b009e14147d48877103603a430190c31229361e496850512352f16026804b009e07a48618fc901ba4a4446642678a0e0134025912d04ce055a432d15b12411d8e4b68b3311ba22d449082bf0ec63f74952888b274a2192469c64d090611fc2408c8d178a234c0114d738aba298e33e8d488b6b0cc453191cd0b6935be3038d4893fb1814216843500e627f26a5c67d057632e440f4bc39786130c5e74d47800e589a6a2c347205d024e02b8059012602544364d43a54237c2646c0210c0e156c6464d3f80ae17ca646c22b0be507de9b181f698ff0b4440f49fd80b227f22f9c5f32c5e17da62fc8c317fd31465b58b7297ef08344ac4beb8d4a3fcc3ae82bf05ae2b340f08b308f9f199c34087e30fd21d543e7963905a11c462a385bd0e212f964c6881d12f2078c4c941b183623d0a5f1cd430d652f2e0e3967088ab115485c474b8e9612925d5c4c71b452e6e7a980008fb319743388db288ab115486085d10fb12dfe07a91a5110a444a5b2c1e103ce2dca5abc4cd00012d460f38b4b8b7a451a38ec5bd0e3929464d881d3137124f62b985d885ab14140f385fd075a0b523f7c0c525711ea62a985991f4617c2366c6cd156a2f22366c1e70d9912fe25f80008d571c348d2458383ce4cd2259c5831c41099e07389b0849f370474584b31ced064619686ab0d6255bc1ff8257049e13640c8929b0a5e0f6a0c8c32d0d561ac4ab7817987fe095c127817909b20cb435586b12ade099c528417988621aac358956f2b6a1f7c06e832d07fe095c12784d921b20ca411b87a902f206440c9967d1b1a3e44a7b8415094a28bc324864d004a4a7c01b86950d220dcc2db82690bda554496c81fd0052000472e87ef127a131c7a6493d936226e415f92f903ce27aa3f7c4171cca36247458e8f1c8602a43f747a988620cb435586b12ade0ffc12b824f21b219840578ba70176136435586b12ade0cb43d4917d2be51ea635895b500be578a218c32d0d561ac4ab783ff04ae3fbc127425796a20f22127c7a90d62093c12b832d0d5655bc86c83ff127a10c45d38679161d24f619686ab0d6255bc29a852f21524a123d4c6b1049e095cb1d832d0d5655bc1ff832907121ea46b7830112791ea612b86ab0d6255bc02f82370346)) (q (ReplayFast.packedGroup 6 0x7c2025c4690a66136425186090cbe07ec86f80370cbe17742b8804b009a1c0c7e581f11b06094caba404d806e215c32f95f101de41d4714859729e9012e00f8b270d52405a018c0ab00621f8c2c040498c5a0a92018c049006202ac0258aad10460134152404b80621d8405582a50cd2229449088d080930124025888b116a07a44ab404b80921d0c025804f00a209342ff895680931d0c7cd81db009101460188755015621bc52e82d0809b19a44a240498846012c0278249111500c645a87611242237404287af0eaa1d0c02680510096013c01881010092076c16b82d101ba18ec8b280970ec6093407d8912812f013402888770e8a21fa024c101006202ac04287e50f5e1d543a186550096013c7cd8083274e012413388a710ee025c43f4049865601248b281312a6603c40778c612a7a008a080c0850eaa108c08081db05ae0374168863b00621d0c025804f22ca0b9c177887f28ea2172177c7af0e860134028804b009e13ac3518503049a20ba173c4a90c9a12aca4a860506560b9c33081fb26e10b9e154832b0c0a0124315925521ed0aa6302840713f217c2080c08500621d540808f9b274e0b9c20690390f5e1d0c02680510096013c15442e78eaa4e9c30287af0e860134028804b009e46e490c803322ca0aa617388a710fe0aa441742e7809a01444a488490553140c275410180921d5404284a70c0a19841548021003e12048708101081615641ce89d1085a169c1f68e2c85530124042803105520e6c1198ec900920e6c1198023009a014407780cd0742407c9b98dd7019a198402685ed0bde485c33d839312c60b9c27684e91bbd0b9e211804d05ce0bbc7808f0f06c63c32276c04d1b9513a62c58dd4874301241198023019a1984026804b1d463a6c2f685ef1d52443c90b896305ce1d021cdc63909d201241d08023019a0e6a274c63900923b241d0c0ab0576012400e849f0ab634d44d481fd12c6183c3b642a98062108c05580850eaa0d8433e82d301ba24ca018c423010a1fb43ba8755009208b40188ce30d420ca42b3842302ae08b40ed82d705a2037415e9159223e4bd419a83670346462440c40318eaa021405581570652181c3f08f7b00920aa463c900f0106076c9b282d10c720af43179159223e04dc19a959d109a1b0c30792890576257c01889228553108c04287ed0eea1d5415481db0742129e32882bd24250aa63aa808502ae1ebc168863b04ce246c05582bb2b15099e0268051122a1d144a441579f36076c16b82d101ba0af4431814d8a7a4bc2042c761009205342538085121613b4466856702ae20544954157815602140a682bb094e1fb43ba892911421ebc3aa80ab009a014415481db05a2155431d80fb8d4613aa042c14d094e1fb43ba87af0eaa1c8c02680510096013c88b84e903b61cec04280fb04ce44b416b822d0652211406e936700ee48d48c48fa71d6502160428567081a4c940ab473b80a201343d791170ec21c8c0258913113a248489688c918f220f2274c051009a1ebc88b8761015613a4041891318f22324490889c89d313a4154c4230552099a274c42306c210342b3808502ae01dc7718331229223c48744085810a02aa253c4e91f36076c39d84a703b61d0c211804b009e092609282488e771d0c211804b009e21e412482a310b513a63a184230096255c27488792466216a274c9570e86108c025804f094e229c9198852894f21dc4378051009a1ebc88b887f0ec21c8c0258921225a21c44cf882e829b1fb43ba84e90eca05342538f9b12ad129e028804d0f5e445c3b087550e861c8c211804b03b61d8c43f886f124244b416b8871232620ba0a6c051009a1ebc3b29117082e1d840a680ab1f36020c4a48c79094d053620b87770f5e1d842118049009a013c45580fb0cbe15340f781ed029a391c4499163117a0c4433c873a8eef1d94028804d0f5e445c20b87610e46012c490912d0eee25242538c7910911dde024814d11b91d9620b87610e8601244958f9b03b61d8c43c88a11242053446647638096013c4a944e98eee13a42fe87e50eca02ac15d877709d217f43f687750ec2108c026804b009e458c46687631cb214244218c79216e21e406e90c311411d8e05585fd0fca19543b147658156195449a805f0ec73bdc49447458a0213aa390c09d2879108e21180ab0b03208c152862d12e5108e21188f289db248445044e980a2012c2fe916882af1d84391804d009624840ab44a79156248446b42678f5e1d84026805101f6129c4908266894f1ebc3b088cd124203ea211c03911ba1f8c3b0892100d202aa133d11711a903ee026805101f505861168815115d055e896883681f7228488b88a881571d8c47980fb0156222a07dc0fb116a05560f0802882a71d7c83140fb916a03ec092c2a3005103ee0ab804b009e09243a28fdd05ae039441240ab81f6054c09281550156058442284ff108505862818507125105564548503106902ae024896d015619c409284d91146142c36b80fb0cba054c0aa81612bda4aba0b0c8370a0623520aac96d02a60134028892110ca1d9406e87b32bee11cc2768155108904964b680ab0dae19c407d865d02a6012402680510846099c26c91371146142c09287b509d2211445488d510ca05560728820824b02ac211896d0dae197489b81530ec6) (q (ReplayFast.packedGroup 6 0x1a42c482bb0a6614f495785a68a7b08dc8e393b52ca508a61ca865f0a9619ec16386530d021a143db8229148914ce7cd82bb0cfa0cac180853d000214cc1048f63291214d409a46858b9e0e5401c854b0cfa180c34285748d031a04314c6290b9e4f9c350c395007219f4342c3010a651a0631485cf00d219ec1ca80390b12197c2a582c70ca601243f687750fc61e643aa82bb1f36076c34082d701ba1a1488d968d0982405c8898489216e283a342cf09216e489a340cb3716722cec7e78b348a6719f4299853c845307b411446298cf6152c1ca82c70f6e18a2325d2cd03f62472314c3290cbe08b4b39923d102a3aac8834589897a01a402487e30eaa16247cd81db282516262e789c8872b192c304854b00d201243f18755072a458482343958c9616245638b2f072a0554034439580d20e5460880490fc61d54314464b80d201243f187550c963e6c0ed90471809192e03480490fc61d547cd81db208e0e542e78799182230647e780008b130e5403480490fc61d547cd81db0b1118e602487e30c5b1d542c4d047240d0e562c48f9b03da01a402487e30eaa076c82388df148a152c32f867b072a194a2c4c5cf00d201243f187551f36076c823867b0c0650247da8b870b12183c6318c2100921f8c3aa81db208e0aeca2c43958ca20af49b442a580921f8c15d86550f1a396434d8cf285072504311855300be5a8c152927f05064e22152c6190cbe1e3c1ca82e9220d012602482bb20a25114152462b908232c2314d04705ae03a44dc45a7910618a431a874e8b2f444c2a6865314161222018c0310e01161e01890228b0300c437240038062000a2b6c0310dc5159e01890728ab300c43a64555a54627c229ec67b0a960b1c32f95688a6714cc000853d1f36177a29ec5a103fa16dc0ed891d097a1a143f48739043600a2299c0392d1613b61598e36875b27c462581a72d210b5628f8a6681c30eb40f385fd05aa18e431d856d23560382274c5031f263f9408f8aa92239065e0cb81992535133e34792cc89931ee4589446b9cee1a3c73d415982b233b4679846b2a82129e17f834b068511ae4f4809b160611ac5ea8c4f094e2dbc1598e5503c233542638a59197a136472144a793d2026c0ac8ced19e61b5c2358bd519aa131c2538aad1841129e15f91f3197a44d454181a701ca3fb4169446b93d2026c2358cbd02b233b467986d707a613644ff8cd519de51dc325446b82b233b44a68cf30916466c5ae84318c120c3a0accbd50136056465e83ab13d213344fb8a56883348c4aaf85d882b313640ac42b79caa313a0accbd513ee33cc66a809b13d2131c4a6855d0dae0f4c9248f811c16056465183a71cd905660f986711146148436b893118ce4ac43eb84312a35026e679809b19e2000415b8cbd17aa250c67684dd1606079ca118cef0dae25344f48abb02b256bc541809701ca4cd215bcbd5128633b4a118cef1606079c4f480e9056e0e8616b86a30eb21f2404b42b797aa250c6768b0303ce27a452c8cd482d32f5c66b8c23197e47cc4f8409b82d2000401c82bb17aa0adc6108cd913d23354264809b1606480c54181e127e22dba15bcc2119b22f5415d8cd513d2010c26488b282d30adc0b48bd51842000466c86d907421064676835917a910667cd81db208e1d743f682a4874333644a68ca32b5e18047cd8b6f03b609f490882bb07410d66ab0802882d30adc1ac801517aa30846278303057e0aec0b48cbd08322a0ca288b74883303b4abd4169929a05a21acc2b717aa3084000939d19de0aec33388ad0d010ade55682b706070aec21142b7883218245ea8001129a4e7467782bb0cce1a043f18755060611ac2a68f9b184a0aa415b81db214e0b4405182bd06b10c0e5ea8a83273a33bc33382bb0d021f8c3aa8f9b03b60b5c18180dd11b232f220cc41914c63e6c0ed8355058e2dbc6518c4f0c02336485482a50fc61d0c8898e5528163462211cbd516de32e467644198cfa2c8a1d0c6810fc61d548238a3d060630321cdc08d011e29ea1b1cc7b0ebe3daa1a4c34b24620bfc2e88342868f153444d43438dae19c43688b451fa64252181c0ed05ae33648e841d783ae390a120c32b23c508fe0748586847708ec11f82411abd08ee6a9823b1aa90bbe79386e7047e3cb2173cf7f2349099e1eb8000849b0aec4c442499c4a39ec2c58e9282e74e242eb410187b60fd400040fb865e0d0c09486c902e205cca8291c12b4d02ae0558039185902ae124886903760cbc08080dd02ee05c405b81bb01560c0c43482e701f6099ca52824c85cf21a40dd80fb049202aca9242678606373c9309015003a00248ff8ec90493092440f424da0de11c207dc9ad10d206ec19786e108d2137c40f824d02ee037407d424d88561eb2124cccd13ae092407d8c2c8493333467389ad097a06ec197824919e254d4064879b0f6247a498d929d02362162124c13121a1040640f80fb9ffa1d6c3cf87531f2626b443480fb020206ec0558869065e25bc19a8349068e53a485a8c670236087c0b881732ba603bc05b84188203198419786e106063ea443486e103763d0c05e80ab0cc243d426782ad0fea2bba07dcce713e2333426f91f708d2141465740ab8dc2532a04bc5bd260d021606e8c7a80a31a647fd404f976e28cc02e8b20809b1c0c01b83011022) (ReplayFast.packedGroup 6 0x18fc32286af0d4e1984356837906e235848c38ccd01d22f8c3ef82f6878f19744f882af0cbe1abc35386610d5a154415682b9078e0de46b08d59230e333438686d6878f15441e382ad8cba0a2c15683010d9d0f1e32e82af0cbe1abc33080a3078e416438691a5294211821e3c65f0d4e19746ae953f078e106c99f455187320abe32e865f011a022c04780b52ace0abc37285510e830cfc68545518d5a154239dc5b32a7d1cc632f865d18522e3c0f38acc8e5f197454843998cbe190431f865d210a422c15a8399192254fa380c65d195d1a8604f808f0142190435687b90d411b9e32086ad2b0d15462a880428dcb197c8ee8c7703e51b8e32f8d071a12342c99888c68daf46940748be28da7197c5968ac903c22e2a368c24d1a751b3e31f864521010e6632f865d07311b2632e953e8d8719744fb881e8d53503401446a19b0217c234bc09f26291a1611382890ffd18b619b87fc8813183403b84088c3f173402f880e86c703741b143478ce20d541a1834721d905860498329188205822f5c093065205822d3c1e71ee1165e351809703ce4ada2bfc7910d2d01ae035807115820b1c87b91592ce604b444c4565ac6e068c19b88308abf141c47644e786622c1a1eecda707ba367a267c4dd06c2330c5798bc103ce133c4ed8dff0e1a46947258d9904b63d4498e44cfa2be2aca22cc0f51e7625dc76b443f80921f8c3aa8069208e570a211c6030a9a19f422c43e19fae109496c435780ae0164871430f859a54f2039c0730c0a04a4096813100aa0cac9b891cd08664f44638968f04620d5c4ca864f2d250c0ea388028814f029c181833123f62ab4854805f07360752181c0a70db201243f187af061e4c0419593910a16046c18183e109ce216423b8cb687c30c3c05386d900be01243f1879905761ad404d8423197a33547e7939b19450c0e03480a7061e0cac15d86d900be50cc1f09141060632e427f8cc2861f012415d805f002a0c3c03483e1099e10fc62744cf80920aec27f8c43087f4ecc01443e196c213fc5b7430f87c201243f180a700be19541878b890f1a3f14218d59908610c3e1f0830f086f01243f1875505763e6c0ed855e861f0f8430480a7086e237c187443787c222b402443e1802a298a1d4c901145632e465d40a780921f8c02f8655099e029c53883e11979029e2678437087e1b6400a83a9014e450419993010a1608a402487e10f461f8c15d805f0caa1ad48c080690982159434d94ae8acb026c53b8bb31501133e35186d9002a0ea4053843722820ccc980850b045201243f087a300be133c65e8cc9196e10fc23d80011392400a267c069268a261c03480490fc61e640769304886f01243f183a9099e1a7c3518069086e55342ff919116c1133e1d4804900be1f8c32a8b5d0f1a1a6c18140f981f24de465b443f802a0ea436c80a722820ccc02f86791f3653bc9d69026814f01a404183a90db2017c33c80a721520d5436784cf058e19e4ae3916f1c3e04ec24485eb087e4e42267c3a9010619e405382c700be197c2cb40a780be19f405384ce8abf18a42d344cf8752133c3f18048899f020c0ed86550eaa0b4431486350f190ea602487e3155a133c33e881f0106076c316414982920ea4858897c899f181c90d893f03a9129e26f96d6836f06dc5524419815a161a1bac4cf018d0d2625391e9069248c42cd872e86930bfc1a582f3245241e20dbd55f036d0bbe34d93ea837b3c9c1778ead1d6d06de0de8349036e0dd4a9f80150db6358444481f30ac90dd61a481bd0bad06de1a481bd0bae1cbc8f4852f0cf206f436d81b7124a0c5cb5441b78c42187c1a491e903262e9c0de953f06ea0de400a8e9529f60cfcb478eb1036e386c5bd8959239e3ad21a4c1bd0692106222cc5dd0ae910be4ad8028837b56640de81d4802b00545e380150cfa0b3c024872f0fc618847cd875503b6444c8e4857f16910f8634d950a848b1b4422c86ce802b0054197805f0db619e446d834b23d21cbc8ff81bb1eae00e4854868518ee1eac197908518e62e8403690672b59005600a82452abe1b6c1f042458e5e188446d8083048a07ca213d67d0abd0f8621780f509ae2aea00ac0150e5d0cb654580690982330a00ad55f1bb6109c00a808303f2249493896a883f311341c44015884e557c33e81ad03f20cb46ed860d002a0de46b090ac802b07e43068427065a298400a852f089a02ecae68c84802b109c6ed801523d214ac1f04427884e557c6ed91b12d51109e36d81f9065a109c342c28f10e9109e226824503f3557c6ed84270032001c0fc91d529f5109eaaf90a90e5e376c00a84270f721b4c3d54427aabe1b6c33c90c71bb6005421387ab0696557c36d91e9002a19f4293852b070e1ac44fa4245865a0d2c85482450146483453a91e48d0331dc1578521190918a67e290472ca915fe15e8c7e849315fc12445cfa08e290a2c4cda91b361adc6d2454b8e62144a29ec5d32a0d145e28b821a8a6741740bb43959fe618ec86d42298cf601243f187550cbe152c0348395058e194c2c48229046e14cc3148f9b03b60b5c06e8c830a7a0cac09895d1269114f602487e30eaa3e6c0ed82d10c6a1f9415d865524ae210453284c1192914ce2a5853327ca08a411b85cf0d4114ce2e783950a9619ec1638f9b03b6445411482370072)))) (q (q (ReplayFast.packedGroup 6 0x1f9415d960b0362020c0ed88c300722ffc51e887b165506c65ea81e3032a33c402487e30eaa00546798239007206c402487e30eaa3e2c0da4239800e18245b780292bb20856a388c20836b44f460f41a1800e00e433d86e105761814864944d1562183c30e8ca70fb6142c19a918d1d820ad40da8a5505da14fc0d085a32af2137a109c0072bd9078e01c819519e2005467982bb03c6084c101808303b6562c62f421383c620440ca8cf1002a33cc15d8c1f14fe46a407289e68407001c7c241e3832a01a467841b196da2caca068aa2832b400426c82ff13d203d48d98d98831703940748a6c82ff079c57441698dc2109a0a2d6d516dd049e1a688d88213156c00e8233059a0c3c90f92ee81f71f8c3f687550eea0b5c0a2906480e70d54163938f1f3653b403990748063115c857401393e603a466740078052001c09380fb0062004c0848d211a1a343c13b80b10cbe07cc11b857d2ace0d8428987330ea20aaa003c0071a2200c40bf90770052072488580250cbe07cc11b812701f619746908d0d1a06345c0b490f90842349c37d83b10bbe1e5468d83d323421664694417f81f600a4009c1090026342a093c65f0cba2d1a07dc65f0cba2d1c07d81268257207c5b2802881f703ec2d08d26824f042407d857d0062349c2cd8d291a4209ec68d84391a2e18547d94109800e344207dc0071a2200c4690865f0d5a00a410a8d0b179610d46818d1708420aec3804031800e03ec01881091a22348c6858203042a197c32e866113090426018865f0cba172c01881850b6e03ec00386410d5e1a9c32e86610d5a190c1f6817f0a4e06c42268299032a04ac139826b016e073c051948b0bda08b427b839d1a4a11a429a818b070e049c0a08109010617141d686d082130424ade41278d5a001c3578273030a078c0d08071024e008a0c5c18b02fd080e68585631a2d078e32e86610b8a0934682412b87da05fc09584250cbe19740e0c0391a9104ae1f6817f03620a642268031030a03ec35786ad03c6432c10181c1016e155c1ea80a30a6a0034ae9812b2ba9080e01882bb0cba2dea0f1c0fb0cbe197433080a70e810706003823b1a6234ac11c8d2c83630fb401885b70cbe190431f865d0b5e54fa0cac195006105fe01885b70cbe190431f865d0e7500c60bf803107e6349a018c65d0cbe349cac6817f1a4e0fbc68d8d1701f6342c69180071a2200c432f86410c7e19740d88d0d1bde0a6c0f1820f0381078e1e9952724ea347c692846f033e36020d8c03103170b7c689417f8cbe19742ef8d26806300c469383f32b0900c607d8d0b04060f4c0f181b10afa001c6918d111a4e345468d80411a2e0e34014820f1a1a166c6948443077e1dfc0188d2503161adc28a4031800e34440bf8031042505fe0bf82138a5e3422101c1e30cbe197410185df1ad1080e200800083c7349c32f865d07de177a0d8cd270cbe19742eb4169800e084c68840fb9a2605a407d81b10b6e197c320863f03c634120d8c1850b6e001c32f86410c7e1a9c32e86612a7e093499f85b3089a0b7c1058301275606c405141e3a66216cc0cac65f0d9103ee0ca80fb07da348a0b4c0fb02d20fbc1f68d69032b1974330944882d303ec32f8d1b1a4e0fcc3868d2302d2341c0ca8d05040612b483c8d24832b197c33086aa82d3197c33084b104061aac68240fb8002561407d865f0892011649283c8800f0114003865f0cba172c69340fb9a4e346c1ec8d16808b5614003c045000e015c00c80531ae24752022c6af0d4e1984356804501f603d4088837927062f8a088c0b9072d03ee02281bb2acd011608881691a1603ec088865d02d2344c1808661032a011412e82af03c60ab45e1425d81f6044432e81691a260c0432f8045067e065412e865d06021b0c0f142ad8cbe1974a86866103ce2bd457580e90a0a470c01c8acc83c7197c32e866119ba32ac6628bdd0a0a47cc01c8c28808b05a432e8d130602065432f8661014e010c0f182af04ba01141568616855f1a9c25e921c855b199432f86611572428457840458cbe198405386170cca16dc156935d219a1a0c02293fb281e2a62156cd4b152d078e32e81691a2601243f087a30fc61ebc3cc830100861984053819506da197c31f86450d5e1ab432182ad0ac2097430b866505ee078c55a8b8508ea5ac492a850b096e239407e82af16390bde33280490fc21e8c3f187af0f32197c31f86450d5e1984356864317922efc23a96b124aa142c25b88e501fa2f4c157c2fd05162f42156c0490fc61e6433080a70b6e197c0f381e1196a09749ae861701d203248d48b6d281e1b4a12ec9bd1a45065632f865d0cc227c44d88029131a010c0f389bd196a348a0b4c6af0cc20974a5041118cc203d49c18d0482131abc3308903125d03ee1e5863f0c8a0ab404e809f20c203ec1bc83711c2e0bda07dc2ad1a4e0abc1cc8d130cbe19743308ccd13e2461ca9f90610c8a1a9c1b681092aee065407a86e301f634243988d070cba27c407486610c8604444ee93f10a3a325c0b441958cbe19743308ccd13e2461c0748d3b118e34da084c65d0cbe198466689f1230e03a431f86af0c860b940ca819d0212412c9fa84f9185a03d43978a731a72047c0b442ad8cba0abc32f86a7078e0cfc15680a30572118437386a10a81118632e89f10cbe) (q (ReplayFast.packedGroup 6 0xd242a0851f00020dd4a3b867107be031cb07868f0b42251a063c671018e166413f8b04818f3e6c06343498692410a05bc4dd0a4e02dc82f84708aa3137433886dd03b2031e00085d9218e031a29cc6dd099a14e2259c56d0ef90f5e25992b92da2448c1eb8afa8a7328dc36e90010a7202dc0ea4539a862150a042d0471ffa076c04241af835e01ca299c329089d145602f8072800f001c9cb4513800e274226bc00716fd13460039106899b001c54344b9800e2002186c007061912de003901c8963001c8a744ad800e3e52230c00715c9074600381d088af001c4e24451800e2832227c007102d110e00388b88873001cb164427800e499a20fc0070b7d103e003859c8817001c7d44401800e3e5a06ac00701a90fee00385b887ef001c75c43f3800e38a21f8c00710050fb6003950287cf001cb0143df800e576a1eec0072bb10f660038e7c87ab001c2d243cb800e38e21e3c0071f810efe0038d648763001c85643ad800e3aaa1d5c0072ac90e76003952a8733001c4424165800e05921cbc0072a010e4e003946e871b001c90b437f800e4dda1bcc007226d02be00380ae83f7001c0fd4377800e3f0a1b8c00724990db6003837e86c7001c8cc434d800e40f217bc00706ed09960038fb6845f001c29c41cf800e1aca0b9c0070ca505a623481690c1a10d403a92dd142905a67ea88d90c0a05a40b9842d039e53d4ab9844f1601073e3028435296a10b42058033039e135c1fa41cf800e00c41c983fb094628320b9c605085a102cad1924709b61934814834d233d05a60b4817309521924ad184ab0c0a10b42f785ed086a00e483b842527120fc417b8b0082e712a4ad18605296a10d40b98ec91a9200d41324173800e073c5ca4169800e181421685ef296a10d4205803302d212949238a0d05ee0fdc83b817282d3001c3028435006610b42f785ed296a102c20384a314be577411781cf1e162b940b48300869b00c41fd433f979e039453e42f787da4f5a176c7f10b5a042a166c6070f6e2b041168781173e11420a6c2c702990ade003864a855f5314a684281800e27020acce571ca60f7c726409b9f9a426a040d58f010101ce039809b02b21b7c59982ff162e0a0419786df228202246e78ecb055d0a0615b857d00e60a040ac85d924610ade04d807302b21b14039815924620adc2db8b33050200046768bd5184200a465195af03ce276215bc0730b9a33ba157c0b50f8d0aae9a98e76850301cc26e900102b3313c0ac8bd484bb0cac303822d158201ac416827082b3056412e81e90aba08dc1b081f3056e0acc6fe427780d6571212ecb6f000e01cc36e8a8701350856a3f802882b305645b7807319da3b2c04d415982b233cc34c823700e60d8404d86dd19da0adc159802903c238bc610832b058e09049cd85fb1bfa061c2b9857f2865056635a815900e5061e0f082a30cb63dbc7ce4145a0a21fb43ba87e11ef61f8c3b0949b237658dc96d90631a9a061c14080ad088a1cf2039c27719da026c0398cf100921f8c3aa8c411f36076c5ea9047184101ce5b7825d1a92153430182b719e201243f1874300e63e6c0ed90170be60514a05407399e2012412e82af1a921f8c3aa809b055633cc0398029042a2f52157c25d189d0aae678809b04ba352415b80490fda1dd48318365066a0da40d18c2106560b1c18e8233026a3e6a13bc2ab04ed0ab689f841e855700a40f38bd484ef2f5413b825d0aba352467880490fc61d54974904701ba097404d833110c2181c6778c210aa601acb2f86850a6509de04d825d0aba35241988cf10cce41140148bd52b5e4cdc03b92dd18420cf4b2f425d84ba33c400a8cf317aa00e43548c2084bb097401c8c2084bb09745ea42738a9a180c2f991ad0bc62be212eccf1057633b4678801519e6359c461424d8bfa1a647cf8ae10bcd08ee2a68603217a17cc207800d0e0e3e6a0f1c32b058e43dc18e94ed046204a405141b5800e19ec506921701b605d20cac36318e9062e26c84a52c8212ac24187031c19049e1d5800082331fb43ba87e30ec2520483187f728ad026e4f481190002026c35a818b032a049c0688082832b2a0c5ea818b097232f2093c12709ae294c517418b832a313c678811900022f540c586752a0e174c676418b9506062c0ca8029056e169a0d8c6752a0d062e6788a8317aa065408c8001145233b436e818b000e157407281190136065462795af034e57b44358c208317062c08c809b0d3232f466a8b5d2659062e07286dd0232026c34c8195189e069c4358c210cea084caa38029255a16dc8354119831633c42688a8317aa03940ca80490fd61c5c0d8811883172a0c0c581b503c612aa11cd0792981078e0ac818b0dba06d433f823b032a15fc2db83d303c6069c5ea86b504721f5c0148df71c160ffc0f382570df2093c66942398e061b740ca823907ce00dc713423b898e335211cc6dd032a59040ac86b507cd078e0da819503c608e42638c4484731c0c0ca88eb03162f5456984a5145e00dc70581e703c231345228b3c83c72f54072818b032a2eac62241b581ea2f54072818b1b46133465e418b832a062c54181b1834e313a0c5c007032a136407a8bd503163664344868f097a0f4c08c87130eaa0b4c15e8d9107fe14d4aed83dc832b2f540f1819519e2005467986990092) (ReplayFast.packedGroup 6 0x5bc05b80cf03e215da05bc03109b2029426e802500020dd485c9263217e02dc013868f0b9a36640f98be508b102de05b808d0062009491680f30c121542079c031004a1374000842d1f6a0dd205bc025245a029428f8521014602dc3029254816f02dc07980310d1e136401381f301ea37fc5f28d9881e702dc01884d9004a13740008027019f07cc07a81d9103a06245f285c91c1d02de3048031014a009426e800120fa42fc1ba40a5917619c423e80250062137400083750ce23bd49cf8fd105b20db2012c03109b2009c02f86710a4e11f445d80cf016e03d493181431f5a03cc1ce80a5071a05cc8d293f301ee0b6417480251afa38dc7158e1528c20802052c03109ba02dc26c92630a4e22ec226805f1f5a03cc2a6867108fa009c1ce80f50286033c2f0855b0bd207ec7f4816d086611c405283491afa37fc71b873f1c5503ce02f80b7006213649318fad01ea149c45d844d0ce211f429a84dd0656090414387a10bc205ca05bc0f30062149c6e3867108fa14d409d81210ce200c429388bb01e6009c23e80cf0a6a017c36e80b7260205bc0a089a525461a3c16f8381154d048633880310a4e03cc6e3847d0a6a048409dc13b00a60d6a09dc16f1ab6015463341218ce200c429388bb089a03cc013847d019e14d426e805f016e11c40bb816f10a20cac4339113056103ce01386710062149c23e88bb019e13640798fd102424c7401482df12b5048601884d9270600c429386dd02424c0422e412180be00c426c84bd00e61d6c3cf80c913b503ce01884d90d1e03ca067c34b21b903164e6802880631fe439586710dba033c018813d218d00c60678029004e400415987f9215200c4395805f00e619c436e85d315961f6418b865105960b2416d82dd05b20b1c8ce800d094a49cc36a92b9018a26344d889b90a3637244ed81510241033e014802720020acc85480310e5616dc36e867d0202033c00085d3159611bc233813b02921884ab641498002119c23784692152017c039869b169e425c6c089cd09a63384488893b09fe1c9209ec6230b3209641ef413b9fa6081c92840cf8ff21cac1e983d705be0b6c2678438817f2c7c0768b60815f017c338819710ce380409d4031804e07cc0188149020100c601381f3202e47ac02f8f750a42147c01884150e56009c0f985710ae61b744ff83472c2d00c623682990de5009e36e80af069a00c405780270ff21cac02f86dd017e1d2445d82df019e24940c2969d0c0e113c2ec82532baa17d2067c031017e22ec28f87490c16033c23694b506b9033e05f80af006222ec36e86712422017c3058379027a250c01381ef0a5e147c3a487f908e20b8451780f50b520c2205fc031015e009c3fc805f0ce21b7422680bf05aa1b2c182860b24224b041bc8253027a42f4acc913908da13bc26884a5019e0b740898309a59e261a182c0270e560c1430c85d8860b0b54057803123ba188484742d5817e009c36e853e84ff374c2718e68817f009c018844d015e1b746c6852f0176371c7ba91dd13fe2e5a018c0bf004e02bc3958149124a061401888ba8313264c4c741858dba11520a4c6dd13fe250ca3b40bf804e040205ece351b3d009e057805f0ce2136411b86dd0292149c29a847d1176371c1a6844d048a03d405e860b25820de4129813d2152187c5cb90bd0a9a11b426880bf05b24b3c95181891afa379c0138d98817b136405781490a6a1b741a6824501ea017c26e85270ce222ec2268001030a1a3c13f8471017a0c141a19301027a4b3c9258e4a84ff052430694b506b5091619894a0830b031c26c80f51b4e061433881490a4e11f426e84d906b63f4416f80f5030a5494264842e829313740a49477140202bc26e814928ee188c022414989ba09fa05fc67121520352057c0af017e02f405a824509ba05243068ab704fd052612284d909ba02bc05f80b5017a02e4047808b05aa3ed41e490c5003e498c6bf84dd0002136402f813b06121a3c0a44309a706076216ac24509ba000405780bf017a0dd213fc3750001091605780bf017a02e4a8d40bf815e2c2c05f9001057102fe057827f0ce21b7404a809f0a3e091426480bf0a820dac19883fe84ff13740008b0b04fe006c1e482d508e20dd216ac3fb057109fe585867101461a0483040bf9b8e22ec338847d0dba073c26e80bf014635aca2d8d78817f22ec338847d0dba027c86a841a815f19c40578269017e09fc1848a37015e19c413480bf04fe228c23e88e305322fec6bc835b08e109fe02f852105a902fe13f846f017e1cac3fc832107b610e67cd85d887b71b741ed8438899f19c43a485910b360354abb43db85b2250213fc607017e28dc0468937015e0c8413486710dba0ec413f91cf07b60fd4258831716aa498c3bd43db800255541ed4321815e183492940bf815e0c84057826900be01cc33880bf0a5606e423e88bb0dfa17b46e883498d1e0d2205fc0af00be19c405f852708fa14e434784ce8a7355746469143128d133e7e8834985be2c121a1c4d9099e310a190c46d170256e4414429981462fd49ff427fa8460004395805f0f520f6a0eccda706423682063c4d9270502be29c8a370ce21b74a8e80c70c1a01bc1ad8b0f015e150428f80a303b255b414c8b0483b31a3c0ec835d0685031e29c951d09ba19c436e80b7161e))) (q (ReplayFast.packedGroup 6 0x177c1ef93a1030616bc0fe851300ea10d421990350bda09a40ed821a802300440018203057608a433e81b50bbe129a0f2c0b9065906d605382030172225c30385530cf605cc1008a5303ca01cc24480db036a456467c8a8b19b631546de8c26836b225c2a9833100ee06d20f2c1ef03e9004611480b9196a000c11480b902d210ea001c1e5000608a405c80111969079615d822901721a8c00880a7050e4ad2001c5530cf6038c008800281c705ccb39923d01c650e2008c8970c0e154c33d8173057608a433e888f090644542408259191a008c041803711b2177c3c44003817208a42a9867b02e611cc02487e3014e000c185860700921f8c3b082bb0aa602e41bb93c703ca00443078c271a9a31520f2c3770172087c4e78c27057e515c62a40e3865248f411683ac8007029c11480b906161e643aa857d005219544ae8cc7195a30ac66f8bdf0936126415f81e50cd2038c823839f0fba07742a480028613177c41343078aa60d5c046809d044e29e215bc0010c0619f418082b6830b01243f187551f36076c31482bb086e0612182c9b9208e26c217bc1a71e3d0b564198a40854b123c6074085a0a21f8c3b08755118602148a94299a54e01ca143c0b918d509c605c8c26800f4d8c003426d84da029a137c13104b909b600a81690cfa0aec11485dd0f1109aeb2f90051581097619595d12035096623f84810c9a181c69f88d2817302e42fe835900d1094e303826b143609c20cbc1f7008505b68778565175904661b1845081ef459403940b9817203dc08c8039187d046608c80b9180a32c43548068823303dc05c8015187d03de0cb867d06c20464591816d01ee02e4034825904a6327c334933715d9096605c8083224a0122129c197044b181c0c0c3310761046605c8cb101ef0aec07b806920a2503415f8119118503de07b816d8172301207bc2bb017205b40cb8ac1066a30e43ed860f224e19342858329089e129464d89d3097a14dc28695bf00e603dc532416d857605b4112818102da02e41298c050d32065c30380490fc23dec3f187af0f8a0aec05c82c7158208b48ac833502360714360860f0bea0ff488b807318f2020c0ed8569140646445324253814e065c3038259030205b402487ed0eea1f8c3d782bb017226446048253058e456408d825d2a9229a463c80f327da01ca12ec1970d8e259a12cc281032d06060cb860706ee1a740b680490fc61d5405380b90caa06044c8878d0a0a2ee482381e715d9094e0538c5a830305b415d822502da02e40c086a309fe01cc61f81970c0e01243f687750fc23dec3f187610f8a0aec05c92db2902418c6a686310a16068c14f860f0ad259840ed85b50105060634e80490fda1dd43f08f7b0fc61d5405c8197046e157432a8c3f25b652048318d4d0f1a1114056818104f6245c2ac92d1139d08962828a2c82db02e464a80b902da089416381970f6e59a405380490fc23dec3f187af0f8a0aec303803922b209dc12e8c79023603cc0ed8c3500e60ff456d8568844b02e4b3480a700921f8c32a8ac30f1a2f04ab0948d057601243f187550ec205b40cb80a70502310c05c966917825584198856515ed05b605c808303b60aec4b380490fc602e432a85fd2b1605b2103c08b073505d6163936725ea319a05cc0b90cfa15742ef82bb032e080c3c440c9858618f205cc06900921f8c0cb820701920b1c05c80dd25d2076ca6b40b9858e0cc40b491fb00ee01243f687750fc61ebc306918902ea347408d812900e6089405c825309ea445c232944e844b04a411292348193065c0b4820700d201243f187610eaa021419891fb00ee1fb43ba860d1372032497480dd01d246240ba818d04a648d4113846284a7068c14f82f706d2310a064c0490fc6065c103816900d21d843aa8085019219944dc833123f6076c0f38307158a1a0c0398b19081208ac6198022819301a402487e30ec21d540cb8207010a26e40b480a7066247ec3cc8c15258603a406480731632102420681ef18d1081e0b4938300d201243f189f725d108062348a2483eb171c1fb41f1a3ba38c20f7c22b2b910766197840a832f352c6b980490fc61d545b58039165e411c034419589ee01ca0b5c16b00e506267bd8630830b19543c68e59292d05fe15d83a9054905b688c878c82b317ec6364153814e01cc02487e50caa3bdc15292bb26a213fcacd8ae282a3282451a41498e36159a0a0d1ff1a8904f60d380e5161104ee198826c824348140ed819481ef0cac09890cf10764fd2079c12d045a057c91e85f504de154ca8c40cf8cb61fca05bc153293502be000815903f63d6a052c32926ce3da2018c5950b3e05ca013c00103ce0e9c7014025862a40042ef402189ba136425e801b0dba00846588505004a27cc6748029002611d48f9849d185e544c0f08b3316fa316c90881a71525009600d84bd09ba00046588505004a17f4013817f0051009e01489e50b922e0a012c01b19f1008600083a51961006e01884dd000200941ba801b0062029426e80272172008400680af1fa207c458285ab05be1d22057c031014a137485c800d004242fc00d80270d1e17342d081f5128d006e0528025006213740008375015e006c85c40af96160294290851f014602d4018852b004a137400084d9004e0dd485f90b90042007c0069263015e) (q (ReplayFast.packedGroup 6 0x1a49a2830480e301c4036801500ea017c00180b90cfa54fc67c8c27010a207a038c0b900ea017c0368331002a000c33e953f19f2309c40f8c5519ca0cdcb1b8c370fc501b60388077002a01d402f80032b32180c2a68f9b1b622be40418c7d080e444c053832f03b246943c2806d20ee3514740809d202a0df49e740a78006020c02f854d0c0619f4053857527b611a42ee40a780063e6c88980150106180c2a68db10cfa41d4a7a8e8105361c82041c075002a3e6c0ed807705760614040c01500ea2c5403488c3278501de00a807500be000c33e8077001a01c42a68f9b2876016c139407780ee01c6038806880ef017c00a8075000619f4301854d1f36016c80b827320ea11fca7a8cff0102027455e86030cfa00542a68f9b0006444c6d8943c802b19f400a80a700ee19e40418d490c0615347cd826d202e41d463185f2810701dc00a867d1a92029c03a805f04da50ec2f24077844a017a03ac075155a017c03a8015000619f46a486030a9a3e6c6128afe80eb017c03a80771f36180c19581cf18821534acc826f202e09740948083047608cc1188135169e06e429b83f52bae2382041c54d0c065664154925503c501de02f832b000600e41638855017e020c03b40bf8cfa00e46b7408398f208b4035915926ce597c09680be80eb017c195800300ea00e442a80830c0e31e4116827700d64d9c386965f017f426ca8c908721d209e49b895fe810701d403bc03914c501d6001842280bf000c02f807701062ab403a408380d201243f1875500ee0b5403480bf0106076c02487e30eaa0b5c0728304817f01dc05f8f9b00be56640b480a723ce153440a93e50b6e076c03480032d02095467294f50fc6183c3aa90470b9e0b5c6538c0b01da28ea05fc0030cfa177486f807780be01dc30380a707f20ca433e801500d2000c02490a90fc6175c0f8875503aa023405f816918ce000471683011eb502fe041964d04e101de03b828100bd01de03480b9057602fc0758077151a331c9e284c081d701243f1879900d202e40d080eb147e3bc460b40eb809206843f1875500d202e47fe94c9177603ec52440bf80921f8c3aa82bb0172000c03480bf01d605146298bed188e411c0ed80ff0105051602480b900d203ec2478c2681ff017c30380030cfa05a400085db1c5a0ee4a4c40fb80921f8c3aa82bb00d2017c11b80290172211c51f904703ba0512075c0690172125a05fc0b919f201de02f8ac1066a0ca411680490fda1dd405c8607038a183cb309041053e0d9462a40758c0e17aa02fc06900be01c602487e30eaa00a405c867d1a922dcc01c9471184d017e00180290cfa153402f81e100e201d402d80490fc61d548238c051482142421b407580e200a402f81e10c7101c602f802903c201243f48739057600e42a680030cfa01c403a805b142201cc5ae807714960a8c10e4077805207843f1875505a20b04161863b05ae1fb43ba87af000603b40758cc91886333c9ec906501f60ce419d81a909d61bc442f87ce80eb017c01481e100921f8c3aa82d700e20b4431a87e50576195403a92570c563964420968d01da299203ac00300be00a40f080490fc61d5416b80dd11b2108a038c6030a9a000c7cd8c250cfa1f9a02fc54d000600a433e805f1f362de450e805b03b6170405f909080bf020c0ed800300522de450e85c10fc61d5416b80e51349016e0b485dd27c9010e5bc82a318ad00463038553044e0a2430e829c800708a42a9867d0cf6000c3288011002a250430c86d900be0eacb078d490c0e060c3d440118452004403a80b90452000c163889700220c2c16582c9057a194402487e30ec21d542a9805b04e203fc4e782d105a6076c06e804301060cc41298785043e089c038831118ca046c34b807681ff01cc02487e11ef61f8c3b087550fca0aec05c86550f1a054c77b8ca1032e32b461d833102d901de44b82070c0e154c53d8ec12979016e1148003112e181c00882cb05920af432880490fc61d541bb805b05a2076c04184cd0a3a1e7419882d105a6076c06e81668023000c32882bb0452154c05c801109aa33e2008c0030aa60d5c07f817f0002080c16382cb0ca219ec114801100ee0cc447c84570f0905fe3028a5304023192008c2290092000c163801101fe080c0bf81a18172331c6218bbf054a29ba0bfc2bb0996079207fc2290172000c16382c90022181415e80490fc61d542a9867d29763524206840102fe01a421f82d316be03b407f401182d2154c1ab800305920b2c32884a5000208a40fb861b058e00a433e85df00220c1c101830111f208445ad813f04ae0bac174947b1eb5004633e822902d2177c2a980030592181416382bd00921f8c3aa802929763524008840d080206820c1c2290cfa029c0b48308802302e45bb93a517bd000e1148003002201d633e87ab1a9100460088169014e181400185530cf605cc02487e11ef608a405c867d040201d43078cf903064b8a03ac553233e591c9f1848901ae036c03a83e083070044234822902d2029c05c8cf919b614347ea807280eb4c6c6a440118c3619ec1ef80030aa608a433e8d490bbe004401c8183151100463028003045202e433e8d490bbe005420081a119f1000e2a9867b02e601243f48739057608a4014867d0c0e225c001861b0406004424181690902) (ReplayFast.packedGroup 6 0x32e01c81ef0182046c02f817500ea13fc079816d103e032c19a904f040d05d640f817502aa03ca0bac0f3045e0a2401c8174845f00e402f81750466072628081b482eb05a40ba830106c505d60e080c1012635442bc832b045e07ec0ba89e10392389a128c65b103d08ce02f869b046603744b8881e846746bc02f81c100d20304049832b292a08cc9ee812d1aa2088a119cd51095615e429b91cc846301641d241c180d207020ccc1990a7d088e0118233296e17dc22991fc839f17fc32b81e902ce241c0fa4199a93e0eaa0bbc049094904a68fe886c81970b1c195831f025a04a418e805f09fe1a6c0658171830e00a2065c0c1012618041188233036a319c4fe405f8262030402f8401001d017e19581cf02ee0c3c081805f0ca20df418f832300460a4c9e0405f86560664081830f00be14a429881712ba631bc01180cb07e24ec418a41998c9a193c56f83a482ef0e341ce80d082070e041cd83a481e701a403640c186560ec2034caad06560a040079303026204b40cc80690632181c07980c106a201acb2f905d057205dc8e68899109a426c081867b02320dec21384a307510666195822d231505f627f80748183181c00780c12b8904fe52284a481a304c4039409b8d6a03ac09c81ef0f06207a046d52d027e022c17d83411a91013e0978f9b025e15343018abd0282013c77c83dd013656c4046969e809f04bc3018abd02821b8449c81cf03b60194193827301a20c1c1438339009d0506408812f8282080ca9f82d50006019413b812e8283000c13c802905aa01945a8881e825f151c0369209103d04362748752817301942fd83dd016b06a40758f89040d02ae2828b57064a1282042c359139501960328085270502261e1868f1c1d019606e86e103760cbca54808905fe02ac06e81bb065e05c437094a9017202d49d5838b164a0194047819923fe00e417182d902fa110c1d5812e817303740dd832f02e252a414081990dc202e41c68039074e00240ec807c8173050414081bb0dc20cbc1c382b501ba05c40cc908b08023f64147828b2952094448183ab070602e432385f881730374197817103320e1c84583ab0706094417e864f0bf102261c581cf016a098c20e4085810a037420894a9011245541408704810b02e42099523062a0f1c8f486e10a82088ca9180dd09520124086808529520cbc3d68039085605c4a9294a4810b0c842868084821b370c0868df4878f104c17086e10a82088ca9182ed0116027c1e390851eae095a1f2ce9107ca3772209c413033a0bb2209c6e101ba548c18a84ab0a4e088c25486490ca212dc6a184131bd6058c6f64413821a36e40b18dba8823548c12b40b9aa4606ec12b408581720394042440d832a0e9406c94ac809f25c4027440b80925452204c65715cd0fde00181e7103d0fd62db81b12a7d0faea91857e87d30f5c01443e3888e47f21f0c39f29760e940ca801d29590f4e1cf8072877b0f4c1de400187d200021edc3eb00010ed61da8000876f0edc00043d78b8600021e1c5c900010efe1f180008773131c00043ad877200021d5c4e10a490ea62708488874f138480a413f89c204fa039c4fb00e50e9627e8072873f1034039439d882201ca1cdc41300e504ce0998072871b1464039438389e601ca09bc13700e504c6098807287031214039437d890e01ca141c67b0505058630181608323064400043758f6e1e02035c05300d507461df81d086d73bac0004363942e00021b0d0ed17b10d7616584ac86b70284b3c43598aba23ba1a5d59910290d260fd92dc868f196c18843438ed601ca19fc6190cee1da219cc343067e2a6c19c4343836a14240d4433f80e6140c0d4433980ea141c0d4404d8c1215ec1e1804d1cad0cb6387858085770e9c00042b78c1a0ec20b3c1e503d207b209ac0b902ce0aec04282b7026a17f4503412f825e01ca001c00319ed0c86001833e8637000cb2b404f8006013a055c00301550c5e0018554862b000c4f8431180062faa09cc00302710c1e001838285d7000c31342d5800633ea169c0030ded0aee0018b92856f000c55742a5800650aa14ec0031a9d0a260019562850f000cb1a42798006543213bc0031b8909ce001966484e3000cb45426f80061e5a136c00313110976001964a84af000cad942218006088212ac00326b1094e0018fb08477000c48f4229800625ba113c00312d1089600188f48423000c4ba42078006339a100c003183507d60018bce83e3000c5f841ef800631620f6c00316b107960018bb6838b000c64e41b5800632ba0d4c003152106860018b8e832f000c588418580062d8a0c1c003168505fe0018c5c82db000c6804167800632ca0a9c003186105160018cea826b000c66840ff8006301a07dc003166103ae0018c2c817f000c60940b980062fa2053c003149902160018a948107000c5b4408180062bf203bc003164101d60018ccc80e303a48e1406d80062dea034c31b2505017e27c8072809311fc0394015858e05ca001c069002a01b402f80712b320cc40018076802b005415d804900ea01c47cd81db1186304200ac0711f36076c00a8075185e411c3ae87ed009201c4036805f1f3607b43038015000600a467285c11356332a03bcabd04fa534415b404980921f8c3aa82bb091601c402f806d158e3e6c0ed80750102))))) (q (q (q (ReplayFast.packedGroup 6 0x32c03480b9009247fc55e81f302560dfc15685df0b96383a065ca9d00d102e6140806d01721b840ec80ca817300e419c869b00ca207c32d8311040e05b428680b8819706d428086010d3600e40328347103d013e0248890800f05040658007009d032e09785dd0dd60b541f485dd202e0f3473d805b875a081a026c06907220132003c12f00d2017436d860900b605a44db864d0c8e001c9494075864a4af2038d57d033101a6034807100ea03e408183390196081a081c6e103b101a60148069050201c2034c81f00ea06d4282865900d201740b686990d4a1d74038806d28e203e601c80ea80e3207c07c823700e20ce4034829d238603ac1298035056e017207cc81f1a9201c40d4807500d2359c117910c81e700d46a440b5866e1a64352862d0eba1d9c5a6407180d201d40f7807102da017405a881f00be03ac09080f280bf181402f40f380e205b440f8075016a01a4902881f02aa01b2038c81f03de1ad403a806901e603ac09c80f9036a1414038831481f303ac3c1821500d903ce34c80f300be0cac1638605036a14140b840b589fe1452037c605073e154c7e385f70c1e087c6c7406980de0a1c103806f00d202d401a80eb00ea1a8c065c81f23e60c5205ac5fb06ed026606580ea80df026403785fb040e09dc0b680cb01d60ddc05a809b027203e2065c039006902d60378003073e081c336827700ea1a7c2fd8377016a07bc04d80eb066e06a4065860f0d7620148c8881e819717ec2fa821f019503e685981a881c717ec02f80ea81a7242411e8e2e8197032c40f40b5806a1b64109406f8d4617ec2a6806f00ea081c23a80d30af202640b6850d01c6183c3c588050f5e13941fe8433085a02d457c40e380de081c069809902da14342a686a30bf617c41fe80f900de01d410380d3013205b4286866d0f6620247fc87b10f361a8c07191f70629038e2fd8065027203ac02f826c8133026440f40d38bf602fe1cf878f0a9a17dc14a857904c610cc8d680b580be2afa037cac72b3217ec03a834b035203ac05f881e8047153494f839f06b61e3c2fb822b016a01bcaef8381004501be1be8133032a58a4037890c817f153494f94c90dfe1d4c1cf8f930bee087c115911d023602d608183a506fa008a04cc2070a2a05f428a869b00ba1b6418a80b508d202641cc83ed017e1824916900d03a902fe32d800304ee0c4c37481851da202fa04cc6d900ba034c05a84690a82142c28a869b0cb609b404c820301720c4402e86d906e20cfc304812e813309b436c805d01a602d423485410a16512418a80e300ea017428a869b15aa0ff4af482770131038e36c805d08d21504285851504aa084c15b825d135e02fc0f881a701c502d6069805d0db2137c29f85430a1611b4084826d016a070c0ea40b5816a1452084c31500ba1b641f6807523e603aa069c67901a6137c084822911450426a24810903761b6402e839909be19e428f852f245a1fec10282711e91042626f826d01ea368a069c3150212017423486d90732034c13b831300e904260d19449062a09b403a80e38e321ef2069c60902ca555a066c0df0b0d01760da85150a02207c32d805d0d3a01a47dc80cd00da207c181805c819b1b642668515036a140402e881f00d2095c8e1408d837235fa03dc48114be088c358830e80bb01ec07581b50072065c04682b300da207c01481a90cb60784377805d2646355a046c29f036e09c203dcaad01d501a628a807b011a1d4c034807508ee09e4144881f0bf606a427482530761023603480750cf20a1c13c881f0db213340d481750dfe03aa034c2870bf601a404680eb023e09741d8408d86520fe2034c20708f609e42a68287103e1a8c03d8069247a090c0ab407b850e17ec0c0406981d6081c23d8279103e06a4086881f01d60afc13c8d6718fd019e72581631c9900d603482c722b200d4ae28067019a00dc03d4067806a597c116832926ce57140ed8ac1058e456497b8607051e000c034833900ce0b8c843886d0432099400a85532a7e207c386808d03ee0e7c09a82790d323aba033c0352cbe08b41949367103e019c82e831680cf00d4ae281db2cbe0b1c8ac8329045a4bdc5608607051e000c034833901a60bc4a96833d04c609e407185530bae54fc6b18eae806b0b1c8ac822d06524d9c97b8ac10c0e024c03480350012019ca9690f7059a2aac1ce864d032900d60348035058e4564116832926ce181c049807b01b6034c08c84c5213501ee1639159045a0ca49b392f70c0e024c44c815f2136086408c4035858e4564116832926ce181c0498069006a002400f8137021201ec04781288213181c0498035003e0b1c8ac80db00122b04116806900de43dc20385f50c1e181c0498451066a0b541498314806b08b40348329006a0424671956a806b0b1c1168ac105c6181c0718899006a0292149c1a903de05b40d3883e851f0d2c0a64263873e10b211dce7f09c63a12110c221047508ce32d806d036a1424143822f12e21bbc0328270845f1a6434d851502d9017602e82b304e234cc37741e38a2a0c5412b8fde832f0704301805e82eb1534071930b1f35032e13681d281834b440cb405f8656032c0608093038203cc02f82890a9a3f6c15481e280bf05d403a865900be13fc34d82c70656032c18f833500d24c6c0f782711f39) (ReplayFast.packedGroup 6 0x400d84d92a4a000c4da8190800f000436e952309b2129408080491f0e43fc001c0010dba006ca8d95250331000601686b50002000c305800700d208a413e802f066214b4115813f03f600d42a78301055e2e9201ac069000600bc01c825900d20004001854d1cea08a413e803526d900e603480010006153473a822904fa2b1cac990df164e291401ac4510bb900be0038003005a1ad404d402d805a000442b805d042100b60008069000609f40b6805d0db2564c43192f3148a0d34252804b2aad000e05c802d0006207c03681a902aa08ca001c0011f36405c034800301ee01a40018049005e0154118402f80d2001c077800300920fcc56c827109d900b600180010c1202fa001c003050e00b40b6800100d205a486f82830bb900b6000800300da3e6c0ed854d103e1a8c2fd869b040e034c07181a9005a1e2c30785f107fa4b243d88fdd04ae0b5a016c8050e4604f418a40038006072440f8003040e0174016850d02d900b623d869b0cb6033c7bd805d0e1600b43c5816c805b0ff4b598000800701b4001805f000200b43a38035005e16dc86f4035903e196c034820708f60ce4000860902d2001caf782710566076c1b5824b157e087c21983fd2ae253540b6402f80d200040b485dd009900b634d805f067245cc40f4003800600b40b6805d000210c419c402d800605b402e881f01d61a6c15f800100d23fcc9d792048007000c075820704a2463a001c6b5000e000403483390a02000c04181ed01f60bac03b866d0a1a4e2c7fc82bf03b64e52001c0eb0a020ce40008069103e02040ed938b03690006001805b017202bc056800100720704016850102ce07b407f808103c900b605780ad006a143423d866d000e000401c81c1013202e434c802d00ca000c32b86a50fe64aac8c7870b05de1d743d1833b05d6068418d82d71f1e12ec061802e806b000401c81c1013202b405c80af00b6019400181c5014e020c10081f50a02073c902402f807a195c352875d03d24c8420482d1021e00bc1c782c1065a40fa000c81f00020264056806f0006195c0038065006a000404c80af0d3202e419c87c10f921fcc7f28f7b015a029c286878b26f2183c1fe860722120b5404b82d28003000402d806904b2482a056c0690686000204cc05b04f1013e32b86a50fe63afc3b381888003019400380f3103e02bc000805b01d606d405c833700b609e4001865700d2081c15289071c7e013c08d8807016d000640f80c1062a02bc075805b036a016c13c881f00d2000c32b80b9066202d419b8237005a0aec2808207044e19b404c80ad0ee2201400094810d7602dc058843d034a09ec08d855907ee1f52056c33700d21d543b08a231ffa526c205811b0a5605aa000c66d07720cdc3b88787100a520400086bb1ff202b40d283c304f6143c2ac40c180ca09cc02d82790006195c19c86a50eea1d740d4816d0172016c13c806504e6033c7c9940701d5029e0a28337040101be0038065006a09cc19c80030cae029c0d4806f02a64aac10040398072001c032809a814f01940018657000e3124053817f09e207c202dc00700ca016c01c809b806a09ba02dc81f0072032c02d84e7015d016e0e08065000e05fc04d81c1000e07c415f806502fe01a4624822502d200b400181830bfe07a418a82d107721d643a987c90f463e3c024913f095203bc02d837f2a5d016e0608002805b01940b680f9019a016c01c8331103e01940038315021200b409c82d500d2001c201880510161d5451187751ffa068c06e9481118a0eb4624402d8172042406f80cd00b600e4198881f00d2000c32b837f04f202d411082ad005a081a084c0df00b600e412c806881bf033402d80390662207c003806902d21834273822518920eb416a80df06925b3207cc06901f20c540668007103e000c10381ef005b0cdc01640f980d203e4024850d040d03e6905806881bf19ec003801d05920c0452740cd80b6032e0e080ea81830b540d69184810301a482387531ef60afc19b8e3f1af6046c04080b78cda3fe4285850d02d500b604c866d00820edc1da802d1ff21aec285850d0a2209ec0b5811b1c7e53ac6fd81df03d602b40664099abf202dc285850d023605aa016c80510161d543b08775208e3ff485a94e92902077c01680df04ea05ec20c405b800e019401c803500b60ce413c80b9103e06a407580030cae019413986a50dd23f7472780c080df1a943b386e91fba2b443fe405b8072016c03481690b95016e04c80cb00b6001c032803500d205a4057881f057e17540d480f90092154c037839f0cc610340b940f9a166081a065c09900ca001c09c405b800e019401a805b01d50266032809880b702e402d8337015f01940b6405b80ca0ecc003803500b60b54057825d019651ac18a830121a60bda057c60d00d205a433d80cb21760b7c05740cb800e0c047aa405b80d205a402d406580ba00e403286d907310196032881f0172078c0d4406580ca03aa05cc00703dd0196034805d02d20c2402e806902d2000c16a81ad0a8e081c18a806900ba05a41d6866f07721b6428a835524da4c0423d860f0a1616343d284b480733524003c03900ba01a41fd8169000e209c16785de807300e40038553019609cc03480b900920194036881f01f200a419c83e103c20a1c4b840f9800e)) (q (ReplayFast.packedGroup 6 0x5340a08009003e035c0e183cd003a131403389031ca24e0c293853502de0194214880c803b007409e839329060d7206bc0a7029a0b2c0e285d90e1a035c230946102e2103c14681531749035e0e780a7029a1c340e285d90012007c00b80dd027a082c2ca85a103a22e946ff80d70a6a392c95182530109060e0e781831b3205f407a41838052073c053814d028204240c18255038636649ea926303361f4c1e6857928c22e943048ebd0419060e08481cf014e05342ae81f31bfe060c0f38b8516e2049c7a34259810a049c19283d084af049c6434255821207b471b4253940a26340e4881c84a3086481b424b9df63b8475d87091e3907060508219038101360268072848707cc4c681f51e590906a258c508087010c014423f9e2241ac2a38be0847b0e4c9e740db828214fa06cc0db01b205ca11cce3b0472075a11dc1412a9502be32c865b015d031606282108473099c71e405d80ba28c2018c2db006108ce16d83d484632dcc1cc8ca8845f4d4c080417985164f541064039807205e2044c039137d00060448000818f031c00040a580720292021c0390085008601080008317062c000422b8a7a0002114c0390471089e1f58000844b090400041d783ae0002111c46b000108862028000843300e47fa42158072434a108c0392261081e01c91de840b1154000420393fe0002100cacb000107ee01c85ba82bb00e40ae41f78aee00020fac0390a3507c67f7800083df00e456c41ed80723caa0f5c03917f107a601c825e83cb00e484341e3807244aa0efc0391739076601c906083ab00e414b41cf8f4e00020e4c03921050716769800083871a4c00041c1933200020dfc03910e506ee01c89de836f00e4ad541b580720ffa0adc03902b506c601c8cc0807700ec00041ad992600020d4d67f0001068601c9068833b00e49424197807253020c8c0392c61062601c90d8830b00e48494183807225820c0c0392a3105feaa3800082fb5474000417b80723d320bbd5070001003e01c800e82eb00e493b4171a45200020b6cca5000105ae01c89ba82cf22ec0004163a6c200020afcf0b0001055e8f1800082ab00e482e4153807243a20a8d0110001053e01c8332829b137400041478d2200020a2c68b0001050636e8000827f1a1c000413d8cea000209cc673000104de26d8000826b00e46214133807230f2097c039187d04ae01c8a4a825300e41af41218072315208fc0390571047601c81be823700e44bd41198072270a088c03918ad043e2e68000821b1744000410980720aca081c5d3000103fe347800081f700e459f40f98072266a07bc039168103ce346800081df00e45f740ebaa360002071c0391e56079c5b8896081bf06c400040d3800200e444640cf80720442058c0b10072330c01480c3019a457c1598e40819b3b2c00040b1818600e400080b10cea00a406586dd1886052c2668b60819700042db95070785030e0288a708183014453540bf80a229ba05cc05112fd02de01c8c48816b2d5c09383da8163000403789b10cea1b7405884dd159614f40148bc117b60fd405b8a31016a130c5e640b780022f84a8d81a30ee6547458f40b19782000401c806f016200a41e180b717b63b2c1598b711c8102de4d880f51462039c6d040b193622d5c00080b11ca102d6000814301ce03d417c8eee81633a1c3478e82815f014451340ad89b20002053d0fd0001026e1eb8cfc813300e40f986170b760acc6ab4083897e4af202ec05d00ef2f9c00dc01b0001017601c8b99000200e45e68029116e1364870805d13620ee40d38df307fe436482e83c91c86001c5b8406f80722e62036c039023a2e6202ec00109b612940008039192605a4239804900da2e6402f8503139e1a645e6850d17b62f84014805d0cae1c4419a833705de2c7c5d48b8c80db508c000405d939e2f6c35e8bb480a300a4000803900ee310c36e801b01ea2f049c189db199e58740d3869918220144661806d00ba59a41098b6080a3000401c8c4313b6006c6678bc12c3a30445de86dd00de014203bcbc113b601dc92b80290072039462181a70106253c3b8875505ae079c66140838072000400d86dd188602041098ccf10d63042040c03922bd01de000803901ea006c36e8509188632549c18ccf13b600a48a086092c3a304403b821322bd01de01c8d970566418413083971ada053c6c8406f8426457c1598d9680a300e4621814d192a2d840f0805080db079c9c1897080bb4d549f7403980020bfc01c805d270603d46cc4069824e18da032cdd100e5017e335866d19c101760dd82810002017401c8103065e1b7c1c590f521160e143828ba5078a0f2202ec3c10001016e1e189ea809b0f94026805b0476376202dc3bf04fd013674283bf1cdd00e6a918000806f04c4a76403581d208fc6444033a0fa0002016c3ad1ee5001e00084d90036548c36e8007065205e4a8d853f0a161d2c0168177033201c404e819d095628bc25280dd0e0600dc01984730c922914881869507fa0dcc134821f006a37846f48039009a288451a8337143d013628184e50f6a1ca45c6811f1b56051a01cc039135e012e01481e7184d00e60a88039066e290201cc9fb03ce292201ac9b1137229444d7898b066e25ea017d249000100b600380010dba13642558a2f094a0404a1b80370092) (q (ReplayFast.packedGroup 6 0x1cc09c801b044e05dc29581071f6a0054852804d031a057402c90fb008e001400f801d027205dc7da8227032a19341c093a1273e0b7c0148177003601e402d4005803600840028bb880b705dc7b380cb00b601f45ed407984b2162412b4047803a3ed40268139026a0524058801f032a19341c093a1273e0b7c07381bb19860cdc1e18bfd008e3d9a00fc3a70052007c38683d9079207944ac4059803a01cc09c81770a56041c7da82270166005402690a5003603cc25e81a3058e0de4194836d07be17ec04781b503ca056c0968131075208cc82583350d36227c014895b00b213fc23b825923a5016634d81350ffa0d9c280876f191e505c64c401580e604e40bb81071f6a14ac113855300b2013406c8079058e00541b683df075203440da40798aa604e406c94ff0aa606cc0dc80791d8210942fc4107827205dc03240e79cb6397c1df8e6280b3015402c804c8167041c039407d81d2162203cc1390aa616c2039c13900cf05040a3403b826a00e60928b608013043401c8109095600240468979005200366d18d9716ae0202004c00d021a04f4328800900760bf42d080648077007401c810f03e6042401d4009803a00e408781f30212002401dc2df16a5002600e803b08ca06cc05d8009021e00e40f98109028a006c09e8db705fa082c1488ba31cce541415881be801b007401c810f03e604240188b52801300740878145007200ec25581f3021204340048165085601942d08b5280130074059815d021e07cc0848145027a01e40338215023a002400682fd032659f4018855728e500ee255803901ce06e4094807d0012003400e810d029a051401d8065040a14ea01dc55302ba04342978c8b204201cc01d83a902c504a6086810f0072039c0dc81f3021216dc094852f1916053c11c824f042104a6086810f00ca16847da815f0fde001457140e7821e07cc084810d027a06d41c481f100ce0f7c03240398956007408681450072054c0da8389027a019409480e682bf2d5c6d182591cd9039e0c4801b0362039a01cc01b073218340c48157042606c401c80e79b6e03040618da300362684b0d80e7066e0222060cb57077203020a9c01d028a13320a7cb57077232da0a6c10d0b3207e403241498036333a094c2c707bd048e11f8bda820f007407f936c81af049406b801b16f9035e0f1801d03ea07bc09280d70456050444382a1054e0ee40718b61015a080c02183ad0555038e3368337069e0afc8f980e9251e13fc4358dfb0e2620140d281170d763fe409184450291035e00e81ed25a21d4c7bd82bf066e09043ab81a3121207cc092813d019607d406b80ff1c1d035e00e81410a7e142c6f08ff905ca0b84335854b1e4503560928b2e815f006c0288507014e02bc34c869d0c6a30749958b90815f02bc02880a3018f069c00d80510a0e00a4063919103ce1dc452c817b06cd031e0d3801b0a0e2f9c5c694810ee250145e640a78652050422740a3803605040f680a30a660c2a051c1ed034e006c2838bdb19f25874613809f0ffa22044d9409f828217ec1bc408580a2141c07a80af013e033c04281a71a7a0da49c687710eaa1e6405191f719b5028e28391f7068a2f32042c01d0212141c0f78029010a26c204fc01d00a2141c07a81ef1a82027c05180291362029c0d18085810a4bb41dd855e810b26c400d8141042605b44dc845d010a1d5496b89ec814f0504123836913721dc410992ed2a91028e04f80f500a202bc0d38ecf0312069c6a0850706d21dd43528ecf003605042fd837906d206c43b88edb0f3247dc0bd409f81ea0144283808d03e63b544c681a706d21dc43cc91f70d9a2a82046c237270600a403f82a301ea04246cb407f80fe0462042c0cb00d101fe014938300de078416b875b0f3e04d405b922b0255019e00e80f5058e053c16d82dd05b20b240898189046a019c302815680cf03d40898db700fe006c1588979161a0612032c01d020203fc5d8401d8036007202bc4cd29bd007600e818301ba00a40e781c5014e05340a080650bb2035c0468a9f00ae027c06a8067010a37fc9c1839904810236481907b0216076404681f31bfe038c71b408d81ba073c083405780ca060c06e81cf00ae027404680a3018e05d40d88107ab7a4e0a063c0d700ca060c0e780a7029a0bcc0838bcb174a14d412280c6820f019406b818301ba073c04281c92705028e0ec80dd039e090c0f992a31bfe06cc5f2408d827a439202bc0d7014e05340e280650bb2060c06e81cf0282015c9998067010a084c6ff83ed17c902160e780a7029a2e9472585352546021202bc0d7014e05340e280650bb2060c06e813d03aa05cc094820b05d2019c02b8207020e2e92033c0a7029a07142ec820b039e47740f98bcb046e2e9429a8c672546021412540579c92019c02b8053146e06f40df406780ca060c06e80a300ce2e8c04692a3048504a69dc82f3053604a206bc0a7029a071401480650bb204f42d085930b32118400a80d502be2494a3081d9034208f206ac13d08c2005404f821904790196053814d028204f40e1854d00ca0f3c20f809f058e03540e0406583060374053814d174a14d403292a300ce033408481f51c6d019e0c181cf27050196053814d174a14d4293818301ba073c4818065204205bc9c1401d8306037401481cf014e) (ReplayFast.packedGroup 6 0xb60168097195100b667e886b026500ae0a0813d000604dc0a3816902a20044a4f80db0f8613bc255864d0ca2012433f83ab00e2027417e903b007d000e09e817f003e129400f802b0282000c002852f017600b410a8189032e4b64106800b145d00b60018005003e050401680cd005d00b609e802b0ca20c3400181b305da018c2978005003e0424040804d03f607d4021850d077200b2040c02b021216dc09e8651061a084411c4003810204f40158651061a120c00f85b700c6029422583ab20f2000c04881d9000e062c0f98239015307d40f68b6b1bc1029600f80da810300ac00f807d80c6050429f84830282112c1d5819f20f2000c04892d92d9a08240e39641005d018e11380618092007c252402b827a05fc008801f005500fe8e785f8805700141174011828202b42a140098012004403e802b008a007c2be860f021200bca7a878f239e45dc01f83b904224a04709403f821216dc0fa82388057004400485b7020600a401589b1134a04640a589ea80570044004807d0c2200a4081824103e6042400f85b71bfa07b405781fd007e0fbc7048e03005635d40308d93203e03aa030c0dd092a12ac040402b815207b4015842108be1e4c37a806300c20a8c2ff814303220292057c21b0e3e1c7439b8b1f29be4ba4074816916c1029612081ed230a1f343ae82d701432dc4037407d8022002400f807d020600a40f982411c1501f60048045003e16dc2be860f005e53d43c791cf22ee38842c5807c813f014451c40118c0e002402286b50c1e024c00881190a6626e419b809f020653d410f8a5102fa0abc0039382813f26e44d880290afa17644f581e726f652c4976806b834605b202ec17d15150046307800900d61a64008806f013e2f6c0be805d263a031c518409f803e15f4081878f22ee02845e640118c1e0024014801f0cd615f4008809f03ce0484081878f22ee02dc050c3ad077239da04fc60f00d603bc014801f0b6e15f482385170ea616142c5934b013e0484081878f22ee39dc1dc80b6813f11cc15f8597094a04d48f980b680d75984303801f1582593c8938351065208b40508015039a02ba008c0290c1e598430382370012011400f85b70c2201ac06e80e901ca027c00880a51582593c1a88329045a0054057d04102aa044a052cc112ade290204fc06b01ba00a4004801f03ce12ac074804527064844661406b805208dc30886130c1e01ac0ed81e703ba027c0508f9b00950286303822d0149027e19b886b03a606940d5821f0e7a53d44aa406b8c0e00a411b8009008a009400f85b70c22004416b87590eb61d5439c87170ee2086c0fe806b2ade0de452081a7022a0d9c07e833516aa0bf2035c2d70eaa1dc430880090b6e00a411b8011013e3044061806b04d5027e0be80090b6e00a416b87590e72086c0fe821d0c2208dc008857d0c1e03d404f81030f1e45dc05e409f85ae1d6c393809f184e2a2c1639159034e141c994409f85ae1d643e480090b6e4614057809f016100fe6fc858b1c09004671789092962145c15381a5007d00269b6802901be0f5c11380110012033c05080dd270603440748e711986096c0a581c916c103464f589db03ce049c79f40a18afa00a41eb8da727aa03441e780a103ca2fda068c02907ae15f46d380f50c1e383c1248241239e05e409d40cf97b62f04059c1271ce100269b6802901be0f5c113857d03e61aac4928b9b0012369c2669382802300a409e80df01660f5c2be90bf1d221adc7318011083d02ce113813501be0f5c08c8b5700fa0eb405b40b182fa290204ac4c316cd007628091c28003000400e407d8446007203cc221003901ce291801c80b70bd400e405985ca0072022c1450039009609f801c803f03fc00e401585c20072008c2d900390026079801c800b007400280ff00220024252810109020052008c01d0012001407f81010b42007c70c8025002238ea012c01d003e001407f800902020514014820f1c06404c00e8005021a043c00480ff008a0402008c1091f4e081c0f28bf30021007e002810f021a009400f403180a2284a012c01d000a03fc0868009020216647da8fc6802b00740048005021a051407f90b90a75002600e8009000a03fc00a90e11ce6043429781450b6e12ac3ef8031073246dc0128238806300740048005021a03fc25587df21c239cc29785b7019e351c11c8007004b08440fa83b9049d005600e8005021a002407f80bb0a5e0514645838903f2549404a819d079604149dc8031050a12aa004c01d000a043c08680090b6e03fc05d8c8b004a08e400f8389088e14bc00a805902fa00ea02cc01d0036043408780ff0b6e01647368b5725da28144d889f3119e1a644dc80d109fe3ef202cc01d021a043c07f89eb008f2d5c736401f84b632a41928cc2802b00140868009036a0e22004c015003e002200ac01d000a46dc087801503e637f45b5802928962dca00ac01500760074002810d028a03fc06981270a5e16640b381fb0892168402c8211097e011a02ccfb5120a0652026c7791b5a12bc4b540478a1a3db200fc01d000a05141cc401581760054004c0f5003a001407f80bb0c3605142978197034606240468e6700120f4c4d880b9134a0dd44dc9415130d005600e86050aa60d5c0028145027206cc1f6839929b1001603985350166)))) (q (q (ReplayFast.packedGroup 6 0x3e00c800f002206a45ed4011803600440048be6802300b400d857d0042003c5ed80a102c23a3c12880111cc100b61eb801b0afa00845f380090057075c0c08e8e80471764000402180020074001810313622d5c5e0401d97b6003e03b801d001e04242ae81f300de3a240008045003e090479a80210402268a010c001003e01bc0078e89021215740f982411e6a1a6400e86250b6e08fc2488f30801f000c03b8001008a008c307800917c200ac0108b8d001e0e64376400f800618345e08001008a01bcab991090732087c1fe839f001e28c2015c0031782000400f804500122f84100812700de1a642db855d139e2ed428286070042013c5c6402380ee1ad40008045003e029c0088023000a08040018bc1024e000400f80db0a161afc402879902fa2f3437680828047000c03b80a7171a2f040378699000216dc2ae85d917c219ac567942500d62ed2010c60f001253c45f0401d80062f0200cc01f0001003e23b87ba80034db4001801b000226c44f989db13d6281400789d307761414126400f800227ac5028029027a003c0fa80cb03d5003e00089b10036003c4f981190c1a139c11289b8801f00044d8800b001e141c07689eb0002002c4d8813d005205dc00a400f930e00060018001270605f4001802900024e0c0a080190d32003c074813501ba042401d8b6103c238bc60882c7065608941f685fb192a37f40c3850102625a5200cc003001e00040748148802301b45f3400f800601dc0078001027a00649c1806f00520cdc0658b8d00222f6a00cc003027a01dc0078335000203749c1806f066e2e3419583612096001402c89c6801f00745e680030282006c000813d02ee003c0108b1f17ce2f04037802927b219b4744877125321e64307800900322f845da83ed28990086001808d12f10076001800102fa4e0a00cc50500e9003e25e80668003000c007800100362f9c5e0806f00322e3406f8b57003a069c0be8a30803b1c54a404019814e003e000800f014200a2007c003001e042401480191dbe0b9c1208f38803300a40078001027a032c5ed400f800600040078b1f011a00463018224801f000400d8be700de2e3419b80030002006c5f38bcd0cda01bc58f8109024a4a646cb800927aa1f4c0fb8be08003000c0088001026a050405b8475098619b409e81770052003c07b807f03c20b5c24e8753064a049c097812127364f9407785452695003e0018029000204f40bb8135016e130c23a800f02420a3c07791f30a0e0334095400f800604d40f3812709390006014800302820064008813d02ee2d5c0128023021200ac000800f003a2cbc60c80d503c211d424e8127184e365c30484d70af500767fe80d7117d003e0018b57003a59540104001828204f40a38177044a0fb42fd800f0c06141412081f3000232a2015c003011a2872011c019027a05dc5ab81410046084c1948157258217ec007850519520f0c05940238006006409e817716ae0094008801b02fa03d4520886b066e007401181a3078601ca012c507034e00d2011c607012605f44ee961d00462a2a010cb15001d00765ab886b1ffa06ac3ad87550e2e1e7c3b881170156418c01e8c9b0542038a00cc0030022050409e8147097a030c0be8003005204f401d8b6103c20b5c71787590eb61d5460887390e2e1dc41638217022e0d940fe8734802f000c0468030802b0f0c03440118006006c667801b0282004423a84c3027a05dc0a38021002a084c61791f30a0e0e64549401580522df40fd81e105ae12743ac81270e7233e410e86090066026a008c01b19d1003e1ca86330c6a47d2005c0030171001e0618003844e007c255800b000e05040a881ad003e000c252800f235e0cac07891ef00b6297c00881e9039607cc719965e8023297c24f8002801f007c25284830ca20094003814102a2000c381800f013a0d4c106822905f9003e00f801b094a012400581410331002e003814102a2007c01284a50ca212c400f8007094a0124241864d095605a400180bb02b6003c005801900f5003e003816908ce007c25580bb02b6006c252848100920f8c328864d02820544001800f042a0c7c3588c6c801f000c0078284800f004400e80068023007c9a98003058e0094002830d0021001e00d801f000e0054032807d09490056003801f0956000c195800500f2435400a8141235e24f402d8017003e16dc07884a5047249f4062400780060b1c012802b0e06001c0028215023a06240c78964800f00ac00f81410cfe001c00d801f02820664030400780561c0c00b8003058e009400f85b7028202741a982fd041a080c08f87d70472001c054402b803e12aa00bc0030036007c02a801700a6021c048800f0216351c08e8113259e204a00ec01b003e022c047836f0475000e00d802d000606b40a0815102d204dc015920b0c9a194409e84ab0962119c024848107c6056406e81a3005e00fc01481e718560074656403f800606b40a081510056068c017802d00be00fc01481e719e900fe00480290096079ca128120805f2f845f3805f001201bca128b8c805b000c0d6814102a205a409b802b24161934328813d095612c4233804909020f8c0a380dd034600a40ac85b7005a510434d8122805b00b49028c270d3659744b8402d8d46140416b87590f9200b460180971801) (q (ReplayFast.packedGroup 5 0x7c004800d001e007406680f51b4603a4003401d828248444c3400d80060044007814301ea00344f5805101da196c0518084801b000c0a1805101da0032009cb57004900360d48001003e368c25f8b5713c5002601480030012023407b8009143a000c00681a9001200c4000801f0212003c07680f50026267476e401383be0254012400d80060024018800f0022286407680fb03da0212004c01b00122df400780090052006c0fd81e1000600042db801305ae51a43ac40098052050400e80090d6a1a642be800f001a008400081a90b6e007c01688b1066a0cdc01589b927360cac16381af2c6613fc0c389a480572d5c015402d801e077c0748d670059008600881ed021207cc1208dfc801b008400e8009001e0034017c0e9023100360018001003e04240d4857d001e00bc0ed81e101f22d5c0068e8f25724f54a32402f823200b60018001003e04240d48b57001a382c9ea911323d63832010c01102410076014800300420074608814107d900860018135001e0cdca3f8b60803b003c00b8021003a000cb4640218006472c007401d800604d4004866b1fee1a6401c88b1066a30445b0832b058e061c2808036802f000c64a40118006003c2ae8011026a007434c866b001200b401485bd03ce3fdc0198a85004241ac2cb82bd002e00bc64a40338006004409a801d0012003c335802903ce3fdc2de802d0afa05f4028809f14b604f4194805b0bfa35dc162402f8bfa002458d82c50a020a62016c029028200440168399000d00b60a08003002204d400e8009001e19ac0f38ff700420fb400b4021800616f409a814b165100760088003029100460a0800f0052004400d80e90042427401689a7003a0e644ea401d801e00a40f385bd0a0a0072016c14103ce16f42ff872d26f61f344dc875d07da0b4456b89d480430504007801101d200a42de8699004200b41f68acf13a500b601680090cd6003c00880e90052079c4dc83051fee1d649ab80f8805b05f4010c00f002203b40748986803b17f458d4011801e00a4008801b03ce2d2c01685bd03ce4ba42a3869f1dce005416b83a3075e1d4c3ad879f13e620143e8866b00121ae42c6801d004211d48c1401d8cb60b0c23c863c8023003c014802d0b7a079c97485470cb6006c008801d098600bc04b856b0d3e0e8c1d7848d05ae1d4c674866b01920082017c00f0b0600a2016c1e70741007600885bd03ce4ba42a3801d0ad60e8c1d7924305ae1d6c3cf87bd093611e46748021900a1f4400486b90b1a163c220804103fe12cc1de401d8f961f343cf875d22ad00462de8547024e56ea007c029001e000400e810f17c1) (ReplayFast.packedGroup 4 0x2c12081f302123cd45ab89ea80230004014801f001600340048505195200bc66d8021054612fc0848e42800b006c01180010052007c2db800b000a00340078009024e079c4cb8787100a0044351856f01d605f406d87cd08b607cc084850b0eba02d416882d713e618bc2498f191ff10046007800d0016000401485b7002a41ac074817d1d19002e0058023000a0004006800f005216dc004814b00220cc401580270042005a018c14100ad00be0a082308007000c355402d82820802015c141000612e2012c14107cd00860a08398803b000c664401180062d82006c003001a02fc004800f1516004c4f5400d804605040018001003e003c00280290a86116c06180010b6e049c52389970f0e02d44c34009801e04840048029001a0004001814103ce04d42db810d024e291c09583ed01de233c26681b6801b001c08840098006048409a800f025e00a401780e0800f004400381210006001c09a81a900120034563812f064a000400f8047023100360068011000e0482006c00d0006003c003813501da000400f81a901ea368c001816a801b000c000801f0352001c09a811b011203d45ab8da2800f001c006800900220172005c0031985001e0068009000e00740d480cd001612fc4c0401d800e0024066800303520302003c0030002))) (q (ReplayFast.packedGroup 2 0x60028001021e001c4f780050002043c2db800f000e044400e8b5700262a3c06680430212075a002c00d0036001434c817d01310016005800f000a002407489ea80130014008801b00160034004800f19f2005c8128014802f007c00b8ca8803f00942738c26802f105c192803115b900560008029003e) (q (ReplayFast.packedGroup 1 0x1c25e802d13de000425e802d003a130c6704003803200040028029005a003c003800903ce007470589ef00064afa004c001000a00b467a40058352) (ReplayFast.packedGroup 0 0x30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35915 : (runProg 6 (evenMask 217) (s35915,get4 s35915 0) p35915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h107 h110 h112 h117 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35915 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u27 27),(R Z4913 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1876,Z5536,Z1876,Z1876⟩,⟨(R u62 Z2792 62),(R (R Z6797 u4 4) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z298,Z4230,Z298,Z298⟩,⟨(R u7 Z1145 7),Z5031,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),Z5693,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6872 u4 4) u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z500,(R (R Z4502 u56 56) u120 120),Z500,Z500⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5166 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2356 62),(R (R Z5872 u56 56) u120 120),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3385,(R Z7297 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4742 u76 76) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1653,(R Z5327 u90 90),Z1653,Z1653⟩,⟨Z2620,(R (R (R Z6723 u4 4) u68 68) u98 98),Z2620,Z2620⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4019 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,(R Z4939 u90 90),Z1044,Z1044⟩,⟨Z1937,(R (R Z5563 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u117 Z2866 117),(R (R Z6814 u4 4) u68 68),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4275 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1187,(R (R Z5064 u84 84) u107 107),Z1187,Z1187⟩,⟨Z2162,Z5726,Z2162,Z2162⟩,⟨(R u62 Z3182 62),Z6925,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z620,Z4550,Z620,Z620⟩,⟨(R Z1497 u125 125),(R Z5206 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u112 Z2437 112),(R (R Z6010 u4 4) u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3451,Z7490,Z3451,Z3451⟩⟩,⟨⟨Z754,(R Z4774 u76 76),Z754,Z754⟩,⟨Z1718,(R Z5357 u90 90),Z1718,Z1718⟩,⟨Z2649,(R (R Z6743 u4 4) u68 68),Z2649,Z2649⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4082,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R Z4976 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R Z5608 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),(R (R Z6834 u4 4) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4371,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),(R Z5102 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2245,Z5767,Z2245,Z2245⟩,⟨Z3237,(R Z6999 u28 28),Z3237,Z3237⟩⟩,⟨⟨Z651,(R Z4614 u107 107),Z651,Z651⟩,⟨Z1581,(R (R Z5244 u56 56) u120 120),Z1581,Z1581⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6127,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3527,(R Z7633 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4829 u76 76) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1790,Z1790⟩,⟨Z2675,(R (R Z6760 u4 4) u68 68),Z2675,Z2675⟩,Z3774⟩⟩,⟨⟨⟨Z269,(R Z4172 u84 84),Z269,Z269⟩,⟨Z1116,Z5006,Z1116,Z1116⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z5654 u107 107),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6852 u4 4) u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z446,Z4414,Z446,Z446⟩,⟨(R u91 Z1373 91),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2295,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2295,Z2295⟩,⟨(R u126 (R u112 Z3306 112) 126),(R (R Z7129 u28 28) u98 98),(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩,⟨⟨Z683,Z4692,Z683,Z683⟩,⟨Z1606,(R (R Z5274 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2573,(R Z6562 u28 28),Z2573,Z2573⟩,⟨Z3591,(R Z7761 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z875,(R (R Z4870 u76 76) u107 107),Z875,Z875⟩,⟨Z1829,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1829,Z1829⟩,⟨(R u117 Z2746 117),(R (R Z6779 u4 4) u68 68),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z958 91),(R Z4920 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1902,Z5541,Z1902,Z1902⟩,⟨(R u126 Z2815 126),(R (R Z6801 u4 4) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4242 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),Z5042,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2131 u107 107),(R (R Z5699 u56 56) u120 120),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3107,(R (R Z6877 u4 4) u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u91 Z531 91),Z4510,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1464,(R Z5182 u84 84),Z1464,Z1464⟩,⟨(R u62 Z2368 62),(R (R Z5970 u4 4) u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3422,Z7318,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z723 7),(R Z4749 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1657,(R Z5332 u90 90),Z1657,Z1657⟩,⟨Z2630,(R (R Z6727 u4 4) u68 68),Z2630,Z2630⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4046 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,(R (R Z4943 u90 90) u107 107),Z1054,Z1054⟩,⟨Z1954,Z5575,Z1954,Z1954⟩,⟨(R u57 Z2938 57),(R (R Z6818 u4 4) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4283 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u56 56),(R Z5071 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2187 u98 98) u110 110),(R (R Z5740 u56 56) u120 120),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u126 Z3201 126),Z6931,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z628,Z4559,Z628,Z628⟩,⟨(R u126 Z1535 126),Z5225,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u112 Z2486 112),(R (R Z6026 u4 4) u68 68),(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3458,Z7506,Z3458,Z3458⟩⟩,⟨⟨Z772,(R (R Z4788 u76 76) u90 90),Z772,Z772⟩,⟨Z1725,(R Z5362 u90 90),Z1725,Z1725⟩,⟨Z2657,(R (R Z6747 u4 4) u68 68),Z2657,Z2657⟩,Z3725⟩⟩,⟨⟨⟨Z194,Z4099,Z194,Z194⟩,⟨(R Z1097 u30 30),Z4985,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2010 71),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2956 121),(R (R (R Z6839 u4 4) u28 28) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4379,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5109 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2252,(R (R Z5780 u56 56) u120 120),Z2252,Z2252⟩,⟨Z3256,Z7025,Z3256,Z3256⟩⟩,⟨⟨Z657,Z4627,Z657,Z657⟩,⟨(R u91 Z1585 91),(R Z5249 u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2530 u53 53),Z6150,(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3533,(R Z7693 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4840 u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1813 u107 107),(R (R Z5384 u90 90) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2682,(R (R Z6765 u4 4) u68 68),Z2682,Z2682⟩,Z3780⟩⟩,⟨⟨⟨Z286,(R Z4182 u84 84),Z286,Z286⟩,⟨Z1123,Z5011,Z1123,Z1123⟩,⟨(R u112 Z2067 112),(R (R Z5660 u56 56) u120 120),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z3021 57),(R (R (R Z6857 u4 4) u68 68) u98 98),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z456,Z4431,Z456,Z456⟩,⟨(R u91 Z1378 91),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2319,(R (R (R Z5815 u56 56) u107 107) u120 120),Z2319,Z2319⟩,⟨Z3327,(R Z7135 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z690,(R (R Z4721 u56 56) u120 120),Z690,Z690⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5283 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2582,Z6694,Z2582,Z2582⟩,⟨Z3608,(R Z7801 u98 98),Z3608,Z3608⟩⟩,⟨⟨Z882,(R (R (R Z4880 u56 56) u76 76) u120 120),Z882,Z882⟩,⟨Z1839,(R Z5417 u90 90),Z1839,Z1839⟩,⟨(R u117 Z2757 117),(R (R Z6784 u4 4) u68 68),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3974 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z974,Z4926,Z974,Z974⟩,⟨(R u117 Z1911 117),(R (R Z5548 u56 56) u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2842,(R (R Z6806 u4 4) u68 68),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z324 71),(R Z4258 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R (R Z5054 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2147,Z5709,Z2147,Z2147⟩,⟨Z3118,(R (R Z6881 u4 4) u68 68),Z3118,Z3118⟩⟩,⟨⟨Z553,(R Z4520 u107 107),Z553,Z553⟩,⟨(R Z1472 u30 30),(R Z5192 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2420,(R (R Z5986 u4 4) u68 68),Z2420,Z2420⟩,⟨Z3430,(R Z7359 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4757 u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R Z5339 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,(R (R Z6733 u4 4) u68 68),Z2640,Z2640⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4057 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u117 Z1064 117),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1974 u110 110),Z5586,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2942 57),(R (R Z6822 u4 4) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4301 u56 56) u90 90) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),(R (R Z5077 u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2198,(R (R Z5751 u56 56) u120 120),Z2198,Z2198⟩,⟨(R u126 Z3208 126),Z6957,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z635,Z4584,Z635,Z635⟩,⟨(R u126 Z1546 126),Z5233,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u112 Z2490 112),Z6058,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3500,(R Z7514 u98 98),Z3500,Z3500⟩⟩,⟨⟨Z787,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z787,Z787⟩,⟨Z1735,(R Z5367 u90 90),Z1735,Z1735⟩,⟨Z2661,(R (R Z6751 u4 4) u68 68),Z2661,Z2661⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4124 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z4992,Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z5630,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),(R (R (R Z6843 u4 4) u28 28) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4387 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5117 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2262,Z5788,Z2262,Z2262⟩,⟨(R Z3260 u125 125),(R Z7072 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z673 u30 30),Z4647,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u91 Z1590 91),Z5258,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2542 121),Z6286,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,Z7715,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z851 65),(R Z4853 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1817 u107 107),(R (R Z5389 u90 90) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2700,(R (R (R Z6769 u4 4) u28 28) u68 68),Z2700,Z2700⟩,Z3786⟩⟩,⟨⟨⟨Z290,Z4199,Z290,Z290⟩,⟨Z1127,(R (R Z5018 u56 56) u120 120),Z1127,Z1127⟩,⟨(R Z2079 u120 120),Z5666,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3045 121),(R (R (R Z6861 u4 4) u68 68) u98 98),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z484,(R (R Z4458 u56 56) u120 120),Z484,Z484⟩,⟨(R u91 Z1386 91),(R Z5151 u84 84),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2334,(R (R Z5835 u56 56) u120 120),Z2334,Z2334⟩,⟨Z3341,(R Z7178 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4726 u56 56) u120 120),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1640,Z5291,Z1640,Z1640⟩,⟨Z2590,(R (R Z6715 u4 4) u68 68),Z2590,Z2590⟩,⟨Z3615,(R Z7817 u98 98),Z3615,Z3615⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4901 u56 56) u76 76) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1852,Z5519,Z1852,Z1852⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z6788 u4 4) u68 68),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4002 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z992 u28 28),Z4931,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1925,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1925,Z1925⟩,⟨(R u117 Z2862 117),(R (R (R Z6810 u4 4) u68 68) u98 98),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4266 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5059 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2157,Z5716,Z2157,Z2157⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6920,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R Z4542 u56 56) u120 120),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1485,(R Z5198 u90 90),Z1485,Z1485⟩,⟨(R u112 Z2429 112),(R (R Z6001 u4 4) u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3439,Z7407,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4768 u76 76) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2645,(R (R (R Z6738 u4 4) u28 28) u68 68),Z2645,Z2645⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z4071,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1077,Z4969,Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z5598,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),(R (R Z6830 u4 4) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4306 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5082 u84 84) u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2213,(R Z5759 u107 107),Z2213,Z2213⟩,⟨(R Z3232 u64 64),Z6990,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z646,(R Z4598 u107 107),Z646,Z646⟩,⟨Z1562,Z5237,Z1562,Z1562⟩,⟨(R u112 Z2500 112),Z6106,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3512,Z7520,Z3512,Z3512⟩⟩,⟨⟨(R u112 Z799 112),(R (R (R Z4823 u56 56) u76 76) u120 120),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1773,(R Z5372 u90 90),Z1773,Z1773⟩,⟨Z2668,(R (R (R Z6756 u4 4) u68 68) u98 98),Z2668,Z2668⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4140 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1112,Z5000,Z1112,Z1112⟩,⟨(R u71 Z2023 71),(R (R Z5650 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R (R Z6847 u4 4) u28 28) u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4400,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1368 91),(R Z5125 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u112 Z2280 112),(R Z5795 u107 107),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u126 (R u112 Z3293 112) 126),Z7093,(R u126 (R u112 Z3293 112) 126),(R u126 (R u112 Z3293 112) 126)⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4684 u56 56) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1595,Z5266,Z1595,Z1595⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6362 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3568,(R (R Z7743 u28 28) u98 98),Z3568,Z3568⟩⟩,⟨⟨Z859,(R Z4862 u76 76),Z859,Z859⟩,⟨Z1821,(R Z5396 u90 90),Z1821,Z1821⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6774 u4 4) u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3830⟩⟩,⟨⟨⟨Z294,Z4215,Z294,Z294⟩,⟨(R u7 Z1137 7),(R Z5023 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2093 57),(R Z5674 u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R (R Z6866 u4 4) u68 68),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R Z491 u90 90),Z4474,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1391 91),(R (R Z5159 u84 84) u107 107),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5861 u56 56) u120 120),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3378,Z7245,Z3378,Z3378⟩⟩,⟨⟨Z705,(R Z4734 u76 76),Z705,Z705⟩,⟨Z1649,(R (R Z5304 u56 56) u120 120),Z1649,Z1649⟩,⟨(R Z2611 u98 98),(R (R Z6719 u4 4) u68 68),(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3635⟩,⟨⟨(R Z915 u90 90),(R Z4907 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1868 u68 68) u98 98),(R (R Z5529 u56 56) u120 120),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6793 u4 4) u68 68),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R Z4915 u84 84),Z940,Z940⟩,⟨Z1893,Z5537,Z1893,Z1893⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R (R Z6798 u4 4) u68 68) u98 98),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z312 7),Z4232,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1146 7),(R (R Z5033 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),(R (R Z5695 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6874 u4 4) u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4503 u56 56) u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1447,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1447,Z1447⟩,⟨(R u62 Z2358 62),(R (R Z5954 u4 4) u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3386,Z7308,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R Z4745 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1654,(R Z5329 u90 90),Z1654,Z1654⟩,⟨Z2623,(R (R Z6724 u4 4) u68 68),Z2623,Z2623⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4038 u56 56) u76 76) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1046 u53 53),(R Z4940 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1948,Z5564,Z1948,Z1948⟩,⟨Z2868,(R (R Z6815 u4 4) u68 68),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4278 u90 90) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1193,(R Z5065 u84 84),Z1193,Z1193⟩,⟨Z2166,(R (R Z5729 u56 56) u120 120),Z2166,Z2166⟩,⟨(R u62 Z3191 62),Z6926,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z621,Z4551,Z621,Z621⟩,⟨(R Z1498 u125 125),(R Z5207 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2443,(R (R Z6014 u4 4) u68 68),Z2443,Z2443⟩,⟨Z3452,Z7492,Z3452,Z3452⟩⟩,⟨⟨Z758,(R (R Z4775 u76 76) u107 107),Z758,Z758⟩,⟨Z1720,(R Z5358 u90 90),Z1720,Z1720⟩,⟨Z2652,(R (R Z6744 u4 4) u68 68),Z2652,Z2652⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4083,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1089,Z4978,Z1089,Z1089⟩,⟨(R u7 Z1996 7),(R (R Z5614 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),(R (R Z6835 u4 4) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4374,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),(R Z5104 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2246,(R (R Z5776 u56 56) u120 120),Z2246,Z2246⟩,⟨Z3242,(R Z7010 u98 98),Z3242,Z3242⟩⟩,⟨⟨Z652,(R Z4618 u107 107),Z652,Z652⟩,⟨Z1582,Z5245,Z1582,Z1582⟩,⟨(R u112 (R Z2506 u110 110) 112),(R Z6130 u28 28),(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3528,Z7641,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,(R Z5380 u90 90),Z1791,Z1791⟩,⟨Z2676,(R (R Z6761 u4 4) u68 68),Z2676,Z2676⟩,Z3775⟩⟩,⟨⟨⟨Z270,(R (R (R Z4178 u56 56) u84 84) u120 120),Z270,Z270⟩,⟨Z1118,Z5007,Z1118,Z1118⟩,⟨Z2057,Z5655,Z2057,Z2057⟩,⟨Z3018,(R (R Z6854 u4 4) u68 68),Z3018,Z3018⟩⟩,⟨⟨Z450,Z4420,Z450,Z450⟩,⟨(R u91 Z1374 91),(R Z5138 u84 84),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2310,(R Z5809 u107 107),Z2310,Z2310⟩,⟨Z3319,(R Z7130 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z684,(R (R Z4699 u56 56) u120 120),Z684,Z684⟩,⟨Z1614,Z5275,Z1614,Z1614⟩,⟨Z2576,(R Z6563 u28 28),Z2576,Z2576⟩,⟨Z3593,(R Z7764 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z877,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),Z877,Z877⟩,⟨Z1830,(R Z5411 u90 90),Z1830,Z1830⟩,⟨(R u117 Z2748 117),(R (R Z6780 u4 4) u68 68),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z961 91),(R Z4921 u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1903 117),(R Z5542 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 Z2816 126),(R (R Z6802 u4 4) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4243 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R (R Z5044 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R (R Z5705 u56 56) u120 120),Z2136,Z2136⟩,⟨Z3115,(R (R Z6878 u4 4) u68 68),Z3115,Z3115⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4515,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1469 u30 30),(R (R (R Z5184 u56 56) u84 84) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2401,(R (R Z5974 u4 4) u68 68),Z2401,Z2401⟩,⟨Z3424,Z7337,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z725 7),(R Z4750 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1658,(R Z5334 u90 90),Z1658,Z1658⟩,⟨Z2632,(R (R Z6729 u4 4) u68 68),Z2632,Z2632⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4047 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1056 117),(R Z4944 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1966,Z5576,Z1966,Z1966⟩,⟨(R u57 Z2939 57),(R (R (R Z6819 u4 4) u28 28) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4291 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1206 u56 56),(R Z5072 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2188 u98 98) u110 110),Z5741,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R u126 Z3203 126),(R Z6936 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z629,Z4567,Z629,Z629⟩,⟨(R u126 Z1536 126),Z5227,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u112 Z2487 112),Z6046,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3469,Z7510,Z3469,Z3469⟩⟩,⟨⟨Z775,(R (R Z4789 u76 76) u90 90),Z775,Z775⟩,⟨Z1726,(R Z5363 u90 90),Z1726,Z1726⟩,⟨Z2658,(R (R Z6748 u4 4) u68 68),Z2658,Z2658⟩,Z3726⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4111 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z4988 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2012 71),(R Z5623 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),(R (R (R (R Z6840 u4 4) u28 28) u68 68) u98 98),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4382,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2256,Z5782,Z2256,Z2256⟩,⟨Z3257,(R Z7043 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z663,(R (R Z4639 u56 56) u120 120),Z663,Z663⟩,⟨(R u91 Z1586 91),Z5250,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2535 121),Z6158,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3534,(R Z7695 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z845 65),(R Z4843 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,(R (R Z5385 u90 90) u107 107),Z1814,Z1814⟩,⟨Z2686,(R (R Z6766 u4 4) u68 68),Z2686,Z2686⟩,Z3782⟩⟩,⟨⟨⟨Z287,(R Z4184 u84 84),Z287,Z287⟩,⟨Z1124,(R Z5012 u107 107),Z1124,Z1124⟩,⟨Z2069,Z5661,Z2069,Z2069⟩,⟨(R u57 Z3029 57),(R (R (R Z6858 u4 4) u68 68) u98 98),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z457,Z4440,Z457,Z457⟩,⟨(R u91 Z1381 91),(R Z5146 u84 84),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2320,(R Z5816 u107 107),Z2320,Z2320⟩,⟨Z3328,(R Z7148 u98 98),Z3328,Z3328⟩⟩,⟨⟨Z692,(R (R Z4722 u56 56) u120 120),Z692,Z692⟩,⟨Z1635,(R Z5284 u107 107),Z1635,Z1635⟩,⟨Z2584,Z6702,Z2584,Z2584⟩,⟨Z3610,(R Z7806 u98 98),Z3610,Z3610⟩⟩,⟨⟨Z884,(R (R (R Z4891 u56 56) u76 76) u120 120),Z884,Z884⟩,⟨(R Z1844 u4 4),Z5510,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u117 Z2758 117),(R (R (R Z6785 u4 4) u68 68) u98 98),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3976 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z977,Z4927,Z977,Z977⟩,⟨(R u117 Z1914 117),Z5549,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2843,(R (R Z6807 u4 4) u68 68),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z325 71),(R Z4259 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R Z5055 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2149,Z5711,Z2149,Z2149⟩,⟨Z3119,(R (R Z6883 u4 4) u68 68),Z3119,Z3119⟩⟩,⟨⟨Z559,Z4523,Z559,Z559⟩,⟨Z1475,(R Z5194 u90 90),Z1475,Z1475⟩,⟨(R Z2423 u48 48),(R (R (R Z5990 u4 4) u28 28) u68 68),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3433,(R Z7360 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4758 u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R Z5341 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2642,(R (R Z6734 u4 4) u68 68),Z2642,Z2642⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4058 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1067 117),(R Z4950 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1975 u98 98) u110 110),Z5588,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u57 Z2943 57),(R (R Z6825 u4 4) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5078 u84 84) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2207,Z5752,Z2207,Z2207⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z6972 u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z638,Z4586,Z638,Z638⟩,⟨(R Z1547 u90 90),Z5234,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u112 Z2497 112),Z6059,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3501,Z7515,Z3501,Z3501⟩⟩,⟨⟨(R u112 Z788 112),(R (R Z4797 u76 76) u90 90),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1765,(R Z5368 u90 90),Z1765,Z1765⟩,⟨Z2663,(R (R Z6753 u4 4) u68 68),Z2663,Z2663⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4127 u84 84) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1107,(R Z4993 u107 107),Z1107,Z1107⟩,⟨(R u71 Z2019 71),Z5638,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R (R Z6844 u4 4) u28 28) u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4390,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5119 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2263 u48 48),(R Z5790 u107 107),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R Z3261 u125 125),(R Z7074 u98 98),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z675 u30 30),Z4676,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u91 Z1591 91),(R Z5259 u107 107),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6354,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3563,Z7727,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,(R Z5391 u90 90),Z1818,Z1818⟩,⟨Z2706,(R (R (R Z6771 u4 4) u68 68) u98 98),Z2706,Z2706⟩,Z3789⟩⟩,⟨⟨⟨Z291,Z4200,Z291,Z291⟩,⟨Z1128,Z5019,Z1128,Z1128⟩,⟨Z2083,Z5667,Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R (R Z6863 u4 4) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4459 u56 56) u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1388 91),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2336,(R (R Z5836 u56 56) u120 120),Z2336,Z2336⟩,⟨Z3372,Z7204,Z3372,Z3372⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4727 u56 56) u120 120),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1643,(R (R Z5300 u56 56) u120 120),Z1643,Z1643⟩,⟨Z2599,(R (R Z6716 u4 4) u68 68),Z2599,Z2599⟩,⟨Z3616,Z7827,Z3616,Z3616⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4902 u56 56) u76 76) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1861,Z5522,Z1861,Z1861⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z6789 u4 4) u68 68),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4007 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z994 u4 4) u28 28),Z4932,(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z1928,(R Z5557 u107 107),Z1928,Z1928⟩,⟨(R u117 Z2863 117),(R (R Z6811 u4 4) u68 68),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4270 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z5060 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2159,(R (R (R Z5722 u56 56) u107 107) u120 120),Z2159,Z2159⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6922 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z599,(R (R Z4543 u56 56) u120 120),Z599,Z599⟩,⟨Z1487,(R (R Z5199 u90 90) u107 107),Z1487,Z1487⟩,⟨(R u112 Z2430 112),(R (R Z6002 u4 4) u68 68),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3443,Z7437,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z748 71),(R Z4771 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R Z5352 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2646,(R (R Z6739 u4 4) u68 68),Z2646,Z2646⟩,Z3710⟩⟩,⟨⟨⟨Z88,Z4078,Z88,Z88⟩,⟨Z1079,(R Z4970 u107 107),Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z5602,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),(R (R (R Z6831 u4 4) u68 68) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4310 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2215,Z5762,Z2215,Z2215⟩,⟨(R Z3233 u64 64),(R (R Z6993 u28 28) u98 98),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z647,(R Z4600 u107 107),Z647,Z647⟩,⟨Z1563,(R Z5238 u107 107),Z1563,Z1563⟩,⟨(R u112 (R Z2501 u110 110) 112),Z6110,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3517,(R (R Z7523 u28 28) u98 98),Z3517,Z3517⟩⟩,⟨⟨(R u112 Z800 112),(R Z4826 u76 76),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1779,(R (R Z5373 u90 90) u107 107),Z1779,Z1779⟩,⟨Z2669,(R (R Z6757 u4 4) u68 68),Z2669,Z2669⟩,Z3756⟩⟩,⟨⟨⟨Z247,(R Z4151 u84 84),Z247,Z247⟩,⟨Z1113,Z5002,Z1113,Z1113⟩,⟨Z2030,(R (R Z5651 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R (R Z6848 u4 4) u68 68) u98 98),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4404,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1369 91),(R Z5127 u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2282,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2282,Z2282⟩,⟨(R u126 Z3294 126),Z7119,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z679,Z4688,Z679,Z679⟩,⟨(R u91 Z1597 91),Z5267,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6379,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3569,(R (R Z7746 u28 28) u98 98),Z3569,Z3569⟩⟩,⟨⟨Z864,(R (R (R Z4865 u56 56) u76 76) u120 120),Z864,Z864⟩,⟨Z1823,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1823,Z1823⟩,⟨(R Z2716 u84 84),(R (R Z6775 u4 4) u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3833⟩⟩,⟨⟨⟨Z295,(R Z4218 u107 107),Z295,Z295⟩,⟨(R u7 Z1139 7),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R Z6867 u4 4) u68 68),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4475,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u91 Z1392 91),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5866 u56 56) u120 120),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3380,(R (R Z7249 u28 28) u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z707 7),(R Z4738 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1650,(R (R Z5310 u56 56) u120 120),Z1650,Z1650⟩,⟨(R Z2612 u98 98),(R (R Z6720 u4 4) u68 68),(R Z2612 u98 98),(R Z2612 u98 98)⟩,Z3642⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4908 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1870 u68 68) u98 98),Z5530,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2772,(R (R Z6794 u4 4) u68 68),Z2772,Z2772⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z943 u27 27),(R (R (R Z4918 u56 56) u84 84) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1894 u53 53),(R (R Z5539 u56 56) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z6799 u4 4) u68 68),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4236,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),Z5034,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z5696,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z6875 u4 4) u68 68),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z515,(R (R Z4504 u56 56) u120 120),Z515,Z515⟩,⟨Z1459,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1459,Z1459⟩,⟨(R u62 Z2365 62),(R (R Z5958 u4 4) u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3388,Z7309,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),(R Z4746 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1655,(R Z5330 u90 90),Z1655,Z1655⟩,⟨Z2626,(R (R Z6725 u4 4) u68 68),Z2626,Z2626⟩,Z3651⟩⟩,⟨⟨⟨Z35,(R (R (R Z4039 u56 56) u76 76) u120 120),Z35,Z35⟩,⟨Z1051,(R Z4941 u90 90),Z1051,Z1051⟩,⟨Z1949,Z5565,Z1949,Z1949⟩,⟨Z2869,(R (R Z6816 u4 4) u68 68),Z2869,Z2869⟩⟩,⟨⟨Z334,(R (R Z4279 u90 90) u107 107),Z334,Z334⟩,⟨Z1196,(R Z5067 u84 84),Z1196,Z1196⟩,⟨(R (R Z2183 u98 98) u110 110),Z5730,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6929,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z625,(R Z4554 u107 107),Z625,Z625⟩,⟨(R Z1499 u125 125),Z5223,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2453 u107 107),(R (R Z6018 u4 4) u68 68),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3454,Z7501,Z3454,Z3454⟩⟩,⟨⟨Z764,(R (R (R Z4781 u56 56) u76 76) u120 120),Z764,Z764⟩,⟨Z1723,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1723,Z1723⟩,⟨Z2655,(R (R Z6745 u4 4) u68 68),Z2655,Z2655⟩,Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4091,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1092,Z4980,Z1092,Z1092⟩,⟨(R u7 Z1997 7),(R Z5617 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),(R (R Z6837 u4 4) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4376,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),(R Z5105 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2250,Z5777,Z2250,Z2250⟩,⟨Z3245,Z7022,Z3245,Z3245⟩⟩,⟨⟨Z653,(R Z4619 u107 107),Z653,Z653⟩,⟨Z1583,Z5247,Z1583,Z1583⟩,⟨Z2507,Z6134,Z2507,Z2507⟩,⟨Z3530,(R Z7665 u98 98),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z823 1),(R Z4838 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1794,(R Z5381 u90 90),Z1794,Z1794⟩,⟨Z2680,(R (R Z6762 u4 4) u68 68),Z2680,Z2680⟩,Z3776⟩⟩,⟨⟨⟨Z284,(R (R (R Z4179 u56 56) u84 84) u120 120),Z284,Z284⟩,⟨Z1119,(R (R Z5009 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u112 Z2058 112),Z5657,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z3019 57),(R (R Z6855 u4 4) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z452,Z4422,Z452,Z452⟩,⟨(R u91 Z1375 91),(R Z5140 u84 84),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2316,(R Z5810 u107 107),Z2316,Z2316⟩,⟨Z3323,(R Z7132 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z686,Z4704,Z686,Z686⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5279 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2579,(R Z6622 u98 98),Z2579,Z2579⟩,⟨Z3595,(R Z7766 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z878,(R (R Z4875 u76 76) u107 107),Z878,Z878⟩,⟨Z1832,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1832,Z1832⟩,⟨(R u117 Z2749 117),(R (R Z6782 u4 4) u68 68),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3895 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),Z4923,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1905 117),Z5543,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 Z2818 126),(R (R Z6803 u4 4) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4251,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z5046,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2138,(R (R Z5706 u56 56) u120 120),Z2138,Z2138⟩,⟨Z3116,(R (R Z6879 u4 4) u68 68),Z3116,Z3116⟩⟩,⟨⟨Z547,(R Z4518 u107 107),Z547,Z547⟩,⟨(R Z1470 u30 30),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2413,(R (R Z5978 u4 4) u68 68),Z2413,Z2413⟩,⟨Z3425,(R Z7343 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4751 u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,(R (R Z6731 u4 4) u68 68),Z2634,Z2634⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4054,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u117 Z1058 117),(R Z4946 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1971 u98 98) u110 110),(R (R Z5584 u56 56) u120 120),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u57 Z2940 57),(R (R Z6820 u4 4) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4292 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1210,(R (R Z5074 u84 84) u90 90),Z1210,Z1210⟩,⟨Z2194,Z5742,Z2194,Z2194⟩,⟨(R u126 Z3204 126),(R Z6949 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z631,(R (R Z4579 u56 56) u120 120),Z631,Z631⟩,⟨(R u126 Z1541 126),Z5229,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u112 Z2488 112),Z6054,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3470,(R Z7512 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z780 u48 48),(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1729,(R (R Z5364 u90 90) u107 107),Z1729,Z1729⟩,⟨Z2659,(R (R Z6749 u4 4) u68 68),Z2659,Z2659⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4114,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1101 u30 30),Z4989,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2013 71),Z5626,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),(R (R (R Z6841 u4 4) u28 28) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4383,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R Z5113 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2257,(R (R Z5786 u56 56) u120 120),Z2257,Z2257⟩,⟨(R Z3258 u125 125),(R Z7058 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z665,(R (R Z4640 u56 56) u120 120),Z665,Z665⟩,⟨Z1588,(R (R Z5255 u56 56) u120 120),Z1588,Z1588⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6162,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3545,Z7698,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4846 u56 56) u76 76) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1815 u107 107),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2694,(R (R Z6767 u4 4) u68 68),Z2694,Z2694⟩,Z3783⟩⟩,⟨⟨⟨Z288,(R Z4188 u84 84),Z288,Z288⟩,⟨Z1125,Z5013,Z1125,Z1125⟩,⟨(R u112 Z2071 112),(R Z5663 u107 107),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z3030 57),(R (R (R Z6859 u4 4) u68 68) u98 98),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z459,Z4448,Z459,Z459⟩,⟨(R u91 Z1384 91),(R Z5147 u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2321,(R (R Z5825 u56 56) u120 120),Z2321,Z2321⟩,⟨Z3333,Z7163,Z3333,Z3333⟩⟩,⟨⟨Z695,(R (R Z4723 u56 56) u120 120),Z695,Z695⟩,⟨Z1637,Z5286,Z1637,Z1637⟩,⟨Z2585,(R (R Z6713 u4 4) u68 68),Z2585,Z2585⟩,⟨Z3613,(R Z7812 u98 98),Z3613,Z3613⟩⟩,⟨⟨Z897,(R Z4893 u76 76),Z897,Z897⟩,⟨Z1849,Z5515,Z1849,Z1849⟩,⟨(R u117 Z2761 117),(R (R Z6786 u4 4) u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3986 u76 76) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z983,(R Z4928 u107 107),Z983,Z983⟩,⟨Z1919,Z5550,Z1919,Z1919⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R (R Z6808 u4 4) u28 28) u68 68),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4263 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),Z5056,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,(R (R Z5714 u56 56) u120 120),Z2151,Z2151⟩,⟨Z3120,(R Z6891 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R (R Z567 u4 4) u28 28),Z4531,(R (R Z567 u4 4) u28 28),(R (R Z567 u4 4) u28 28)⟩,⟨Z1476,(R Z5195 u90 90),Z1476,Z1476⟩,⟨(R Z2426 u48 48),(R (R Z5994 u4 4) u68 68),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3434,(R Z7375 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4762 u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R (R Z5343 u90 90) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2643,(R (R Z6735 u4 4) u68 68),Z2643,Z2643⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4059 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1070,(R Z4951 u90 90),Z1070,Z1070⟩,⟨(R (R Z1976 u98 98) u110 110),(R Z5589 u107 107),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u57 Z2944 57),(R (R Z6827 u4 4) u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2210,(R Z5755 u107 107),Z2210,Z2210⟩,⟨Z3211,Z6980,Z3211,Z3211⟩⟩,⟨⟨Z641,Z4587,Z641,Z641⟩,⟨Z1553,Z5235,Z1553,Z1553⟩,⟨(R u112 Z2498 112),Z6079,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3505,Z7518,Z3505,Z3505⟩⟩,⟨⟨(R u112 Z794 112),(R (R Z4798 u76 76) u90 90),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1767,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1767,Z1767⟩,⟨Z2665,(R (R (R Z6754 u4 4) u28 28) u68 68),Z2665,Z2665⟩,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4128 u84 84) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,Z4994,Z1108,Z1108⟩,⟨(R u71 Z2021 71),(R (R Z5640 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z6845 u4 4) u28 28) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4391,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1312 u28 28),(R Z5121 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2264 u48 48),(R (R (R Z5793 u56 56) u107 107) u120 120),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3263 u125 125),Z7084,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4681 u56 56) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u91 Z1592 91),Z5260,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2547 121),Z6358,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3564,(R Z7739 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z854 65),(R Z4858 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1819,Z1819⟩,⟨(R Z2713 u120 120),(R (R Z6772 u4 4) u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3823⟩⟩,⟨⟨⟨Z292,Z4204,Z292,Z292⟩,⟨(R u7 Z1132 7),Z5020,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),(R (R Z5669 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z6864 u4 4) u68 68),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4464,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u91 Z1389 91),(R Z5155 u84 84),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2339,(R (R Z5854 u56 56) u120 120),Z2339,Z2339⟩,⟨Z3373,Z7241,Z3373,Z3373⟩⟩,⟨⟨(R Z703 u110 110),Z4732,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1644,Z5301,Z1644,Z1644⟩,⟨(R Z2607 u98 98),(R (R Z6717 u4 4) u68 68),(R Z2607 u98 98),(R Z2607 u98 98)⟩,Z3619⟩,⟨⟨(R Z913 u84 84),(R Z4904 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z5523 u107 107),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z6790 u4 4) u68 68),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4010 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R Z4934 u56 56) u120 120),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1931,(R Z5558 u107 107),Z1931,Z1931⟩,⟨(R u117 Z2864 117),(R (R Z6812 u4 4) u68 68),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4271 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1177,(R Z5062 u84 84),Z1177,Z1177⟩,⟨Z2160,(R Z5723 u107 107),Z2160,Z2160⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6923,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z603,Z4546,Z603,Z603⟩,⟨(R Z1495 u125 125),(R Z5200 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u112 Z2431 112),(R (R Z6003 u4 4) u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3445,(R (R Z7445 u28 28) u98 98),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z749 71),(R Z4772 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1706 u98 98),(R Z5353 u90 90),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2647,(R (R (R Z6740 u4 4) u68 68) u98 98),Z2647,Z2647⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4079,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1080,Z4971,Z1080,Z1080⟩,⟨(R u7 Z1987 7),Z5603,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2948 57),(R (R Z6832 u4 4) u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4311 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,(R (R Z5086 u84 84) u90 90),Z1235,Z1235⟩,⟨Z2242,(R (R Z5765 u56 56) u120 120),Z2242,Z2242⟩,⟨(R Z3234 u64 64),(R Z6995 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z649,(R (R (R Z4610 u56 56) u107 107) u120 120),Z649,Z649⟩,⟨(R Z1579 u27 27),Z5239,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6111,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3519,(R Z7529 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u112 Z804 112),(R Z4827 u76 76),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1787,(R Z5374 u90 90),Z1787,Z1787⟩,⟨Z2670,(R (R Z6758 u4 4) u68 68),Z2670,Z2670⟩,Z3757⟩⟩,⟨⟨⟨Z267,(R Z4159 u84 84),Z267,Z267⟩,⟨Z1114,(R Z5003 u107 107),Z1114,Z1114⟩,⟨(R Z2052 u48 48),Z5652,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6849 u4 4) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,(R (R Z4411 u56 56) u120 120),Z440,Z440⟩,⟨(R u91 Z1370 91),(R Z5128 u84 84),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u112 Z2285 112),(R Z5805 u107 107),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u126 (R u112 Z3302 112) 126),Z7124,(R u126 (R u112 Z3302 112) 126),(R u126 (R u112 Z3302 112) 126)⟩⟩,⟨⟨Z680,Z4689,Z680,Z680⟩,⟨(R u91 Z1598 91),Z5269,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2560,Z6394,Z2560,Z2560⟩,⟨Z3570,(R Z7752 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z866,(R Z4866 u76 76),Z866,Z866⟩,⟨Z1824,(R Z5406 u90 90),Z1824,Z1824⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6777 u4 4) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3835⟩⟩,⟨⟨⟨Z296,(R Z4219 u107 107),Z296,Z296⟩,⟨(R u7 Z1141 7),(R Z5027 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2099 57),Z5681,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3071,(R (R Z6868 u4 4) u68 68),Z3071,Z3071⟩⟩,⟨⟨Z493,(R Z4478 u107 107),Z493,Z493⟩,⟨(R u91 Z1393 91),(R (R Z5163 u84 84) u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5867 u56 56) u120 120),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3382,(R Z7254 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),(R Z4740 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1651,(R (R Z5311 u56 56) u120 120),Z1651,Z1651⟩,⟨Z2613,(R (R (R Z6721 u4 4) u28 28) u68 68),Z2613,Z2613⟩,Z3644⟩,⟨⟨Z917,(R Z4910 u84 84),Z917,Z917⟩,⟨Z1871,Z5532,Z1871,Z1871⟩,⟨(R u62 Z2789 62),(R (R Z6795 u4 4) u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z954 91),(R Z4919 u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1900 117),Z5540,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z6800 u4 4) u68 68),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4241 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),Z5035,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),Z5697,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3106,(R (R Z6876 u4 4) u68 68),Z3106,Z3106⟩⟩,⟨⟨(R Z519 u27 27),Z4506,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1461,(R Z5181 u84 84),Z1461,Z1461⟩,⟨(R u62 Z2367 62),(R (R Z5962 u4 4) u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3390,(R Z7312 u98 98),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1656,(R (R Z5331 u90 90) u107 107),Z1656,Z1656⟩,⟨Z2629,(R (R Z6726 u4 4) u68 68),Z2629,Z2629⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4042 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1053 117),(R Z4942 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1953,(R (R Z5574 u56 56) u120 120),Z1953,Z1953⟩,⟨(R Z2876 u120 120),(R (R Z6817 u4 4) u68 68),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4282 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1199,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1199,Z1199⟩,⟨(R Z2186 u98 98),Z5731,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u126 Z3200 126),Z6930,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z626,(R Z4555 u107 107),Z626,Z626⟩,⟨(R u126 Z1530 126),Z5224,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u112 Z2485 112),(R (R Z6022 u4 4) u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3456,(R Z7502 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z770,(R Z4783 u76 76),Z770,Z770⟩,⟨Z1724,(R Z5361 u90 90),Z1724,Z1724⟩,⟨Z2656,(R (R Z6746 u4 4) u68 68),Z2656,Z2656⟩,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4097,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1095,Z4981,Z1095,Z1095⟩,⟨(R u71 Z2007 71),(R Z5619 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),(R (R Z6838 u4 4) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4378,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5107 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2251,Z5778,Z2251,Z2251⟩,⟨Z3255,Z7023,Z3255,Z3255⟩⟩,⟨⟨Z654,Z4626,Z654,Z654⟩,⟨(R u91 Z1584 91),Z5248,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2509 57),Z6146,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,(R (R Z7689 u28 28) u98 98),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z840 65),(R Z4839 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,(R (R Z5382 u90 90) u107 107),Z1797,Z1797⟩,⟨Z2681,(R (R Z6764 u4 4) u68 68),Z2681,Z2681⟩,Z3778⟩⟩,⟨⟨⟨Z285,(R (R (R Z4180 u56 56) u84 84) u120 120),Z285,Z285⟩,⟨Z1121,Z5010,Z1121,Z1121⟩,⟨(R u112 Z2061 112),Z5658,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z3020 57),(R (R (R Z6856 u4 4) u68 68) u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z453,Z4427,Z453,Z453⟩,⟨(R u91 Z1376 91),(R Z5142 u84 84),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2318,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2318,Z2318⟩,⟨Z3326,(R Z7134 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z689,Z4708,Z689,Z689⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5282 u56 56) u107 107) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2581,Z6666,Z2581,Z2581⟩,⟨Z3596,(R Z7774 u98 98),Z3596,Z3596⟩⟩,⟨⟨Z879,(R Z4877 u76 76),Z879,Z879⟩,⟨Z1835,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1835,Z1835⟩,⟨(R u117 Z2755 117),(R (R (R Z6783 u4 4) u28 28) u68 68),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3939 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z971,Z4925,Z971,Z971⟩,⟨(R u117 Z1909 117),Z5545,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2825,(R (R Z6804 u4 4) u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),Z4252,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R (R Z5048 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2143,(R Z5708 u107 107),Z2143,Z2143⟩,⟨Z3117,(R (R Z6880 u4 4) u68 68),Z3117,Z3117⟩⟩,⟨⟨Z550,(R Z4519 u107 107),Z550,Z550⟩,⟨(R Z1471 u30 30),(R (R (R Z5191 u56 56) u84 84) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2418,(R (R Z5982 u4 4) u68 68),Z2418,Z2418⟩,⟨Z3427,(R Z7353 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R Z5338 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2635,(R (R Z6732 u4 4) u68 68),Z2635,Z2635⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4055,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1062 117),(R Z4947 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R Z5585 u56 56) u120 120),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u57 Z2941 57),(R (R (R Z6821 u4 4) u68 68) u98 98),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4296 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1222,(R (R Z5075 u84 84) u90 90),Z1222,Z1222⟩,⟨Z2196,(R (R Z5750 u56 56) u120 120),Z2196,Z2196⟩,⟨(R u126 Z3206 126),(R Z6951 u98 98),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z632,Z4582,Z632,Z632⟩,⟨(R u126 Z1542 126),(R (R Z5232 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u112 Z2489 112),Z6055,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3471,Z7513,Z3471,Z3471⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z4793 u76 76) u90 90),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1732,(R Z5365 u90 90),Z1732,Z1732⟩,⟨Z2660,(R (R Z6750 u4 4) u68 68),Z2660,Z2660⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4119,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1102 u30 30),Z4991,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2016 71),(R (R Z5629 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),(R (R (R Z6842 u4 4) u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4386 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R Z5116 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,(R (R Z5787 u56 56) u120 120),Z2258,Z2258⟩,⟨(R Z3259 u125 125),Z7071,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z667,Z4644,Z667,Z667⟩,⟨Z1589,Z5256,Z1589,Z1589⟩,⟨(R u121 Z2541 121),Z6166,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,Z7714,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z849 65),(R Z4849 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1816 u107 107),(R (R Z5388 u90 90) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2695,(R (R Z6768 u4 4) u68 68),Z2695,Z2695⟩,Z3784⟩⟩,⟨⟨⟨Z289,(R Z4191 u90 90),Z289,Z289⟩,⟨Z1126,Z5015,Z1126,Z1126⟩,⟨(R u112 Z2074 112),Z5664,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 Z3032 57),(R (R (R Z6860 u4 4) u68 68) u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z473,Z4452,Z473,Z473⟩,⟨(R u91 Z1385 91),(R Z5149 u84 84),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2332,(R (R Z5829 u56 56) u120 120),Z2332,Z2332⟩,⟨Z3337,Z7165,Z3337,Z3337⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4724 u56 56) u120 120),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1638,(R (R Z5289 u56 56) u120 120),Z1638,Z1638⟩,⟨Z2586,(R (R Z6714 u4 4) u68 68),Z2586,Z2586⟩,⟨Z3614,(R Z7815 u98 98),Z3614,Z3614⟩⟩,⟨⟨Z909,(R (R (R Z4895 u56 56) u76 76) u120 120),Z909,Z909⟩,⟨Z1850,(R (R Z5518 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u117 Z2764 117),(R (R Z6787 u4 4) u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3994 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z991 u4 4) u28 28),Z4929,(R (R Z991 u4 4) u28 28),(R (R Z991 u4 4) u28 28)⟩,⟨Z1924,(R Z5553 u107 107),Z1924,Z1924⟩,⟨(R Z2851 u53 53),(R (R Z6809 u4 4) u68 68),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4264 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R (R Z5057 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2154,Z5715,Z2154,Z2154⟩,⟨Z3123,Z6919,Z3123,Z3123⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R (R Z4541 u56 56) u120 120),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1481,(R Z5197 u90 90),Z1481,Z1481⟩,⟨Z2427,(R (R (R Z5998 u4 4) u68 68) u98 98),Z2427,Z2427⟩,⟨Z3437,Z7400,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R Z5346 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2644,(R (R Z6737 u4 4) u68 68),Z2644,Z2644⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4067,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,Z4968,Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R (R Z5595 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),(R (R (R Z6829 u4 4) u28 28) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1232 u120 120),(R (R Z5080 u84 84) u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2212,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2212,Z2212⟩,⟨Z3231,(R Z6982 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z644,(R Z4590 u107 107),Z644,Z644⟩,⟨Z1557,Z5236,Z1557,Z1557⟩,⟨(R u112 Z2499 112),Z6102,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3509,Z7519,Z3509,Z3509⟩⟩,⟨⟨Z798,(R Z4815 u76 76),Z798,Z798⟩,⟨Z1770,(R Z5371 u90 90),Z1770,Z1770⟩,⟨Z2666,(R (R Z6755 u4 4) u68 68),Z2666,Z2666⟩,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4136 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1110,(R (R Z4999 u56 56) u120 120),Z1110,Z1110⟩,⟨(R u71 Z2022 71),(R (R Z5644 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R (R Z6846 u4 4) u28 28) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4399,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u112 Z2279 112),(R Z5794 u107 107),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u126 Z3291 126),(R Z7085 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4683 u56 56) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1594,(R (R Z5265 u56 56) u120 120),Z1594,Z1594⟩,⟨(R u121 Z2548 121),Z6359,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3566,(R (R Z7742 u28 28) u98 98),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4859 u76 76) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R Z5395 u90 90),Z1820,Z1820⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6773 u4 4) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3824⟩⟩,⟨⟨⟨Z293,Z4211,Z293,Z293⟩,⟨(R u7 Z1135 7),(R Z5021 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z5670,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3055 121),(R (R Z6865 u4 4) u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4467,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u91 Z1390 91),(R Z5156 u84 84),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5860 u56 56) u120 120),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3375,Z7244,Z3375,Z3375⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4733 u76 76) u84 84),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1646,Z5302,Z1646,Z1646⟩,⟨(R Z2610 u98 98),(R (R Z6718 u4 4) u68 68),(R Z2610 u98 98),(R Z2610 u98 98)⟩,Z3620⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4905 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1867 u68 68) u98 98),Z5527,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z6791 u4 4) u68 68),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4014 u76 76) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z4938 u90 90),Z1023,Z1023⟩,⟨Z1935,Z5560,Z1935,Z1935⟩,⟨(R u117 Z2865 117),(R (R Z6813 u4 4) u68 68),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4274 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R Z5063 u84 84),Z1182,Z1182⟩,⟨Z2161,(R Z5724 u107 107),Z2161,Z2161⟩,⟨(R u62 Z3181 62),(R Z6924 u98 98),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z609,Z4548,Z609,Z609⟩,⟨(R Z1496 u125 125),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u112 Z2435 112),(R (R Z6006 u4 4) u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3446,(R Z7451 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z751 71),(R Z4773 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1717,(R (R Z5354 u90 90) u107 107),Z1717,Z1717⟩,⟨Z2648,(R (R Z6741 u4 4) u68 68),Z2648,Z2648⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4081,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,Z4973,Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R (R Z5605 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),(R (R Z6833 u4 4) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4312 u90 90),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u57 Z1242 57),(R (R Z5087 u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2244,Z5766,Z2244,Z2244⟩,⟨(R Z3235 u64 64),(R Z6996 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z650,(R (R (R Z4612 u56 56) u107 107) u120 120),Z650,Z650⟩,⟨(R u91 Z1580 91),Z5241,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6114,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3524,(R Z7544 u98 98),Z3524,Z3524⟩⟩,⟨⟨(R Z805 u76 76),(R Z4828 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1788,(R Z5376 u90 90),Z1788,Z1788⟩,⟨Z2674,(R (R Z6759 u4 4) u68 68),Z2674,Z2674⟩,Z3763⟩⟩,⟨⟨⟨Z268,(R Z4168 u84 84),Z268,Z268⟩,⟨Z1115,Z5004,Z1115,Z1115⟩,⟨(R Z2053 u56 56),Z5653,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6851 u4 4) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z443,(R (R Z4412 u56 56) u120 120),Z443,Z443⟩,⟨(R u91 Z1372 91),(R Z5132 u84 84),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5806 u107 107),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R u126 Z3303 126),Z7126,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z681,Z4691,Z681,Z681⟩,⟨Z1603,Z5271,Z1603,Z1603⟩,⟨Z2564,Z6450,Z2564,Z2564⟩,⟨Z3589,(R Z7754 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z873,(R Z4867 u76 76),Z873,Z873⟩,⟨Z1826,(R Z5407 u90 90),Z1826,Z1826⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6778 u4 4) u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3854⟩⟩,⟨⟨⟨Z297,Z4223,Z297,Z297⟩,⟨(R u7 Z1143 7),Z5030,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),(R (R Z5684 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3092 u64 64),(R (R Z6869 u4 4) u68 68),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z497,Z4483,Z497,Z497⟩,⟨(R u91 Z1427 91),(R (R Z5164 u84 84) u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u62 Z2354 62),Z5868,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3384,(R Z7255 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),(R Z4741 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1652,Z5312,Z1652,Z1652⟩,⟨Z2619,(R (R Z6722 u4 4) u68 68),Z2619,Z2619⟩,Z3645⟩,⟨⟨Z921,(R Z4911 u84 84),Z921,Z921⟩,⟨Z1873,Z5534,Z1873,Z1873⟩,⟨(R u62 Z2790 62),(R (R (R Z6796 u4 4) u28 28) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35915 ok35915)
