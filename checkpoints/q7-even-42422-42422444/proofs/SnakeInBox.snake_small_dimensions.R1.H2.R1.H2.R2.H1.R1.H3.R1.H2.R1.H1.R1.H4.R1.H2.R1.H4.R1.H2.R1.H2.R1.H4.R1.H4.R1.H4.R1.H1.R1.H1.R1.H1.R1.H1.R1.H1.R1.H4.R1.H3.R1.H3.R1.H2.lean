import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s34139 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359063) (lf 7969903275824812474438) (lf 90117)) (node (lf 2617548835) (lf 9371972895929856196636) (lf 2617548835) (lf 2617548835)) (node (lf 1876163) (lf 1103490771094913056) (lf 1876163) (lf 1876163)) (node (lf 9076870068535266164902) (lf 8191120062033862934548) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 80999653353768227677749252) (lf 9060401163) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452195) (lf 1116987273641525292) (lf 11745452195) (lf 11745452195)) (node (lf 16040730831) (lf 972862187813158920) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 7969885235038023893014) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 125353654517812) (lf 10403111059) (lf 10403111059)) (node (lf 105564995960976) (lf 1026922976333479994) (lf 105564995960976) (lf 105564995960976)) (node (lf 136904298930389) (lf 999913472794427400) (lf 136904298930389) (lf 136904298930389)) (node (lf 1148553160883421374) (lf 7674638256163890004000) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10478164980977407000588) (lf 1026943867054456839) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864795044787617948) (lf 8412724220483030745172) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 141302345490641) (lf 8781415867995595816972) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227941) (lf 7969849215037097885734) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 29139809902627) (lf 139646432870440) (lf 29139809902627) (lf 29139809902627)) (node (lf 98531217821735768226848774) (lf 720652908340805640) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638249700) (lf 8560199058696801173524) (lf 15638249700) (lf 15638249700))) (node (node (lf 253963) (lf 10469212171) (lf 253963) (lf 253963)) (node (lf 97318390292645) (lf 9371972904725949218860) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159329751184) (lf 855774093314916360) (lf 123159329751184) (lf 123159329751184)) (node (lf 17114800375) (lf 7453205266386399789082) (lf 17114800375) (lf 17114800375))) (node (node (lf 14295474325) (lf 105562176667712) (lf 14295474325) (lf 14295474325)) (node (lf 12416606375) (lf 105559156768832) (lf 12416606375) (lf 12416606375)) (node (lf 6510321749) (lf 7674512144379207122956) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 8560226086891635212320) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939724) (lf 1117019160754192486) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 140200686117039) (lf 15301640278) (lf 140200686117039) (lf 140200686117039)) (node (lf 6913040483) (lf 8191210129628363997196) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 936849888971980842) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 2483134469) (lf 2483134469)) (node (lf 25841275035683) (lf 1008922871206674472) (lf 25841275035683) (lf 25841275035683)) (node (lf 57730333745161) (lf 747678904554258440) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438291535) (lf 6493974572352735019030) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695879) (lf 9060433960) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 6040502324) (lf 3288719403) (lf 3288719403)) (node (lf 12544308438262711230484) (lf 1071947978161569800) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 136904835801273) (lf 7453277323980437848090) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14564139159) (lf 589831) (lf 14564139159) (lf 14564139159)) (node (lf 1107989974287270054) (lf 14227767368) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 69825498701855) (lf 6272586616372495335436) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162383) (lf 7674638258362913259556) (lf 3162383) (lf 3162383))) (node (node (lf 12819112095) (lf 954848888547082268) (lf 12819112095) (lf 12819112095)) (node (lf 175926222913568) (lf 9150612004428334268512) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134604257418583777316) (lf 7305586274501646270484) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3244351) (lf 8560181059691454447664) (lf 3244351) (lf 3244351)))) (node (node (node (lf 40134926016521) (lf 3375485) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786647049) (lf 16643981352) (lf 26940786647049) (lf 26940786647049)) (node (lf 1810573) (lf 792716001010696200) (lf 1810573) (lf 1810573)) (node (lf 1007715) (lf 7969741119849947774998) (lf 1007715) (lf 1007715))) (node (node (lf 10805715085) (lf 94567060389932) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 15435874356) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151174) (lf 122058139484168) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1810621) (lf 6493992592248802672672) (lf 1810621) (lf 1810621))) (node (node (lf 87421711769747) (lf 123154362794070) (lf 87421711769747) (lf 87421711769747)) (node (lf 105016045559963) (lf 15301640264) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843297) (lf 6493992581253686394892) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 8191327236412815376420) (lf 3162395) (lf 3162395))) (node (node (lf 10625756967207516225552) (lf 954848888949997596) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9445602264933595545776) (lf 134700106678280) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805726957799) (lf 7010483405318030360596) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457353) (lf 1044943977549987910) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 155659) (lf 3178841) (lf 8560226107782356140102) (lf 155659)) (node (lf 2886000675) (lf 9372062967922403770396) (lf 2886000675) (lf 2886000675)) (node (lf 1876101) (lf 108864000188486) (lf 1876101) (lf 1876101)) (node (lf 57731273498697) (lf 8560081965106489327636) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 86321394720901) (lf 774704907143184412) (lf 86321394720901) (lf 86321394720901)) (node (lf 1417261) (lf 8412670155297269645356) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 792721498568917000) (lf 14966972615) (lf 14966972615)) (node (lf 958549) (lf 7969930271034297679894) (lf 958549) (lf 958549))) (node (node (lf 14161240211) (lf 139646432870411) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 9371972912422530613306) (lf 3557187619) (lf 3557187619)) (node (lf 136354476007636) (lf 1044957166320730120) (lf 136354476007636) (lf 136354476007636)) (node (lf 17249018081) (lf 909828290536620064) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914654638235) (lf 15033171979) (lf 103914654638235) (lf 103914654638235)) (node (lf 69823350956091) (lf 9150611997831264501844) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709890896033) (lf 7674638245168773726220) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227943) (lf 8560181054193896308774) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3539297) (lf 1204363) (lf 1204363)) (node (lf 55528894308389) (lf 1116994970222805032) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035941177349128326) (lf 792710503452475400) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040878283) (lf 8191327227616722354196) (lf 16040878283) (lf 16040878283))) (node (node (lf 647215) (lf 94567328481320) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 12885426228) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 972867685371379720) (lf 6107619411) (lf 6107619411)) (node (lf 2089207) (lf 7453223280784909303834) (lf 2089207) (lf 2089207))) (node (node (lf 1237015) (lf 1026926274868150279) (lf 1237015) (lf 1237015)) (node (lf 16577454265) (lf 1116998268757917760) (lf 16577454265) (lf 16577454265)) (node (lf 1843421) (lf 8781316788803793485836) (lf 1843421) (lf 1843421)) (node (lf 3178761) (lf 828753601907441700) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 16644137080) (lf 2214846491) (lf 2214846491)) (node (lf 17114325179) (lf 1144040757645852758) (lf 17114325179) (lf 17114325179)) (node (lf 15369789603) (lf 8191246158425383026700) (lf 15369789603) (lf 15369789603)) (node (lf 3375413) (lf 7969885246033140170794) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1155205) (lf 3391859) (lf 1155205) (lf 1155205)) (node (lf 10847144907794593103878) (lf 123151745466408) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 891794094777597960) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 7969714098252183502870) (lf 17114718439) (lf 17114718439))) (node (node (lf 7600842271574581133446) (lf 126453166161960) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 123151745499188) (lf 3154468903) (lf 3154468903)) (node (lf 14295916693) (lf 101166881308680) (lf 14295916693) (lf 14295916693)) (node (lf 9187586568371679461560) (lf 909828290133966874) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14564139169) (lf 136348770959432) (lf 14564139169) (lf 14564139169)) (node (lf 1107989973884518550) (lf 123151745466440) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 105784551419033653416149022) (lf 7453178237092054122508) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 936849888569327652) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 8412553052910864777244) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389089) (lf 139653010145376) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099005867797004452) (lf 8559964871516177481748) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3375425) (lf 8191327243009885143088) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205152082650513412) (lf 3473789) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 10920940892388331929636) (lf 1008900880973856812) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5436465223) (lf 936831191234035720) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 7674638250666331865110) (lf 811059) (lf 811059))) (node (node (lf 14027071633) (lf 1035922481355735084) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 105565599039546) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 972881979022753800) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529118) (lf 7674584212968361459744) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 711654513434574986) (lf 704523) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105015911211163) (lf 16643981384) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 6272640659568023879692) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326235) (lf 7305703377987562766374) (lf 3326235) (lf 3326235))) (node (node (lf 12953329823) (lf 85767947468828) (lf 12953329823) (lf 12953329823)) (node (lf 9445602263833815416992) (lf 134705744510984) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805324288167) (lf 8560009907512451268628) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293515) (lf 972891881070067792) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 8191291228506517274698) (lf 548883)) (node (lf 15235063971) (lf 1008900880973791272) (lf 15235063971) (lf 15235063971)) (node (lf 47833655337027) (lf 1103500669249847366) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731273269289) (lf 7305766418486741418004) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 95118293049477) (lf 954848891969896476) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403964965) (lf 11543429164) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412361) (lf 936836688792256520) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007253) (lf 8560262110191096102934) (lf 2007253) (lf 2007253))) (node (node (lf 29139004465157) (lf 102260353220619) (lf 29139004465157) (lf 29139004465157)) (node (lf 1466515) (lf 105558888218688) (lf 1466515) (lf 1466515)) (node (lf 104576584825608357357961242) (lf 6051198665889813790732) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162371) (lf 7305766425083811184672) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230797) (lf 1035953267949748324) (lf 121506572230797) (lf 121506572230797)) (node (lf 11732417495893935505438) (lf 139652204838996) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 141302345375905) (lf 891813890684928012) (lf 141302345375905) (lf 141302345375905)) (node (lf 3457321) (lf 8191327237512327004198) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597587) (lf 3506533) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 1116998268757737512) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874311) (lf 936825693675814920) (lf 57729796874311) (lf 57729796874311)) (node (lf 15973761226) (lf 6272586621870053474326) (lf 15973761226) (lf 15973761226))) (node (node (lf 1302673) (lf 105557411561483) (lf 1302673) (lf 1302673)) (node (lf 103915728511117) (lf 123151745351732) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916691) (lf 101166210138120) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583272) (lf 7453232287984164061210) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10256777031044682629126) (lf 1116998269764829248) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819259559) (lf 8486529200181396406336) (lf 12819259559) (lf 12819259559)) (node (lf 1810589) (lf 7305586270103599759372) (lf 1810589) (lf 1810589)) (node (lf 3293449) (lf 8560036937906308562980) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 837755296490520604) (lf 2080595991) (lf 2080595991)) (node (lf 17114325151) (lf 1026943867054456922) (lf 17114325151) (lf 17114325151)) (node (lf 1859779) (lf 8191291194421656813580) (lf 1859779) (lf 1859779)) (node (lf 3506485) (lf 972878686393663536) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 1026943867054456872) (lf 15503581351) (lf 15503581351)) (node (lf 1663171) (lf 999880487445102600) (lf 1663171) (lf 1663171)) (node (lf 17114718383) (lf 828752501456273430) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473613) (lf 1138728) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 1026943867054456884) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834406036) (lf 936845484885409800) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007725) (lf 7453376403172240179226) (lf 1007725) (lf 1007725))) (node (node (lf 118759605141654) (lf 1026937269984591883) (lf 118759605141654) (lf 118759605141654)) (node (lf 16711688377) (lf 123151745499208) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862863) (lf 6125039685380314759180) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227925) (lf 1071957877390688292) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 105563585773596) (lf 1318945) (lf 1318945)) (node (lf 106115557171377) (lf 136354743648356) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273252903) (lf 7010456383720266088468) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522881) (lf 936853188446388286) (lf 3522881) (lf 3522881)))) (node (node (node (lf 221195) (lf 3383707) (lf 221195) (lf 221195)) (node (lf 10994466657705893576714) (lf 837764094731173932) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 720660604922314760) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 909828289865531414) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 105557411659787) (lf 1543675923) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 12482838586) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287348809) (lf 972886377069330440) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304358756543) (lf 7674593220167616217120) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1286173) (lf 139646433148939) (lf 1286173) (lf 1286173)) (node (lf 846779546229620890) (lf 1008922871206690900) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12986944728738332016672) (lf 7674593209172499939340) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3490077) (lf 855785095410728998) (lf 3490077) (lf 3490077))) (node (node (lf 15100813469) (lf 1008892084881145884) (lf 15100813469) (lf 15100813469)) (node (lf 1728707) (lf 747674511809495052) (lf 1728707) (lf 1728707)) (node (lf 127008828350631) (lf 7674584206371291693076) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244369) (lf 999917876880851032) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3277151) (lf 8560289163674697580624) (lf 1138821)) (node (lf 12013887651) (lf 4832264232) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 1103509466953613406) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500509225) (lf 7969885233938512265236) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 6346382602072256233604) (lf 1008892087498440732) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926403915789) (lf 123156845821996) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513262256791076880) (lf 747687700647411720) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8121147479) (lf 6272613645666841002010) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 12482723851) (lf 10537312403) (lf 10537312403)) (node (lf 1387172460461703188) (lf 954868679890862144) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1810525) (lf 828743704692031500) (lf 1810525) (lf 1810525)) (node (lf 3252619) (lf 8191246169420499304480) (lf 3252619) (lf 3252619))) (node (node (lf 103914386137229) (lf 1144039659006836836) (lf 103914386137229) (lf 103914386137229)) (node (lf 140200686117051) (lf 1026943867054456918) (lf 140200686117051) (lf 140200686117051)) (node (lf 9445746397716005126304) (lf 999900281742016524) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3260715) (lf 7305703380186586021930) (lf 3260715) (lf 3260715)))) (node (node (node (lf 872488965) (lf 3342701) (lf 872488965) (lf 872488965)) (node (lf 125355399856260) (lf 126450682888232) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259986953) (lf 675621309442588680) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857051963562) (lf 7674539171474529533974) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1433739) (lf 116557292929064) (lf 1433739) (lf 1433739)) (node (lf 846773498580123788) (lf 1008922871206674484) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12544308438262711230546) (lf 936839987327189000) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 141303956299961) (lf 6494019610548032061466) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10805764245) (lf 6040387595) (lf 10805764245) (lf 10805764245)) (node (lf 16577454247) (lf 116554004594760) (lf 16577454247) (lf 16577454247)) (node (lf 53332690001999) (lf 8191029985643268849676) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244301) (lf 828759099465662500) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 7822194192156302082076) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 16643981402) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134604257418583777378) (lf 5903633724897170210836) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3440955) (lf 7305766433879904206896) (lf 3440955) (lf 3440955)))) (node (node (node (lf 581639) (lf 3506553) (lf 581639) (lf 581639)) (node (lf 57727112241189) (lf 1117018059967332392) (lf 57727112241189) (lf 57727112241189)) (node (lf 1810635) (lf 720658405899026440) (lf 1810635) (lf 1810635)) (node (lf 1007735) (lf 8191093041535610290198) (lf 1007735) (lf 1007735))) (node (node (lf 5435957257) (lf 139647305891880) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 1035953265466703924) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470535) (lf 108863999754248) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105565) (lf 8191264180520473935898) (lf 2105565) (lf 2105565))) (node (node (lf 50031738724379) (lf 14228217940) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751532957909018) (lf 1026943867054456904) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139653010940062) (lf 7305631306099873546252) (lf 139653010940062) (lf 139653010940062)) (node (lf 3227927) (lf 8191246171619522560036) (lf 3227927) (lf 3227927))) (node (node (lf 53328528777233) (lf 1008892084880998428) (lf 53328528777233) (lf 53328528777233)) (node (lf 141300197695665) (lf 9372063008604333998182) (lf 141300197695665) (lf 141300197695665)) (node (lf 108203214755541699262988326) (lf 8559982885914686996500) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3227975) (lf 909835988728627270) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1269899) (lf 3539327) (lf 1269899) (lf 1269899)) (node (lf 102815948431523) (lf 94563771940908) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 792718200033984520) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 1044936278686892054) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 9328721972) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 8412670162993851039802) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769429) (lf 936859778536783880) (lf 66526963769429) (lf 66526963769429)) (node (lf 140203773386943) (lf 7305676353091263610912) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143888187405) (lf 737291) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107357) (lf 1144030862041071700) (lf 12685107357) (lf 12685107357)) (node (lf 123710025212065) (lf 828755799320117260) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244321) (lf 972878685722574886) (lf 3244321) (lf 3244321))) (node (node (lf 15101075617) (lf 8412724189696705167388) (lf 15101075617) (lf 15101075617)) (node (lf 15235342531) (lf 1103490770289606676) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266394310) (lf 7674593213570546450452) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424597) (lf 1071984267011932264) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 8560199086184591867974) (lf 155653)) (node (lf 2885984291) (lf 126454307012636) (lf 2885984291) (lf 2885984291)) (node (lf 15369674947) (lf 1103509462792863776) (lf 15369674947) (lf 15369674947)) (node (lf 9076870067985174806694) (lf 7305703368091958116372) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887580933094851559428) (lf 123154362793995) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550791339) (lf 954857684774584364) (lf 12550791339) (lf 12550791339)) (node (lf 13893198023) (lf 1044919782924828680) (lf 13893198023) (lf 13893198023)) (node (lf 1108019663920054450) (lf 8191246163922941165590) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013723795) (lf 126453166161972) (lf 12013723795) (lf 12013723795)) (node (lf 105564995944592) (lf 12482986042) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101272277) (lf 1044949469739221000) (lf 15101272277) (lf 15101272277)) (node (lf 17249067257) (lf 7969786161343779700768) (lf 17249067257) (lf 17249067257))) (node (node (lf 10478164982626875768844) (lf 1026943869403299936) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1564735) (lf 123159530176596) (lf 1564735) (lf 1564735)) (node (lf 123710025113761) (lf 828759097855049740) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309861) (lf 7674737338654227218470) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 864793387331960872) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768159698950) (lf 738667307118723080) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080093924) (lf 7969930269934786052116) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 385035) (lf 10470121500) (lf 385035) (lf 385035)) (node (lf 103915728511147) (lf 126455380754476) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728595) (lf 891802890870751240) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 8560009910810986151962) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408773) (lf 105558888153099) (lf 14295408773) (lf 14295408773)) (node (lf 12416606359) (lf 1008911876090413120) (lf 12416606359) (lf 12416606359)) (node (lf 6510321693) (lf 7969660049559096819724) (lf 6510321693) (lf 6510321693)) (node (lf 3449251) (lf 8191327234213792120864) (lf 3449251) (lf 3449251))) (node (node (lf 8117414155484147122316) (lf 1144040758518464614) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140200686117023) (lf 1144039658134208598) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504023779) (lf 7453376395475658784780) (lf 15504023779) (lf 15504023779)) (node (lf 3211569) (lf 999900283755282474) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (node (lf 10846892702916925472774) (lf 1026937269984591912) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12101532535098593321030) (lf 792714901499052040) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1648378493358686254) (lf 7010483406417541988374) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1433759) (lf 123154362794024) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 123151745466420) (lf 3288719399) (lf 3288719399)) (node (lf 14564368595) (lf 792726996127137800) (lf 14564368595) (lf 14564368595)) (node (lf 9445854497302812360920) (lf 7969786158045244817434) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12416458901) (lf 1105992) (lf 12416458901) (lf 12416458901)) (node (lf 1107989974287270038) (lf 1117009263874179144) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52232909938767) (lf 828747003226963980) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211535) (lf 7969786163542802956324) (lf 3211535) (lf 3211535))) (node (node (lf 14966595743) (lf 85767947190300) (lf 14966595743) (lf 14966595743)) (node (lf 106115691421881) (lf 9371972933313251541088) (lf 106115691421881) (lf 106115691421881)) (node (lf 15638241507) (lf 7674521155976508391444) (lf 15638241507) (lf 15638241507)) (node (lf 3277119) (lf 7674755358550294872112) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740061023700435124228) (lf 3391869) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727649128485) (lf 17046683688) (lf 57727649128485) (lf 57727649128485)) (node (lf 120960239353996) (lf 101165136265224) (lf 120960239353996) (lf 120960239353996)) (node (lf 1007699) (lf 8191102048734865047574) (lf 1007699) (lf 1007699))) (node (node (lf 11879456909) (lf 94564040146955) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 16643981364) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 127555697704968) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753864720572) (lf 828752502127362080) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 102815008792731) (lf 123151745466379) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399583387) (lf 1117018059967332424) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690051105) (lf 828752500785184780) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195163) (lf 8560262117887677497380) (lf 3195163) (lf 3195163))) (node (node (lf 10805829789) (lf 8265096193911231774748) (lf 10805829789) (lf 10805829789)) (node (lf 9445602264933595545760) (lf 134700240912392) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407277777095) (lf 7305631310497920057364) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162443) (lf 1071965575314260038) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286731) (lf 3277145) (lf 8191327255104513048646) (lf 286731)) (node (lf 11208532131) (lf 837764092583575592) (lf 11208532131) (lf 11208532131)) (node (lf 15369674885) (lf 134704134553680) (lf 15369674885) (lf 15369674885)) (node (lf 57731273498665) (lf 891813891221798932) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 95118293082253) (lf 85765396856843) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131685) (lf 116559775957036) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 101165807435784) (lf 16040714439) (lf 16040714439)) (node (lf 958517) (lf 8191291199919214952470) (lf 958517) (lf 958517))) (node (node (lf 7748434236364146507923) (lf 102259413696523) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 126456320278586) (lf 3557187603) (lf 3557187603)) (node (lf 52232909905995) (lf 5534689831825006821388) (lf 52232909905995) (lf 52232909905995)) (node (lf 17249018049) (lf 936849888300892192) (lf 17249018049) (lf 17249018049))) (node (node (lf 86322065875085) (lf 1117015861950873696) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956079) (lf 9371972926716181774420) (lf 69823350956079) (lf 69823350956079)) (node (lf 141302345441489) (lf 7969786150348663422988) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260711) (lf 7969930279830390702118) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 3391845) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 105557948629032) (lf 55528894341157) (lf 55528894341157)) (node (lf 126457193447558) (lf 101164465094664) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040878251) (lf 8560262109091584475156) (lf 16040878251) (lf 16040878251))) (node (node (lf 81605370723245044590002182) (lf 9328558120) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460059277) (lf 116553870278708) (lf 103915460059277) (lf 103915460059277)) (node (lf 5839151171) (lf 1044925280483049480) (lf 5839151171) (lf 5839151171)) (node (lf 2023655) (lf 6272640667264605274138) (lf 2023655) (lf 2023655))) (node (node (lf 1252017190627065862) (lf 1026926277485690944) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12416508055) (lf 12885639232) (lf 12416508055) (lf 12416508055)) (node (lf 15101304989) (lf 5903633720499123699724) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 7305658340891777351716) (lf 3211529) (lf 3211529))) (node (node (lf 2214846487) (lf 17046683659) (lf 2214846487) (lf 2214846487)) (node (lf 140200551866543) (lf 16643981398) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892579) (lf 8560181039900245147660) (lf 1892579) (lf 1892579)) (node (lf 3391797) (lf 891813893100847152) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 3424627) (lf 11074183301) (lf 11074183301)) (node (lf 11745419427) (lf 126450683002920) (lf 11745419427) (lf 11745419427)) (node (lf 1486230763019452426) (lf 909808493555515400) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16040911055) (lf 8191075027137100775446) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 327687) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 125351037190196) (lf 4228243499) (lf 4228243499)) (node (lf 14832836821) (lf 855780690384781320) (lf 14832836821) (lf 14832836821)) (node (lf 1040507) (lf 936849887898239002) (lf 1040507) (lf 1040507))) (node (node (lf 101165808402580) (lf 116557292945492) (lf 101165808402580) (lf 101165808402580)) (node (lf 1581241) (lf 704584) (lf 1581241) (lf 1581241)) (node (lf 105785658228184424664121374) (lf 8191048000041778364428) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326223) (lf 972878685588357156) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 102265050841116) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 9372063005305799114848) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 6051225691885624573972) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 8560262124484747264048) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205152083120300038) (lf 3506557) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 10920940892388331913224) (lf 11543150636) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6376005711) (lf 972859988789870600) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 7969786155846221561878) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 1035922481624170540) (lf 14027202705) (lf 14027202705)) (node (lf 35737416622121) (lf 954865381221662778) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287348821) (lf 1044939574134423560) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529086) (lf 6494001599448057430048) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 837756402579759242) (lf 1138774) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 855787295844221098) (lf 17046683720) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332287299617) (lf 828753600296828940) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375389) (lf 7674638259462424887334) (lf 3375389) (lf 3375389))) (node (node (lf 15100813471) (lf 1008892084881113116) (lf 15100813471) (lf 15100813471)) (node (lf 5033746499) (lf 666609718516678668) (lf 5033746499) (lf 5033746499)) (node (lf 128108608413863) (lf 6125057704176870785044) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342667) (lf 999913478834339920) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548899) (lf 3490139) (lf 8191327257303536304202) (lf 548899)) (node (lf 11476983971) (lf 11543085096) (lf 11476983971) (lf 11476983971)) (node (lf 56629748359235) (lf 1103509465343000646) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500738633) (lf 8560145015501272629268) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10537246853) (lf 85770967367708) (lf 10537246853) (lf 10537246853)) (node (lf 26941055082509) (lf 1026915279752085548) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750363153) (lf 972865486348091400) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 8560289131788860375062) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 102260621656075) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 1008911876090298432) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357895706) (lf 6124985642184786214924) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3187075) (lf 8560145022098342395936) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 15301640203) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732696719620923834398) (lf 9372062998708729348180) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 9445746397716005191888) (lf 909828289194442764) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3162411) (lf 8560262118987189125158) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597603) (lf 3539301) (lf 1597603) (lf 1597603)) (node (lf 94569074278532) (lf 116553870278696) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453641) (lf 972854491231649800) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973761194) (lf 828747003898052630) (lf 15973761194) (lf 15973761194))) (node (node (lf 1433745) (lf 105562444922920) (lf 1433745) (lf 1433745)) (node (lf 103915460010125) (lf 589876) (lf 103915460010125) (lf 103915460010125)) (node (lf 116562394103954) (lf 855775192826560520) (lf 116562394103954) (lf 116562394103954)) (node (lf 1693419988264583256) (lf 7674593216869081333786) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1237139) (lf 1144019866924613643) (lf 1237139) (lf 1237139)) (node (lf 12819259543) (lf 125357211287616) (lf 12819259543) (lf 12819259543)) (node (lf 1826911) (lf 7453160222693544607756) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 6494019616045590200356) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 1026906483658653724) (lf 4228112411) (lf 4228112411)) (node (lf 9371810785588751483038) (lf 15033172058) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1859747) (lf 8560226075896518934540) (lf 1859747) (lf 1859747)) (node (lf 3522869) (lf 999900284157935664) (lf 3522869) (lf 3522869)))) (node (node (node (lf 73735) (lf 3424633) (lf 73735) (lf 73735)) (node (lf 1035923583015338118) (lf 1035951066443415592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1712331) (lf 1044916484389896200) (lf 1712331) (lf 1712331)) (node (lf 140203773452495) (lf 7305649325995941199894) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5435957261) (lf 136348502523944) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 15033172020) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 972874282441244680) (lf 52232775721031) (lf 52232775721031)) (node (lf 893021) (lf 7674737332057157451802) (lf 893021) (lf 893021))) (node (node (lf 118759605141652) (lf 1035944471588290644) (lf 118759605141652) (lf 118759605141652)) (node (lf 1531963) (lf 737352) (lf 1531963) (lf 1531963)) (node (lf 140202833862815) (lf 6493974566855176880140) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277077) (lf 7305766427282834440228) (lf 3277077) (lf 3277077))) (node (node (lf 35736342749213) (lf 9371810766343270563868) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557171361) (lf 139653278580836) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029808136231) (lf 7305604288900155785236) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 972881985465417790) (lf 3547567) (lf 3547567)))) (node (node (node (lf 352267) (lf 3408255) (lf 352267) (lf 352267)) (node (lf 10994520702000933650442) (lf 102266124582956) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731147) (lf 738675003700232200) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 936849887629803542) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 105562444922932) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681310224) (lf 1116994970222919738) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526963769431) (lf 999907975236206600) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204310388959) (lf 7969741125347505913888) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 18143888236565) (lf 123154362794074) (lf 18143888236565) (lf 18143888236565)) (node (lf 855786745484361882) (lf 1026937269984608340) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12986944727638820388896) (lf 7969741114352389636108) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522845) (lf 891813892429758502) (lf 3522845) (lf 3522845))) (node (node (lf 106113677893777) (lf 1026906483659063324) (lf 106113677893777) (lf 106113677893777)) (node (lf 1859779) (lf 747674512212148236) (lf 1859779) (lf 1859779)) (node (lf 135805726941383) (lf 6494001592850987663380) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342673) (lf 1044953873154637912) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 8560289168072744091736) (lf 1204357)) (node (lf 15235113123) (lf 123151745187880) (lf 15235113123) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 666609712007053320) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835916005) (lf 8191246162823429537812) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 253969) (lf 1008892084880637963) (lf 253969) (lf 253969)) (node (lf 11068262641749675245580) (lf 9150593961442522431532) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12396644407632502259728) (lf 765702099425329160) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800679) (lf 828750302701420570) (lf 8523800679) (lf 8523800679))) (node (node (lf 14295408787) (lf 12483387450) (lf 14295408787) (lf 14295408787)) (node (lf 11363716796102272647188) (lf 954868680159297600) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321755) (lf 7010429357724455305228) (lf 6510321755) (lf 6510321755)) (node (lf 3285391) (lf 8560181050895361425440) (lf 3285391) (lf 3285391))) (node (node (lf 6936696433977169445004) (lf 15436144742) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953575599) (lf 15033172054) (lf 12953575599) (lf 12953575599)) (node (lf 9445746397715736690848) (lf 1044936278015803404) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3309867) (lf 7969786166841337839658) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3162479) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 589864) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333810761) (lf 693635708220506120) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693613) (lf 7969687076654419230742) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695883) (lf 116553870016523) (lf 1695883) (lf 1695883)) (node (lf 846771849111306380) (lf 1026937269984591924) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726248130400632852) (lf 972868784883023880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775456473) (lf 828755800259641370) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563860629) (lf 123154362794056) (lf 14563860629) (lf 14563860629)) (node (lf 16577454231) (lf 116554273030216) (lf 16577454231) (lf 16577454231)) (node (lf 69825498701911) (lf 8559964867118130970636) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260685) (lf 7010555471708161441828) (lf 3260685) (lf 3260685))) (node (node (lf 6375858207) (lf 774704903854850076) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028256) (lf 17046683738) (lf 175926223028256) (lf 175926223028256)) (node (lf 107598678076773038304280612) (lf 6051207677487115059220) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506491) (lf 7674737344151785357360) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1237127) (lf 3539321) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 1144039658134208552) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663117) (lf 738672804676943880) (lf 1663117) (lf 1663117)) (node (lf 974947) (lf 828753600967917590) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 94561490010123) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 15301640244) (lf 16040468655) (lf 16040468655)) (node (lf 47834326425623) (lf 111063023042568) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105533) (lf 8560199061995336056858) (lf 2105533) (lf 2105533))) (node (node (lf 85231410240267290920763402) (lf 1144030862041055243) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104751532957843482) (lf 15033172040) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1144037465621381278) (lf 7674566187574735667212) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3277079) (lf 8560181053094384680996) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293661) (lf 10469572636) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197695649) (lf 139654620758136) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407277777123) (lf 6051252713483388846100) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260743) (lf 936857586492899398) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1400971) (lf 9060024331) (lf 1400971) (lf 1400971)) (node (lf 11611234467) (lf 94564040376364) (lf 11611234467) (lf 11611234467)) (node (lf 14027448523) (lf 101165404733448) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 7674701301061115166742) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 116553870114827) (lf 10403094675) (lf 10403094675)) (node (lf 105564995961004) (lf 116560715481146) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526426865737) (lf 972888576092618760) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153061708850118878) (lf 8560054950105794822176) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10477894764999764770828) (lf 1138778) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953559213) (lf 1008922871206723668) (lf 12953559213) (lf 12953559213)) (node (lf 123710025179345) (lf 7010528436916257636364) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277089) (lf 999900283486847014) (lf 3277089) (lf 3277089))) (node (node (lf 123708011454609) (lf 123155772080156) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161633475) (lf 1103509461987557396) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394278) (lf 8560036929110215540756) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473749) (lf 7674737351848366751806) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 7969930297422576746566) (lf 286725)) (node (lf 3422855203) (lf 136349911810076) (lf 3422855203) (lf 3422855203)) (node (lf 1876181) (lf 134702523793446) (lf 1876181) (lf 1876181)) (node (lf 1908841) (lf 7453277320681902964756) (lf 1908841) (lf 1908841))) (node (node (lf 9887652990688889487364) (lf 1105931) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550758563) (lf 954857685043019820) (lf 12550758563) (lf 12550758563)) (node (lf 14966972619) (lf 738678302235164680) (lf 14966972619) (lf 14966972619)) (node (lf 991349) (lf 8560181045397803286550) (lf 991349) (lf 991349))) (node (node (lf 14161207443) (lf 425995) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 123157785346106) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 999917870841004040) (lf 16711885013) (lf 16711885013)) (node (lf 17249067233) (lf 8560081971703559094304) (lf 17249067233) (lf 17249067233))) (node (node (lf 88521223397525) (lf 1035951068658057312) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244527) (lf 9150593983432754987092) (lf 35738356244527) (lf 35738356244527)) (node (lf 141302345490593) (lf 7305703363693911605260) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162407) (lf 7969885243834116915238) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 1008908577555300392) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007486173379) (lf 747674506507681800) (lf 127007486173379) (lf 127007486173379)) (node (lf 16644907238) (lf 8191291198819703324692) (lf 16644907238) (lf 16644907238))) (node (node (lf 385055) (lf 1116978478555529244) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 136350985551916) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 909817289648668680) (lf 5839167571) (lf 5839167571)) (node (lf 2040055) (lf 6493992588950267789338) (lf 2040055) (lf 2040055))) (node (node (lf 117108525670533) (lf 105559156588555) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819308711) (lf 1026926274868330560) (lf 12819308711) (lf 12819308711)) (node (lf 6241820701) (lf 8191020978444014092300) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 8560262115688654241824) (lf 3514795) (lf 3514795))) (node (node (lf 8117414157133615890572) (lf 16644104312) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325103) (lf 15435874390) (lf 12819325103) (lf 12819325103)) (node (lf 1876195) (lf 7674737324360576057356) (lf 1876195) (lf 1876195)) (node (lf 3244337) (lf 1044936280029069354) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 1035944469373550632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99135754527527676485877768) (lf 101165002031112) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13503584176538181550126) (lf 7305631311597431685142) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695903) (lf 123151745089547) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 704564) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530389) (lf 101166478606344) (lf 119311307530389) (lf 119311307530389)) (node (lf 9445854497302812360888) (lf 8560081968405024210970) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14563942549) (lf 589835) (lf 14563942549) (lf 14563942549)) (node (lf 1107986675349635222) (lf 1144030862041055304) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 69825364451415) (lf 7010456379322219577356) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244303) (lf 8560081973902582349860) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 1026906483658752028) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421873) (lf 126458870415456) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789605) (lf 7969669061156398088212) (lf 15369789605) (lf 15369789605)) (node (lf 3309887) (lf 7969930285327948841008) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9740205138888510980100) (lf 3416479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 57727112224777) (lf 94562832252972) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 891795194289242120) (lf 1695823) (lf 1695823)) (node (lf 1007667) (lf 828759098526138390) (lf 1007667) (lf 1007667))) (node (node (lf 14026940557) (lf 1008900883591462956) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 17046683700) (lf 16040452263) (lf 16040452263)) (node (lf 103367511405016791359471638) (lf 130854232637448) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2089087) (lf 7010501426313609642016) (lf 2089087) (lf 2089087))) (node (node (lf 102814874558611) (lf 126452897726550) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276715) (lf 15435874376) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690018385) (lf 7674584201973245181964) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244315) (lf 828755801064947750) (lf 3244315) (lf 3244315))) (node (node (lf 106113677910173) (lf 8412670146501176623132) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933595480224) (lf 16443179016) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407277777063) (lf 7674566191972782178324) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195211) (lf 936859785516154954) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 8560262136579375169606) (lf 548875)) (node (lf 11476967587) (lf 94562832187432) (lf 11476967587) (lf 11476967587)) (node (lf 125358554235012) (lf 134705745166440) (lf 125358554235012) (lf 125358554235012)) (node (lf 66527500755017) (lf 936849887495585812) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10537279629) (lf 837755296490422283) (lf 10537279629) (lf 10537279629)) (node (lf 26941055131661) (lf 9150539918246993887276) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 891800691847462920) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 8560226081394077073430) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 954865381221548043) (lf 1220629) (lf 1220629)) (node (lf 1532083) (lf 136351925076026) (lf 1532083) (lf 1532083)) (node (lf 52232909840411) (lf 5682263784414951669772) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248821441) (lf 999900283084193824) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914386186389) (lf 1144037459715145824) (lf 103914386186389) (lf 103914386186389)) (node (lf 69823350956063) (lf 126458065109076) (lf 69823350956063) (lf 69823350956063)) (node (lf 123709622460577) (lf 8191147079233580695564) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309863) (lf 8191291208715307974694) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3424613) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 105558888153128) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035941177349128326) (lf 891789696731021320) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040681643) (lf 8560289130689348747284) (lf 16040681643) (lf 16040681643))) (node (node (lf 1187979) (lf 102263909990440) (lf 1187979) (lf 1187979)) (node (lf 103915728511141) (lf 5771952180) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839151123) (lf 765703198936973320) (lf 5839151123) (lf 5839151123)) (node (lf 2039929) (lf 828753601236353050) (lf 2039929) (lf 2039929))) (node (node (lf 10256777031044682629126) (lf 1035933476740448320) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16577405095) (lf 8412724209487914467392) (lf 16577405095) (lf 16577405095)) (node (lf 1810645) (lf 6124994649384040972300) (lf 1810645) (lf 1810645)) (node (lf 3227913) (lf 7674593222366639472676) (lf 3227913) (lf 3227913))) (node (node (lf 4228128799) (lf 774704900767809564) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866527) (lf 17046683734) (lf 140200551866527) (lf 140200551866527)) (node (lf 15504007363) (lf 8191264172823892541452) (lf 15504007363) (lf 15504007363)) (node (lf 3424565) (lf 909828291610361904) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 127005338427555) (lf 704552) (lf 127005338427555) (lf 127005338427555)) (node (lf 12175256455500754599946) (lf 936830091722391560) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911023) (lf 8560009908611962896406) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957193) (lf 1105960) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 737332) (lf 7449468971) (lf 7449468971)) (node (lf 14564368533) (lf 891809487940616200) (lf 14564368533) (lf 14564368533)) (node (lf 1007707) (lf 999900282681540634) (lf 1007707) (lf 1007707))) (node (node (lf 118757994446996) (lf 116554004594699) (lf 118757994446996) (lf 118757994446996)) (node (lf 16711688377) (lf 136347495612488) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424395685918) (lf 8781343810401557757964) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178773) (lf 999900283352629284) (lf 3178773) (lf 3178773))) (node (node (lf 14966579351) (lf 864776896402423836) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744817) (lf 126459138850916) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029942616135) (lf 6125012668180596998164) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440961) (lf 891817192172601406) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138699) (lf 3539325) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 1116987273641361452) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 999881586956746760) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 8191147084731138834454) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 936845490254913676) (lf 11543830572) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 35737416605737) (lf 102260353335354) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106603593) (lf 909835981346619400) (lf 48934106603593) (lf 48934106603593)) (node (lf 14093884496544902398014) (lf 828753601639006240) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 837755303000948874) (lf 136348502523990) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 855787295844221082) (lf 1144050653250650184) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12986944728738600517712) (lf 7305658327697637818380) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391773) (lf 7969786164642314584102) (lf 3391773) (lf 3391773))) (node (node (lf 10805813393) (lf 10469687324) (lf 10805813393) (lf 10805813393)) (node (lf 1630403) (lf 1103463281961631756) (lf 1630403) (lf 1630403)) (node (lf 131407143526599) (lf 6493992585651732906004) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178833) (lf 1044949475108126800) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 8191327260602071187536) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1116987273641295912) (lf 12013854883) (lf 12013854883)) (node (lf 47834058006599) (lf 1103509466014089296) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500738601) (lf 7453376399873705295892) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11610988677) (lf 85767678558219) (lf 11610988677) (lf 11610988677)) (node (lf 59926672416805) (lf 11543461932) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396644407632502259728) (lf 999887084514967560) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523817079) (lf 6051252716781923729434) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182836931262867980292) (lf 1026922978950807610) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550824083) (lf 12885491776) (lf 12550824083) (lf 12550824083)) (node (lf 104576584816600607743361050) (lf 6272559594774731063308) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195139) (lf 7674737335355692335136) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638221) (lf 15301959780) (lf 103914654638221) (lf 103914654638221)) (node (lf 11732696719070832476190) (lf 125351037190230) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 8302034753247350751392) (lf 936849886958714892) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195179) (lf 8560289140584953397286) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869642914) (lf 5771952168) (lf 125355869642914) (lf 125355869642914)) (node (lf 57730333745223) (lf 999876089398525960) (lf 57730333745223) (lf 57730333745223)) (node (lf 15973564586) (lf 7010456384819777716246) (lf 15973564586) (lf 15973564586))) (node (node (lf 1695889) (lf 9060286504) (lf 1695889) (lf 1695889)) (node (lf 846773498580123812) (lf 136347495497780) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1744981) (lf 891803990382395400) (lf 1744981) (lf 1744981)) (node (lf 1693419988130267224) (lf 7969741122048971030554) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1302679) (lf 116557292929096) (lf 1302679) (lf 1302679)) (node (lf 12013854871) (lf 9371972915721065496640) (lf 12013854871) (lf 12013854871)) (node (lf 53332690034775) (lf 7674521151578461880332) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 828755800930730020) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 10469310492) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 15301640282) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 8781587004781436207116) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 1044936280431722544) (lf 3359035) (lf 3359035)))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 15033172008) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832771275) (lf 1071938082556772360) (lf 14832771275) (lf 14832771275)) (node (lf 140203773452463) (lf 7674584207470803320854) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2214731785) (lf 136348770959400) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 1117015860944044084) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 1044931877552914440) (lf 52232775720983) (lf 52232775720983)) (node (lf 1711434936395595868) (lf 8191246166121964421146) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1269787) (lf 14228185172) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 136347495645256) (lf 34638576050203) (lf 34638576050203)) (node (lf 139653010940110) (lf 828750301761896460) (lf 139653010940110) (lf 139653010940110)) (node (lf 3162391) (lf 7674737337554715590692) (lf 3162391) (lf 3162391))) (node (node (lf 53328528793629) (lf 85767678918684) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557105825) (lf 136354877866086) (lf 106115557105825) (lf 106115557105825)) (node (lf 108203214782563847118798918) (lf 7674539170375017906196) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162439) (lf 999903583229689918) (lf 3162439) (lf 3162439)))) (node (node (node (lf 614411) (lf 3441023) (lf 614411) (lf 614411)) (node (lf 96218878664867) (lf 105564659515436) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989319) (lf 747682203089190920) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 972878684648833046) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 9060286516) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 954865381355978810) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882121) (lf 1044943972181000200) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204310388927) (lf 8560036935707285307424) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143888236557) (lf 123151745499147) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559227) (lf 14227783764) (lf 12953559227) (lf 12953559227)) (node (lf 123710025212121) (lf 8191102043237306908684) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178785) (lf 909828290939273254) (lf 3178785) (lf 3178785))) (node (node (lf 123705863938193) (lf 10469720092) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624729795) (lf 1103490769752735756) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 828753600833699860) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375445) (lf 1071975470918910040) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 426024) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 675616911396012040) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093924) (lf 8560181044298291658772) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 385041) (lf 1026906483658555399) (lf 385041) (lf 385041)) (node (lf 11068532857727317475340) (lf 125355869110316) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15101206735) (lf 792723697592205320) (lf 15101206735) (lf 15101206735)) (node (lf 8523800663) (lf 7010483408616565243930) (lf 8523800663) (lf 8523800663))) (node (node (lf 117108525670547) (lf 1116994971229945914) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387172460461588500) (lf 116561118134336) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241869909) (lf 7305577262904345001996) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 7674755349754201849888) (lf 3318163) (lf 3318163))) (node (node (lf 8117288054694580748428) (lf 15435874315) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953575583) (lf 1117015860944044118) (lf 12953575583) (lf 12953575583)) (node (lf 9445746396616225063072) (lf 7453340366678639755276) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3391789) (lf 891813892698193962) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483101701) (lf 3260783) (lf 2483101701) (lf 2483101701)) (node (lf 125355869642884) (lf 136347495497768) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852041) (lf 720657306387382280) (lf 48933703852041) (lf 48933703852041)) (node (lf 200118431940652) (lf 6051252714582900473878) (lf 200118431940652) (lf 200118431940652))) (node (node (lf 1302663) (lf 9060401192) (lf 1302663) (lf 1302663)) (node (lf 846773498580074636) (lf 14227767348) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12544308436063486623764) (lf 999890383049900040) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141303956185305) (lf 7453250302382673575962) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12416458903) (lf 125353654517832) (lf 12416458903) (lf 12416458903)) (node (lf 16577257623) (lf 1008922871206674504) (lf 16577257623) (lf 16577257623)) (node (lf 53332690001951) (lf 6051225687487578062860) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293453) (lf 7305703376888051138596) (lf 3293453) (lf 3293453))) (node (node (lf 10805829787) (lf 8412490002516081475612) (lf 10805829787) (lf 10805829787)) (node (lf 1441187619047604256) (lf 8486529217773582450784) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13134604255219359170596) (lf 6124994653782087483412) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3522875) (lf 7969885249331675054128) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 57727649128487) (lf 15435874344) (lf 57727649128487) (lf 57727649128487)) (node (lf 1810641) (lf 747680004065902600) (lf 1810641) (lf 1810641)) (node (lf 974931) (lf 7305658333195195957270) (lf 974931) (lf 974931))) (node (node (lf 5436088337) (lf 94567328710700) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 1117018059967332404) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 114361557975048) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007261) (lf 6125057710773940551712) (lf 2007261) (lf 2007261))) (node (node (lf 85232590831888008332066826) (lf 9060434006) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11585104749883086422042) (lf 1117015860944044104) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1144037465621381278) (lf 8191075021639542636556) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3293463) (lf 7969930278730879074340) (lf 3293463) (lf 3293463))) (node (node (lf 10625612834976808796176) (lf 1144000075715379228) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 141300197630113) (lf 134699569741832) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608643271) (lf 6125039689778361270292) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293511) (lf 972886383511928902) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1663115) (lf 94567060045835) (lf 1663115) (lf 1663115)) (node (lf 12550774955) (lf 1008900880974020652) (lf 12550774955) (lf 12550774955)) (node (lf 14027448519) (lf 891797393312530440) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 7453376400973216923670) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 5771788299) (lf 12013707411) (lf 12013707411)) (node (lf 97318457409680) (lf 1026922976333447226) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769417) (lf 1044946171204288520) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153061708850118846) (lf 828759099197227040) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10478164982626875818004) (lf 136348502523994) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953559197) (lf 1026937269984641108) (lf 12953559197) (lf 12953559197)) (node (lf 141302345490649) (lf 7453250294686092181516) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326241) (lf 1044936279760633894) (lf 3326241) (lf 3326241))) (node (node (lf 8265006124671624773776) (lf 9371954881531346681884) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235375299) (lf 1103490770423824406) (lf 15235375299) (lf 15235375299)) (node (lf 8781695141208057757862) (lf 7305676346494193844244) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490133) (lf 7969885257028256448574) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 8191291226307494019142) (lf 548869)) (node (lf 6644080675) (lf 139648446742556) (lf 6644080675) (lf 6644080675)) (node (lf 1745029) (lf 108864000139334) (lf 1745029) (lf 1745029)) (node (lf 66527500755045) (lf 7674638249566820237332) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9887652997285959254020) (lf 85770966990876) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 6862972516324592599178) (lf 8265096202707324796972) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 747685501624123400) (lf 16040714443) (lf 16040714443)) (node (lf 958565) (lf 7674755344256643710998) (lf 958565) (lf 958565))) (node (node (lf 12013756563) (lf 1138740) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 125356808634426) (lf 3959857203) (lf 3959857203)) (node (lf 16711950553) (lf 1044953867785797640) (lf 16711950553) (lf 16711950553)) (node (lf 17249067201) (lf 891813892027105312) (lf 17249067201) (lf 17249067201))) (node (node (lf 88521223397517) (lf 15033491552) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244511) (lf 125358553464916) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709890961617) (lf 7453277316283856453644) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211559) (lf 8191246172719034187814) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 12482723880) (lf 55528357437477) (lf 55528357437477)) (node (lf 113263053914246) (lf 765688905285599240) (lf 113263053914246) (lf 113263053914246)) (node (lf 16644907236) (lf 8560226080294565445652) (lf 16644907236) (lf 16644907236))) (node (node (lf 647199) (lf 94567060045864) (lf 647199) (lf 647199)) (node (lf 103915460059301) (lf 12482723892) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107603027) (lf 936838887815544840) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 7305649328194964455450) (lf 17114783975) (lf 17114783975))) (node (node (lf 954848892909928580) (lf 1008911878707740736) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819308695) (lf 12885606464) (lf 12819308695) (lf 12819308695)) (node (lf 15101305045) (lf 8559955859918876213260) (lf 15101305045) (lf 15101305045)) (node (lf 3383707) (lf 6494001601647080685604) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 16643981323) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 1117019159478976598) (lf 12819325087) (lf 12819325087)) (node (lf 15369789635) (lf 7969885229540465754124) (lf 15369789635) (lf 15369789635)) (node (lf 3309873) (lf 7674737340853250474026) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074117765) (lf 3359091) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794660253702) (lf 14227767336) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12101532535098593320968) (lf 855765297221763080) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 13503584176538181550126) (lf 7674566193072293806102) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695919) (lf 125353654517800) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 139646433148980) (lf 7449485359) (lf 7449485359)) (node (lf 14832804051) (lf 891806189405683720) (lf 14832804051) (lf 14832804051)) (node (lf 9445854497302812229816) (lf 891813891624452122) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14564139157) (lf 1138760) (lf 14564139157) (lf 14564139157)) (node (lf 1107989974287171734) (lf 6040502344) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825364451407) (lf 7305604284502109274124) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260687) (lf 891813892295540772) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 10469408796) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 136354475212896) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241445) (lf 8191029990041315360788) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 8560226095687728234544) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 94564040212524) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465227) (lf 909809593067159560) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 7305703369191469744150) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 1026915282369413164) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 1144050653250650164) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215052822) (lf 891817184522125320) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826438225983) (lf 7305649331493499338784) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6862900449933387776138) (lf 1106006) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276699) (lf 1117019159478976584) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690018337) (lf 8560027917512914272268) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277083) (lf 828759099599880230) (lf 3277083) (lf 3277083))) (node (node (lf 123705863954589) (lf 116558702215196) (lf 123705863954589) (lf 123705863954589)) (node (lf 9445602264933327044768) (lf 134703462531080) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 135805324288199) (lf 8191075026037589147668) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244363) (lf 1044946176573243466) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 8560289158177139441734) (lf 286739)) (node (lf 12013838499) (lf 94564040146984) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 1103496271203270726) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 999900282278887444) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11611021453) (lf 85770967253020) (lf 11611021453) (lf 11611021453)) (node (lf 24741897609229) (lf 1008900880974135340) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 909815090625380360) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 8191327228716233981974) (lf 2007269) (lf 2007269))) (node (node (lf 29139004465171) (lf 102263641784378) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466531) (lf 139650460008506) (lf 1466531) (lf 1466531)) (node (lf 104576584825608357357961290) (lf 5903624713299868942348) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1157564758855778496) (lf 1044936279357980704) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 103914386186381) (lf 1144037459110920203) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823216705567) (lf 136353669906516) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345441441) (lf 8560081960708442816524) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326247) (lf 8560226090190170095654) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 12885426216) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852103) (lf 909804095508938760) (lf 48933703852103) (lf 48933703852103)) (node (lf 15235375275) (lf 5903651740395191353366) (lf 15235375275) (lf 15235375275))) (node (node (lf 1187975) (lf 105562176487464) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 6040387636) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 792724797103849480) (lf 14295916739) (lf 14295916739)) (node (lf 13872496543863466164312) (lf 7305658335394219212826) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1252047977422446598) (lf 12885426187) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 16577405079) (lf 9150593972437638709312) (lf 16577405079) (lf 16577405079)) (node (lf 14832803997) (lf 6493929530858903093260) (lf 14832803997) (lf 14832803997)) (node (lf 3260681) (lf 7969741127546529169444) (lf 3260681) (lf 3260681))) (node (node (lf 6375612447) (lf 85765396955164) (lf 6375612447) (lf 6375612447)) (node (lf 17114325167) (lf 1144050653250650198) (lf 17114325167) (lf 17114325167)) (node (lf 15504007331) (lf 8781559983183671934988) (lf 15504007331) (lf 15504007331)) (node (lf 3473717) (lf 936849889374634032) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1351813) (lf 3375481) (lf 1351813) (lf 1351813)) (node (lf 15503515811) (lf 737320) (lf 15503515811) (lf 15503515811)) (node (lf 1695947) (lf 972858889278226440) (lf 1695947) (lf 1695947)) (node (lf 17114718415) (lf 6493992586751244533782) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731789) (lf 327691) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 139646433181748) (lf 4228243495) (lf 4228243495)) (node (lf 14832803989) (lf 909823886718533640) (lf 14832803989) (lf 14832803989)) (node (lf 1007675) (lf 7453340374375221149722) (lf 1007675) (lf 1007675))) (node (node (lf 118759605059732) (lf 116554273030155) (lf 118759605059732) (lf 118759605059732)) (node (lf 2039993) (lf 139646433149000) (lf 2039993) (lf 2039993)) (node (lf 105785658223678075989245982) (lf 6051252709085342334988) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195157) (lf 1044936279626416164) (lf 3195157) (lf 3195157))) (node (node (lf 14966841503) (lf 8412580074508629049372) (lf 14966841503) (lf 14966841503)) (node (lf 141300197744801) (lf 9371981942711529554020) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029942616103) (lf 828747003763834900) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506497) (lf 909831590682116158) (lf 3506497) (lf 3506497)))) (node (node (node (lf 106507) (lf 3359103) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 1144008871808237612) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 1044917583901540360) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 891813891356016662) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 11543085067) (lf 1204243) (lf 1204243)) (node (lf 91880723694654925561987088) (lf 1008908577555415098) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426882133) (lf 936857579513495560) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304358953199) (lf 7305658338692754096160) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 837756402512576650) (lf 139647037456470) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 855787295844155546) (lf 116554273046612) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12986944728738600517664) (lf 7453232280287582666764) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440925) (lf 8560081975002093977638) (lf 3440925) (lf 3440925))) (node (node (lf 12953329821) (lf 1144000075715493916) (lf 12953329821) (lf 12953329821)) (node (lf 1663171) (lf 666609718919331852) (lf 1663171) (lf 1663171)) (node (lf 131407143526567) (lf 7305649324896429572116) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211601) (lf 1071971072872398928) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 8560262142076933308496) (lf 1106053)) (node (lf 15235080355) (lf 1144008871808172072) (lf 15235080355) (lf 15235080355)) (node (lf 56630151028807) (lf 1103509466550960216) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731139051561) (lf 7674737328758622568468) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 11611119757) (lf 85767946993675) (lf 11611119757) (lf 11611119757)) (node (lf 59926672416781) (lf 8412724198492798189612) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513254010252492816) (lf 1044923081459761160) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147495) (lf 6125039693076896153626) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981046450943836164) (lf 1035930178205564986) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387172460461703204) (lf 1116998268757803072) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 104576584825607806998102042) (lf 6493920523659648335884) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227907) (lf 7969885240535582031904) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682637) (lf 1117018061242564708) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575611) (lf 737366) (lf 12953575611) (lf 12953575611)) (node (lf 9445746397716005191840) (lf 972878683977744396) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244331) (lf 828759099868315690) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 123151745351720) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 1044912086343319560) (lf 48933166964745) (lf 48933166964745)) (node (lf 15168258218) (lf 7305604289999667413014) (lf 15168258218) (lf 15168258218))) (node (node (lf 1302667) (lf 9328721960) (lf 1302667) (lf 1302667)) (node (lf 792728653582860428) (lf 116554273030196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972369429) (lf 909818389160312840) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303956299993) (lf 8560036932408750424090) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10671546515) (lf 9060401224) (lf 10671546515) (lf 10671546515)) (node (lf 12819161239) (lf 136352327729216) (lf 12819161239) (lf 12819161239)) (node (lf 69825498701915) (lf 7969669056758351577100) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 7305676355290286866468) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 774704901304713244) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 15435874394) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930162520101) (lf 8191327223218675843084) (lf 59930162520101) (lf 59930162520101)) (node (lf 3391803) (lf 1071957878195994672) (lf 3391803) (lf 3391803)))) (node (node (node (lf 319495) (lf 3473785) (lf 319495) (lf 319495)) (node (lf 22542605918217) (lf 15301640232) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027415693) (lf 693636807732150280) (lf 14027415693) (lf 14027415693)) (node (lf 1144045712428351662) (lf 7969732112650693017622) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3288473609) (lf 139647037456424) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 1144037459110920244) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 104465953177608) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105589) (lf 7969903251635556663322) (lf 2105589) (lf 2105589))) (node (node (lf 50029859676187) (lf 14227767307) (lf 50029859676187) (lf 50029859676187)) (node (lf 11585104751532957909034) (lf 139646433181768) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123160269275294) (lf 7010483400919983849484) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211543) (lf 7969885242734605287460) (lf 3211543) (lf 3211543))) (node (node (lf 35736342732817) (lf 85767947354140) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115288670369) (lf 139653412798566) (lf 106115288670369) (lf 106115288670369)) (node (lf 108203214782563847118798886) (lf 8191048004439824875540) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211591) (lf 1044939579503476798) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155211) (lf 3506559) (lf 1155211) (lf 1155211)) (node (lf 11745468587) (lf 954857684640268332) (lf 11745468587) (lf 11745468587)) (node (lf 7449731143) (lf 765696601867108360) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 999900282413105174) (lf 2023651) (lf 2023651))) (node (node (lf 5570224147) (lf 4832264203) (lf 5570224147) (lf 5570224147)) (node (lf 106114751766673) (lf 8265096210403906191418) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332425) (lf 1071965570347876360) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310257855) (lf 828755800662294560) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 15944730714125) (lf 737287) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107373) (lf 1117009263874195540) (lf 12685107373) (lf 12685107373)) (node (lf 123710025212113) (lf 8560036924712169029644) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211553) (lf 936849888703545382) (lf 3211553) (lf 3211553))) (node (node (lf 15100813457) (lf 1144000075715526684) (lf 15100813457) (lf 15100813457)) (node (lf 14161600707) (lf 1103509461450686476) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 7305658332095684329492) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391829) (lf 1044957171689521246) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 136347495333928) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 693631310173929480) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136355080093924) (lf 7674755343157132083220) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 647185) (lf 10470088732) (lf 647185) (lf 647185)) (node (lf 11068532859376786243596) (lf 9150611975841031946284) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15101206673) (lf 101166075904008) (lf 15101206673) (lf 15101206673)) (node (lf 7986798679) (lf 7305631313796454940698) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537312389) (lf 1144016568389681163) (lf 10537312389) (lf 10537312389)) (node (lf 12819308723) (lf 9371900858127027437632) (lf 12819308723) (lf 12819308723)) (node (lf 6241869853) (lf 7453151215494289850380) (lf 6241869853) (lf 6241869853)) (node (lf 3326211) (lf 7969930276531855818784) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615939732) (lf 1117019160485757030) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17114341567) (lf 1035953265466703958) (lf 17114341567) (lf 17114341567)) (node (lf 1859683) (lf 7674701295563557027852) (lf 1859683) (lf 1859683)) (node (lf 3506477) (lf 909828291207708714) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 116554004594728) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 738671705165299720) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 6125039690877872898070) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 5771689995) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 1117009263874179124) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879316) (lf 1044926379994693640) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303956185273) (lf 7305703371390492999706) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14563942551) (lf 126452897726536) (lf 14563942551) (lf 14563942551)) (node (lf 855785096216887446) (lf 1026937269984591944) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 69825498701903) (lf 6125012663782550487052) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326221) (lf 7453277329477995986980) (lf 3326221) (lf 3326221))) (node (node (lf 10805829783) (lf 94568469331996) (lf 10805829783) (lf 10805829783)) (node (lf 1441187619047604256) (lf 125359358771296) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13134604257418382426148) (lf 6493929535256949604372) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3211583) (lf 8191246178216592326704) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 57727112241161) (lf 1144040757645852712) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712269) (lf 765694402843820040) (lf 1712269) (lf 1712269)) (node (lf 974899) (lf 7674593214670058078230) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 954857684640038923) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 1144039658134208564) (lf 12819226795) (lf 12819226795)) (node (lf 65426780905495) (lf 118759604551688) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007229) (lf 6272631663363885400096) (lf 2007229) (lf 2007229))) (node (node (lf 85232590957989897410068490) (lf 6040502283) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105016045559979) (lf 1144037459110920264) (lf 105016045559979) (lf 105016045559979)) (node (lf 139652943691934) (lf 6125057699778824273932) (lf 139652943691934) (lf 139652943691934)) (node (lf 3326231) (lf 8560226089090658467876) (lf 3326231) (lf 3326231))) (node (node (lf 10625756950164884652048) (lf 954848888681562140) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7121298999747529801888) (lf 81371712356360) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108608643239) (lf 828750302298767380) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342663) (lf 999907981276201030) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1155085) (lf 105562176487435) (lf 1155085) (lf 1155085)) (node (lf 102816082649251) (lf 11543314476) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966989007) (lf 909811792090447880) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 7674737329858134196246) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 6040223755) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544912) (lf 12482953274) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12691792317210438565960) (lf 972891874627551240) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1153061708849987774) (lf 7305703374689027883040) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10478164982626875817996) (lf 139646433181707) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12684992669) (lf 14227816532) (lf 12684992669) (lf 12684992669)) (node (lf 123710025179297) (lf 8191120057635816423436) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195173) (lf 1071957877524906022) (lf 3195173) (lf 3195173))) (node (node (lf 1335331) (lf 125354795368476) (lf 1335331) (lf 1335331)) (node (lf 1745091) (lf 1103490770692259866) (lf 1745091) (lf 1745091)) (node (lf 9076843046387410583718) (lf 7674611227969055965204) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539285) (lf 8560181067388035842110) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p34139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e5e88d8796a317035c237918aa333119c02983eb2331466e0299199886610728cbc0ab0e8a446c03351958b1a12828c9c00700c91d2e3a580aaa323014c096518f8162030c17e518da2361fc28c5c2670872442e029910aa31302ac3a3883f0f860e428c3c0ab0e8e20fc3e18394a30b137487d51838e8202aa8c0c355072945fe11e824490932194424866ca2fb014c12b803d00c545ee88d87a4a2f3435c035517781aa096c161878ca2eb0edc17950e3834e02c406186e707260ed4180478d80a6440c40d878d0486003c00290e2a207014c398875d220545ce3738392a2e320fc3e1516f85120be28b6c7590ec943b600a80ab21da1c523cdc81b0f3545ae06384a0a08f15a42359046a2d31fb424d47df8f8e1f7a8b3c3c706011e163c280aaa2cb011c1549163841a08ca3a1c7430155411e055849b208e1d028b0c0e305f1457e88e81dca2bb014c066808100ca456e88d8738a2b303d4095426f86aa09ba8abc51b095214d42885155838e0b641d95145818645128a9c07304dd44ce3429132a2a30bb41e0514f87120ee28a6c10d09d205328a5c8730f6f21943db514980a603540d581dd0256451e3ac87788f3320fc3cc514581620c0289cc0e32271450e0738300884f017c23e83ed084d450607182af05f144fe16b8300a27b17ac81f511180ee038c1579110a277214c3e6471d8e3a1fca89cc2af05f944de36a885110ca218a3c8c8450f211c9639287fca26b42342b751338d2a1ac2898c873101f2194407485390aa214a897c74901554216403882710ed1fde43287f68f6b1a2c18383188f271e4c84282ee8e4f1c9c3da46ed8d3a14ec376512d860e0c5a437c87110de430a895c0f521f544a624080c8a24f171c11b512580ae1d1c3c580ab0c820922891c2710f2b02ac8768794a24321743c9511f8412174c1244789909a1e2288ec77922372134396511380ae096c889511980aa04aa87dc055015643ec098511790e21ed288ac68b062e430435847a38f2a1e8c17851138076018a39bc85f0e6d1e863d082f0a223011c04c471981561d1438c8789048d443e42f8794a20f015c88350f9835205d405580830f0b1d0442e87348e431f7c38ec0ab0e421d2a389c7850f1a1c4c38e87290fba43e2886c7450155442e05587410e8a1c4c38c87290fb243e687c8066a21321343ec510784120912882c3eb09ba108a881c063000604aa3d1c85f0f45440603e847b019143fe87d80aaa1fb1c6c0554759909a1d6287dc759109a1d1238dc71b0e8d1e9e38e87a6a1f3001c20e475590ba1d5287bc22914d543d602a803d01aa43ce03190d78156435c394475b907e1d9a38dc71b0eb604aa86fd0df0f0943c60d8812aa1df21743c2476390be1d8a3eac85d0fa943b642f8742a1d70f2c1d950e98eea077a873c0ab21ae1dd20b5c07902d543963ad883f0f15438e095806321c31d5486fc85d0e511d3e42f874ea1bb1c743c6423d8f1a02ac38e8748846b08d400e823c82df01e40b750db8412090a0b7c10102dd436617787a181561e8486bc85d0e81435602e82e30416094a869c6950dd6408435750d180be0fb421550cf803e00cc119486190c21b52866c07902dd408e34a9022a19703141d950c9842a085c341509586fa14c484a47258e4a2162863c6910dc543160ac817ca1871a543d6509fa13e1ed2860c8510f5721943d550bf85d20ee285ec69f0832138285dc0c70ab942e6352868d0e160d3436350b7a0de00d2393c7270f9142d62b78689094a208c3fc84baa1671fdc4328820a163076c1dd47ad8d961bb2391c7ad07761c8c3e650af90de21c43d450ad863241c636a90710f591ace34286b29097212c33650ab8ede1fe642a87f8901b2034438876aa1531a8437e50a79026209c3dd50a58fea428e438880ca143203484fc871109d42763fa880190e2200284dc76f213321543d650978a6202340fa81a0a12b07cc04681a0a1270df4371509185be0a1a847c56d211b214c42a8822a1171c0c36250898d1213b425284b8841f083c1068370a10f421c67f843119e1421e21d8d03086a33ba842c85d0f41420e1bb8370a10302c405a8556a0ff1c1c83ec37b0dc510ee21d842f19e941ee02f8426a0f31f6c83bc83f0eb510a621485e78bba179c34150758176030401a50738d0e170436a882d20e32154433506f841e0844341506d80be120c213506b8d421552834caa506ee2c32833c48d0191419607f84b2a0c714a4231506188fe417e0e18556a0bb1a8c364505b88ce126282cc031024d415e05780bd03f9415634686a10d8d414e23f84a0a0a30c04827c0c303f9413607382fea097039c824c3d70601411e42e87eca08b1a84353861ca0870b6c32b45898b22162437150418b0215dc371503f88fa156602f83ed085115562ac80c50aa940f60e18583207711fc2ad503988fa109a339c673206f14c481ac37f0dc540ce29886e2a063143c36a880d10e22182817c213050d40b634286b10b762144415c865105540ae29486e2a0531b342a3851708e61ba2813c51b0a21409607f8109033d408e35886eb2043213c80fc87110dd4076084816896532ca45c18b2f89de2e6a594c4f309f22dd2591c4af096200d2589c51b0d9a14d4254850e96232c4427984f516252c4658884fd16452c5e5948b2f09e22c5a357c6850d5d) (ReplayFast.packedGroup 6 0x473291fc2d9228548f62c181fca4770f2c18052398a5a1b8a91bc30d06e148d61e382d9060148ce16c81cf2389419e0e79066a463195c917c5ab0c6d48b60ef922b810648a639b8776a44f45dc2065215891a4852912c4890859488e16185cf0c85419e1739066a44312242ac521f8b4a18da90ec7510e71486e3a78116a23b44740ef521987da485e244907aa42b1be48f952138072018a908c30706ad483e0ef87790eb204aa906c52d09a1482e0198238a4131f2c1dc5207a1de436a902c5e30859480e09690e5049148062e386c10c4d47fe15986e2a3fb172c31251fb87da41ea8fcc8270e961ca43ef8067000e106a8fbc12d0eaa1d328fac4dd025943a641390e8a3e70b9c32b51f18af612828f7c171024d47b60128232a3d71e9c17951e98df2157a3b3c15b0ece09ca8f3c48b0ab1447e06b843d223d479639490ef0485478e17391e1891603228efc04701c20acc0ca8098a3bb1be42ae51c78b8e10328dac75521e146b607a81a923531ce43ac9118a34302048cdc7392236018a8c8c3ed0819462e3cd82708f2701cc14582030f25460e36a87d1077545fe29481fca2ef0fcc1f88682a2eb0a2404c515d80c6449687090f0a23f11b424b50558e064152882c7290f7f1d5488c47a385820a2c10187a304e10d1e88787be867f0cfc33d8346826306ec098479385821e4a3c2c06f0f0943e602b917e8e33015c38c50f585a24492869c0cf21f110a602f8428a0b3013482c508780ea462a828c46f23691c4e02c8712a04f06ac87a426f80e609ba811c2c522e92c5e23c91ac96230b3c8d4487180b2447a436c471220921ae037915c90d31b2c81148678c0a421a432c0e720a1217e5888b16825706ac095485d80be471a42ac1ab232121360d59176909711a48cd484780de4682422c04b0465210e36590d2887710f421d406780a6019a031c05300c501a6029806880cb014c032406b80a601aa28bc6cd0a2d144e36685128a1f1b3428745bd8d0e16f22dfc6870b7d056e038815a8487015c121408580de0212043c06f010d09c6039827082bb01c40ae415f80e2057a20fc059083d107602c841c810301bc040444b80ea112a20dc0590835108e02c842288430164210424980ae0922122c0570489091e02b8246825b0154096412f80aa04ba041c06f01050c6e345831a86331a2c18c431d8d160c7225ec6890979130634484c0897f1a2425f44bb8d1212ea18bc68b062d09ce0398272889b01d422646b18d0a1ac2374c6cb0dd10d5e36783568a2b1b3428a45118d9a1442420c6cd204d0d76367835c86b71b3c1ad43598d9e0d6235ac6850d6912e634484b88dd71b2c37545c18d0e17022dcc6870b7116ee34385ba90772154425483590aa20d2402c855100920b642a882c906f2194423479d90ca1e723b6c8650ed91c5e42687168f0321343c04751909a1d42413c85d23051c4642e87108fc7217441d47d390ba1f8a3e8c7d30fa11ef63e987bc8f671f4c3d947738fa61dca412c8271049204e4138812900f209c40347fd904e1ff23b8c8270ee120be42288368fc321143f047c7908a20ba336c8710cd918f63e3863c907f1f1c421481d8f8e20723f9c7c70fe5206e40d88408f07206c3c14819907e2062405c83f10151dee41f877a8e2b217c38a477f90be1dfa36ac86d0da9218e43586d4908f218c36a483990d21b5238fc8670da919b6423866c8c7b20e431e40158e3e005238bc71700291c5638a80148e231c4400a515f81aa014c8af51db86aa06cc1658390a1b7015c86d50f181ea015487851138352444a896c68b2259455e36691568ddb1b2c376509180f64242845c68d21154176346905ca073017c81c45c98d1e1722129c05d04a50a1e03d8286a05f01ec81746c38d1a1b0a268c69109a1026603b80988d8b1a3436246c98d1a1b22363c68d0d8d407603c901c82d301e40b4416780f2059a0b6c07902d910ae02f842aa0db0fd483651878e0a1b8a3c9c79304e1457e8af8062a2b30a24119511380e203cc0b9815a8f4b16c401a472d8e5a21343d29174833b035c889419b833a1b840cd5147858a036c1db82eea0c306cc2a3914703b9151e0d9805722b1150e2c19060872b1fb424c41318a8643ec09885470eba0f9c1ca45438a8a150c8c3442d80be10b28ecc57f0f33070c2ae47678f321d9a3e2d10307cf206c3e243df87ce1b6c1ef47eb8f8e1faa3b0c85d0ec1475e03780d105260104040412b81e204aa8eac2bb23a7038c18051d186960c028e7c079039247128e6c1bf01911f0e10582388f2b02c405a855e8e8f1e5413940ab81561d1c41f87c30725472e2b081e0a3931d1c05551c781d611f406451c581d6470e23f80c88f0b1e1404251c185b60c023a9c83f0ea51c6e02980ab00a61c6a8dfc28905e146f61db81dca377096c3c651b980e643ea8dbc7d50e5146d602980750e4246628c2c0f5036246123a4c0ab0e92206c42086e70c8946ce8a381e0a1b70b2486d51b181d646ba3f2c85f0fc946be03d82d501911d0602980ab0e8221743948067000a45fa8d6c6e70a9d464e02991928fb3014c8d6474581561d043a2885d109a1ca43ec91ad80ca001c20d51ab80ba0b5c06451a9836601c489551a7816a031c17e51a58af6156a8d1c48d0abd468601c8084a33f02ac3a4881b108219128cec0b50601)) (q (ReplayFast.packedGroup 6 0x4ef67f593bb818202bc25053b980ba016c1cf833e8fb31cbc3ed84330fb149e60d69278a76f0b0c87c47138e2609129dac67d0d0208729d9c30d27630ddc1b653af84024eb61688244a75741d421653a9891610b29d3ceef08663bc29d2cf0504b63bd29d1c0e7079607f42bf814ea7431aa437e47e98896190c40d87e8a73f02649cec3792065057e286815ea73706c407a812ca73301540dc912ea72f03840c3809887fb0ff43415393815e02b41f7804d00694e461648248a5a306dc09652a7a54e1ad2863c18d25a1429e0fd849f0b3125ae1bf81a124ea03ec866465d8d322e5c34b8699174a1c1432f86930cba4e441c183af07620ea457f896b272614cc37c90c7214d4e562248638a14f16ac32f865d24ee18cc224826d0a1e429c1ab50c78a3214748638b74a7271c14349939292d71c144b593938c921bea4b5c6e1070625ac4b387050a66154437c80c90b5649dc319844904da0d5c3dd88130a2e143c0aa81590a3a27b45ba81e7011a066c24f84cd0b394e4634c86930d2e2e94382938f8c921bf2971c37525c54e3602d81f90299203602e8253005603220bfc80d02fd4e2e1ba86e2a7131a9c37d507d8e1a41f29aac65d0cbe4d529c3c52b0b314d3e354839f269d4e1634a86aea5ab148496a53838b4a09dc31953818db2113c231537f8a3614dc287537d86fe025c15c50ab830642ac25f522f80fa01ec91750718d1641c29bdc6a326f31c2c36253778e1614143635263a4c6019a9bac68509fa148c94d53738d424dc628386c6a6df0a4c6bc536d844e17029b5c3eb21d94c1e983856ea6d301f403d921f005a006420653678a62118a9b2c63f0dd5373e6ef8dcf02ea34629b1c8510f561ed29b0c077003201ec015823905754d7e03b807b05714d762dd935b8f8e1eba9accddb02ea34424cac8d10c2a2652838d0712259240642887ab2259231e48082250456231a480c8ab044e24029abc4a709754d5625d935386324d463d987fea69f1c1c37f45db8bb61a0a9a6c2b9267b02e40568300a50311bc9404de1803200ac11c4dd18d9e20da6abcdd1267a37840bb8d569ba3374474e534b87d64bf29a4c4a108c542b618390aca68f00e4032915b108d4d160f783e2a68701dc03c852b03e206829a0c0b9015a0bf299fc6850d5e214441588370cc216ea6e8cdd102f2351299ec17302ea346a99dc2dd0426094a99cc2d726614cde32d866709c10a6634587ab106e0a6418e53358432086c3415333901e20842b753318416094a997c05704021c42996c0e707ae0be2995c47307d6174c211532980ea11c4413532784ce3df2992c2cf03764432991c0d101b63082990c5670ad6340298fc1c706d2059a98ec0e726370704064531981ce4c5e0e180c8a62b0b5417e531385aa0a84988c20d050d21be437884ea61f4c14064807906e149ce939841aa26344c4288530d81d20384690530b8072020a984c50d089935a616082c31ad1056e0d880f502b546368c68496a60f2094431523d819a00e491e817101054c1603d82df01914c0e2298d1ea60303c407a8d0ca5ff041c86652fd8e2a1caa8b6c0f102ee06c40ad916d02591e5e3cb9152a5f70a341049152a5f3013c97bc5c704714bd60278034a5e7080c1479152a5e316b4977c6ab0d054bb61608203051609c2975c4770b9a1072965c483259543fe0d590ff025d4ba61b49090a5cf14842b6882125cb1fdc260430387660d9c92242fb860602cc17d47cda1321f32971c397061a0daa970c531012e0692949c38325254b7e2d085baa5bb129427584baa5ab129496a52db8a761bb496cc56f25af209443b52d589d61bb425d87f910e94b4e38586e2a5a303ec0b352cf8eda2082966c3510d8d4b2e1fa842ca5931ff443152c78a6e4b1628d856ea58714ec279856ea5831ee484c87b4a57f09f484152b389de4acc25d52bd8b4a18c295dc38306d94ae63fb853b104215b295bc5a900694ad629b8512a5671ff4958c8590d654abe34a86b2a55b0b7c1d945a78b52169c01a52998a464a62955c48f0ad94aa627c84b8a51f147494752a7a2760eea0f3c1f503ce0322952c12109a106060898180a54709f431952a1a26e1aba94fc27d06d54a76183835ca53744dc359529980e201bc94bc1db02fd4a568ab929110214a4e0e883e2a523214c359528f894e1452946c0570fba442486e928ba21a002c122528980ea11cc413528780ee03840645285803608ca84ac531212a0df4064807703414a0e0258238a47b03a491e528187d610e493fc41d236e019a8e1c1c301d2470a83cc05509ba21b483c812ca4fb1d5439a527b82f2020293cc2c5076e0e4293bc5ab0c61462616283b7231149d629581a4a4e746dc03252719b5e174c6d1526f80f21544064926d804605a2935c1c50202059a934c5cd0c85166e2cd86d90b2948a6040922903bd499e0db91188f4b03ac17e45f38b661e922f6c5ed0be61a0a932c2b10dc50fe629786e287ef0fe41fb86828e8f01cc16583550e8d498e86f8244a4c3151c8728242a4bf439488c525d85b20f1c927525b87ba0f54371525988fa10b292bc3c505fd4956253850ea4a714d40ef5251840247948be51ada35a0202927c0eb06014936073923aa4970f443715249a2b6020a923c7f3093549161d98379246d490e16d82f8a4830b6c17e51cd80b6) (ReplayFast.packedGroup 6 0x31045f080bf015e1784341834b063e0c046238c43076e095445753c3a7863142300c0c1015e15843a9860127d650762508c4ca8231f6c8849077221a002409653eb8ac20c0ca0887530c02030405793eb094233729f5c1470c0203040578753094233fa9edc5a30b91434e02090d29f7f4f6c65f48b9882e0912300c6011172051c7df48b9917218143008753004a507421b94210d6a216441285710ada148ca0f93eaa84b0b3c3c653eb818202fc057805d00b612847448f8b1eba06ac01e825722be0ed49f5805d1f16016ca11c84d1d115086a0e8437117218043a98303018202bc02e802509423e2ca0f8f5d04ae234aa0fc5c72505507618194110ea60304057805f283d22e63008fbf0ea60304057805f117250742208147283f1284802541d8606504402f8147201922e621b84390c023efc3a980c1015e051c25090168c031d4c06080af1172180421c93fb8942389a675c7ab063918063a980c1015e017c67545fd8c0219dc2fe48b98ea60304057805f117233ae2508e1691731d4c6758437277601746fc91c71be2095c45c53c9804e005c348868f08194e8e01c90f29f7f1d4c06080af1f7e12847064fbf9f7e05143a980c1015e4e8c1819410a77f4efc22084371fc14efe7ee84391fe53efe02d8fbf02a14e8e2508fe89f7f0c0c7df51c7804e005c8e352e7a78e4f2245cd2e7117145060cc80989f3b008c00b818d024d1d4e181805f12aa1d4c66c843d1fba3e747058fbf899a14227cec75300be255466c843d1fba10fc7ef805b1cde12442498303017a043401d80f11f7e1ca439587310eaa1cdc3a787a724ce3f347ce8d912282052c9d18171243b045c25a8508a283016c02f8e6f021a01747b980af00a2005c7d593c105860bc4144809908b63f6403a88270362052c0c38ec69f3b017c66c803b021a02f402d80250106211c0b8817902ee0a247838ec725d24e8c7ce828d1f553efe02f8cd91fc201747b9917d1e8e3d662e393be8ea7255406080bd00be016c3a985571d051d4e4aa941f018202f402f87530aae386a78cc5c7055e08da76ac0392352020a3a9c303092625549fd941d0a1212d40a480bd00be008c01d80f127863c640d58e9f1b521d4c0b8817302d23b523a9c05d00be3e1c01d80bf022e1d443a987790e5e07748be819d076a3d648a08fbe9d3f05e490e4d479a8e3a7c0bb8d589a8f05e40b98d46a83b10f406080bd2839507e06080bd27f610f40a3941d8aae4fe2932c46124c9506e43d8826a8331a54374541785620be2a0ac2cf21fd504e3948755025d4fee18193fb282313f4278896ca7f7255402f8cf3110a016c63284910926030405e805119e2051c0a48c49191a03c40d5855d21fa266e02e805f196a0b441678cf70df2339a4aac303085e10c44d286b510a21fdc4cd89550a4242244b3499b933633ae18184050c4d266e218842f0866124424993fb19c6341c85a814718a603c4218805d086632fc85a842f1a0e221406080bd00be05244b3855d213a10640d5899b281a1a9c30082cf19d5503e181850899d71be4675540d80a243f2a05c389218550262618508a80f0fac2265405817a008c0b4939d2199500e25384b90fea428c88b851102e6444c0ee838506ad500642893ff8f560c5a9fec22922594d8e9b186b498774f8c61e8c1b02ea30ea9f1d3e3184205dc63853e382f205cc60f53cb90564ef6115863b0b814876041921d022d24fe03780751856116c66d488f910243ea181d3bd0606223c49f86c11286141405f80af00be01749e58f73119a0c049e053cb817e02bc02e8027002e10cc658840d119a171c18093caa7c3017c66c843119c54ee602f8c53086231229b6c5210add49fe009800524fd42d602f805b18de10c4632509d80be325c2188c8ca117017c308841919e924fe1a793e1126f1a8484548f583a2052a447c3510606141438593bd111e1b1435188f527f624fc9f1805d27fa3dea447c943213a186c447810d12aa0c0c2748936a13b009c00b840c927718ec9b64935894a42f2447c88f060613a40138017126a103430d8955126f261c4cd89670a42129485e909d25b924d6447830309d2016c49d89350296148449b81d12169223e9ff805b029607bc9de805f2772223c7ef53b9818202f49dc488f8866223c49a53ff818202f467093b9a77215729fec5d11fed4de6352834d26f14fee02f8d09201e10fc6794d09886610c468453f980be3414219900a86cb129425c4303a1721a9405f80bd00ba016c1a786c702a20cfc1a2870320ae0ecc1b28302a7ef0c0466653f580be017465a8f2b04c23da29f9c05f00ba10bc21e8cb49e5b017465c8f2d04c23daa9f8c94309ee261a9f7d35b062d4fb612d88cca7d70c047e248f5818202f447a4fc9a49e3f229f4d24f1f7d4f9e02f805b1a0a31b426b8cf2a7cb135c4b348f58d421572447c88f022623d29f1c05f1fbd4f8605f80bd00ba016c19f86a5068a4de418683b2a7bf0ee49eec7d110f14f6e12a8cd4a5c30dfc97053d9883222f29ebc25d19394f56643825d19114f4e05f80af06014f4612f82671dd54f3e02e805b07520c341a453cd89c6427425c53cb993e095466453c980ba32c47b382611e514f1e12d82571e714ef61a793c327794f162d185fea787030405e8556a783017c66c825b1f554efe00b80250471))) (q (q (ReplayFast.packedGroup 6 0x17c4338c4700ba016c012842f197231a468184d7283e329c662870d0e0a1c242c293d31922334412a88d711a6036c02886952266213c80f86e90f5a11dc1db887f2829332e4379132998b14a465fc1430b3931e602f8cd919be10bc66e487d97be1c44623805b0b0621f40a84c5598fa31461bb8166882f0b0c1008293082d23b605780172281105e3c28085082e1ce43c4824491d30f4492748e184aa2332443c255276d21f65ef831f0e22311c9e4904110fa008c00b8025108a4a0c1bf8405024d21f6300831f17be1c44623845308be4f24628887d017e02bc443830100be31e2443c31f17be1c44623845308be4f2462890410b06030405f80bd015e017c02e8023002e23b41bc8377024e221c93783632462375c47085fd114e422c47448ed88be315418f80bd27922f7c3888c472082431c62884530b06008c00b8887024e0dfc4764ca58d421b0a443c05d264601440908887194a32ec6498cfb186632a464082c300ea11bc869488780be017465a8c8d185a328c63e825502ea221a652c05d00b610d46378cbf192e33f464184d7058606ac03a846f225521f62c185810aee4e2c652887d0aee009483e8844994b017c82083d118f33354666843519a531469e4845f08a62f7c18f8711188e160c2c085770c0202f402f805d00b60094a0f8c51271621f482083c307a2431c6658ccd195e334c6448c61199e30a463c84d708de033c588487d876a0ba443e837b057921f662a9323017e017c02d8051004a0a1c43e8cc51ad2379c6518c5b190a32940d58dc708de439a6f3c05d00b60104042873b0e7a1dec3d382ef04aa321c62e8dc7835607826b4c05d05860b046564cc5a646017c02e805b00a230b46108c23185e309460e8d690356095423790d898ab02fc0128289050e3154611828b184d3146012831f283e4f2422f845317be1c446238583017e017c02d924f208231441bb8cc511da259c6e382931946316c26b8ca8998b017c02e805b00a233346578cd3191231846678c290356135c03a846f019e5054665836106be31e466182c92255314618f93c917be1c446239041017e493c012941f08be008c00b8cc5080a049c1bf828711da31446ebc96718aa371e02f805b186630b426b8c1c998b0d3c3134c55851a0a4c64d4c51985232741478cc2988f4f9c4b3471197be0c7c3888c470af63142623c711063e311c628c14719c1311e18f8bdf0e22311c62a8601017e02bc02e805b0afe15d42be8c51028e140c6588c6317ca322c3718f9d18f603d46e382c9059e0b0c6628cd719920a8c92b4dc7927e01746588ce3238e327c10080dd00b6318c0d58469017e02bc028882721f61dd420c81e121f20ed412a83011991314618f871118a131562188c51828e3372623c711063e017c0a38cd8987f14749ab471197be0c7c300805f00ba016c0288027002e30fc2bd857f0aea15f462380d5028e140c206868f0dc63e746278fdb1ce63b2c7bb843900e203d47f691c71e9200f4100917d0e521d54388841110a9313e00b80d500be017402d8023086610fc7378fe11ee606ac8e38f4722fa1cbc3bd91ef03bd311e02f814718873c2c2198f06987f30fc0a381451e1930fe02f8c3f028e3f7a61fc433187e161c2c5850301aa016c0138017081a1a3c22f86e3028e3e747668e771b3203d40d88724987f051c7f54bf9a23a45f25f0c2571e912f7e300898691cb0dfc472499fa83e267c457498380be01747c293f31f0522be7ab843d1ea912b6256843d087e4032256d0050882402218fc601063e017c62488af1c2e10fc70e8e0b087a38643608bdf1316220c06c805d1bee01445f0840512c212b44c14be180be312421f8e1d00ba37dc8e3899f1bdd2f7e18f805f189222bc70b843f1c3a10f470c80d917f2386c02d8dc100ba37dc30080af004e005c2bf85750afa378c0d58503238e10346f786e30b6a00f4100825722fa1cac397877f0ef608b40ef81e1051205c41da8381013234740ba828f1ba60d8c6fe49658a3a4b9442844ad8d321abc428884f1056200499b84e10b7a12ac256803d04024bf48be48af80be0c7c70d805b12ca4eea18fc0c1015e0c7c2198439086e22bc7158e2723e238b2457c31f0c0222bc9dd8bde9187096c4614bdf88662f7c7ac8df097bf01746fc899f84ae230a457c31f279210dc2198601015e017402d8027002e22bc4cf8dc31bf2388c2bf85750afa379406a81ab0a06471c2068df10dc616d401e820104ae45f4395872f0efe1dec11681df03c20a240b883b501320e046908175051e37541b18dfe933f016c4b2c57b12a7160c0a648afa792016c7148e251b8e16342c58de7115e50146eb48af81ea06ac06a845f1a4a1c960ba8ed489bf017462080bf015e0b3c1618c4722ce310a26dc5d305a244348848423002243ea25ecc4f085e313218fcc5100b630e46228601063e30f40a48c4f085e135c626858312c10c7e02e8c4118a2016c61c805f004e005c0e8814d09d24f0c2bd85070a0631349dc8431081a170c18f8c550ba612f43558602863f016c0e8814d0af6313428193b9238e30fc0138017081a170c06e843108d2141c2748c39188a008c26d8419097a12cc18f44db8c7e0174620805b18722f7c028888112da505462388690df225ba25ec99f12a6259426d84df097a1c94357431f80ba) (ReplayFast.packedGroup 6 0x33746228cdb18f614340a289730ad2322a2c0c0170286132c298845d004610cc0938e0c899f1a643594143828611742c844bd81ea1c920a1c591055a14cc02f8025117212f42ca81430c1216044c184ad099e401478b8569133d133e02f805b27e210f473f84cf09aa252a304c5330b2a050c30493f109a6133c4a546098aee017402d80250c1210cc7c58e89283e13747ae8257117916560a1859a8b230ab402e805b004a1c442c888b9097a210c47084750aee16546698cff18d632ec06f82c309ba2204a0f9399195243741008255048516564708533085e134c2ca896102862f7a470c05f0a66016c6778cf118ca159426a859512c1210e45c805f00b6210c4c188e1087a39fc7dd84d51821238602f84ad130614cc02d8025200a3ef4740846b04b60b0ca0f88af0b2a050c78b85691106409a2cac1430b29210e02e805b086e10cc7c58e8918f23f122c8c711055a14cc02d8051004a210c47093bb12ce10e421b93c91ae6362c6e28e6b1d22164406b825b283e162472b8e49007a117c0d784171a6d362e156887d12cd35ce02e805b10fa39824b3c2ad00be017402d8d731f0a259c72e4d73855a1c4442188e1277614cc02f805b00a200946b98bfd1d02370473384410b22035c12d82c31d0a507c2c48e531c8a114c01e81af1cfa018c99487289ae70ab4388805f1ae6259c7de4d738586210c12d80d7055a06e43c64cc58d62430418c4cbf81ae096c161882721f61ca4001806291c3210c02f8711055a017402d88e11fba39d47bc8fb118f31374608c25b1179238602f82ad00ba016c21b8e6f1ee64f0426a88bc90870ab402f805b11c233c443e8c6a89b7136c42148e1855a017c02d88e118ca259e26a896691c3134c4b345918db6164225ec05f097a238470c843d1c2d238621b84331c4512f602f84bd18911c46156871111c223b445c4bdf8ace3242476c3d127a5238636f86db0a66030405f80af0942165c92d924e8e231c4445c80c1015e128445c805b279216240a848b980be31e445c843711af10cc7f448b99fba229e21e8fda8aef017c18f88670aee10bc68147118e220f649e9487d89ba259a388d3c90dc50c7e21b831e8c13016c6498cff18d615a4300c4dd12c11606299805f00b63234678932118ca13544b0457780be219c683431f886610e480b42ad817e0c7c5ef871110fa16041568433086e14a42bb86011fd2412c2ce4601886e14a49e4858100b61b8c4708151017e23a22bbc87d055a10dc219831f17be1c442c08577063e2f7c388887d055a10dc470843900ba016c3008f251f263a444268fca8c030c7c5ef871110fa0ab421b860911c2017402d80250c0239247358e61283e096c1618e57117223b469b8293114d22e602d843700ba398410080d5017a01441bb90c71c7601c40d4917d0e5243bc45c88268c030c7c5ef871110fa0ab421b88e10c0202f402e802511ae3db4781941f01aa06ac7a1917d0e521cbc890877b03be07841da8c1106ee431c761817508be362a608c17100ba3db447683811b160d4c0ba8ec306c63e6c16492f291af0c7c5ef871110fa0ab421b88e10c02017401280d711ae3bcca0f81ab1e5e00f413080630e5e1dec0ef81e1076e3e04608837706c223b475a81751ae5304605e805d218e457475a48e18b06050c7f845c1a6b6170246bd3ed10f918269e485810dc515de65f8fe8855b0c7c5ef871110fa160402f82ad0aee10f46628fda8aef017c6628fdc855b0c7c5ef871110fa235c2c0805f00ba016c2bb858311c23f747408f851e2e304406a8de7201a1b8c6eb805f004a0f441568f57007a017c02e8f8504be02fc05780630e521cac877877f05fe080414482a3045a3ea430488458592441a156c2ad1089379e388805b00be23847408bdf063e21f446b85831e2e06ac06a805d1f0a180405f8025283e3d5c8be872f0ef607841da924f1baf21347de48e197be0c7c388887d11ae160c02d815110fa11045ef831f0e22235c2c1805f11c23c6c02d805f1d0a01747c4884d1f8202fc05791d09b8f095c92848e197be0c7c388887d11ae160c2bb8581004a4f24a0f845f11c2329c4664cfd994e035c02f805d1e5635b401e8ccf8526466c4234ca785d2096c9fa48e18dc602f402f805d00b623849c583d1218e3da47338eff1b0a3cf475f80d50072095c8ae48e180be01749e98f691dfe361479e80d5007245f43958737108e020c144828f02e205d47cc838106c63afa46bc58100be402c7ef843d200e11742c8c1430b2d160605f805f0e1a164446b88e10b024fa2470c05f27a63eec21e8fbc91af1c3405f8433086e21fc2c093d31f8921fe7e490148b23017402d8051004a035c43f8433087210dc46b825b11c24054747901b283e16447b08f2308be00f40d584171b6d238602d85850b02508c78f48d79f2216047c5487f80be017443f8f870b02260a43fc2c304b6238406b805f11ae213443f48d78882235c623c1b70f19235e384870511ae332c46948e180be016c7408e83087a160473f487fa016161478b487d8e222f7c18f805f004a21f44338c7910fe260c67a941f1946331438693d311c2333243fcc7900be219c623802510fe33fc68384690a52507c6548cbf00ba32ec100805b18d60144386858527a6324c66981ab01ba0b0c12a82430f122214886487f98f2)) (q (ReplayFast.packedGroup 6 0x30b4274810d02e2057422d8ced0a1a33cc0a6805f17ce030405e8197032a1b8c2c28556888b017c02d8c6501e2111463e81b123ee2472222c03f00be016c63280f1017e02f40118169219a05c408b874d0ea21d5439c9267025a339c04d81ab06d202046468cc705120a349968ccc82b7050c02f805b18ca33640868965088a33bc4428cf109aa13d42768cf30a52267c2ce897302b6339c3b2859518f91d9602f805b18ca03c402e8cb524ce1d5c3a78765221e0b3c0578017123a30b48ef80990556328c1448cc7040209ba48ec03f02ee045a3b2c05f00b631940788171032a045c01f8c2c82b726941e9805f00b6319407880bf017a01440c48c7d00e2056c1d9899b0df233dc3b2846d032a43f40698c2c8ecb0d3c4be88a502b224720adc05f00b631940788be7015e005c1a98377273e30b401f817702b6045c3a88764831302f40118188934b017c02d8c65017a008c0db81b119ce31f40c4c18906c2059a4b9c52900be25ca4cfc05b0b0a0532442c05f12ca33640a488850a52267a442c05f19b22594222814919de32342be8cf308d62594386805f00b631940d5844519de158402e8cb5017e02bc9fb80dd058601444428710933f050c02f89650ac232342228cef01ba259c4b9cbe70dc5259e02f805b18ca06ac028920f00be05e461680bd015e017c011801702e205cc62a8098919b05e4916444592ca050c086844512ce141c02f8cf5134a1864466496792ce016c0a644458286016c4b28967021a11140a6496f807e033c74f44458c0a017c2478cd909d21b0422287e110ae1ad44d2496780be016c63285830b1a33cc26a8cf092cb030405784a100be33bc66c805b18ca23046788149191a23864708569130d23863a989869183135427884f50606262a392c58b0dc5182616182c91985160683b812e89bf0f6492744dba23a018a25ec29301090ab62c693ba8287136c0a181470559111e02d81af0372316220bc05d1972037464342ad855a160423a84db2792050c05f80bd015e017402884df0c1214a420b81b909ba111c39284391c4e37ec229845f0b1a162c7108d271bd21b8c03a80cd097a32fca0a8dd91c12384c1b083d905fe4b840b5472588ea01740288c4d1882314c22985d1189621b41f587d70e3b1f942254447855a16040a184db09be182420b84dd09d21814360871d088e1f8442b86b512d91c760a184db055a160426f8609082e13740dc852908ea4f2402e894b0e3a1c9422f845b1bf2381c4b28e1e8e4b01740288d211a26345c2298d1f00ea32fa38ed3c908ea14a420b81b90d82252c38e8453019a01bc26e81b908ea189c31285c70b961c9402e8051197e37ac13088bc8e4b01740288df31c0a37b443691b722f91c764608e06882f14a423a93c9017e016c6e1845f0b1a162c6858db90dc606bc20b88e91b7d105e02d8c39019a00e421c8dc900ba36f40288017004a096c16184170f0a1c946dd460989be1604156805b0c1213749dd8dc28c13137c156858108ea136c9e4814300ba016c30484390e3a4eec6e18df903722384690846108b6387c4a58e0712cb01d40288cbe91c34f249dd88c11c0e23844a5d3d307b30f6492548e180b6370c05e80230a6205240b48de5097a3752460c0cd007201746fc8051002e009412d82c3082e1e146f887258512449a38ec0c1015e4fea304c0c1015e507226fc2ad0b0211d426d81430866137c2b4871c89bf182426f805b187206e4028871101ba1c760a48c3c8e231c7424c460980de01d460d845b1895160626d8143055a017c2c086091c2e017c624843f1c3a1c94360805b1b8206e423580d900ba37dc0288711221a446c31385c722fa37ba421c20104851c9602e805f1bee0b0c1678e031c220f1c9e9471180be01bc03a8d1d08b63852304c4db028e050a2c0c4db02860ab49dd81470b0e017c9e4858b0dc616342c08de28b2b02f401190cd0b230de40b4458180be312402d8dc101aa06e42b080bd08a6117c70a8d1d00ea11c401c84bd1ba616040b581712459160602f8c4901aa02fc057805106a60dd41bb836105fe38448c48e02897b035425e44dba792050c15680c1015e017c02d858109b6164422f85951c1639bc6c881b90942017c66c80cd00b639bc2c6858b1e0e1b8c7ce84bd1d8d165626d859108a616049e48143055a016c2ca8c4518c6336c26e93bb0b161b8c7ce8c7b0a1a25722cac2ad09b616440a180c1015e016c21c85951cf2137430484a08b2b165421c84db0b22114c2c093c902860ab402e805b238e4eec2c586090dc613747ce8e711cb638cc728850d04ae2302304c4e90a0e252c4b6895d12ca1ad22cac4db02860304057805b094216340a5459189b6050c06080af099a16448ca8dde8b23016c47a44db8286017c26d84cd188a382c2198e0c89b7050c156805d00b6164426d8e0d19ba39cc7bb8439037213747f691c7028a3d24785803d04ae0354a09806289b70ab42c884750b02050c299805d00b610cc21893e1188a32c4631893f028a06e426e8c8b01ba15a42ca85990d7a1c142748051282a25b426d896e8b2b016c3008c628b23050c156805f1c163f6c0a28f070ad2017c66c8c4f1e0d16069e48143055a017c36c852908ba1164a0285910b02382c7ed8fd91d8e14340a289730ad23c1a2c8c6d92792501422c845d0a52) (q (ReplayFast.packedGroup 6 0x5240ad497d85260202460c05f00b6394c7a980f124cd229606b805f00ba016c7408f851ffa096c1618c468f2f0f5c9e9473d817a02bc298917e89cb117c2564391832a1b8a0adc0870286017c0ad8f0709ca3bfc1c8805f180211844a5439180be00ec6ac80cd07221cf439c80828e7b0e4402f8d59019a016c72280f100ba3bbc01d911b0ea2018c8be811704be3b9c25a91c71e350e4602f8d59019a016c72280f100ba3bbc05f80bd015e008c0b88d4702ce0d4c3cb8f11036e0b3c933878d0eba095c1f38ee707220ed417c828905421cf477c4797804602f40b38353017e02bc02f83c7263e3be48b7873d80ba017c7778209059203348a9879b0e7a211a272c14300be016c0ad8e4501e201747778087017a008c0ce82c30e5244843aa92671e2213940b887971ab2351c98f81671df20d4c97d47978286021c0ad805f09ca05c402e8eef033a1cc43d382c304b6035c0578017237e0262272c05f00b63914078810d00ba3bbc0ce87290eaa499c788872b0efe1d3c39b80d70076045c25a84e51e2a017c22f80831ab1139602e805f1dde096c06b80bf015e009c00b8025087e3c6c8e3840d1dce16d41008083045a3564144828b08c2026477c828725d20de40cf415b8286021c02f805d00b603540ad879709ca229405381ab1cba39fc7338765033a1ccc24cc7f309312296043814301aa00ec02f805d00b622947c18e7f1f7603c40ce825b05861ca426d87550ac22154460900510f625f2452c0870286035401d805f00ba016c21f876503be1de488d875100c61c944cf819d1cba22947c4499f80be016c7e08e67114b471c07884b5022d201e02f805d27823dca272c4e512c91d962b0876489cb050c043879709ca201c02f805b17fa14c44a5480781e24f4c1da914889cb1e5c0ad808702860354086805f00ba016c0a5814d133e13947c18e7f1da6201c1da83c720c23fea403c05b00be39fc01d8051100e224639487550255201e02d805f1cfe01747c180d5017e02bc8be8f5505f20abc14491ad1b491396274808702860354028843f12ce15842818507100e224444988a5035e129434c81df0d5e1de44278759100204ac272499f817a49b24bec1ab01e2035401d80510e521cac3978755104e1d3c3bd8855022e077c25a85610a72503a3cbc15b010e050c06a80bd015e017c02e805b0046005c0b8817902e625f47c18e7f1b4a3b4c0d5809902ce0a241a9899f22220a947aa8fa722fa08041648796933f016c02f8e7f00ba3e0c7dd899b237525f60118171017a050c043816912f9266e02f802305860b3c1648fb9263e3e624bec17301aa017c02e805b00a22ffc6a38eaf1d8e38dc0d5846108b63b444a5807508ce3afc4b9c19d0586435a403c4e90a06141c4488893114a129434c84e1100e4ac24b3c765113125960a1810d00b6052a442c0bd015e008c00b818f18a202620adc15b0356016c02f81af1d06050c08693bb0eef15ec0a6415b818202bc0ad84a08e9b456c0ce4725994e017c9fa82571e79056e3a6845f02b506262c3872482b7021c0a180d500761de488d8063091e043402d818924ea056c0a684e90a0e224c45286990c321abc42b87e108850626043814301aa00ec3bc911b0eee1cdc0c480831109257600b91ec923b02fc057890f87b20be2442c6e10dbe017c05f805d1b2235b40ce84df1b09062605f80bd015e017c02e802302e205e46a38d6d02ce06741ba837703111d362b0808701aa056c0ef418985f236120adc0bd02e2008c02f814308be05a46a3408780be050c05f80af17ce33640ad808719e20624646874d110a33bc2c3890f019e036c6168ccd0e4a0f64a0b490f8b0e158402f8be712ce1c92442c56100be016c63281ab01e204b43ac8779017a008c06e81df02e205cc0b48c7c8e9b017c02d8c65028633640ad8189191a06ac078812d0eb21de49dd8cef01ba1d940ef817102f21d3461647658ad21d4a3a6c05f00b631940d580f1025a1d743d380af002e026414487650e9a331a3b2c0dd00be016c63281ab01e204b43ac87790eae443c02e8cb5017a008c03982c9041243ec8a9849106a6077c0b3817318f91d36057801701320a2402e805f196a18241528ca3199a095416180db05e10f4e0bc83d28c1302bc00b82a90131111603982090e290f6e01f83d3819e020a0c4c05f010e05246784087817a02bc22284f709f61d343b280870a5207f41a8898a810f017c5f380870dc60f6c82b870912d9021e02f805b18ca03c402e8cb5017a008c1e989a5025a1d5c887808718fa059c0c4835306c6339c66382cf041209ca043c05f00b63194078812d0eae1cdc00b805d196a02bc0388087185a116c22f809919da33bc15582b108ce333430480df2255021e01f916d02ee021c1a9828907011d36222805f09ee016c63280f10a621d34442805f185a043464681a5019e259a442c1f127e11d3600b853100ba017c65a805b18ca2f9c22d845f012e33b4677807508ce252c66682c301be43ec0d581b1191a4e5c63e444580be016c274810d017a008c2228c2d0e9a31f40b4818702991d3602f805b18ca111461680f117ce03040578017036204b43ab87630e9a02643b2889308c225740ac845b121e33b41bb815f0dc633cc2c2905e8ecb016c8a6474d80be016c63280f1036204b43ab8763088a) (ReplayFast.packedGroup 6 0x5c40bc877f1b1245d411643bf8a0610e421983bf05d2017412d8f8f238e3cb21dfc4390866052402e83bf1f1e213479043bf82923d649e480f101ae00ec03187290eaa056c39587370ac210cc02f805d077e4e9c7c681ab09b60f4c2be81731ae21b8c4428eb2877f035c21982c3109a4944774430389661a0a098c143010e043402e83bf086e10cc18181310aee3e2c9c693d31f8a035c12d82c31eb249447ae41318286043402d814d02860434181938d0b0607442b08087077e10dc21c80f104820144229845f07aa06e423a84dd02b60f7444089210ebe207435a85490a9a216c3e883bb07820e2c1c480d702610f5604384390866050c01d8437017e017480d8f911b6e404c43f806f07d60674394932f1eb23d82181c08704820f5418183dd89ba0d3c4b64303810e0f541ee83bf086e4f240a1843301e20904086805d00b60c0c0a681d10ae220a43e893bb1f161394498873d12963f140ce87290eaa499c1dd44e580ba3e2c1eb8fc504b6234a1eec98b0c020c0a1eac0c1015e128404383bf086610dc06080bd07aa13742ab901487ab050c1df8087087210cc01d843701e2043402d89610d6a053442c81d1104a15c42b9815b0a42148c90d8756877f0efc9f28086877f050c086805b029a09040438143077e33fc23483dd07aa18240db84e519d11826078805121fa01bc03a8c3308b633ea1eac0bf01be0f52272c241065202f401181b109ca32049e790cc89cb0efc67f80c1017a06e42af93f887bb017465d80bf05860f568258cd2877f021c0a180c1015e128407880bd004615842c18d05037211d426e815b0ebe07c440e88930a9205a464081770a1a30cc22b8cfa8483021c0a1805b002e00941208c6301e20efc66e846927c20f540dc84dd09ca33241ee803f008630ac78c8c9e87bb1824120814300b6318c07883bf11723374043846907aa06e426e84e519920f743ab874f0e6e25949f0805d19622f9405f80af00a21bdc8e38c9f04021c541f58cdb08b2116c92d8c2b01a645bc04246f780b6318c078805d017a02bc25a811702e2140c0fe83cb067d1826120893e89cb016c631805d19620b0c06f888e87ab25941208087077e337421888b900ba32c402f805b19c215fc4aa830313160cfc1c183d487bb25941208087077e337421888b90286016c63180f100ba32c402f926719ae056c670857f12aa0c0c4c583d59996263437c86f719ca174c4c286030cfe0d121e4c03f01e206ac8d483d28483090406b80cd010e10cc1e48faf08be360a1e4c24101aa03340438437018202bc1e484a108be35542c68d968793017c0438433048203346ca80d51886302c05f80af06020f741ea84610dc509060438439086601741e482411eee3fb48be8f591e9109060a1803b0792018c12084451eb24b9a222d3c9018202fc057924f09420bf422e907c8483021c21c824108a63f9a120c08708720f240a1805d1efa06747da917d1e9e016c73c80f100be4efc01d806300a201d423783eb04821d5c156812b1e1d090602d8e7900ba3df405f80af00a21c5422282411f4a43f415081ab036e0be478783cb1fad0f26043843908661ca43e983c91fda114c7f383cf88de0fac22543c98e521d5439580870866050c02d8965077e22e473980f124ce3f441e483cf0afe056c7f543cf8286021c21993c90e6e00ec05e802308b2116c6ca808302e205dc82b8ecb079e1c921e4c143010e10cc02d8e7301e201747bb88b90e561d3c394803b00a23f9403a83eb265e11147a48fa1238e12d4265811702e2182423143bf92ca030405791950286043402d814e82b706e48fa408789ca021c02f83c902b6030405783bf1fc210fc8ca8fda8e4b4e2c0b343bf89ca017c1e4808700ba3dcc0ad8017004a0ab47ed80d9077e1ca48be92f71e8d0efe1e4814300b6017c73780f102b613941df857f1fbe06e43df43bf810e0f2402f814302b6016c73784e5055a3f6c06c805d1ee601441df8fdf037211ac3928fab100e0b0c0ce941b0e511c961e4815b0e4a02fc057923a8e4b016c02e833e877f0f2402f815b00b613941568fdb0c0a13a402e853306061d4c4c58725077e0e0c19f43bf80be3eac0e88fcd0796249c1df913b0d691c96043805f0792056c27282ad1fb614cc3a9805d11863dca272c14300b60f24086814e8793056c043814300be1e5c4cf83c91f7a10f42208fbb1f82017c22f8d85019a01747b484e50e5645f47ac8f3c89cb033402f805d1ed200ec39b80831eb205c40bb87251e7a3afc4cd92508793267c0ad8143010e017c06b83c909ca117c4c1825b05863d6492888ae89cb017c27243c9934a03c406b80bd00be017402888c1095a2f9c22988a508823e2480182c3033a1ca439587550e6e499c7ff83c9247a2f7c80748a581ae02f402f805d00a23e144529001058606741e487290e561cdc91e8bdf20152f9e6d584411b4d23064d280d70f2e00ec02f8be713060674394872b0eaa1cdc7ac88c11b4a10f46d34be797ce3d643924be788a6035c01d80630e521cac3aa87371eb233f416188c10a862f9a460c05f004a020c0428177097a0a2414688c11d4e4ba479b4be780be01446d48da317bf06e499449a581ae00ec02f805d00b6005c0128e5d1d02096c21e84411cfe018c742872b0e6e117c698808505120a4c8938e52933f))))) (q (q (q (ReplayFast.packedGroup 6 0x9c00a807f091e118a095c3c9213900560438143048204c410283bf004e11a424793c90292017400a8417190e32dc612876500ea1184095894b195d04ae02e8149190e06ac0788023025604b487d8759058a35a43bc8cb303be05c40b9931f18e904ae230805d0292321c9e480c1017e02f426e8cbd02560b141638cb319821be42ae857d0dc6136c1e183b2825706ac078940c802b050c0438241026208141df802702920ac42818015010e050c0988241040a0efc01382b100a20f6c3af812a87b7021c06e856108d2126200ac46901e20144647909d00ea0fac8e38c850086080400a87eb08950ac60438143048204c410283bf004e261c43e8752804f4f240a48027002e0ac420684cb0a060f6c2a684e519f2324407883dd08de01d406080bd0586105426e85571a0113960a482b1004e005c206850307b6153407880c1017a117c6178c2100ea11bc2728c290586105426e85571869153602e8cb908be30921edc0c1015e0f242508c90856305241ed82b107923242158c3db2792052420282b1007e01bc27480f100ba01442a68c87195e32dc0d58179019e0f4c23783eb119a3a7c39c87350e7614843a887590e2e1d843e988270ef604540ad8309089a0b04a01454d80fe0f246448c8f26460b0c237854d037232542bd940e8a9b014403780f121f90f6e0a480f1018202f402e83db08be30bc6108c2500ea11bc2728c290586105426e8c350a9315ec2ab44e5a7920ac21edd3c902923244618846107b60f764a58cd087b706ac67c846f00ea017465c80f100a2036c27243bfa792090422c894b08b604c4229820504820524043805d077e01bc6188c21184a30a42188765186e220c28191c71846095443d43bf88b611640988453040a09040a480870286043405e8023077e32446448c2108d2427406f83db036231c42ca81a502d10f6e01f805d190e0b0c028878505263d6464243bf88b604c42298205048205240a180f1010e02f402e8051004606ac1df8c31184a30a406e876505860f740ef817102d24f8a1dfc1ab040a050c078808700ba014401f8179019e0f6c46687370eca0efc65c82c319a1142e0c484a089cb0b0c87e44db8dbe1b6c057801706ee4e7a20ac1ab01b643ea208c07100de01cc05f80bd004600942088c1f184e0d8c143837f02cd10460388075110a115c63f43bf8eae0efc3a143dd8ef21dd43ac8827077f105409642b18292030405784a10b0e162c05f80bd015e008c1ec86e305fe0dfc158837702ce4f8c44f42af818202fc05786c1249e128431382fd0b0e081e347907c840b0abc22f8205055e021c21c8143007604c4120814900ba081c77a8d511eb2033476e84451dd609846674207855e090410393c908ba252a103c205055e04c41208149010e050c10380cd01ae354a103c14901e2030405783bf033a1ca43aa815b040e47c46ae4207833a1cac39b803b040e02121dfc439007603c40288d531e0a136c7ac8ee0840f0a24078819d0e521d54933872b0e6e10e401d80510046009426d8083051a05c40bb82071eb23a8c78992e91df5081e7728edf263e3a52102c2af010e10e40a18131048203040578051040a15c425081ab01aa00ec07885610af6140c22f88cd040e056c9338da124ba3632103c0d5017e02bc3ac90770ef21cbc0f0917d076a0c046c791c71ac1081606a82af010e10e40a1803b02624eec281850708be04c42bd8561035613a40a180f1010e01740288453077e0f748e388cd17e62fc46b78d751abe11bc1f584dd02b625b43ab875f0d6a1f9438a87df10a21134103820510da142c34b884887bb03c46bb8f9507a649f40ad43bf80de01d46b742af810e10e42198143007604c4120814900ba4f241df83dd09ca03542a482af1f1e1044031894b1eb23cb2208c43300ba03c406080bd0e521d540ad85571f190abe06a8433279201442b882af082245f42a6441180a215c421993c9007603c4394875510aa104422d894b1f863d0403a932e855f01442b88433279210e47ac8fc7055e24722b8c1ab01aa03c40ce825b05861ca488d875521de215420c84152515152621984390a9215c47ac8db28ae305e406a803b00a2005c012812b0eae1cdc8ac80808a93035421c8433007603c402e80510ae215247c784db1ebd15c606a8433018202f402e8d711aca095c8be87290eaa43bc0ad885524ce36c420c8d9f0aba4ebc37c8db48a931b0406a8433279200ec07881790a9215c4031872b0e9e48722b8c94b1e59152606a8433279200ec078805109b615240ce854d92963d022a4c0511121136e03784da89cb10cc9e48439007603c402e80511de23c842728d5b00de03347ac8ee909b7080426d917d08224bf2272c4e51eb23ba2272c05d1de200ec028820108b6252c78e8f0100ea0fac97e819c89b7080412b806f019a45f4394875521de4cbc0968413014a09121eec143010e090409883bf087210cc01d814901e2017402883dd1de23c842658461238e356c774845900de03348be820126963c721eec087087210cc098814301e2132c23083dd02b6503a1eec0d5007601743ab90770e6e1cbc1e980631ae236cc12b91c71ac90f563fb84b8877f14a42818561086610e40a483bf06964f4c01d80af00ba009c00b8f011f8e3dac06a81ab081a471c2da8f4104ae45f410084db0e56) (ReplayFast.packedGroup 6 0x13e459749bd868626de0e2810102d126ce35988bd90a21eac3fb88bc935f4d4425d49ad81d212824d2d4010d69249e3658926933f044c501499b82260c724c6d2c9097d262e3608c8a930f0e9c1a149858a6e14ec5b7498389e613f459c497d99d6214221dc4a726fd0c7e18f843a92e7129c94790a5097125b629b8cca92d7013c11c49678f9a0f0249fc4a5127d2596851881e803f007c11c49618d1a4b4a4aec86f0d65255629d856e92a71bb496b936c856313ac08981db05621d9249fc1130d324aca429c853226524c65028113171d249e41b88512265248602a90fe923b13dc27c8b62921f0b5418048eda1360c720bec1db02f9239608981db1bbd238635086fe91a703ec09348cd83b62cda461c4f709f213ac5a648c181be1e8245ec4bb117319ac18c48af8d961a5494d48a5a26e1ad244fc4f709f22ad244cc52521551fa623987e8912714ac4b54891819e48a23a3c1b30e8d04ae067812a8fb303643ec488fa7a24e92443c0572649221606a81de910706e483c48818596460243fc47724d121f6167926090e3036482844bd808212f20afc1b502bd21b616c931c90d700fc93d48698a364ad2137c2cb04dd219e06d9022909306ec58b4847859a21c240ec05910d9201e01c886a8f2f1a144344417809e105a155c1c905551e060e4816887a700fc1e9477f86a24dda3b2c52125b91d4e06688468c131c1c304474f83920e52043c5df010d1d363818ca48e8b1c0c854473d85ba40ba392c5d30ae11c5e038807325391c5624682e101911c4e18683408def1a7437446f187321bf2304c39f27411806017801b047116563a28001001a49ca2c5c5a50b91161e06b85708aef0a2c8a34571a4fe1c4a2a6c2092721139638286fe89b7012c09344cb8a4e1342256c69f0d321a745ec449981d6039c2cd44478d56168c2fc431f863e219a21dc31f1a0610ec683431f863e12b2222c11325a90f0e01c83c2886b08041678242882f0a842e38237841a08da209c51f2189104634191770b5e00d21eec5e327510f6e2e3804f046e189c15386bd08ba1b8a1e1c0cd23410e5608490cc855712142ad42418b621144318419d833a09044db8229137909061128227138906764d689b3045626ba0a1c27d056903060f7837d0e0e0f8a043c6770ce219f4864805185ae094a013c5a10c0e1ac4428882b10921b442dc40178ba64eb200ac017002a021c0a1805b00ba009c21b8e6108723a447ac8e57040210cc74484451cd60b0c12d819d07ba1ca2013c05b00ba31ac62e842f086a31a4637844518c24eec0138c6d09a63d6462d82551179009e02d810d12a5005e02d80150482021c013801700a2052462c4051818202bc250843300b605247234017802e009c02d80150482021c0a1805d055600ec2198439279201441ca93bb1cbe34d44a583d30e9a39a21cad3c90db2501422e852d00ba016c72f8e8d1a6a38e422c91c700de0f4c0798e8707863952028c461018202bc25093c901aa10cc02d80c1017a01740288e5f08b6252c3718e871cd201d423782c3033a1ca441381ad035e39ec74586f10ab50abe29881a48557005402d80272776238463440178482009c0a4805b002a021c0a182ab18b2005c634845f08a63074633803f08de0fac1e987350fa6112a00bc01500b6017462e8241010e050c23490b50eca03747ac8c5b008608044768c6105860abc60e8885002e315c1bf817311310abe3b2814302f20a4c47289668557052437086df00b6017401d843308724eec7468e5f1eb2395412b8e4701aa45f4394872b0e6e0aac4a58e68855743bc02d805d1cbe0804161824508260aac69a88851c7201c4079932e855705e44be4027802a09040438143072a009c21c857b0b1a017402d82ab014a026c20881af1d26398c1578f591cda0f6c72c44118136029402d805d1c7e39341578f591c8238f41edc25b24a10aae21c803b0af6163402d805d00a20aac71f8e4d1c96117c15784751a56390403780cd04b60b0c87943638e52018a155c4390af60354155805b00ba014422f84531a7634b469c8d33055e11d403a89731a5d0aae06a803b0ac22332013c39500b600545f1818908be104460e805b002a0e5404382410b1a15ec636844708ea31642c38561028600fc0678179055631bc01382892451009e00a805b00ba317404385d108ea2f8c12080bf015e257462d8027121e3182155c05b00ba317402882af18c20b0c3a1873712fa020462d828912b9065639c87810459005e15580af00b6014400b88850132315c22d819501e6319c62c83eb035243b2155c0bf00b60094039806f00e2317c60e8c5705560d8c143439580b600541ed8c690482021c85a85292792158402d81490a0631648e38c5b072a252c630439580b6017462e820108d20b0c12a83dd01ba0e521eed0ef27b209121edc087002a016c120814300ba00ec21984391d1a397c0a48e4701aa140c8e38e5522fa1ca439587d30e6e0f4c69a845b079e3a1a1e4c4a309710efe28e84a709710ac63fb88210ae5081628e84a707a904c637490210d6504ae01f88cc804f080444340158262050c0788241010e01740a4820527920efc013801500de01fc01f80d302560ac436c85290996471ca02853127c6259c0418c87191e32141e1c73507d64cba158c143010e04c41208205077e)) (q (ReplayFast.packedGroup 6 0x2a0454d84f715190536099814c9c33388470c4e039c0618ca712c311006922d600a88b4997f0b9412941318d2a04c25b8c057197d26164c28b7086b70e243d6914b06b5388613082551961387e6718fb504b63df270ec52f164600d408e84d083c706940d181e32199386e04b936696f71a041a04aed89f62bb25b8cb710a8a2dea70ccf67278e33222cac0590b29385e07e80ff0d0538562c7870e9c2704243414bf183da2fc2708c1c1076537fe6ff8f6704be3322704c34f0681381e48091329c07169470185c9045e013c31b83ef00fa0dfc22d853126fa0b6c18080af01ce00d497080fb0341381610487469c07171c701489383ce0324045889297531ac48998ba89c070dfc15d82b5011647026ffc25d04ce32c26fec1870316054a6fdcdf90b4a09f431b807d0c660dfc04b853108124df422882bb05b608bc18080af01ce00d40b281a090a7214ca0c4df984fa4b8a6fbc52b20f937ce56284f51565329e1158ca695072a0c27d84ef14f12a0e54184f514ed2186253851d10c117062e083169be31a546f7c699175933e61158cf8974f0a4c1e1469b8d362e9a6f6c5930b3a15440f346138c26185451d4deb8d5617ea590c4a7094a2c826d2caa504562b8a430cda510c11ba634e8545095244c43744de98e12141c9664de786f20eb40b1836c990b129c6424d5d875635741b5449d893e12740644cf199e216ea6f2c5451841378e84284e28b7f18ec2df4c95894e3086428884f101e407c64a851092bb36fc8ab48758d2a2572416c6ed184221d22dfc68704561c7c41690990b7e0c5a6d4c4f31b51377e06f84969bb31f4c39a4dd7a6a212fa6eacda50f51374e34e84a90a8a44c43d64dc9976614745c14dc58e0623846da85568127024c1574dc38ca6188250bc22b142d370629a8bac9b7f05540cf4dbda5b21eb250bca1714dd36ee090850509a136e61a786c6970b14845c24db789ee0efa6dac7030e8a12344704db3890a155a6d8c05f23c136ae1fb842c9b531a6494a4da78d4e1bf2457c685115d369685185109b4313dc95c90889b3f20443fc83be9b2f13dc2758b4a9b1f14cc6c6c3831839362e1a786c49a5b0d3c3644b858a362dfa5bbc02f006612ca5a1c1551a592cbe29986fe95ab14cc2874abf894e210255cc68f0b464bba555c2ed0771227e44f8ab515aa13dc55f489f9572227c27e8aaa95732ac427d8ab8930701dc03e80ad01764d22010c07900423612461cb2f1186260c5a14b3d862a0daa13fc025043a09fc0644b2f967a2cbc5bb4b3d96e22e1427a8b3c973b41ec2fe4b7796ba13b45ce4b4396ee13c45a14acf8a7614dc5cb4aad89e62ab2563c485090e311a560cac1159e14d45634ac18a7614dc5604d89943a186455948a58d0a22926c2c36d06de01ec18a4d7580f201ec1b74d73891a417a4a1c01512850c561898315006935c603c8077034535b62d4821c9ad30b3c6e34d6587320f8a6afc0e50941357617086fc9ab7031c2ab4d5986d6354e31586829a8f1c1c1cc86fe9a77186c3644c7f824231fa375d3df0dd5278e1cb89e29a73089418b46f78a8a1bda69bc545283134d62ff85fb1a63122c83d4d2f8d1e4e72613c4a9184d34b60e8819e9a570c341d4836c9a0f0c341d4836a9a0b1f2c1e04d0383b61dbc0c14cff845641ca67ec293063919668398659267d311e3818c4699f705546294cf9a26633de81688510cd24ffa678c65f27dd0266022809899db25f435a45bf8cd216fa3b7c68b0ede1dcc84c86d50cca0c62674d35b25bd05f6291817c99cf12a42874a11845608a45084cd38d5616bc3414cd1845608a450a4ccf8a8a14dc5ce4cc3861a31be63780fb06e12ea634b8699175132ee34292a0997319fc1b54ca98d66087c4be4a8f94fa13d45474b9989ea2e62528c22514a1329e9ae831c994b0c341d2836a88231aac2084c95a186055495d4c8f8d1a0c34352868293c70d2c38949e193c2146c28f89e293c32dec29189e09913423c9c24c87861a0dca62bc2e918ad32162548b76990318ec41b49738a3a25ca63cc52518f131fe0f781a498fb13dc25c4c798a3a14844f84c71809e1032070c0e1013131be1868371186605a2636cd1d18d713746924a43844a290a260d3530981285e1148a1698d314ec3744c678d4a0d341a049af894a26ba632c5c908124ada630c383217d2dce5b98b8098bf1ff41b24c5b8d560d124a9c53b12a531661e4868298af07441e04c478d421bea1fec697188d0fee1fd83fc98ab13bc27c8b9898a70dd4186839706d9314627c8c4f822626ca626c1db2305312e27c89b3a6aa26ca1dec7730fa2076c1bb908306d605541c19297077a01fc17482b8989314247bc4c2982264d546144c478c0e1ac2621c7b10f661ff436a8663097d31061d486a90dfd22e608988b9097d30f6345929a98730c349784c3582d248da619c30d18630e9c1b54c2f86d6071c0b44c2992fa1aca613c5450a1d308e2b7908d0d5d308634a9290983f0dec4b04c1d8e062382608c2df1817071c1d94c0182aa4a725ffc4f917ce1ad25fec68d0e121b8a5f9c2e907812dce2798b7297e3078c0644be387522f8a5f3c8510fee4aa25f2c70527112f8e354870097bf1b3c5ecc68b21592d8e1c49133213e48425a6c7b5218244ca59cc6a70c05214e4298874962f13bc27d8b4a938b) (q (ReplayFast.packedGroup 6 0x2b44c8890311d608ac12988c905f24f5c64c454f80f231d40d8807d196e0fac23784dd0a1a153c40b87e5089940860ba81de91e7133420648b3803200ac11c807b00f20e2449588f3116608a4639835519353f0e03d80791caf0dd41b74ca38d4e16ac7e14c2d935201dc05c80ad003201ec015860526f208e46518c2d198f0c0415b4c2d80ee30b403d8cc7051e395c45482631999406e4cb860b11a94066291852113c9405e09092e0a02b01ec03e921ea0132fa48048c14a027121c8f94753a2b61d4a805c44f0c6140262198c12a00b04fc1a14ad190562a5e9ff86690b7929a603292470e65286e50d8ad1044e29a2528c04f24161032508ca1114a22a5a801c669062d4006347868d0c4d3ffe3ea88089ffb46dc78c43fda26e0ff27e5c63b1f952f060d7812a9713023c15e491d971224745e04b8189f62e025accb59123a2cfa5c0c4fd17013fee347869123213f9e07181a49faf1aac1a44fd38b5618ca7e8c2291c0d3a3629689609acb0e646da8c1d0e8a0dd43838e8d1ac93f36348837f07f13f2e1158cf09f931a0c19886029f8b09e48414fc38c9217e27dfc6490c113a2e2468e8a9f7b19246234f6f891a121493b441195361042798c68f032d32ae7988fbf19553cc6798825b04ae3d12798cf3104c23dba749c1b1036a3a4a67cc6950c7633e27dcc5372831378e34e8de30f591b8637082b89d3720042704d439f723a6c6a14fbb80f60b847484fb982f2350a69fc17902e634fa744c2cf048d2dee33c8b7a8e4b11dc3924ddd835a03743a54dcd8e0e3a2437f4d559a2637340ba8ddc9a8735540b98d429d3705dc74d4a1f9f763ee45304a1594b2287c1158a1495bb08941138adc9f773eec52b860714b93eee307861517993ee65e8860b17a9065630b8bd080830104149819509793e4e01e8f929f53099c0354fa7807a01927d2c253065a43227cec03901013e6e99a82869c5710dc21c8e2a9f33171c7aa4f97a66a42427cac6ad0c4d38d60d68e349f2709840314f9189ae13fa7c6c03900c93e2e281834b02a53e1e29385030b393e1603980711a811e4e68b8d110f2634527c1c1ab236644627c0c1750082020a7b6c9dd13b214dc4eb4f6b8b46186c2e44f61a51a10747afc00d002643e27aec2db233a410a7acc47908da15b267bc4790c8d2f0e5c58503178533c667b865b19e133de67b86b09367044c29289b29eaf14d49624f55809e08ea7a9c523260d20b6279882c9e8707a41ce83de9e830d2c0f783de9e6f013c57b4d8d8a6636341dd4f358a1a3ab22c3c5d30b9e3f821c8c2c30b0d065e0cb83909e5f07048754f2d831605a2795c053232d3c962f585589e4700ec079817301aa057473d80649e3f0c841968daa9e3b01ec16e80c89e3311bc1f5841a9e2703cc0d4815c9e230a1c10d8630910b159c0d788849e1f04043c04f0b8b4a18ca772cee50f953c1628290549e071ed4780d3510ec92cbe1c18b2e9dff035c0334efb8a420d9277cc5ab25453bd62348eb2989714846254ef3a7ba391a778c4a509c23b544014eef8c6609b494e4eeb86f20db2774c4490c613b9e29792a49dcb1edc1ac4ee182b2455a1acc30706b13b7e33f8677068919b636783070cd93b7626e871e9dab1fdc1b24ed386ee4a7a761d2a304fa32e26ddc5f7197d22060d988809acb1c1c6b24c798a5e36ea4f0cc7913c1050e1bb8142897b034425e486b819e21aa470c70311c13afe3528709069e4dc275ac2d321c5009e34380269d67015487e4d05835a46225fcc0d517f133f602a941090ab06ac72647d98f161cbc031800504891c7e3ec843320ee2154008800324e50a6614c871e92cf259c3da42998da20a5c14c8d048e3f20dc38f87cb213233f41e04c818d0e3202757c2f705ea0322470c6a10df60b9c47046558d4e195437e4ea78d6242842884ea382261ed274fc70526e53a4607491289d1f104c84d87b48997140c2654e8d87c23a2e16d93189d130e8c1d080c89acb0dd46b24e8783b6148c2b7486f90de4e12742c049009a066a741ce5505f936862908da09d0304cc1a24e7f8cf219ec085402186f201e403d80b7017249140104e5d816207b472e4e7d8cfe19dc1a14e7b8ec61caa256c695095939e62fa86829ceb1aac2ff411d862a0472739d2ad0382071c0d04e718a5e04846b8411d8a5e2c8c08e80349cdf16a411785c89b0b00d40b28d849cdb01e486680bd0069367e09081f10a06165c0cd874f09a110ee6cf843a9cb30c1c72c4e6b8a064032734c28b2421399e03c807b06e1398e36d81a49cc30e245554e5f9f2e4dbc79a4e5da19a068257bc07d15ed156e2ad82ab039e0db272cc38906b1395e05680b905f1395616a82db0c6538862d285c9009e3882729c1c7219938ee017928495ef0fbc01a4aef9c762bbc27d8af69c7713e471d4e4d81e204b2701c5a51c051c8e1c18723062d1a6e66f8fb104b63de2256c4ad0d35392e1a081410691392617182529c8f0e241dd4e45a15e44b270ecfd31fe21b9c7fa411d9c3a04741bc8165021604fc0cf4e418d562a6c3414e3f8076019270cce19193e4f1c7944e3d844a0bb414d4269844a09a271dc4fd15d538e6112912c9c6f0d1408286829c5b02cc05883b29c4f403c68490189c4b10c421f8cd894ef29f427c8a769c43169431b91630b912a6e1878e24951b) (ReplayFast.packedGroup 6 0xedc0f050d9836e0154869910d21f61e240078248a1a700240059202a18f0b8c6e78d12a18b0afc16b8d130412430612490e5273542fe1db88270eea44bc1f3832b24f2476c68583531a1a3acc65080ef210942d60d590b4a04f306c2fb8d1d0bca349c065803d0872099403387290e62409c3d38d1705e30b0414582f0a04f03ac690902708d211b468e85f71a51409e0738d0f01d6348406587550faa172c03990af1a3a212c0089027014a0b2c68d83372232342a813c053204e209c85acd0b035a0cdc68d50af816a47ea854c0eb1a4242b40658c1b2152344c05990b51a3a42bc12950b581ce343c60d81ab00e6014c0758d21019610cc38f84dd1f4e3494394911b104e41841668d1b242a34a2857c033016a10b2856c46708d242ae68f92cb1a3942a61648dc6908706bc6878843183542960e791e8a1430da43a78bed26761aac19885f10d05004e0088013025a4394122509f8fb61f7483b90dd025a003c12245818b021f6a84ec33721e2342a84dcd0f1456014c065815306560d2c1938d131a360b3c0d688271b8e01cc68890999a2a423e15082faa11b10cc21b8d210af6348a83ccd2520f2134c8288d22a1170d4c842c17102cd41e66928cc10faa28ac065841b001a001c68c806506560c9c88d8d13110e346a839c1ad058a209a830c07305964432515d0511456415e09e8d18a0a3050468c4247a1be091a820c2c30592345c8d88d149463120437c91a4945b354468e4a2b88ca2fb460d815306560cbc19183271a26346c5168a2b04be3484693846908da347469485e31b5528b660d809f08ca348c5f68153065e0c8c1938d1b14563484234843d1a3a01ac6d587290b964142515cd0f1a4641040758d171836054c1db832b06960d3c689825b146228b427a8a2aa08304d402d8d2317da306c0a9832b065e0c8c68990411a3a0fdc81c5051a1de3a22820c09f0152119421b846f08ee347c694807d01920b8416d8d151a2e082412d902f848640b686f806aa047095c80dcd190656344a803d17725e932de02e8bed1f26018c6888037041632da79fc32b1a15210e7938d1701be098401e80670e5243bc79f8d130586210a79fcf271a2e037c130803d00ce1cc43d387290faa3cfc2e58f551a5212342438d251a3e3c6426e84d31a163fee09f8d229eab345c13080df058e4cec178828b1a293cfe8cc8d1f090e1fb46944f3da61a306c7938261007a3cca79dc3c71a3131ae8338c6a9e6703640334f278866306a77bcd0b1d4b0cac68c47ed88661fb274ac3251a31393e8788d0c9c3f015c3a590f90fd6004c2264dff834e06bc6928ddf88fe15221b1c2470e3243bc00083629bb7096c60d4dcf9b96306a00bc5d308ee44243c4841d0026005a6e5c0df05a2096c6c5c4330e493586000800b24c51d0603a84670e8135468368d1e9a9f1e3468547ed88d21fb416384690c85350e68d83371a15340699d8d1490ff0b1c218846910fe1fb63f187ed1bbd330668c8cbd8282306c21b8d22996f45dc01a45e1a5820d622edc5e10bb532ce1bf808b034932be55587cd1a7132b62b48ef69957350c6e74ca181aa07724d0c377134132762458dbb0bee00cc21648d580e6235264dd19310953266066934698eb01340934c73836241dc3ad877b025a494c0ae4c5d81b210f45344c4da6764ce415d4c2d80923fea612d0fb19fa268e008841a84b309647a78f7d04ae338a12cc9a304be096464f49a39e52099465846c38a0e1b0a4d0d083038e0daa4ccc1eb0b2d265e6ff8e1e916707240b5488f911e4f5464b42639956098c45989971956098c4598c9c84c732ac131826504b232ba4cbc25d193126563528d8a93230d3c19f492d881a24ae0198f54922f0074019840c922b340421c9006847708ec80a89949207129427784ba91d714ac8c348d585963aca11dc0bb005a41ec11d48c786ea399a33dc67b0cfe17e2390c52318990be69188634847708ec05c80ad1352231c47582f906024d7a17cc8d1118e02b405c82f904ca099c029807d00ee01b400c807b005601e411988d51e723cfc7528f3d1ac23ccc129832b064a11bc1f58439019a172c7278f3b083a06c4165872091d71a9430286db1b15239e9ac8dca91b3353c74a81771bb5235605c80ad003200ac17c82331165231e30293789167097c13382651e4d22ae237936a915312a42884817861a399a2a7c1771aa108ee80a823a868f18141a7893684df01ec03c8346847701ec03c823b04de0d1e1d48c8684df08ec9178c2d102e406c2e685d10dca02e403b801900f600ac03c8605126e094c11c8c99195a31d46128cc104060a3c2a78cb311020d1c137454f8dca0c9c37c8c5d0a9e32f240bc0b9003201ec01580790c0a26444d0891726f224b412988c90472240c114912d18e6326c64c87ab06aa0974904423ba45e02e405b86050476205c4d089a3122e4de41d9892d071202e400c802b04a6232411c8cb304b2328240bc23b245e30b430285d1102e182c46a80b9016e00ac9bc83b304a6236445688b31965205e05c80b70056265c4cc891526f20ecc495838904a632ca11dd22f185a02e400c807b005601e418690830476205c2e888a911ce231c1298c98915330b42e88019005608ec917860b017200ac12988ab115208ac64c4817803200ac03d8079061a420c11d92e30172)))) (q (q (ReplayFast.packedGroup 6 0x70468780dd042a137469281cf0392346c6869301059e451a10ac0bd1a420704687846901ba07a638f8c1a838302f46908469004a344c0de81c30382306c6868d251a36036426e8b10817b02f460d412f88ea04bc68e40bd817a109c68e412f88f211c469485471a3d02f605e8d1b038e343403881c11a1e03540e78d250396342c98080251a26069c061847509ba056c5b8918520ee345c164872f1a2a45f410a8d10817b07a469380251a26069c06280b101860b3c05e8d0b038a07340df8d0d1a4a343c03880d5025e345c28585770eea10d22bbc0251a26015c0d39329104e347c23c84751a5234742a3c3f507b9142e1da924e825f02f468581bf1a1e03540128d13034e0314058825b076e04bc21ac1e10ac21282097c0bd1a1606fc68780d5038a343403881cd1a4a009468982cf00ae069c3ba877b104e1f6423a85cb0aee347205ec0251a26069c06280b101862fb421a8547017a04bc6868d0f039221346928d1709aa3464474850b1a4510d60128d13059e069c06280c30eba41dc1f390dd086a095c12d8d111a2e34643d2924f20960a841da8d0f1a2a0e4c06a80730412153437290f50b96410c6944435804a344c0d380c3284a10d486d80d71a22345468b821585421e920f4c0251a26097c10a80d51a1e06fc0de81c11a16343468d80bd10fa1d7483b800521ba1cbc0f485cb1d1108562ca80251a26097c0d387931a3a174421c8f61059e346c10a90e100d51e4e06291fa8b2b0094689825f013e1654692847126051dce394806a8b2b009468981a7039a073c68594251a3515de23892cb1a3d107e06b8c1a842b069c0e581c7039e342c98091f51a4907ae06b8f9283d3018c03480d90872348481f8d1c817b06fc0de8e4f1a150096752802480c317ac12940259a16306c0128d0f0382346c0e18d25037a343403080bd083e34a4878847905a61d7485483e701ae3ad205ecd0f0382346c0de8d0d00c2031406180bd016e2fac5f782150416084c6888d1506e60d540f58bf103d228944d88a230a46060c3b987710daa1f3c1488a0b17e60ada012cc1b00c203543c98d29083e082c1098d111a2a00f403187290e621d543d380251a3616542bb914c804b069c0e38025260204b23c9cc1b01aa069c5168f1f0002000c01e8eb31a220b1c16687931a2e31ac68a4f1f80c203540d38f1f00c600248824f1f80a601840d380d522ba43cc68682d3038e346a030c1a70186306c0309331267634448a98d1504c2408c6948073059a345c6858d1922b60c949278f1f1a42343c85680d9037a4c047594061a092349c60d8053034e172c2f285eb1a52347423b80611a16072c0e281cd037e346c6868d251a1e0b4c373807101aa467a030d0491a4e179469485eb1a3a11dc60d80611a4a073c0e19158a2b7306c68c82611a2e0f5c1e391599e3e343a030cd1d09ba34a42e581a7025e1d7c3ef84210846018400680111d660b4c8935049983602c406182671a32345c19583251a1616548248d0e883f030c12985e51b76347469381351a16107c26e8d25039e070c2ca8d0e883f030c09a8d0b1a4e094c2e581a7025e1d7c83b87df0e5e306c21c8069000e107a8a9cd1104ca09848a6cd27229a345a8a0c8190fb528b623b847314593ad675a8d16884313742104f1f8b2a349c60d80d51a3603145f687931a22098468b8d19229a34a48a08d1d0bd63c7a8a6c0b10186179492083012676452e1bd82baa283069c16984772282137469281c91a1a4c048a3c0711d65450667e892100e6409e0068d150846172c99d47938b2a349c2f8c20b25f1165660d80d51a3617c46948793204e099468893392282172c68e84390b2a34940e48d0d21e21d7c83b87df0e5e0194003884b083a34842379302a04f306c06a81a7018a409c688803d22ba018c686872903921d54692812f09ba438e8fd8d1ca04f17c46948c1b01aa346c8a08d1d087216540358d250e5207243aa8e4e8f2717c46948c1b01aa346c0d380c50186345c16283b704ce1f1488186e507ce1e9c93c914706a60a2439e86571a2a17dc1aa8d1d0f2634342ca81c91a4917c660d80d51a36069c81390e31a1a072469286e70be21f1468b51499f2634422f8cc1b01aa438c68681c91a4a346c05e80b717da45241328d111a32082c2ca9339065a0c8468e85f10d06042480351499a36349406a81a722060f9c75a47c581aa0edc13387c50725450606185f72661165606a81a70162030c21c84dd08ea165416282cb1a2e345489bc2a105f9438e8138c1b21c6347423b90a8a1c7409c60d90a908e6347c1fa80c520f542a607a8071034e1c6a813cc1b013a0b3416982c71a2a346c68b81cb038e342c6868c6b1a2200f4132915c98d70e9c989464580be08ec0649305057e0b8c16c8d151a26345c10490e3048a1e3c41f92228a830b4412f8465091211f424186451a4a348468f843f01b21d042a0849a804b084c68a820b1a2200ac01290a90bee409c6358d1ca153084c68a820b1a2200cc01580252752347426e84d71a4a348c24690670df2073c85491d9146203b2898c5f7275144ae11d9107224f3a5468d5107858a0b4c883511d85820b34883cd171a5203ac24091aaa1ff135c88c8d230356052468750fda3a23462875d33920463442873c0092231438e11d85d10b9e34748f18d28a1bf) (ReplayFast.packedGroup 6 0x1f62424c1011a1a057400b8d1705b2346c16a8d1506aa0b5c689820902be212200bd01b1bb6107c64e8d2508f2005a64ecc9d08ee33de90c8d1c993b107c00bc64500ae0404686807102be44340ae80c7006241ec68e8cc1002d19160ae80c70166040468681050206057c01880230052026c05381b5035206cc6928d0f1a36419c43682e31a52306c68b8d1304b6191468e87251b9642342508d208c8b00945f686450852349a40dd25d1a3105760ae85ed9a360c9c68c454b84be01aa0aecea51a26015c0808d0d00e2057c0d9815d03b2152c232848b091a121c3a58d1d1a4a347c3f5850d280d152e0ae81d9020234340d98ea51a2601c4082810302be00945f6854b0b9617b42ed8d1d1a4e20f464d8d15103618b46928d1f08ea143470f4c9b82be08241aa88450f0e21268878272907b097c60d481b8c562124341454b8062057441e81d9020234347528d13020604142a58057004a2fb442486830c56206a424c6f30abd20f60ae81d902023434038815f03663a9468980570062040c082854b0e961fac692883d1a3e143422683eb103120f668680570c5a206e7028d148a97152c692847510334ea468e454b97da4ea468e854b08de347a323c62d1a29152e32b86290de61a0a0ecc0230052009406581a701921204690415d820234340d98ea51a26057c07780230052009469486470196069c0648d2108fa11fc23d8d1d1a4a347c2e986e70a1a206c2698d2302ba20f467b415d834e348423f8d2508f6347c286809f0eb620640ae854b03b204fc687481ba656450442446479a52191c0808d0d00e2057c0d98ea51a26015c3b4912f103600c464d8d25193a174c2158d1c993b1b9c0af8cf699371da401892251a3a34647528d130ba6015c0808d0d00e2057c0d9910d2236442465e80bd18351da623b84732155191e6948ea51a26015c08080310ed21a9c323846d08ee348481c8d1c8c8f172c6948d0d036601c40af912f1036191c3738d251ede00942af4769820a040c5f685ab0d050bde69080eb1a2e306c21c8fa882bf1da46948c9d1a3a057c05480ef005200945f6831119fa172c2f286490c960bdc69381051a16157c692815b11061d7c68f87df0c5a108468a84311936348267ec15f057e00bc129476985a61da468d4c9d82be449c0af803105a644c469447699d2a057a2f7c8831a150bde2f78e7882bf344c1678d1b19fa0b44694815f214a34920afcd13059234541688d290c5a347c1678d1b05ee0da46868353015203bc018850d02be1da43f5844d07d634c468e42f79a260b0c68b802500520afc67e8c1b059e346c011886d1a1e032464e8d21059234541688d2901520274018802f17da424417b92ad06221be437a86491a4a04149d48d0b1dba347267ec0231a26327469082c91a2a0b0c68b82cf1a360b44694809d057e03bc0128bed091a349467e8d011e5e0ecc1888d0f076a0f1c31585691c6e0cec7c18d0a9a030b4469484871a3e122c68e83eb091a34941648d15059e346c05480ef06a60da4686850d02be1da43f5844c99fb0b443278d28993b0b4469480250902410264dd11d0592344a37ac6f51aa531ae0dd83271a3531360dc81af1a162fce82b8d0e97df00cc2154beb837206ec6a1483f835e411a2a0c5cf05a2097c122878f0fe620fc2a044c78c7e07fc019801d17da172c2d7830f19a61aac12785fb1a260b441248c1b21de1ca481c8d21034e45f468885c7081a41b4263846296230b4426e85d321811f16236847708e6348468e8d1f00fa21721c9c6e51a1e06ac06580ad1a2e0b9401280ed1a320c9468d9107076e1f141c98d270f82179488d8a25a6624522511c1ab01de000c980908522bd00460db911b00aa069c8308d150e521f540048011104e0b3c6898c1b2676172c2fb884b1a39282e0db8055034e26c4505872922361f543aa9119001200444d18d29193a3474234884b20c2172c6804a0b834e2fb48bb8065086610fc68e8d270bd610aa4d8c1b700aa069c0008007000600f488c8d110ebe1d6499c87df0b96212c68e85f71a52268e23682d3221923a602b8d1500e61ca44138d1910fb346c0db8d0b035a1f6609e8d0e8f27096c77f474785b644a238fc0d500c9165631f8d1920960b547e940698f1e43bc3ef8729083a001c03445778aee06ec0d78d1b1a1e3cec91f45778866069c23b8059059a01cc8e488270e9641dc39487df0aee16542e98d132672344401e806721d6342c26e859b9346056a2cac073059a11dc02c81a70e961f7c41387290866326a2bbc059034e1d2c3ef88270e5210cc2e58c9a84e30b34138450b8b96142c68982d706020bf42a3c37b1899142e2e58469034e016401285d31a52123416d9043242a1b9468d850b235e032468a807904121d1c686450b859e016c68581b727a60ed41c987c122e21d6487391c8886b4cec689421580e60a2c3d041cb99fa106a0e0d0dd0a9906fe2f18558804b00943c98d1c834f036460d40bd80ca001c20e4025804a344c0d38d0b0396346c16780bd1a4206fc68780dd183610cc23481c1086a174c10a8d28886b15c412b825f1a2234649008d26842b069c68580251a26072c0e680c50186172c2e886571a4e307431241c1817a34840d38d0b037e343c0e68d250ad2348c2cd842f09a62d220d3c0bd1a4211a40128d13034e)) (q (ReplayFast.packedGroup 6 0xe442e580171a16057c02a83390382076444091f9036e485468d471b83d234a417b8d1300ae349401180290a92343c7458c1b04b6345a2a4c1c103d234a444080571a4a076419c80171a16057c07781ab21f507a602b8d250382076419c80511a1a191468e80171a16008c2a48d17239e348438d81e91a1d1c6e0e080571a4a152468b8339002e342c17b8d1303b2057c3228d1d0ba6326a2a4c6451a3a0bdc68985d300ae34940e081d90672005c685815f004600a46ed874b0356343c8e18c1b1b9634820e0c33905ee344c3228d1d002e342c0af81c10a9234a42e990d91a360b6416f8d171a2a376c86388451a421e3c3ef932b2605070619c82f71a26191468e80171a1603bc04d841f1a2e0b6c16a812d1a5234543ae85d30381152619c80171a16057c07782e705c2346c68a81b723710ce602b8d250c8a347400b8d0b004a135c6918339034e076469080c70a910ce63228d1d002e342c26b8d2305ee344c02b8d2501de008c0148339035606dc6878d1b0afe327460d8b111a52347c2e983eb0e36470c690884b0fb641dc87f8d188e3715fc063905e8673005c685815f01de0ce438d80171a16057c0778eb30c8a347417b8d130ba618fc02b8d25004600a4012807300ea267468a8d1f090a03243ca862f16711c6e17b8d1300ae34943228d1d004a031c38d807300ea345468f82e11a52157c31785d31672267238dc0170e5a342a11ec23d0a990bde02b8d2505ee0b7468a807302be0b5c68b841f002e342c02a82e31a3606dc4138775018e009438d8d0f076e06dc8e585568e370bdc00b8d0b018e015c69286451a3a1c6c26b8d230afe417a38dc2f705ae345c20f80171a160b8c68d81b705ba3454039815f0fb10bde17b8c1a867334a44408eb285ef005c68582f700ae34940ec815f01de0ce438d81b7224d327624686f923b12c46242905e8673191468e843300ae349401280750002347c03284850e66155c3f9856109290bde02b8d2503b2191468e80171a16008c01480251a42470c23f8d0f03560bdc26b85491a450bde00b8d0b02be03bc87d8075260507660118029004a032c0d380c908fe348202bc0571a26076417180171a1606e43228d1d09ba01446868109020e057c0778bed05ee43ec03980751a2a347c31783390d050bde01782f683b3015c689802f03b2107c68b82d705ef0bdc2e5825283b3346c0ec86451a3a03bc00b8d0b037213740288d0d020e057c87d88811a520d0c35486e712e107663228d1d01de005c685815b0ebe1f7c3ac80571a2606e426e805502be076487d9061204d07660288d0d02122fb420f8d1705ae3e942e582f680af2c4468b86451a3a076469485d300ae005c68581b909ba057c07782f721a643ea02bc6451a3a005c68580ef05aa345402b815a9937436468d8d19078e450a0eccb111a2e005c68581b90c8a347426e815f01de0b6c0ec8c9a9623005c68581b90c8a347426e815f01de107c5888d291937220487d4b11883e005c68581b90c8a347426e815f1107174c6ed874a910301cc03a8d15103318b468f47d981de43ea3a5d28d1ebe108a028c0510fb234a400b8d0b036201c43228d1d02be03bc0118029004a0b6c0ec874b019203ac77a8d208e971f6469480171a1606c403886451a3a01540af8465090e1234240874b1a3e349469087df07d61374793841a80a3014468b4769a42a3492028c819083e014468987690c8a347400b8d0b004600a4012846508d203249868c1b109a343a40cc41f0fb234a43228d1d004a031c3b484751a4a19442af47d99032345c20f87d89033206406386451a3a014468985d3002e342c01282d51a2a08248628b1109ae1f646928d23034e15246904849800a43ca3ecc6450fb2347240cc6451a3a11dc0288d130ba6005c68581b100e2057c0778eb305ef191468e80171a1603bc0118029004a032c0d380c91a4211fc23d8d251106347a028c02f05ee206420f80511a2d20663b486451a3a005c685802300520094232847708ea11a46948d251a420b9474891c50192306c1c9879485ef3a5400b81551cfe0bdc0d3841f1a42345c16b924f06220d0c60d83d701aa343a17bc2f71a4e17943228d1d1a521f6623b8769802e342c03881b10e5b03bc0af8eb285ef346c0aa86451a3a005c685802300520094302872d05ca07643b4846508d2032489282f68ed3005c32281550c0a1cb417281d90b96342c0d880711a3a01540af80ef004600a4012912f0e96209c8e483e70fbe1ca483b815b1a4a123406482f7086210741f58d1f0ed21b942af47699102191a396ce7f0cf617e433e810a8e330da468a46458c8a122469280171a1611940dc847d1a42069c077815f0906347c03a8eb28c8b00c483d45959e4a349a0aec067000a090a081c25f1ac21c6202bd0e50a99005e01880171a52015c40c815d002e34a416d8d1705ca344c6ed82e71a36107c0af8d19183632f409e806b0e5a343a02bc15d002e34a41728d1305c2345416d8d1705ce346c0808d0d020a040c5f685cb0bb6349c12e8c9a802f19140ae81011a1a01c4082810302be2fb400b8d1705aa0b5c68a8d1310921e1c3b485cb108a306c12f8d2700ae179c68e40579a26015c23b874301aa165468747699092057400b8d1705ae344c02b81011a1a1914038815f0ed21d0c68c8c1b01aa) (q (ReplayFast.packedGroup 6 0x346426e8f3e80d3004c11d80250b9e17446948d1d05b636c2009cd1900d2004c05f91668027306c02e8d1304be016c0098d1b059e06fa034c23b1836005c5f6806904be09946898d111a32082c196845480d3137c694823b0c0a00942c0815f1a2617f42a091af0192345403482d900e6211468d8789243228b44438d2482bf160426f8d290476181401291ab08ca109468e867b0842348423d847f2256347c6928c1b07d6057c3ed917100ea10e416b8beb221603540098d0f066e07848a144218476005c5f681a70842344410586ab200d10962328017084a17d401b824f20e917d660d82d70476009442e8d21087e069c8c68f328b0308ec60d85811a260e4499c8d1103b210848688d1c8bdf43241294421983610e401e84652502019c68f8729090a1f5469284211ded160626f8d290476306c01282d10a82032403485591a3a11dc2a4454185a208ec60d8025018e11940ec85491a3a217424484831a42349468f843f0e8215040da81bb0412343468d8d1506d24c4c1008d108a9310e42b841d99836076400944df8476306c012805105b6348406481a7087e122c2438d1d1a3e46643ef87330a92152c940803d1a224ce426f8d128a97306c12f82651a264ce46884549804a08ec0288d211836121c68f848b1a3a46643ef8733091a349421f81a709be344c2fa80651836005c5f68003007a34441059007066a17ba26fc54b18350f2e1e58d0e88ab0c848034435a3ba346a20acd171a220f9e16a913687bb0bf4144827082bb059c686409f9a3a344c1618059034e11946e78d29090e123468f8d2500ea3c9c04f912f104e4374394815d1835027e0d781b91a1e342c04f8c1b1e321f7c399806a842b0ba4694848d1a4a01640d384650416084c6888d150582210c10a406197de01821c8c025072246aa1c9cd190726345c16b82cb00e642d406a805d004a0cac1398d0b1a420f7449088d5260201e48e7885d18d90f7607582d7004a11943e291ab00aa34a21c9c2cb04da01cc85a80d500ba014c00b802505d20cf413382611a32349c68890bf041611940278af71e4a347c2378d1c867b42d468b841f002e009474a8d1b076e0e4c19e8d1906560cb41908d0b196e288c88243939a36345403c8d0d190e0d54456433da16a107c00b8353061a49e43e083e72236440c65b833d1a150e4607583399a420bde68c827386560c9419683211a16282c68d424784b6107c88d806a837f342c0db8d4e825f11dc69182c7083e10dc0978d1500e606fc6898ddb0e4906fe6918437064a346c1958d0b09ae06dc612412f858e107c097933b067104be21b8725086900560978c1b04e6345c69384811a32005417b8d1304b60b0c20f83910b9606fc69186c10c4e171c6888201048a43bc3948f92837f349c2e5812f183609cc68b84811a32005417b8d1304b60b0c20f81bf048e01aa1c8cd271a320d3c31242f78166179432b832b0726342a097c4811a4e009417b82731a2e0b0c69383911a320054687841f09020f7469186c1094218942bd85cb0bc6349468e812f035e1d2c26e81411a150f7669382731a2e0e4460d80151a1e107c24081bf00d61cbc3bd841f0902009425088b7116a158406482e71a3606b486f43918902009415683399bb6344a00ac481004a03a460d801504b60bde68982ad85ca179440640158672348c074841f090200541568d150e5244849038d1305ca0bda19cc0e909024652156cc1b090201ac0dfc437037e347200acc1b01d21204012807b05c23eec8e6805f002a342c68e82ad1a46135c03591b71e32206217bc02500ba179478e93311a2a4bb468842ab87da0f72139c48117da03ac16d81e909be34620f4c5290941078668d83b522e5076606a8bf2813f134c7fd40138476107c68b81a71a420094034885d1a3a03546878d0b0026135c69181491a31004e685823b083e345c0d38d21004a01a442e8d1d0872027c04d809d03b234948e2805d1a2620f42e88013213e10720eccd0b0476107c68b81a71a420094034885d1a3a10e404f809b0b020764210805d0ba2344a034cc1b083e345c04f82db05ae0b546948d131a2a173c12f884503c2347421c806883c3069c2138d2083b3009406581a71a4208ec20f8d170e8e34a442e80c91a3a11ec0af83eb1a3d07060ec81c11a29076631f844924ee4cea0e0c4730fc607042e5864283830b8c3aa9121002e009412981ff04e60d4c866909d1a19057e21c92ea80af06bc994405181d61d1a011cd0f183601440118d1700be34742378d1f1a322fb422a894a80a30154012805105b6471202ac01700560064016807d0476347c693846f1a3a178c9d5402380ba008a028cd0f1836345c028809f014e119401280c9109a344c02a8d1b076e0e4c02b85610af63e0c0f0865700061de42fb85e522363474715871e80af1194012855c80ab119401286f90aba04a43bb405185ca008e4268d12802f00945f680290046005c68586451a3a014468681070212015423b847508de11a46948d251a3e348431486830de640f41558d0f093a0b9416d8d131a2e213460d405580a2343400b8d0b02be03bc0118029004a015c6928339038207a46948881091a032402a8d21261a473c68784151a2d015602a85491a1d01563228d1d05ee344c7938029004607a469480571a4a3a2c68b871b1836) (ReplayFast.packedGroup 6 0x348400a8c1b0026096c161809f083e15c421b8d231bfe343c09f8d0b0372150c692409f80c2344c02d8d21002a004c1618c1b04b6107c1b140158ba6174400a8d2880cf016c690801300c2344c1618c1b04b6107c0128d0b1a32019c2e5809f1a52005424084390a9211d469280230b0602ac21a825b1d121e2c87790770e524b4400187928157135c0a48d22813f306c00980611a26342c02d8d210586096c20f872508ee220c21b84dd1a463494043c57b20a5019e00980611a260b0c60d825b083e014c0338d290ba611dc4ce8069909243e2033c05b1a42004c0308d130586306c12d841f002a174421c90871a3e18b468a902d1089016e207801300c2344c1618c1b04b6107c0128dcb013e10cc2348d290ae2172c0338d1500f60b84064805b1a16021c43d8068810f06dc68d81b90ed101a6029917880cf01846898209183610cc00980611a260b0c12d841f205d0186009841f1836018417282dd1a5234540348d2101563474219887f00ce021c69340ab80c2031c792801300d2348460d8d2704ce10fc51d4067807a098403387310f4e0bc2034c06105ba3454009841f183601a4693826701561e8c68840ab80ba005c1058f370416018416e82e50172017400b804f006a0fcc31c406980d244f468e40878be23442034cc1b00d201841728d2905ba34541718d1b00260e4c6878d19029204ba034c06105ca0b742ef93952605018602e8013083e306c029802517da018469091011a3e01d40438d1d00d211bc1f5826704c2349c00a8d111a3234a4998832506560c8419682c70b96177c68d8d0b0d0606dc8869109083a207421b8d251a4642343609408810f0184690805d004a11f4064802d0476349c2f5925880d30184690805d004a01a4692847f019211fc60d84a1211a22da034c0611a42004c60d8069087210dc00a8d231a52021c0d781b91a1e04fc6854087858e11bc03a841f1836014c8869109010e207477b4087858e107c60d805325121ca42e58a2480d311bc03a80611a420174009841f183601a400a8d29058e021c8858f2b0b9600f49988d10810f306c0dd8d1b03821dca034c0131836009411d80c9090234a42e682c7189a421a030c0611836349c21f801304ce28ea030c01300c2347403485cb0bca34a43f68c1a80d3018468e801305d2306c01293311a2200f4130815f0e621e9c7aa8253042a2032030c5eb00c1004e68b80131a4e021c0348d130bd64342034c0ab1a42345c043805f004a07a4034846d08ce34a468f82db00fa0322034c22d03b234541648073183602ac69081a71a2e01a4029823c845b346468b923510f907a60ec8d1504120b2460d8d19015634840d38d17010e014c06384650912122c6928d2903d231ac0dc8d0a83d301cc897879b07b9076660d81d904ae10520ecc0ab1a42069c68b808700be01a40128d1903d246bc0ec84650912120c2458d111a4a347c694820100ea4ebc16890dd04e243e20f4cd19015634840d38d17010e017c03480131a4e306c02980251a2a01cc16488450f12437411681e901921194244912f1a4a09c663593991a1507a603e81e9119108b668a8073034e306c02982db05b234a468d887d134507a62ee85e30c7107661f38d168157345c01280131a4e021c23e81d91a2602ac02f91af1a2a082400a8d2900d20bec144854d0f0e443c13841d985ae17ac40640ab810e11f40ec408785ee021c05581d983d20762055c421010e4c0c68e8013010e0054694847705ee01a460d83eb01560354687822d083a1f5c887830105f60b541448d15041209c2116cc1b086e12842c68d22815701d40098087002a34a41688d1d08ee306c029881b06020bec68c82d5051221f468a912f0412462a043c2f71a3a01a40128d21045a347c0438d1500f646bc8d58d130796016c6858c1b015621c416782f4815706ac0db80aa810f34740348c1b1a4208b468f91990fba4374043854d1a25021e136822d05ee004c6938025010e0ab431c4421a27e344a116cd1d1a4211a460d81a705ee014c012807d2356344c11683cb1a2a0c048e08d1905b234a468d887d20c21e2442343cb804a4f4c8d7422d85ee009403e91ab1a263474034822d1a52191c2348c1b034e014c68c83c71a3621f41c8d0610f121532116c469183610cc0d3806900a60b4411682571a2234641eb83c71a1e346c0d683e71a2a23a4830910901790bde06390fc85eb3cec68d422d9836069c6c541e185ee306a0eccbed07b234620afc4331e6502ae1e58d1a80d302ac8e08d2900d2344c2e98d1d0b964342055c0691a26172c055924105fa34a406385d3017f156468e40ab802601a468982f502be348414485cb1a4e306c31286210b6a02ac68e85d30866142c69480bf1a220a8479d8c1d2086121c90f40bf84ae080401e8f33045a1e0c39840ab8026172c0348d1302be348401292cb017e1224055848b1a5102ae6928d1f08ce01d40d383b51836014c1688f3b1a361b9c0dd80aa817f017c05f80c882bf172c01280151a52174c68e847d10ba02fe016842c80d3172c16b9339267601a4690924f22960bf2034c5cb267634540348d2921a2347460d85770a163492034c2d72482151c1804013983608ec00985cb0a9601a4689839126720764688803d21a234742e684391a52019c243848d0e52347c69287d51e32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf1e275895287271a2c41c86d50f8e1ecc80185ba8723167c32d93650c650d8e1c488af255e21d442d85630fa2391a19ec901255d0ce601185fa865b0e24376432b839e1be48d143238356077a17bc3070b810bd627e84910a7e3222178c6a70aa2194c37d42dd8e0e0f8c1f08e8b0df90b2634f93370bb10b0e03f828d1cbd0ab61fb907a84e700bc0198c65081909c60249226848f1c349c5424586964d12121c47509ba108a11ec4750ace134c20d8fff09fd08b62389308842b01d44554209815a02dc0fe420181f605a20f4c51b0a6e4ccc28841e18cde41f20ecc033050e0b84120413d845204f418e41c186d21d3a0dfc27d06ee0aea0d3c229060e44520afc135061a261a0aec26d06ad04f69ad85bc825f16441b541038a4a275a05fc07d090a4c5a057cbb3159e2eea054cbc50a6e2f5a053c37507c502960e48db2813f19e4340834280cf32fc319405d80ba019a034c3eb0fd1017e2548de480b70464970405584fa18da01ec3790d220fe2012c6cd0d122182011c67f0cee0d0200bc2e72635005607d8f2c80271b6473140118cae121c31b400f8002001607182a52629000e22792768003000c0078d13224e004c0758d21001e344c00280151a16306c00080a9014a032c16989b11a52018c39480110f7d003e68c80151a16306c00980cb001e344401e8001059e346c1648d15000a005c012915d1a1a0da4866400f80020b3c68d82c31a2e0f1c1649098800b000460d80051a260b0c16782c904ae345c68d8d151a2234641e3908e800b000400980ad1836009474a8d1b058a441c19c8d168007345c00082c51a360b0c00140018002001468e80a7002a342c00980cb016a306c0078d13004611b42338d291a3e0fd43c6883d240a349a011c0151a16004c60d8d21261a03ac687884d1a2d003e0028d1d014e005468580130196306c0078d110046348498680eb1a1e345c130809f22060cf498087a7042601546dd8d2880ab004c0118d2101d6345c9868d0f000a347423c88671a4a428468d4023800a3474235846d1a4a34a42fb9220801f004c05980051a3a082c12985f7145a34a2002c0151a16004c234847708ea34849868d2900463492000c00f0002000e74a8d128003000c0028d110402479400040058006004c06580551a2e017c1da800123d61cc2000c0030026032c60d806300b60004002405f80aa345c001800f002a342c00980b3183600940348005036206e40d58d0d1a4a343c986805b0e5243bc02f8d1d1b9634a437c83b321b61c6202fc013000602d405780ad002e013c1f6803503fe017c122405b8026005468581ab1a1e4c340dc8d250196306c0358f2719ed001602a8d17000600546858013019602d460d8053104e44348798b710e521e24002806b048a106402d4069802a342c00980cb183602843c640558006005468580130196306c0738d0f03561e32001c0151a16004c0658c1b00a6096c41e82571a2e349c68880eb01ce348468781ab00aa209c394806900063aca034c013019602d460d80650866438a007c0151a16346c0db8013019602bc60d8017001e344c034807300ea002468a8d1f04263cdc68881031a4203ac05f4103802e01cc68a821300ea347c00980af1e6e344400480151a1606dc0658c1b03c202fe04f8d16815715fc588409fa23243847c94069802a342c0db80130196306c0298827221a1dd43ac8069002a342c0db80130196306c0298017004a348498680eb1a1e345c87883b71a0a34348458ca080d3005468581b71836014c00980cb104e1ca405a80af015a005c5f6848f03c2345c0768d1906420cb40338d11007a098479e8f2b1a3a10fc2ca40678416401a007c0151a16346c0db8013019602d460d8053284a371c12f825b1a22349c68b80eb1a420154413910d1d661ca43c48003001e0194124843300b7172c05f405580e6105c68a4015a036016c68b80551a3a005c0128a2b0026032c05a8c1b00a608fc12d82c300ce174c00a8d291a4203b421981f703da04f403582470e5243bc83c82430aba002c37c86a9221a346c38981b302b9019e02d8d170586306c12d80551a3a28ac00980cb198215c202dc5ed0026015468e8a2b0196306c7528d13059e371c688805b0b96174469380618b8e188202dc0130196306c1678dc71a22039c68781ad01d6348421980530206349c20b83911a2901568288a2b0026032c05a8c1b17da0154690930d01d6343c0a98d1706560c9c19783231a26346c6d5825b058606b42e5836280ab348c5158013019602d460d8bed087a016c69480551a2e039c687815304e60c9c19783231a26346c6d582cf035a172c2f181031a4d016e02d80551a2d016e60d8d23087a005c00980cb016a02bc0568bed01ce054c1978323213636ac1fb8729098e00d401b806480ab123c00982e920ae03b2009c05b1a3a004c02a8489189a349202fc5cb0ab1015602d90e28027016c68e83ed00b6347483d805b1a3a120c68f80750856172c02a801300c2344c1618c1b04b6107c029806880ab016c68e80551a5211cc6a8405580ce349400980611a260b0c20f8c1b04b628ac0df8d1b00b6347402f805520cd019e00980611a260b0c20f8c1b04b628ac0df8d1b00b6347402f802508d611e42388d211a52347c173910080b7016c0538a2b00cd016e0308d1300b6) (ReplayFast.packedGroup 6 0xd220ec9431645040e5a08347083a19d40818a1116c2276c5ad8ab3145619bc247c377091d28ae089898d10c61ff43b28b4a82073afc081467582061c0c346939d068d14662f992a28207040c28c86751442230c5b48b4b16b621f4512cb53144714d42b14a218a52040a33ac5310207040c33a8b6913b62d6c2ee8ab28ceb2d2c1a3810316c20de45108675091e19ba510c52116b519d608188c316d21a644c68c3d1565123e13e8d068207123c081466f8c7629fa081c10316962da4559893f13b5123e4a18705068e0de49ce86750cde399c6f38d5d093a123c4a187051bd9123e4a1849d0e0a07c424785510192023493a846308a2104a50dc1131e05285e83686029423149429089d894170ee413689fd85d24df21abc531011a3972081c51d02050d1e1a38357141627f24b0c37d0a622582505c943128e1a841bd8351073e0b724fec6a11bd20e7c6e28639818602c41f9c2fd0c710d1e5a08357068e0d5c57883f316a614745b08a7f156618ec115898d07250fce5a987030d1a40dc55989db02263afc1a78b5b10fa41545a584e907e50d5e1ab8b408c1707c49704425812e0aea1abcb5316c22bc41ab819516d218ec53f842516ca1f043248fd3089e09dc55983070c16271435a8701840a2142305c943128e19745f28cc50aa6044c44989da884b129c5598027860e009a1abc1950a3a129c20e8b6115e2263435486d50f7a182c2128b670b561f043248633089209b44b285330e020e0c5058356884b1474253841d131a27f421289c5114910964a182410d521c149b493a10df60ebc1d88533093a2594224842493fb19245b2460b8b9627f43054a0b860e2ad24fec51d131a0ff24f8c64f188d274e13e8cb900a926c672a916093471a0c2f9c9430be526363668b52930f19249c440c1873e03024b2c6cd2061243e073890e92a7093c6f545d39fba3de42e98ff49297322c670856919b9142e29085370a15249e279856292430dfc04b82bc8137026c03249018e0a369a479c28506e123a64f1926a87bb0dd41cc8d7507b91996318863705c23e6a2fac5f506321994335898c8aef1a942bb48e78d22385c26485908b5316a410585c891b3284450d48cd919a239a46ac9f113d615144fe48cd91b205e40b98d3c90cf2b044338ac8832b0654309c61316c2186452b419596d20654530447388da11e4239901085170a2c6b141cba7b61032006cc25001a072a464c06f00ea3522097c12f219922de0ac8dd2916b0bb455248af89522c6a456c8ad0aad20fe06e883e915b157c38286fc915713bc27c8a48910f03fc55c82388f17493c063881a8b2f16942c9c78b0835115638284e50b2e11542c9488380aa121c9514881808e08e243fcbbf174214ec5e9487d962a276c0ed8b5a90f7190c73d883c90eb16cc13d8632836706cc0d881ab036e3a720d9c875035206cc72148759c6a38ba1b9c37704fa0ae2097c12f06e51c5603d871490e302c406284a090cf2b5c2a28ac290c314dc29a8b4e90bb1a4491c484d89f613e453e4849942e2884113822914dd211e08c819a8b0f3fe42c38f7c908b188c3c1484382de066a41ec03b01aa018a41cc2fb1f5d1f0e02787c2903b01cc160910c903703ac250460b956a2bcc5b38a3d04524ff43058ce890330dfc502480d855a180a3c9c1550f251fb613d85b304391fa6312858a8fc7080c20a47dda6a230fa3ecc4fb0d691f1622487c18c9249da3dfc7b702b91e8e55f89651d0d175633485d48f371a5c30786b08f2b0e243c6415d8db619249d0815d1fa51e4e77283ba8f1f0b9c1d9478d877644ec89942b784a64cec16b82b68f17193493b478982b237543da4787809e171c8c84783943e3fca33fc0cd24250fd633f83f48eef14940898bd88ee73ae474c8eab1c62213463b476995f6272c0898aa6859f18bc34142cb859e0b2c7b2475d978e2334502474b82e6391a3a4c9ff15b62e1c6278bd08e8f12a42a284e082471a645a5411b8236048c01a4411826610422c1c1a90b05115607484548a9b13b42a6474183523c8a396c1cf14611c962908c7c8e371a7463447198c2a3f42379c0cf1f0119ee0fc8f8a830314940c0465b84b64c9a329c46f280d078629481e08c8f03ac9214645819a3e32321c1731e2518e61a58f42895b1b942564021805a00822ecc5290bb10bc638282f08c5301bc7c2416f838a05ba1edc20d07b509fe189827e8ab712142ad460786f236122fec3111c6d17d63448c428be3149461442b18a4a0ac2013c697004d17b62958d9e8043006401045e3861e334a2eec52518a1176638690a68b832d1c5ab853b16a11656836842708c5164602590b68b07033c8104581851a3e72216cb9d08590f360e39304878b0f141e686e28aff06ec3a445778a0a36e216ec70705b915c6303863b1975158e89a84ce8a9b148462f424586fa09122a5d33b06d51526127821c8a8f04840a945418a52461a285c4a726ae144426fc10d1b7d131e3428926891f07c49c344838d1e1b8a22ac481002d10d630d9378884b10340249062884301bc02980cd2745107e58f811313a510763438689167d106e31b8631082f0b8432b441580e6448a209c04d11e50fe6142821c87eb0d0c1a282e30bdd0fce20992cf1ead0f9e350877e85bb0b7437f43dd87320b746a343cb84520e4a0aec38302b9)) (q (ReplayFast.packedGroup 6 0x221c3058d89148e18364d989b48467181411945f1967e13ec52341318262111a2b1c25305ae0ad2223c4471476183c5b244478c32183452e43d5915628fa0a6c6130c0a162a098c613047618145f88e6f0262100c5f941318c26100435685091186184c30285a317e21724118821f1b1239bc5f786ab0d1e08ec01a8a4907aa0d2c56b8e170e1e128c339814d13c207440fe82ad088e0c7c31f88670ac604c42f88b4497cb168c355823b0c0a102c5f24bf38b46102c5b84bf18c2618142d4d3db0467168c02786ab0466433c2d44bef8c261ab45f786050b4617241188e6f17e21a3c11d84a1080a100407480350d56385c284814c97df2fbc3094bf188fa12042234bef8c0a114c7104bed8236132a5f5d25b0b3116a62d48d3480cf4cec033454b8db6152a1d3c135074e0cfa1cec34b073a261609a833e87ab04cc70b814e82634abc098885107aa26123c7c1c70f1d292e6d08a4a97cb100c69a824f16e107f605a80c503f9219e4f086ad1186219c4a18f6d189e2d122a9c6a90762154c37f433da55e216c3e888510f6e0e2419e8e69229d23d6252853b0a42378c96a8dbd021a04a447a4bd986fa31fa5cecf110c692cf659e803496e31a4420e8ad696cf3b544394a41829204fc1a24a3f947e13cc5204b5d875e03225abc3a5074e03225aac3ed1a612d3e2968b4909a20ffc08d4b49880e10722d6c5af0cfa16b408d84d0968f0ad444082b884e309c42314b3f946a13bc5194b3d809a13422a3c1f10a8d2ce628e8a4e96471514a054b1b8cba37c2579d34f091a18220bfc51b02fd26f618689bc956b1b3c64040c186960302556c2c50f41005e0fb8016951f12a43c4c51f0f11029e1cb80a6916f147c45b493f8a4a24fa540c5250a3a27ca19cc6ab05b20b6c19c4a7d86223a023e6d12d0f9a453a22ac70508a929ee2a284a909de147461084ce94f3093c73a474d873e1d324dec397137a314a512c1330069288e1ce80c8944314ec2798130943329243414a17970e286450b8bbe9433406429289f8942f1ab427c8748941b0ddc76149999bae1ed22cec5290b39250e2e085370a8a2d2243ec37f0f7f025c29881a08cdf1f4458f43fd812e24f21c8c26d07210f9e3378b608797192c32680c8868f285c93b42f18aa626620bfc4f31445040e0bf8514804f040c01383e7068e0bc40138b6916c20f2c343898d0c1219241fe8b648e9b1aa41a582dc8797009c337837b004e1c1c42e8102804f0d1c01382f193b6147c5a9402792860bc43a6860502061c0c013898d16c22acc51d8a7b07950bc65598b6916c2009c0ca8fcb091e29fa013c10307322da41a3802713b621f45ad8b4b0a4613cc512402782061a442938af116c22da432e8b4b16a612a48c38ab305e20c1c358802710a21efc5b2445588aa1bea178c605143e0bc45064943962a040c50c8b6114f21c0c53d8501068e1a1c274898d144221f44a18b5a94f719bc1bb885c94f313a41a381031442140c5b4887d16962d6c2918a2494430d1c4ed4a1982061414274819516c22bc45b486b510a21eac55993fd14752836324824120f6328a4b2c0b3209d25260b18ac0927b14bc26884b103c523e67328e5104c2318a1a3c347020623761be852f0d221c1c371439387262862460c6ff1ae61bf23e2c39f07c915c618683a91bce37121a3c10307320d1c1bc8103131a23744608b6116d229fc5a58b5b16a61a1c33784f30d32146c25485350ae225943e28b6491bb040c090834706f223045ad8b69169613cc9708b5303a2146c51148c18a5e1a448c34783843e17b60868b1e868f040c1a383998e0615da1c9c22b14190d1e08183470476252449e8e7111f20dfc7e588dc868f06541a34387870e0e1423588c0868f0d1c081852f07262d841cc81211dce12c4579866f150217b47e58a8f09e629e22f6caad15610e665b08393068e040c29781211dce12c4579866f0f062a021c9c347020614bc4c684e902422d841cc84b115e619bc3c18ab516ba17b45aa851b07251e0e4c686b5114a214458d93cb14fa146c53d43998d52040c0908b610a5e101c1ff8a49073219bc3c14399824213a49708a2103a204fc1a1838307312c7e9708c5712412c6e558851b155d2bce1bf809703c52a065798ab505ee17b62f68ab494433b9c0a49016884b0dfc21249d5a3aa0ad21a3c1030e0a0d1a406c67d0d0220323c1c69109a21a0c274859f0b7220cc3e387b310ae1ad45798ab5225a17b61158a8087332c549538b68868f14bc2f6850303e2117c2ce4103868e040c1cc87831f860d445884783968228844618a210a120d1c08183991f860dd44ea82dd0d4e41143c149d58696040a2b1c9d90ac627524a1cf531b1e1c82473c94311cd1c564a1871487bb250c1ee4455928611522c8c9430b21046e4a1811a8823250c2084b11928635921e6c94307990b764a182dc817f250c05f4273928609ca57bc943200d01464a18050802f250c00b4ad7928639022d3c9430b4d2b264a18dcc9587250c59e4ac192863aba55fc9431d212ae64a18e8a8c0f250c3034a9b92862fc208ec943023929be4a18af6893b250c24e4a4992862a6a449c94311250c564a18314947b250c6324a3192864c12516c943261d21b64a1886c9457250c94341e79286079a508c943212919d64a192328193250c06440359286) (ReplayFast.packedGroup 6 0x18fc93b4d139f72344c9bf4d279a4e146c28f89fa9a4f2ecc29189f49a4b14ec4f44d2390a2216c3d587b70fa21d2a3a4c6ad18521d22584c6cb16113486186814298c31c145aec5530d52195437d93a10aa22d720a1ced318c2050a56bc699158919662d58ad687232d8c1c483908b6308ac32c43f98b660fe209bc311026d15262d7854888a316c422848f58d3a23d264ac51d19292fae3868bea83f702b40fd48879ae2221a1fec37f07f9040e28f81028aff0b4c2bf48ab873e22aa2cbc0c70b2d347e27d88bc9a3b3f2c50949d386ea205c3a649498c922402243c27d13a6395c5068487129131ae3488c6a9a37189c606493b90a220ac49d4d19a5264b1a576c2e707c92bae57584ef15d9345e34783029a2b0de46834c5ba1021c52223cc5b088d042e1868165023204cc812810a9a2718fc7744d11818e432a1fac67d07e934369718c5326763432687caf3269e463c2ab4c3b8a5e006c09281e297b314bc5ec48cd9c2e31d22a7c8cd1aae30ec6b4854e9a1b26dc19f4603a0f6180a685c27916e134261cf81f88a930c3c2a441f983f20d2c1ef424b84962f22682c30d06053406386839f0c122bcc2a981fb0ca90b761cf86a905b92fc642887f717e133f65dd83bf17212fc65f88abc917b044c9aa88bd0d5d33de7a58cdf04c23ec23a9c7530cfd33ce5c68b7508322d023f0c7e10b15316e99d824b13a92dee127854918b62dec09a92ac826f1aa409b48b5916a298210ec21d0d05331e03d8077015a02e46634cef8a5a260c20e421d843a1072674c6491e1504de1d8813706910d1e2d58346916b22d459b46558ca2193c06443a18e0e0e8432a4cd384da112490f43a38e0e1a9c32487c1130e1bf424283a30aad2bd67438a2e875b0eb457a4a9995322efa24ec49d20c531be13e8c6e98ef31dc0134cc58cee1bbc31846ff82d6071c0e486fe860745dc18141d98be6076401a49cd962e27325cfc6990d2e2e7a4e1c9c30a4a14744fa49b99372149428f8a8493772c1c31d8a72937326e428e89ba970b2e146e44cc1880200d265ec5ab0c661cf42fd4cbb812a00d264dcc9b15492a6631d8a9896b316cc5ac4cb98a3a14944f44cb783fa26b2650c63b137d2d662f98b5900f6294a5c0c5b103b307642284b598be618ac05c8ca0923b2d645c0891c922b245421f8d0919e532ce31b82870c61134628284d10db21b1a654c7090d8d328e0dc8ecc994316c452990750cad1146228863696131b3c5844c9d815e3fda64dc63b17a1324e8f3831e98ff114490f4c7da34e206a63bc61d156d31ce79084331e3531b623a846b19dd235e018840c914f229c46b4c21984232c2635c52720f9297e2aa8a5e8b9f31ac2e785d11fc531ae7b985cd1efd235e7ee88d719bd30867b984331eed2f26008863294bf17047f840e781ce3a0a143c2e1050d294e319863500fa17ca525c04d081929165298a451496297a496c5c71259250e7948d6b051e3d92179c2f322f6018a430c365152117064a185c110c22d7a000c03b0072000255bcc21156d229e4538cdd085e3362453c437114d2ade6718fed08663f82057cab7015d2df691091e7188d2b3e30d937a815f2e6c5e48545015d2ade5678dc1015d262e64b898b1925270e5bf851f13cd270655b89c30a3a270255bc5250a3e2ada305c1210c152a065408b7d0a3e27923a5ce590e961ed2333c07b00ee4d3225fc667097d2b0e2528ac298d301ec03b82ba97132e24064456d8a4a15b20f6c1ed19652c865c584ef17452bd65d8851f13f12bae57584f515e927365ba84f5168122be06d90e88fc31ab4312411b82420ddc7338c69023515b628e89cc89b32c84457444390b2209442b87e10ada13642214c69862609e41b889a1040131961768a9098af4b845ffc921121e10925f3ca6f1c35229629188a48673107413c93b485af0b5c19c42f18e0a0bc2336c68b0cd9151e28185468e8f1a743a34581819a1602139c02b04e528f62008a3c92a716bc4a949d386ee274a2a9c7050aa5232603888c896df14845ff42998d160a62561c52117cd185602990f2877b148c1de421580b208520d3c615034d1b0e38486c281eb03d4639427f805609fa161c2e9058509ce00e8272951b036c8394a878d9e41c2426c84d151929de6ba8ac2909b29dc42684fd150d203633c880c9633277c28f8b6e945b023415743ad8a36148c4f943ab875a0eac51648af915e2c6262ac37903493146090867a989f14cc7784c4d86ca27b2481c1131205310e52a84f3149930f62798ac498532e1c2778ba0984b2b4c27c8abc8a9f355469f854f1d2d2dce62a8b728aff11e42bf44c18a4a044c2604c219c4a337421c8fda98371a3c2a04bf3844a28ea5f8c3bf15992fbe0a2814707c52fb60618d5a967f4ea491286fa8ac71be42cc4447a676158a098c447167e04c25f2c76906392cfe3028a3f8f8241b465148ab8d5222aa0fdcac103f60dec1f249e1820a0d0a455c34b0681011e023804b0349221e54d81a490cf0dec3a646738b464f141f68d348c2714ac3869092846710c47784131888e184c5f28130829b10745f64131888e053430c8ab3029a184c30285a327b637c430c813116822d2c11984ef136619cc4ed810d0c1519ce65485c8829b111c3028613026205341198e6f009e08ec2008a49006a17c430286131cde))) (q (q (ReplayFast.packedGroup 6 0xe0c2858af1075e0c343528947069e3afc389834316b62d2c09486c70db60dac1098679169e2d0233ccb5b169613ac52f4129875e2dac29d869d025207b45b0898d09d2141409f813b168214842528ab309c6200c1fc8c8113b6152e9708a7e814f1a94385834d014e42e2285c383075e2dac1c48b1515661c2c75f8b5b048a356c33c8b4a83db0d3c3528ebf16b607b41c18b4b0a162c5438582452172356c55989db014e2d040898f0315e1142e75f8b5b075e2dac5a5853b0d3a07b41c186a5069e0e24578830d0e260d0c094850b09d214145a084a50a424f32285c6c71a76152a1e3cb1507122bc20f6c3af16d63afc5ad8b4b0dda21cc3fb81ed162a42e46ad84e91df62d020f6c3af16d63afc5ad8b4b0d4a0d3c0f686c70aee13a447a8b4083db0ebc5b58ebf16b62d2c3768877104a21cc40787f70a761b6436d81ed168213ac1e38e8703a2276c2858b5283db0ed41d78b6b1d7e2d6c5a586ed10f21f444c286a5069e14143648d3b14760eec55581db14fe07b44ed4445888a2d024c2cebf16b60d3c1d78b6b169614ec2aa8fd491cb1a8c68248b98f92407c436c6ed16950ebe55983af15e222e458a8ebf10d922e6350834d07b921b65ad83af15e20c341d486a10e0615dc1a78b410ae241541a189db027e04ec47246799682286c4ed43af95661c0c3528027069e341482a84e916963c145a08ebf16b60d4c51d8f03021a044c4ed80c10cf238e48968a7f043e0dfc223898514fa371472983af147a38648e9819a8cf3148462f87b08a932d2c26fcef30659069e0138b6b0d2a04c43588851034e137c5b241a7804e04c45b586950d6221445b08ab3068229fc4a385ab012e069c10f8e0719d62bc4086883111060dcc43692e08a032bc438c8a3a89bf2d842d0802716d62acc1a08a7f026220ac0d3821f0b79069e04b802716d61a545b08ab3037e2bc40d38a3a87f31fdc3d5852511710d060988cf8844f0e6433c8501044e0d3c1a042278cf208d411385050a021a0433e834f16f62d3a113cebf0a0a19e4280834f20aa0d0411384b10cfa101c1fc84de844f08d417d85550b823ecc7a68227095f152459943f9895e34c43408b4f0c9a192c8a189ad06e60c7c11a85e507f12a2654a82ed149d19e628084af0cf219f430d8d3509621a04348805d1ed5140633c8a890e1214046dc4a89803200ac6774231846208bc01a40018002019212fcc73192d097612f8a8919ea097465a4a8984ce096c7c4425f9f82333412f8f689487016403a846f22190e4e5448a431575089e11383929b7701dc03e846298f7336c670850d18f5165e90f859726212076347902a84972144427880f203e344a068c0d11039019e99d824b00cd36c61b392fe8b371d543ea84dd08ea166a6d5cb7720dd2cfe54582ed16390fde1fb8b3e98cb2934593cc65164d369e32483469b3f031c8ce48d78036235a654c6a51951363e029805919b1362e23c84771fbd36268fd8fdc9b0b48848f386fa8caf120432b4d759ee611d47bd4d7382621e5a682c61b0d89152652b82ed15390ece2928ef0874f09e42a441ed8d1e0dfc2e185c7088e29f449082d906020e9c1d981ed1a0928f61bf8f31121f0aec48782bc80b7100402d8a3c9ae3392465f87449a4b4cec724836a9a1b14dc6924a3d9cde00d41188a3c987f4b1c8598c3e88071aa434785c30805240e346890293c3278434149038e0640da265c5251205080680e820109952d760f887051a5e1aa43478b5d0b4a2e04046840914920c0c3418109108d342e2d28bc8922b24547134c358416019a50cd0b90e1628641f14a6594ca094a51aca01146a2b7a532cb770bdd286609f8990881710042048a488807102c2618403143128d60898b8a90770bec0ca86271e890ef613e8ed3077a0e0c374c8790dd9167e183869d0a461b2c0ac84a90dd23b8431f8811102a20ec3de859f1ddd1dfe68686ab1379180e70d84490875089e114822714c916b627584f714690d062bb86d90a0a1a9436486210b5a1b6c782877f0d1a134434084b1095e053c09a8d71003a093c1a086030766342c61a81ed06024df26b8c4b10d02107457b8049057a0aec48781529ad3023c07642dd86f60b726b2cd6521ee284a6b2c227045628726b1c63b142535862ef8ede895b12b43d64d5d95e6155c9a740a7861a0e5c80280a69a9f0df40f78092888b2d2c5598b6b088a276a5b3cb670e3520c61868ed28b7316e43318d4f1061356e28290b89aaf05cc8ab4d55889e2e7267fc63b19fd16c631d85b09aa70f2c3194d5185fe41347f34a258d5629247258343049e28926a7c7fd0e4930ee0488c3a83db14bc09081ec874f0e9c09a833f1c220542301c0c705ce180a4c2c3b1130924f6090893c9a930de420383ff1a7d042e1bc853102150d663d587b706b1351e13d84248343025c1bf853117fe109449092e1034209dc13d924f01f60c049c993669a8705240a392e08217024c08584de9947338c3a98d9a934710744d145918b22328c7194591836206d473b40df81be035c66e401f803e1642243c48706e5137e1208633050a00d2049c11f0125007e019801e86b31ed426f83589a7f34fc30343ab8caa402a04ac37704fa06fc04a808f08a201dc18a8a7718620eac32a844f0c69050e0df8143012a0c5269fc28514ed34f631d8a6a9a53) (ReplayFast.packedGroup 6 0x346160883e810b42bc61080cb180a03ac07280e91ece35ac7768cb100de00e402981ab1efe02140f580650cfe3ca4108872d0cb61a6c0688f730e420f6c39b8f6508a60b047ba846f0e8503460d58f7f01d63d9c65880e51ad6021433f82ab0cb502160d58f7f196203a477680e51ad603ac7b380cb0e56446c39b803d04220bbc6fa8085084e32c402980391ee635d421c804d01a23df47b28237097a3ca211bc5c70f2608da042ccb1007248647b98439009a3df425e80851e520a2414685c70e6308dc7b2472d888210dc7be82ab1ee508460d782111ef63de430ac437067748647b9433399320a343168f6485df1cac39b83d2842306bc0d68f7b0e5a3dc20e9c3691ec906ae0758f67058e32c402980e51ad600e403780e91dda032c60284271ee611dc30a8f79086e1c7c394872b0e622a3441387370f4e3dc40d481ab1d5a396c1088f2923ae0a4c0e98e1905dd08460748153020202b4199833b15ee45dc108906f11ce2dda30ac4271ee611dc0758f67058e32c402980e51ad600e403780e91dda032c3bf87430e6e1e3430a87218072196c2e3872112561e4e14480848f1b01bc65880391c3218523bfc0e91dda02c40d78ddf1ef51c8620983d31be902f623480d9092a1fc4884911b01791c4e5fd86e28ddf1a34381939c8dd7433c71d84b28beb197c375429f85da0894369885110b61e743d585f5053d1ae634790328d6f068c1368c008a970c1c35a9363134a152c42d46878f6a1ea488b830706fe1094490826d05d20d744b3815503a21efa33cc13119950d660e883588cdf1a947044607839a40ea2facd39063a0c2c3e88aab22a206b44b78521025516262768934829f28c438a88ac820f24c4571405b820e4b841bf87bf01f601e42c4810725c20dfc3df80fb00f2053c08392e106fe1efc07d807900b624842048401006a09e48a290cc8b1310940a7c4010461041e08381190802102480a82311a8e00d2083c40106fe14c404b81a3037a40540a785a50d1e1b8c6fd805b020e1c3c0f192ff02121a0c3778cc52706113c54d414fa02a14c4347837f0dc6016c04b85891c064e0413b81e6820f0dfc29880970346405434786e30b4a17d40808109020e1a0c35c86b7029d17d602d823117fd016e80a805b081240541bf85f525c21efc07d85c7084a09ec66045f58a621a3c92d85c71241016e0f7805a875f37ec1d745ed9d461ea48519117251e334c94e454b843e1f442f645498a9204343da87a90f56445c3e58a0b24211526298809706fe4b840d181d10f25145e34485f4897f1ff425f450b8d1e184a222c5350a36218c983881303a2257220ec68b1ba10f1e06a90e884bf2cec557811313ad08b601c80cd045a3764041424584be091421c84311921091678a843f191907ce63183371961069e46185091089042e0f980c881cf069c50a4023872e0d2c1e38375061a231c1cb834b1bf24b8c20e82450c5a0a14692802301ce042c0f6441d872e0dd49718285061a0914692834b0046231c3a68df90836469c1e3cf410efd0916971830d18a60e5c35585ab069626f412281651e821b5c0028bd906050496092841c834f069c56e8cd114d907b61cb834b0efd069e52c8add153d03063518d3a807b0f1c0948b691566069c578803d043e44b43d9885b02461ac201ec1a715e204a401e8b6b01822c54559802703da276c5b4850b088a0dfc2028c1b16822d6c5948c4b0d6a0434337885a8a170c1c89689a50f66216c20286b10cba2ca2222ca7f17e62aca1dec3790752140468341a783da276c1bc803d16d6009c34788eb007a2dac0f689db02522da45a983791a5605545ad8da91695030601e8b6b03da03044ed403d83da276c0948b69034e00f458a8ab303da276c0948b69226621443d583bd15e22d3408681ef25c229fc71c8a3a877b04a45b4803d162a44cc42887f70d1e07b44ed812916d214c4123840516822ca41df8b52807b04a45b49133109e407c428880f077a111401e450188120a142008606888b0e0c0f689db07122bc41868eeb02aa2d4c0948b69169612a469b83e78c7e1b9c95e84490a2d00f60f6803d0ac204a45b4913310b61f444a289410f2e332c3c683b9058e11e40d788ae807b04a45b4913310b61f445ad83bd14761a3c09483b50dca1c3c427901f03da276c5b483e714fe0dfc5a9853728162bc4186803d192a2d021f3c129076a1b9438781ed13b639849ce8af0877b04a45b481ed034e276a0f6cab302522da40f683bc878f04a40988b6883db07b42028b60877b04c40948b69168214944e688bc875f1694204868f06ee09f4951805518fe29dc18a9013257e268480e865883db04a45b485b5004e04c45b59133109e407c0f68b5b075e430c5a9854516950ebe09485b5004e2da45b58131226621441fc8b411f9629fc1c18c6b10620f1a0f6c1290b6a009c5b48b6b026244cc427901f1f9629fc436838310621402094cab31d7e2d6c09481ed16c20ebc5b58a3b04520ef40538b4b15e2391437643bd83da2d841de89db156628ec11483af16d63afc5ad8129162a0f9c0e88b4b0dda21cc43c87ab0fa20c74555810d0a950f9e1d78b6b1d7e2d6c09488b907750ef60b883af1d7e2d6c09484451d7e2d6c09481ed16c21a1c1d78b6b131a141485c8b1503b61c842a483e716962bc418683bc8253)) (q (ReplayFast.packedGroup 6 0x37d401f8f771ef232c421e817a808b3ddc06980071bea00fc658930b02f61ce4610843f22361d441f692191efa018c08b81151ef60aac25a80450f0e10ac2848f29188e186c114887e81a332c47948f671c322e9a05ec1790133117c6b5408387a635aa035c0db237901161f685611eee001c6fa8cb10076036483d8465008a3df421f8a68808b3ddc1f6906d1eea41ec24480c7196203640038df5007615840428c050f0e416c3f8911b00c638642948beb060101060038df5039a070c0e48e5b1dda3ab40b98322800f001c7b980451ef232c421b804500d63ddc65880e508be35ac0038f73009a3de432287290e5e1d543bd880b008212d409380f901f6396c75684d7273501060228f7901ca01042b08f9109fe396c26980f902723dec3c0809880d7001c7b980451ef210bc04187f1223601ac7ba845b1ad619146584083800e3dcc0228f79085e11a404140999d5a160c7764083996201042b080d9092901ae0228f79085e01042b0910922363c6426b8e5b196204e43228eed02a235aa003ccb1000e109c7bb4007800e35ac03580451ef210f432287330fe61cbc3bd80cd01ca01042b0849508d611b42338f7b1efe3dd43c0807d06663ab47b3858303563bb2003c0451ef2117c22d8f771eea119c65880d9087a020c3f887ef22361f94003806480d70fb40228f7901de03e407d8e5b1d5a06c40358d6b09aa04b43af87f31962020e22f8f77008a3de4020856101b210f4075406b87da03e472d80fb1d5a06c407f80fd01de01147bc8c0509aa04b483b872f1962191421e84411eee3df423e8428808b010403580450a521652022c4cd01060394022806b07da31d486880f50395020e020808501ca14a404c806b1962301488882a9056604a48ff8f671eca06247bd858f1eee3bb4068843f099a1e1c7be406b810a01040728cb10ac23dcc0418f77184211a406c80bd092a172c3f8911b00d619147d38d6b1e52026429485c705662ff431141298aea15f48ff40839ee601042c6857b1dda3dec266813b0a0e396c26e808281cb03946b5845f01ca35ac0c98eed03163ab40d48171008215847bb80dd03be1df43f981291ee611a4610849a825332c40728d6b03263bb40c58ead035201042b081711eee03740ef877d0fe604a4075c45b01d61252094c3ed01ca35ac0c98eed03163ab40d480410ac205c47bb80dd03be1dec0cc804500ee061421f843d1efa3de4266857d0f0e03d43df847300690396020852b02e201fc65880e51dda06347bb81290b2a30820c6c1eb1d5a06340728eed1962010460281ff03123de20ffc079019a05c42b08085084e3dcc21b86450e561cbc39b877b03be22140d68f7b1ee211fc1e686751eca16047b341eb81ca3bb46588039019a01040b885612456160a0c2d38724323082072c171030a3ab407291b51962033439a930a82f71914066924882eb0afc064415181ba116c7ba8467092a1fc43f7911b0fca1c7c003c007089504a606e803924921912035cf7d081e32c4884911b0c8a01940358d6b000e265c12c884b0b9e0b6c89c404180823dcc0ba8f7902523dec26981ea825305d40bd8f79118601047b981511eee10bc0944151a0aa11fc81d8799039a05420bac0411ee605d42298f7507d6117c6b5845d02f604ec72d8cb10a1207fc0268c05046e3dec26e8b4b08723df435e86e3024e05c40c6822d1d5908de0ba808520a505d60bd8041184204a428440839962117c6b584531eea0f6c21c8f7d08de0fac04191fd0845020e65880cd007201343eb8737010605c40ba88d31d5907fe0bd88d701f2396c0208f73180a07fc7bc8509196208dc70b85c31efa10e409442378d761a847be8439169613742aa8f7a83ff135c0f5cb4b086e32c2020c04d02f630148c8804118ea43442d18e170d46230c62440f581fe03f41f68c05046d01062988983023205ec026919107da08f475680350b4e03d402d842d04e60aac7bf8f7903fe16d40208f291ef2021417e80c3018e0b5416c827f0ab23d947b880c106aa213444f8aef044a28a2020ccb11e523d9c70c81eb00821ccc6b587f308be447c7bb442d9ef20fb404287871efa32c4220842d132e28cc2d68a36885b0bf406382db085903d60bd804d2322016c0b8823d1d5a486409d81451ef616446588e5b1dda035407a84730f0e434428486a30ce511ce397873b01aa014c03880851e5209cc37981eb055635ac7b38f7f08be116c17e8473057e472211ec17b01f631d4298818b0b2905ee08684b5047a3ddc2668f790efe3dcc3c68e5b0f2632c406c83ed0aca04840a88ab113b2074426a84ff1012202c3aa872f273619147d388ed02f5135626a87a68acb1dfc7b983ed047a3ddc2668f790aca1e9e90b8f7a8f1b13347bc823d1eee1e343c9c43d19611e362668f79047a3ddc3bf8f7324323dec2b2812120da3dd47bd8b51136e3cd23bfc4cd1ef208f47bb865b885e00f2303c46b0bcf159462e423d85de179c77684cd1ef212d422984051eea0fac32d8cb1086e009c11e86071ef51c8621b83da8cb7179c26681508bcf13347bc845f08a635ac7ba81391962396c21b84d707b73ff432242ef884e3dca00fcde1003d0b0621f803c846f179c2154211827e396a0d5c46d08d63dfc55c8f7a81a3014c03980d081d7119c7ba4085810a00f2072c1391cb5) (q (ReplayFast.packedGroup 6 0x3d5c77081db154e008c55440658e0a1c1c5698aa9187a04c435a8859104a01944e38e87158a14d456640658e0a2b4c0328705184a2af456981310d6a2b0c562406580ca2b12035c13115c5019636d86d900ca0744090819f02aa36a4566406582fe2b32031cce91ede1cf44068f9a80af0dec9b0874c808b14a468d907c808314c41bf80970d6e109201fc091057100ee2948bfc801b0e246b94007846a001c2578a9d14ae2b6c112883a800f00340038d65007629ac01f8ad110a100fe3588699152100ee003800d007600fc49d8ad70d6100fe003800d1f9500ee68e8a1c801b04c4003c8b5046a039c41d40058e0e1bc2000c0071bea32c401d803f07da109c83d8f7708ca12247bd80010bce3de2000c03f07da41ec69890d1000a3bb4006813f007e12247bd8cb1084e3ddc06c8f7f08ca00047ba80751cb606e40208f67058e3aca020cf7f007e12247bd8cb101b2172c02980051dda00047ba8075008215fc7b84041818e493201fc0411ee600047ba80071bea00fc7bb8cb1184200ec06c8062807f01040028eed007e00047ba8f73196204fc7bc8721013101060028eed1ee601047bc84d31ef601142a18f76808b3dcc0208f79196210dc0008f75000e37d401d80d900ca1ca43e983ce80830014776813f007f396c7b980011eea001c6fa8cb100760114020803f1e3101060038df51cb603c40008f751ee60fac2378c2100823dec0ad871d0ead01166588e5b1ee6001477684dd1ef601142a18c20808b001c6fa803b00023dd47b9846f00823ddc06c918d00c9010600285431dd900fe3ed87df20ee1ccc04d8e4c800b00140298cb0800b00fc0028f770ad203740008f7508e206bc03a8711008a015c5aa8f7f058e01047b34057800a308488d80051eee03740038df51c7e32c2022c005007e3ddc2b480dd00023dd43f8905a80830afc00280451ad6021460282d3059a3dc47b282a508c20f1417f4005807e06bc0038df50082001472d805710aa1d6483b87790e5e020415f809d03ba0ed4658806b1079020601f80051cb6015c0038df501e200047ba8471035e01d487d80d51961015e26e82ee800b015c02080011eea00fc23881af00ea3014658805301aa02047568079038a020c7be80871ef2109c0028f7307d626dc0b780ab078e290c29a91090846172c31286bd273902ae03c8085057e03242408f7f05a60b340e98f70810f035402980011eea00fc23881af00ea02142b380d102ea0f1a002c4271ee6020475681d1000a00047ba8cb101aa014c01f8471035e01d43a187e50ca5001608081c500f2001c04282bf019212047bf82c705a60b347b38f711eca0da498f80051085020e21c82ee810332c406a80071bea014c02080011eea00fc23881af00ea143443d86430eb61d848e48775057e07741da806b85d6493c7b34057808201ac75680790102071465880011eea00fc23881af000e37d404280530076035403287290e5e1f543e980570ef60afc0ef80c908fa3dcc1f58f190a6a1132040c03f000e37d472d8cb10076035403287290b360bba035c03f00023dd40038df50a1a1d046584041800e02f46fa403f80023dd47bd803f08de0cea01fc03f1efe020c7bc80410e5a32c2020c03f1efe02047b881ad01063de47bd80011eea01d40038df5010a32c401d80d50e3e0334395872f05961cdc3bd871500d601046b5856b017d01ae0d680071bea05e4022886b00d607741448f67076a191a01fc0811ee206b40008f7500ea001c6fa82d3010e35ac01f80cf015632c4066c053019902ae0418f791ef61854658408781063dec0558087017d033686b871e815702047b882d301063de47bd92191ee6016405580bf88be3dda055c0011eea01d406e856b1bba1fcc0754081996202ac0418f79010210dc177408181aa001c6fa803b1ef6073c04280ab08fe28c47b2871f0e561cdc22f8d6b02f202042c082891ece0b643d240ab81063de40038df51eee15ac658803b18b9021e7bc842f0675020e7bd9219010630847bd8085010d020e0038df5196200ec06a80650e561cdc055845f010502ae7bd8f7724323dcc0038df5196200ec06a80650e661fcc0008f7508de125a022c0071bea05e4022400d800e37d40788210800300340038df508b635ac8368f7308a63ddc02280d302f23bb46588c2100021ca409f8e5b0b3602ac7bd400d801a116c6b5400d801a03cc776400d800e37d40068ead02ee03ba006c44901ca3dec2a1844901ca3dec6588f7920da3dcc21b8485019a3ddc02281711e1e417c72d84d708d20214602856101ea3dec05f85850af222cc15f800d036e1b8c1b08f7081eb11a42cd916881e7001c6fa817901df114c02240e59ef23dd40038df5196200ec22986071eed03460038df5007611ec23e8f751ee610dc26980639ffa0192022c063009e32c40688f67008a265c1e1828901c901160688f671962018c02780071bea01140798ead01e2396c2e380ef100e0a24146873081df32c402780791eee3014610843d07da1e1c7bc842b09861042068c0ef0512034461083ed234e41ea068ccb1000e37d401f817a80c7034403180ef9962001c6fa804501e2396c0798ead1eee01fc4038c21087a0fb47bc842b20f604fc3558d9f13c6210c47440e5851a458c7b24063851201fc04280d1262a250a022c045000e) (ReplayFast.packedGroup 6 0x53e527804514aa010c086810f136a291c51781db1b2e30fa07cc10f143a28bc0228a55136a076c021810d144e3a3c527407f808a295450e810f136a148c021810d00fe2f7c513407f943a043c4da8043021a011452a8a2f03b6148c3b7818300fe05f40aa80f914260ddc13e92bf037e0dbc182821f0e4503e6021810f143a28bc0228a55136a076c291810d01f20a62087c04514aa2874021810d021e0484523814f144d0546523814f9e062932087c043021a01140878a47029e29843778a63061a05443528a55069e293429d92d5070615541a1813b1fe1054602285ad14a9053e50e8043021a011452a8c4b0242291a087c121008503d648780128087010c087837901ea14bc50e868b008a295452786cd029e29843778a4d007a298c25484f1088a05440bbcd6302bf101452b4151a5c2025c0e881a302aa07a20a7c04514aa043c527851b143a0624098814f14ae16c450992e103a205fc526414f880a03d2087c043021e29840988045136a29545278189007a1ad452688591b5214d44128cfb02a1043e4da804301ea011452a80a70d4a0c3451781db0a0a15dc1a7815f20aa1b6c268901d06e20db416f8555015e383c7868ecd02ee07f45158d988087289c36780f50d2228740228a55119e232c296818514c204c40c486b526c6214442788590f561edc412818b225a087c021840514ae088c6b2907f0082298c4da86950a46229408785b70cda293401e814f095628844aa882d09260bd416981d521d9062e07a818514c206240988a2f022a011435a885b0fa221644128a27143a295446788cb0512152c4da852303b63a1c85883c1070e15ca0c4c0451885061607a8a1d144e0c1c0228a55149a061410f83170f52407c6ad8a2f065a06220c2c0f51ab603d42028a57149a289c0228a55145e061462b89b503b6137c0c4c39914c506160228a55143a289c6b18d65150e146c52740f581ea29840228a4707aa04c435a88510fee0efc52741578eca293207aca47143a011452a8a4d01ea28bc0ab89b502261d943ff87b3014e3a8c513415781ea258451740f5949e28740228a55149a291c01e84f7119e232c29a81850f621f3c0c489b503b6044c15887a307820eec18e84930922055c07a8aac8313011452a8b85143a1a2c366803d149a06144318a470a6a129427b90890fea1fdc851880110422c4c85e936d089229740e892e11ac6295c30d8e20830b011452a8a4709ee2e1462f403f86fe00fa0bdc37f187504e633b813881631c3405841798a3a495207ec0fd09b505d62d78a7882b701945714159838e36c2001c64b0005054627e8af4829f13c422141398ce20fd208bc5ab16b103fe027892c816302c40fd4045949e045c4da8139144e05640228a6301fe291c52684a90a4e1aa428f88d11d7e140c53084550cba04c42998ea6827303fc523804514c6154c08b82010e0a31042a883a90aa61aa4643814f025b07dc24f8f8681ff287408b89b5149a24fc07f41298226129c0ac8789165e1782022c117136a293c28f8045145e04a451381590712374c5264129822e26d4527851f008a0c3475f8a6101de2934427901f10a2203c2a284a900be34dc28783770c7e1124093d2bd000d045e75f8a61149e00f408b8a47024e298c34a8128822f045c2a34127949e00f40938a610cba04b4523851d09f61acc4288ed5149904b602281270e0a3f3408a412989f61c0435941279d3e045e0948a1d008a049c08b88d10d5a001c0968b5d14c504b60988a13148e011451780ef109e04b45138379061a293c53d8a4c825b407c34a8b4d067a0e4425b866c82530d3c5304127869e29840988117143a025c0228a6106fe14ac0f881a5021a068410f85f119d9045e3058045069e04562028006808b3afc530803d143a01145238503149a13d42028627032a0d2c7f94045808a03fe75f8a60808b12d42f8860d0a56011407c870d1d7e298407f8a570d1e142c9c589b50eee289a07fc04501fe04c468e40ff826223446808a631672131a022c52901fe295c6b18c1f14c204c41a5804481ff14a43478613136a1c349c58a27149e02ac2028a4681f31b3452740f58a460a4c14a8d0281e72db45af89dd0bba2d12077c131226503ae300816881cf2e1468f8b8281cb0d3416e4063873e319a002c6490d4e001403140d98db61b646a840d39c1a1b0471140d197b60e2459b40cfa19e34c2066ce5523a502fe02785c8817b3edc7a8826119c902ae0ac85ec813b173c2c3409b948a28e204cc84914b62a841128ade810f0ffc59e40858a4a22f2031c7070d1e19241d089870d4e018a040c1310d6101965628065157a13bc5f884ce80d7129c12540658d5a1014040806b00ca23747e6800680d702042028adb15ca01ac5698c3d010a0df40118131154e44cc428884f10b22b3480f88250a363ee49638ab50c7e074453583ff080e1efc43a92e101f639b2042cae500d62b4c61e8081080a2b6c34886ad15521c3c7e6939d1a7a0d8c553406b920e020435686910c2601ac5669133109e407c5548ac5164615145538ccb07063522040cdf3080a04c40408ad3120e2c6c357884f203e2b3456283ff080e02142d58b710d56093c6d3834715ca18fc69b4085956604c456286ad15c210ac30e8083883239aa040cacd026230f435a885110b2203c4128ac5138e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc47f88f115a623f40ed84a90205002e00580a081b33afc4d3400b8146003c038807500de002c4bf893303b6040c2548970801701c403a800b25321dac851886912f1028e00488a08143269c75f8988802b1c244c4400b801e24ba004c9a7001e3afc005868d0d4a0c3405080a3023a00241fd8124801301d40378009069e364a004c0a1001605641b48015050624bc00483790d1a01d40c881870dc603641a78fcf1e120edc7d6415980e201d40ac834f1d91056608e868d00160c3435283fb01460284092c62f0966323a08ec00b06f201c40b28d2b0aaa0d3c0578ecc8147002c0508285061a1a94346806d0146047401889a28147012400585710aaa01bc1a780af1b31005600580a3069e01c403a806f1d92364c0b180148147002c0508285061a1a94346806d07f618bc6478e17024a12ca050c00b069e0c341bc83711a2a01d403780731f3e35e42ad81871f4601cc03a8f9f00de35e422b80a1131e088c4ba40a1995a3e82005c00b00e201cc05089ab125e24641ad869d12d102860058989135614ec4b4400b80162b1c05080a3183a311c470862d076201b4064807100e618a475d8a2b01c60c9c192877281470284005807100e6028c1a78eba81472b1c3168745039e155a050c00b0d42002434680a10c5a311c3a281c11f2d0286051823c80171c0c004868d001602840ac800900e201d40398ebd05be2e7403a807100e63af4004815921220834754821b04321cf4758870300161a3437c86491db2065c4d88ea11d82095476481611dae159c4624161933a1c0c350868d00e201d41fb86c11da2174476d41598012002c381868d00e201d4039874502b23af4767873d050e18ac758820d032e26c47548ea11d8209541db88b082b3002400580a38e061a34050c18f03221b8a005c6a10d1a01d403780731afa23240058c1d0e8a1d3c315866480171c0c350806f00ea01cc6be88c90d1a42447cb8219038236b47de8d9307ee0c9c6d182fb1a6613746c38b27117d0026346807500de01cc04b8259039205846be88c9001230746238e5302b2042437a4009837a025c0b088c900de01d40398d7d04b200246ce8e2d0799002603a816100de025c0048daf04b2072411b8dac8013025c037807502c20964464878f1b3a06f40b78d33039236b411684dd1b460024037807500e6105c6be400980de01d400580090142028c2e585f71ade497c12441bd84b2025c0b081c913e201bc03a80c7119205bc6998dad181636740de848b04e6368a0dec07500de36b411b8dae82c3096404b8161037a0dfc31481fb26fa4514120427389ba08b2120d0cd01f6450c97041fb85b60ae20dec0970c52072412c837f188e06f48aa82b8837b01bc04b80731b0207246238d7f04b208dc6bd41618d4a072412c862d188e1a340b092ad037a4bfc1ca82ce837b07246238259012e01c40378d4b1a9a08dc6a24161839209643168c47012e0dfc038806f0a6239cc0b08d4b1a9a068c6a286e7021a07ea0b0c37f048221d404b806d037a058415780350096068211bc6e7045a263c29a897e8393025c038806f00e608dc0e481cf1192350431687450aa908de12c80971b6641ac34688c9219a4bfc3a7802f0d06155c0378075018e123424485ab046e267212cc27d012e08f60378073069e35e211bd27104a635ba0fdc91f03f62422116c92312e20e2448842238a8a258a108c11700a9082e3de86e88403089445d400f801e269c0ffc5072171003e4c4800f134d07ee9608716801f42e403683510a0a07ec47f895f1272253c252800f1622244c38b87b90ff21c92007d0b90a0a253c49c895f06a21c2c346806f00e625fc2aa853b0a9a1eec43b87170dda244c1c18375273a0f845f788970226003c70041fba1721414274807100ea08040fd8973129907ee03683510e1642e428281fb102a1ef438b81ff16220dd44078821170a13a4038820b12b634646e9420ba17213a4038807512e508060fd88110ff223f447b88fb09521c920ffc1fb10221fe44868db7121507ee0388075251e2c4c4a641f98bca32fa0f5c6ad000d07a60638d54834b04c40d241df8736288a0c6c18d15a5077603d807d017202ec17c41d5914e00f20e9c035062a3f1206ac0d501b633520e6c31702b5060e0c18ad2838f1a5c358885110ae1eac41785d5062d071610588808317235429d818a838702cc8b541b7844a08a454e41ad89da00f20d5d34103f1064e01e84fd032506a635483771a560ea46838c410392316c37e41a59f9601920cfccb91631064e5cc803c831b1ed4582418b8a6a27da0c4c2611e8d06165f08cdc830744b45824029805e00a45a788d682ff4074906417d9aae3d5a0bbc65f0101057e089813d84520c7409e84bf0f61055e24783ae82a308a4021414f86f6217207ec82b04522a5a022ce19008701fc07c80a7144e010c0868a1d008a29546ad815081f303e45098a1d008a2954021810d14c2312c52381311f96057a07cc07f143a010c08680f90f6a008c51340f9808604340228a550f621ff407c8157148d03e63d9885b0d2201fc1bd852d20fe298c74680ef14c101fe03f80fd02ee03e4087804306ee09f466140fd81f2043c021814f14c605f41bb8c6f01fa02520beca47149e129c03f86d1008a295408789b5145e076c50e85230086043450982991131) (ReplayFast.packedGroup 6 0x12e459f417d81b21014355868f0b460c343418401096604140ae808110a21fdc0988fd7068e0e0c31f879719f903ce35583a9271d03b620280ed0a521aac06c868f0b460c3434180f306f207c48128d1681e7019402f815d026203cc02f8a8a81e702144df40ed8d56036402f815d061a0204428868f0b461a0c25180f2819f1ab407680ce81e72e143fb84b91515017e35585a301b21a3c1bb815d00ca017c2a0805b061a1a3c34184a3010221443fb81311a2e04249d9838301e633f4437854516fe02144fa40f3833e12e40d889de81cf08bc1d3405f8d5a142402d81cf061a0ddc040813102fa017c079818b01ce06c44ef89e91a1a32520d8c08516e9039e07389ea831727bc4d98b7881e715545c2805b039e1a3c186868309460d4c040884f1002214440781310d3203cc5dd818b09c63fc4714851101e206c40aa834b2766446420f83830eae4a9c3b19112831714d40c540f380b604c4079853b0317039c0c540f38d321a3c18686830102213c80f87ad07064ec40848d1680bf15543568509170a2d2c2e080f31c52017c12f417d86ee1a3c18686831a560424181415d880a273206cc065010221443d586ad080a057406c8aeb1186142c896821f034217c41128a8281b3019404088510f561ab40be912d01b20574202820700b6088c28e8a8a8447057402d8a94840f019404088510f5605f4896815d00b610143fb81fb10c22a2a0bec15d00b629cc0be806503f71ab406c417d80ca0574202817d010221443d58b850a1607ea0bec40515f6020442887ab00ca1fdc18b866b0971057620289cd0102214403284050446216c3e887b70f5608ac116817d15f60c1c52382251516081c58e874b1722057460d42078a52081a0bec40504562bec1158405170608b4032808110a21eac42c8825101e1ed45ba817d16fd08b620289e7045704c40328085010221443fb83bf13e9088e20280650437020442887ab041744b45f24201810221440988685106e131c3668bba8103020409886b504021a6432e8b9b09fa2d2a100c131226637bc04041fb970a0c7408681f125c244b451383170cbe02048968ae9225a0a7c53941cf8d1e23320e4c4fd1705002600483c68383002487441bd801237720d4c0091d65065e0048742830f002487d418180121e82067c5a30d5606042e493c5019e17ea0c0c02305f6171c02240ed8c4e17940c081dd0c4e10242ef8401061a1aac80085e5007a17ac127803513c2060401182fb1e164af4001835f08a6116c22c8b570dc6229c70a80ec83030ea41868be312024e8436d92bd014a0db20bbc6570902114c2c9416f82261f7418d4161935a0f7a0acc20b24210476372811c828704745da897b17762b34381803d0aee3afc1a78b7f17662e5c4728bb716fa10640a18159091e2c0c781811300b627d20accb2b05f62a247d541439d7e039431c8d5c824b3afc5c2411d97761c0c350868d023a2b3409286d313862e14481939d152a2c0c11582f70c0a1b0a092c1251d7e2eca092c03d024a185c021412597762b3408e8b7f007a049467f8a95120627d40af8042824b198436885b882472a24595411d87322eea081c5dd16fd03be09880eb959a2a547e58bb4814702cc05a8892808301043938b1e814319ac5b740759cbe0b0c1478f3880e726bc0c640719e020c72037c6a51a5901b60868040801f081430188212555002e29f864110a50026004800b10a2020434c80ef12e2002400588510102048c004800b10a2020432e80090016214409886b509fa020434c8962801701b4005800900de123c077800f010101be00587b70012020434c88fd0e2e2442036c00b001201b40388125026201ba038c06d023a237c10088fa80df1f6401e406d880a01b447789050456264a036c4050f3a01bc039806d053a18ec4c9406d80161eac00488db02ee0c5a007c69912e1002e48287b70e2e246400780a30012002c1da86ad0229003e051800b10b61f443d5806d04fa11440a183770146101413e821f063a0c5c0868305257e3b4c61883830776074497080ea80171edc036800f0016040c486807102ae2542038c009001604c4007885b0fa2253c47d880f0f560024038807502b2087c18b8cf10cd61b4c28a400b801e216c3e8880f0f561db4038807500de01cc9478159043e002c0508181063a09f41bb8897021a329404b937d25c2412c6bc41598146348405041258f3a028c037807311be0a6c17688ba801f203c0388075001e1e74051806f00e6047447d8e3d1175047603a8071101e4a3c4bc40a3823a028c00480ef010219744d5411d92f2002403889891b5225a2051c0a3125d040e38b88fa8143203c3db807100ea002c08187170141040e40787b7121a1c5c00540a38046028a06cc22501f1028e48c88510f6e1c5c032800881434a3c489400b80e201d4005400f91be4a3c471400b91f64a3c47f4009801e24bc005800911dd002e0058905002b0894021400b920a002c17680428017028c4d3807100de01cc14d879f0ee24a640c080150aee255a004c9a7001201d4005870301b2028444b889b1116225458988150f7a1c5c0d4888c8143002c4d380d90e06003c050810312ea249494c876b222e1c5c0d489128207003c497800b01b2269c4c4851f00e201d494c81db0ed61dc485187cf1b1a144a050c07100ea)) (q (ReplayFast.packedGroup 6 0x2eec186810307064ec44db834f0685040e06e8b2b13ea076c1dd87c9203e1bb45cb40f981d61b940a18bb881d703e424780f9004e04c420280ea81f32eec06e89f51766020442c88250a462cac0ed92c3172d037606e8bb3159a040c0e68bb9010221443d581470a522a5407c8247034b38e4581417380461aac098922f197a18fc32688530a6617641f983ca820703740e68bb9010221443d5802317662b344fa8b0318d63a8c5bf40dd8ac207345dc80b1015e07345dc813101622eec429867905a607b408182890ac2020442c882510a21edc34a8acd160627d44bb8b971a4e0c1c5a68e07071e13cc6448c231eb205cc06e87e306b9040e0118103039a2ee40588bbb034a07d45498a710e32283a0fac561039a2ee40408859104a21443db80b1177604c41a083ad160227cc5ca8201060e2d3470384f312aa05cc148835c834b299c0d28aca82072b3420281cd1772040c4fa41cd959a029c75f8bb3039a2e5c5818f03022627d20f0c6a907b907366ad8b7e833f00bc1428313185e067a09bc503169e16cc017801d0a521c14178812d0756195409b80c88393214442d87ab0fa20c740b9915081af035c17941b782b606dc02141b9886600f20d9c261008506c61338042828f40040a3868f0d1a06545f44147828e1b746168594828f00f4347868d028e06c4607843f0c4e304a0d8c147007a1a3c34684330872189c60a4147807a1b7436f86d70d1a1a44800845f036606c46098c0d086e305c284857b0b1a15840a38c1918062f0438941b397ee2fd421c8bdc83631a3c3468194821f1c6408741ab84ee395415c41578a0a01ba007c537001d01060868040812307740ab408b81160244418830d16ae4afc44181650be5069e090888681431014013c0a1004d041604088510f56019489689ba8143028404088510f56169434781050d521f8410f8065225a0c7418b83050d061da424786ea81b3169435687e10c4a0362082c0cf004f020442887ab004e02c40508a17034a0194082807f091e08a49fe876919d501f603d807d0c6d067e18988f2814302c435680a1091e001c0bcc26f07790286050805b02f22e0480a85a5004e2e14354868f010221443fb84091492271462c4179810221443d580651516028c57d40a18162028458e81410102216c3e888510f56019457d912d0f061ed20a0ca8b034a2e1a050c6ad02b6020442887b70f56009c5c280a1043e05e40a08a99160a01b40c641418162009c050821f0102216c3e8885109f2312c0868141040a2c7c595417981022144342841d160a20dc331813116dd028604088510f56060c04088510f5604c40508316829f13ec0e440a39c72010a013c027029e0dfc9a1848f0aa6028c630414f804e1c140408851101e053c62083791a5614cc0aa8179033e144445484a716e9067e0a780270e0a04c469780ea82f30194013814f06f204c438281790d7203bc7e5851d170d05e6545851d1529053e0a080270d1e154c35485a5202a31840fa808d0816053c1814141816207aa047c9b913823f2c54040278e0a02c4013808f103a0e046208533019e0204427880102822dfc5c68b75095200f44e690bc82831c140588027011e20741c08c410a66033c040884f1002050450189ed0b1200f20a0c06502622c5c042410595162a4449f89be811f02044288027011e1b4c0328749194218ec1fc8a8a811f009c04088510d0a270c41b86cd01dd017e0bc8ce716e9009e2a987050d5a1aa4294936918c202cc05a849f011e12741f780270d1e017c2d2881d0fd2102c53282a704621a0c78581050692005c2b14027a6d2154c63080b3011e127424f83ef019602c424787050d521bfc040885b0fa221443fb813105121584356819f07061bf44a493a9034e16743128027081a31c45258ab7003a00dc15b81410a9e09140d988911ace35dc5fc8c36834f4da40fb8c60833f07dc24f859d09d2067c1dc82e91ad1067e58e856d09b212e20c0d3790bca182209bc28114a501d672f80750516360a058c0b1202a04dc6808180829f211c97f8e12826f4d3c1cf86a901621c1c0c0837b0d1e1ab40a7805f1aba23045f680b707ca29943f482a1026e1144118418181621ab400280810c12214432887e90f56087c99881811155062e5d882051705061e46c8182816302c4304416193fe01940428b86816302c47df86ad143e05841bd8f950e0e21740c383d7181a15040d3418782c202c41bd935f030e150c24080e9135a078456441879f7e479c0588fbf1f2a009c55b8149192502c6327816101621c1c1bd818715821f120c3c37b26c102c6058870702c20dec7df8f95004e1ab48f3855310ba142418f40b18e0e05841bd80b105b62bb2058c48102c202c40b0837b10364d7c3a64161830e062c0cf839f15e60d2c0b0419f95e63efc7ca8559004e0d2c55b418b9a1e061e1cf81ab1f7e1c1c3548d850aa618240988f95004e1ab4684805118ee40241e8902a81630dec1cf855301624d840644181860a07320bec385030105760dc818681e70de469f40ed886e00f206cc0bf22c5033e20286ab01b21a3c2d1830d0d06033c20084b3021203cc36d8d2a819f168c03280ed0512100406c85a9019e1aac01186ad080a0574347830d0d06128c04088570f2221443fb8131096604240be823f064a3bac07c89c304d2) (q (ReplayFast.packedGroup 6 0x20442887ab063a0c5c184830b0cbe19ac42d87d1109e407c42b8791101e1e74098802306a6169405084050056270c0438a0713a2092c1768aab22a209ac1c5838d0256002414d87672051021e021822510a21eac18b8309061619ac18e885b0fa2203c00f811302222e3458e8b91155645440e4838b071a075c28a83e7042a071a03ec01f00861f8455189bf080a087c3cd825912f901ae29481f6803f0264046806b010e00f4137830d0a520c4434086ab019e01f404b837f0342007c0f1407d819e0204046830d00fa01ac043826f011e024e07e8b8b163a2aec14789e4811f04c427d8298810f033c07e808d061a01ac03e8305010221443d586ad000e08ac0478065020a0c641c98113033901f603585290b5601f4046830f06221a04281808680d70234188830f061a0c1404088510f56033c2d580430d5a01f40798187000e0764058802b012601ac203814081e7000c2d5808d0d5604c406780fd0d5a026431380f30aaa21fc7fb832107fe34d2079c13101fa1ab448e81610d5a0c4418781ab0e1e353c11c8be71036248204cc0cf0d5a0a02049c0fd154234e456f408d800616ac03e86ab01f2033c35681fb031603cc3568509019e16ac03e80030126023401380fd032608d435580f909460204427901f10a2203c09886271ec60a1c04c40f38126033c07e86ad000e189c058817317a5024e2d586ab01f2033c356922f00060a4414a80f304ee000c91786ab0262033c07e86ad0c4e07ec0ba816104de0dfc0d081e7012608e214cc0fd02c10a5606780fd185213a4001922f0d56033c356862703f605d45a740f3a45e16ac35580f9019e1ab400180f3052307ec0c5c18b16910a063138a3e8317189c0ba40f38b561aac07c84a3010221644128851101e03f40138b7305020dfc298811d005621fc0c5906501e50a0607e8a1684ef16ac03e80b3018609dc6a9408d810221443d580fd030e2b4c46c828106f2037418e853101660234086888680a731344f3400980a60022147cd2315f10a3629a802a819b0ad406682ba8247048c11b40fd81fa0192145cde1198d0a1e689802a84031474015408f8262023c100428195a62e0c4fc88d91335096e21c84331f8e096c7c7427f9d6e3b1412d8c8284f32a1c10f80408423043c11c403f82ca09f410880550c6a00fc2d58f5c845f0ddc186822f04f235b4971844684e7455c01540fd8102214409880fd008509c604b848684df14a40a742698992292a12fc5df0bd203e212cca6b02262a2a036d12d0f6a087c0364147828e268a124c1472069091e0a39264848b051c6d54241828e278211ec1470bdd007e0a3801e846f051c32c421d828e0872119c14704e108c60a383fa845b051c475422b828e184a111c1470a81081e0a38664840b051c9ce41fb828e0ab20fbc147048d01760a3805c83eb051c57b41ed828e176a0e9c147230d07360a38fc8836b051c7cd41ab828e40da0d2c147244d05fe0a385fc82fb051c6ac4163828e30e20acc1470bc505460a383d8829f051c83e4143828e4322091c14725e104760a391768237051c83f410f828e41ba081c1470dc503e60a3868281e7146c4208b430add03ae16b924e815f165423e8d5e80ff051c6fb402b805601fc4b08b2b159a01fc75f834f01d600f4079814700fe047407c8bb317761b2c0158555172e02bc2788ff10a0a1af45c28cff206e2a5207cc555193903ce03f8ebf176604745dd860502ae01bc5c28b7f172e02bc2748da10d3a08ca077c08b037d03ae03f8ebf176a01fc01580eb152a050c5d983b51c0637ec1368b03071205645cb40eb85120ed403f8bb501d6048c17d8043044a0d3c2e38f3881d72ed44bd80eb17760a241da802b0246010c11287cd16061694710858b017e0fbc8b180f31e160e0c31f85f5195d03ae372814300fd0036899885b0fa2213c80f88510f6e39645b187952816453c00681b5059a036c23c841480ff03bc5da802b00b62a545dc808101d6040c003901510a21eac01580f917760ef403f81a51599040e0758b2a81f32ee401580eb000e4054091808110b61f448a783b907062c0c1bc830d0a020daa077c0ef01d601fc1148acc81df2b3407780eb0b6a001c5dc808110a21eac675912d021a03ac015837f0cce2edc58185ab01160dcc0d59143055d03be5dc808110a220ac09885a10b7903ae0758bb901622eec0158acd0046043c58140eb81d6008c58140eb959a2ee4098814706a600ac5da850b202a03ac5dc80b1177644cc7038851043e1fdc202858b08122e0401e8b850c4a053c0fd8a8507921962075c05b005503761bc830d16ae0dac775828302c60322020c0410d0d00ae0158bb91d7e0372015cacd010200ac4fa80eb10a100ae06e802b0a0625ec5a7402b8236040c187802b0b6a037428180f901dd046e58181030102214456687ab02a244b2081c405176903e65a7802f003a0ffc08d827903a626840bf40eb87f22dfa06ec0dd01d62ecc5958acd1a4e27d44bb8b0303b603e45dc85dd16fe040c20280ef176a0a24114808110b2216c5cb88250fa200f427889270ae642c41e0853d0a72124c0be4103a25a1ecc42d808081f32c0c06e8b2b13ea076c0a184df172d03ae07580dd16562ecc4fa81db1a4e03e40578b97007a13c42b788290fa22a241e040eb976603ac5dc86a501f2) (ReplayFast.packedGroup 6 0x6fc418830d257e30cc005800d009e0ca480e810e809f006c1b9827d06ee329402791430295013e00d81bf061a4afc0068101009e00c618692bf04fa0ddc6528c3303ba17cc5e4901d0245006e0ee80a500620c3495f8109003608dc015802f106205541c183770016003408a80dd0a5a14a406680c90a22204440987f910ee12b40418087010a01943b240dd83ba040c387814d0819029613e800d06ee067c2288cba8117087c0b74089805e0c4c107820d185d01fe0b88cd8808303d434f803f82c23bc2011c531051200fc040815b06fe08b4047826d0132010408d8023004e3c0c0868097034501060aa929d0f76204c139402384f6024c0ad8289007e0204020805b080e08e2010c37900fe314c0158089004e147401081dd0046023435c870f212e026406e85450d3a000c07a8161035a3bc203fc02102aa00ac04480270a3a00fc046815b00fe0e0c6e9809881131014011c00d0046001a03fc02b0a3a1b3403f85bf001101fe186837906d600840ee8500808f0794085403f801a007a010c00d06f208b468a8283102e008c01082851a560594354830d028e379c01f8be3014a049a01fc64f0caa0224098402180422f8c1bc86a907520c340be8d2b02ca009608e84b280430de40068d2b00560554299817901b20092006c48f06f2078c03f852b0042077c0b28831001a0d9c01f81e7074a022c1b99143060249d402385f30a322f2419586ab0246126411884c50965079e04b81be83bf077c0f1c1e7040a078c38741e780f20814387839704e1078e0f7887c837b06f47f241df83e221f20ebc6e501020344049854902b5069e851901f0b56023c04c81a7089218c43e0863f0e3602320e4c26f143e03d400481c701b2168400f8ca702b501f60e3806b01220204547809880cb01f40898064838f071c11581ff01f900960128026838f043433d41c18a6231520decfeb0a1a3b2a0d3c08f162602620d0c0090452056a0cec1a1033a03d20d0c60502ad06760b98042832706e47f640c98192021429a8086831714ec0a08e86807b10c401e4187892600f20c1c491007905ee21c803c82e7184401e4171887a00f20b0c41900790506278803c826314bc0d340e781ce08ba045c077011504ae275812a825f0fc4134412d86220902095c52116cd045e1a58a18822b00ac28f809082233c1c3608f16821f043c4b541078bd63862082c7ab0f6e01b2004c00917a1034600480d081fb002408340f580122f52079c0091b4903be004893081b3002464d40d580121d72067c009103103360048c848193002466740b1801241a2050c009135102660048baa8127002459b409180122812047c009178d02360048bda810f00245d7408580122f2a041c009172502060048b0c80fb0024573406580122822013c009171d007e0048aa4801b0da46084009801a019402d8008801b020c015802700fa0034042801f01fa1ab450f8b0716660e244b6407d801214ac03e400d80ca0a24042801f008603f45de8981160a2cb4569860f16c6381c101800c804f03f40138bd280fb03f4042800900ca0dfc013801f0d5a287c5e98b0702b62ccc5d483890f2a0d64428406580ca009c0428009003e40542d287e10b2e113c71d807d06fa18e41ab80c903be39547a0407d8812021417d801f0fc238ec013802b0b2e113c5c08449043e1694033901500fa0204427901f10a2203c3d581310012010c3568a6f1492458c7858bc90c7e0b9c06182bf025e157c9658245010e060c5898fb91759021e0b8856103e200f4312899704fe09744478453065e3a4c02c825b01aa245463681c080fb1014032c07d00c9009e35680b1004e045400480b10142021c2d9896b0341021e0048027011a02140bd8086811b0024013808502420ff2043c009004e02c4050801f0d5a18943548fcd008604840438211186a1a0452092e0810f0dfc066844704c60a9407a408580120214058801f0d5a123c00380d91a2902160048379003e021440b808704fa03bc65286011792013c08b4087810a008c0f5408580120de400f86ad0b4a37ec20080d90c4a342c78580bf05ce29da005c48f0121002600f86ad0c4a002c20280270b16087c021803d0c320194004801f175221443d580910415002e07e8ba10012002c040885101fa02142478b07101e2efc4ff8ee100550216004800b004e1c14058828b025a3182005c00b010703f400f86ad007a188c8688083174203f420c8bcc810704c41a58fe08017019407e81310016020c0438a0117162c840424083810221443fb806501fa024c04189c909962bf2041c081012621443d5806501fa1ed47518a350132273a005c08110b2209409880fd003e2e7c00482890d5a0234584808f019e2cc44e78929164a020c01e885f165a4dd400585230a762884416863d2586322416981bc819f020407e80650132348c5834083803e1ab401e862321a213d40414099810221443d5813100ca0024144804301fa22744e4912d04420032047c4b5003e03f43568bcf14022cd45d183ff007a188c21584f508323f8480681491786076c78d408d81fa2f4c043c00910620e0c1bb827d0102216c3e880fd1ae618fc43a8b4705d20ee4599400980ca002403ec08110a21eac02180fd0d5a001c54e80231c722c1a004c4050012010c03e82250435002603e8043044a)))) (q (q (ReplayFast.packedGroup 6 0x1f1c9de80e5137d00f600f89ec804f1ec43fe84bb094a2e6a00fc1ef003d008e29d8bc480434de4002401f800a1c2c1be83e307d20b6400f8205234e0bf48c78a11007a0464866400f800a2584007401f800a1c2c0d5400f803e003c56d84350009003e0058abd001e001485c84e9158a271c570869f02c24d3c29983b2801f001400781ff15a5003e00f8ae5158a001429090b909d21a74095853b1de2003c0b08ad8801f001485c84e90c7e003c95e401f800a07fc569800b170a42e42748ac5157a271c25284b90fea407c00f83a300562b9437b800f1a51007e002835103fe2b4c00f85b50c41007e002800b157a2b1485c84e90e1624dc9bd86c515ca2b8434980178a7605841d9400d988a06e4705400b9ab60012004c04304522c1a003cebf000b005c00f80090016003400280070a5e1c3c124401f801600343058006801b001c0068021003e024401588b7013100860068009000a0342006c0090019007e0468009850203d400f80090502002c30e8a1f000e43447f08021012e0dfc6a1893c80430264140861d143e43447f08021000a023c06a81411e3605248064021814204dc0054009800e0ddc0108095033e25aa003c007000b008c005852d0236002451f80050c4d008e015802702b60264011808d0a8a01f2013c00b18a2008e0058405032a189c1a5802b019215547fb4009802e002200fc1610131005e202800a8013002c50f80170a5a046c0db815b01ea00242d0800b0a5a046c06c85bb10661ecc89689d30101005e04681c901ea287c30f800b0132023c021853b034214b486881611eb63f848078151002e4cc412e4017818642ea00ac37b18d22b045c4400b8142005400f837500161d34046400b803e008400b808f170a009c344800b0d96218c3fe809901fa1d9200fc15b0102009c00f80910d9e002c3bb401f81021b3c00b8b85004e1a2400586d50f661ef400f806d02b5007e00b801f001202045c2800b02b603cc543401f8016009c3448081002e2e1402d86cf02b61b543d9804e802f0054013801700d6020200bc22b022a02640ad84a5038e266200ac15b002a03bc01381150016145a00ac00b004e024c100815b0042020413c815b004e08040058a8702b6005400f400f889210ec015400d801a0202005c00b001e036402b800f00160364023800f0126002c004863b0d52056c01380d9002e023c04c8f03021a03f4970810503a21f2c01189fd0781005e11187050056033c09480b0801f002c04c80d9011a0034040800f0a52053c01581d701a20102007c00b01b2026401386d3011e230c00b800f005500366fc800c808322dc0484017811e009c028815a8017009c04c8041005614a480a86d3035a0d943fa90a300161124227845300be309c299808d0d521c1402584e5002e1662005c6d30132009c0d683650fea407c020802b0a52169495e86370c7e002c01086f7011a1aa40e987c102b603f41af80f526aa13940b08c4e80174af42d2863705c21b4c04c8027035a0d943fa88010802002c01593111966162c0178219096607b410380f50d5205843a3808c808300ac46180270da6023c04c853506ca1fd40d380408017016c013800b012202040ad80ab005501460778f02809f028c00f404b8e0a1aa437d80cd15a9011e2478080807b02d405980ad06fa011c516403b9316324432d8c8c807314b460f81030cce1af401c8159169d00e629681030d7a1afc3818c1f0cce00ec203861b0d4619f434084b1025e2d2401e8039043a0ce413a81531c2219ba01cc6671692186c097804b0166031c8fd803880971a040a9866f044e384404b8088807b199c02e8213049a275201cc4a103a9000e1a78ebf14a2235c298802b08ba11642308003037e1f048fd816d0aaa00c60de8c7b03723f7c763850d1fb1006e1a78ebf0d4a4de449b8157132a1b6401c8ce3007a3f8401881b91306117c00d878b1f6a012c7a78a51081617140bb804f013a265c04d404f80ba4354096404b9b36012c671401b869e00e4671803d1fc200c422f8d9b02ae4de400d8a511e9e03ac7da804b84c20a4c651401b82ea265475f86d913061a947b585a3017e102c0fa801b1c7500f64ca86d9069e01bc0ab893726f23afc352906d015e47ec1f690d1017600f201cc9950db20d3c0378157126e4de4352823b007200c4027804b19b1013e11d89950db20d3c0378157126e4de435282c11fb6012e8fd83ed085641b401ec48b12a6118c0249191149241d451281cb0b4603e40848d1122ca420c71d4039932a1b6475f8157170a0d3c49b937910e240ec01e80af180e302466c8fdf08be114c6c88fd9007211c402580c709023f8c9278fab04ce0b1c027875301ae06ec0d782972305013e13382c70841012e40d81b11f5500f675f834f126e21c481d823b00de05ec670845f08a630ac66d803d00962e9405484dd0ca6318c3f5813b027e1cfc62283d31915012e2e685d119ca00041728656807b114c66d8ce10d4a16ac2e583eb08ea016420788710bfe17e411f82510902014455f84a11992322c065844b035e1f9c3f2819722120b1412181f319ad00c6018817b007a3372018c19319c5006e4ca93790db6199c037834f126e3afc43880eb0802117c22982b900aa4ab4512400d801a0c3495f801b037e013c07d804b0061013e00d827d06ee) (ReplayFast.packedGroup 6 0x3e034800f174a008c5eb400f808e3fcc007804300d20044036869a802301a499d81f905ca085c008400f8a6601a48688fdd0ba6003c70e8e49042e019a007c069001d011e302804680ff0284868807f1fb9028632d81b919bd02761a2833f061a01ca04dc1ad02822e0a023c053008d02660b8865b19b100ee302803b02e206e404940978096011204ac4b301f1010682c8041149500e66cb8b9a800b00e400240938222001201dc03b0009006e00d800480130024632409180124cf2047c009196d02360048d9e8117030400240899ae20012043c0090f1502166548004810723940024081801207f203ec00912c901ce0048e1080e30024104406f93220012036c0091eb901ae7de800480d3415400240659b6a0012031cc4700090186647800480bf24dc002405d8e8a001202dd05d00090166004886480af141c00240558e060012029c6a5000901463518004809f186c002404b80120bea023c6c9000900fe3638004807b002453a40298d7a0012009c34f0009002e00589e68007001400180130a0a0084013c0050036186c5284021800a018400d401f89ba0572001c0050006004c2c586bb0042007c7d7402180863d241308cdc803f001400180431ed6004c28285a51caa0614000825316ee08f2001c04300123d240018cdd04c220e2001cf4900063ebc0d98cdc800700240018d9501c6010c0c2913f0001000e00282891e92004c2828cdd0ea609940c28fed00021af431085e50006040c1518fd280270024002801f0d461b1c0608fe919ba03b47ed8029004200ac8fd921920da06f4062816918f204846fe822700250086002801f20ba3fa466e80ed1fb617ac00082ab1fde03042e5878723223d240c28049275e365487787290cfd007e8688fe91fb603b466e4017a676342a00ac5050009003e0b08bac8017010c002800b1d7e2e0a005c005069e2dd4005800f172224dc1468009000a18143818abd16ea050458e81db0d4a3a1c410882310521eac40288350fa245441dd83c115160e0c37e88310c92082c6798b8d04aa0b22007c00902822c740ed818b09be4b6c40f882915f60e0c80f87d10e36454431f8a0d1515002e0928004801300141a88043000a00fc0048015001e42e4274800b014e4de43028047004e007c0c38183004200f43da831915f62c2c587865f002d00f60028009002a42e4274800b0f5e1ea43d8882f203e20043fe8765171a33cc5c88afb0d3e14ec38d86ed09c20b2427382d1071e03dc0d44021800a00fc023800b03fe2e1485c84e9009e1ec43fe8b75009612ea00fc005014e00f49bc86a5007e0084004801f217213a400580d3027604e40e7404f800a00fc00780a70f6a2bfa025c005001e42e4274866b0981009e00280a7001607fc5c290b909d22e0c013818c808f0014053800b03fe2e1400f90b909d2011c5c1807313d5011e00280a7003e27b4005801f001e272c78189e6807f002400f804f1406013c002800b03fe2e1400f90b909d2011c02589fb13ce1a7429d803e809f003c089800503fe002c5c1802100a20dec0278009003e003c385804700962e3467989590a76029c029820b043e120c02a933b08c2452a02ac21f073a000470c8257158233642448ce080a7001429d90b909d21ebc3d4882f203e200416486ed047e0e0c08b405180a2001400581ff0012007c00790b909d2029c0298113008e012c4fd8a0304161a7425281610a763a6c3d440538016007c4f38005001607fc5c1801f008e1da4025800f0d16167c0154051801e002c1128259003e26fa027c009003e003c0058173133e2e32010c0090c420082004c005003e003c0058acf26f61814021800903fe2e145c189fb02be2efa004c005009e4dec3028acf00a2002c2b08b850086003c004813d17410026002800f1e0601c4053800880a300140058561170a013c0218acf0b96005400790b909d22dd45c88b870a7608a418e8ceb0f52200c439802b21461bb438d805f0e8e0b4c034404f800a4dec3028acf0016071c00a801f001e010c023804b0a76013c5c382290aaa29447a6404f800a1b2c023800b0086071c5c2800f217213a408989ff045233fc4df812b00a618fc3ff87b31df2082a025c015003e003c0058b910226281a023c00b001e27b40898b74807b001485c803d008e163407484a1090207a2023c047000900f600281ff000a1174229845f10e200549bc8c1f0096206c01e8acf0b86106a01ec3df003e002c46b891702ce424401e404b800a007c22e8c1f26f21a94229845f10e2031c2408f1102d631f400f800b007a171c2e18075039e32ac4df403d803e002c46b891718ea3e646558075137d00560028015001624dc007803d1516013c5be8cf30096010a027c005001600f400781e115f61b3c00a8a8b126e181475f8b85159e33fc5c3403d800a003c01e89370c0a002c75f8b8503c242e4274811326aa013c334866b060a0c1c25d860900c61fec31f823f030220bc2eb8b0a809f0014007803d217213a42604015800a00f400581e1001e42e42748867016e02e405d8959123600ac00a83070115011e22e8c1e8083170c0e7403d800a24dc302800b003e003c01e804113fe2b3c5be8a030086058402389bf0097089407f8f46808f001400f88a301c90106002800b13ce228c75f8b85001e42e427483650ff6)) (q (ReplayFast.packedGroup 5 0x29f400580050036013c0148015003a31d40a58c4514a204d470c808d0096091c2ae803a802f002c002801b009e005400e85eb0056235c63a814b188a0cd42aa80168057006c00585e519ca17ac66c84771b1e093c027808710e240ec6648ce101b60b1c0d781970e6e00ac64f81c5046a08e46158289006e1e12015c4bd08be30aa010c00b000a006c0278015003a008482c84128043006c005804f000200840a54001800a00540008257005600c400181b923f6001400a8a511e8d00c6043802480570234012ca511c31008e0dc80228043002c002801b066a097c00a813300a6009200bc005002a014c00b401d8016001400a801b0052013c00e80210232047c2098917025e00b40b181ab03b100760058005003600a4029813f003a01bc04f8e7d0bca094403081ab036a18ca00ec005027e002c00d804f005206ac10282350096007419880448043052c09981350016001400d804f00520054015819b1d0a116c8c8820508be0082015c005003600a40158191031e040a015c14b0382210a010c5550055005e0d280490075002e010800b0062010c0e18087002e3862005d0d10aaa0014005813b0006003409f8133026a0054029803d0076116c2308233061a00aa01ec03d0176001400581330036005402985c30802102c04a403d800a014c01e830d023a002c09a855d0276000c006813f0266005401d807708b6012423082330b4e12cc030403d801604d42ae80050276000c006813f026600ec22d802a8077006c001803b007a06e4670894b178230aa01ecfdf1b2215a45e0402ba19a00aa005c0050036002c014801500a600f40a580410a62040c0cc80050036014c00a800b007a052c02085311b76013409c936707de29240338344807b0074023803d007d011e3408053047a00f605c840b0c410076029834506860b8c039400b8272001400d8029004200545c2805309d20c3403083450686128c99d8e490706245c00e802f1a5e039c0058c75009612e40a587ff03a203843e88075077600f201fc053000a04fc04e40318c42006a015c031005500e600a80048023188402f400f80ae0012004c3f1096500160428005011a021c001801123f60262002c005001201fc0014009801e40fc0048405033a18847f080ed19c5002604d803916e90016007806900a2022c02d803f0db21b6c0218047000621c4057903b000a0022023c051007e1b6c02d808b01320014083400988be0af40048cd9004706247d5400981da338466484d3001100160028234801f003c0458023008e010a002c00514a1011e34d87c319ed008e0468087000600460508d88801f01a400785551fe1) (q (ReplayFast.packedGroup 3 0x40468a51001a019200ac00100be370c031400f800a0064016800f002a1032007c07700f601e4000805f000e014c4c184050b8e024429886e1008201d40388cab1111003619b80448017000402f8d61027100060078000800700bc029817f1c9204b2000c0430016001400d8015003a000409f808f028a020403e805923b2000c01f85e50bd6009c00680bd11f203c46c580231992338466c80df058e007a000c00b000a006c027801509d2005c64580010bd6024c0dc8a5100063b8c04382611df9005e00580050036013c00a8021002e00c401080170016001400d804f002a00a4012808d23f500a60298021002e) (ReplayFast.packedGroup 2 0x4c000805f000e0154002800f0806020c004808900a6050c01985c3000612ca004c00100be003c00380550106170c00185c70816102420080350fda025a003c0010022001c324805c800f0004008806b0012000400383b10aad002601c88d70002014c032801524321234008800d001600240e6400d8072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34139 : (runProg 6 (evenMask 217) (s34139,get4 s34139 0) p34139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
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
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h100 h102 h107 h109 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34139 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,Z7819,(R u1 Z4 1)⟩,⟨(R u1 Z814 1),Z5046,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 (R u98 Z1744 98) 102),Z6322,(R u102 (R u98 Z1744 98) 102),(R u102 (R u98 Z1744 98) 102)⟩,⟨Z2664,Z7115,Z2664,Z2664⟩⟩,⟨⟨Z268,(R Z3939 u107 107),Z268,Z268⟩,⟨(R u117 Z1062 117),(R Z5256 u100 100),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2013 71),(R Z6775 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),Z7274,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4292 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5560 u109 109),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2280,(R Z6875 u68 68),Z2280,Z2280⟩,⟨(R Z3263 u125 125),Z7439,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z677 u30 30),Z4649,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1547 u90 90),Z5768,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2488,Z6981,Z2488,Z2488⟩,⟨Z3491,Z7601,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z866,(R (R Z5087 u84 84) u90 90),Z866,Z866⟩,⟨Z1790,(R Z6716 u68 68),Z1790,Z1790⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7161,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4111 u56 56) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1103,Z5302,Z1103,Z1103⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6797 u68 68),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u121 Z3045 121),Z7301,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4434 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u91 Z1369 91),(R (R Z5617 u107 107) u109 109),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u62 Z2360 62),Z6896,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3328,Z7481,Z3328,Z3328⟩⟩,⟨⟨Z702,Z4704,Z702,Z702⟩,⟨Z1588,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1588,Z1588⟩,⟨(R u57 Z2509 57),Z7006,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,(R Z7647 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z918,(R Z5150 u84 84),Z918,Z918⟩,⟨Z1838,(R Z6735 u68 68),Z1838,Z1838⟩,⟨Z2842,Z7191,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4158 u84 84) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2162 u34 34),(R Z6817 u68 68),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3117,Z7347,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z4501 u56 56) u100 100) u120 120),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u91 Z1389 91),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2411,Z6920,Z2411,Z2411⟩,⟨Z3382,Z7517,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z739 71),(R Z4942 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5841,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2586 u34 34),Z7046,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3609,Z7716,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z160,Z3873,Z160,Z160⟩,⟨Z982,(R (R (R Z5190 u56 56) u84 84) u120 120),Z982,Z982⟩,⟨(R u102 (R u98 Z1968 98) 102),(R Z6753 u68 68),(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,⟨(R u57 Z2942 57),Z7223,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4218 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2210,(R (R Z6845 u28 28) u68 68),Z2210,Z2210⟩,⟨(R u126 Z3209 126),Z7400,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z626,(R Z4594 u107 107),Z626,Z626⟩,⟨Z1476,(R (R (R Z5695 u56 56) u100 100) u120 120),Z1476,Z1476⟩,⟨Z2454,Z6948,Z2454,Z2454⟩,⟨Z3441,Z7561,Z3441,Z3441⟩⟩,⟨⟨(R Z783 u12 12),(R Z5013 u109 109),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1654,(R Z5958 u68 68),Z1654,Z1654⟩,⟨Z2644,Z7073,Z2644,Z2644⟩,⟨Z3656,(R Z7752 u28 28),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3725,Z7825,(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z5056,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 (R u98 Z1757 98) 102),(R Z6543 u28 28),(R u102 (R u98 Z1757 98) 102),(R u102 (R u98 Z1757 98) 102)⟩,⟨Z2669,Z7126,Z2669,Z2669⟩⟩,⟨⟨Z284,Z4056,Z284,Z284⟩,⟨Z1076,Z5271,Z1076,Z1076⟩,⟨(R u71 Z2021 71),(R Z6782 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7283,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4311 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),Z5576,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6881 u68 68),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R u126 Z3302 126),(R Z7447 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z681,(R (R Z4663 u56 56) u120 120),Z681,Z681⟩,⟨Z1557,Z5777,Z1557,Z1557⟩,⟨Z2495,Z6987,Z2495,Z2495⟩,⟨Z3501,Z7616,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3764,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z879,(R Z5113 u84 84),Z879,Z879⟩,⟨(R Z1814 u100 100),(R Z6720 u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u117 Z2757 117),Z7167,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4124 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1108,Z1108⟩,⟨(R u57 Z2095 57),(R Z6802 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7314,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z493,Z4445,Z493,Z493⟩,⟨(R u91 Z1374 91),(R Z5623 u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6900,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3351,(R Z7491 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4724 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 Z1592 91),(R Z5810 u107 107),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2542 121),Z7019,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3563,Z7669,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3835,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z943 u27 27),(R (R Z5158 u84 84) u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1871,(R Z6741 u68 68),Z1871,Z1871⟩,⟨(R u117 Z2862 117),Z7198,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4172 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R (R Z5390 u90 90) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u98 Z2171 98),(R (R Z6829 u28 28) u68 68),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3121,(R Z7356 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z591 76),(R Z4508 u100 100),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u91 Z1393 91),(R (R Z5673 u100 100) u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2423,Z6926,Z2423,Z2423⟩,⟨Z3388,(R Z7526 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),Z4973,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1638,(R (R Z5851 u56 56) u120 120),Z1638,Z1638⟩,⟨(R Z2608 u118 118),Z7051,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3614,Z7727,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3877,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z992 u28 28),(R Z5201 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1984 7),(R Z6759 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),Z7243,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4234,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1182,(R (R Z5518 u56 56) u120 120),Z1182,Z1182⟩,⟨Z2242,(R Z6852 u68 68),Z2242,Z2242⟩,⟨(R Z3232 u64 64),Z7406,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4611 u56 56) u107 107) u120 120),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1487,(R (R (R Z5705 u56 56) u100 100) u120 120),Z1487,Z1487⟩,⟨Z2463,Z6959,Z2463,Z2463⟩,⟨Z3449,Z7581,Z3449,Z3449⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5021 u107 107) u109 109),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1658,(R Z6022 u68 68),Z1658,Z1658⟩,⟨Z2648,Z7080,Z2648,Z2648⟩,⟨Z3668,(R Z7759 u28 28),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,Z7834,(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z5066 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1767,Z6638,Z1767,Z1767⟩,⟨Z2676,Z7138,Z2676,Z2676⟩⟩,⟨⟨Z290,Z4082,Z290,Z290⟩,⟨Z1083,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1083,Z1083⟩,⟨Z2035,(R Z6788 u68 68),Z2035,Z2035⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7288,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z457,(R Z4387 u107 107),Z457,Z457⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5589 u100 100) u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2318,Z6887,Z2318,Z2318⟩,⟨Z3317,Z7454,Z3317,Z3317⟩⟩,⟨⟨Z687,Z4676,Z687,Z687⟩,⟨(R Z1574 u27 27),(R (R Z5787 u56 56) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2500,(R Z6994 u28 28),Z2500,Z2500⟩,⟨Z3512,Z7627,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,(R Z5125 u84 84),Z909,Z909⟩,⟨Z1824,(R Z6726 u68 68),Z1824,Z1824⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7176,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4139 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1116,(R (R Z5356 u90 90) u100 100),Z1116,Z1116⟩,⟨(R u121 Z2119 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7326,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z519 u27 27),Z4462,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1378 91),Z5638,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6910,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3357,Z7499,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z716 7),(R Z4907 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u91 Z1598 91),(R Z5817 u109 109),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7028,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3569,(R Z7693 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨(R u91 Z961 91),(R Z5172 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6745 u68 68),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2866 117),(R Z7205 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R Z5397 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2185,(R Z6834 u68 68),Z2185,Z2185⟩,⟨(R u62 Z3181 62),Z7377,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4567,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u76 Z1439 76),(R (R Z5680 u100 100) u109 109),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2435,Z6933,Z2435,Z2435⟩,⟨Z3415,(R Z7530 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z758,(R (R Z4988 u56 56) u120 120),Z758,Z758⟩,⟨Z1643,(R (R Z5860 u56 56) u120 120),Z1643,Z1643⟩,⟨Z2623,Z7059,Z2623,Z2623⟩,⟨Z3619,(R Z7736 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1046 u53 53),(R Z5227 u109 109),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1992 7),(R Z6764 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),(R Z7251 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4263 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u56 56),(R (R (R Z5529 u56 56) u100 100) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2247,(R Z6865 u68 68),Z2247,Z2247⟩,⟨Z3247,Z7418,Z3247,Z3247⟩⟩,⟨⟨Z652,(R Z4619 u107 107),Z652,Z652⟩,⟨(R Z1498 u125 125),(R Z5754 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2479 u64 64),Z6966,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3456,(R Z7588 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z797 76),(R Z5029 u109 109),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6049,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2655,Z7090,Z2655,Z2655⟩,⟨Z3691,(R Z7763 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3754,Z7846,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,Z6702,Z1773,Z1773⟩,⟨Z2686,Z7154,Z2686,Z2686⟩⟩,⟨⟨Z294,Z4094,Z294,Z294⟩,⟨Z1095,(R (R Z5295 u56 56) u120 120),Z1095,Z1095⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z6793 u68 68),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z3021 57),Z7295,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4411 u56 56) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5608 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2348,(R Z6891 u28 28),Z2348,Z2348⟩,⟨Z3322,Z7471,Z3322,Z3322⟩⟩,⟨⟨Z695,Z4692,Z695,Z695⟩,⟨Z1583,(R Z5796 u107 107),Z1583,Z1583⟩,⟨Z2504,(R Z6998 u28 28),Z2504,Z2504⟩,⟨Z3522,Z7636,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3817,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5133 u84 84) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1828,(R Z6731 u68 68),Z1828,Z1828⟩,⟨(R (R u117 Z2771 117) u125 125),Z7183,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4150 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1126 u118 118),(R Z5375 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2157 u34 34),(R Z6813 u68 68),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3104,Z7332,Z3104,Z3104⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4483 u100 100) u109 109),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u91 Z1385 91),(R (R Z5663 u100 100) u107 107),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2406,Z6914,Z2406,Z2406⟩,⟨Z3375,(R Z7512 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),Z4927,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5835 u56 56) u109 109) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2581 u34 34),Z7038,(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3593,Z7698,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z974,(R Z5181 u84 84),Z974,Z974⟩,⟨(R u102 (R u98 Z1955 98) 102),(R Z6749 u68 68),(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,⟨(R u57 Z2938 57),Z7212,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4188 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R Z5403 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2200,(R (R Z6841 u28 28) u68 68),Z2200,Z2200⟩,⟨(R u126 Z3202 126),Z7385,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z609,(R (R Z4580 u56 56) u120 120),Z609,Z609⟩,⟨(R Z1470 u30 30),(R Z5687 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2450 u107 107) u109 109),Z6939,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3425,Z7549,Z3425,Z3425⟩⟩,⟨⟨Z773,(R Z4995 u100 100),Z773,Z773⟩,⟨Z1650,Z5868,Z1650,Z1650⟩,⟨Z2637,Z7066,Z2637,Z2637⟩,⟨Z3645,(R Z7748 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3886,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,(R (R Z5249 u100 100) u107 107),Z1054,Z1054⟩,⟨(R u7 Z1997 7),(R Z6768 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R Z7255 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4268 u90 90) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1229 u84 84),Z5545,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2254,(R Z6869 u68 68),Z2254,Z2254⟩,⟨Z3257,Z7427,Z3257,Z3257⟩⟩,⟨⟨Z663,(R (R (R Z4639 u56 56) u109 109) u120 120),Z663,Z663⟩,⟨(R u126 Z1536 126),(R Z5760 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2484,(R Z6972 u28 28),Z2484,Z2484⟩,⟨Z3471,(R Z7593 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z803 76),Z5036,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1701 65),Z6142,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2660,Z7102,Z2660,Z2660⟩,⟨Z3710,(R Z7768 u28 28),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,Z7821,(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R Z5048 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1746 98),Z6342,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2665,Z7121,Z2665,Z2665⟩⟩,⟨⟨(R Z269 u38 38),Z3947,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u117 Z1064 117),(R Z5268 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2016 71),(R Z6777 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7275,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4296 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5563 u56 56) u109 109) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u76 Z2281 76),(R Z6876 u68 68),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3291 126),Z7440,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z678 u30 30),Z4650,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1553,(R (R Z5771 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2489,(R Z6982 u28 28),Z2489,Z2489⟩,⟨Z3495,Z7613,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,(R Z5102 u84 84),Z873,Z873⟩,⟨Z1791,(R Z6717 u68 68),Z1791,Z1791⟩,⟨(R (R Z2716 u84 84) u100 100),Z7163,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4112 u56 56) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1104,(R (R Z5304 u56 56) u120 120),Z1104,Z1104⟩,⟨Z2083,(R Z6799 u68 68),Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z7305,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4435 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u91 Z1370 91),(R Z5618 u107 107),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u62 Z2364 62),Z6897,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3333,Z7483,Z3333,Z3333⟩⟩,⟨⟨Z703,Z4708,Z703,Z703⟩,⟨Z1589,(R Z5806 u107 107),Z1589,Z1589⟩,⟨(R u121 Z2535 121),Z7016,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3546,(R Z7649 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z938 u27 27),(R Z5151 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1839 u34 34),(R Z6737 u68 68),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7193,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4162 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R (R Z5383 u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u98 Z2164 98),(R Z6818 u68 68),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3118,Z7349,Z3118,Z3118⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R Z4502 u56 56) u100 100) u120 120),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u91 Z1390 91),(R Z5670 u100 100),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2412,(R Z6922 u28 28),Z2412,Z2412⟩,⟨Z3384,Z7518,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4944 u90 90) u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1633,Z5842,Z1633,Z1633⟩,⟨(R u98 Z2589 98),Z7048,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3610,Z7718,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3874,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z983,(R (R (R Z5191 u56 56) u84 84) u120 120),Z983,Z983⟩,⟨(R (R u102 Z1974 102) u118 118),(R (R Z6754 u28 28) u68 68),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u57 Z2943 57),Z7224,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4223 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2212,(R (R Z6846 u28 28) u68 68),Z2212,Z2212⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7401 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z628,(R Z4595 u107 107),Z628,Z628⟩,⟨Z1481,(R Z5696 u100 100),Z1481,Z1481⟩,⟨Z2458,(R Z6949 u28 28),Z2458,Z2458⟩,⟨Z3443,Z7562,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z785 76),Z5014,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1655,(R Z5962 u68 68),Z1655,Z1655⟩,⟨Z2645,Z7075,Z2645,Z2645⟩,⟨Z3661,(R Z7753 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3729,Z7827,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z5059 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1758 98),(R Z6550 u28 28),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2670,(R Z7130 u28 28),Z2670,Z2670⟩⟩,⟨⟨Z287,(R Z4059 u90 90),Z287,Z287⟩,⟨Z1077,(R (R Z5274 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R (R Z6783 u28 28) u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7284,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z436,(R Z4375 u100 100),Z436,Z436⟩,⟨(R u57 Z1245 57),(R (R Z5578 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2306,Z6884,Z2306,Z2306⟩,⟨(R u126 Z3303 126),(R Z7448 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z683,Z4666,Z683,Z683⟩,⟨Z1562,Z5778,Z1562,Z1562⟩,⟨Z2497,Z6988,Z2497,Z2497⟩,⟨Z3503,Z7623,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z882,(R (R Z5115 u84 84) u100 100),Z882,Z882⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z6721 u28 28) u68 68),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u117 Z2758 117),Z7168,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4128 u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1110,(R (R Z5353 u90 90) u100 100),Z1110,Z1110⟩,⟨(R u57 Z2097 57),(R Z6804 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7320,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4448,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1375 91),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2390 126),Z6902,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3352,Z7494,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4727 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1594,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7020,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3564,(R Z7690 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z954 91),(R (R Z5160 u84 84) u107 107),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z6742 u68 68),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u117 Z2863 117),Z7199,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z334,(R (R (R Z4177 u56 56) u84 84) u120 120),Z334,Z334⟩,⟨(R u7 Z1143 7),(R (R Z5391 u90 90) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u98 Z2173 98),(R Z6830 u68 68),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7357 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4554 u107 107),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2425,Z6929,Z2425,Z2425⟩,⟨Z3390,(R Z7527 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4976 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,Z5852,Z1640,Z1640⟩,⟨Z2613,Z7054,Z2613,Z2613⟩,⟨Z3615,Z7728,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3878,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z996 u28 28),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1986 7),(R Z6760 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),Z7244,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4236,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1187,(R Z5522 u100 100),Z1187,Z1187⟩,⟨Z2243,(R Z6854 u68 68),Z2243,Z2243⟩,⟨(R Z3233 u64 64),Z7412,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R Z4612 u56 56) u107 107) u120 120),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1495 u125 125),(R (R (R Z5706 u56 56) u100 100) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2472,(R Z6961 u28 28),Z2472,Z2472⟩,⟨Z3451,Z7583,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z791 76),(R Z5022 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u1 Z1672 1),Z6029,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2649,Z7082,Z2649,Z2649⟩,⟨Z3670,(R Z7760 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,Z7837,(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1768,Z6646,Z1768,Z1768⟩,⟨Z2680,Z7143,Z2680,Z2680⟩⟩,⟨⟨(R u102 Z291 102),(R Z4086 u107 107),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1088,(R Z5286 u109 109),Z1088,Z1088⟩,⟨Z2048,(R Z6789 u68 68),Z2048,Z2048⟩,⟨Z3018,Z7290,Z3018,Z3018⟩⟩,⟨⟨Z459,(R Z4391 u109 109),Z459,Z459⟩,⟨(R u121 Z1279 121),(R Z5591 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2319,Z6888,Z2319,Z2319⟩,⟨Z3318,Z7459,Z3318,Z3318⟩⟩,⟨⟨Z689,(R (R Z4683 u56 56) u120 120),Z689,Z689⟩,⟨(R Z1578 u27 27),Z5788,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2501,(R Z6995 u28 28),Z2501,Z2501⟩,⟨Z3517,Z7628,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3783,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5128 u84 84) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1825,(R Z6727 u68 68),Z1825,Z1825⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7178 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4140 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1119,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z1119,Z1119⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6809 u68 68),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7327,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z4467,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1379 91),(R (R Z5640 u56 56) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2401,Z6911,Z2401,Z2401⟩,⟨Z3359,Z7501,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),(R Z4915 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1603,(R (R (R Z5820 u56 56) u109 109) u120 120),Z1603,Z1603⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7029,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3570,(R Z7694 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),(R Z5173 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 (R u98 Z1951 98) 102),(R Z6746 u68 68),(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,⟨Z2868,Z7208,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z338 7),(R Z4182 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,(R Z6835 u68 68),Z2194,Z2194⟩,⟨(R u62 Z3191 62),Z7378,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4570,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1447,(R (R (R (R Z5684 u56 56) u100 100) u109 109) u120 120),Z1447,Z1447⟩,⟨Z2437,Z6935,Z2437,Z2437⟩,⟨Z3417,Z7532,Z3417,Z3417⟩⟩,⟨⟨Z761,Z4990,Z761,Z761⟩,⟨Z1644,(R (R Z5861 u56 56) u120 120),Z1644,Z1644⟩,⟨Z2632,Z7061,Z2632,Z2632⟩,⟨Z3620,(R Z7737 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3882,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1049 u53 53),(R (R Z5232 u56 56) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1993 7),(R Z6765 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),(R Z7252 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4264 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1207 u56 56),(R Z5530 u100 100),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2248,(R Z6866 u68 68),Z2248,Z2248⟩,⟨Z3254,Z7419,Z3254,Z3254⟩⟩,⟨⟨Z653,(R Z4622 u109 109),Z653,Z653⟩,⟨(R Z1499 u125 125),(R Z5755 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2480 u64 64),Z6967,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3458,(R Z7590 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z798,(R Z5030 u109 109),Z798,Z798⟩,⟨(R u98 (R u65 Z1695 65) 98),Z6051,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2656,Z7096,Z2656,Z2656⟩,⟨Z3696,(R Z7764 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,Z7849,(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R (R Z5081 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1787,(R Z6713 u68 68),Z1787,Z1787⟩,⟨Z2694,Z7155,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z304 7),Z4095,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1097 u30 30),Z5296,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2055 u56 56),(R Z6794 u68 68),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3029 57),(R Z7297 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4412 u56 56) u120 120),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1312 u28 28),(R Z5609 u109 109),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2351 62),Z6892,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3324,Z7472,Z3324,Z3324⟩⟩,⟨⟨Z699,(R (R Z4698 u56 56) u120 120),Z699,Z699⟩,⟨(R u91 Z1584 91),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2505,(R Z6999 u28 28),Z2505,Z2505⟩,⟨Z3524,Z7639,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3818,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z915 u90 90),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1835,(R Z6732 u68 68),Z1835,Z1835⟩,⟨(R u62 Z2790 62),Z7184,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4151 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1127 u118 118),(R Z5376 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2159,(R Z6814 u68 68),Z2159,Z2159⟩,⟨Z3105,(R Z7333 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z576 76),(R Z4486 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u91 Z1386 91),(R (R Z5664 u100 100) u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2407,Z6915,Z2407,Z2407⟩,⟨Z3376,Z7513,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z725 7),(R Z4929 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5836 u56 56) u109 109) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2582,Z7039,Z2582,Z2582⟩,⟨Z3595,Z7713,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R Z5182 u84 84),Z976,Z976⟩,⟨(R u102 (R u98 Z1957 98) 102),(R Z6750 u68 68),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R u57 Z2939 57),(R Z7217 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4191 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2204,(R (R Z6842 u28 28) u68 68),Z2204,Z2204⟩,⟨(R u126 Z3203 126),Z7386,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z620,Z4587,Z620,Z620⟩,⟨(R Z1471 u30 30),(R (R (R Z5690 u56 56) u100 100) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2451 u109 109),Z6941,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3427,Z7550,Z3427,Z3427⟩⟩,⟨⟨Z774,(R (R (R Z4999 u56 56) u100 100) u120 120),Z774,Z774⟩,⟨Z1651,(R (R Z5872 u56 56) u120 120),Z1651,Z1651⟩,⟨Z2640,Z7068,Z2640,Z2640⟩,⟨Z3647,(R Z7749 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1056 117),(R (R Z5250 u100 100) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2007 71),(R (R Z6769 u28 28) u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),Z7260,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4275 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5548 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2256,(R Z6870 u68 68),Z2256,Z2256⟩,⟨(R Z3258 u125 125),Z7432,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z673 u30 30),(R (R (R Z4640 u56 56) u109 109) u120 120),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1541 126),(R Z5761 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2485,Z6973,Z2485,Z2485⟩,⟨Z3472,(R Z7594 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z804,(R (R Z5039 u56 56) u120 120),Z804,Z804⟩,⟨(R u65 Z1703 65),Z6162,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2661,Z7105,Z2661,Z2661⟩,⟨Z3712,Z7777,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,Z7823,(R u1 Z6 1)⟩,⟨(R u1 Z819 1),(R (R Z5054 u56 56) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u102 (R u98 Z1755 98) 102),(R Z6410 u28 28),(R u102 (R u98 Z1755 98) 102),(R u102 (R u98 Z1755 98) 102)⟩,⟨Z2666,Z7122,Z2666,Z2666⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z3963 u56 56) u120 120),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u117 Z1067 117),(R Z5269 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2018 71),(R Z6779 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7276,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R (R Z5569 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u76 Z2284 76),(R Z6878 u68 68),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3293 126),Z7442,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z679,Z4654,Z679,Z679⟩,⟨Z1555,Z5772,Z1555,Z1555⟩,⟨Z2490,Z6985,Z2490,Z2490⟩,⟨Z3498,Z7614,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,(R Z5108 u84 84),Z875,Z875⟩,⟨Z1803,(R Z6718 u68 68),Z1803,Z1803⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7164,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4114,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,(R (R Z5310 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u57 Z2086 57),(R Z6800 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7309,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z484,(R Z4439 u109 109),Z484,Z484⟩,⟨(R u91 Z1372 91),(R Z5619 u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u62 Z2367 62),Z6898,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3337,Z7484,Z3337,Z3337⟩⟩,⟨⟨Z704,(R (R Z4722 u56 56) u120 120),Z704,Z704⟩,⟨(R u91 Z1590 91),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7017,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3547,(R Z7650 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z940,(R Z5152 u84 84),Z940,Z940⟩,⟨Z1843,(R (R Z6738 u28 28) u68 68),Z1843,Z1843⟩,⟨(R Z2850 u56 56),Z7195,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4163 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2166,(R (R Z6819 u28 28) u68 68),Z2166,Z2166⟩,⟨Z3119,Z7351,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z585 76),(R (R (R Z4503 u56 56) u100 100) u120 120),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u91 Z1391 91),(R Z5671 u100 100),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2413,Z6923,Z2413,Z2413⟩,⟨Z3385,Z7520,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),(R Z4946 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1634,(R (R Z5844 u56 56) u120 120),Z1634,Z1634⟩,⟨(R u98 Z2596 98),Z7049,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3611,Z7723,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3875,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z986,(R (R Z5196 u90 90) u100 100),Z986,Z986⟩,⟨Z1977,(R Z6757 u68 68),Z1977,Z1977⟩,⟨(R u57 Z2944 57),(R Z7238 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4226,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2213,(R (R Z6847 u28 28) u68 68),Z2213,Z2213⟩,⟨Z3211,Z7402,Z3211,Z3211⟩⟩,⟨⟨Z631,(R Z4602 u107 107),Z631,Z631⟩,⟨Z1484,(R (R (R Z5699 u56 56) u100 100) u120 120),Z1484,Z1484⟩,⟨Z2459,Z6954,Z2459,Z2459⟩,⟨Z3445,(R Z7568 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z787,Z5015,Z787,Z787⟩,⟨Z1656,(R (R Z5990 u28 28) u68 68),Z1656,Z1656⟩,⟨Z2646,Z7077,Z2646,Z2646⟩,⟨Z3663,(R Z7754 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,Z7828,(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R Z5061 u84 84) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u98 Z1762 98) u100 100),(R Z6562 u28 28),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨Z2674,(R Z7132 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u102 Z288 102),Z4067,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1079,Z5275,Z1079,Z1079⟩,⟨(R u71 Z2023 71),(R Z6786 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7285,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,Z4383,Z440,Z440⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5584 u56 56) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2310,Z6885,Z2310,Z2310⟩,⟨(R u126 Z3306 126),(R Z7450 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z684,Z4670,Z684,Z684⟩,⟨Z1563,(R (R Z5780 u56 56) u120 120),Z1563,Z1563⟩,⟨Z2498,Z6989,Z2498,Z2498⟩,⟨Z3505,Z7624,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z887,(R (R Z5118 u84 84) u107 107),Z887,Z887⟩,⟨(R Z1817 u107 107),(R Z6724 u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2761 117),Z7170,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4136 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1113,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1113,Z1113⟩,⟨(R u57 Z2099 57),(R Z6806 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3071,(R Z7322 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z515 u12 12),Z4452,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u91 Z1376 91),Z5632,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6904,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3353,Z7496,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z713 7),(R Z4904 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1595,(R (R (R Z5815 u56 56) u107 107) u120 120),Z1595,Z1595⟩,⟨(R u121 Z2547 121),Z7024,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3566,(R Z7691 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3854,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z956,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z956,Z956⟩,⟨(R Z1897 u53 53),(R Z6743 u68 68),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2864 117),Z7200,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u98 Z2177 98),(R Z6832 u68 68),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7359 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4555 u107 107),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u91 Z1427 91),(R (R Z5678 u100 100) u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2426,Z6931,Z2426,Z2426⟩,⟨Z3412,(R Z7528 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z749 71),(R Z4983 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1641,(R (R Z5854 u56 56) u120 120),Z1641,Z1641⟩,⟨Z2619,Z7055,Z2619,Z2619⟩,⟨Z3616,(R Z7734 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z194,Z3879,Z194,Z194⟩,⟨Z1023,(R Z5206 u90 90),Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R Z6761 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2948 57),Z7245,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4242 u56 56) u120 120),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1193,(R (R Z5523 u100 100) u107 107),Z1193,Z1193⟩,⟨Z2244,(R Z6863 u68 68),Z2244,Z2244⟩,⟨(R Z3234 u64 64),(R Z7413 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z650 u109 109),(R Z4614 u107 107),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1496 u125 125),(R Z5707 u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2475 u64 64),Z6964,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3452,Z7584,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z6030,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2651,Z7084,Z2651,Z2651⟩,⟨Z3689,(R Z7761 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,Z7843,(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z5071 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1770,Z6682,Z1770,Z1770⟩,⟨Z2681,Z7152,Z2681,Z2681⟩⟩,⟨⟨(R u102 Z292 102),(R Z4087 u107 107),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1089,(R (R (R Z5289 u56 56) u109 109) u120 120),Z1089,Z1089⟩,⟨(R Z2052 u38 38),(R Z6790 u68 68),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3019 57),Z7293,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4400,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1280 121),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2320,Z6889,Z2320,Z2320⟩,⟨Z3319,Z7469,Z3319,Z3319⟩⟩,⟨⟨Z692,(R (R Z4684 u56 56) u120 120),Z692,Z692⟩,⟨(R Z1579 u27 27),(R (R Z5790 u107 107) u109 109),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2502,(R Z6996 u28 28),Z2502,Z2502⟩,⟨Z3519,Z7630,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5129 u84 84) u100 100) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1826,(R Z6728 u68 68),Z1826,Z1826⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7179,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4142 u84 84) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1124 u118 118),(R (R Z5361 u90 90) u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2136,(R Z6811 u68 68),Z2136,Z2136⟩,⟨(R (R Z3097 u28 28) u64 64),Z7328,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4474 u100 100),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1381 91),Z5642,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2402,Z6912,Z2402,Z2402⟩,⟨Z3372,(R Z7502 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,(R (R (R Z5825 u56 56) u109 109) u120 120),Z1606,Z1606⟩,⟨Z2560,Z7030,Z2560,Z2560⟩,⟨Z3589,(R Z7695 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,(R (R (R Z5175 u56 56) u84 84) u120 120),Z971,Z971⟩,⟨(R u102 Z1952 102),(R Z6747 u68 68),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2869,Z7210,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z339 7),(R Z4184 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R Z5401 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,(R Z6837 u68 68),Z2196,Z2196⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7380,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4578 u56 56) u120 120),Z599,Z599⟩,⟨Z1461,(R (R Z5685 u100 100) u109 109),Z1461,Z1461⟩,⟨(R (R Z2448 u107 107) u109 109),(R Z6936 u28 28),(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3422,Z7547,Z3422,Z3422⟩⟩,⟨⟨Z762,(R (R Z4993 u100 100) u107 107),Z762,Z762⟩,⟨Z1646,(R (R Z5866 u56 56) u120 120),Z1646,Z1646⟩,⟨Z2634,Z7063,Z2634,Z2634⟩,⟨Z3642,(R Z7738 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3883,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1050,(R (R Z5244 u56 56) u120 120),Z1050,Z1050⟩,⟨(R u7 Z1995 7),(R Z6766 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),(R Z7253 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4266 u90 90) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,(R Z5542 u107 107),Z1210,Z1210⟩,⟨Z2250,(R Z6867 u68 68),Z2250,Z2250⟩,⟨Z3255,Z7421,Z3255,Z3255⟩⟩,⟨⟨Z654,(R Z4623 u109 109),Z654,Z654⟩,⟨(R u126 Z1530 126),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2481,Z6968,Z2481,Z2481⟩,⟨Z3469,(R Z7591 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z799,(R (R (R Z5033 u56 56) u109 109) u120 120),Z799,Z799⟩,⟨(R u65 Z1698 65),Z6074,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,(R Z7097 u28 28),Z2657,Z2657⟩,⟨Z3707,(R Z7765 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z859,Z859⟩,⟨Z1788,(R Z6714 u68 68),Z1788,Z1788⟩,⟨(R (R Z2713 u100 100) u120 120),Z7156,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z305 7),Z4097,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1101 u30 30),(R (R Z5300 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u102 Z2058 102),(R Z6795 u68 68),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z3030 57),Z7298,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z473,Z4414,Z473,Z473⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5614 u56 56) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2354 62),Z6894,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3326,Z7474,Z3326,Z3326⟩⟩,⟨⟨Z700,(R (R Z4699 u56 56) u120 120),Z700,Z700⟩,⟨(R u91 Z1585 91),(R Z5800 u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2506,Z7003,Z2506,Z2506⟩,⟨Z3528,(R Z7645 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3822,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5136 u84 84) u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1836,(R Z6733 u68 68),Z1836,Z1836⟩,⟨(R (R (R Z2795 u38 38) u53 53) u56 56),Z7188,(R (R (R Z2795 u38 38) u53 53) u56 56),(R (R (R Z2795 u38 38) u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4154 u84 84) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2160 u34 34),(R Z6815 u68 68),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z3114,Z7337,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z578 76),(R Z4492 u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u91 Z1387 91),(R Z5665 u100 100),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2408,Z6918,Z2408,Z2408⟩,⟨Z3378,Z7515,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z733 71),Z4931,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5838,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2584 u34 34),Z7040,(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3596,Z7714,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,(R (R (R Z5184 u56 56) u84 84) u120 120),Z977,Z977⟩,⟨(R u102 (R u98 Z1961 98) 102),(R Z6751 u68 68),(R u102 (R u98 Z1961 98) 102),(R u102 (R u98 Z1961 98) 102)⟩,⟨(R u57 Z2940 57),Z7220,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4208 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),(R Z5406 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,(R (R Z6843 u28 28) u68 68),Z2207,Z2207⟩,⟨(R u126 Z3205 126),Z7398,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z621,(R (R Z4590 u107 107) u109 109),Z621,Z621⟩,⟨(R Z1472 u30 30),(R Z5691 u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2452 u107 107),Z6943,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3428,Z7557,Z3428,Z3428⟩⟩,⟨⟨(R Z779 u12 12),(R Z5001 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1652,(R Z5954 u68 68),Z1652,Z1652⟩,⟨Z2642,Z7069,Z2642,Z2642⟩,⟨Z3649,(R Z7750 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3907,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1058 117),(R Z5251 u100 100),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2010 71),(R Z6772 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),Z7272,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4279 u90 90) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5553 u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2259,(R Z6872 u68 68),Z2259,Z2259⟩,⟨(R Z3259 u125 125),(R Z7434 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4642 u109 109),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u126 Z1542 126),(R Z5762 u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2486,Z6976,Z2486,Z2486⟩,⟨Z3475,(R Z7595 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z808,Z5041,Z808,Z808⟩,⟨(R u65 Z1704 65),Z6206,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2662,Z7111,Z2662,Z2662⟩,⟨Z3713,Z7778,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,Z7824,(R u1 Z7 1)⟩,⟨(R u1 Z821 1),(R (R Z5055 u56 56) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u102 (R u98 Z1756 98) 102),(R Z6541 u28 28),(R u102 (R u98 Z1756 98) 102),(R u102 (R u98 Z1756 98) 102)⟩,⟨Z2668,Z7123,Z2668,Z2668⟩⟩,⟨⟨(R Z272 u38 38),(R Z4050 u84 84),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1070,Z5270,Z1070,Z1070⟩,⟨(R u71 Z2019 71),(R Z6780 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7278,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R (R Z5574 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2287 76),(R Z6879 u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3294 126),(R Z7446 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z680,(R (R Z4662 u56 56) u120 120),Z680,Z680⟩,⟨Z1556,(R (R Z5776 u56 56) u120 120),Z1556,Z1556⟩,⟨Z2491,Z6986,Z2491,Z2491⟩,⟨Z3500,Z7615,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z877,(R (R (R Z5112 u56 56) u84 84) u120 120),Z877,Z877⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6719 u68 68),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7165,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4122 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1107,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1107,Z1107⟩,⟨(R u57 Z2089 57),(R Z6801 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3055 121),Z7313,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z491 u90 90),Z4442,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1373 91),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u126 Z2386 126),Z6899,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3341,Z7490,Z3341,Z3341⟩⟩,⟨⟨Z705,(R (R Z4723 u56 56) u120 120),Z705,Z705⟩,⟨(R u91 Z1591 91),(R Z5809 u107 107),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2541 121),Z7018,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3550,Z7668,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z942 u27 27),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1844 u34 34),(R Z6739 u68 68),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R Z2851 u53 53),Z7197,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4168 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R (R Z5389 u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u98 Z2167 98),(R Z6822 u68 68),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3120,(R Z7355 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z4504 u56 56) u100 100) u120 120),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u91 Z1392 91),(R (R (R Z5672 u100 100) u107 107) u109 109),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2415,Z6925,Z2415,Z2415⟩,⟨Z3386,(R Z7524 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,(R (R Z5850 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u98 Z2602 98),Z7050,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3613,Z7725,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z164,Z3876,Z164,Z164⟩,⟨Z989,(R (R Z5200 u90 90) u109 109),Z989,Z989⟩,⟨(R u7 Z1981 7),(R Z6758 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),Z7241,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4232,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),(R Z5417 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2214,(R Z6849 u68 68),Z2214,Z2214⟩,⟨Z3231,Z7404,Z3231,Z3231⟩⟩,⟨⟨Z646,(R (R (R Z4610 u56 56) u107 107) u120 120),Z646,Z646⟩,⟨Z1485,(R Z5700 u100 100),Z1485,Z1485⟩,⟨Z2461,Z6957,Z2461,Z2461⟩,⟨Z3446,(R Z7578 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z788,(R (R Z5018 u56 56) u120 120),Z788,Z788⟩,⟨Z1657,(R Z6002 u68 68),Z1657,Z1657⟩,⟨Z2647,Z7079,Z2647,Z2647⟩,⟨Z3665,(R Z7757 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,Z7830,(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R Z5065 u84 84) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z6634,Z1765,Z1765⟩,⟨Z2675,(R Z7134 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u102 Z289 102),(R Z4074 u100 100),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1082,(R Z5278 u107 107),Z1082,Z1082⟩,⟨Z2030,(R Z6787 u68 68),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7287,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z446,(R Z4386 u107 107),Z446,Z446⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5585 u56 56) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2316,Z6886,Z2316,Z2316⟩,⟨(R Z3315 u120 120),(R Z7451 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z686,Z4671,Z686,Z686⟩,⟨Z1569,(R (R Z5786 u56 56) u120 120),Z1569,Z1569⟩,⟨Z2499,Z6990,Z2499,Z2499⟩,⟨Z3506,Z7625,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,(R (R (R Z5124 u56 56) u84 84) u120 120),Z897,Z897⟩,⟨Z1823,(R Z6725 u68 68),Z1823,Z1823⟩,⟨(R u117 Z2764 117),Z7173,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4138 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,(R (R (R Z5355 u90 90) u100 100) u109 109),Z1114,Z1114⟩,⟨(R u121 Z2117 121),(R Z6807 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3092 u64 64),Z7325,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z4459 u56 56) u120 120),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u91 Z1377 91),Z5636,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u126 Z2393 126),Z6906,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3355,Z7497,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4905 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u91 Z1597 91),(R Z5816 u107 107),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2548 121),Z7026,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3568,(R Z7692 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3858,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u91 Z958 91),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z6744 u68 68),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u117 Z2865 117),Z7204,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R (R Z5396 u90 90) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u98 Z2180 98),(R Z6833 u68 68),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7364,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4559 u109 109),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R (R Z5679 u100 100) u107 107),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2427,Z6932,Z2427,Z2427⟩,⟨Z3413,(R Z7529 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z751 71),Z4985,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1642,Z5856,Z1642,Z1642⟩,⟨Z2620,(R Z7058 u28 28),Z2620,Z2620⟩,⟨Z3618,(R Z7735 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3880,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R Z5207 u90 90),Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R Z6762 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),(R Z7250 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z387,(R (R Z4243 u56 56) u120 120),Z387,Z387⟩,⟨Z1203,(R Z5525 u100 100),Z1203,Z1203⟩,⟨Z2245,(R Z6864 u68 68),Z2245,Z2245⟩,⟨Z3242,Z7416,Z3242,Z3242⟩⟩,⟨⟨(R Z651 u109 109),(R Z4618 u107 107),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1497 u125 125),(R (R Z5753 u107 107) u109 109),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2477 u64 64),Z6965,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3454,Z7586,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z796 76),(R Z5028 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6031,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2652,Z7088,Z2652,Z2652⟩,⟨Z3690,(R Z7762 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,Z7844,(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z5072 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1771,Z6694,Z1771,Z1771⟩,⟨Z2682,Z7153,Z2682,Z2682⟩⟩,⟨⟨(R u102 Z293 102),(R Z4091 u109 109),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1092,Z5292,Z1092,Z1092⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6791 u68 68),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3020 57),Z7294,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4404,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5596 u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2321,Z6890,Z2321,Z2321⟩,⟨Z3321,Z7470,Z3321,Z3321⟩⟩,⟨⟨Z693,Z4688,Z693,Z693⟩,⟨(R u91 Z1580 91),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2503,(R Z6997 u28 28),Z2503,Z2503⟩,⟨Z3521,(R Z7633 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3789,Z35,Z35⟩,⟨(R Z913 u84 84),(R (R Z5131 u84 84) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1827,(R Z6729 u68 68),Z1827,Z1827⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7181,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4144 u84 84) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1125 u118 118),(R (R Z5374 u90 90) u109 109),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2140,(R Z6812 u68 68),Z2140,Z2140⟩,⟨Z3103,Z7330,Z3103,Z3103⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4478 u100 100) u107 107),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1384 91),(R (R Z5650 u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2404,Z6913,Z2404,Z2404⟩,⟨Z3373,Z7505,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),(R Z4921 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1614,Z1614⟩,⟨Z2567,Z7031,Z2567,Z2567⟩,⟨Z3591,(R Z7696 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R (R (R Z5180 u56 56) u84 84) u120 120),Z973,Z973⟩,⟨(R u102 Z1954 102),(R Z6748 u68 68),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2876 u120 120),Z7211,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4186 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R Z5402 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,(R (R Z6839 u28 28) u68 68),Z2198,Z2198⟩,⟨(R u126 Z3200 126),Z7384,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z603,(R (R Z4579 u56 56) u120 120),Z603,Z603⟩,⟨(R Z1469 u30 30),(R (R Z5686 u100 100) u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6937,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3424,Z7548,Z3424,Z3424⟩⟩,⟨⟨Z772,(R (R Z4994 u100 100) u109 109),Z772,Z772⟩,⟨Z1649,(R (R Z5867 u56 56) u120 120),Z1649,Z1649⟩,⟨Z2635,Z7065,Z2635,Z2635⟩,⟨Z3644,(R Z7739 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3885,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1053 117),(R Z5248 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1996 7),(R Z6767 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),(R Z7254 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4267 u90 90) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1222,Z5544,Z1222,Z1222⟩,⟨Z2253,(R Z6868 u68 68),Z2253,Z2253⟩,⟨Z3256,(R Z7424 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z657,(R (R (R Z4637 u56 56) u109 109) u120 120),Z657,Z657⟩,⟨(R u126 Z1535 126),(R Z5759 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2482,Z6969,Z2482,Z2482⟩,⟨Z3470,(R Z7592 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z802 76),(R Z5035 u109 109),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1700 65),Z6094,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z7100,Z2658,Z2658⟩,⟨Z3708,(R Z7766 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R (R Z5086 u84 84) u90 90),Z864,Z864⟩,⟨Z1789,(R Z6715 u68 68),Z1789,Z1789⟩,⟨(R (R Z2714 u84 84) u120 120),Z7158,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4110 u56 56) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1102 u30 30),Z5301,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u102 Z2071 102),(R (R Z6796 u28 28) u68 68),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z3032 57),Z7300,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4419,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u91 Z1368 91),Z5616,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u62 Z2358 62),Z6895,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3327,Z7479,Z3327,Z3327⟩⟩,⟨⟨Z701,Z4702,Z701,Z701⟩,⟨(R u91 Z1586 91),(R Z5802 u107 107),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2507,Z7004,Z2507,Z2507⟩,⟨Z3533,(R Z7646 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R (R Z5148 u84 84) u107 107),Z917,Z917⟩,⟨Z1837,(R Z6734 u68 68),Z1837,Z1837⟩,⟨Z2825,Z7189,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4155 u84 84) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,(R Z5380 u90 90),Z1129,Z1129⟩,⟨(R Z2161 u34 34),(R Z6816 u68 68),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3115,Z7346,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z579 76),(R Z4494 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u91 Z1388 91),(R Z5666 u100 100),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2409,Z6919,Z2409,Z2409⟩,⟨Z3380,Z7516,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4934 u56 56) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5840 u56 56) u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2585 u34 34),Z7042,(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3608,Z7715,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,(R Z5186 u84 84),Z980,Z980⟩,⟨(R u102 (R u98 Z1963 98) 102),(R Z6752 u68 68),(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,⟨(R u57 Z2941 57),Z7222,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4215,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),(R Z5407 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2209,(R (R Z6844 u28 28) u68 68),Z2209,Z2209⟩,⟨(R u126 Z3206 126),Z7399,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z625,(R (R Z4591 u107 107) u109 109),Z625,Z625⟩,⟨Z1475,(R Z5692 u100 100),Z1475,Z1475⟩,⟨(R (R Z2453 u107 107) u109 109),Z6946,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3430,Z7559,Z3430,Z3430⟩⟩,⟨⟨(R Z780 u12 12),(R Z5012 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1653,(R Z5957 u68 68),Z1653,Z1653⟩,⟨Z2643,(R Z7072 u28 28),Z2643,Z2643⟩,⟨Z3651,(R Z7751 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z247,Z3923,Z247,Z247⟩,⟨Z1060,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1060,Z1060⟩,⟨(R u71 Z2012 71),(R Z6773 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),Z7273,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4283 u90 90) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1232 u120 120),(R (R (R Z5556 u56 56) u107 107) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2264 u12 12),(R Z6874 u68 68),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3260 u125 125),Z7437,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4647 u109 109),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u126 Z1546 126),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2487,Z6979,Z2487,Z2487⟩,⟨Z3489,(R Z7596 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z811,(R (R Z5044 u56 56) u120 120),Z811,Z811⟩,⟨(R u102 (R u98 Z1743 98) 102),Z6266,(R u102 (R u98 Z1743 98) 102),(R u102 (R u98 Z1743 98) 102)⟩,⟨Z2663,Z7113,Z2663,Z2663⟩,⟨Z3715,Z7780,Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34139 ok34139)
