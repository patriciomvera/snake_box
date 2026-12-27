import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s32668 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 131954281152536) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 11543429196) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735783) (lf 891813890684928012) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1663115) (lf 5100601355) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 12886311068) (lf 7449600047) (lf 7449600047)) (node (lf 48934106603545) (lf 12885524552) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905775325369) (lf 6493992586751244533782) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1677893651) (lf 9328836680) (lf 1677893651) (lf 1677893651)) (node (lf 16644513974) (lf 1144042958682570858) (lf 16644513974) (lf 16644513974)) (node (lf 140202833862815) (lf 136347495612488) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195163) (lf 828753601907441700) (lf 3195163) (lf 3195163))) (node (node (lf 2214846487) (lf 126450683117579) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 119852807929896) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 139646433263702) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424597) (lf 972891881070067792) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1138823) (lf 9060401176) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 6711509016) (lf 2751782949) (lf 2751782949)) (node (lf 131956429430928) (lf 11543543894) (lf 131956429430928) (lf 131956429430928)) (node (lf 1657386792661942320) (lf 7969687075554907602964) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 385055) (lf 11543314443) (lf 385055) (lf 385055)) (node (lf 132503030849709) (lf 1080963976596946998) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426767385) (lf 128655746220108) (lf 66526426767385) (lf 66526426767385)) (node (lf 140203773386943) (lf 882806692101259286) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 47832446984211) (lf 9060401228) (lf 47832446984211) (lf 47832446984211)) (node (lf 11732696719070564040734) (lf 100060658843688) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1585320401054597152) (lf 131948912345160) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326247) (lf 8191237164420267802660) (lf 3326247) (lf 3326247))) (node (node (lf 12819095703) (lf 1117024658312331376) (lf 12819095703) (lf 12819095703)) (node (lf 126457193447558) (lf 1080987063388209192) (lf 126457193447558) (lf 126457193447558)) (node (lf 6778593321) (lf 9372063005305799114848) (lf 6778593321) (lf 6778593321)) (lf 3162463))) (node (node (node (lf 1409392645) (lf 10470121512) (lf 1409392645) (lf 1409392645)) (node (lf 11611234467) (lf 1053962166686400536) (lf 11611234467) (lf 11611234467)) (node (lf 48933972254741) (lf 128654404042852) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023669) (lf 6494001592850987663380) (lf 2023669) (lf 2023669))) (node (node (lf 2214731789) (lf 100064618528822) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 123155772080200) (lf 12282388627) (lf 12282388627)) (node (lf 1558295504352788506) (lf 123158188032096) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3547567) (lf 8781587010278994346006) (lf 3547567) (lf 3547567))) (node (node (lf 5972893717) (lf 1053958868151468043) (lf 5972893717) (lf 5972893717)) (node (lf 140200551833775) (lf 12885721128) (lf 140200551833775) (lf 140200551833775)) (node (lf 6913040483) (lf 136347495612492) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 1071957877524906022) (lf 3408183) (lf 3408183))) (node (node (lf 123708011454621) (lf 12885229592) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973352521) (lf 100067101474870) (lf 5973352521) (lf 5973352521)) (node (lf 131407546245323) (lf 134703329247300) (lf 131407546245323) (lf 131407546245323)) (lf 3506533))) (node (node (node (lf 2751668241) (lf 119857237516378) (lf 2751668241) (lf 2751668241)) (node (lf 130303739076749) (lf 1117024657037197336) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002017000365523092) (lf 1035927976699035702) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 7969876226739257507860) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 12885606411) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 1117009266290393172) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305045) (lf 128649974612040) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 8191102054232423186464) (lf 3244303) (lf 3244303))) (node (node (lf 88521223397517) (lf 119853479051275) (lf 88521223397517) (lf 88521223397517)) (node (lf 6644359235) (lf 119852807847976) (lf 6644359235) (lf 6644359235)) (node (lf 6912794663) (lf 1053958868151484500) (lf 6912794663) (lf 6912794663)) (node (lf 3293511) (lf 7674737344151785357360) (lf 3293511) (lf 3293511))) (node (node (lf 12013838499) (lf 11543543832) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 12886311012) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 8191020978444014092300) (lf 1957999) (lf 1957999)) (lf 3424627)))) (node (node (node (node (lf 155659) (lf 10469179403) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 116553870278680) (lf 56628540153895) (lf 56628540153895)) (node (lf 53331750395977) (lf 136350985551948) (lf 53331750395977) (lf 53331750395977)) (node (lf 131407411994799) (lf 8191246158425383026700) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 9887797105876965343236) (lf 119855827861544) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040468655) (lf 11544002646) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882121) (lf 123158187999304) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905573990584) (lf 7969732112650693017622) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 117108525670547) (lf 6711476235) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819259547) (lf 11543347240) (lf 12819259547) (lf 12819259547)) (node (lf 1144037465621479582) (lf 1035947767908483144) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3326235) (lf 8191102056431446442020) (lf 3326235) (lf 3326235))) (node (node (lf 4228112411) (lf 136348770959460) (lf 4228112411) (lf 4228112411)) (node (lf 13222035588) (lf 128649974693928) (lf 13222035588) (lf 13222035588)) (node (lf 6913040425) (lf 9150593986731289870426) (lf 6913040425) (lf 6913040425)) (node (lf 3359063) (lf 7674737351848366751806) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1204363) (lf 123151744958475) (lf 1204363) (lf 1204363)) (node (lf 335911) (lf 981901273039798296) (lf 335911) (lf 335911)) (node (lf 5704933443) (lf 139649520484438) (lf 5704933443) (lf 5704933443)) (node (lf 132507057660081) (lf 7231844334202947633172) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1187979) (lf 123156845821963) (lf 1187979) (lf 1187979)) (node (lf 132503030833297) (lf 12886179926) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930389) (lf 116561118265428) (lf 136904298930389) (lf 136904298930389)) (node (lf 140203706269886) (lf 1071957876451164182) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10256777044239291965458) (lf 128649974611979) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12953575583) (lf 100062269456424) (lf 12953575583) (lf 12953575583)) (node (lf 123710025179297) (lf 1080990361923141704) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309867) (lf 8781650068370359042084) (lf 3309867) (lf 3309867))) (node (node (lf 1318945) (lf 10469310488) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 131948912345128) (lf 48933166964805) (lf 48933166964805)) (node (lf 8120770601) (lf 1117021358502264932) (lf 8120770601) (lf 8120770601)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 100066027552779) (lf 4630814725) (lf 4630814725)) (node (lf 15772016811) (lf 1035951066443415576) (lf 15772016811) (lf 15772016811)) (node (lf 1531272257522401300) (lf 1117019162968784998) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023651) (lf 7969759133148945661972) (lf 2023651) (lf 2023651))) (node (node (lf 401425) (lf 1008906378532012043) (lf 401425) (lf 401425)) (node (lf 303125) (lf 131951865233480) (lf 303125) (lf 303125)) (node (lf 121510733373595) (lf 1144037463540351072) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227913) (lf 7453250302382673575962) (lf 3227913) (lf 3227913))) (node (node (lf 1270031589404983306) (lf 119852807929867) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115691389089) (lf 5100863528) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007363) (lf 1035951066443415628) (lf 15504007363) (lf 15504007363)) (node (lf 3162431) (lf 7674737338654227218470) (lf 3162431) (lf 3162431))) (node (node (lf 1008911880453079196) (lf 119852807553048) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 50033081294923) (lf 1008906383632629814) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407411962027) (lf 5903624713299868942348) (lf 131407411962027) (lf 131407411962027)) (lf 3391851))) (node (node (node (lf 1188989885655154692) (lf 10470121572) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 1062944631225090188) (lf 12886179880) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106488855) (lf 1008906378532192310) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 7969903248337021779988) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570207763) (lf 12885721099) (lf 5570207763) (lf 5570207763)) (node (lf 105015642742935) (lf 139648446742614) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034775) (lf 1008922871206674504) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178773) (lf 972878685319921696) (lf 3178773) (lf 3178773))) (node (node (lf 121506572230797) (lf 1053962166686400523) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161584323) (lf 128649974612008) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526599) (lf 1008922871475208276) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342667) (lf 882809992917844030) (lf 3342667) (lf 3342667))) (node (node (lf 15235080355) (lf 139649520484376) (lf 15235080355) (lf 15235080355)) (node (lf 12248998395249496195084) (lf 136352328155256) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129856897071) (lf 7674521151578461880332) (lf 62129856897071) (lf 62129856897071)) (lf 3408249)))) (node (node (node (node (lf 548883) (lf 12886007832) (lf 548883) (lf 548883)) (node (lf 10847144912193109426215) (lf 126450682888216) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 101553310987325458780586000) (lf 1008922876307046484) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1144046262788374702) (lf 6051207677487115059220) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 6346382602072256233604) (lf 126452897726504) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 136350985846904) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769429) (lf 131954281152584) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089087) (lf 7305658333195195957270) (lf 2089087) (lf 2089087))) (node (node (lf 116558232961156) (lf 128649974579211) (lf 116558232961156) (lf 116558232961156)) (node (lf 12752142490) (lf 123156845821992) (lf 12752142490) (lf 12752142490)) (node (lf 53332690018385) (lf 1144034160575987784) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277089) (lf 7969786163542802956324) (lf 3277089) (lf 3277089))) (node (node (lf 6375858207) (lf 1117019159478976523) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 119853479051304) (lf 1630279) (lf 1630279)) (node (lf 8121016393) (lf 9150666044325327929434) (lf 8121016393) (lf 8121016393)) (node (lf 3539287) (lf 7674755369545411149892) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1597587) (lf 126452897726488) (lf 1597587) (lf 1597587)) (node (lf 401449) (lf 1117009263874179096) (lf 401449) (lf 401449)) (node (lf 14698586323) (lf 1053962171115716698) (lf 14698586323) (lf 14698586323)) (node (lf 132507124760752) (lf 6493992585651732906004) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1302667) (lf 131952938975243) (lf 1302667) (lf 1302667)) (node (lf 1080961229026328720) (lf 128655746629738) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16644833497) (lf 12885721174) (lf 16644833497) (lf 16644833497)) (node (lf 3227907) (lf 7674728322658879438870) (lf 3227907) (lf 3227907))) (node (node (lf 100066162565254) (lf 116557292945492) (lf 100066162565254) (lf 100066162565254)) (node (lf 140200686117047) (lf 1116992771199516712) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709890896033) (lf 1117021358502264904) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309873) (lf 7969786164642314584102) (lf 3309873) (lf 3309873))) (node (node (lf 10625756950164884619280) (lf 10469687320) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5436416071) (lf 1117019159478976552) (lf 5436416071) (lf 5436416071)) (node (lf 61030076801099) (lf 9150666053121420951658) (lf 61030076801099) (lf 61030076801099)) (lf 3440993))) (node (node (node (lf 11074183301) (lf 10470088776) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 126450683117592) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112149942421) (lf 1144050656337707128) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859763) (lf 882806691967041556) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 1116992772206690358) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578646) (lf 10469802060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410684874907) (lf 136352327729252) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 936849887898239002) (lf 3178765) (lf 3178765))) (node (node (lf 120407194837147) (lf 126450683002891) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115624272048) (lf 6711476264) (lf 106115624272048) (lf 106115624272048)) (node (lf 1053968771877191842) (lf 1080990361923141708) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3326271) (lf 7969786166841337839658) (lf 3326271) (lf 3326271))) (node (node (lf 1335331) (lf 136347495235608) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 1116992774689718326) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071986469458690218) (lf 6493920523659648335884) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3285391))) (node (node (node (lf 1138699) (lf 136349911965816) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 10469687336) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151174) (lf 100062269718582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 6125039690877872898070) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 131954281152523) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 1144037461124431968) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690001951) (lf 1117009263874179144) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211543) (lf 7674728328156437577760) (lf 3211543) (lf 3211543))) (node (node (lf 121506572181645) (lf 1144034160575987723) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235342531) (lf 116554004594728) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941351) (lf 9371999948313946046548) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457357) (lf 891820490707484740) (lf 3457357) (lf 3457357))) (node (node (lf 6778331173) (lf 12885491736) (lf 6778331173) (lf 6778331173)) (node (lf 5436465227) (lf 11543429192) (lf 5436465227) (lf 5436465227)) (node (lf 61030076833839) (lf 7305604284502109274124) (lf 61030076833839) (lf 61030076833839)) (lf 3539321)))) (node (node (node (node (lf 1138821) (lf 9060319256) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 139646433034264) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16107962577) (lf 1117009267364134996) (lf 16107962577) (lf 16107962577)) (node (lf 7584211025) (lf 7674521155976508391444) (lf 7584211025) (lf 7584211025))) (node (node (lf 774704907278172292) (lf 136348770959400) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1369121227842846736) (lf 954863187030343734) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 66526426865689) (lf 12885606476) (lf 66526426865689) (lf 66526426865689)) (node (lf 1720444884563509310) (lf 7969759134248457289750) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 47830433718291) (lf 136347495497739) (lf 47830433718291) (lf 47830433718291)) (node (lf 1564735) (lf 131952938975272) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 1117015860944044104) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211559) (lf 891813892295540772) (lf 3211559) (lf 3211559))) (node (node (lf 14966595743) (lf 1117021358502264843) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106405347394) (lf 1117012562409111592) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 7584129097) (lf 8855473106447699329120) (lf 7584129097) (lf 7584129097)) (node (lf 3391835) (lf 8191291226307494019142) (lf 3391835) (lf 3391835)))) (node (node (node (lf 106501) (lf 136347495104523) (lf 106501) (lf 106501)) (node (lf 1342130966160039946) (lf 136347495612440) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 14698569875) (lf 123156845854816) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 7305649324896429572116) (lf 811091) (lf 811091))) (node (node (lf 1433759) (lf 105565331185718) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 10469605448) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 139650862661718) (lf 50033349713947) (lf 50033349713947)) (node (lf 3318163) (lf 8191246163922941165590) (lf 3318163) (lf 3318163))) (node (node (lf 2214797335) (lf 1008922873824018516) (lf 2214797335) (lf 2214797335)) (node (lf 12819292319) (lf 116561118134312) (lf 12819292319) (lf 12819292319)) (node (lf 1013431976714698912) (lf 1144050653250650184) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473717) (lf 909828290939273254) (lf 3473717) (lf 3473717))) (node (node (lf 123705863954589) (lf 128653330300952) (lf 123705863954589) (lf 123705863954589)) (node (lf 5436416069) (lf 1117024657037197352) (lf 5436416069) (lf 5436416069)) (node (lf 1630363545429098538) (lf 1103486372645683226) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3375461))) (node (node (node (lf 1368199) (lf 116558702633044) (lf 1368199) (lf 1368199)) (node (lf 130303739125901) (lf 139646433263640) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510330671253) (lf 100060658991158) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007253) (lf 999900282278887444) (lf 2007253) (lf 2007253))) (node (node (lf 11879587985) (lf 12885491723) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957911) (lf 139648446742604) (lf 101717107957911) (lf 101717107957911)) (node (lf 990912328639266970) (lf 1144042961098489962) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293453) (lf 7010501426313609642016) (lf 3293453) (lf 3293453))) (node (node (lf 14698143899) (lf 136347495612427) (lf 14698143899) (lf 14698143899)) (node (lf 1597507) (lf 136347495497768) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1144050653250650188) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 972878686393663536) (lf 3162439) (lf 3162439))) (node (node (lf 3422871587) (lf 11543314456) (lf 3422871587) (lf 3422871587)) (node (lf 128657491845258) (lf 116561118855252) (lf 128657491845258) (lf 128657491845258)) (node (lf 16175177963) (lf 7305577262904345001996) (lf 16175177963) (lf 16175177963)) (lf 3482023))) (node (node (node (lf 614411) (lf 12886007848) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 126454307012648) (lf 4228243499) (lf 4228243499)) (node (lf 1777753) (lf 1116992771199893558) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 7674566193072293806102) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 139650862661643) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 136349911810148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658228184424664121374) (lf 6711590984) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326231) (lf 7969903254934091546656) (lf 3326231) (lf 3326231))) (node (node (lf 990878240020267148) (lf 1053965465221333003) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 1053958868151468072) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 1080987063388209238) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244369) (lf 936857586492899398) (lf 3244369) (lf 3244369))) (node (node (lf 11544076450) (lf 119859653066776) (lf 11544076450) (lf 11544076450)) (node (lf 5302214727) (lf 128654404042824) (lf 5302214727) (lf 5302214727)) (node (lf 110621361574202983892762670) (lf 7231862344203410636812) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 30239321546787) (lf 136352327729176) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449862223) (lf 119858310889548) (lf 7449862223) (lf 7449862223)) (node (lf 132507192058031) (lf 936849886958714892) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155085) (lf 116557292929064) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 11544002632) (lf 11879702699) (lf 11879702699)) (node (lf 53332287348809) (lf 116561118134344) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905708437720) (lf 828752501456273430) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1677893637) (lf 119855827861576) (lf 1677893637) (lf 1677893637)) (node (lf 136352328261814) (lf 100067101294632) (lf 136352328261814) (lf 136352328261814)) (node (lf 140202699612319) (lf 139646433149000) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244315) (lf 7305658340891777351716) (lf 3244315) (lf 3244315))) (node (node (lf 4228128799) (lf 128649974808587) (lf 4228128799) (lf 4228128799)) (node (lf 97926090784102505085681668) (lf 123151745466408) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584145509) (lf 1117021358502264918) (lf 7584145509) (lf 7584145509)) (node (lf 3473749) (lf 999913478834339920) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1204359) (lf 119855827861528) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 131948912148504) (lf 2751782949) (lf 2751782949)) (node (lf 1728595) (lf 128654404042838) (lf 1728595) (lf 1728595)) (node (lf 132507192107217) (lf 6051252713483388846100) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 647199) (lf 11543347211) (lf 647199) (lf 647199)) (node (lf 132504104607919) (lf 12886179912) (lf 132504104607919) (lf 132504104607919)) (node (lf 103971162662587912732344344) (lf 131954281152588) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 140204243271902) (lf 936849887629803542) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10256632915856673923090) (lf 119852807847947) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 11732696719070564040734) (lf 100061329932328) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025212121) (lf 136347495727176) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162411) (lf 8191246171619522560036) (lf 3162411) (lf 3162411))) (node (node (lf 14966579351) (lf 1144046255204073483) (lf 14966579351) (lf 14966579351)) (node (lf 15436669062) (lf 1117015860944044072) (lf 15436669062) (lf 15436669062)) (node (lf 8121098313) (lf 1080990361923141732) (lf 8121098313) (lf 8121098313)) (lf 3211615))) (node (node (node (lf 2483134469) (lf 11544002571) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498147) (lf 1117012562409111576) (lf 129204227498147) (lf 129204227498147)) (node (lf 1531272257522516036) (lf 131952938975332) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007267) (lf 828753600833699860) (lf 2007267) (lf 2007267))) (node (node (lf 3288473613) (lf 981884783385329718) (lf 3288473613) (lf 3288473613)) (node (lf 1466531) (lf 10469802056) (lf 1466531) (lf 1466531)) (node (lf 12765570287405265141786) (lf 1035951072483262560) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3383707) (lf 8191327228716233981974) (lf 3383707) (lf 3383707))) (node (node (lf 5972959257) (lf 1117009263874179083) (lf 5972959257) (lf 5972959257)) (node (lf 140200551833759) (lf 131954281152552) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181475939) (lf 139646433149004) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 7969849215037097885734) (lf 3424567) (lf 3424567))) (node (node (lf 123708011454609) (lf 4832165912) (lf 123708011454609) (lf 123708011454609)) (node (lf 663625) (lf 954863188104085558) (lf 663625) (lf 663625)) (node (lf 131407546245291) (lf 1103500669115629636) (lf 131407546245291) (lf 131407546245291)) (lf 3539301))) (node (node (node (lf 4899151889) (lf 119857237147659) (lf 4899151889) (lf 4899151889)) (node (lf 792728653582860428) (lf 1144050653250650136) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834291348) (lf 1053942375476953142) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800679) (lf 7674737328758622568468) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 119859653066763) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 10469802070) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101304989) (lf 131948912148552) (lf 15101304989) (lf 15101304989)) (node (lf 3260687) (lf 855785095008075808) (lf 3260687) (lf 3260687))) (node (node (lf 121506840682651) (lf 1035947770123173978) (lf 121506840682651) (lf 121506840682651)) (node (lf 6644392003) (lf 123151745384488) (lf 6644392003) (lf 6644392003)) (node (lf 61029808365639) (lf 1117009263874195540) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342663) (lf 8191246178216592326704) (lf 3342663) (lf 3342663))) (node (node (lf 15235063971) (lf 128654404042776) (lf 15235063971) (lf 15235063971)) (node (lf 44535388872717) (lf 126456723505254) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929895) (lf 8781316788803793485836) (lf 62129856929895) (lf 62129856929895)) (lf 3506547)))) (node (node (node (node (lf 286731) (lf 9060024344) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 5771952152) (lf 56628540203047) (lf 56628540203047)) (node (lf 62127843418185) (lf 139649520484428) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773485231) (lf 8191264172823892541452) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95117487743109) (lf 119852807553035) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745452199) (lf 11544002660) (lf 11745452199) (lf 11745452199)) (node (lf 48934106505241) (lf 12885721160) (lf 48934106505241) (lf 48934106505241)) (node (lf 2007277) (lf 8191093041535610290198) (lf 2007277) (lf 2007277))) (node (node (lf 117108525670533) (lf 9328951368) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819194011) (lf 116559775957032) (lf 12819194011) (lf 12819194011)) (node (lf 139653010940062) (lf 1053962166686400584) (lf 139653010940062) (lf 139653010940062)) (node (lf 3178785) (lf 8781397866791225835556) (lf 3178785) (lf 3178785))) (node (node (lf 6375596059) (lf 139646433263627) (lf 6375596059) (lf 6375596059)) (node (lf 116561454579844) (lf 131948912230440) (lf 116561454579844) (lf 116561454579844)) (node (lf 8121098343) (lf 1117012562409193562) (lf 8121098343) (lf 8121098343)) (node (lf 3408215) (lf 7674737355146901635140) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335435) (lf 9060515864) (lf 1335435) (lf 1335435)) (node (lf 3288670245) (lf 1008922871206674456) (lf 3288670245) (lf 3288670245)) (node (lf 5704933395) (lf 1008926174841929818) (lf 5704933395) (lf 5704933395)) (node (lf 132507124990160) (lf 7674566191972782178324) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1187975) (lf 11543543819) (lf 1187975) (lf 1187975)) (node (lf 132504104607889) (lf 123158188490848) (lf 132504104607889) (lf 132504104607889)) (node (lf 15034163412) (lf 1053958873923010644) (lf 15034163412) (lf 15034163412)) (node (lf 3162371) (lf 7969849206241004863510) (lf 3162371) (lf 3162371))) (node (node (lf 819742003734659206) (lf 131948912148491) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114341567) (lf 1035927976698888232) (lf 17114341567) (lf 17114341567)) (node (lf 123710025113761) (lf 1117019159478976584) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178801) (lf 828755801064947750) (lf 3178801) (lf 3178801))) (node (node (lf 53328528793625) (lf 100066027552792) (lf 53328528793625) (lf 53328528793625)) (node (lf 4899528773) (lf 136347495727144) (lf 4899528773) (lf 4899528773)) (node (lf 13282160192310947151912) (lf 1117024657037197412) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3342687))) (node (node (node (lf 10000375941) (lf 12886179975) (lf 10000375941) (lf 10000375941)) (node (lf 15771984035) (lf 1080987063388209176) (lf 15771984035) (lf 15771984035)) (node (lf 121510599237843) (lf 1080992564973011050) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023635) (lf 828759098391920660) (lf 2023635) (lf 2023635))) (node (node (lf 663569) (lf 1035927978913873974) (lf 663569) (lf 663569)) (node (lf 169328146415636) (lf 136349911810120) (lf 169328146415636) (lf 169328146415636)) (node (lf 122610245066955) (lf 126456722931812) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260681) (lf 7674611231267590848538) (lf 3260681) (lf 3260681))) (node (node (lf 1270064574955216906) (lf 123154362794070) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 106115691323553) (lf 116553870278696) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 1117015860944044108) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 8191246172719034187814) (lf 3244351) (lf 3244351))) (node (node (lf 8265006124671624773776) (lf 123151745089560) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 58829979623499) (lf 100067101671478) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411765419) (lf 6051198665889813790732) (lf 131407411765419) (lf 131407411765419)) (lf 3441003))) (node (node (node (lf 1188989886728896516) (lf 126454307012619) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 1062946280693858444) (lf 10469572648) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641470535) (lf 1080963973643862070) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986798647) (lf 7969930269934786052116) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 12886040676) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 119857237229658) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701915) (lf 116554944118856) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195157) (lf 999900283084193824) (lf 3195157) (lf 3195157))) (node (node (lf 88521223348365) (lf 1080983766396960858) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 131948912148520) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526567) (lf 9150593983432754987092) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375437) (lf 891817192172601406) (lf 3375437) (lf 3375437))) (node (node (lf 12013887651) (lf 981884780365135896) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920104460) (lf 139650863038590) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826572574799) (lf 7969669056758351577100) (lf 69826572574799) (lf 69826572574799)) (lf 3424633)))) (node (node (node (node (lf 548899) (lf 9060286488) (lf 548899) (lf 548899)) (node (lf 10847144912193109418018) (lf 128649974579224) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 101553901283135817486237712) (lf 116559776088148) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1144046262788341934) (lf 6124994653782087483412) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 702640716170477700) (lf 131950724382760) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452263) (lf 139649520730238) (lf 16040452263) (lf 16040452263)) (node (lf 53332287332377) (lf 136352327729224) (lf 53332287332377) (lf 53332287332377)) (node (lf 69826438225983) (lf 7674593214670058078230) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954848892909928580) (lf 131948912115723) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12752076954) (lf 11543543848) (lf 12752076954) (lf 12752076954)) (node (lf 53332690018337) (lf 123152013983816) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326241) (lf 8191147092427720228900) (lf 3326241) (lf 3326241))) (node (node (lf 10805829787) (lf 1117019160754192486) (lf 10805829787) (lf 10805829787)) (node (lf 56630687899719) (lf 1035947767908483112) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121016361) (lf 9372063002007264231514) (lf 8121016361) (lf 8121016361)) (node (lf 3178841) (lf 7969930296323065118788) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597603) (lf 126450682494987) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 119852807929880) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 1080983768879988826) (lf 14295916739) (lf 14295916739)) (node (lf 132506990543024) (lf 828752501322055700) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1433739) (lf 136350985674872) (lf 1433739) (lf 1433739)) (node (lf 8855301943827497320592) (lf 131954281513072) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136354476007636) (lf 128655746220118) (lf 136354476007636) (lf 136354476007636)) (node (lf 3252619) (lf 7969876227838769135638) (lf 3252619) (lf 3252619))) (node (node (lf 819742003734659206) (lf 116554004594699) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200686117039) (lf 1144014369366392872) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709622460577) (lf 1144042956669141064) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375413) (lf 855785095410728998) (lf 3375413) (lf 3375413))) (node (node (lf 10625756950164884619280) (lf 123155772080152) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5973286983) (lf 1080992560946429992) (lf 5973286983) (lf 5973286983)) (node (lf 61030076604459) (lf 9372063010803357253738) (lf 61030076604459) (lf 61030076604459)) (lf 3473761))) (node (node (node (lf 13221666949) (lf 10469572619) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577771) (lf 128649974808600) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510599237829) (lf 105565330669622) (lf 121510599237829) (lf 121510599237829)) (node (lf 1728691) (lf 891813891221798932) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 1116992771199516683) (lf 10805715085) (lf 10805715085)) (node (lf 11437512780695877238806) (lf 126454307012684) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253867210) (lf 139650862661732) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195149) (lf 972878684917268506) (lf 3195149) (lf 3195149))) (node (node (lf 10537361555) (lf 128651921014870) (lf 10537361555) (lf 10537361555)) (node (lf 106115624272032) (lf 126450682888232) (lf 106115624272032) (lf 106115624272032)) (node (lf 6778806309) (lf 1117021358502264908) (lf 6778806309) (lf 6778806309)) (node (lf 3350935) (lf 972878685991010346) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 139646432772120) (lf 2617548835) (lf 2617548835)) (node (lf 129207314768067) (lf 1144014372453990454) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071986469458493610) (lf 828743704692031500) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3309935))) (node (node (node (lf 106507) (lf 139648446816382) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 119857237147688) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151126) (lf 1116992771199778870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 6493974572352735019030) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403111059) (lf 136352327852152) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 126454307012708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451415) (lf 1144030862041055304) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 7969876233336327274528) (lf 3227927) (lf 3227927))) (node (node (lf 720662262378037388) (lf 123152013983755) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161633475) (lf 981901273039798312) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 119853479051350) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490125) (lf 936856486981271620) (lf 3490125) (lf 3490125))) (node (node (lf 6778298373) (lf 12885524504) (lf 6778298373) (lf 6778298373)) (node (lf 5436465223) (lf 119858310889544) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 7453178237092054122508) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 5100470283) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652230) (lf 116553870311448) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15034097808) (lf 1144030865128407124) (lf 15034097808) (lf 15034097808)) (node (lf 7584210993) (lf 7969669061156398088212) (lf 7584210993) (lf 7584210993))) (node (node (lf 253969) (lf 100067101958198) (lf 253969) (lf 253969)) (node (lf 11216124826914795094032) (lf 1008906382558887990) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526963769417) (lf 123158187999308) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204310388959) (lf 7674638250666331865110) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 30238650343447) (lf 136348770959432) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823216672815) (lf 136350985551912) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457315872) (lf 1144037459110920264) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227943) (lf 972878685588357156) (lf 3227943) (lf 3227943))) (node (node (lf 10671579287) (lf 1117021359777448042) (lf 10671579287) (lf 10671579287)) (node (lf 12027736550504854519879) (lf 1144034160575987752) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 7584129065) (lf 9371981940512506298464) (lf 7584129065) (lf 7584129065)) (node (lf 3440987) (lf 8781587036667273412678) (lf 3440987) (lf 3440987)))) (node (node (node (lf 172037) (lf 136348770959384) (lf 172037) (lf 172037)) (node (lf 10994736874783047434250) (lf 139646433148952) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 981901281160872082) (lf 1053965469650600032) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 811059) (lf 7674584206371291693076) (lf 811059) (lf 811059))) (node (node (lf 783713206245867654) (lf 100064618414134) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 450611) (lf 116558702215240) (lf 450611) (lf 450611)) (node (lf 1558297154224275530) (lf 119859653148762) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3350935) (lf 7674755344256643710998) (lf 3350935) (lf 3350935))) (node (node (lf 48930482233367) (lf 1008922871206674443) (lf 48930482233367) (lf 48930482233367)) (node (lf 17114325175) (lf 12885606440) (lf 17114325175) (lf 17114325175)) (node (lf 1013431976446263456) (lf 1080980466318344268) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3506485) (lf 936849888703545382) (lf 3506485) (lf 3506485))) (node (node (lf 123708011454623) (lf 131951865233432) (lf 123708011454623) (lf 123708011454623)) (node (lf 5436416069) (lf 1144046255204073512) (lf 5436416069) (lf 5436416069)) (node (lf 1630363545428901930) (lf 1103486373316771876) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3391845))) (node (node (node (lf 1630343) (lf 116558702215179) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 1080990361923141656) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406084) (lf 100061330079798) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 1071957876316946452) (lf 2023543) (lf 2023543))) (node (node (lf 14027071633) (lf 12886040648) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091751) (lf 116558702346324) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305051) (lf 1144046259633373296) (lf 15101305051) (lf 15101305051)) (node (lf 3326221) (lf 7969732118148251156512) (lf 3326221) (lf 3326221))) (node (node (lf 14698111123) (lf 139647037456470) (lf 14698111123) (lf 14698111123)) (node (lf 4765294659) (lf 139646433034280) (lf 4765294659) (lf 4765294659)) (node (lf 6913024039) (lf 981901273039814740) (lf 6913024039) (lf 6913024039)) (node (lf 3211591) (lf 999900284157935664) (lf 3211591) (lf 3211591))) (node (node (lf 6644097059) (lf 11543347224) (lf 6644097059) (lf 6644097059)) (node (lf 1053962173196812426) (lf 12886310998) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906726061) (lf 7453151215494289850380) (lf 15906726061) (lf 15906726061)) (lf 3506545))) (node (node (node (lf 1155211) (lf 12886040616) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 128653330300968) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348821) (lf 9371981917422762115126) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050661371723958) (lf 7969714098252183502870) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 14161240211) (lf 116557292929096) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 139648446742628) (lf 136902151184567) (lf 136902151184567)) (node (lf 105785658223678075989245982) (lf 126450683002952) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408153) (lf 7969930276531855818784) (lf 3408153) (lf 3408153))) (node (node (lf 990879889489035404) (lf 1117015860944044043) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 46734412161093) (lf 1080980466318344232) (lf 46734412161093) (lf 46734412161093)) (node (lf 1071983720075411622) (lf 1117015860944044118) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342673) (lf 999907981276201030) (lf 3342673) (lf 3342673))) (node (node (lf 11074289796) (lf 123158187999256) (lf 11074289796) (lf 11074289796)) (node (lf 6375989323) (lf 131952938975304) (lf 6375989323) (lf 6375989323)) (node (lf 132507192090855) (lf 828753600296828940) (lf 132507192090855) (lf 132507192090855)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 126452897726475) (lf 286725) (lf 286725)) (node (lf 56627600613411) (lf 139650862661656) (lf 56627600613411) (lf 56627600613411)) (node (lf 1712209) (lf 123156845822028) (lf 1712209) (lf 1712209)) (node (lf 140203907735727) (lf 7969849200743446724620) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1206973497100812292) (lf 116557561364520) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11879702695) (lf 11544002636) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769431) (lf 12885606472) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905708437688) (lf 7010501420816051503126) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5704458261) (lf 123154362794056) (lf 5704458261) (lf 5704458261)) (node (lf 16644571321) (lf 12886310952) (lf 16644571321) (lf 16644571321)) (node (lf 139653010940122) (lf 1008926169741606984) (lf 139653010940122) (lf 139653010940122)) (node (lf 3277083) (lf 7674593222366639472676) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 131948912345099) (lf 6375612447) (lf 6375612447)) (node (lf 14228693186) (lf 6711590952) (lf 14228693186) (lf 14228693186)) (node (lf 8121016421) (lf 1144050653250650198) (lf 8121016421) (lf 8121016421)) (node (lf 3490133) (lf 999917876880851032) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335431) (lf 119852807421963) (lf 1335431) (lf 1335431)) (node (lf 3288670247) (lf 136347495530520) (lf 3288670247) (lf 3288670247)) (node (lf 5839167571) (lf 131952938975318) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107185) (lf 6493974571253223391252) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 647215) (lf 116559775957003) (lf 647215) (lf 647215)) (node (lf 106114751766673) (lf 12886179916) (lf 106114751766673) (lf 106114751766673)) (node (lf 103972048106303450790821912) (lf 139650862661708) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 140204243271870) (lf 972878684648833046) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10256777031044749778962) (lf 6711509003) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12953575607) (lf 981884780365135912) (lf 12953575607) (lf 12953575607)) (node (lf 123710025212113) (lf 139646433263688) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195179) (lf 8191264186018032074788) (lf 3195179) (lf 3195179))) (node (node (lf 14966841503) (lf 1144050653854679160) (lf 14966841503) (lf 14966841503)) (node (lf 126457193447558) (lf 126450683117608) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121098281) (lf 1117019159478976612) (lf 8121098281) (lf 8121098281)) (lf 3244383))) (node (node (node (lf 4630618117) (lf 11544002699) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 1144034160575987736) (lf 15772000427) (lf 15772000427)) (node (lf 1531272257522515988) (lf 136350985551972) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007251) (lf 7969741118750436147220) (lf 2007251) (lf 2007251))) (node (node (lf 5435957261) (lf 981884780365135883) (lf 5435957261) (lf 5435957261)) (node (lf 1466515) (lf 126454307012680) (lf 1466515) (lf 1466515)) (node (lf 122610379350219) (lf 1053965470992777312) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178761) (lf 6272613645666841002010) (lf 3178761) (lf 3178761))) (node (node (lf 10330573015638421454868) (lf 1144030862645379156) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9371810785588483047582) (lf 136352327729192) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7181492323) (lf 1117012562409111628) (lf 7181492323) (lf 7181492323)) (node (lf 3506487) (lf 7305793449980110340134) (lf 3506487) (lf 3506487))) (node (node (lf 864779649745649808) (lf 5100601368) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 729161) (lf 100067101556790) (lf 729161) (lf 729161)) (node (lf 130307900137643) (lf 5534689831825006821388) (lf 130307900137643) (lf 130307900137643)) (lf 3309929))) (node (node (node (lf 4899282969) (lf 123155772080139) (lf 4899282969) (lf 4899282969)) (node (lf 1062946280693907620) (lf 11544002600) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232775721031) (lf 1080963973643829302) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 7969885233938512265236) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111379) (lf 123158187999243) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841255) (lf 126454307012694) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832803997) (lf 136347495530568) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 882806692772347936) (lf 3293455) (lf 3293455))) (node (node (lf 86322065875085) (lf 1035947767908483083) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 6711509032) (lf 13356277955) (lf 13356277955)) (node (lf 56631493189671) (lf 981901273710936148) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162443) (lf 7674755358550294872112) (lf 3162443) (lf 3162443))) (node (node (lf 11476983971) (lf 131952938975256) (lf 11476983971) (lf 11476983971)) (node (lf 1495239061920104516) (lf 128655746760810) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826572574827) (lf 7231799293808627335180) (lf 69826572574827) (lf 69826572574827)) (lf 3252619)))) (node (node (node (node (lf 548875) (lf 11542921227) (lf 548875) (lf 548875)) (node (lf 10846928735012546469922) (lf 123151745351704) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 62128917192781) (lf 116559775973460) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452463) (lf 7969930265536739541004) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293082253) (lf 123154362794024) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 126455381196902) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882073) (lf 126456722931784) (lf 66526426882073) (lf 66526426882073)) (node (lf 1941725) (lf 6494001593950499291158) (lf 1941725) (lf 1941725))) (node (node (lf 85771907383428) (lf 126450682888203) (lf 85771907383428) (lf 85771907383428)) (node (lf 12013887643) (lf 11543429160) (lf 12013887643) (lf 12013887643)) (node (lf 139652943790238) (lf 1080983764853276744) (lf 139652943790238) (lf 139652943790238)) (node (lf 3211553) (lf 828759099465662500) (lf 3211553) (lf 3211553))) (node (node (lf 4228112407) (lf 1053968763756265483) (lf 4228112407) (lf 4228112407)) (node (lf 116561454579844) (lf 136347495612456) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584145481) (lf 1144034160576069722) (lf 7584145481) (lf 7584145481)) (node (lf 3424599) (lf 7969885260326791331908) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597579) (lf 6711083019) (lf 1597579) (lf 1597579)) (node (lf 3288670245) (lf 116554944118808) (lf 3288670245) (lf 3288670245)) (node (lf 6107619411) (lf 119858310971482) (lf 6107619411) (lf 6107619411)) (node (lf 132507124990128) (lf 7969714097152671875092) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1302673) (lf 126455380754443) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 12886179940) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136354476007636) (lf 1144030866470584404) (lf 136354476007636) (lf 136354476007636)) (node (lf 3187075) (lf 7305793441184017317910) (lf 3187075) (lf 3187075))) (node (node (lf 86871553228934) (lf 136347495530507) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691372719) (lf 1053942375476805672) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709890961617) (lf 1144040757645852744) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211569) (lf 828759099599880230) (lf 3211569) (lf 3211569))) (node (node (lf 53328528744465) (lf 10469572632) (lf 53328528744465) (lf 53328528744465)) (node (lf 48933703852103) (lf 139646433263656) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282196226605658472488) (lf 1144050653250650212) (lf 13282196226605658472488) (lf 13282196226605658472488)) (lf 3375457))) (node (node (node (lf 11074117765) (lf 12886179851) (lf 11074117765) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 1117015860944044056) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311307530437) (lf 1117021361992040554) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023603) (lf 7674638249566820237332) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 1035927976698888203) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 139648446742600) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 128655746220132) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 8191120065332397817882) (lf 3293449) (lf 3293449))) (node (node (lf 10404368998033136959498) (lf 123151745466379) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115288670369) (lf 5771952168) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772442819) (lf 1144037459110920268) (lf 15772442819) (lf 15772442819)) (node (lf 3277119) (lf 8781587019075087368230) (lf 3277119) (lf 3277119))) (node (node (lf 1008911880453079184) (lf 6711214104) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99739700883462732043010058) (lf 1053942379906416694) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129207851638955) (lf 6124985642184786214924) (lf 129207851638955) (lf 129207851638955)) (lf 3457387))) (node (node (node (lf 1188989886728962052) (lf 128653330300939) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 1433647) (lf 10469605416) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 1116992771199696950) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 8191327227616722354196) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 126456722931723) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 1144034162589548634) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690001999) (lf 1035944469373550664) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227925) (lf 1071957877122252832) (lf 3227925) (lf 3227925))) (node (node (lf 121506840682645) (lf 1117012562409111563) (lf 121506840682645) (lf 121506840682645)) (node (lf 13624729795) (lf 136347495530536) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 1117009263874310228) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391821) (lf 972881985465417790) (lf 3391821) (lf 3391821))) (node (node (lf 15235113123) (lf 1008906378532012056) (lf 15235113123) (lf 15235113123)) (node (lf 1495237412451287052) (lf 11543347272) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826572574767) (lf 6272586616372495335436) (lf 69826572574767) (lf 69826572574767)) (lf 3449251)))) (node (node (node (node (lf 9518817198302440800260) (lf 4832034827) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 819750800901554310) (lf 131948912115736) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 101553901350691461298454544) (lf 1053958872580833364) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1144045712696983726) (lf 6493929535256949604372) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 774698310208405636) (lf 136348502523944) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040583343) (lf 100066027700278) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865737) (lf 139650862661704) (lf 66526426865737) (lf 66526426865737)) (node (lf 1720444884563640414) (lf 7969741119849947774998) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 116558702747780) (lf 131950724382792) (lf 116558702747780) (lf 116558702747780)) (node (lf 11946770586) (lf 126455380754472) (lf 11946770586) (lf 11946770586)) (node (lf 53332689952801) (lf 1035951066443415624) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195173) (lf 855785095276511268) (lf 3195173) (lf 3195173))) (node (node (lf 10805829783) (lf 1144040757645852683) (lf 10805829783) (lf 10805829783)) (node (lf 56630687883331) (lf 1053962166686400552) (lf 56630687883331) (lf 56630687883331)) (node (lf 6912811049) (lf 1117015860944076896) (lf 6912811049) (lf 6912811049)) (node (lf 3277145) (lf 8191291225207982391364) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7158066364012550996100) (lf 128649974185995) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342097980609806346) (lf 123151745466392) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14295916691) (lf 1117012565899018330) (lf 14295916691) (lf 14295916691)) (node (lf 974947) (lf 7010501419716539875348) (lf 974947) (lf 974947))) (node (node (lf 1302663) (lf 136350985551883) (lf 1302663) (lf 1302663)) (node (lf 1080969475564880016) (lf 136352328024184) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1794139) (lf 131954281152598) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 7674737329858134196246) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768341) (lf 981901276059746388) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200686117023) (lf 12885491752) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976714764496) (lf 1117024657037197384) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391797) (lf 882806693175001126) (lf 3391797) (lf 3391797))) (node (node (lf 1297089471455625232) (lf 10469802008) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 598087) (lf 1117021358502264872) (lf 598087) (lf 598087)) (node (lf 58830516477995) (lf 1103463281961631756) (lf 58830516477995) (lf 58830516477995)) (lf 3490145))) (node (node (node (lf 13221798021) (lf 10470088780) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 131948912345112) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237781) (lf 954868686333313078) (lf 121510599237781) (lf 121510599237781)) (node (lf 1108019663920054450) (lf 936849887495585812) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 11879456909) (lf 1144014369970962486) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091763) (lf 128653330301004) (lf 105015777091763) (lf 105015777091763)) (node (lf 999920078253867162) (lf 1144040762075234406) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244301) (lf 7674728324857902694426) (lf 3244301) (lf 3244301))) (node (node (lf 120407060603027) (lf 128649974693899) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115624206496) (lf 128649974579240) (lf 106115624206496) (lf 106115624206496)) (node (lf 6778560549) (lf 1117024657037197388) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 882806693846089776) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 100067101294616) (lf 2885984291) (lf 2885984291)) (node (lf 119860392116362) (lf 12886310984) (lf 119860392116362) (lf 119860392116362)) (node (lf 1062978719843958954) (lf 7010429357724455305228) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3342703))) (node (node (node (lf 221195) (lf 100064618266664) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 123155772080168) (lf 7449485359) (lf 7449485359)) (node (lf 103367511405016791359471638) (lf 8486511180285328752694) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783975) (lf 828750302432985110) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013723795) (lf 136352327729163) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 128653330301028) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364418639) (lf 119852807929928) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277079) (lf 7674737335355692335136) (lf 3277079) (lf 3277079))) (node (node (lf 990879889489084564) (lf 1035951068658057312) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15235375299) (lf 1008922871206674472) (lf 15235375299) (lf 15235375299)) (node (lf 135805189808295) (lf 1117012562409111638) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178833) (lf 972885284000301124) (lf 3178833) (lf 3178833))) (node (node (lf 10773348921001831055364) (lf 116561118134296) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6376005711) (lf 11543543880) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332567638062) (lf 7674539165976971395084) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 116557292929048) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 119852807847960) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16107839632) (lf 119858310889558) (lf 16107839632) (lf 16107839632)) (node (lf 62129856716849) (lf 8191029990041315360788) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385041) (lf 100067101294603) (lf 385041) (lf 385041)) (node (lf 11216124826914795094032) (lf 100066027929654) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332287234073) (lf 12885721164) (lf 53332287234073) (lf 53332287234073)) (node (lf 140204310388927) (lf 7969786155846221561878) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 47830836387863) (lf 139647037456456) (lf 47830836387863) (lf 47830836387863)) (node (lf 1432179319744348190) (lf 139649520484392) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1585320401457250336) (lf 126450683117640) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260711) (lf 8191210142822503530532) (lf 3260711) (lf 3260711))) (node (node (lf 12819095707) (lf 1144042956669141003) (lf 12819095707) (lf 12819095707)) (node (lf 12027736550504854511682) (lf 123152013983784) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8121000009) (lf 9150639026026098540640) (lf 8121000009) (lf 8121000009)) (node (lf 3473755) (lf 8191327255104513048646) (lf 3473755) (lf 3473755)))) (node (node (node (lf 303109) (lf 139647037456408) (lf 303109) (lf 303109)) (node (lf 11745468587) (lf 1008926169741606936) (lf 11745468587) (lf 11745468587)) (node (lf 1744981) (lf 1117015864433901664) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 7969732111551181389844) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 100064618446902) (lf 1187857) (lf 1187857)) (node (lf 1499315) (lf 10469687368) (lf 1499315) (lf 1499315)) (node (lf 1558297154224275482) (lf 1035947773948379226) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3449251) (lf 7969930271034297679894) (lf 3449251) (lf 3449251))) (node (node (lf 5972893719) (lf 1035944471588290644) (lf 5972893719) (lf 5972893719)) (node (lf 17114325167) (lf 119859653066792) (lf 17114325167) (lf 17114325167)) (node (lf 1013430876934635680) (lf 1117009263874179148) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3522869) (lf 972878685722574886) (lf 3522869) (lf 3522869))) (node (node (lf 106113677893777) (lf 136349911810072) (lf 106113677893777) (lf 106113677893777)) (node (lf 5973286981) (lf 105565331488822) (lf 5973286981) (lf 5973286981)) (node (lf 1630361895557480490) (lf 1103503965503078436) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3424613))) (node (node (node (lf 2751668229) (lf 10470088790) (lf 2751668229) (lf 2751668229)) (node (lf 130304007577765) (lf 1144040757645852696) (lf 130304007577765) (lf 130304007577765)) (node (lf 9003002018649834406036) (lf 1008906378532159542) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523817079) (lf 7969849205141493235732) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027202705) (lf 12885524491) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 1035944472997576788) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853205) (lf 119852807848008) (lf 14832853205) (lf 14832853205)) (node (lf 3162383) (lf 828753601639006240) (lf 3162383) (lf 3162383))) (node (node (lf 8043492070650799079562) (lf 139646433148939) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 116553870311464) (lf 5033730115) (lf 5033730115)) (node (lf 7449927751) (lf 1008922871206690900) (lf 7449927751) (lf 7449927751)) (node (lf 3227975) (lf 7969849220534656024624) (lf 3227975) (lf 3227975))) (node (node (lf 11208532131) (lf 11543429144) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921925) (lf 119859653738586) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177901) (lf 7674512144379207122956) (lf 16175177901) (lf 16175177901)) (lf 3359091))) (node (node (node (lf 1269899) (lf 9060286504) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 131951865233448) (lf 4228243495) (lf 4228243495)) (node (lf 48934106603593) (lf 9150639002936354357302) (lf 48934106603593) (lf 48934106603593)) (node (lf 2039929) (lf 8191075027137100775446) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 116553870278667) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886417590) (lf 1053968767111741542) (lf 12886417590) (lf 12886417590)) (node (lf 140202833862875) (lf 128649974693960) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522841) (lf 8191327234213792120864) (lf 3522841) (lf 3522841))) (node (node (lf 1302559) (lf 1144037459715145824) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 1117009263874179112) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108012517094375590) (lf 126450683117654) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375445) (lf 936859785516154954) (lf 3375445) (lf 3375445))) (node (node (lf 94569074278532) (lf 12885721112) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731147) (lf 136350985551944) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735787) (lf 7453250294686092181516) (lf 140203907735787) (lf 140203907735787)) (lf 3408255))))) (node (node (node (node (node (lf 548869) (lf 10470088728) (lf 548869) (lf 548869)) (node (lf 56628003282983) (lf 5100863512) (lf 56628003282983) (lf 56628003282983)) (node (lf 53331750412365) (lf 128654404042828) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773485287) (lf 7674737324360576057356) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 9887797105876965343236) (lf 9060401192) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819243183) (lf 116559776546900) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348761) (lf 119859653066824) (lf 53332287348761) (lf 53332287348761)) (node (lf 1121531563521802424) (lf 7674584207470803320854) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10182981044251920580612) (lf 123151745351691) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819259563) (lf 11543314472) (lf 12819259563) (lf 12819259563)) (node (lf 123160269373598) (lf 119853479051336) (lf 123160269373598) (lf 123160269373598)) (node (lf 3293467) (lf 7969741127546529169444) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 136347495727115) (lf 2080595991) (lf 2080595991)) (node (lf 116561454579844) (lf 126450683002920) (lf 116561454579844) (lf 116561454579844)) (node (lf 6913040457) (lf 1008926170010091610) (lf 6913040457) (lf 6913040457)) (node (lf 3539285) (lf 1071975470918910040) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597575) (lf 123154362794008) (lf 1597575) (lf 1597575)) (node (lf 3288670247) (lf 116554004594712) (lf 3288670247) (lf 3288670247)) (node (lf 6107603027) (lf 136350985551958) (lf 6107603027) (lf 6107603027)) (node (lf 132507191877809) (lf 828750302298767380) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9961593105864873607178) (lf 119858310889483) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 132504104607917) (lf 116561118724180) (lf 132504104607917) (lf 132504104607917)) (node (lf 103972048137830297584074776) (lf 116561118150740) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 140204243140798) (lf 999900282413105174) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10256777044239291973655) (lf 126450682920971) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12953575599) (lf 1008906378532012072) (lf 12953575599) (lf 12953575599)) (node (lf 123710025179345) (lf 1053968763756265544) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244331) (lf 8191327236412815376420) (lf 3244331) (lf 3244331))) (node (node (lf 8191210140627843104918) (lf 1144050653250650123) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120453701) (lf 128649974808616) (lf 44535120453701) (lf 44535120453701)) (node (lf 7583899689) (lf 1080992560946430052) (lf 7583899689) (lf 7583899689)) (lf 3277151))) (node (node (node (lf 4630683653) (lf 100066028216374) (lf 4630683653) (lf 4630683653)) (node (lf 11745452195) (lf 123152013983768) (lf 11745452195) (lf 11745452195)) (node (lf 1531270608053633044) (lf 139649520484452) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007219) (lf 828755799856988180) (lf 2007219) (lf 2007219))) (node (node (lf 270353) (lf 1008906381149601846) (lf 270353) (lf 270353)) (node (lf 417829) (lf 128653330301000) (lf 417829) (lf 417829)) (node (lf 122610379350171) (lf 1080987068757049440) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211529) (lf 828753601236353050) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 119855827861590) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 139650862661672) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772475619) (lf 123152013983820) (lf 15772475619) (lf 15772475619)) (node (lf 3522871) (lf 7674728331454972461094) (lf 3522871) (lf 3522871))) (node (node (lf 1008894837821505680) (lf 116553870016536) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1663051) (lf 981884785868357686) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 5682263784414951669772) (lf 131407411962059) (lf 131407411962059)) (lf 3359083))) (node (node (node (lf 1188972293469110276) (lf 10469801995) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 1062946280693907596) (lf 100066027552808) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775720983) (lf 1116992771199664182) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800631) (lf 8191246162823429537812) (lf 8523800631) (lf 8523800631))) (node (node (lf 3422724115) (lf 12886007908) (lf 3422724115) (lf 3422724115)) (node (lf 105015642841239) (lf 128653330301014) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826911) (lf 116554004594760) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 936849888300892192) (lf 3326223) (lf 3326223))) (node (node (lf 121506572230805) (lf 1053962168632688730) (lf 121506572230805) (lf 121506572230805)) (node (lf 13624713411) (lf 126450682921000) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 9150566961834990714964) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 8191327243009885143088) (lf 3195211) (lf 3195211))) (node (node (lf 12013854883) (lf 136350985551896) (lf 12013854883) (lf 12013854883)) (node (lf 12248998395249496195084) (lf 131954281644144) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 69826572574823) (lf 7453160222693544607756) (lf 69826572574823) (lf 69826572574823)) (lf 3375481)))) (node (node (node (node (lf 286739) (lf 100064618266648) (lf 286739) (lf 286739)) (node (lf 10847144907794660253730) (lf 6711476248) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 62128917192777) (lf 981901278542774356) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796782) (lf 5903633724897170210836) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 95118293049477) (lf 123151745089547) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 128654404452458) (lf 16040452267) (lf 16040452267)) (node (lf 53332287332425) (lf 128655746220104) (lf 53332287332425) (lf 53332287332425)) (node (lf 16376496348) (lf 828753600967917590) (lf 16376496348) (lf 16376496348))) (node (node (lf 116558702747794) (lf 128651921014856) (lf 116558702747794) (lf 116558702747794)) (node (lf 12752142506) (lf 119858310889512) (lf 12752142506) (lf 12752142506)) (node (lf 1843297) (lf 1117012562409111624) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 7305703376888051138596) (lf 3244321) (lf 3244321))) (node (node (lf 6375596055) (lf 1080990361923141643) (lf 6375596055) (lf 6375596055)) (node (lf 14228693124) (lf 1008926169741606952) (lf 14228693124) (lf 14228693124)) (node (lf 7584145449) (lf 9150639022727563657306) (lf 7584145449) (lf 7584145449)) (node (lf 3490135) (lf 8191246189211708604484) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335443) (lf 9328951320) (lf 1335443) (lf 1335443)) (node (lf 335909) (lf 1053958868151468056) (lf 335909) (lf 335909)) (node (lf 5839151123) (lf 1035947772606201946) (lf 5839151123) (lf 5839151123)) (node (lf 1085498367919390896) (lf 6125057704176870785044) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1433745) (lf 128654404042763) (lf 1433745) (lf 1433745)) (node (lf 1080969475564880044) (lf 126456723374182) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16644776148) (lf 123158187999318) (lf 16644776148) (lf 16644776148)) (node (lf 3195139) (lf 7453367393773962166294) (lf 3195139) (lf 3195139))) (node (node (lf 100065692762246) (lf 139646433067019) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115691372703) (lf 1080963973643681832) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709890961569) (lf 1080992560946430024) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244337) (lf 7305703377987562766374) (lf 3244337) (lf 3244337))) (node (node (lf 1297054836638023696) (lf 10469605400) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 5436416071) (lf 1080990361923141672) (lf 5436416071) (lf 5436416071)) (node (lf 1925227) (lf 9150666050922397696102) (lf 1925227) (lf 1925227)) (lf 3408225))) (node (node (node (lf 13221601413) (lf 12886179979) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 1144037459110920216) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530389) (lf 1144042959756312682) (lf 119311307530389) (lf 119311307530389)) (node (lf 1859795) (lf 7969786154746709934100) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 1080963975187660854) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 10469687372) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 131954281152612) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 7969786158045244817434) (lf 3326217) (lf 3326217))) (node (node (lf 10671595675) (lf 126452897726550) (lf 10671595675) (lf 10671595675)) (node (lf 869299194036617376) (lf 123151745351720) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772442787) (lf 136347495727180) (lf 15772442787) (lf 15772442787)) (node (lf 3309887) (lf 8191327237512327004198) (lf 3309887) (lf 3309887))) (node (node (lf 1008911880453062800) (lf 131948911853592) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99740291179273090748661770) (lf 1080963977670688822) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071986469458690250) (lf 6272559594774731063308) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3506539))) (node (node (node (lf 1188989886728962064) (lf 136349911810059) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 3288719403) (lf 116558702215208) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 8634031089679745056822) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114800375) (lf 6051252714582900473878) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403094675) (lf 128655746220043) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 123155772112992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701911) (lf 1080980466318344264) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162391) (lf 7305793446681575456800) (lf 3162391) (lf 3162391))) (node (node (lf 121506840682637) (lf 1144034161180262490) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161600707) (lf 139646433067048) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 9150639019429028773972) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440973) (lf 999903583229689918) (lf 3440973) (lf 3440973))) (node (node (lf 1351717) (lf 1116992771199516696) (lf 1351717) (lf 1351717)) (node (lf 1495239061920055308) (lf 116559775957064) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826438324327) (lf 7231817308207136849932) (lf 69826438324327) (lf 69826438324327)) (lf 3506553)))) (node (node (node (node (lf 1106053) (lf 9328721944) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 136347495497752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 132506252353681) (lf 1080980470345105492) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 828744804740546580) (lf 1974385) (lf 1974385))) (node (node (lf 774704907479523466) (lf 136347495235595) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1450033) (lf 100066027733046) (lf 1450033) (lf 1450033)) (node (lf 48933972287513) (lf 116561118134348) (lf 48933972287513) (lf 48933972287513)) (node (lf 1720444884563640382) (lf 8191102048734865047574) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1237015) (lf 136348502523976) (lf 1237015) (lf 1237015)) (node (lf 104465551409306) (lf 128654404042792) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332287299617) (lf 1080987063388209224) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162407) (lf 882806693040783396) (lf 3162407) (lf 3162407))) (node (node (lf 12819112095) (lf 1080992560946429963) (lf 12819112095) (lf 12819112095)) (node (lf 12027664488512367419458) (lf 1080983764853276712) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 8121098341) (lf 1144037459110953056) (lf 8121098341) (lf 8121098341)) (node (lf 3359067) (lf 7969930297422576746566) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 136348502523928) (lf 1089541) (lf 1089541)) (node (lf 10994736874783047434250) (lf 126450683002904) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698569923) (lf 1144034163663290458) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 7231862348601457147924) (lf 974931) (lf 974931))) (node (node (lf 1433735) (lf 139649520484363) (lf 1433735) (lf 1433735)) (node (lf 1080969475564863632) (lf 139650862907518) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232909840411) (lf 136352327729238) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 7969885235038023893014) (lf 3293443) (lf 3293443))) (node (node (lf 1677910037) (lf 981901273039798283) (lf 1677910037) (lf 1677910037)) (node (lf 12819292335) (lf 12885524520) (lf 12819292335) (lf 12819292335)) (node (lf 1013431976714764448) (lf 1144046255204073544) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3424565) (lf 891813892429758502) (lf 3424565) (lf 3424565))) (node (node (lf 106113677910173) (lf 126454307012632) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933703852101) (lf 1144042956669141032) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630363545429098570) (lf 1103466580496564236) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3514795))) (node (node (node (lf 1237127) (lf 10469605387) (lf 1237127) (lf 1237127)) (node (lf 130303739125925) (lf 136347495727128) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311307415701) (lf 105565330898998) (lf 119311307415701) (lf 119311307415701)) (node (lf 2040053) (lf 972878684514615316) (lf 2040053) (lf 2040053))) (node (node (lf 14026940557) (lf 12886007880) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 136349911810124) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920078253801626) (lf 1117021363334217834) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260685) (lf 6125057710773940551712) (lf 3260685) (lf 3260685))) (node (node (lf 14698127515) (lf 136348502523990) (lf 14698127515) (lf 14698127515)) (node (lf 106115221553312) (lf 131948912115752) (lf 106115221553312) (lf 106115221553312)) (node (lf 1603336999258325028) (lf 1144046255204073548) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195205) (lf 891813893100847152) (lf 3195205) (lf 3195205))) (node (node (lf 2886000675) (lf 12886310936) (lf 2886000675) (lf 2886000675)) (node (lf 128656485138570) (lf 12886310988) (lf 128656485138570) (lf 128656485138570)) (node (lf 1071985919098699946) (lf 7231790286609372577804) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3408241))) (node (node (node (lf 352267) (lf 100059182333963) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 10469802024) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215052822) (lf 8855446061760190873654) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114783927) (lf 7231844335302459260950) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161207443) (lf 136352327884920) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 131951865233508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105784551419033653416149022) (lf 123151745466440) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293463) (lf 8191246169420499304480) (lf 3293463) (lf 3293463))) (node (node (lf 990879889489084556) (lf 1035951066443415563) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8338874188302428700867) (lf 116554944118824) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720846534) (lf 123152013983830) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3211601) (lf 999906881764573252) (lf 3211601) (lf 3211601))) (node (node (lf 94569074278532) (lf 12885606424) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449747535) (lf 126455380754504) (lf 7449747535) (lf 7449747535)) (node (lf 110621361578709332299202606) (lf 7231844329804901122060) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 116553869885451) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 123151745384472) (lf 26940786663461) (lf 26940786663461)) (node (lf 131956429430928) (lf 123156845822038) (lf 131956429430928) (lf 131956429430928)) (node (lf 7583965233) (lf 6051225691885624573972) (lf 7583965233) (lf 7583965233))) (node (node (lf 647185) (lf 12886310923) (lf 647185) (lf 647185)) (node (lf 106114751783085) (lf 1053942378832674870) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769369) (lf 126456722931788) (lf 66526963769369) (lf 66526963769369)) (node (lf 140204310257855) (lf 855785094336987158) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 47832447000599) (lf 139646433034251) (lf 47832447000599) (lf 47832447000599)) (node (lf 1432213954964602910) (lf 100060390408232) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 12986944728738332016672) (lf 128649974808648) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3309863) (lf 7674728330355460833316) (lf 3309863) (lf 3309863))) (node (node (lf 14966579355) (lf 1117024657037197323) (lf 14966579355) (lf 14966579355)) (node (lf 13356253318) (lf 1053965465221333032) (lf 13356253318) (lf 13356253318)) (node (lf 8120999977) (lf 9150666047623862812768) (lf 8120999977) (lf 8120999977)) (node (lf 3490139) (lf 8781650087062056714310) (lf 3490139) (lf 3490139)))) (node (node (node (lf 565253) (lf 10469310475) (lf 565253) (lf 565253)) (node (lf 129204361732267) (lf 119853479051288) (lf 129204361732267) (lf 129204361732267)) (node (lf 46734814781461) (lf 1144037462198173792) (lf 46734814781461) (lf 46734814781461)) (node (lf 1666396739890462770) (lf 8781388850795878055956) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 139277) (lf 954863185621057590) (lf 139277) (lf 139277)) (node (lf 12282388643) (lf 119857237147720) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224209946) (lf 1080983770222166106) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3514795) (lf 8191291199919214952470) (lf 3514795) (lf 3514795))) (node (node (lf 2214797333) (lf 1035944469373550603) (lf 2214797333) (lf 2214797333)) (node (lf 17114325151) (lf 123158187999272) (lf 17114325151) (lf 17114325151)) (node (lf 1859683) (lf 123151745466444) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 999900283486847014) (lf 3359031) (lf 3359031))) (node (node (lf 123705863938193) (lf 11543052312) (lf 123705863938193) (lf 123705863938193)) (node (lf 598085) (lf 100067101442102) (lf 598085) (lf 598085)) (node (lf 13355938164155175485482) (lf 134702523793446) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3457381))) (node (node (node (lf 4899151877) (lf 10469687307) (lf 4899151877) (lf 4899151877)) (node (lf 130304007577741) (lf 1117021358502264856) (lf 130304007577741) (lf 130304007577741)) (node (lf 9002984002601856041108) (lf 100062269603894) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147479) (lf 7674728321559367811092) (lf 8121147479) (lf 8121147479))) (node (node (lf 936845490254913676) (lf 116561118134283) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 101717107859607) (lf 1080980469271363668) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 6711509064) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 7969741125347505913888) (lf 3211535) (lf 3211535))) (node (node (lf 88521223397525) (lf 1008926169741606923) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 5771984936) (lf 5033746499) (lf 5033746499)) (node (lf 7449927719) (lf 116554944135252) (lf 7449927719) (lf 7449927719)) (node (lf 3260743) (lf 7674728336952530599984) (lf 3260743) (lf 3260743))) (node (node (lf 11476967587) (lf 119858310889496) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 123158188621920) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957302050988) (lf 7969660049559096819724) (lf 131957302050988) (lf 131957302050988)) (lf 3391859))) (node (node (node (lf 1400971) (lf 9328721960) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 100067102130230) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882133) (lf 9371999931821271629878) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307161176) (lf 6125057705276382412822) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1220629) (lf 9060401224) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 1117021360918298730) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195679) (lf 131948912230472) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162395) (lf 6494001601647080685604) (lf 3162395) (lf 3162395))) (node (node (lf 2214846491) (lf 1144037459110920203) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 1144030862041055272) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720617126) (lf 136347495727190) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391829) (lf 972888582535184458) (lf 3391829) (lf 3391829))) (node (node (lf 11544076420) (lf 126456722931736) (lf 11544076420) (lf 11544076420)) (node (lf 6375989319) (lf 139649520484424) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090799) (lf 882806691430170636) (lf 132507192090799) (lf 132507192090799)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p32668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x116a230c65908c11a1632b86848d0f195c3434fa980fa3ea20aec07d02b90e8e02d83a2a1ff19c434150fd86da0e7a7d2c0591f491c8e14a80ba846f1c8c11b50fb828606c281ac057206943e603a80e5029143de2a68034a1eb1764319505381a6024e03d80928257015c0ca812a8e4b414c392508783120b3c84350f38a561e82878c533084143be0cc8529038d0e9602d83a4a1db176c13350eb8bfa1aa2812d0590e9f1ea43a7471b84fa062418e90250e361f943a547698ea61da2874c6d10dff1fcc37f50e780e6030c0218084a1cb01f40cf86f2a15f065405d438d80660e32371c28f0c29029e37180a68de7037405d46e1814e1b843f286f3215e048a871c07720d143863ac86c48d7301e435c90bea1bf1c043ad507fa0fe06ca858c35f2161411e82380a6a1bb09dc81250db81ba435a86cc75b0ecf1fd43b350d780fe0a0c05d43d981020f6236ec0a70dba1fcc362806b000a429a86ac2a90175434e06c81c6a09b029c82681248ebb029c36e86e10fe61f94362875d21a301a4867c007072d0f6e04083daa19b2ebc5d985ef1775432e02c8285017543261dd8410a187062403a90c2a18f143c20a50c5859e1c7a861c0eb21830b3c834408980720222855c0c907f242aa85fc3f106be42f61d88398a17703241ff8561215542e605386e1216f1b2403546e78dce029a85ac457095542ce09c8124a16316cc1e850af859a08527dec5151f7942b63648778a15708c41da86b2a1531b7405350a783fe083a3efc7f70fbe18fa852c221007a019a851c6c90e5d428609c80c7044a09c438f509f807e0efc034509d8a2a105284dc17d20671a4c190471fa0b21ea438f820d001e001481950598d9a1bdc82c5047a08e08423a6c7d10e991ca63d48728a133015c0d1812ca12b062403a9094a12f077c13347638ea61d8a84ac31d02921d3c3d487068d771aec053509384aa42460ef81f68dbf1b7c0535039814e40e40a44fbd814e10547de86dca0830774820508f8cfa0c02846c057034204aa845c0bf010a01a4844c6c90da9421e0758122a10b10b427484bca10713a46cb501b80b2406a840c427088508d603b8234a0ff413c387507d854e07da83dc77b0ea61b6a36cc7290f521b62048c07b01aa096c0485079850a085280ac4270932405280dc28520353f8e7f1851aa0ef1ff43ccc7f70f313f3e28d8fe30cfd1fae3f687ea8dcb1b94053477f8fee1dfa391c7231f9e0a6283ac1c106a941ce33284ef0d31407e069901e8ff31fec3fc90128dd71bac3fa86c6a0e31fcc391506f83ae159c109506d8fca1c6a835c70f0d931f943645069814e4134094506781b614cc0e650658e4a414c14d46d38fea1b4a815c63f20561ee2048c04d0121412e3fa8724a08f412c38d471783820d5a35dc6dd0fe61b4235cc763014e1aec37346ad8e2e1c7c35686b90d8a1d8482350638dc2029a359c0a70dba1b8435686b30d8a1d74823d04700d541863f2875ca0bf075c107505d86be11bc1ce505b81d6412282cc0670006048a82bc0850532415636990538fea1cb2828c0810175412682480a6a09f1f94379504d8de6412e3f286e0a0931b8c7e581228e631ae43985047800e0e6280fc07b02d6407a377c7f30ddd411601e80c70272410e0339021814e408436250418522016416d82148e0b1f44382503f8eb21c2a817d02f0e2d40f60c38122a0771fcc38b47018fea1c023acc7f30eb140e638087f50dbd40de38581b0a06b03b409546f58dea1f4438e50338246019c818c6ef205f1fcc362502d8fea1baa815c7fb0fb940a635c871ea04f1ff43e4c7f70f9107fe38f80a70d721b920fcc1f9003a07fa812c1d70419408e14c80a70e5640863f986dca03f012c048501d80b20a4480dc1dd0429406602c829103ba085a3a3c6010d491b063608746a02f079c0f48654a02b111435fc7850cfe1afc3f746c38d861fe2809c65d0d311cd63fb87348d871b0c3f3867ea02319a41c98470a01f19cc32b82fb0d0d1a0e32b8682a01b197433f500b8f021112804c6670d311cfe3fd873ea00f1464802c77f0fee1eba801c4270889400608f82d08fc31f8431f47818fda1e027ffc66f0d493ff63be87978ff61e5a7fdc1c10a791af635e874305a13fe62388ff78efa1e263fd87889feb0c4418982c304993fce2a886548e6f1fb439b4ff186aa3fbe15582a30175154601780310aa13fb60f6828f04993fae33684871fd3047c2394fe7851609327f2c5191fc71fac3f687b09fc311f47efc42508853f7600d8031070d3f6e0f081df06293f66188831500fe077c146824c9faf0cac1884fd589c207240e3819706a13f4e1b683d49fa3043401781fa9f9f1fcc39547498fe61d227e6c75f1f971f4437a41e383c2078c32a439f80b60e7a7e4c66f0a093f1e14480ba9ccf39b470e84691ccd1e860cc8506839f1fcc3d041c9839e02b40e446898cae1a227e2c6570cde1a1a7e1c52b08413f0606c834d05693efe20887591f7b1fcc3ba4fbb8512184a1eac08107a914c6298868e8a4b14943474fb981020d9c1ea43a180b60d941d04fb78cc2127c33f4fb5879616ea3ddc7f70f753ece1e584c09f6315cc7d24faf8d2e1f9c7d6c7fb0ff13eae32f848d0cfd3ea607d815c9f4f10cc21a80349f4b0794145821c9f4713a47d0c42d0975352e205840f1a95) (ReplayFast.packedGroup 6 0xc2c29c91a31bf9477e03a807923d224fc8d3896510d647748d989770986476c402807109aa05448f786a30c82477a8f7c6050176478c8f6c4170a7147ae30280baa3d319648ef51e3837e06e405d51dfa3ba46cc4bb91db2393472434744c380ea01e427384fd12ca254421684c2a3bb263c8d9897723b601e4039807723ba259427e892723be135c269864b0d4e1a8c2f091e9131a16ec3e7877323c547a60ce8295236625dc402807100f201cc03b80bb23ae170c6fe80d7234614e28efc92723be24fc8d9897709fa47a48f586a30b82475a8f5c07900e6196c3378951132211fc33f87e90eda0fb41c08980a3d301e403b898d23d217842dd860f0f960a543f586a70cb619bc4a8899108fe19fa8f4c6a30cb619bc4a8899108fe19fc3f487c9238d477e4c791df0cde26448f3c5a31219479603c807323c70fac8f0c40b1219477e8d9897709fa10c426986590d4e1a8c14a860f0b821a3a8eec07500f213042168950a3b701d403c84db09c2474a8ecc07500f2139426f91d392ca469c49f51d1854e0d528e1c2450ba146ce8d987cf0ee646f603c807323a2249a8d9d1bd131a46cc03c80770b7617848e186a4a37b474c8de91d7a3861a3c32388ad23ab091418751d380ea01e4039886b09ca137c49f8965124e469c3ce877123a30fac204890ca39f1dc43ce51cd854e18ba8ded1bd2397263c8e4c5dd115946f68de91c0a38f46fc4c051c580f201cc8dd51c1a38226028e1c32b11d947068df898d0bb622b28dfc07900ee46a28dec07900e61f3c3b98927237710341f551b983520d528dbc69f062146ce47689510cde2644242865b0c9a01d48d98965236b42148d8879aa3673f5c0ab886aa3631fac33f51af86561a928d6c417017546ae03c80770bb226044c691a98a8616f28d3c427098146963b090612052418c005820ea34701ec06980baa25f06bc8978084a343013c049519f80a207ea8cec23123370d7c1da91998732465e870806aa32b06648c9c0db0175464623787ed1f9a04a28c7c2730639463601f80c904620efc035518b8a8e173a8c4c273230f1b948c2c74f0639460e271817aa30300fc1d5839922ff4384034517d899a3ea28bdc5470c2145e6042912f036145de0c682cf024544860628045224141960ea9064a2eb06541a581cc85c704bc171839ea2e714b434750f78a9e43da2b4c5690ade19528b8c04b012545be32c868ea2db01ec0bc516b89ca1a3a171c2d905c60dc61b8836f0ca940e603b8279207140be817820ea10f0b3c84386f5041945a612f8094a2cf1ef48b2c79b0975458e27481b0a2a303548a8516183a642948afd02f041945761fa8764a2b70d941cf51598a5607328abc03907760f8c8aac06922a74224043515184b6453e0268094a29b068c099514b8bb245262fe85d2a15f015c85751478c521a3a8a2c27b20c5450e0c48148a2830d1489fc2bd062944f619480baa2770a1c0d286f2a2730694391513786b60e5a89ac055070d44ce096913180620e7a897c6d30e1944b617582e70ca944ae138855f0c3617ca894c5470af9449e2ec85d4a24b41ac0d851138d42444a891c6ff029944861f18086a23f00cc0fd511d8dea084a88dc033071144663b286e70d8a1d8c867806aa22f195c347511588de04a281bc765206d444e14a8612a2231104083510f8d421432886c2610d1d07f60f181fca2170d6c1cc510986920bf2832c26f20ca08ea883c7750821441635082950689440e3c7863ea2031bbc81e50c986ca0e22861c0d7012908de03b81d5046d42f606d81c6a17705bc347436986d60da432a50b3809a098404a50b183161d92855c067206240f2854c7b50a31087e138821f2139428608884e502ed4276061804320ad422e06d841aa0a704e481e42f7809605ac82942ef85de193417b46e180b21b8211bc26f046d415e0399056a0bb01e4855504584e242ea35cc3f90d713f560c090449fa3032c86447fb87ea42723fbc27305391fd603c90b08fe709f486147ed87f641723f2c07321151f8e2728fd48fc301447e847dd80b61bca3ecc18121651f560c090a08fa70fcc85e408980e602223e8c05103ed052603a8148829b01d40a6408580e602121e7c079079d052e03a814a879b01e41e6408780e6021a11dc07704750f4603c83d0847301dc11c47bd8fda1f823c6c7ed0f191d0e3f687428f6f1fb43de476d8fee1db2358c7e50d611bb63f286ec8ecb1fcc85446ab8fe61aaa3aac7f30ec91cf63aa873c8dfb1d5437e47b58f6e1ed23cfc7b70f3d1e3e3db878e8f0b1edc3c247738f6e1dca3e6c7d90f991dc63ec87708f7f1f643df46b78ff61ada3e3c7fb0f8d1d4e3a987d48f571d4c3d5477b8ea61dea3d4c7a90fa51f163d487c48f4f1f443d347958fa21e52388c7d10e211abe3fa86ae8eaf1fd43ab47158fea1c5231fc7e30c7d1ade3ee863e802b1adc00a46b58d6a0052358c6b100291abe35780148d571aac00a503d81d640f287cc17f21f141e602c90789fdb01fc7f64fe780fe3f9a7e1c0db1f85026603d8098812b01ec04a4fb180b23ec210ac05904290f5e04083d6843b016410e421980b2086210bc059042d086e02c821a849b01fc126445d8cb21172098c057026104ce02b8132812f01ec04b412f80ae04ba096c0570259118e32c846288bf196422f445b8cb2)) (q (ReplayFast.packedGroup 6 0x5d40258094a54f13ac25d52a59e6a0eac79b52a39e563ce42d98f40a543264c2c78898a05f40bc035529f8efa37a63c484728e8f19d43a34de5a53e37a41ee8de4a53f0f7c1f08eb0a53b19c4342529b823e3a9a94cc02b04294a5e31482b0a29317648a4529587024a4e31f878508854a460888178a51f1e1431f528d8baa175c2ec8612a507136c941528b80f6006403f802b24d94a2603d807f24d2098a943c07b00fe0a9c93552858d1a099a940c07b00fa4a02941c08100fa13f426b528189c607040bb527f879612ea93ec493200549ee040807d09ba49ca800c66d200149e62128481088949de1e585bca4eb1cf43c350a180f600a400c807d214205ca939c43109b149c63468176a4df00e4033526d83f609a2935c5dd04cd466e1fc919aa4d3006401581faa293020403f91488fe319843f846bd8d7a1ffa3f8c2d10cfe1b043f8526789d612f2932c7bd0ffd498e14b8620a4c30a2c0f28216a4bf427c92ed0310245496e142924ea4b3013c04a525796ee2d741be8b4a83db07ac0f68654a4ab19540f68314a4a713a43cc87af0a35494603b826f0dc9493e0ee8216a49b0fe41af839d21b20f42925c5290a15492606e841ea48f03641a682aca48b0ff41af85670739490e075904ca48301e41fd8764a47f09f40c89062a47b012c91dc0d504a2025291cc0d9246f065c05d523581b248ce0cc80ba8ff31fe43f35231884e12f2917c5430aad48b690a80bb00fa0c528bfd17f072d48ae6ef813d1b8941de83b84bca4530f542eb522785fa1a1a912c0db01a637728cbc3f30762465c1cd522380720f7c0435221896e0f3290fc0510221487638286d7010d05260c380eb0291486e8568412a433422404252178a56106a888c0472221485603f828d0175484e7dc8ddaa4230a4410a46eb877a11043758068a41f038c0758dc68dd71bac083520d812a177420f520b80aa07ea8f4c055006947962a486790ca9478605786a10c211c9613782990e4a08d28edc26f03aa08ea82ad055053546ae0cd80f3026526563cf88030f3a1f342f285b70c6b18d434a4991861245024c7c25f01aa025215bc68d02ea14a426a42af856e02bc157498d86a605b43474977864a259615e830e927f24fc1ab49519f5a1a5249fd13b0a7923b6212847b088920ce2128832919b11ec2779073115b146c435c7b5100520ce23d9073088a1e043ff44c389c2116a087c1150036043a1c7c38f10d50fa62f28696871f0e3c456896507d22644261899500ea01e423c88ed127e25dc27591f70f361e7c3cc878d10061ebc28d81a912a220cc21690731fd60c6446682fb06a524fe1f48991115a259423c84a9106624fc08291f4915b0fa44c884df0cae22b43474927851a0d12456d1ab131e130c4ca807900ee22b42ed898d124e481c3e7877323c94726218845aa357137c8d551bd89521db28d5c3e91322195c8e449818bb21a3a486c0d7083d11661b683a4871f2434261899500ea01e4039845912ee0e3c8de893f09ba249c8d58964871f0e3c1f48991130224fc22d8db98c961a0a4c0c45912ee22b41c7890d07d2264432b848f0d1e177449384191302263c1be840b1f2511664568981121a36e41f489910cae01e4039868f0bba176c493898f131a0df422c4db989c246f449f44598816476a1c7cdb9124e0e3c22c837907d2264432b807900e60fb43b587c7130246fc4c688ad23bb176c34751d380a60e221c7c92706f2243403c807323a624fa1c2c385003e0e3a8edc3e7240246fa8ecc055071d36e64868db9127e01e4039892706f6474e1f6876f0f023f844a851bda3d246f48ec886aa37b01e4039879d0ee2249c204837b07cd36e6261899500ea01e4039876d12ca36e4270892712ee46ae20491f70f3a1dc41f54db988ba192c1f48683132136de3b883ec900b13ac28d476d89ba10c422e43e987d21fa46dc43e98f920fa48d5879900ea01e43b6897723b61a3c32c880523a51db63b691bc87d31e643b683e923b646f44bb43e99302263c3b68db700f201cc49383e9127e0e041f643e98f321db403c807323ba11841bc91e107d148162188460a3f3055c0bc51e78eda1eba8e5d201240d36e626189950cba243433f848912a136de4358db91b6e25948fc897701fe138c3478659127e47d424a890c9b6f36dc6dcd1e7239536de8fc897709b61a3c402c80500e201d403988ed10d622b490281571b7236dc1948327011a02ea904c2450629481e2f285baa40b0c6426d81570622480e323868ea3f707041a951f9a3f201e403991fb0fd21db41f58926a3f7130c4ca91fb127e124480652018f8e1daa8ffc77f09de47f28fdd1f9098626548fd843123ba25944a8879909d612148fec7af0a3147ee43591f90986265432e84e51066127c33f87ef0f6a146427384eb238225928fcc90d0812249a8fbc4eb097d477603a8079084610c48ee51f580ea01e48d391f3884e402e805879aa3e31d5c3bb51d78fd219fa8e3c4df2383055c26a51b38862134a261c4c30f3a1f348d991c123ae471c4c651c189861e743e691c0a36746cc8f4c97709c621aa86ac2a121a9477e320868e898701d403c91df0846130c8eec4c112c9130e8ee91b312ee130c8ef864b0d4617f48ed880500e201e40398077086e47a41eb84d6a3d3192c35186050d4e13440ce80bb082e) (ReplayFast.packedGroup 6 0x1d763ae8001001a45fa9cbc01b00620e229cac2d704314e4e1a681caa723077410c538f8ca215f29c6c1390afd4e2e06486ac8a3f06a428f5389a06201a29c3c34d05594e1606b80969cff0a3c2e5860e8d5b39fc3565383834a1a8428452cd83ae4b329c0c05102254dfe1c0922ea6fb138422e53778b324dda2f1cd271a5a178c6994d278bce1794693537b862a093c7ec4f97876a3e5a9bcd3771a4616945a853778b4e168c5d5537587020dfc5a4521980724862848c24f21214dce21884d4a6e319541b4854b8a9600d29b7c35d07ba0f329b6c5cb07ad3f9e0f28fe6a43302fc90c80669e1f057c7d448e791ce0894787536b899e14229b4ca6503e22a2a156c0d9038a073415682b526cf138c9a0536583ba08728f8c24504c939f61428216876f0edc1f18045018a0fcc1ad8e7d25d21d6c83087570ef20e0c24984109cfb0edc1f18045018a1204243838323e210424a5c481090e12346b54939929624e424289309297124423f894a904f39f441352e78ace4b9a9b1c6c30d294d86293935f896a141a9aec17b02b94d6e267815ca6b30604066904ca25f03048975357816e02ac1585355903220da44ac22511294d4e16788c0a6a3063c9a7c46f02494d360ae8310a69714cc20d4f45877e3d12787c2211e1d4cbe0608086918f0efc46352f9859e1f52463c3b52642016c4638f4587863e2a463d2f900b64c841da932f00b23d1402b8ead0a663bbc09c88c6a693058404953478cbe19fa997c3b5265d4d16064822504e21d9482686c50006019a7c6c3bf078a3e329a1c1d7214d4cbe02d83c5077e4cba82fc27720bd45861109160a6831774347533f8c0e1a9299ec15725d94bfe33b92fe9f2f0f0c1e28f96a677149c20d5339899e3ee20ecc1db03b21ada99bc7670e3115fe13e90c48af715fc324857aa66b3a8409c8ee4a6670eac7b953319e6a08947aa532fa6423e32996c6ef02454cae32e8694a6530d240e653078cea4c1a993c02711ad4c961af83cca487061c921532389ba1a3a990c027002e0e228ccc1350a35235e2ec83d690570af417a4819903220ac46b4e7f802600148cc482b878620aa40cce7f102639fc4138819105525d615383569033102440c488392ea220a98fc3b107763dc273fce7f262719cc17d86849cff20ac1e188bb00ae4c7c02c8017004a21f4989822f03f639fa98fc11f11fd4c760828448a6374294362820b0ec939c602c8057027a050c738531988d239fa8c0c35b2301239e781822b1e5d2236851829a9057223441588e70d053c1674481391db53b7e11281411c613ae674a81391dbd3a5e02c8057027a05047094e7d891e204a4bac93d041222fa473c0b51d712236782882b00b2015c4468ec31e9e239c17d822910e9239e415888d00ae3b0c05a80ab039a3bf409c8059118e3d3a446d319111a015c02c8e97016a02ac0e68e7d0286231e114880a911b016402b93191d2e20ac98b8f0505f643fc4738487118e25d4104888c91cf202c473880ea6334c5c09e88270906204a98bc821110e019447f517b8afa45ec2bf4f0590563c1402b805b00b23e147bd8ea71e7e11a434386710ce64c164a788c10412221a782c0b50d0e3ae6337850a90574c1475c882a9c4f389c09c813f1c2d389e71381371ce93bde10986f502513b86011801702213ae605a850a905702d405580571dee20ac0e682fb25f23afc7828874905720ac02c80571dc23ae474b4ee180b63b8298ac1391dd53bde97c8f829dc304e47708ef7076a21f275cc05b00ae3ae41da9313845221f2988cea7026e39624a8c9510f5920ae9828479104e20f4415930f101e2044342864d10424c4c18c9310a627209c05a80ab06220d4c0a381a9038e147c0ab87af10461e648425311a1524022987c6730d094c36854869890574c1441e88270d02202c23c881105f6203c333882b0d2a42a685488029057016c02c85e10afe20c42c4882aa617177431652fd86324bf2984c4df02ae05d297ad2f51fd5386609c813f1c314c1e02d80590c0215fa982d2fb00b6015c43c82fb260a21f497c88751d693c1600b80251e094c1600b802525f23c160fd8f0491cf0824418487990f2235c2d088e69dc301641148ee0a6070cac1aa52bda57a201a980c4df0d1d4bfe02c805706764bf615e82f89e0b016411782291e094bee337868490eb202c443811f10e94be6055841a9e1b08941108f0ca5ef005c01281faa5eb1e243d64eb5876a3ad27fbc42511da3fdc7f548ed820a23b2979c4c907a94346365875f07624342978c5cb0b9a15da8c7c183231d4bbe13890a68d5b1ab410752ed857a0c42975c19b02594ba61ad83a9072d4b9e13f820ea5cb139422d52e3882242de85b8778a5c302bc3508614a5bf19dc35252dda02e085296dc4b7029940ce0c8828120654b660c380eb02514b5e0c786e4a5ab0d2418752d386ea1952968c0ab01520d9c0298034a59f133c7e952cd84ee084a965c18d02514b262e392c786ea0f5a962d1e325614b0e3e6879ca58304b417c52bf936a041456d52bd820a216295dc66f0d054ae630092b78cea1a8a95ac6730d054ace1bf84490f061e1c3df873d0aae18ec16552b189c614e2957c67706621a9a955c197242918de27592ab0c7218dc956c5b7204e1a52955c4eb132a4a9a21fc639087e155a954c68d02ee))) (q (q (ReplayFast.packedGroup 6 0x16445d253b981023e9c22d845d06ce042401a53b78936127c50753b589de35ca9d9c01f06ce4eca8d8c65d23614ece23093b181de04329d7c8c71239245e4638916921f231c48751fd8f3247f29d6c2bb059540560829014a75700c49d4c01f02214e9e06d8176a74b498c275879f10061a522dfc5450cc616fa3e0c7850f814e8633a8580a72b066c079815ca1f70cac87d5393828e4dbe19292eca6d70c640a38310a3e747cc931535b8cc6179c34a532fa62608542bd52eb81ba0ad2971c6710aed34a62f285ef1a5141be249906ea4c7109c953524b888611c41d38518a41b109c90691a6a473167c534520d9ffa110a903cd9d09d6363a8f8c01f03f54716152826aa32302e40e645bfa32216fa3fcc7f90cfd16fe2a285ef0b7d47062be86e29a4f349c697519d89aa191434746c38d8641ca8cbd2070bca20063e688010d2d46463de87caa2f3064c05d5175a3be1a9a8b4c37f245d455e3bf87c9088618e42de5105918e23ea87dc6a90d4e19d473f50d186020d4a848c66f0d4d421e247849108f63402837c48f08f6282a82bc193039540e6147861090a3231c428501f81964b8a7f6c3f923393e3602a83889e1f03048bc499d831240e24cbc0c320ad262e06590d0930b031c87d49838196465a4bcc18f232125ce13c832292d309f484346b981961ae24b0c0d9272525662ed91f092ab03648ba4941876a3e3231bc5e50c6d24ee0c592da92570a1c91c491f8332492a48cc0410109244e0629156922309e411a47fb819e1fea3fbc0cd0fed1fd61fc87f4921309ec83747e580721f92416c4df1059241e26e896091fb079c9ca48d980aa424245bc3f126dd22c60cf936a915f067c9ad48ab80824cba454c1950259229e07992ea914b069488248a381ae45a2044c0bf011122860cf917c913b17247f6488f8b8a096425fc5bb108602521bcc379097e17642ed88b091170f641eb843106ce1182440c3d910cf0f5c1b991c09087007c1eb48358ace1ab2416c15709ad1ece346876f82ae135432983148b7702bc126803307ad12fe1bc84be89830a3c05d44bf897e220403c8073098222ac8df87cf0ee60fb41be88a08983220403c80730bba26148df87cf0ee60fb41be8912897f265c2ee88ae86f32204346807500f201dc260876f09ce20b41bc8867097e25a441a876b0ee23eb43d98843115e055c44585bb081a14740d4817704b20234047920d1d95222e273868d09fa07044ce895502ee199412f8699063241d2436c40d0a3120d62608079105a220434680731069219e26088810d1a01e4039879d0ee220d68e283eb0b76101441a886d0a790de61bc876e901b0c2c1aa43798bb620b427384c10d1a01d403c884306f21dac3b88fad0f2e1ecc25f88a702ae2034452843109b217144bb8313113a0c641959009116d203626088d9110222a443385bb081a1464249880c90cf1a340e0853d02ee035c9544379898223642ed888100f201cc1f68379070222921bcc07900e622041f5840507da0de426091c50b76176c346807500ee223c29e84630986066480f84311e1e37cc2e28dec8edf1dbc4164835898222044478835128120b641685db113d20b626088ee8fb701e44aa8fa312d11dbe2608881105a16ec8e2876f0ed61e047d6879711fa1f6c43388a3120e0cac44586a691471a340ab84d509ae194c7eb8311062a0c642e2895520e62672433c68d00ea01e42ed886712820e048d3896902ae13544aa842308f6110a3edc4c1110247143b888fd0ee61f6c3d9876b0f2e1034346807500f2228c4b089070bb626748fb8968920f01d403c88b723ee229a451c68d0656228c35381a90c9619342908fd708f2057c22e48fd8982210a470c64d061d228e19586a906aa1784931482d89821a34416853710db0704421c86d0bb6210a416c4c11102223c45188a9105920d6488847900f201cc205837b07d61dbc3c08449020a20d2416c47900f201cc484840b06f60fac3b787810892041441648d990ce22aa454c479110201e4039838107da1dbc3db87810892110c164843e914725042ed88a4911f12a444785990b2e2462447c9090b46261a433c5db130516ee4bc85db11511306440868d00ea01e403985bb123e1f3c3b9879f238a0fb41f58379080a223c205886707022364451893b11c2116c21184310982257a470c9070b2e25ea451c68d0a7214d40e088fd1145223e2dd891f0f9a2004273888f11f2179434a866511c1247e03c8077237e481c4c5488f910216ec03c80730f9e1f343b98801238a0fb41f584050816223c2f2891e911f24ac4b9859b111d24ae273868d123e1a5499586670cca2564483900f0a7a0704424488b8cea19bc1c7858b116916ee440807500f201cc03b85bb0b7a1f3c3b9879f238a0fb41f584050816222c433892b27421304216894c90cf219c47489732747070495853a18d1a0e04495886512be24ec4b0c15726e524ae34685390a6a23f446c81c11147165c437488b80ea01e427384bf1146166c44784fd111516ee03a807900ee18e42a28543071e23a433a832b0d4a1a9c2f085bb0f9e1dcc3cf91c50982228e4518972924b077410a4907920e23f62548909070223f2440c8811249228e27e89609103220445185dd125522062cd8880a73f041493c539d86624b7a9cdc28504354e66017801b03f5) (ReplayFast.packedGroup 6 0x1024a20512f830a44baa20c44307ca50fe3b88782a87b139c9fd46bf8d7e420235ac7050d693f967f2867ea87705d40bc80d3012950e62138fb2871b00741c65267884e499aa1bc2c3061d50c6088942498e741cc8048c72a7d702c49f55087918e204a6b5c07d00425072547d40f061d252e5479087283228c44a58d62951f35ac5479430a86b13bc7fb4d6b9aba35ac2448ce8a86701f401593d0a863346423e8d7a9eb33a9479e8f591dd24be47b6542fa35604cc05c8ff4a85b04b417754038cde4fec28380b1280550ae20493f4a853421427491fca84f4f440ba8179003a06f404a5425a8120c440cb8174a8470c3c1aa94218506507e06a82b0a83b0c44189807f281d506e03e807f0625506624f84850936282aa0bc0a901620734850541582a64f429e9d3df02a64f4aa09d413091a128467b5413941a122451a53d3a7be4f4c0a7812ca82330d48428c26a81f0b0c1628034a2db01f48b644bf9fea0c4c05784bf039a05da9ffc313062201fc32693fea7974f2c9fd540d86121a9aa05c32b06a550260ba817901a60732a03c3cb27e95016141824ca807067c9f554018cde4fea9ffc32b1fea0c4c9fec28f0d494f4e15e833b0cee4f4c17c489d861e227432a53fb86561a9a9fcc36707ad4fde1e58636a7eb13a48fe8fa2a3cf0f948f38518a7e7127c24d8a12a7e306f41aa53ef8c96113434152c1864a0af496053ed873e15f29f5c0b9034a3fd29f4c4f30d294f9e33982bd27cb0c3c1888fe7029e054c96053e389be12fc0bc53e1835205d29efc2bd06760c429eec2bd06760c3a9edc03505864dc29dac79b0f1a3faa87dc78d0f35369e6d385970b46347a6d3cda70b3a34ba421d0fb108531fe32e866118fd009e01383d8a76713ac9da4027804e1374483843109aa4ecc1eb53d983e22c429ebc1f116354f5627984eb1af54f4e7f3830ea7a30c54188828d04994f3e2048518a79b167459a4d7789e635da9e4c651061d4f1e2cf8b02963b167c58e51d389ba10c422d876d06ce474a9b5c2bd066e0c3a969cfad20114a4632c85dd264549b626e8431249701540288460a3af13ac3cd87ff23ee47369b59012a38310b460651758bba4732813c2bd062d15162a290270cc5455e15d929499c310946ba4afb842a160256bc38106fe3382549c1050889198e2f786630d292a3e24a847f19ed2a2615d8a878fbe475a542c59d17e51ece5e98c29023e27a20f6cc3524c630f2013c3d9004e17743d981ed0bba2a1a2ddc46f1bc107b601381ed0d1a2b6c2dd832b0d162a142ee8be925721774544858517c52a262ee8be08b774c9c2ee80810d52238430285bb01752a1633790910d460f5c964837309aa0c2432a4a7f846646a2421c32b11c107b601385dd0f6607b454744d1892e4aca0f6c0270bba1ecc2688843150a2a4c01385dd0d164c9c3468773150207b453f86670576150c56b87b90d6e10945444ad7804e177456b4a85804e17743d98a849087009c2ee87b3151513462ee83c710862bec54684d11525447e15e8977064a19cc17d8fe705e12bf60f88b1c95f7177454248438bba2a2a268c5450f961edc56b41ed8cf202049b7897709a2210c0f691e500692b4627786948f671a3456887b295b7056419f84d51103192c35347bb8f6a1e3c3c28665084a13bc925476f820a26b234bc66f0d45009e013869722ea2a0426f88808d2f2b6c3b78027150e2b6c3b78027151e009c56d876f15f64f0c5428a8b15222a4c88b8a81099225dc3dd8315062629fc3fe86510632199c34b85e10bde4b8c5464afb8ede2a145458a930cba1eec3f4867f08fe2a223ddc7bb15ad1dbe26f876e95eb0dcc9694ae788fe12446bb45458a8a17bc2db4ad195a2210c25f8ae695b7009c56d919d150d2b9e0ab929095b7009c11983c7233a2a3c8ce8a8b23521f2c3db8a8515af4da49bf4ad180620f5a2dfc04d0125009e040919d0b7e2b4488b84c9062a0b0c56b83d7004e007c86a81fb04c92b5e05683d7003e024c9364ad1a33a16fc5688ad5956a2b4e91c8aac95a30a9c132826707ae013488f4acf81ae024a553c4db0d1d1dce21c815b09a916fe120823d154e0a9c8ba85bf222e13249b79157278d16fe2df8ad1233a2b842ce8aba8b7f2b445539175054e090411e8233233a0f1c56a911709924dbc8ab85bf15fa161c56345bfa3521f2c3e787b70ee64f2456c8a9715a60aec2df8425159d2b565688aa722ea0a9c119919d078e2b5c56a838115fe2c0432e8ae70cfe1fa43bf844905922b6a573c47f15cd2b6e33f87e90f761dfc21f844295af46a43e587cf0f6e1dcc9e487eb15ae2b6432e867f093226ba568d19d15ea467456d8aa722ea090411e8233233a0f1c568911709924dbc8ab8afb153a2bcc15d85bf084a2b8a8abd3c323812b465539175046646741e38ad115f22bec32e93cd0cfe1fa48ab837b15854f3624a8ac2a2eb0cac8ba86a709924f2e3268fd6a65f178431651c18ce2470499753c987024dfc1f681ef010609aa8e0d2c9042a47029e3c6e30c594f1619d8ab18cee1a9a553d19d154e08cc8ce83c715622ab455291a90f961edc9bf81f114d111ee6ca847b1afd479615e91e4a7870db41eb53c18ca60c428cec4df02ae4672470c8e10d4d4efe0c9819706254ef6187819d02b924164638904a77719c42c045918b52)) (q (ReplayFast.packedGroup 6 0x31246f4d4a3150931266248de917b9356e24284911ab537a60f6815706220c646f49411890a12446064de98cba1b0c5ed4c739bd21f9a624cbd329462f720f6c1ed096a088c6a6944d18e64f4c4bb936f1fce051c0a792c10cf231442758c490f3e5042624c803189a198c6244c7383da088ca52949709d60c4418c8c730ffe31345e88c270a8610b49f054a5a89a07b411194a5292f051c61384b5085a525aa52cfd718a107b60f68223186a528e0ab83110cb210c4483948d0d3e4952a3bc48528ed455e02a81fc97a707b45e48b1c919b30dc213883395122f4a0f6d49d044630f41119157179251346288c4d0a8620cc32982bd17a2523461a842727c21e6c0f683cb181120ce1118c51106630d421384eb119a051c933879b0f0249f44f353e18576199c3de48cda6de0c445e883190576199c93290089067088c0ab84df06220c646288833184e03fc9f088cc915b055c45693d0a93f2f24329948ca5a713ac969877c97932f2461c949f1792528c9ff814702ae52949e98491185a2f2c33091b5184152965e48c12a9472f245f0549f979252761118c44a93741ec208549997ca2f745de8c3b8a86109c5444c1f8c024ae4316913b0c5530463aa86d097bf051c9184bc997be307c9e98bdf1822521c23f842517922a242a18c3aa90f088c61e4c1198222f7e5ef93d327fe055ca4394990922526c6118543183a109c5e28a898cc22a22a4dc49127fe055c0a3865f236a30c4212865f0a862a245e35499a90e2f7c9e993ff02ae051c1118c27084a525ea4b85431899525ea08943117a1521e5ef93d327fe055c0a38c0d182a150c6078bc3085a4214a18c2c70f35455e1118c1897bf2f7ca438bd9289a1244a189156a90f055c9ef8bd9289a12448abcbdb17ca2ef45eb865f084a150c8ab544d84462fa2a18d3df28e24f12615c66d185540ae815937e9857047c61554158cda0aec31f54038c0a3fbc8b2d3f1017530fe1c0837f19c530aea4384bc93d31f049174223844630e411189e91875309618c93e2980b10b427984bc8f4f029c3d384f689a3041426849e9984a088c4f49403187e30ac60f911f0a8613cc2168c0517920f2c1639164a7c7199421684f320ee1a626a6c02f282934fe69f84f31a99479e283909098e30dfc9494c2582ae27a49ff949693d3088c5ef49e585fa4bea4edc1f1161d22b626f944c858f0aec33687bc844750c48f382c7188e22b428293b3185a447c6388bcf18422f2c4f0842d0576047c7f587910d8207e458982d304463a2a456d431223e31c48f3948d0c96194c218843902ae4f4400e831106320c5426f947f293e04440d4868727c611e441684e711590b1ea18911f23ce5264282949b13d20b1c275911f179e308c5e689e3023e07e458b81f11d150b1e88f89e90a86447c5e789e5004e276c0f882c7161a13ac332842d0fbe26fc581878b1fd5276e27589db18020f2c0fc8f2493b713ac0fc8e8b1e4a0f2c5e0811f13b5279688f8bcf0cae177c8b589e4915b22b434c4bcfa35604bc01782c527a127a66278543293a30a45e989e9085a0aec33691031fd52796275911f13ca07c44df8b0d16063fdc58549e589d6447c4f281f929463a2a4f2cc25179e27947fb8c16a947528c2cd8b0ca947166c4df94a1823e2c0aa4fc31127a20d24017947ea93b13a4614549ba9322fcc2d08b0ea933479ca4bc15709be52343298431292b51349e846358c6a16e2a18d1e728622fac2758bd717b62f941e585451f462f8c3cc90ff0f5e11e428c840917a950c6a188bdca92704dc74e49518cca17944a8851a98e319943338c70a92313ac2778a3290032004a47c5430b7150c68f39430a4ab49549e85431a86252360ab91c727d6142aa18c4312861522e2cc859b160d52261478ffea90f43ec239548595ea0f6a961d2c30b6d4fd602d80baa75300cc21d51e7a3ce4ffc0ab9402a3cf2f845f293a927ea479c5ea527389ca055c93951e797b213945ee8bd702ae10c4483840906fa2f6c26c84e7078e120c8f353f5a7ea2f521f2c3cb07c94fd65eb89d708120f2c24e93f517b54ea621e93a917ba2f945eb944117a929fe1e58381210248343c181470f9a29fc18a54838cde489a9d4c15709be50c4a2691c709b24f4428182c507ae4ea4a0453b5885a13a49da9084a9030dc41d2544d803a00bca264db79b6e1e72a3fc17502ee51f60258110a8f70a4c96e5479884a4a4a94fc425253d47fe8ff8ce7090e2822a34d46919ee1204506483398a220cc6134faf9f5e19faa3bc65f23690fae28a83eaa8eb17842738696a8e70a3ca375471829e141aa37c5070d5151b607b812ea5eb4bd428c546b81b6107a93cd0fb1f45466693c919908e547f68fe84baa05b40b43ad546988fa125c51a51ff890612745134fe1891e47fc7f0546789561a22a13c15709be513c9e8942728cb00740178110a89f137c0ab944ea8c70dec204848f28c3401c840545f8f361e04840545d89de4d6aa2dc4ab257550c60ab84df2861516620684091921515e0278178a8ab10b42748feaa8a73f9ca28c2db061d513e32982c509b20f5c00f944d822250ea493c315124e0c42a18c65308724f4400e9430a8970cec9f354498bca199c34a53ff86564ffaa23c37b1fc149f6082927ca88b075435887270469510e80a89d6a883109c1e5848f06f6) (q (ReplayFast.packedGroup 6 0x197c4eb82b9057a275215cc65f13ae2334a1382b9058e31fc60a8c3115ae1afa4ebc2b9058e165c625444389e6110a466c1ed0382138c5f586470c9a22b65bf868e8573150c0f6865f03820b1c27188ad0572191c32682c5057a1a3c4668b7f17ca2774543865d13ae2a12466c1ed09c622b43238d5a915b197c16388ad119a27544ee8a8518764f1a5ecc543151127566a681ed0382138c4bb832506aa0a8c155824d003a044404a817a919b197c4568543058e301c6078c17119a2f6432e84271512275260bc597182d303e6a681ed038225dc192835505060934a118c0d803a04448c14c0783da197c0e082c70cfa0cac9e990d0980310945c04beb83da4a040e08bd706560c3c1aa82a3049a00947f74bd98b2e30ca32fcbd90cbe0af4163944f29312f7608f8ea48cbf197c1638bd9115a2fac5ee865d28852f0e14383448cbf0b1c32f8a7f0b62526232fccab0b620b1c2a1865f181d29fe33b833b27c9197e32f8a8927a62f0a221c42d1fd10b1e0f684e308860ae4323864d058a0af41638a7f0d1e2fa40e08b7f18322f946268543186a109c5e4929318a2199c5e84bc987022f225f2c1c109c62f160ab947e96ff0cac1aa86250d4929fe221864703da138c6ad47df815e025225ed0e902910b1e0f684e3222e177c15e82c50c8e29fc5bf81c128fe051c18481570fbe0d548a382c72746109c27384bd0f361e04840844507020dfc0828a0696ff0af43268ae785fa1a1253fc1ed09c6445c2ef8be5057a2792517c30928fd27a627e91c693b70414959486793d24202221c86713b628bc4568a7f1b06354c6d98d8f084a0e0427984430efa1e5c25e8147185929fe5738c2d028e2dfc53f8c3496ff35146a0863509e612f43cd8781273e2892573cd9314fe3562517c8671832276e5e2911f185a051c0ab87df058e109c4ed8ad7189e306c840877d0f2e12f427985a11711276e53f8c0b1802109c2798ae6858f28bc60689db09e610b416349db99e616845bf42c7897a0b1c3cd47df981e1f7c5ca85a11a151f7e60e87df084a110c3c187bf13b648ba5e2cc2d028e055c5e28c311956313c659842709e612f43cd878121020e046034a2f945e35c25e2cc2d02ae2f745e28ca714fe32625e2cc2d028e10b461e84f3178a29fc25e879b0f0242041bf8c80978b2f1461293e6978b10b45e24c3d995a29fc6524c2d83da138ca4a4c2b829e4faa614c5a1172d30863b38776983733f46318c21142528be6b08c6f183628ba610c4f31855306e2798c13885a30aa601c66509e610b483b869497cb070419583550c4a3ffa5ebc33f029e0c425e4c37f19c90b1e2a182c717852f1664b8cab18aa329c7d98bc18a8650c2573c4bd0f361e04840837f18b230ac50347df87021f7a487c33d0c0a1a92433c1ed1a9a138c43381c106560d541878283049a007491d811102f5219e4338be517b229fc5eb486797d216c4a258c31178e303c60e8c030a860aec3368425252920b68f1853c8fbf0dfc66e465f884e470231ac427085a358a2dac33d27fa0c3a2d8c1ed097f138c27e88671059088e272845c83db07b461c81ed188212fc32f864d0572194c11181ed23ae4e4c9db8c2d188e308432e93b30cfe10b43f487e70f321f243ef8fad1f4616d42d886348d8746e428d465f8d8612fca51822303da2b9c6168c210cbe30bc274842d1f6e311a361c1ed0d86088c5e4890f188e4ecc616865d0cfe304c610842523612ef68cc8faa8d8707b4111890f1792055c1888319188e19743618c2095cf127c4f0490f95ce12146af44bf83da2f82111d49d03db088c0f691cc8447088c61e81ed844612fc0f693f314be127469841ed83da12fc5de8bc1057a088c4878c7f17ca30c46248c4e921f07b425f8bbd0c9a2f9419593ff0d4a01f40a7890f2806369a5e0c65302ae52349ff8be4977b12fc1118c4c93bb167c58549d5978e2f0c80a89d48f7b3fbc1ab44bfa82207b415e864d0572194c25f91d727262a144ee8543106619742cf8bbd178a10b45e087bd07961e6c7d14bbd951210b45864833985210b44194a87919a306a4ebc427150d12fe25f94110a8607b415e8bdd13ba46d225fc1ed293e194c0ab948d238e137c26c82bd0a0649eca0882b917b62ef44eb8485023e12fc18c87f0a823150c0f682bd0572194c111944d23ae2f446138c350cda13a421687df0f163fac4f35393a7fe51c49fd51d782ae4ffca4641eda3ae07b4a43454b8a92152a8ebc1ed239b167c58845bd82ae0c420f6c1ed0b7a277624f848513b916f60f685bd0fff167c58b45bd8ffe07b42de859f0cba19fc3f591d707962c22624c67f09d631227dbd1b10cfd16f62a187ff03da47342de8c29085a20cc9c994768b7b0cac9e98c2f061e27745e282331f6e1fa43e485bd079630028e6c543236a4f4c5f551b597b610b45448bbca3631fa43f387991f5a473425e51998fd21f9c3f7877f0f121ed48cc4c2f8cbe30bc7eb4de98cb2356e2ef868e98931f9c3f78fad0f6a404c28d831903524342617c14723691fe632e87f897a70c64188814728ed1ffe0f68de9189207b46a687ff17a625dc9b78fe7029e4b0433c8585185d2f4e6188d5b0a86303c5e38c1d084a2a223ffc1ed17a6055c18894111792523418c8423292e308c83991b10ffd525e0ab936f0a862a249e34c4983da) (ReplayFast.packedGroup 6 0x13a433b867509ce016c02c8057084a11ac74888892312220a444c05b00ae016474886771186082444451898c82192c26e917f89a61a3c9938842a28304e428d4c738ff20b3c6399346a27b047c88fc1051c3543ee06381af20d601a24bec90512fa13bc2758946923b231c48e50e9907a13bc41050d1920a231c48b88190cde247647f84ef1239426e33b8300a0ef0b341804ff58452384a7f4c5dd054e18b2685c05b00b2015c33c8d0b0ca20be27eccfb7048a4f227dbc5db2385303e2b98c0e92e706244b94ca78bb2329a4ebc4df13ad246606089189067137c4194faf89ba47227d3c0ed11513e1e140909a9eff060c8c44edf84423b7a7bac3bb007e01a24c5c71d0d96019c002820e8fb304e44c583b11f961f64008800322fd3dbe2fd83d69eb70a9414f80ba9b1f136c6c74f5986560d5415293fe9ea719bc351829521213c6e33a860d0d493c3602983869df70f7477d4eeb8a0214e2769c6a5051e16d418980f902b93ab614492349c5b0cd419980ba9bd30ccc352828920e9369e0e183549b1f13f429c4d759cae04dc7524d7192ee0c9412783549ad702348e24d63815e18426b0c64b0c9a03f26afd1471f2d356e03e807f016202cc8a08d6a9ab31c043634d578ae219526a6c1c12305351621384469a1719e42be4c2da81e1394616803499e702bc8c84ce182f605dc077921e97ff4f545ff8d8899bb065c0b94cad806a054ca0e4caba8be498a653c5fb0ba1325e03e807f062931660408c5898ff0694188483382aa20ca637c50b09ad318e056841a98b30d9c01a4c49989238b409c8e1a98ab17d43a9875098a300243b24c4f81c60492625c2a704d5312609b813f1cf531061b983d493ab194c32889d4987b02b42864c3b8522085a61bc2950c2930ce23792429863137c21c81550d6918d631a8ce11acd05460a884d4985b04240a994249857106c31942bf8cf20afc32a4bcf979e3c347804c27a832504a612c2f5182f03dc32a42bf857e305a611c04f2185306e0578614979f08ac5e74c17858200d260ac6150c6121f6463887c981f0a4c10b4c0b8cba3eba603c65d26c5278e4f1940897ff13bc6ba4bf39d4e3cfc7ad8f6f25f23baa5f5c67305f925f64be896f09d2256a5f2c4e51f4e00d4084845c947b524451e84f314692f4683791fe948b291451dc4e914752f3e7868f2c979b014c0884b7f9a6e10246ab4b1d8ce62a1256bc4e3222d2a1e2ed9116950b0b041784a278332142a4fac23104523cb24f1c19902e927760778176919b13aca3148b3811a05da419c43909a91ffe193913c8fbf053c18947b38bb6198e271868e89430234152826688fb198c250849708fa27da331cca71906122c4fa44a193e2120464242b9886e0f5a15bc2b9056e125c2408d00892b12542508a268b63053c28642b99ac628c42458cf0856f285c23e8a38809307b427182b90cb201240e0868f056e177c46685b1057a25dc9b783251a9a3f9c0a783552582451c32d86792746139c58e867f0fce3eb43ff8663116516c62d888cd0f66197433f87e70f121f7c6188bcd0cba27723efc59d177e2fb44ec8bf314fe2fc23d9cc4f0a8620ca2d8c8cd03da138c32c868f038210c40ab89070fbe275c0ba92a909ce30ac16182c5264e4f0c968810b082e04b49dc85b106321fe460587b317fe0df456b49dd9846110c4f14833906630da15bc049056e447c4f38bfd00ca2c6a15bc04903da138c15c86590d1e177c46681c1056e14f420b92a902ae277215bc8cd03da12a45438653150a07b42548bcf09c619643478907056e275c29384572786309c60489e717fa0df456b811f17a12b5e75883b11d592a1e3ef8a85989a30d46288c2718122f444f38a7f8cda10b41e584f3088643ec25d49e9990a314c08f89f0809301242ce8bd4916716745fb465f8b3a165c5fd4049857207b4271865f0092194c32682c3057a1174085922705fe22cc60493b91efe275c62683cb1869275e0ab84d880932fa40f680490cbe0ae427189d726fa4fbc23149d783da1f7c4ee92b513ad27760f684e30a6e30ac28647df83da10c40ab93d100661f7a4ebc1b902be249a3efc4e30d6b0f5c26c42b782ae0ada2d8c1ed02ae49ec483852903da138c0bb87df1fe9114605780ad0689012615c865903da138c347865f13ba012422886530c9a0b0c22e890f0d4a093431189d7062511460f684e30cb21a3c02492bb28663534188830f14fe50bc7f384510c9611740af82ff0a7a451c7ac4451861e50cc0f684e3121e1a941268623004a20b2024c65903da138c347833b067e520c02486530c9a0b1418389e9150a04cc45283d9150d012619f833d03da138c32c94330092114422e85b102be14f499091ac8b630cfc19e81ed09c64f4492a80250d3e1afc29a4451809207b4271833b067e353409985b10cb2520c347864b0866114454283db114a1ad41858a8785fe3a947c38f7f1ea616cc63e8d83023e297a35ac1ed09c64f4400e943a809307b4271833b067e353409985b128660cf422d84630c9610cc1ed922705fe3a947bf8f7500f20d74024815f0a7a245c8d640499fb24f447698f1b03a2052407580490d692a1629a86230d4527760f684e31bd20ae24ebc15f0a7927561bb940e8d7f105c91645b78a8616da32fc1ed057212a45f442c78b3a167c2cb8b568573))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9e1f9846925d11f2603f828b01751eee1fc835f072d1e261de83e122a91bae289818513091b0e07988ae8d7b00ec375469f831e445233dc5cb2071197606b8093003e0f522f7c13f02723852278c5fd0c5913b62fe85d085a313749b9411982324c5a0ecc1391d1104660ec811925760b42222c0b501564ca2168c90509da0b442788445023e2042278c905088a13b4168811903b2016419590771e7a0b3c7b644ed890a13b2168c119088a0b3402b83011d49046622281d90962421c08f81191032139c3538319120a13a433688c705760b443a0877f11da23ec48193fb120e212a238c0c900d5111622284e7103202d428381d9120a4bfc40788d1090e3eac3f487ef0efe1ed447688bf0cb21374423868e888b076408c93fb03b24bfc45c41d983b2111433e84b088d7151c7db4445a62e241448e8445016a142c08c881908d641dc46880b500b2008c96088f288db199435e907288d7015c235929b11a111ae02c805710551116278890483b302d42858119120a015c23881d9088a11ac23684f1906e43a440c446d890e35d2235c68712ad111602b84451042127c6ba444580ae12146ba90e91f09076623880b50a16241402d805900ae4ebc2f7865d09e240343f38fad088a13bc8398f9d1e9e3b0c733883104fa11b42b080e3031a04dc09181d9223911162f793af09e240343f4877f08e202d4285867b12fa1db44988821020a1114211846a8cf7231c02d805900ae3e747a78ec31cda301c3fc856108020e6c071818d026e1d7c7e5812489e313c42f7c905275e17bc33d84ef090e4d5233dc5ef120a11c44ab881912fa1db44988493104d17be9d78471016a142c02b85ef12ae20644be876d126220840828e1b189202d4055805910420734082834905f639749a98e448bdf241402d805709de20647618e67026e20da238c0b50a16008c00b847112b63b842f7883d021a19ec4d28819120e25f233dc95b016a142c4828057268e1fbc48387b512fa450476145ef920a121c41e45e782ae4f02238c023002e044405a850b023224142f3897d103211c44ab85ef0cf623043e488308cf7016402b92fd0bdf1f243fc44718bce25f405a850b08e202d42858819120a02ac02c80570bde20dc2438f4f1d8604e477e81cd069a22547b345ef80b6015c7538f8508d23dea238c665120a121402c8f4f00ae3b0c02d8f9d08da31cc2f78139018e060441184850cca1fe413e84708bdf241424286651f9d179e05a850b0862008c00b91c7021913b6243883688e719343258157236e471a08cc11910f111c633f87ef0f6a1f9c3c487e90f3210b4a3b8fa30a3211cc03a83f120b510be071842f08e50d8698a8ea682332414868836109da1a7c08c895b12de20f42168fab28ee1f9c0a387891fd64dbc46a411988e21fc434f80b509da142c1b0890521a219f408c84b110a9046633e865b0f763eac3fc8c070fce0a043c485e70cf217bc22181188bdf015c36188c28bcf1fe460382810cfa196c320867b059a04644b188610bce17bc272896b1302259a08ccfab0fce1e24216947708e6046484a47bb8c9a208c5e987f888e31fc405a84ed0a160d84868867d120a015c0118017022212b47368ec3026e20f440e88210f7619e4238485580b601647a78f9d0ac2253c33c88c110621fe23f8c4f121a11a7e48290d10fe21a7a418c05900ae3d3c1678ec28d870c0494d469f816a13b4285864b0d3e1374868867d0046005c8e3810d0962117234fc0b509da142c1b0890521a21a7c36186790f7719f402d805900ae008c00b8111095a3d3c7618f9d1cda04dc2b088308d87192c36191c710b11b0e325846b08e319f433d85590cb619fc21287e90fce1fbc8cc877f1f5a1e243da87bb1fbe404c99584710a32146c1ad818308021b0a34fc65b12b61a7c4a246c3819e06bc81f83988d3f10945de883c89db190432680b509da141c34f8fd7098e1a3a34fc4ed0d3e241432d90d109e219fc3f787b506c2146c0d483550d86176c2ec93568d87241432680b7004a0c3c12682530d85211e44d85dd117a21b446744f18fe22412276c67506c2434432d86410c9a241405a802327960cac47081470d5213b40ae84f1108e139449c8935185e24c2423c0b70d1e170c3078807a68207b2278c4910cfe1fa43f387990f1248c44a38963084a404448144eda7960d8448290d10cb6192c40391c709ba132449c867f0fd21fbc3bf87b50a32216442e80170156024c7ef885507c60f747054361920a43441b084f109d9201e320864b22fd13c627887f1890a1f2624f882089e319dc278885d108e047c40344f18cee139c27887c9118213a446147c989ce196c33f87e909e21f2432087f11042251c80a893106562384272868f0d5208cc2e185e112a63ed449047f189d2047c41144f18c96471a276c4ed120a13bc4be84e70c961fc21b0c4e7120a192c1b0897d09e213bc3f8d1c710e513c61b084ed92fa139c325846ba38e21721b0d0d10cea0d844a78593110d0d8633b86750d22139c48290d10cb6121427884e909da11ac465896305764d1c3f887e70e7e0b4c1b08425231224f21b0c27d0f12231c23a86b706c20e643af874d063d11ae48290d1090a196c235867f0fce1cfc3c4847511120aec16985651511222632d84850cee19fc3f3878908ea0e4c45d446b920a) (ReplayFast.packedGroup 6 0xfcc6ed84591bb14d8e03b8139030209dc11091611faa15fc16683f507ee374c6ea8de11bc622961a388a4a6af04e495a535584de08d29a9c759252a3ec47d28dd90ab20ed41cd4fbd87ea3ef28b5c1a50d42172c8b5850ca687374c8208dcaa6570ec41d98ddd0a4e377a994c18304e61d92993c07704f2418a991c09f01460fcc1f883f507ee37646ed8de11bc6020422c8ead23fe374286dc27104ee374486d8dcea62b1a84293850aa3d30da48f452fd80b236d449080671b9600dc0ee803f006a0da46eb52e99ba60b7c6e252c781e604b2961d225076208ac01e92a8a58308bc01e919aa56b04cc6e245bba27216ea156c19705594ace1a68dd2a553032c03552a181a2187c20a529b851e172c73f83d707b200cc264934104994a6616f8dd2a52b0b6c6e9528d80ee4d0a944c0d104fe0894942c3b1106949ee9fc8dd6a4cb01dc03a92559b9e490e1858dc6a333157c8179198a477016c30d855f044e09c490a8dcf20be1c843a985f30b5e4f0a918cddd0ab209c481786dd07e648b687e8dd8a05f0004005902ea3ff156402d85731b9a09c4113802123fe46546ee83c323ae489e03c83f10db947fe2b98dcd044e09c42ac828f0c06373c03b81d7214e3f0c6ee83f123af43f46ed50c59b8a48ac86251cd9b8a0ba409951c9a4c2373a8e2c4012592378a8e1c56706b610041ce51c184b6308a8dcc08d02f5127e24c849f1ad139d6774813d1ce9383e09e81410286383a0a8c4df02a142de06590b7107946de09c8126a36b303c2b991b180660e9241ec3dd1079466613f916384521b728aac1871f961c14388812522c6053280ac4031fa9402e00883969e8b08a41178f009daf0c540ce830e95bb26dc0828adc91d708bc1148ed690ff19442e4831490f7109c80584ba90d314247a280ba909f148c88b4847898a3ee240cc5d9257645242fe90150d2e18ac2738527103121162ee928a9083193c325884680430084420807b00fa213c0b98844909f2104014801910f52116427928710890086434802090f74284086484180422104434c869122a16a44494869804216942d1887e908302c40548841039a071c943807f192e506c0f6832b0ca2329c8aa4841908221ec010859f11d521060e080211082167c434519187964b0c25d4f458162020403e8c6e9dff0f0c1df8e5e9c8308a41188e4080430084771c02d073d268632686510aed265e03d807f24d5264e77181391d3d262e01c899690e30ed47a2402190e244fc01048f7a2e618ca010c8f700420bf247bc0b10166008403f807d25f60d14342864d062d008601080b1015202cc989898b003201fc015807d28360c543268685068e0d24850928903ee210444cc229046208bc77f4871816602c401080a900fe01f444c899310e223dc94081ed227e0c54943898b231246424c9c07f131216242cd8993194e26828c8d2a113414626326938ea2ff372c2aa8dd6a2d7142c26d84d8a2cb01fc03e833b204d44fe03f807d227d4556059808100fe4a3286fc45707151fb63f690df127545062ee9116901b20341334935848a256413480d501250c361868654836b24d40da51298cae1964257511d899e1e8261cd3d91871446e3ac8792a22b055c9b750fb9eb6459250dc37d1435438687087baa1d3035c20e50d1838214da851c24512ed42563628066a0ff143c20f507781963dd282dc1df104d29160828ae0947b28f45228a4ea07f19e417c50158bb217f43158ec30c59404e0cc81932795404618688a111393fe607788ae9fd719648b5437386e6132c1ed4c2585e20bd40d08c2502593f7e19583509ccf0e447334fcf85ce04ca7dac01d22353eae06b92849f3b0a4416d92dc98ff067c63f4f85819209bc0534f6783ba467a77ec921045624e2770c65926453b0e34b913b1ffd3a9e26d84e302b93a9602690c29d23014c22d4e679fbe10947fc4e5d885a49fa716c5db048a0c4c187865101f222bc2ea4ca78a8e329a70ac0ef01e213526f6c4e508c136be2fd918a98e701fc1479192985f09f41084835880220d2603c0bf00d52f4e71686a6977b12a43414a898c2244a4309458b8b162a245d58bb90b062ec22c5cbbd17a62ea42c58ba4979707c45e54bd38b0a165c5d74bbd8b26167c2d28da295132a246d5858f1b492a262c4859b1b5d26962d08daa93174a6405d4921807a24824c2c23100dd25f601e806892df050c09c8ea483b3050c0ec496b844a262a4b3c21b042e0b8480b4963805e04324adc0eb0249255e270916e92a703ac0a6494f8346251e076812c928b050c0bf90fa927b12d40ae4939a1460a6249ad06b00cd24861158066923b1584356490588d2128a481c03900d123ce056841c91db03dc09948d5a1ae25dc18048d1834604c2467c07700ea37b2392c1d50e49232e0c0907f0245230e03b826f204523060f2828b042922f6a0488b9832a05d244dd1a5073222560068013214d22262778aa8910f1774132487389b613f426a486181da04ba42ec293043521660d0813090ab1dfc9cf484b8192223403548478c0215da41ec3f1082520de32792c709b11a6693286989063137c88b47a389ee053438087a290570c4c1aa81932325209e02a8c58904709c49c54821849208f40f6481d832601f48c94811a02e0862407c03b01ca031c3fcc14d1ab201a23f8c3ff25d1)) (q (ReplayFast.packedGroup 6 0x37840c98dc7017200ac10a8127059a378c81e90250ded00ae6e481970326079c0f28316804b069c063813903d2378c09381dd1b9600f403386c50dde00ac0be819d004a483c09241e98272031c0d3817d0aea07a47e68001000600f48248dcb04ea00ac80a8dd09f9b04e40d381e9018e05f47e68067001249727e6c061034e05f406381e92156410c6e38281033a37520d3c1a71b8a02e46e98fc105be24920d3c0b9034e0b347e68061027201946f18dc91f82064c0cc81dd249e483c6f08c0f0ab2376434f846f07fe1be43b1839a834f02e40d382149f9b05f405680b91b6a466411782311bc2372c6e98dd1124a493c16f82db05ae0b341708dc5005637240c9834d248e371c90782b5049e40f465386f10e0224ec0a68ddb096a5212093c0b9042e303c6ec8215059a15640be83b5233237841ff92991b8a11bc1b98fcd024d46660d181a5033237140158dc89f8308bc6e54f879bbe48ac0a181951b913bf6270846092e73764031c559074501866e985750172018c6e680611b8a1d3616f93728aeb10041fe91d71bb1018e2af822904fe05f40318dc5032a37240639199076a0efc6ec81f5a2b6375a031c27f027237240cc81971bc2375416782110e3a1d347c34061827237240cb8dd5033237843498dd3022e48ac2f081f500c61aa40308b5a86e711bc1cd41f5832e375414081991bc21a4c20181931b8e01d40be80b9014e1b9c3a6875303ea17dc2ac821b24c20b344b98dce83eb02b405c86171f82374430e90f11bb907a616680b9042a23040ee8dcf1b9601dc13d81f5005500360068dcf073a1564930402b818e37540be80b9016a02c46da802b1bc63bf41b9822f1b96374c0ee892524b615d417082d7059a15642b58dd90caa0ed40f48de1033e371c907905324be1be47e58dd70ec61b2c8f480690872001c1cc83f924250dce77e802b1bc6031c6ea817d017236d48db82cd2036372c01e885d042a230403385590ae215cc0e88dcf0d8a1b2480b8dd904f24c9c838919b07fe376c6f083730b5e08ea8dbc02b1bc6031c0be92291b9600f485580671b8e1b140cf86ef1bc246dc23791b51bb148a60158de3018e37542ba8dd9076a07a40378de10d8a067c377912ba0a6371a77ec0c71baa05f405c8dd1046215b4166905918a31d3c8c7456d9baa09cc06389251dfa372a015c0c71baa05f405c912b0056371c0cf8de10d2615b46e8861b04621acc3fb82cd0e5e249436489211b9515b6063802b1b8e067c6f08403225637540be80b9016a02c46da9229045e372c6e981dd124a07a492d82cd05c20b5c6ec856d0caa03ec8f48dd7213e497c62886c4a45337842019229059a406c6e58fd59faa4f1e46080771b9d48a66ea8de1018e05f482c90258e9e3e1a359c0c7046240941904575817215cc92741e9818e05f405680b9076a11bc1ff875d0fb20a0413982791bba378c6e88dcf0c4e093c158402ba25605f403a802b1bb2157420083b50d6648a40d3c22f03ba372a015c1a9022e051c0d38075225617846da93c7006607a40ee81e51b960e9411785751faa405c1fe802b1bb54f1e895922927730ff48eb523b8c360a72914c0eb00ea05f405c86e0a25702b405c80b5013a09ec14082751b9e37546e881e5255606840ce8dc91b8a371c09c90151b9600f411790ab218f0b3410a50158672406a391c05b004202ec90a826d05220a1c6e78dcd1ba2075c391820f0e421d4c89585b32476376a2ddc0cb217107d60cb81a51b9240546f0402b899648a41b9402583ca373c0ee8dcb00560094863857303ea16ec6ec50c783ca373c0ee8dcb006600ac01283a51bb211bc2348de11bbe44e435081a5218e247c98a80dea76f15cc1d253af84f6378c1378dd103ea431a960d2c10ab22172960c09d275e374480d92c11b954ebe137938aa71f09cc9c7539384de4e3e6e880dd21954e2e4608dcea6e70854017812ea15f0364857536386ba0f3a96cc3bf24a30e941b28dd68e4700842af87231bc504ee2ac92d91bba0a2c6e78077050a37441498de304da02bc92887650f521c2c09d85f70c2e107209dc0b90d221a4c6f0850b0a1e14ac2938dc91bbe04ec0d952d98516373c03b82851ba20a4c6f1826d017203441fb861d0dce1b7c3a987010be617dc2d986910d26376c6f0850d096a133c6e3920f029946c60c682cf1dee418c834906d001e084a77bc00900163bda8bfc26d050a0a1c6e68dd503ae0b3c4c1c2130dea4b6238ad35703650ba60c081831b8a0ba46ea41f583aa07bc2b98dd90ab202f401e83b5045e01ac8cd86c50d8e376c83889830e2a37448ed81f50b5e4fe48bf498381ba37744c183f307ee37642b98de2930703646e480dd1bba02f4056803d0ab201dc6da91b11bb20ec44c192a90d961c449b180a104f209ec6ea8de30ad615c49b98dc5027211bc6f086a10a16143c0d9537385d204cc60bc0f5182d4d8e7ea87651b8a05fc0c18dc71baa0ba48d551b181ba377401e83c3255215640f786c50d9a40ec3e291b11b9a15cc6f1822f078618642d5915b22fd46c60ea82770442083a863c0dd1bba4dcc05e80dd1bba03646e493631b9a02bc8638dd92362085a863c0d91b9204e40c0807701ba377405e80ad07621f64237897d1bc21b1436786c90eca1dec993827b1baa378c88986a10c2e431c285537387e2) (ReplayFast.packedGroup 6 0x3cc6e3807501f600c4012839f1bb2159c82382cd02611c8e39680af01e6371c07d80230052026c051818b02fe06246f08dc91baa44e449582911bc637446e682250e46376441a92892656106c6ee4723804a1c8a396c031207a1cb46f191990052008c01280bb017a42946ea8d571b9a03cc6e380fb0ace100443f8dc902fe45aa43fc0bd250a4892396c0f301ee03d46da91c90e5a21fc32a493b8e32412c11d472d9ede46dc3098617004a03cc07a90a51baa47248eb8ddb233200a401180bb017a371c07d80e105d60c541a28fef1ba20a743968701127644aa8dbcdb501e603d407b91c923ae376c2ac8569236e37628ebc5cb062947267b790a51baa03dc07a80311b6a30dc2ac85691bb246dc1eb8ddaa36f46640148023004a02ec05e90a51baa355c6e680f31b8e03ec1fc916b02fe372491283b10d5945ae03a9047059a21627b7c0290046009405d80bd214a37540798dc700ea03dc07a80fb01c200c46da869d0d4219546f0818b1ede376c1fd916aa333355c8bbc2291b9945ae05387051275458e0118029004a455605e80baa14b03cc18c901581ea0c426acc4012079355e94c8d5687a3009409840fb84da00bc1e880fb042925e66ee922501ba37246e88139076a261207dd0a51bc635646ec80fb07a202940708029004a36d416682c122aa1564303861501ee10e46e2850d1bc21a7c4bc86f91bb61d8c2e583731b9e0ebc80a8ddca2ab0f44136910f805e085a852c3d104da00bc10a8281214a37526acc3d11ab200ac1e8803105024edc6f150a5a52a0f426acc3d104da355e017821481f70f44136802f01f608523f6c93b1bb503ee1e880fb1bc60a0401540fb805209b401183d10062006c0178db5281e03ec10b86158ad6355a07dc0310052008c00d940f07a209b4070802f004a03dc21c80fb1b8a0f6c6e38ddb0c2a15642b98dd906221fb48878de08c2b08749ef861487a3027413680e10062006c0118029005e00946e6827f04fa09c413b8de31baa37446e7892b01763724a07830b1b8e0f44126937b21aa372c8f086110c1e00f41108de10d3a455407b84391b8a0f6c09c8ddb214a356449d51558ab202746da86550ad237648cd92c91bb50f466e682771b9e09f46ea830b04fe378c01283d12257378486dc6a122d610e428643d19b9a09dc6e7827f1bc6172c6ed85af04fa37541858dc7014a038401884b712761c243b483d106be40f61cf8dd8a04b009486d5015a72609dc6e64fbd8d4619242e74f878d2e0c0a7b7c5c707ad260e012812c92d304b46e2489b830a3ef23f9c27f08de159c4c146dd87ee10041fe8ddd1bb2376c04087dc8d671a446e48181059a02a46e880250272037c6e982db1baa4e3c3594471831a1b2406593271b9e1b143ac800900221d9413e8dcd24c215642b987d31bb1082e0c680cb02720b8c23886c50d921d643778123001200441058de3236a37641f987d3264e15648e4447181960f0c03442e3831a032c0008007000600f40918dcb0df2413c92d87630ab21f4c6ec85731bc6082e1fb828120c507a61128470834f031c0a18068824f1c8481d87630d8a0e64003806c80c340a49664025804a01846ee81a71bb20eec0fa402580c2377401283f11bb6069c916402583d237240308ddd019600946e6812700ea00040048dc7033606746e28dd502724e248bb412783d237240308ddd0196049c0128dcd02fa08a481286dd1bc209f46ea81a1033a44ac6e28dc7241e01bc8aa86ca840f1dec20841e980c237740658127004a37340be8193032e371c6ea807504fa458a093c559034e37640128dcd02fa049c1d2845906ca376c6eb8079007e08a485c4127804a373413e820b040e3754895903d024d069e0128dcd034e37140d08dd504fa01846ee81951b92033c1d883f303d208a435641e9804a15846e641a780c237741f980251b9a05f40d38dc9019e07a42378de1034a067c6ea8dc7241e09f41678075027241220f4c0611bba069c6e483f3019e1f620d3c0611bba0fcc0128dcd032606640cb8dc71bc23754065846f0fe501860128dcd04520b8c0638dc9032a064c0cb8dc51b8e37541678061034e25a437b8fcb000a40a436581e90ab230ba030c2e3018e37240648dd1015a01847c38de30a66189c21042e39ede00946e6822902fa0b8c6ec8561076a226c13e8dd52256405481ed03100dd0b8e0128dcd04523dbc0be8db521fa376c03c903d225637548cc8dc5073e00c41718dd2a33309f41678063208d44ae0cb81a11b9204e46e2503da1fa376c0128dcd045240946f08f6f207a427c0fa503d80f200946e6817d0d8a1b2437f923f1baa06840ce8dc51b8e483c96d4f6f804a373411480ad013e15d46f190251bc20ffc1fd8dd91bb60db422c8f6f083940960128dcd02fa068c0d281991b8a37549c68dc8a02b05f40d0819d034a3714907934f1bc13f3613a923a8e9b032449041e980da0efc1da8dd703cf0e846ec41a7832a064c6e2903d1b8d049e0cb81a1033a37248958dc4804b009405c874d1ba500ae94a8dd4804b00ac6f18dc500c200940d3402b9b8a02e40158215024e303c1668dd9027237240c98199032e483c6f08dd503ce1a7a015c02b004a37120f3c6f10df2412c3b181e703a207944888dce83cf085c60785591bb20ffc1da8372834f37240cb8dd50332))) (q (q (ReplayFast.packedGroup 6 0x6341458dcf00ee03ec070802f0e0d00ae2fb84fb2262376418b8dc501c200bc1d8910f0ab20e6c3af8fcb042a0b34965802a8bef13ec0068de1057e371c8988dd9062e371407d802f08d2377c370811d02723724294911d1bb617dc35c46e1862e37148b180fb01c200bc38086e1031a3754017872c8e331a8448f4701801a378415f8dc7006201e437acddb0bf3133c1ea44fb801a37848b182bf1b8e44c46ec83171b8a03ec0708023005200bc0128ddd232a37240c0813909f611a46ef85270a0e133c6ed80790dc113ee0068de1057e371c8988dd9062e371407d80e1209a1d7403c83ab1bb64ce46eb400d805e13ec6e6800d0522431c27d8dcd001a0a4418b8dc5031e44c46ec846f057e371c07d80e122c641a403b90a48bef156410b400d9baa44c46ec80e1062e37142fb869f0df21d8c82784fb1b9a063c23780fb0bf241a4993800c8bf303246e8828522c517de27d8dcd1aae374406482cd062e37140c7802f043204ec10a44fb862e371427d82cf0dea375227dc4fb1ba244c46ec85f71bc6159c2fc83171b8a063c23780fb01c2458c77b90688deb13ec6e891311bb217dc6f185670bf2139c01282cd1ba60d1c7c383448bf344c46ec83171b8a038414182871b9e375416786f50d3d17de27d8dd1062e37140c791311bb211bc15f8dc701f60384012828922c60e7483485f7059e37246ea834b01b2054c0e2439d857e371c018839c8bef13ec6e8828922c60c5c6e2818f2262376423780fb01c204e4826456b8ace089419144fb81920c5c6e2818f2262376423780fb044a0f462b08322873b01dc03c8dcf1bb6172c0ad83da8647469444a839c857f44c46ec83171b8a03ec03a8187057e37342b58dd109f603242ac83231bc211bc1ff86e70ec60e740098225214d0c8e2b584fb057e0c5c0a38d612262376419183f91bb647142be43238bee378c1e88dd50d4200a42b58dd10646008c01280c901760c5c6e2818700ea03ec07086df0e02053425a8c3c87a315ac6e882bf1b9a0c5c6e282cf07a115ae2fb8de3057e373418b8dc5030e01d48988dd901f603840118029004a0a248b180bb01b203746e48ddd02720fcc6e98c332092378416682cf114a375227dc1470062006c01180290bf244c46ec83171b8a00940a385f71bc63744191856b057e37341678dd50f5237842378029004602ec064818701f601d438c86e70f561b7c38080e100621fb434884fb096a12dc6ed85cb07b51fb660d85cb0fd91ea60148023017600c400d92e1281e436c18a4719862e371415f8dcd0ad60b3c6ea8dd1064617dc6f1814722623764018801b004600a401283ff07f202ec6f08ddb25c2172c2fcd40f062915ae6e88323057e37348988dd9062e37140118029004a15ac1f980bb244a1f546e4456b9ba20f446ea80c90bee378c18b8dc5030e01d48988dd901f603840118029004a41a423784691bc2377c89c911325c24c5487a43d18646032415f8dcd0ad644c46ec83171b8a008c014802507e602ec91292f91b910c8e06485f71bc60afc6e683171b8a061c8988dd901c200c40128295051e37546e783d1064605341ff83f9096a37846ed83db0c1614322fbc2bf1b9a0c5c6e281872262376407d8567080217dc2fc8dd10192450c16791991ba917e62fb91311bb20afc6e68567062e37140c380e1004a0a0c1438dcf1baa075c8bf82cf0fe611a448491431bc2377c38c80cb0e0237749b0814c8bef008c014802522aa44c46ec8401057e37342b383171b8a061c03a80fb0dca1b9c8148763228617dc6e8822525ce004c002839d023e410a2fbc3171b8a0afc6e691431ba60b3c6ea91311bb210040c380fb00ea1b9c3b186e50f521b7c38089790ace03840188025068e0d1434885f70bf2053430b85af096a4bac6ee83db217e376a8a1d1311bb2100418b8dc5030e03ec03a86e70ec61b9481482bf1b9a159c07090491cfb411c109801300ca0e624bcd1311bb2100415f8dcd0ace0c5c6e2818700ea03ec0118029004a0b348b186e50dce411c8148763044a084c6e880130de60ebe1cc83af1bb90afe01782bf12f2032473e8dd092f3051c15f897922860a441918dd4a2870afc8874979a262376418b8dc5004600a4017802508020ffc1f98de31bc2377414991930de6087405d82c101fa10e43598c3c857f00bc15f82910e5b4a5410a456b862e371403a818701f6461a191c3171b8a01d40c380e101f61b7c3809142857f37540a391311bb20c5c6e28023005200948db829322c60afc1f980bb1bba48944bc80dd1b921b146e886ef20a604e4166856c857f0c5c8988147236e0a4c8b1856b1b8a061c03a8dd901f60384018801b004600a401780251b6a1b94053874f1f961cb434f8de106461a442868439057e08528dbcd61134215dc32780fca3330a1c1468dd11b9e0324112928ca2d7375490a8dcea2570c5c6e280230052009489d80dd1baa432c1678dcca14b0c2c6e7503d827237227b7cf6f00d540be11281e91edf00141064d59845240bc82346f58dea4b326abc2850e5b00bc863472381b2372409c82290e3d1c1e83482cd04310f46383872903ae244218bc72d07a2378c14780f3052a0c5a1e8c72d07a23744079828705060c5e07a831687a31c8c6e68dd305be0f42391c2250e4521fe01f92508e4700c46ac80c90e46) (ReplayFast.packedGroup 6 0x375c6ed83b910790afe1858dd4846b0fcc1d3910a8417009410590ca8423374494a8dd5042201f4813421184220ba416680c9001a0af48c7874b0e9e1b2482c92fd05da3712108c13925d1082e9cd80d91b9203746ee82059ba60b3416f82db1b8a082c6ea4203801a009423491cc83ff101411282710192156491392311bb504ee6e2818d2189049e0938dc5004203246e880cb1bba009404f87dd1bb20ed40638dc9017a04ec8ac8de108de282a09dc0c91ba2031c9598dc8824f031c6e480c91ba2032c6ee802524564acc833409f818e37240648dd10196377404f80bd001a009414482850506378c6e68dcf0abe08a482f813b1bb20ed4093812d269648aa09dc13b02ab00344c1413b818e37240648dd1019637740128dc51ba60d3409d9067245504ee0648dd1050a37341438dd5059e08a41448de30abe0a0c6e7905f20761b1438e8fcb0136048c001806d02530efc0fa40fb850a1cb2030c02500b21b3439880210176432c1498dd11bc603241188fcc8057061492040299b9204e404f80a3014a00ac02c80291b9a37443138dd300c2375411488a5059a1c7a030c09f014a01646e680b7015636d416791611b960ac412e8525083d00ae01080250056017614486f2805304e404f80a3001a009402c8dcd0faa4be411288c7059a375403786cb0e221c542878028805737246e880130272027c0518025017600ac6e6805d00c20b3435980fb0a1e149c8d688cb0366377c30980030e1e15cc3648dd9076a069a07dc0250a15018600981390ad901766e4802b1b9a009400986a10a16372409c80250a4e46b46ef91130ae637641da8469141500ae0098139013e028c052800d004a1f5497c82cd1baa00a428791ad0e2a444c388855912d500a6350850a80270a4c14a8dcd25f23752006c0312262376415f8dc7001a0ffc1fc86f51bc1003615f8dc7062e371407d80e1004600a4012800d1bc2004c02e80611bc60e7405d802b1bba48948728dc91ba204e49ac402b805604a46e4402b827601740308de3073a00346f09163002600ac6e691311bb20c5c6e280fb004600a475683b11ba244640aa87610ec640a4367902f023601ba0aad1311bb20ec40068de100260afc6e380310f761bd209dc0611bc600ac6e6800d1bc2008c01481291b923ab41128dd0825301748b180132262376418b87d91b8901860068de100ba458c00982bf1b8e44c46ec83171b8a008c0308dd121ca377409487d91b9104a602e800d1bc2008c0308dd1005248d2030d1311bb200ac6e68567001a378402e916300260c5c6e280fb004600a41128323030237248ca92891bb90176009802b1b9a44c46ec83171b8a03ec02e80610276378c2b391b11baa0a1c1468dd11b9e089482f87210ec649148e18ddb1f72375a030c013005637340068de12262376418b8dc501c2026c06580c91bba37448958289050604a46f18dcf0dee159c030413b802600ac6e683171b8a03ec0708295051e37546e7818d059e438a02ec013005637340068de1057e371c18b8dc501f603842678ddb00f2017409d8de3052a37540c690c08277017415f8dc7001a37842678ddb096a004c0158dcd2262376418b8dc501f6159c8d8924d1baa16cc1468dce80bb004c0068de1062e3714070809b019603246ee8dd122560a2414181291bc6373c378876709f5004e0158dcd001a37848988dd9062e371401284691bbe004c06580c922c637746e8852722560a2414185071bc6373c2b392cd266e13ea009d1311bb20c5c6e284691bbe00ac6e6800d1bc20afc6e380230052004c0c0818d1b92375438c8de300ba46546ee9289246a374202ec529015e247c3d0833302aa415a009c02b1b9a44c46ec805d1baa004c143828d052a37446e78de300ee075c2b3822525dd004e009839d03fe378a009c02b1b9a004c02e8dd52262376415f8dc701f61b7c82585610276080c18582351b9d04ee0158dcd057e371c07d928d2149004e8988dd9005637340098de3073a158409d405da262376418b8dc50056373407d80e1059e004c6f1839d20c61b7c82486c920da04ec1c983951ede00ac6e680e1040a0174357413b862e371407d80e12092418c8369061005637348988e7d1bb1004e09d802b1b9a00346f082bf1b8e44c46ec80fb0046159c0ff9063208e418483682250426374400990e5075d07fe8988dd9005637342b385e1001a378415f8dc70062008c014802500ee01e41c78dcf1bb6133c1ed80bb187a17349d0413b805637340068de1057e371c8988dd90062009409d807700f2373c6ed828f099e0f6c6f1850d0b9a159c9d0838e827704ec6e8802b1b9a03ec831906d03fe378c1478dcf044a43720ffd1311bb203ec2b38225042104ee0158dcd2262376407d82890506378c6e7856700ee07fc966402b86420c5c6e2802b050a374406482911baa063409d4321801a3784015828b1b9e0a4c6f1807701f60a146e880c9062e37141488dd5031a1b9c3b484fb0eca1c2c372874f01c200bc012839b1b921c1c0c685070a1a143c34881b3023e0c8227dc2bf1b8e44c46ec84b5099e1fd46ed439b80560a2c6e7807701f60a146e880c9062e37141488dd5031a1b9c3b482931bc600346f082bf1b8e44c46ec839b08d2377c294911d0f42376c25a87f4873700ac1428dd101920c5c6e282911baa)) (q (ReplayFast.packedGroup 6 0x2c1158225024e372c0ee8dcc8017004c05e81551b8a37540c6800b20c641b43b286c50012027c6eb80b31b9a0b3c2bf9047205e07d42ac805f0252079a059c009016600f46e581d783ba004c0578214816700240aa8dc51baa063400980bd00161d9436280af001a009482193571b924894492820b1b95027e01f80b2801700246ea81551b8a004c05780ab001a01dc03c80010016373c6ed809f1b96077c4138dd7024e02cc362903b03ae24946e641d7859e0832093c013015e089410a8dcc8167004c05e800d004a04ec0339225024d027e00481551b8a3754115809f1b9a0b3c43b409fa78e00260aa8dc51baa063400980bd01560034166809f1b9a02cc03b80790012373c6ed81e503d2375c4138dcb03ae377491280dd1b92374409c812283af003403b8dcf03ca01e46ed80130156209c6e580751b8e002400082cd02aa37140c680bd080a075c6e880df024648ac10586c50dde456c6ec869f1bc214a488e420b845607fe00980bd078601aa091c123206224820f4c0b30012000416681551b8a063400980bd03d2374406e80d91bba37241dd813924ba01a20f4c0b300120b340aa8dc5031a004c0f492251b9204e40918c510ded07a600980bd231a1b3439882310c3e0a72059c2cd02aa37140c68013017a1d9436281f503ae07a40598dd083eb004c05e8ddd244a03746e48f7f1ba107a60aa8dc5031a004c05e80ab015200346da81d71ba2374c16b82e103d2372c01e822b078642e20f4c1dd23d1075e00980d90415027e16681551b8a37540c68013017a027c2bf9161044a372c6e880dd1bba003e0eb876520c64124362906d0006003c7ba80690426375c1d8855903cd075e00980dd1bba05546e280bd00ee00246e7812311b23f2c6eb86cb1ee9027e16681551b8a37540c68013017a04e46e4922501b23744112809f1bae456c6ec83b105ea0004005915f03d1027e01f813b077642e4362800b20760832030c013017a0f42009c3171bb2027c0308dcd044a0ba40aa8dc5031a37540c38dc700fa016c0c78de12272378c0098ddd0c3a09c4064888d0026377418b8dd9013e01846e6822503ea04ee01f83bb2551004e00983171bb2016c04f80611b9a09c411280c9004a04ec01080bb051e373c03b81d720c64a343648559231a49420ebc13b062e376402d8025004202ec14a829b1ba904ee18b8dd900c604ec6ed8de3062e3764012805b05d207fc90a8dcf0b6601846e681d7013e09c4112893b20bd0ba609d8ddb00f20c5c6ec801300b6027c0308dcd04e20894064802506424a34174916a86430c5c4b942e98026027c0308dcd04e20894064800d004a0ba482341ff9baa00940c881831bc237241d18fc30a561d1c285413b862e48b2009c3171bb2004c9dc8de28027004c0ff8de08027027c0308dcd04e203241128155002604ec6ea83171bb2016c012840307f6378c6ed829520a1004e0aa8dc5062e376402d809f004a15d46f183211bc20fd41fd8ddd1bb6414422c80130c0643c46e443218aea378c0ffc1551b8a028c18b8dd9013e03248ad8dd703fe377401491ff074507fe05183171bb2027c0308dcd07e20eec6ed81ff08b10c5e0068025062e028c190411b859a0034012811b25690c5e04f80c900c2373413882250ac20c5a1b5c00d004a04744b44321825a0c846ee809f00c237341388225019237146e9836b0ab20e3c6f18021076a0c5c82e83ff1bb63784014852b072a0e6c6ea844522710e6e11282cf185e1c7481d8fcb0d8a4b2c00181e8872b0c846ee852b08d243cc88e8ddf098a05e4877438f86d6156404f80611b9a37141908ddd04e208940648025106a10042b583b3118e4a342378ddf1b9e378429384210a1648543a3436b9b8a027c0308dcd04e20894064836b1bc6159c200856b071e429c8238765000a047c84a436b9b8a0c846ee809f00c237341128561076a0e3c41190451bc2485c0144321813e01846e68271044a03241d883f312390bd63b2906321724464362906d000a01bc08f820c85370034012818d12d1018617a828b1b9e0a4c6f1809f019208c430d80611b96419414d85af0b661cbc6ed86c927f202ce8c68dd680c3027c17a82931bc608c402c80c9001a077403088271bae463436687311f9901860ee809f04620bd41458dcf0526378c0598059001a376c2d98061231a375c02a803506ca0dac6ec85d7076a2d5217ac059004a008405d429b84de0a6a04fc09f1ba10bb601f83bb216d0ba616682cf2569082e1028dc882530ec49544127a6ae372204fc021013e1564105809f004200942af85611bc6376414493f4813f027c02c8dcd0452224404f805b00b2373411480572312049c33c82f500ae371405b80251b6a0ba440541279ba6027c093805b00b215ec05b8025114a0d1c1a292b90569049e02c8dcd0452016c6ec8057024e371400680251baa342c13e813b031a0c5c2bf83f326ae374c6ee8dc9069a419a04fc021004a027c11490cb1b99027e1768de30042009419083951b9a15ec13f80bb013e0a1c6ea812902aa37140c682cf0aea35621cac021004a432a190c0210642082e1058dcc8647405c10b432185da378c010802504fe435c05d8dcf013e417c81d86c506423764200831686434b6443f806a862f0ed435642ed804200947e342e9a70e40f216fc36506da) (q (ReplayFast.packedGroup 6 0x7ec2ee909687a343dc89343af987e33bc1be8d3a872b0694350839502ee0e760ab850c873706040d8439589be138c9c1438f8c4a1a3a1b5c13f101d0c861a983511d5a1a92179cde51d5d0ba617482f316c90c5e9d5838a85eb0dc41cf42f3a4ae0ba41bd8b5085d34dd492b409781a6025a171c5fd27390b861ff851308ca0e5c88d84a285bf19d435342cf877a1bac83581a6857f039435e42b387f6488214ec177009605d214dc051009a05e20e5c0a90162072a13fc6e3186e0c3a13bc0ef02b9093e0258ace849b03bc0c9815c842f36342d08b9a84272d6c2cf8d24842316a42ce8bac841b2c0456c84dd15da0f2c2708af108f22b34a158ae884172ffc6d04205840a160c2c68b50840b2d4c2cc8ba48407161c2ca8ba883ff13fc0a841f5808a030490e814c83d306943a341e78bb6091413441e5845208bc78541dd8bfa1a920ebd36f12ee0c94079926105f1074e2ec8daf194e3f4c97841558bf611aa09dc5dd054e18ca093c5ff0175048e018801f0219046e0828ade81f7020491940b3838e03641a840a59d4604dc72a409f833e141a037cd75027a050470b4067854e0d42030c8a705e5017e2ee841c805325bc73a40258bb609142ea401387ea06443b2400f852a48da003c3f5018a0f7c25b814d0e121c143b486d7079a001c043400d833a3372005c2890c4e0aca004c0cf22b900160278c588007002c166800d1b9a05546e280030026001480d8dcb275e4e2a002c00b059a00346e681551b8a00246e481390006029400980bd1ba209d413780051bc6373c6ec8fa5258215642b88ddb23024bc493d400b82aa37140048dc90272000c00980bd001637441378273000a373c6ea8dd9076a261418586c52202371a005c00d1b9a000c0aa8dc50026003c6ea800b1b9e4ebc6e581dd01f5002e0078dd5001a373400581551b8a00246e48139002602f40f2830b1b8e42ac01b803d1b96093c0fb400f802603746ee800d1b9a002c0aa8dc50012372409c8003014a028405e828105c6378c03386c508e24cb2006cdd302aa37140048dc90272004c05e800d1b9600f4001827d1baa09c46e8834704ee373c00582fd059a42ac921400d800609f46ea82711ba20d1c13b8dcf04fe378c00980ab204a377400581551b8a00246e48139017a02bc012824f03be0c2c157824d1b8e17f41a283c3059a01bc8189052801745dc0048dc90006004c054802500163754139938f1ba23774102805e8013000c00980d91ba209cc6ea826f1b9e09d46f182711b9a02940aa8dc5000a376400486c526a6080c2378ddf0e323782004c01301b237440028dd9000609cc6ea82711b9a4b0c9a14005800609cc6ea826f1b9e09d46f182711b9a4a547d84003802602ac001800526464892002c003001a004c06f80051bb60024916400582aa37141fe83fb000900360068003014605546e28013017a02bc01280dd01b21b746ee8dc91bc60fd400781391bc237346e988a51baa08a42bf400d8006028c0aa8dc5002602f4166800d1b9a1c8c00182cd001a37340148405002602ac99180de805305546e280131bba489406e8dc90faa3742006c2cd0012376405181551b8a004c05e800d1b96003c6ee922501ba37246e881390456048c82c8211241e1cc40f28029181e378a014c013001e377406e8dd1244a372430d87f7057d003e0048dd907ee46d46f1400d802602bc0048dd903ba085c2b985751bc500260aa8dc500260fcc20083ff1bba4894002cde300523782001c009000a3734001800ba52a40747e04003800a373400481551b8a000c09c8dd31b920b6c88440038006003c362907102aa37140c38dc7001200146e69265013e37441858dcf268607549aa4003801200146e6926502aa371400980bd2086000c01e90491b960b340eb4005800a372c0e98013017a0024005800d0d8a40ec106806120e202cc6e893551b9e083c0aa8dc524ca0c2c98d81871b8d01860028dcb03a6002c00686c5207608340048013017a046c9328764801b00146e5803d001605546e28013017a019c09c8dc903fe4892002c00b02aa371400980ab001a049c09c8dc9244a079c362813b1bae0014390906d0ec6018403b80791b9e416c6ed4061802605546e281391b92489409d8dd7017a418c1b5915b1bb20ec48678128800b002c00981551b8a049c09c8dc9244a079c362813b1bae0154002877501b2374405e820f041a156408d811f00c2376430f82df0749001609d8dd7002602ac054800d03a2001401a812906ca37620f3c00902aa3714093800b002602f481d92650eca046c0c390dd24a9049e0058013017a02cc6e889390016004c05e8067001e0004093400f802605546e281811b92489405e8f75001d049e0598dd1001605546e28013017a1d948319043268a1b14836800500de083c1c989728167002c0049265013f05546e2801301b237240c080dd1bba02f43b290430d8a00fc007c00f00dd002e00481551b8a004c05e82251ba2037406c8ddd1b9204e40c092650eca418c36290611eea027c6eb80070006412410487d30015027e00980bd1eea01a4007cdd70762002e8ad8dd8801305546e28013017a37540c6800b1ba2037406c8ddd1b9204e40048dcd059e45840078dca801305546e280130016374406c8dc90012406c6e58fd500bf406c7e0400b8012) (ReplayFast.packedGroup 6 0xcc57d496f802e17642fe862b023245247de85cf227619240ee4917802e19dc96f913b0d4524461e58381084e4aec23c90810f061df43e687970b6e51d425d48fb805e4ea2463ca93141d22ee33a933e910709149e480248bcf179c4eb487d82ae0c4a43ccfff0b860c4a43accf11792348a2e3c4db09fa193c32484d30b8e13c2428c4db0bfa17648ef84f090271e9c32a46d98cde137425486d88f4f005c87b46d9802e13f49418b4109e1190623787a68a6f181c23544f189fa1a8a24ec33d0c161a9224cc54d07a90ab64b7849c82331764278410da7f61904325832b05be1aa447093cb09b64a6c26940b789fa14da055c607256d01be0c9815f0389016616d88c080af075404286d9122100a61a582ac8047305c0964017a10e02dc43c80ab00520bec08c8023002e1a0c33880590222220c02b9305020a356a02cc0ab016e1a0c32581192642130a02bc0b710f202ac01482fb02324bdc02c80570046005c21e84810222312403781c111324af443a8e1a816f00a4463887901560bec08c805900ae008c00b84a9102623ec43e931711760444082811f1fe9016e93a93ac8053016c43c80ab0046005c08c8c410d0e00a432581c1021a4df202dc8c700b6204a014c0570052421a05ac35b070501be43c805700de0d3462440ab90fa245c055805906024bdc7a240aba5fe421c24c8119016a312c055850d267a2142055c4e10cb2214443c80b701560704958868f06aa017c94b4c4b864a21e224cd105093221e425788511896070408c4c4b80ae008c00b8111189124c679382211e9d23fe4c081ec917f176c2e8405ba20a231c47f88790156016c02b8023002e044408c8c4b00de04140e090ef18b1220e44189311ab222fa6adc0591d2e39126acc87900b2015c0118017023e3a5474b8e71038204326abc4db130134ee26e92049a57524c7274d0b84423a32682c3190b7933d625a83d499cf02540b94cdd813601a262cce171ca611bc72c4c5188ae2f32625c0571c4e421a620c4a9023122ce0de88b2987f092c18a4c3380a6515a617c5db24064822614c4311f5111c6195941b08e12ec65d88c291b4a16846954c298b2a16246914bb196b22eac2c38bb09343194432686530afa51ec4d04c2789ca118a60fc33b03b9306e1ef8088934b01f48bc42c7934a0b1c9bc8d21181f16a45d449a5981e34d44d28bb8981f4ddc9bc859b16b1301e03980791be5132e2658c40959f14545674bef87e20f7c208907b010d2fb6270846297d736546d68dab1b5218dc6c544398caa10e421b803497bb12445bd40fd8c9e03f2179cde505e6379c1f18eba97a31a942864b9b87ee187420a4b418d4e14dc4468534960301340fd4aed87aa0092574c4170c5d2b6e22b810e95b3091487644c180fe1302568c07521612b3e1f880cf0056441a522cd771b2d28ae27584e91a05282e195830e930b426417c4983804e1fda08dc11b137525e63528ead0d4d25ce03b826f20c525be6138d19090e285a4b5c83521b21eea24ecc271472340424e8d7a92d31934328857892b7048c445493f8cee13f4353493b80f6098a490c031003e044a48ec91d0b3e16a4645491da79a2d02481c9030e1d242606487249207413c39148d9817e49ba467c0d30389152e52289bc81fb03f42a548cba72e118213cc27d04f23caa452d2c909a5225607a908c85cb1944326857905ca1a92448cbff1b251cbe0bf872e911b036c00742038b1a080a106c4e50419075e16081d686d705fc1b542cf807e0b3a1b9c3ff06e5221e3328ad090ff01dc7c247a98f521d1a3b4c0b90ed120d61fc93248dc71384371482784a25082005c0dd0015208e05f8902901f0a9c443480b8072301a3f8c4650fe113b62ec84ec8f9301643e4475d805a1d72403c5dd18951fde26e91b2849b057c12647f58bb236ba3f9c073119d1fb606b91a08fbb0cf476947d989c647ba3eac5991851110e33284428f534c1c60f4769866651ca3b0c0c91fd91d7600c8d5a856f11fc15b474f8a062b6a2c8c59d0b211d2e1b2836f08c11cce67a8d1109de3412398c0d32691027e267809e8e5f03040d8472d821a043c0298fae8e47061c4ad472187f60f7428a88b718423f4238fc04f06ce0e2238ec19d2429030e061905501091c6698f8f788e2b042c084854a8e130a4410d43db87b609aa383c4e7120d1c0626f88068def17747f546f58ca6192c9fd84cd1fad1bc67f193468dd7177415383db1895147e8ba91d1080a147a373c2fb23f51b8e254845c8dc312a409680ed01ee4df236ec131114e4dba35ec4e3127e47ea359c33d06251abe2718ffa8d3f014c32dc1230711189627190d08bff1a245f58682891b12345ee45f7870a39820fec43124da07f224aceed02723aa223fc47f0913122424a447f88fe123424c8ce688ff282423f8a0a8baf2f44a348ce91456122c6ae45cd8a66422a2b8c05321bd15b606c81cc8ad72c1c2b687330e7e15ac5df82bb13b215c434190ff0cb62fdc5f882090b67047c16945718ae215b439d878501fe11e45418bed17ea01242ec8feb17de0e04224457f8c9a23042bac21b05220c3a2b8cbfb0b362fd22b6c56b177e0aec07f82cb03e22fd218bc05308ae0c5a2b5d31317a913fe76e81391d1d13ee148821c898b12a4344447186560c8619093fa888b12149a343db83f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fa43018dd3064a4742748c5fb0a8e3edc5404e8d8bb217ec3154e87868202ea19bc337067202ea73ecd7b0c5539d645383109ce304e47514061857a0182580c0bb1d4e47b2321c2651602099a109c57b12d215e432182f4842308441094df39d2211726f0c4eb1fc93476346862c99ef32c42ce8c84957b069405d495b878e275a3efc67d058d018603083108d7b0af417c83108c1b0af49ef833b05f3229c17c46098c1a02ea009c2730025121619780ba88db11ac30487ff0fbe02ea1c7c73309d613cc67b42f3823e11b213bc1c125021af431241d7890a378498981d683fb256c1eb41d783ae0bcc2428de10cde196413b832b121e3ffc3a3821b157a137494881fd071e22645354abd8cde37cc19581dd27f635843d0819f23a24ffa13bcde105e6075c32c84e50dee260413b81ec91ff0af40cf8310890b121447f8bfc91970cac33b92af11964e7247fc48505e6075c37b8aca919740444bb44859bc20bcc0eb848504ee1bc454142778656506c32c84e1021a26049ff88ff1aea41d47d4815d04ee232a47fc32b0a02404c354838f06a9121617981d711fe075c1798de1065647442ee89570dee06a45608485157923fe94886f7157d1bc637b865909ca23fa242c4850de1164e2c98d1c9307214427e89829cdf17f43154de19546075c17986f717a90bce1798de1159137ce25492ba9bcf183c3524de185e637842cd8a6a9bcb1ee43e3948e9bc30bcc5614b418d1a09aa260ce150e5912760ca813085e7127495d81d705e612746f0930328160caca0d84e50cb21a3c5a084c11bca042c4c78177029e426c6b04de589ca118c6f1c17b009e263a6f0cb4110f30cac27281c1037a06dc43c815f1fae0c4c32680170d4921e622e864b1ac11276179832b03ae139432c868f093a3ffc84884a910fa4c0c6ae82890bbe0ac443c80ad02ae479a6aed3030656506c620817713ab053c6ea487d837a06dc3d0801710f91276179832b2836075c27286590d1e35742ef849d1bc2502c0bd81090216115c22787a721360caca0d86a50caa181c2e083a313a912766f0849d2605357617981d709ca19643478de328164c0c1298d5c9bc70bcc6f0c1c1096135769ee830098830cac12f8259260605841894bc9837a06dc1a48f1b017507660ec8edb027a39ba4b5c4b712d527a61a5897891b73bcc77d8ef8917b1404353484f8f421a9a38bc3010e2d0bce42788db083232446448c8128b22f540eb89851902322464294171fd627c445e89e9090e21841798ebc930b0af419d8bd70b7a479a179c1d708ae322c33784e50cb227a44308eb10b0615546468e870e2a3d9c886857d21fa0bca45ecc8913e2121c27288bd130a321c0a394289683474c939498582f250240ba8259277d236e42781d709523fac64588db0bbe3574a4148db8db2321c2728c810952236c40c84e7190a10b47f585db191e150c8c885e129060cec7ff48bd89ca055c9398c2f1115213e5e48c8a903319bc5a086968ad7229c45e447d817231020ebc47d28b6075a23ec47d0656075c8488fff0cde195ca0d810d0a0215ac3ee80bb03860d546ea88191eb221e442792ba8ad711f419581d721221404a0d866f1bd241d46ec80bb01aa15ac6a641d788fa0b1c1958747130a404c0eb940a930b11f4163832b0e8e506c0eb8d751fbd075e19583010cee0af44bb92af03ae49844c24dd18656506c1aa93f11bc206dc2398dd10d493786195941b06aa4fc40db8dd128dd358628393fa905b1bd442184d28983138c260853d015e107240cc8a102ba0b1444e449d904e035450582b10c9a1272260c62509821404379410d89fa0432260c4e3105911f66418de108fa322c6b08aa30cae13046408c87122220646474de19ac211f46458c9311b6161464687a90bb217746efc1ed1501130641885d90e01005e00b84c0934b005c4d24439802e10e207ec01701f911c600b84709683005c5a04979802e25e238ac0170e29223600b888c8e3b005c38e46bd802e1af2190c01706410f4600b83d081f7005c07d4ddd802e3fc2093c017024d376e00b9050800b005c002405d802e0172007c017001d376600b90fa90d3005c43448d5802e23525e9c01717a5375e00b8ec298e7005c6394a8f802e2a3a6eac0171eb5374e00b9192903b005c40e4dd1802e47aa6e7c0171d5920ae00b882a995b005c65649d5802e2752616c01718591ffe00b87fe97cb005c5f246bf802e1afa3dec0170f79373600b940e9b97005ca0e4dc9802e4f6a6e3c01726e1371600b92aa9b6b005c91a4daf802e4852495c0171255369600b90d49b43005c8d14d97802e478a3ecc0170fb1364e00b91389af7005c89d4d77802e4392379c0170de535d600b8fee8177005c05d4035802e00d224cc245093131662ee87a888fb35846458c590cae11f40248aa298b335846458aa311b6324c62c85851919012627193671302012262cc01709c619d495c890f0a0246b462c4d619922322c2cd8b349abb0cec9ee85c31ffd356e1c08a069ab31e9c7db46f189d21bc262cc4af105b005c41642b989fa21cc15c84d698970e0455c44ed8bfa43ac351864b0c92135418584ec85bb0b7442c4c41802e23cc9624c178e8240025e4cc910b2e324a24cd14b093213b248bc119122e18aa57dc5470fea3f4c57d83d496a7167c2c28b5295f7) (ReplayFast.packedGroup 6 0x310e18083568cbf17847ec45a58cbe2c4c2d28c42994f17647708ca686a30c041a84fed84360a441a84fe5852a0d527f1c507002d307e33b8c1e9fbf183c3514bef818a2fba35ac4dd02b61ad248bc4e1122d3f569fc8fae85df2a1484c82ee86430cc433b832096d32e7c2068b689bd319346f44fcd86560d548098da09f8f140405d4fc3926a013c0f34fc18a0602ea7dec19f01753ec693094509f2750141a3830e994f17ec65387f511823f4c2bd4f87811a4e9a7c2c87103ad3a1e6bf8d8b1b5239746a74ae995d202ea47dc8fb202d0d0e1a18e868a0f02b42834f7f94860f2c5124f6d84a641d278dcd4f1b160f2c6d4429b853650ea77cc60b01753bce4608e949daf19b476b433386663c6a146c5dd015e0a84146848881fb194407e4c01884e30026b6c859026206548e8447b88f635b276bd10328a934f606e841a97631ccc1aa47ef8fde075a43ac40b176113ee69e8874843b087427d8ef29ce735b42498d949c4b065c35341518a06054250fc9350096079a2f7c5ef1c4a04dc7394a07943e281a094c03d0251384609c8e109b1b25040eb4a2394460c420d0c1a1062136161878ed70689312e55d8c4b1585356e5048d5b141d33de8d588d105a1264e67b8533132510de0ab84df086e0f4c26c4d4b8ca63be26a1c0af0c2534f669e8d6d06f60dfc6a74d3d86fa0dfc69e4b8d9a962e3267bccf71ed927b624189ec97ff420c6c648918a161352105cbff041622442748d8496c313a46a14a1d943a01945b04f758a7a03748a3841c9edf451c20c4eb99e0a088475c4f07878a3c1a7adc209136d3d3e7a78409081e2daa7a7cba108162d8a783c3bf1e0d2e3669a8ce5081a3462598c4e50709292e4e88b8d1661281e50a8a07081a2832511c8a705dd287e5118a4b0816287a33cd0190cf13c4614382b09a4f28e452184f314c5178e2f18d26944710242078a229c073cf409e8e8e8b7716ec85c80bf1c051e9e79b83b11e7517462e885d301021e9a783c3c31f25391683c921106a934ae6958221044a3c42695cf3104563c1a68dcd1b044a34aa68dce45026e3a52298c53121791cce05780b9038d0e3e1c787331456346a390c4b70e4134a601d80390005178e2f18d288367031c0d94f0b81ba107277dcd7f1b1613cc6d647198e324c7c9994ef98ca20dda5c6c11f17193bde42c88d10d4d0ae626d82b89a5334a469b4d5588123552638c54318e134ce144860e9a4f349c699493f867624fa35ac4310d6a0d9c26c4ef385261a9205bc4db016d18e631c84469a8f01fc03d826884f746fc2db91a904f65112673c91d0ca91ad621886b4978b30c45e24bb1881e351a5cdc12f2356216480a48ff811a02ea45cc1312356218445c48bd826246ac43080ad032a339a246c48d026221840ca88bc8f1302fc3c44339867223fa17cc2f9176103460688b9a923b193448e4eed89be47e2618c031186134960eb8d24980f01d4603489585ce2252774c16d08aa043a76dc30b202120aea0d882a836b031c0da47dd81721f723c4c0450f111e8e0c587a2857f050415f4ed3819a4ca2004c1850011001e0c58006926b176c49a4a8fa8362a3a48ec653123a21ca50dc37f14353b0e1958de693bb070427189dd1a993abe3ff90749d3f17944434e97850e507a733c157124d395e0978861086a4df26f0c13110b206541a942df86560b7a6e8c0d7091130a676b8c29062933de09e8e9e92d3194c32692dd12d10cbe9d9832e987b056461e84d70ca631fa61ec15909b1303e01384d69343191c4d04bd9884e49fa248c49f09212916a1f83ec914b0a9c6e8447f89b611fa244ca4504c9084610882f888ff1924452421188fe08445ec84e50cb219f49a082c68423074c1088bd90cfa0b1c2448aa297b308447578bf4923b13f4a064917987a14e2108c2110b461674607421188fe395c10884e10bba45ba108c21112391fbe1e183b51ef116a606b85be8423395c09d840508fe4a4462c859d0b523a5c5ce82111722198424d8de08c07043c00145218d5e308c6a6448986021f2223fc67d058e11fc01087a90d16075c244859d0b52074c74b8b770cc21d1c95c86750c02084c14884e7170a0ba496e8e67108111fe33e82c708fe3aec5ec891d042240343f787b5027610147f486030f921774010891723a206a46e98521037606dc5774bd98b3e16745a58ec303a616742cf8b1f0b3a33dc647842517b13b0e75d87c903a6423a75dceaf1cae2fd262cc02118b13a5e0e98b290b52317a746c1c103d9395e2d4859d1625229632784fd114a13c26d3cdd51b4d366e026805102f5302e1a0860525bd2f765ee8ba096a702e405682b095170a1406e82b0948b16fc133491786320d1c9978c0a917b395c09f8ee8911b13a46cd47c992ea00847f4813b111a019a33cd25b06a1183633b93dd1fce18322c9c677068622f22c8c5d90bfa245a248ca47092228b20e9c1d305f10cbe5228d8685f316445a985910b262d420e9c91d0cf21f7c74682bd064a4dbc4bb87c9082e0cbc0e982f88f933a3448e87df1d2e318c3e481ed15151f2601085d90bf635d431641d38f923f9c0ac81d2865f00847f4860301760cbc0dd91d09d2f318c74b4e8d923a1f7c09d8e8d057a0c949b789771fce229c81f4a8b95163abe2ce859f160d3ab6056850a9d53013c0bd4e978042)) (q (ReplayFast.packedGroup 6 0x1a52200c01d12c50f3e03b9144872b364c03d8394863b17c41e742e38c32104a125c4b50a09082e0f68135a14607e475d8b5712ee09249b783250bb2173c2e58401057a325c6ba815905c6100c2fa90a303f2185c1259313169a04d418e8f290ace255c1054567821e152c71f41359b763c5434784c9272a0d3476c8f1d07aa048c09a8d26880318bc40e8354863b16bc16684010639100e64b8c7f116235d457444018502100c819869318a90c7614085af059a36f434784c9272a3a2c0c6831d0ea21d4c2b384011fa63c8a2b3c281057a17cc2b3855908b117d64bb8b5704920af464b936f064a053c3fa4567850217d42f986930ab23c8c61d85671e111fd66ee8761837a02ea2e7cb57057a325c9b783251592053c2e781271aea4fc22e7c97704960af45ab87f518760c9451185d90b9e19243b04a23864a0af45114b57a6260b1a5a6d3d718892b26851931303f2339c5484a15913229924eac30b02ed24560d28dae875f0ebc3ef8d348f8f13cc14943af942a0ebc68b87c703ae34dc648931318ca0aec1798292875f2b2464884e3262631941d78a8717f520060e084e30cae1abc3128f7511e614341aa87ff02ae035c0bb43af9a4234bc2a181d71a6e199c15d8bfb1a42075c48a8293100211e42548cef075e51e2400c1c109c6195c35786251eea23cc28683550ffe055c45947c797f6324418c891515921f1c18988011a5e2a1c0b489d49003075c69b880118ca2b2418c87c70626055c6868d2119c60aec333854307960a4c480c42d09e6459a3e3cd2103ae34dc4008c651592338c18c8b5703e20aec33382331182091469787c719de3fac129825711311f1e2a1937f0f721f1c35b91a9084e0f1c2f38d0c90034c4c648432185f60c82149c29319f11d8615e8fb10d790a4e1498cfb0b122d321e8c5d9048a0a9c4078ad90c864e646bb804d1fb64bcc1e845c39aee2bb2149ccf9052633fc2cd8b4c85270a4c2fd85c3042234022e1cc8503ae340c9898c5b0cce33e45f8813b054e43fc32b82930bf633f42ee85e1120217348e8831910021a3c3ff82331f5515de2a387f521fa4b8a149cb4d052632147f48bf0852733fc2cd8cf88163192c058868283973c8c79287611e2502c63258bbd0392139405884330ca6193c32c844d27da0bd42bb91170526192c5de86530cb20bd40e484e50d0a05e40c989a50de2374c43881d71ac6170c18782db1b0902c60589417039502c605880a909c245b40e2430585fa19cc1824967846208a479746158526259c30a82d713412ebe42a8c16844f186c2af8227175d04d671a81351d09239e87a8c148e2b1c546f6432f91ce0cbc6c05043874a2502777c3bf1ddd3f0e19589d51f85402e904865100493efe1c0937f03de04ec7f4880f100e10142f082330106523c90083ee98433a0461088b69d4b3a9413085249dbf3ed4905423587c63efc11a4e8187e20f747e84d0b8076466a5ffc6ef0eb211bc1ff900b26a10a6e886829a91cf0cbc5ff422b9a16239c11582252631384e0cb81992121383e0a08edf027a384a15ac0b9056931267078c489ccf399c2864d0b91ce11a46858e80856b02b415a4fcd825e51b400d80311f99392672481371d313bbe1da8eeea07b0abc06e805ea077189c6eb50318b0e29e27adcf5b135540560bd901502f1409e2b680b9204d346e72081411a3540be57a83d4840740bc2d382030b42368a817c203040a2eba593cb27023e2e0a813c0d9056940966dc845ea03302bc20d4ff3850e3ffa73cc70910ba3ffa2f7c2310bdd38ae71581371cf11a1e33986869c0338041d58dfe85830b047f942ef8cee0cc417792ae9123137c44847e38fc60d5a612c64b18493c6e79b83ff1e7d2fae78d8beaa00f36841354c3ba4c230ec18740b381660d4a802c4eb200e400a402d005100940560c9856ca00b4014801487590ea103466f486b8a3221ac9ad5011a4a64212806c1f1137d3fee091874a986713940858c331bd92c7658e942c9fc3229c4484c258c9e194c6124fcd8712117a748c38510e1367e2048fe09aab13747484b8d971a367c6aa8d349d2310c44484dd9833e142a6d3c00f0ba10906120943684d301f403f807b24e209a249dc07f12752f5e0a98314951b084433e8a8d0fbe3fa42fd82f88b6b0cac5eb85b51bb127564ea8ad89aef00cc8f8495b89421ffa13dc95b04f516a62d48cac951f4434670447d833e11f2546c1f91d7516a61258a8e8b2f08f405d45858422339c2c285970b3e29f42d48e91155d16a62d485fb1fd207e22d4ca8d054e04ec2d48ad89ab70f1c9534ce79d76356c55644478702111a23fc659086211fc6734d5b9d7648e2516ca21145a0dec5074a1b9436356a45dc32b1175196e22e8df30cb6116a580c07d16012bee2fd8afa9abb02a46d348cb8d1a357244dc0cf11351306465936e80530a1c01441f582fe07d219ac4dd09821db2151c96f023217f42ec82a3055618ac6ed83350d4a43ac3268d771fad1a2e957939d0cee0cc4851913f12ee0af49b78339047a22846ea8fcd0c1e09ac3458ff58c2a1af27e1c2451c5a238275dcebb042219f44ac82a7058d35ae26f8bc4943f176c4ac81e71ad601ec3ff89d4926b091449a8fc3143e006c00f8d3b15da19449de92089fe30c2c9384fef9fd63db61928f6d12ed275612289d50625) (ReplayFast.packedGroup 6 0x1f940008f3d1c06050472180ad128d000609080091e6e00041dc80d11dba075c48f40d19bf600e446c8f3b07e60ee405e81a901a207d436a87030e1e1de44898f350296104439783df1d8e4ce479c414b91b23cec2878507096a0b8c1ef8f39099e3b1c0bf814a85c702f404341f5982a3b72090c0d301aa3cb446c8f3b077202b405489f50c3e0ebc3de8b3480130ee446c8f3b22b63cd40048dfb01aa27d4796918d0c3e1b3417687c51e7211642ac85ab0b5a15542c28f01011a07e2004cdbf0002456c79a83b911b23cec05e83e300123cb406c8edd063a07d47a0812108b2520479c869b107a185c7dd41f587ee0b8a090cf3511b23cec1f18001077202f40568dbf0ad215bc2658f3907e210442878ead0a0e4bec30386a1096a133410882f11d8e35044768c6d03ea0484747431d9dba1de43bb86c90da62eac574400991b23cec6df83b9052e187c1d182f5075e15bc318400191b23cec05680af1e7e0fd400085151dba368406c8dfb1e5a00241dc88d91e7602f467d861f2435002600080091e6e02b405788d91e763cfc28a8edd1b4231946fd4009815a02bc46c8f3b1e7e145476e8da11bf600e406c8f2d0772002479c8415081a0f8c18e8f351e820d9c13a884b1f1a2f3a20ac0ad015e236479d85151dba36846fd80d91e5a08d61dc80890daa01ae3648cfa8013236479d85151dba02b40578da11bf60fd41dc835f07be306c36a86d120c21d543dd84e90799000679f806b1e6e00046fd82351dba00245f78f388013002446c8f3b07ea0ee405e831d06e710443bb86d301110c7606c8f2d00e6236479d83f5017a02b41f1827f1e6a3cac1b3826f07ae16bc18e904b0e521b7c96b818b1d1e4b1c763431d86ce476c7c68f0084ff0f8c9b683671e6908d605e803901a21b5404240d183520ee405683728013236479d83f5077202f47a080d11e5a036476e80091e720d7c1ef8411159e1de43bb827f0ece0c72004cf4101a23cb406c8edd0772236479d80ad001208d43fd877906e71b245fd423581a23cb406c8edd030a236479d83f5077202f42f485ed046a3cd413f87a509f212d47dc427f877202b483086c906e6208c5d28e8e80133b7403988d91e760ee405680090d8a3042068c07311b23cec1fa83b9017a09d406887750eca2b440c78b4c800301ac79b8f3f0772236479d80d501a63cb476e80011e7201e413f8f4104ea187444d427f9e72035479688d91e763cfc1dc841504fe3cd220ac3f5007e0f74118901e84ff3ce403c80d31dba061406a8f2d11b23cec1dc827f1e5609bc35c889b0ab2185c0eb8d4284ff013c79c80d31dba035479688d91e7609fc8498129979e04a4780427f86be01e446c8f3b07ea0ee405e80ad015e36fc36286cf0eb23b4c3bd90bf072e3ccc20a855908de185c6a1860f1d1e1a742e480228003035479688d91e760fd41dc92a101a63b7446c8f3b07ea0ee405e87790eea418400080d51e5a236479d8dbf04e609d41378f331e823cac2e583d706b22bd43e9869d0ab209fa035cf3f00d622ac79c836d18aa37ec06a8ce298ab3cfc62a806a99c7338c7964c5591563ce405083b9017a33e479680d91dba3154721813f224a208a67cc36d19c709d41378f4126da3caa62ac8d91e760fd41dc80bd17561b3c3bd8ce297570ee40568cff104522ae46c8f3b07ea0ee40568cf90ef21ddc36487670da6315479680d501b237ec76e83df11562eac4114cff928e13fa62ac8d91e7609cc1378f331e5630ec45b84b718a933ee118880a99f30ee446c8f3b017a10441ef8dfb01aa4a84796406b91b23cec79f83f5077201ac6fd80d501a63cb49508edd11b23cec1fa83b9017a1dd4000c00115a233fc27f40018ef21dd43648009000201a2035c8d91e763cfc1fa83b9017a01cc0358e8f031e1d9467c406b91b23cec79f83f5017a02bc0548cfb1dba42bc796806b15a233fe4538ec699fb0504721406b80720ee405e86c5046201aa5f7c03911b23cec1dc8bee99f701cc46c8f3b1e7e0fd400483b911b23cec05e8cf98eea338e2088c6587be30de87e8f388773236479d8c37077230ee8ad8f34986f1e9c46cc0dd01ae3cb46fd8c37187608c446c4c3b81b63b7406b8dfb18ca0f1479e8c3b1c8633e4671836588ae0d947864cf9862e4a92677c3b51e6d338e1df8f349923456c79b4c85a1f23b1a632c0dd13ea30dc4e14c5b915e3b1a62ac30b1d8d30ee36386d3123130de06d8c179dba02b45f84c1589fe04fc4a78e4298233b745fdc82317e313fc5d2c13f17492f469678f38975713fc5d2c9471c852d5e0bf8181169b3b1c4538e8e95d322ac7214ac982ae30ba547c671095d288e18080b292c707946998898916336bc00b8bd090870cac153813b1fd21ffc61b80d715b112262ed82451fb2220c71688431a863eec24446398aae1e1431c47f59b42201a3b7c1ed23a2058c9a046eb8382138c4038d9b0dd51d4e24390108ea329dc5ce8b850ea22ea45ce8b850ea61ebc3d887ad0f321fac7d68e9f110e51745d385e1174a176c8c583c71f462e4426f8a87268e2eaa3a9cba9173a2e14277886d16c91d4624389cc8beb19942f293e88be73ee420e84191f6a0e149cb92d1237917c606390368bc72a3c0fc45cf8ede2aea115c22b1a55159e27790a9110d0ace1ae83e10566304404344038bc6))) (q (q (ReplayFast.packedGroup 6 0x3cec0508f3d02523cdc79a8faf01d60026002800920ed04a60508f3d00523cec08ac3ad016a0a4a075c5170a223b743d08f3e816b11942348f3f129e3a3a050c0291e76001405a80a1140d02d60148f3b08ae3cd41dd843d000a00fc83b86c70eae02d41c18f3706ba30da050c4571e6a001400083e31bf60bdc025809512ea0eec4f84097800a141451e8f3e8113426479f406fa2361292003c3b3000d01ae1d98469000f43844114005800a3b740a580051dba001c2e68f3a8053000420d400780d600a400380051dba000404481c70a5e3cf48b88cfc80d700a400380051dba025c037809b014236fc003806b1e6e1a3c886825f1e5a2f3c49c8128811301ac79b80051dba065474781991e7e11bc20287a7052501be0148007000a3b7404b8dbf000e032c0358f3707e64434347825904be01ba014c06b000e10140028edd000205ac0b78e430f4e04dc7478195005207340448f3f02de02240ca8131025a0bbc419838e8113065484c88d101ee0bbc7f0850480df3cb45e788c31e5500a600380051dba05ac72181411e7a032c0b08ec702de01ac79b83f3000236fc2948f3f0d1e062c0148f35009e42cc4c7809502523cb412c86c912e63caa014c007000a3b740b08ec702d6390c0a08f3d0a523cfc0c5850f026e3a3c0ca803b00d610143d380751e6e01bc0148f39096e3082014c0051dba001c0b78dbf0d1e032c0b58e4302c23b1c072806b1e6e0fcc447829b1e562f3c4ce80291e6501be06583f3217209b46d0406b800e001476e806b05ee390a035c0051dba04dc74781952265001e0358f3522b601ac79a817d1c063a3c09b8e4308ae001476e800703263b1c0cc8f3f1bf6101479b87a708de01bc79c83671e1901be1ef896a800f05f4701806b1e6a02240be8e8f1bf6001476e80011b7e04dc7218053005204542b6806f0a523b1c79f80eb000e3ce41b38dca822b36fc0028edd00d63cd4044817d1d1e04dc721802908ae014c0c891fb0229064604480051dba05f47478dbf000201ac79a81371c8600a4799818d1bf603140e3815f131a3b1c07581911e7e0fd4003899d1e723cac2e2825303d9064606280730002456c79b83f3133a3cac141801701f63d0479c82810d76488a0bec08900d63cd40028edd000206547d38131025a229c72180f502823cf40be84af096213840c882eb06210646542834b02f207120bec195025a00c400d8131163a2554370838a82973cf470181411f4e390a044c3c31bf600e479680891e022f3c8739089255102260358f3501123ce41b38f8c811337ec1ef89f5011103460768c50811300e495486c70da60314043406b877637ec0028edd1b7e01ac0448029283502260028edd01a20f8c06280731b7e00a4799808922421b6c369877b1fa2104c2878617204e052c869817d032a1b7c7478e0304f204dc1298e431dd21a3a0a5c0051dba06dc6ea4089800a3b746df80291e6603441f180c500e6000489086d10db61dec2098617056209b41418765031a06247478ec712ca46aa035cdfb00d60f8c36a808880d701ac796412191523a3a068c3f707ea3d046e78f3e800b00140d484ff01a206840d48bf081a306a445384fe802703b46288f3500724a9487e88a71e720acc7634005835204fc72184ff057a2182000c14b000a3cfc0008edd11b23cec28a83f5077202f41b988d91e760f8c79a801311b23cec1ef80d08003000436a80ad015e36846fd801311b23cec8908c1b1e6a03467dc8f388003034472180ad015e36846fd800107721b244118137039e3a3a068c013000a3cfc000824d1d8e062c06881e1015a02bc6d08dfb00e600e406c8f2d11b23cec0028f3f07ea0ee405e8bcf101616ec363827504de1b4c7a08f2b1836021c13f8f3881a3036405680af1b4237ec1dc88d91e7601440298bcf1e6a202c8449120802712d446c8f3b000a3cfc00080bd024237ec03980d11dba036479680390322073c74781f512a63b1c0f580851e66004c36841f580721c1436b808483d70c2400041cf81ea22a20c8c0051e7e00040c5818f03223b1c7478f3305ce46aa068c1211bf6236479d80051e7e0fd400083b9017a02b40d48515030a073c79980d11d1e07ac79a81f509ee1eac38984ff036107d60028f3f08de32420f5c3e3293644820e7c0051e7e061446c8f3b0a2a06a40908dfb000202f405681cf036213fc07a812c839f001479f818511b23cec28a807307ea0ee405e870b0e26073c3bd84f90ff6104434886930c2e0f7c7a08d631e72172c13c876481a303d47e74005800a3cd446c8f3b03ea244c0a540238306060479988951d1d00160118edd046a3a3c0c0800111b23cec05e915b1e6e0fcc06880d5009e3cb417686c912e63cac0f582e300f201d479c8ec701f20012171c00100463b748ad8f3701a2035479682351d1e060446c8f3b07e602f402782ed0d9225cc79582e3060e3cca176c00111b23cec09481e183c207ea171c0231dba456c79b80d101aa3cb446c8f3b07e608d4747818103ea0ee4769870b0366143c0eb8eac846b000407a909883eb305c011c0010ca219340568dbf03ea3cd411a80231d1e380c09b8529216a390a11ac0af015a36846fd83b90fc907d605680af1b4237ec0548db51e5a236479d83e304690006000814b824237ea004c6cf0ef63a0461b40018772) (ReplayFast.packedGroup 6 0x41fa037c465000e390c00287ed19ce3cd4220806f0fe1026e0038e4302523b1c07281251bf63cf4002800102fa3cd40508095003e444415f83d50dd2026c25a91228143001c721817d1e6a011c0948ec701ca01d40928dfb1e7a001400080a1003e01341ea83d71e0212d42d783bd06d63b7407d826d047e3cac0ea823b0e4e1b24358907706b63cec08a8f36814305f479a84cb000e390c0948ec701ca04946fd8f3d000a00046df809322221ba437f80a11dba05bc0c883d9186220dc25a814d030e06247478f33225a04aa050c0071c863cf40948ec701ca001488886ed014106466df91dc82fb04946fd80011b7e496442391dd27f104a60948f3b1e7a05f479f84cf1f723cd40038e43000a064474780e322221ba43ac87e71fa63cda0c8c17d1e7e067c040800101e6453419b942c82fb04a479d83c70297032c083412982961324003876d000204946fd8f3d1c8604a404993850fda16fc00f8f3519ce0f5c2208a8715c104a66df8001024a37ec0948f3f078e058476e80c7020d052e6df8001024a37ec0948f3f1e7a001c72180050cba3ee47e983d502c23cd479b83591dba11041d482e082530204267819f0bf20f6400f854d012a176c7db85251df21422092cf3d000a43f40924115800236fc089cfd306da43a420d88d7154d041e79c8007020e3ee43b68384820f3cf40038e430076001479a83bd00d21b143ac87f1010d030e11682750c36030a062c0071c86044c08a8f3b018a001c7218041000a04a479c92230daa1bb4083843d070904a600290fd0f4e1f9208acf3b000a244c79a411381c603945a640bf8a6602fc76e40f1816a03be2e68edc81d7173479e40b5818e02d436587110002106c05fc0050a1e149c0d881851e7d02d606380071c8600ec79b8005076a01a2050c0071c861c0c87c4089800a0a240298f2c810f43f479b4053819a06ba025c0071c8603941ff800508ca1e8c25a8fb91e6a1fc4816911080130e140044029800a068c0cc8e8f07363b72004cf350a1e002479d4013a0ee42b47404007800e014c1cf8f36800f014c79b80070096004c014836f0986248201fc03f034d014e0038f3500963cf400980290a1e00141d48053087a138422d80f1010e3a3c23489050f261d643778bff0f761c8c79f8c5b1e71021e014805309c2001c025845b01e210f479a835b1e7a0ea40028fa71dba0b84044405380963cf40038f350026001400091711bf6014c3c48f3880a7000400991711bf602fc79d839100963cf4014850f000a021c747846900a63c6c2958edd01423fe476340a192061cba043c04b1e7a001c79a83a90026001441186c50eb21fc479f86c3010d014e009804b1e7a001c79a83a90052143c0028469226e1d7c7e587950e46129c7638ce701de4e02003c04b1e7a004c00280a11e6e03ac79d87ed1bf6014c79c80b5000d014e0508f3700963cf41d9804b01d63cec00987ed1bf6028479b80531e7a001441186c50d961bbc3888795022a10f408980ed01de3a3c76384690e4504560258f3d002600a42878005120a128c747846501da3e9c79f88af022903ae05080ea822b3b1c3978edc81d73cdc05fc04b022a3cf2050c0532191012e050804b06ca3cd2025c029025237ec287800500963cec29985271dba3cfc0c281b3017e0014075404b8142012c1f88c3682530004009917081433cdc0508f3b0f4e0fcc0258f3508ae012c79a80cb002600a42878005000246847868dfb06ce208c79c86cf07be081a050c0a11e6a004c56d40a1805214cc76e85271e7e06140638f370a1e00141d5803f00d21b2c38881b28097004c014850f000a028483b90ad1fa1011638786c920ed004e0228f35002637ec0b58edd02ca3b1c0bf80290a1e001406380eb036101160098dfb02d63b740b28ec702fe012c014804521923cdc28780051b7e031c0d8870f0e221b240948f0112fa1d341d98f2d1e7a228c8b94129984636fc8e082551d4a3cb47958f1b10fd01160098dfb02d63b740b28ec702fe00a428780051e76033c0d8870f0d9200046df804512fa3c0485986628027004c79a805302520c5c79e4129800a4324092cf3707661f92022d15b0f4d004e05f8029008a3cf40098e8f0a1e00144898f3b0a663b741cd80eb8e1e0246364909e8027011479e80290a1e001407690991e7e244c79d85331dba06140d8870f0d92004c411404581d63a3c02280879d8e00a42878005077a208c36587110e5e3e9c76e404581d63a3c000819b02be3b740438f37075201141f08f391bb60b3c79f84cf07b209249b59034808b01140028090810f057c76e807d008a00a428780050002049404386d10dae1d5438881b1014606140c18f3f1e664b3c38e8d931e724a8c9b1412587c604a2075c0450052143c00280eb08d2119c79b8f3f024a057c76e839b0e1a1b4c04383e117a104967638045024a12f404341498dfe0522092c3e1186d03ae0148045024a1d7c36b80eb2242021c79b81299e760f8479c93c31fa600a40008dbf1aae1072092c0290a1e00147e587110e460e6c763815f1db903ae1ad83a9008a143c00287e70fe20e5c79d8f3f014614ac7878edc8123208c05f915280db0014036882313ea3d140488dfa80231d64377839700220492050c00107c645c46fd4029805212ac79e85d7005304a479b915b0052)) (q (ReplayFast.packedGroup 6 0x4e6cb801189fa13c414a86a68013086c33a92dc800f0d5c7888352800b3d342b08f9a800300440048edd00020e7c1b780131e76001c0028f3f033214ac99d8029038d001e0098f3b00463cd40048edd077a03aa002c0131e7600441cf801f000e390c01d80091dba00140008dbf006a208c6fd802b217601b201ac293008a3ce41fd803500463cd41ae80050d8a1d541e684f303ae286201ac0131e7600441cf801f00463cd40228f39000236fc1f080351bf5004e0228f3900463cd400283bb20ee004c36286c70a1e1d5402581d7116e28ac79f4023a2b60046011801100123b740ca80010dba0712011c0091dba00440ca80451e72001c7218005007600fc45480e1013603dc0988ec7004614a42998f3f1e761e9c0c584b701961fe2011c0091dba000401181cc807f3cf40048edd002206540038dbf026230943438223056d00a679e80070446175a011c2ef1122025a008ce8f1e6e011479c80071c86001401d801119de00a43dd401180223a3c79b846f08d23cfc79e83b500123b742948199000e390c01d80451e723cdc00280231e76032c03486c50eaa4d7c41a402380123b7400092168023001c7218e8f01c6011479c8f3707f2002476e80050002008c79d80111e6a4a9405092171e7d00a63af87631f961b3c66e8c4e80233a3c0118f3b1e6e00446fd80451e720014014806b1e7900a600480ee80233a3c0118f3b008a3ce479b83f900123b740038e43000a36fc3f681611d8e061c0148f2d0076032407583b308d201a400886c480531fb402788a32175008e0228f3900123b741ef83dd1bf63cd402787311d8e032c20280071c8600143d3803b00d2052436240098012008c79a40098052002479d8515008a3ce40028012806b00ac20d8663012500ae02f90c2805300a40118f35008a3ce400483fb030a01e400280c70122418a014c0231e6a0efc0118029013a001c7218f35008e001400080690d961c4405f841a80533cd400480071c86001479e851308820ef45068bed1411008e01183b51921008e0118ec700fa00a40cd80451e7200240038e43000a000401d80c700d21b14078802a805300240038e43000a3a3c01d80c700d21b145ff8c90804700240228f39000e390c25b836a8013011479c802307f23cdc61d8f3f0012011479c802307fa3d040148f3d000e390c01d81a70d961c44363875701460004220835d07060f841e48dfb06d601ec763819f011202ea014c3c51e79008e0048f3d078a00d47a080231e66060c0048f3d1e7e011479c8079000e390c000803b018e069c03786c70d9609cc13c86d30e223cb400b803f0052067c6fd85171d8e094479d82bf18463cd201fc0071232390a01ac0231e66060c0048f3d008a3ce403c80071c860a040428dfb00820304037803f1e6a002401a8f3c810b00fc79a80091e7a021402783b321923cda042c0231e660a040c180091e7a011479c8079000e390c01d80c700df40840d3403f80463ccc140818300123cf40228f3900f20ef40639021007d008e0048f3d1e7e011479c80071c8600040d28daf1e56008c79a804708820d741de80c7007e1b1c364875707060f846fd807b1b263d041e7817f03023b1c74780f3066e4532011c0091e7a008c01ac3b31921008e06380071c8600ec79f80091e7a069c36386d3004602146fd40238d8a41c40d280011b5e3cac022807b1b262af4951826d0471002679f800900461e9c79f80012675008e79f8001267600140038e431e7e00ec06380690d8a1bfc0048f37018a37ec0118e8f0302021c0cf8c8480473cfc03780c51bf6013c03d829300123cdc0228f3907f20d7c00280071c8600ec06380690d8a1d641cc866908f201e40008dbf0346021c0bf802303063b1c79980f32356364c1758f4106d2158c01a81d10d56039c0749103085d021e03d80451e720fe403c800101e21d92037c00100de025420d406f808a3ce40048f3707f20d7c79a809500de1ddc043839900f23cec067883d013e2d5c36f409f8c2e156413685e91e82075c30940959e6a011479c80050a1e149c0098f3a810f011479c80091e6e0fe43ad90610ef201bc28785271e76033c1ee841080df011479c80010096106c79d404b8ece22dc25a81d70a09002600080072676456c1cf836f00963bf4004404b87464a742584045a1fa01146fd80e51dba031405a804a808b021c0838f3b00de3cd402280e51dba001c721800520ee1b1437f80950a1e027c6424095800a041c79d806f1e6a41dc365871107e601140728edd019e02040008029017609b40898ec7099e17e428683d9003e0dd477c8fb70129044e03a817f0be101160728edd020e3cec06780051e7e061428a81b1000a01bc0228f34820f039476e804b000236fc08980b481cb012c2e68f3b010e00140378f3520ee1b24065804b00020394747809b032a04c47638075020e062c0c48f3f1e6603ec1a0891e820f0fcc040800120c603c613680ba81cb0fcc02580e1000a01bc79a90770d8a1bbc36480cb00024d4479f8529013e03ec763826d00ea061c83140e1800e390c07080e3024102869a8846f0df21d8c89b406f8e3e37ec03780c4813703cc454406f809643f4078404b81363cfc0948ec7024a37ec79e83c7000236fc083814b0192031c79d8f2d1dba04548a88f37076601bc0b7804b228e) (q (ReplayFast.packedGroup 6 0x5245c580e31a7637b45cb864f086613a45768bb31cba1e6c3f584451772052e9898b4281c7038c02a81fb03be25dc5a140e396863aec071414981de29f41058be681eb03d45dc814903a62cba0a4cb7b01de03d45dc8bdd1716198433f87e90efe0ebca238b6a81eb2dec5c583af01de2e840a48bbb01ea2daa0a4cb4317162dec0778ba1075e123c449866f06422cbc4e78ef7095644f2072c19301c9014e0c18052810b325c04241338b5e0842095c629207903d61bd8d9e813f03d404f412981b6485a092c5d91cdd04860e0887c822b0b5c7d84113893e39ca086c0ad1ab903be0778b4281e7070488a832512ee4dbc09a8fef20ea5014123814f0c1a1bcc48b82b081df043407784a901e62dea077ca7d01e62dec95d80ee81e72e2c53e81131772138c0798bb3084a4c4c5978b6b17520aec33683810a864a4c24089ce822729f4271821101e703cc086ca8d177103ce5438b1881c74c4c5dc406b9386075c14980f3163e19b408f82bb16b6038c5a58105084a4e7c240885500d61df437d87410f1613d435b814520020b4c23a80c70636159435640e381c629ac08680ef166904360798b1f052629ac0718b4f090e075c5ad94351696139437883af169210340678b07150e2d52083c427251e3512079c0e326262cd2078d2d324f9039e14d817881c72cd45468b5881c32fd464580f11a462b0c073890b0bba445c1e88d1f0cae20c47f58ad701c2341c6758d130f36109c0718781118d03c60738c8b121603ac10840e181ce17747f58ceb260203846838bd919bd038633180e11a2503ae15385dd048a03ac161864281d7055442191d481d34e640ae40e781ce317c07481d31a4503a60738c5f2626322a073cd2501ce03ac0748ac30e0e039a075c7c71a0d03a60748ceb0576283c5d7829281d3039c27382cd1916349448583190d262b0c0708d1320ea03ac9d18a8b16a607e402e81e516a103860708d2481cf2b0c3ef8d231916075c0738d1301d203be25486250d5e138c0e086570d1e012c0ab85b081d3039c68982cd01d20c645fa80eb99161f7c69186570382138c2f18b510d1e41d41d78d250f66097c1298d1f1a9a0c3ca1b85e5275639144b1839f134103a667580e71a26138c64581c11a4a40243fe87350f3203a407f93ad03de2fd450f8d1f19be2f645e28d0681d34c240ba8bdf1a0d039e28783af10ea039c50784870525039e6928667075e4c3428c83190f5a2fd47d694490d2a197c68f40e38926283a070c4ef052502de9c88fa5101d02ae18c835080b7265472e404186760af444e917d27bd009e98085e702ae3bb444783128047514c35e4013820a016c98e4011a7363fb2007c4fd001e02ac10880130022043455a4013801e13f405584be8023004497d400f801e0046086893f05f9003e97d893f001e2174011400f801e363c00980b709fa004405684af05a21fdc69d819d27f243ac20e4011821a0bfc011800f1b1e004c05b928300ba004405d84af082e33dc71389f513a2270c2d189ce8023008c009800f016e13f426d80110c16192c26993f91dfa12ba011c4fd0d2e0be2009c013004610c40874023804e171c48e80230cae19bc32a402389b6010401384fd0026003c6c7824f25061d3c02e8ad9021a13b4011404189b613f4086802709da171c34b84f10d52192c439830b117e008a013c01309b613f470a8041004e0ae2020c4fd09b6192c269812307ad009e00784fd0d4e0044278819d1602183a009c473001e136c27e8e15002213c400984d310e607fc5808fdf0b82445c2c5401382ae1914278801109fa136c26b80131fbe1704331401390a20ae2007d283001e009c0af88730c96004a013c4db09fa038c32584d310e6009c29a881d067a1aa40208e7f11c1009e26d84fd01c6192c2698459001e24fc013810d0a660382071c00f08fe043a013c6d9021d003e27e93c5250613f426d800f10321b641d1853301cd003e007802701d2065c086800f10a2084494184fd09b60a543ec892b05fe260c607821b0002152c45380e2804f214427e84db004e13c2074c00f10a213f426d86a7004f192c01384d2801f003c27e90910b15038617f87ee80d3152c2c292be801f038427e84db032e003c05780bd037e036c0698773026601a436c83a301cf3a440eb4069821a13f426d850f096a0bfc07484f10c961924269887308b20c2c0738fb70422222c03440e7821a008a034c0690a9601cc72a8e471c96385c72c8e531cb60fdc07340e9821a183c56c802281cf09bc0c78640801f4a0c007819701c2043427e84db09e2192c32484d310e60c2c07280e7117e098c6bb83d681cf13f4086869700450386941892b01b213f4354828901c103960b088ce81c7392c70b82251495038694184fd134a003c4408872819f17942b340cb83e22e62062cef91ab1030693c9454817f3f141a49090816b309c29081ec814717ec2bb40a1893a21641aa409f85b204ba04ec5cf15ba0e4c4d8409b9efe297a04bc32906a902567b08f651a163932048cbcb1605022657e8c46810f40344f040858ffe0c3a037c9d504cd01b624384ef12a101ae94f939e80d3152c301404b82ee0a74015c0d70055011e0d2839c808b0f0c1da8f88808343ac013403f847a0c9c189403b8412000201acce91ad216845ba402989be2b22011c5a517d1) (ReplayFast.packedGroup 6 0x386c4688e571cda13a453a406da01e1a24031800300da29bc0738149021e4e7c3be873f14ce047c15d90011c360c6408b406d81ce000c031848114dd000e0738063000600e6245806a80071a24807811d00722d9400180270b061a0c3388b66800702fc01c8b09000601b437b80e70222447c5ae406d807243fc5b3806d01ce018c80780b516ba04140d8806a816b195c27286f70216260405a40398072031c1c2900f00c643fc03680e70cae139437b8981016a03fc03581b11629031e01c80bf201e00f475982e900af36e49724003a01e00f405f8003214200bc00d803117ca3f74083403d825e35b406440398006039c807803928da46ac430812f117223440508223006220cc2718fdd07aa492446d813f1c4239b47308e690e4239aa01cc0bf00061a248078e7b00720d1c74e80cd007a031c744805703be09643928e98818f403c34480bf068e3a7480e8e9503be09c4130823880af37ac74e81ef043e3bcc131403d817e1a2401c83471d3a009c80781f9007a3a2402b80d71bd6427410f826f1d2a230474c4057817e009c01e8039083e02fc34481f91d12000c73d83471d3a033432b86250cc606946d785df1d3216bc11b4039817e000c1aa802700723c2c01ec1f91d121abc75e840d187100e605f80e700060d5401e8e89007239ec75580c703be097c1298deb00ae3a620efc00301ce312405f8feb27563c34083403da73209746248feb243d00e601e80391d12096c6f5411d85ba045e8d5809f0621032600d88bc817f018c073811f00db403c0368b288123047c08b80911e0901b680790ff1656161c03540038d12039c031900f0cae0d241a6849d037a0704112822d023e0474593800300da05bc0b0911704b20c4a036c063201e1a2407381c10cae0d241a6849d045a2c9c08f941b036e06a413588070bb6009c596806d166619bc5e4814d017d000e59088770cae08d40ef823b1c0a04dc06482730006408c0b684072282107c70641dfa926393c7ae815f1ece467c7678f3103be1c6c7a8423b931609b41388273124a3d0a116ceab1d3a09cc1168e89046a08e64c58dea846b098485d422d84e6039c84e8deb02d642ec12c89091c91089624e80e703f252847448eab1d3a09cc84e8deb02de05ac92c8463020f0ba475940f58e66086a031c063170a018c5af80e701ea2dc48078b230cae08b45c4822505760e040828b0d0a8619ac2c1810717162e042ee8234845b018c5af80f516e20e040738105201e2c8c15d8657045a2e2c87f85d9170e19ac2a08107170208d69808a70845b018c2c18225a1fe2e1a07ac06300d62e1403180f5044a13940319141161908960318a70840f24d453d41ff91824b52031d0ff00c50746624834d03a107d671e8e231c3e34a44a241f3800607e49b48e2f1c7a38ec71b8e39076e3d6a0f5c9ab020a2a620f2c689201e06ca031c2930b2a2b9403190ff146e019414941e1880a40120eac1f107020b2c39c873b0f7e18e20e8ce0f1a55073e0f889da839b3dd402583550656011a031c55900c60a4c95d81c708324a0440041c79f2e0e8478341c584d63fc413140638ab2018c1498657038e26048a08e8d0389071e5988940838b195c6af914103f20d54344900f068e1c2444c41b39f4a23f42ba41b1823e0e4c24583a31d6e218473241afa732487a0d3c7511759068e216814a816f403c87f82a7016e34aa0d0cffb073d066e495897883230c145de418f8cee4f7c19d93dd278a067c7f186a483174ed406084b91dad06262808e251dd5061e1448ff2830b057c0874181841231a20bfc3c31c3105f673b81371c5105361958ec326061a940578121038d052e24392f4826727644f88133151a285a099c9f10266284c0a583af0bb2205c1e89116826704cc1d7814b81ce166c0704133826617844ec8fe913e104ce4f889d90bba04cc32b814b141a198c4d6414b83ae28644ec80e10266039c2c48a1121fe04ec23c84050ace0a4a099c133142d05260828a6e81df12a4270865b0c962ef2073c9c1135226fc077806b01ce272c4e281490de217744528831138e274c46689c8829303d44e640ef9352138c4df89cd00d603bc8a080f58b32009a077c9c101cf2a344e840e38f0a5052013ca7d1686038c0138893065603bc07393ab0b522c640288a1e81cf039c077865709ca477458c40ef81ce038c1958fff112619bc01380ef03da16d4161919f01ea3fac4658c41037a06dc4bc801704c503d601380e301ce224c07781ed0cde16d45d4865317662dac5bd93ab12220f5c4eb8b9681c7038c073c1491771038e071814b165d038e0718b7b01ea2e5c21880e681eb03bc58c865701c62dec27291dd1766273c5b58ba1079603045c540e797762ea458c86571686038c5bd84e523ba2ecc2a18667059a49cc8e38157106e0f1c9e184e707ae00fc30892ad006608549dd90cc81c72eec01380ff01de2d0c58c866705762ea45b58ba10702273c24984490f061e1c3c287cd0e7a4eb40f781f3143e2ecc2a1863f020e108c214842b04f62e5a013cb4314fa03d4272865901de05245dc80e30cde0cac9fd86a5004e04846b0814f02e9038e5c580e3165e03d453e89cf023e03bc5d084e511720aec32c8bbb09de0bcc18c8027172e14149da8e1d0592051c0738e8a82932a345a140e381ea29f40778ba116d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b401a8c0702ce01ba036c071006a0f640f3806d233d01d612283d880e300d403a807309be45040ab8029180e05dc9e18df128d64fe46fa80c51bde01c41d381d6818b3bb40ab8c0727560f5a038c4df02ee0b440cc8d54806b01c432b8103006a03bc06288e881df023426f874f26020964189833d01750316038808f011a031403a807900ee0f6476482591fd603ba062d209048a0b14189833f018903be46e88e311be2444477403581de177437b883111f22374474807500f201cc083895f006a469c1c08db6820f238c03a807900e647dc3ce877107da0e0446f40ef81de041c4bf810b125d041e08180ef11e2023404788e500e201d403b81072412176c12282c5121a174476583131b4e364c76285151d99041e03c8107124618dc49440ef91ca23c401488dd11de03bc47c410b80ea01e403989a312e225748dd91cf2109041e03c8073237603bc3b587970fb5040e0b4806f8cae0de4347404d809a01bc080804d00de040c00184790cae0de45538809020a47d44314103809a01bc00184a910b504061bc8ad680df21bc0388101116a01bc4cc85db048a256a037c8b502020c6402684e3038201e403b832b06520c9419389a711a6199c8cb899f26821774153864700de1afc04692b1072a18ba080c04d038222d48e8899f112e166c4c3404d809a0404081883902020134081896d06f2041c4a18feb10dd041e082849323e9040e0818379020e042c40f8feb1011042e0838379021624cc7f5885e8217000c03c80c109564c4c7f58848820f01e403a91a70f361e040018479241a49f440d837b1029040e4a48825020624dc43183791fd5040e001847900f201cc082939f0f061e1c3b886fd2626231408f8ff7028a0fac4914101809a25ec4af894d000611e403a93130206232433793fb09ce0402081c97f262623244a6800308f201d42798101982620a2026c04d0202195c1bc93011011040600184790cae04041bc930110ca01e4039885310ae0414204837b089250fc1f341018cae04041bc8ee082030de4980885a81930524073404d809a266443784df12f603240f68157007e22cc080899f2682303c3238c7f10d104064d380ef125901364378071086e055c45a8245143e48243f9804d1b9903be03c807300ee472c8dd40c9819203bc19586f510de055c4eb8473238e054418986a5002e04842e58f5881df0de432b807126020c84770884910b6202433793fb09ce3fdc42f40c992f6219432b83792601031e2cf859d00d502fe27393cb1a4d02de1938bb081430cb4242409d9c3238aa04ccd99041231da049d09704d501b601985db0a9e090c0364091a49607ea036c3d50ba9018e12081ec80af066405d402f8602000e87f8002802b00542c4858f14a90056528859b14b5000e01780150126000c1c284191e0e00f607080398b360eba017c015070a0054049900f005e00e480c821b007a4e6490f806d07462504099403da01e1a240318093005e00e41d19019043600f400a85d7000602dc115834d013a410c0488132807b1a2400a8003275635dc4a081d1026500e66318130805f0054001900f00722184097803d1ada3c1c017801b006202642e78219074a07ca01cc0150126000c031900f1e0e04ec0fc85d7026603840f88e89023e2efa00ac0150072015a04ecc39010e121c75c4039a01e000c049801500721a0c33884e50cae3ed404e8219038e3dbc44c409da01e1a24001801500721a0c33884e511723ed409980e1043222641a681f103b100e676f8057002b005476f803880db000c3448c49069a346a01cc0150fc2409200ac09d0126000c05f801500720cd451e806d03e226d2036cf271e420ef40994039802a1a240498003201e00e422f946d03a2312439990ff043500e601c8063201e2184001809d066a02fc0ec806d03e2024c1978931090e2bba036c401201e391201cc4010246403c43080930071005687f900f0142031c05f809d066a0e8434f8fcd0126000c0318689201e07440368a3d026600542418a49072608247a540c79f6a41e2050c0a121fe0792050c0a10006031c03140a1a01e0282063d15b045502fea00809d8126027426e8fc90d0502460488e88813b024c04e865b0ca610c47eb8504813b22846f993b108b9024e04984e1013a36e432d40938126027627181c10d5e189432b81cd0cc5024e344900f021e027416e91ab025e04c424e88d1005e006c0188fdd015a14ec049839f083a0d546b6907d12824da42e781f4813b43fc1d18003013a26dc0328ac4813b031c344810f0006403c624834d017e4e4404e40bf8d12043c05f40c78006165409940bf8006403c0d981d0813b259c7208d1b013902d6a36809f0ca901b60018931147a01941c740398006018c344900f069a1ccc10a839f0455005600a848b13d90056099848718b9000e03180e70072000c0738063201e299c08f801510c2100403687d126d23a22036c003016a29d403180e7201e299c00a82bb00da02fc539818b14ee1f842a18206817f000c036865709ba1cb47d791dd0d6902d600180ef00d900563448003201e299c15d806301ce01b43b68a73016a040c080801514ea395c3718653086a31241a481bb2699005608f866d107e51540c580c10f220d8c360900105a609f40ed80152052156c10740b58eda29cc0738a67023e) (ReplayFast.packedGroup 6 0x34c42a180ab0d310436070806b03e2319c15d8bfd0bba075c69c86670166343c4ab8cf105f205546988ce50a86109c81540b397fa324c2ee80b3233a2b2a059c10d0c8e02cc2ee82a7154e075c2858199012d02ce149810d057a319c33682c30ca2193432386531236139c1d7814d1a322b2c0ab84df13ae0ab401f88b301f602ec14e8217171a02cc69c80cf1a6105361d7800f09b6477469c80e11a6217942a192ad078e275c56541298b3601aa086c2c71926177463f891b2522075c28584fb070a136c5538dc1021a1ffc1a48417095e14f2086c30f021a165a090c0c701c1045e1da820e822b000c32b82a70bba23da069c4ab000502f61618c3e816710dc6e68438812b00a424c405783da2a42011c8fb0439005e195941b002e003c0e081c300ea4fec3ee8056802f01140118017046a0cac9fd81210d49005e0ee80230cb20cac809804521a602cc04a8747017a1a946b08213002d02f6195909b01650256809832b01661ccc0ee8023008a025437a80750cb21a946f38301057a3fd204ac32b022e213a011c02300c301d49fd4023808a12b4195901303ba025433b939d00c20af49ee86bd0046048463981150ae604ec34591d91b190256022832b012a0484053c0750d49025619590131445011633793fb00064c4c2388529069a0cac7ff941b1c26195c0ee812928b6358409086f509ba43bc39981a103fa02f4069800909b2011430080a7047208b476d8236808b19bc00193fb262623441958691029a15642be85491f0a075c2b88f8d008a22647a7809504e60a643958749063e063475a4239a5f64c4c116834d1cf2226211bc26314c9077645d81dc846b11cc258887883bb0774151858a83bb19bc70993130656506c73c86a503ba27a477c8071037a07e450a4017802e0c02116cd77074a3e347c2422b85123f92112c13b054e3fa42ee811d028b0cac4159303028a31ca111c33306560b7ca0d810d1f8d087e6ea82a50a022f4a0a8c1511ba9085e28181592795084e0a2800f09ba4a44416869b0299079e07381e700d5083e1e18e62841718cc6e88266800b00142af855d1e91081e31686a51cfa1a8a102c49b091e359a0fac3010fc507ce63190bc83d335f414985a1170d076e8c281da8307194c493405399062ce42d08ca8801b060c13980530e2200320f3c3c3013907962718aa283bf0a2c7f391d10326029e6e9813a801b003405341db801a1b920ecc1f100d5075602481ec83a30e040f881d50c7618f42ab87c1088d05a61488285069d05469348268820f1a440a88169020e1d1c94e81b105b627920e6c1e92571041e34881b5020d05a63488107036a1a440a881690e8d06d62d08587172506760ce819f212106c63378601042505a6195810282cf0bf494e416580ba375a0b0c4a9000505463ea8106828b404c981411d8c0a0a8431641178c9a282c3b486750656183c3548c7f28dd03a6074936e82171ebc3eb851d0352188414b930280e30cac03885370911041e0eb8102802f005c10584c08207085c688410186da0dd42c040ef827e4862062c7c9253a080c05fc03d00d5026e7a28079840a009a03bc8c1061d01d633780738cea0be2037c329029e025c0ba8177247a0c4a00bc593273a0cc44bb8135002e0434306405b80de016c0398075086226f44eb84b11fa901d60378a5f144a01d4530805b149a290c9fb8a630136063c51c8a5713de10b45e08fa280eb01cc02d86f1137901ce4de805b140601cc1e3806f0136137c4eb8157187a1bd4637407380e608cc518806f14be039c52b91a903e21f2c3db9169142d01ce4f38a571406039c4de8977060201cc2cd8a6080e7177440782a712ea190c13381611fb5016e4de8a2514ae01cc02d807714ae04cc2cc89e72522298202dc06f140607042718a251486026c02d817701060fb43b58797147202fc7d0405b80de026c521805b14ae280c512807514be051c0b280790f3a1dc43e683e50b6e279c30c880714c101e60378a43144a297c7d9842d147101de02d80ff14ae280c0e084e3144a01bc52f8a31070201dc0418177028e01e45218d451ffa50e203cca030382138c03b808302ae05da03bc05b27563c3452b8a2514620e0407f8a03038201d4287806f00ee30c4a3e81111bee37e401b81f1036901de512806f1486026c5228d4480b7295c4f38a0309c607040ba81471a9a020c512806f14be4c24521809b00ee28c47f586f71882016c5304077870236dca1c4075937a01d43dc8797144a01dc07f81f9140601bc52f84e3038235340ba930904c2051c5218feb287228c203bc1f903de280c03a87c30e7a26f40e08d71275a27ba03aca5700de297c0f7922f144a01ce1be8a1680e30cac7e1824511c23f640468313033e3be2037c06f0bb6279a037ca031076279c4de824509420be4036c24508d9016e51c8a5f14c62894521809b1a4e016a026c349039100360268a8d0019013600680c711d100d69ef84c727890036006804d1099003602688f5009a040444f8071006a195c037800d0cde0f64817824500e60c243f9400d80de01b403880350cae01dc00680750fe60c241ec902f15b219cc5e14077806a01c403783d900e7079c7ec92c90b8501be01a807300e201e403b8dfd180e0c2c0a791e7006a01cc03c8c07029e01c42848e0b11f2238c27588e480db)) (q (ReplayFast.packedGroup 6 0x41040878021004a23cc0b28e4104fd016600c806b095200b6748802480334aec25480590032037406c82a9005a456c1cf93ab01be138c8dc40df804a12a477f811b0b324afa016d2bb004a016400c84a901ba3a4200cd2bb00b219bc00c85230d4e1a346a38187067e02ea00cc0250952037c00c802d073e0e1c4388527083a189c34b40df830e19bc05d819b043e3bac81d82b480b324ec0c4866f04c6016406f86a7067e09f206fc00f0a0222c202cd2bb09520624131866f01be01142998529037e1a9c97d810f004a19bc02c82fd11320b540738149048e045a06fc1891682098c33780df0a4e105c353830b1f0e009413192fb00b2226413fc0270b3229da0c4c189257509f605d8daf291106260c485230cde1a9c296852f09c613840078385067e09fa0c4d2bb004a12a449d866f031204542ee83850f520e8c438852701ae1a9c0e9c34315cd062649d92bb03a612a4007866f21d2062413e838504ff0094337887122661f740128871074619bc123827f05ca094a13fc10f004a46d444c82e901ce05240bf8e2884fb011446741d38952040c0468385083a19bc0c481d30c1202ec19e8ffe83a700941d18870812b025465981d304fa32c45ed85dd19322aa4127818b0dee032c657805307960e044888cb909d632ac2a2847921fe07a204ac27d17b6177464c8aa9049e062c04a86f7019632bc65c8053119a009213eccb1196a166c59d41d3996e031e0e980c6807b124c0829004804700f4011427b807a455a05ac03d0169010601e8040801300f40044279807a185213ac03d0edd09ce01e85e284e300f4160426f807a0c8a136c03d23b909ae01e87b284d300f4409425d807a520212dc03d0a61094e01e896884a300f4380424f807a4c02126c03d1159012601e8048849300f41864247807a0bd2121c03d1301090601e8f9c847f00f485d423b807a204211cc03d113908de01e9340846b00f46e4422d807a4792109c03d1b8d083e01e9016840b00f496e41e3807a0dc20efc03d228d076601e910c83af00f41b441cf807a078a0dac03d0ca9063633685b2820f00f434740c7818e2a346588a8d18ae00940838cc1093627f433e830309621232083ca8d17c200f45468ad3004a4d9c2d18cce820700f49b340cb839e040c10280cb020e00940328b9082531bc420c410383be040c6c381df004a16845c74103840a06d46b981d70196000c081802509de10240ef84ab02521bc409480cb0006077c25584e50a0a076445c802508323afc0c68065034d06d601285a11702075c01284090196000c23c85a10206076433284ef0ace4f3c2f087b10e861e345928025040a032c00184790576047c169847704020e442bd81b4840b009407385a1147d077e01e80cb000611e409481d9004a12a40ef89eb145228cc15d866d084a277c3d98a4118e228fa0efc0cb000612a401281df16e616846b241df807a032c094800308f2076401281df0f6607945928b81172a300415d866d18e22e420f2c0650049077e0128065161d077638c802483b3032c98981ce83af287401241cf839e2cf401285951979073e65d8025019604a40e18cbf21fe2cf423c89f9039e014c05f86f081c71094071939e83ab168401241c38b3200920c8c58d004906365e389df023e3072065c18d018e032a0c6ccbb151a032a0c5c03d0cc5032e6c580cb1b1600940c585991b21062e01e8d8b004a30d409493670dee36246b3820513b6016a0aac5a7004903ce19281ed23f641d474682bd12ee4dbc7c9882702a603cc606414d86fe0092099c40b004904a653980250b422baa01ed1290cb20e1401283c5007904361dd802481e30ec401240e187860092060c3b5004902ae09b80e680d735dc1cf403d877e370a01cc49108f5009601280ab007a000c09984a908f200e4989806b01822a5455d8c4b002500e601280ab00722b5a01ec03d004903060f880e0807b07940944025804a00e47f580c0804b0094055803d2626320a01ec03d01c20094055929d00d60bec099810503a2320201ec03d004a02ac9898c8c81832a8c0868025815603c4099800309560a4c05580f1000611e40eb8039222e3fac26e8ac1152a0aec5668abf157229fc060818b158e0f1c29f8025150503c655180f100a61394094c039222e02aa078cc531912075c64a80f101c22f5415d866702521cdc0c6412982aa1e6c3e5814d190e04a4931926706320f1c0a38313110608cc6479277190106363338bd502aa1edc9f081d9087e4eb20aac53f0a86323c014846b004a321c2f083c7274904a6275812881e300f4646803d18c2075c0aa803d158a00f467680ab000611e46968d150cce00e432b93011a1213ac099810501e249f443d880506321df41e381a91f5a2fdc44191d10805055601c8feb007a2b120a6c039106202aa094c4270d3100f6035858901c100e60708039007a2f5205fc191098900f6055868d228204a41d7403981561a3401c9141017d00e603580e1007a2fe42ec8038807b01ac01e80ab0b5e000c23c868d0cae450407081d501561a348a08a8282430704255410da62602ae09082c70156324c9b788a70156324c4bb813526de0c9415e891b0167077c81f82f881572ff42ee80ab19e23fac56540ab83ae34e40598d0f021a34642758bfd19260a9c63382bb0cce038421382f902aa) (ReplayFast.packedGroup 6 0x9ba011c05100d6008c487821a80470144035857e801301442ee811d0046192c33b80088047008c2ee811d108a014403580cd040e00d43138fa526ca0992011c23700a201ac00784df0de201d40c7802280a301440078c6280a3003c80c806b00fe03e406e80cf0de6014417c802500d60e8c039800f04a2479a028c2370bba003c61580d7168249ac04980db004a01ac1d1805100e701cc55640dd823225bc06e8dda81f3005c6ba9302819f003c6ef40b382ba3ea407c80b280ff003c03e807f2292033c4228dde82a308a471740e9821e032472840b38aa206d2054c20f043902460e7809080e740c41da896680d71d1c195860100d64c2c054406b80d6073403985dd1aea02a6059818680e71d1c95c806b1af61804315406b8c02003c054841b0c56452400787470bba0cac6ef400f8016003c0bf800b00d500e603a86a6801f002c074807300ea002c00780cb00720f2c0c481510d46139c25d879b0f3a1e043b8802503360f9417c83c118b242040b2415180160542039c00b00e6054630082f880e7002c4ab85dd030e46bc005807281d317f40078c1f00ea1a9419e8afb05f1025e204802480bb0b145eb405184aa07ec028805c80d717740c5806115a901a62ee83da80c31774030806580324a1c153813b1fd2082c20b828f017606ec04b406181d20094014805b0966252c0358069021e0194030837f0bed01ae074805b004a00a4153806b019601940b9806102a21344a2081ef12b200e2074c6f701d20a9c2ee8633054e05f406d8c4282fb0a9c0fa823681d308dc4bb936f064a08f48e880e903261fd2063c907019500e601c817c8053031c014419d818e2d1202bc0c700ad016e063805a8337031c27d4189818e18d20c3c0c717d105fe0638c0882fb031c66b4173818e2e8a0b2c0c7183105460638b6c80c7031c58d4061818e2df201cc0c71aa6018c065816502a200646ce80611b66481c01c805b02e636c420681a31b0505ce063805b1aa605940a880190de235bc014810503a22ed201cc0c715fe031c63e805b26de051c1928165003209d46ce80c700c6032c6d880611b66360c01c8753180606b40d585eb0bda076a031c0c715fe031c0b2815700d6018426f88b3003244544cd87ff00c60be20a8c0c715fd052e2c3802480c3031c0308afe806b19dc19d8ab106721d1c15e8311046e228401a827102b901860a5815109c6059411b806082cb031c62641518296018406381ed114a335a0a5c0c7001e07b426f8157049e335c00b8c4102ed018606380610316335c00c85de80c3031c6d88d9d00c2354c20680cb1b0610b4273818f18fa052c02d4061818e018466b41498862032a0a2c8c104321c24a1b40cd8bfa4524103400d819a0032080c40f0049018e0ab803f0b7a179c03183130c9a19ec10a810107ad046e68280ca81d34dbc26e8d71032603a208bcd3b0195045638a81b48227093c065411189a6032a085c2d10195037e0cb892b200d0366022891e816719bc94e81b10e8e180414882db0482094c1238840811b0dec012405d84ce0c2c0b940399b664f8c6c1401980ba000c0e084e3004a05841c280190072023411b841c80bb138c11b82c680731bac01c8161058d00e60e08d4d13ba044400e803900ba391419286e680bb017417484e325021bac0e0817708fa09cc0a8889880bb4a0437584e3038205dc23e89dd0072000c0968d4d27560e7c01283850032149c0888037003a09cc05982fb1c8a01740e2907480bb01742bd820281673b947008f77266a44ba01cc6eb058d00a6622802901be036477d8d7f016636546688dad17d63a1c3cf879910061ebc57c9073110e1bdc18c85e10072147a059c0b319a1037e6bf8cd1026a31e415d802901be02ce0598af881bf032c2ed824501b236b43328d9501be17842e983c71f6e14fc48040df885a221c60187fd028e1e646ad900a81b33344622898901b2085c00b8dd52605036606c8d9501be2624038832b1b56353c20682f90cea0b7c35284e70bc2042c3cc8e8681bf089462240cf86560c4a014caf919a231140598d9500d6016c014843102261bd4067402980b6037c26f8157238e275c014803f116603ec6b540df8166365426f8989252235fc2438157238e00fc06788b31f8102ce27181c100de02cc38b89891ba902ce66880df09c6041c66884e3131204546d5824326de0c944bb82bd114e02ca08ac617026a177a06fc4e31eda041a067cdab1a9e10346d680291b52033c6bf40d984460be2035c5dd049d016602c82111b5501669898cce8033006495884a901b10066254800b0a4621c487e839f06de03644eb93ab0b6205d2005c0250016037c438805901be4aec03585290a02002c2548019073e44cc019801f06de4eac97d866f03ee04548da82411ffd0456012889901ce0ba40bf817c80b3037c005802510e23b8c0c3806b0a0202ec06a80df257614a40058025095221c41cf8031275601640b980d881bf4aec254838481b3043c77f92bf0b420322035d3c50cde4fec573400ba576006433785270d4e1a5c0058f53028a4f14573400b8656002a02cc00f033a3a9c9ae4019a57612a400c80590a6614b40ec8ce100b2149c254802500d64afc2cc858702364ae456e406b80b2149c33786a7004201ac08a841703a501ae33780590a4e1a9c00c84a925f6))) (q (q (ReplayFast.packedGroup 6 0x329c0c340b5805201cc342931301f6229c46880b503f60dd467a404d813a06ec0ec401780524c4c0e9813901f600a409c800326261a140e9816100aa01341a687330342038400b80d9036a047c00282370c6200e44d0857d0c9e08e208fc8c1036e0812002ca890af600140e381c503d2047c74d8e93044e3b0209cc029222e00a402a81a12626058420c90190c4604e42bd818683eb061c20c41d390c251b423041398052086c102864f25c501de09a8f1e80ab00a40e9807709ca4c4c45c805501f704d407080fa822f083c72240fb9d623bc409c80e7045208bc1188f471e3e406c7af40778052011401481f526260d24a0d80030d02015408b80fb1342045432780770af903ee014811702c203ec125800300aa43f40ff85cd03f507fe014800303ea1a04989805509ca057c230874b0c9e194c0ff93ec83f707dc07081351f2212dc76a41f781c2076208bc3a30052058407d81f703f503ee014805502c203ec08b41fb805201540b0824b036a066e0cd86f102c907d601481d300aa4a740edc3a303b9076609a8f9483a700a40b081f6836b06d408680f11f1d06d67ca80251f31015601484e5222e00a40fa800303a61a04989844d00aa151c0da915b134101569cb81d900aa177a08cc10102662d8a02ac0290006139422681d30d0202440fa81db2626115c8b6915b1342084c047805504c608f408c41f783b210620fac0290006074c340844d262608ec0ed84e5012222640ec807883b700a40e9800308ae13941a68de283b300a40b086f083a700a494e83a102c204a40dfc0c1037d073e03f8310839b4a7401441c79492297427781e8837706ec51d8a4e837713cc0dd41c583d231d42778c7a837f03847bc41bd82be07220ddc4eb1469020601480030bfd01f603e8080836f194c61441b19b9a09a207dc14900e6057c0de810b019e06b407d40638292018a0d6c0b90a1506ae1c081a387960f9490085b680c301843c1419f811a41bc840406b8bb64a2c035419d889e057c0108062826f3a0c09b8e32833707a4279888c824f04340788f70818705540e181a681173f64a0d81271b4a2b64122830f058a0c4c44180ad011624f40618dcc833301fc06541939ed200947b5418f832624f20c4c0c11cc504f6751813d1f0103ce0cc80f282e73dcc0128f7881030204067415da782032a08cc1b70ec1044641086b2817b505c272807f0292033c05e8c33018630b203dc07b11fd035612c927081430c5418981a5132100860108f7c810b01fc03a80da80e3286c516405b8bba0192003c0070222011e064802f83aa4afa003c0ff02ba001c0e084e31a9a43a429c400781fe070427181751a9a001c06a93f1005e002c023402f838203fc6a6800701aa0d5c180801902ba4a04038400781fe0704271817502ba021400388a700b6389c00c928100e20c02003c1c11a9a138c00384e3005e149c0e08175114e4a046c980191a9a0d1c17d8681229e028444c81e681431c24120829104a6193c12392e2810b03fc0ae81c109c605d400c8d4d06aa209c158819f00fe02146f48118805f070401783551a9a1abc0e084e302ea067c06b827700062352017cd4d0d5e035c94080a1005e09da0aec0ff0382138c0ba815d033e00241ce415d89c6070429c81df0382138c29c841725023aba003c357020e035412f80068223058401440fd81c2030477a4055966205ea010cf83096e3b4200ec02902ba19c45de812922b600a400e815d0ce2008402a8003262611344d0939704250156014815d0ce22ef420c802902ba19c45de80090d06028c9f7845327f201540678dd900c50156014815d0ce22ef402a8c63272e24f202ac02902ba19c45de8c63005205743388bbd00121a0c051915b08ae11e49f7801d080a008402a813101fa15f4100811080ab08b41c4401d805205743388bbd08321a0c0518453003a4c4c11b8dde803b00a40ae8671177a10648ad929d2032013c02a801d042a0bf42bd88070c4e188c44c8feb14c9044608889b9136226cca0389ae822302540888a9b152e501c54f4111857606343a2878f28aa110c578402980520b1a031c073022101863b883e4805300a40ea819d00520754030806282bb05cc0ae818782fe061c0a586f114f1061e3788a7682ff055c0ea86f115e505f60ea8da282e7057420c41658322055c013415d85f202fe0b080be82b712bc547868482b306649af4025875600920abc595004904d61df8024824b125c012411d8726009208cc4b50a1903e625a843a81e712d428440dd896a0f62065c4d50195036e26b80ca819f136406540cd82b2032a061c3d3019502ce28180ca8127056c065407f82ae032a03ac4df019501ce26e80ca80e304d4079406f8012379a035c00900e1015e0db806e8087010c061405180162612025d14100c10106346804a8073002447340239dde0092007c8eb027e08bc70840098012008c2ee88450c66369419f800f0a0600e2007c023001201ac007818f0276279417c4035838e0092011c023001e0024337812500ad008e0358023006a010434680170499010617e868505f100d60078009024a377c0048633121e049419593ff27f60aaca0d8fbc8047003c004812503da19dc19d93c525be0ce4020400980d6003c0288009004619dc605916506760af42c893c5062207b419c80b3099a) (ReplayFast.packedGroup 6 0x14003810f009600bc71b4015a6d2001e02581e50052004402a81c10032001c02582fb000a0e140fc808700e238dc9d58015018208a41cf8e451e05012e014803f000611e400280e7004e002402b806516ba2dbc082806d16c62c2409d8067009501965368057807e009c02b806500d602245328fe90bba0a9c10585e10466026c6f28fbe813729dc044c02900da019403580e700ae041401f80270012000c23c808902763fa402584050bc201d41e581ab10f62e742758bac811301b403281ec80db00a401f8027000611e402d8a6500922c4a032c03f004e1764036818b00ca2992036c03f004e02240368a64811300a4008803f004e17640738057020a002400182fb08f2044c80187870e7a026c588809d01124eb4599409d8052000c23c80e700ae041404b9004813700fc013806d908a03aa035c02900ae039c082803f004e00240018479176e2e9c53d8b17009208dc09d8b9f00cf078403a4057800a2c2c002803f004e015c5bc8b7702763fa42ee84050bc229bc08982e90345015e0028b0b000a00fc013888501d500fe0aa803f000a070c5bb403f807e015c08280e7000a166c95f403f8136015c0038105148e2884206806701fe00fc0358427013a294a035c029105e000c23c85db048a01ac2508a5900da13ac4358a50807f00fc089409d8052103400180110d0211e41e593f723fa50f452c403f8d1a004403f803f02ea05e4329825925a9026e02b81050b36039a033c057020a019c0734057805200ec04d8031000611e402b8a9302aa1dfc3d781c30052006430b800300221a0423c8b9d16ca21b427393fb034d026e014801105f6026c15d8a670b362a7204dc029000611e4018803b00ae2a4c3c3873d0efa1cfc165802900220bec04d809d14ce29dc2a980e2813b00a400882fb0b362a74110818c80af109402b809b94e2166c5714057884e108c01fc07500fa01fc02b803f116602ea033c59b13c100ee0aa948b162500c60aa80e6802300a498981cd006200140088add0192001c0f5809b0075004600880670062001408781cd0746394c08e8a788137073401880f50135019e033803103ca26c2008c029006207340f2931300223d6c00040678062073453c80310322009c5328031000a043c06489750bba0a9c0338997032e0a3412d80df1caa476408680e880f30e8c03c409b82d2086a03ccf19004a3c5a037c4e709d601a603a8198806300a4037803080ab00a400280d2806300a40028003006200642554031805200141c2835700623c2c1a98e9700060774255839f2756460a022c3a503b900c601480050062011402a81c128cd0156002838512ea07e402a8f16808b00c4002800903de0114044807906a60d5c85082870556026c55e806909d630e427181df2745026e014807906ae00141c2929d022618a40ed4079805201be0028121000501a61c28f7700ab07941744031800a0e1403880e700623c5c04380458bba25d411f8806806300a494e81f90cf20a9c998401781e2394a00ac00528c9003e1178150800b00a400a800300621a0417d8005089a01540b0800f0e66456c11581170af5003e014800300620bec00b8005272e04bc2298681089a0244034813b08ae081402281e7001e05540ea8a54808b00a40018031002e01a409d80150d0200142298055034201148bd40698052005c0b08068802f001400e802900620bec5cd8029000a000c018868105f6113402a8161002e0d34399827b040a285200bc029000a000c22b801703cd00e6070809c802f07940ea89e0802b001400e8029000a000c22680310d02005c037827b05f602a477b845700aa058400a889903ce1ccc01c401580de005c0048b53002901be0148003000a1134018868105f6005c0548ef70012114c22b8161150e10640228edf03ce22641a3829f00dd005e01481610136005c034c0690831005e014809b00060014018868105f6113409d823b1dbe005c44c8078802f00a4001803105f6026c0029397025e04ec22b8161069a005c0f3409b8052000c002803105f6115c0b0809b016a02dc1a68b53272e04bc0bf81e6816f00a40018005089a00c4340809b05f602e410d80b504f600e205ac02902c2318a04dc005003a00560148003000a00c40fc82fb036604c422b805502c2026c4b081e7001e05fc00a409b805200c40fc82fb036601540b080b70073226401c807880d300a4001800508a608da018c005003a00a4002929d074206fa00bc165018605f2002c02900064c4c02a8161000a192c33786710d02031400b807308aa3784008824b03f23d140738137262202242758c38802f118420087d1030e086404d400580521a140b0800300aa4c4c00b868d089601cc034834d03e61ccc24e80d9008a18cc102803101c200140da4031a1fa0e7c0fd8031031d01a60148003002e112c0b080552626045c05a841901f60e7c20d801f1aee34f406b8069142903ee01493130006005c0b0844b00aa045c05a8c6300e61a3469e841b01f6035c49e880d2732285207dc029002e01cc00193130896058408b80b501f6318c09884190012101469e841b1a3a035c2f0811f030e04e49f68547041904e6014800308aa015409c81d50bde26d209cc02900aa0584001847914ea159c538411f8066007c1bb8d4b0a9a01a49e840fb80524c4c0b0841901ba)) (q (ReplayFast.packedGroup 6 0x17942dc87cf016e1ed4037851a8047000401680c9000a0af40058137031e008c34684e500ea058c07992ed2412037c06e8d77226a07ea011c12d005a12ac000812d005a03241368005057a04e403f80dd001603cc0c782370c22054c021818d020e04dc0868559006602c401f824703ae08d401b802302aa075402c40238032008c0128070808705ac072816f027101062758b60805b04340168135027900b6007802c806702c4230402b80ce07ea012c1850047072c0608e091ec6010c7cf402191320152005c12f001612ac019802b0046002c004844d08ae114c8ad8021113202e40c1808f004900ce01581130066113422980908067002c255402b8016002420c800b0956006c1d1839f086608b2012c15502bd008e02880888043000416d8279014d007e00280008037038403b400182fa2e6c00040178202025c06c400d80ea08da000c1cd002e0034000801b00aa048437b8237070a0ba400f8ee902e24cd490c8dfe803f3a840558e508037003400b8001003607e437b8160803700347a2821b043240640198fb50089000620c802100360514000401b8036007c02581010302352200fc0271aa20824635401b812e04cc04c8026802f073400b800d003602bc10d8023004a007c011c121002e073400d80af04360004056800d01920024756813f0056389c01181f90bba0aa4045810717e60464106402b8242115c3f080790442022200dc1cd002e00340c3801a8047008c00680c91c4e3d140734023839a051200dc1cd001a005c064801b0242048c22b83a500450096090812308ae1f841cf81dd24922f3c04440238842077200fc00d0192006e7138419140e008200bc161001b0484006809502b500361d18121012a0034023810f1c2e394c00b80210a4e39642378086801b003409080950709003600681dd024202540ad83a2801b062c00d812109c6025400585270a6604ac00f800d0326008c09f805f28ca1f449088bce8047002c09085330316138c0ba817b029e032c01582911b363d1200fc39f003e4eac015817a801b002c01181e5004a3d5c7bd800d010e13d40614025804a3d547bb83ff0019006e020801b00410106020812101ce002c00c85270a66264c1b080870d26062c2798495010a01ac31185c12071006e020800b024202540a0805728ca4eac656801b024d015e020812101ce002c00c84e31c4e14a4988808709e60192020c00b00320484073809500ae04fc020802100b64ac46e2805d024e4c442798086824f048404a93ab179a0e7c09340418016062c09f8121012a015c07380190a66017c1b0804100fe13cc586411982a205fa025c11908320082009c04b0025061627484f30025059e0108185023e00840148005030a01b422b8077026b0af41234077826a01da014c029095600840c2811e80ef03047c54029810201b418b808100da02540d78077045e020404a82e90102025403693ab01820e7c7c5400b801600a2001c00302ce00a20c7c00319e50636001901481cb000c07241898be600a2058c029000602c20c2c0030609028e05180288307000c813412b800604aa0bfc00313f505f6987802882f3000c2b54173800628020b4c0031bbd05960018be280a301440144161a8ce00a20afc003156505765de802882a3000c444414380062ada0a0c0030eb904fe0018450827b00a40018ae68277000c4f141398006509209bc003282d04c69f78028825f4aec014412da1fe00a2090c6890051047e3418028822f1a0401441138ce600a2086c671005103ee0018ca481ef000c55540f58006330a078c003199903b60018aae81d7000c64d40e980063282071c003166d036e0018c9e81b3000c65140d78006327206ac0031559034e0018cce81a3000c66040cb80060d12064c0030391031e00189f2818b000c4fe40c38006281205fc003198902f600189fe8177000c66540b980060aba05bc003167d02d60018be08153000c66340a58006336a050c00319a502760018cd88137000c66a4095895200a2047c17b020e023c4c74089800629a2043c003012901c62758b8280db01b48ad818880db04d472f40538006014a035c07f0625019e00181bc80cb01fc0ae405b8006138c02b807f0a72032c0dc818280af000c22884e3034a14a448a805700ba28ba02bc0031ccd01560018b048043000c0e683a31ef2008402a811d13fd015600189f70043015c052813d004243f418b8172804300a402a8ee700ae029409e8ee900b612a429481850042036a02dc00300aa3b9c02b80a5027a3ba425581c9089e06740af8159019d015e001802900aa3b9c0ca88a71f4e04b472a80f702823e0402b84a903921394a04405780aa3b9c25585290a5e032c01090fd1fba05ca02ac143027e39c47c08e5501a203b40ee909921fa229c010810b27560e7a025c10116fd00fe001802909ca19c41308091089e02c40bd402f800602f40f6401980062d1a00ac00300fe031c0d680a1144e0352009c003199100460018a80801f02fc014400780062a92002c2fd000700a4002800f000e00540088002800f00a400780050006001c008c05b0955001e0148007007e0044025800305f611e44dd8aa115ee07c40a68012802b0014003803f15bd003e09a81f9000a005400c838d005200440028007021e012c17d802f001e08c483c8e308033) (q (ReplayFast.packedGroup 5 0x2404d80ed017a00f400681648017002c01580a08017031400280d7016a000400480bb014603c40298125020a035400085dd00a600341e591f303160342004c001029600540298017003e002c06280a101ae0024069800d0206034404b803c802f052c06a4015829602d2009c52d046d003e27594608013185c002c005006205cc002c001000a04140294005800a009c069800100a6074406c40058002003c00f8113023e014c0438009273e1e0c3be87711f5a1e5c00980050075004e044859b01a90016043800104d61994029800501d20af42fa811b07d1001600084e30266023401483ef0a66020c0839271028e3014002400f8002005c20c8028801300ac05281550031001603f807502ed000601b800509ca00240ba8109000100260a9800180020af400f40018002043408f815d026e13940028013022a115c75482128003003c1d18081001200140fa801b08ae00ac1258033037600e401180011ce9002600e8063002a01cc004802102460f5c12184188043004c23093f904860622004c01d00c611640858093002a004c039807d000a006c07e80350042115c453808701da00e408e803f008200bc0048a06808301b4703815701dd00fe1b38013009e06c49fc402f806a00740318459000a00540a1810b114e006c22b8039023200ca00ec01d019a00ac285401d80e6004c0678015002230bc0fe401580e600140098feb00d200bc03f801502ee0444059807a800b004c002803f09ca007404a81290746006c22b804100d201fc09d4041805600fc00e8095025200141d18159033600ca00ec03f09ca004c00e403f802600fc020801d803a116a020c095019100fe27080c88027192c329813102ba004c00280c904ba04a400d4013802600da012c2470035004e0a4864b02ba00ac125811f0896113c09886f1025205e4026801303ee13ac0128185026635e200bc01701d604cc0544037805a0352019c0c101c23e62016c1d5011100ae005801e804b010469f4001813e0002011c2dd0001008608b8000803b007401a8005825a17340008005000200b40118025031e491c06481f902c60af418882db00410096000801f021a009401582d703c6075c00d402b8a92007c005812d005a04342be8a2722b60dbc1b684ab08c200ac0314025804a000401181f9005a063c9238020804b000400f82d705b6008c01680c9021a00940f6830f0622010c0e785470492054c05880f8804b000416b82db005a019c1884023800204b401680c9031e11e408681a9000a002c15e802301fe05b4033816704da08dc08392ed062a060c30882db0466095c2bc88990c9e14fc00c802716d2) (ReplayFast.packedGroup 3 0x1c002800100060024008800d025a011c00980288013002c024800100a6002400740038002014c0048003001f11e4092812d0179000e0008405070a002c024800d021a000c15e8024801b002407640078002002c029814d00120014007801520de025c06d80a301d2001c0b4800100a6003407181f110cd00560ea80b6801f00040058053029a002400780f501d604b40518479017e05a407b800d00c24202007c00b00560054051800f00020054051805301f6001c063803d001a05a2007c1690002014c0a680150146003c006802c801f0004029906f033e1e0c3b883e5001e027200ac00100a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32668 : (runProg 6 (evenMask 217) (s32668,get4 s32668 0) p32668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h52 h64 h76 h84 h90 h93 h100 h102 h103 h107 h114 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32668 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R (R Z4835 u32 32) u76 76),Z917,Z917⟩,⟨(R u7 Z1996 7),(R (R (R Z5259 u22 22) u102 102) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2856,(R Z6994 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4147 u84 84) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2246,(R (R (R Z5587 u32 32) u100 100) u102 102),Z2246,Z2246⟩,⟨Z3107,Z7204,Z3107,Z3107⟩⟩,⟨⟨(R u26 Z443 26),(R (R Z4480 u100 100) u107 107),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5053 u14 14),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2437,(R (R Z5678 u100 100) u107 107),Z2437,Z2437⟩,⟨Z3443,(R Z7491 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z710 7),(R Z4675 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,(R (R Z5157 u84 84) u107 107),Z1729,Z1729⟩,⟨Z2665,(R (R Z5806 u107 107) u114 114),Z2665,Z2665⟩,⟨Z3710,(R Z7759 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4014 u76 76) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R (R (R Z4853 u76 76) u102 102) u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R (R Z5279 u22 22) u107 107) u114 114),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7064,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4207 u22 22) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1212,(R Z4963 u14 14),Z1212,Z1212⟩,⟨Z2262,(R (R Z5604 u32 32) u102 102),Z2262,Z2262⟩,⟨Z3257,(R Z7249 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z509,(R (R Z4518 u102 102) u107 107),Z509,Z509⟩,⟨(R Z1578 u32 32),(R (R Z5091 u84 84) u102 102),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5695 u100 100) u114 114),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3506,Z7543,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z748 71),Z4724,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5175 u84 84),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u52 Z2682 52),Z5852,(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4052 u14 14) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1054 93),(R Z4879 u76 76),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2151,(R (R Z5299 u22 22) u114 114),Z2151,Z2151⟩,⟨(R u121 Z2949 121),Z7096,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4334 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R (R Z4995 u14 14) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5632 u32 32) u114 114),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3339,Z7286,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z561 4),Z4575,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1597,(R (R (R Z5121 u32 32) u84 84) u114 114),Z1597,Z1597⟩,⟨(R u57 Z2509 57),(R (R Z5723 u102 102) u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,(R Z7596 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z800,(R (R (R Z4755 u32 32) u76 76) u84 84),Z800,Z800⟩,⟨(R u52 Z1835 52),(R (R Z5211 u22 22) u102 102),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2748,(R Z6538 u28 28),Z2748,Z2748⟩,Z3782⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4090 u14 14),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1121,(R Z4901 u76 76),Z1121,Z1121⟩,⟨Z2187,(R Z5449 u100 100),Z2187,Z2187⟩,⟨(R u57 Z3022 57),Z7148,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,(R (R Z4435 u32 32) u107 107),Z387,Z387⟩,⟨Z1376,(R Z5019 u14 14),Z1376,Z1376⟩,⟨(R u126 Z2386 126),(R (R Z5659 u100 100) u102 102),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,Z7420,Z3385,Z3385⟩⟩,⟨⟨Z680,(R Z4627 u114 114),Z680,Z680⟩,⟨(R u1 Z1675 1),(R (R Z5140 u84 84) u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u52 Z2623 52),(R Z5757 u107 107),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3649,Z7713,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4778 u22 22) u76 76) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,(R (R (R Z5241 u22 22) u32 32) u114 114),Z1931,Z1931⟩,⟨Z2825,Z6898,Z2825,Z2825⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3975 u14 14) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R (R Z4839 u76 76) u100 100),Z926,Z926⟩,⟨Z2041,(R (R Z5266 u22 22) u102 102),Z2041,Z2041⟩,⟨Z2864,Z7019,Z2864,Z2864⟩⟩,⟨⟨(R Z270 u22 22),(R Z4158 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u71 Z1165 71),(R (R (R Z4928 u14 14) u22 22) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2250,(R (R Z5591 u32 32) u100 100),Z2250,Z2250⟩,⟨(R (R Z3123 u116 116) u128 128),Z7211,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z473,(R (R Z4491 u100 100) u114 114),Z473,Z473⟩,⟨(R u93 Z1485 93),(R (R (R Z5062 u22 22) u84 84) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2451 u103 103),(R Z5682 u100 100),(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3449,Z7498,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z719 7),(R Z4688 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R Z5161 u84 84) u107 107),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u52 Z2670 52),Z5821,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3716,Z7777,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4023 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u52 (R u4 Z980 4) 52),(R Z4860 u76 76),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u57 Z2091 57),(R (R Z5284 u22 22) u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2920,Z7074,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z318 71),(R Z4227 u22 22),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1224,(R (R (R Z4982 u14 14) u32 32) u107 107),Z1224,Z1224⟩,⟨Z2280,(R (R Z5611 u32 32) u114 114),Z2280,Z2280⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7256 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4539 u102 102),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u93 Z1582 93),(R (R Z5096 u84 84) u114 114),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2487,(R Z5699 u100 100),Z2487,Z2487⟩,⟨Z3524,Z7565,Z3524,Z3524⟩⟩,⟨⟨Z758,(R (R (R Z4733 u14 14) u76 76) u84 84),Z758,Z758⟩,⟨Z1820,(R (R Z5180 u84 84) u114 114),Z1820,Z1820⟩,⟨(R u52 Z2686 52),(R Z5858 u114 114),(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4063 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1064 93),(R Z4884 u76 76),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5305 u22 22),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),Z7114,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4343,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R Z4999 u14 14) u100 100),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2330,(R Z5637 u32 32),Z2330,Z2330⟩,⟨Z3353,Z7337,Z3353,Z3353⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4591 u107 107),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1638,(R (R (R Z5127 u84 84) u100 100) u102 102),Z1638,Z1638⟩,⟨(R u121 Z2547 121),(R Z5733 u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3606,Z7613,Z3606,Z3606⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4760 u76 76) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1873,(R Z5215 u22 22),Z1873,Z1873⟩,⟨Z2758,Z6886,Z2758,Z2758⟩,Z3803⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R (R Z4100 u14 14) u114 114),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R Z1127 u94 94),(R (R (R Z4908 u14 14) u32 32) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2198,(R Z5457 u102 102),Z2198,Z2198⟩,⟨(R u57 Z3032 57),Z7159,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4447 u32 32) u114 114),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1384,(R (R Z5028 u14 14) u107 107),Z1384,Z1384⟩,⟨Z2402,(R Z5665 u100 100),Z2402,Z2402⟩,⟨Z3412,(R Z7449 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z687,Z4635,Z687,Z687⟩,⟨(R u65 Z1694 65),(R (R Z5144 u84 84) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2651,(R Z5768 u114 114),Z2651,Z2651⟩,⟨Z3670,(R Z7733 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4783 u22 22) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1947 u54 54),(R (R Z5245 u22 22) u32 32),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2832,Z6912,Z2832,Z2832⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3998 u32 32) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z942 u3 3),(R (R Z4844 u76 76) u100 100),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z2052,(R Z5270 u22 22),Z2052,Z2052⟩,⟨(R Z2875 u103 103),Z7039,(R Z2875 u103 103),(R Z2875 u103 103)⟩⟩,⟨⟨Z294,(R Z4170 u84 84),Z294,Z294⟩,⟨(R u71 Z1172 71),(R (R Z4935 u14 14) u22 22),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2254,(R (R Z5595 u32 32) u100 100),Z2254,Z2254⟩,⟨Z3211,Z7220,Z3211,Z3211⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4499 u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5066 u22 22) u84 84),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2459,(R Z5686 u100 100),Z2459,Z2459⟩,⟨Z3472,Z7518,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z725 7),Z4703,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R (R Z5166 u84 84) u114 114),Z1765,Z1765⟩,⟨(R u52 Z2674 52),Z5835,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3724,Z7803,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4030 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 (R u4 Z989 4) 52),(R Z4866 u76 76),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u121 Z2115 121),(R Z5288 u22 22),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7084,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4243 u22 22),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1231 u84 84),(R (R Z4987 u14 14) u32 32),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z5619 u32 32) u107 107) u114 114),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3321,Z7267,Z3321,Z3321⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4554 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1586,(R Z5100 u84 84),Z1586,Z1586⟩,⟨Z2495,(R Z5703 u100 100),Z2495,Z2495⟩,⟨Z3550,Z7584,Z3550,Z3550⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4742 u14 14) u76 76) u107 107),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u4 Z1825 4),(R Z5185 u84 84),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2731,Z5869,Z2731,Z2731⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4074 u14 14) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,(R (R Z4889 u76 76) u114 114),Z1105,Z1105⟩,⟨Z2171,(R Z5312 u22 22),Z2171,Z2171⟩,⟨(R u121 Z2962 121),(R Z7129 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4362,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5006 u14 14) u102 102) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2339,(R (R Z5641 u32 32) u114 114),Z2339,Z2339⟩,⟨Z3372,(R Z7357 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z629,(R Z4603 u107 107),Z629,Z629⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R (R Z5132 u84 84) u100 100) u114 114),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2556 u114 114),(R Z5744 u102 102),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3612,Z7639,Z3612,Z3612⟩⟩,⟨⟨Z811,(R (R Z4766 u76 76) u84 84),Z811,Z811⟩,⟨Z1897,(R Z5220 u22 22),Z1897,Z1897⟩,⟨(R Z2767 u125 125),Z6890,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3823⟩⟩,⟨⟨⟨Z194,(R Z4116 u14 14),Z194,Z194⟩,⟨(R u7 Z1135 7),(R (R (R Z4912 u14 14) u84 84) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2210,(R (R Z5475 u107 107) u114 114),Z2210,Z2210⟩,⟨(R u121 Z3046 121),Z7189,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4459 u32 32),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,(R Z5041 u14 14),Z1389,Z1389⟩,⟨Z2408,(R Z5670 u100 100),Z2408,Z2408⟩,⟨Z3424,Z7463,Z3424,Z3424⟩⟩,⟨⟨Z696,Z4647,Z696,Z696⟩,⟨(R u65 Z1701 65),(R (R Z5148 u84 84) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2657,Z5785,Z2657,Z2657⟩,⟨Z3675,(R Z7741 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u26 Z879 26),(R (R (R Z4826 u32 32) u76 76) u100 100),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u7 Z1981 7),(R (R (R Z5249 u22 22) u100 100) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2838,Z6925,Z2838,Z2838⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4006 u76 76) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R (R Z4848 u76 76) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R Z5275 u22 22),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R u52 Z2884 52),Z7048,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4184 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4956 u14 14),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2258,(R (R (R Z5599 u32 32) u102 102) u107 107),Z2258,Z2258⟩,⟨(R (R Z3234 u61 61) u64 64),Z7234,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z497,(R Z4507 u100 100),Z497,Z497⟩,⟨Z1553,(R (R Z5070 u22 22) u84 84),Z1553,Z1553⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5691 u100 100),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3500,(R Z7524 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z740 71),Z4715,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1788 u3 3),(R Z5170 u84 84),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u52 Z2678 52),Z5844,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3735,Z7824,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4043 u76 76),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R Z4874 u76 76) u107 107),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨(R u121 Z2128 121),(R (R Z5292 u22 22) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2945 57),Z7088,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4318 u32 32),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,(R (R (R Z4991 u14 14) u100 100) u102 102),Z1235,Z1235⟩,⟨Z2313,(R (R Z5624 u32 32) u107 107),Z2313,Z2313⟩,⟨Z3326,Z7275,Z3326,Z3326⟩⟩,⟨⟨(R u4 Z551 4),Z4562,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u93 Z1591 93),(R (R Z5117 u32 32) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2504 u128 128),(R Z5707 u100 100),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3568,(R Z7591 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z788,(R (R Z4747 u14 14) u76 76),Z788,Z788⟩,⟨(R u52 Z1830 52),(R Z5190 u84 84),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6258,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4082 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1112,(R (R Z4893 u76 76) u114 114),Z1112,Z1112⟩,⟨Z2180,(R (R Z5443 u100 100) u102 102),Z2180,Z2180⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7134 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4423 u32 32) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1370,(R (R Z5011 u14 14) u102 102),Z1370,Z1370⟩,⟨(R Z2346 u125 125),(R Z5649 u32 32),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3378,Z7402,Z3378,Z3378⟩⟩,⟨⟨(R u93 Z641 93),(R Z4615 u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1659,(R (R Z5136 u84 84) u100 100),Z1659,Z1659⟩,⟨Z2613,(R Z5752 u102 102),Z2613,Z2613⟩,⟨Z3642,(R Z7693 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4772 u22 22) u76 76) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1921 u102 102) u103 103),(R (R Z5237 u22 22) u32 32),(R (R Z1921 u102 102) u103 103),(R (R Z1921 u102 102) u103 103)⟩,⟨(R u126 Z2800 126),Z6894,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4138 u32 32) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z4916 u14 14) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2242,(R Z5497 u114 114),Z2242,Z2242⟩,⟨(R u121 Z3059 121),Z7197,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4467 u32 32),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,(R (R Z5045 u14 14) u114 114),Z1393,Z1393⟩,⟨Z2425,(R (R (R Z5674 u100 100) u107 107) u114 114),Z2425,Z2425⟩,⟨Z3430,Z7475,Z3430,Z3430⟩⟩,⟨⟨(R Z703 u94 94),Z4659,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1712,(R Z5153 u84 84),Z1712,Z1712⟩,⟨(R Z2661 u116 116),(R Z5799 u107 107),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3691,(R Z7749 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4830 u32 32) u76 76),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1990 7),(R (R Z5254 u22 22) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2851,Z6951,Z2851,Z2851⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z919,(R (R Z4836 u32 32) u76 76),Z919,Z919⟩,⟨(R u7 Z1997 7),(R (R Z5260 u22 22) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2858,(R Z6996 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z247,(R Z4150 u84 84),Z247,Z247⟩,⟨(R u71 Z1158 71),(R (R (R Z4925 u14 14) u22 22) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2247,(R (R Z5588 u32 32) u100 100),Z2247,Z2247⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7205 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u26 Z454 26),(R Z4482 u100 100),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5058 u22 22) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2443,(R (R Z5679 u100 100) u107 107),Z2443,Z2443⟩,⟨Z3445,Z7494,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z713 7),(R Z4679 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1734,(R (R Z5158 u84 84) u107 107),Z1734,Z1734⟩,⟨(R u52 Z2667 52),(R Z5812 u107 107),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3712,(R Z7760 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4018 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 Z974 52),(R (R Z4856 u76 76) u102 102),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2083,(R (R Z5281 u22 22) u107 107),Z2083,Z2083⟩,⟨Z2907,Z7068,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4211 u22 22) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1217,(R (R (R Z4979 u14 14) u32 32) u100 100),Z1217,Z1217⟩,⟨Z2264,(R (R Z5605 u32 32) u102 102),Z2264,Z2264⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7252 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z514 u3 3),(R Z4523 u102 102),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R Z1579 u29 29),(R (R Z5093 u84 84) u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2481,(R (R Z5696 u100 100) u114 114),Z2481,Z2481⟩,⟨Z3517,Z7549,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z749 71),Z4727,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z5176 u84 84),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u52 Z2683 52),(R Z5854 u114 114),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4055 u14 14) u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1056,(R Z4881 u76 76),Z1056,Z1056⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5300 u22 22) u114 114),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2951 121),(R Z7097 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4338,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R (R Z4996 u14 14) u100 100) u114 114),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2321 u61 61),(R Z5633 u32 32),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3341,Z7287,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z564 4),Z4583,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1598,(R (R Z5124 u32 32) u84 84),Z1598,Z1598⟩,⟨(R u57 Z2512 57),(R (R Z5724 u102 102) u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,Z7601,Z3575,Z3575⟩⟩,⟨⟨Z804,(R (R (R Z4756 u76 76) u84 84) u100 100),Z804,Z804⟩,⟨(R u52 (R u4 Z1837 4) 52),(R Z5212 u22 22),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨Z2749,Z6614,Z2749,Z2749⟩,Z3783⟩⟩,⟨⟨⟨(R u4 Z159 4),(R Z4091 u14 14),(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R Z1123 u94 94),(R Z4903 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2188,(R Z5450 u100 100),Z2188,Z2188⟩,⟨(R u57 Z3029 57),Z7153,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4439 u32 32),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1377,(R (R (R Z5023 u14 14) u107 107) u114 114),Z1377,Z1377⟩,⟨(R u126 Z2390 126),(R (R Z5660 u100 100) u102 102),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3386,(R Z7444 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z682,Z4630,Z682,Z682⟩,⟨(R u1 Z1678 1),(R (R Z5141 u84 84) u102 102),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2625,(R Z5759 u107 107),Z2625,Z2625⟩,⟨Z3651,Z7715,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4780 u22 22) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1937,(R (R Z5242 u22 22) u32 32),Z1937,Z1937⟩,⟨Z2826,Z6900,Z2826,Z2826⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3978 u76 76) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,(R (R (R Z4840 u76 76) u100 100) u107 107),Z935,Z935⟩,⟨Z2042,(R (R Z5267 u22 22) u102 102),Z2042,Z2042⟩,⟨Z2866,Z7024,Z2866,Z2866⟩⟩,⟨⟨Z285,(R Z4159 u84 84),Z285,Z285⟩,⟨(R u71 Z1167 71),(R (R (R Z4931 u14 14) u22 22) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2251,(R (R (R Z5592 u32 32) u100 100) u114 114),Z2251,Z2251⟩,⟨(R u126 Z3204 126),Z7212,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z484,(R (R Z4492 u100 100) u114 114),Z484,Z484⟩,⟨(R u93 Z1487 93),(R (R Z5063 u22 22) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2452 u103 103) u107 107),(R Z5683 u100 100),(R (R Z2452 u103 103) u107 107),(R (R Z2452 u103 103) u107 107)⟩,⟨Z3469,Z7500,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z720 7),(R Z4691 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5162 u84 84) u107 107),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u52 Z2671 52),(R Z5826 u114 114),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3718,Z7798,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4026 u76 76) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z982 4),(R Z4861 u76 76),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u57 Z2093 57),(R Z5285 u22 22),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7077,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4231 u22 22) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1228,(R (R Z4984 u14 14) u32 32),Z1228,Z1228⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z5613 u32 32),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3317,Z7261,Z3317,Z3317⟩⟩,⟨⟨(R Z540 u76 76),(R Z4543 u102 102),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u93 Z1583 93),(R Z5097 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2489,(R Z5700 u100 100),Z2489,Z2489⟩,⟨Z3545,(R Z7568 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z765,(R (R Z4736 u14 14) u76 76),Z765,Z765⟩,⟨(R u4 Z1822 4),(R (R Z5181 u84 84) u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u52 Z2689 52),(R Z5860 u114 114),(R u52 Z2689 52),(R u52 Z2689 52)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4070 u14 14) u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1067 93),(R Z4886 u76 76),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2163,(R Z5307 u22 22),Z2163,Z2163⟩,⟨(R u121 Z2956 121),(R Z7118 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4350,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5000 u14 14) u100 100),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2332,(R (R Z5638 u32 32) u114 114),Z2332,Z2332⟩,⟨Z3355,Z7338,Z3355,Z3355⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z4594 u107 107),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1640,(R (R Z5128 u84 84) u100 100),Z1640,Z1640⟩,⟨(R u121 Z2548 121),(R Z5736 u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,Z7615,Z3609,Z3609⟩⟩,⟨⟨Z808,(R (R Z4761 u76 76) u84 84),Z808,Z808⟩,⟨Z1879,(R (R Z5216 u22 22) u114 114),Z1879,Z1879⟩,⟨Z2761,Z6887,Z2761,Z2761⟩,Z3805⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z4103 u14 14),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R Z1128 u94 94),(R (R (R Z4909 u14 14) u84 84) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2200,(R Z5461 u102 102),Z2200,Z2200⟩,⟨(R u57 Z3033 57),Z7163,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4448 u32 32) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,(R (R Z5030 u14 14) u114 114),Z1386,Z1386⟩,⟨Z2404,(R (R Z5666 u100 100) u114 114),Z2404,Z2404⟩,⟨Z3413,(R Z7450 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z689,Z4638,Z689,Z689⟩,⟨(R u65 Z1695 65),(R (R Z5145 u84 84) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2652,Z5772,Z2652,Z2652⟩,⟨Z3671,(R Z7734 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z854 65),(R Z4805 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5246 u22 22) u32 32),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2833,Z6913,Z2833,Z2833⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4002 u76 76) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z943 u3 3),(R (R Z4845 u76 76) u100 100),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2053,(R (R Z5271 u22 22) u114 114),Z2053,Z2053⟩,⟨(R Z2876 u103 103),Z7040,(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4180 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1174 71),(R (R Z4936 u14 14) u22 22),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2255,(R (R Z5596 u32 32) u100 100),Z2255,Z2255⟩,⟨Z3231,Z7222,Z3231,Z3231⟩⟩,⟨⟨(R Z491 u90 90),(R Z4503 u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R Z5067 u22 22) u84 84) u114 114),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2461,(R (R Z5687 u100 100) u114 114),Z2461,Z2461⟩,⟨Z3475,Z7519,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z733 71),Z4704,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1773,(R Z5167 u84 84),Z1773,Z1773⟩,⟨(R u52 Z2675 52),Z5837,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3725,Z7808,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4031 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z4868 u76 76) u107 107),Z1023,Z1023⟩,⟨(R u121 Z2117 121),(R Z5289 u22 22),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7085 u28 28),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4246 u22 22),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1232,(R (R Z4988 u14 14) u32 32),Z1232,Z1232⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5621 u32 32) u107 107),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3322,Z7268,Z3322,Z3322⟩⟩,⟨⟨(R Z545 u107 107),(R Z4555 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1588,(R Z5101 u84 84),Z1588,Z1588⟩,⟨Z2498,(R Z5704 u100 100),Z2498,Z2498⟩,⟨Z3563,(R Z7588 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4744 u14 14) u76 76),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u4 Z1827 4),(R Z5187 u84 84),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2735,Z5871,Z2735,Z2735⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4075 u14 14) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1106,(R (R Z4890 u76 76) u114 114),Z1106,Z1106⟩,⟨Z2173,(R (R Z5431 u32 32) u100 100),Z2173,Z2173⟩,⟨(R u121 Z2963 121),(R Z7130 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4363,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1365 u28 28),(R (R Z5007 u14 14) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2342 u125 125),(R (R Z5642 u32 32) u114 114),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3373,(R Z7358 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u93 Z631 93),(R Z4606 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5133 u84 84) u100 100),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u52 Z2564 52),(R Z5748 u102 102),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3613,(R Z7648 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4767 u76 76) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1914,(R Z5221 u22 22),Z1914,Z1914⟩,⟨(R Z2769 u125 125),(R Z6891 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4118 u14 14),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z4913 u14 14) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2212,(R Z5479 u107 107),Z2212,Z2212⟩,⟨(R u121 Z3048 121),Z7191,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4462 u32 32),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,(R (R Z5042 u14 14) u114 114),Z1390,Z1390⟩,⟨Z2413,(R Z5671 u100 100),Z2413,Z2413⟩,⟨Z3425,Z7464,Z3425,Z3425⟩⟩,⟨⟨(R Z699 u94 94),(R Z4651 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1703 65),(R Z5149 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,(R (R Z5790 u107 107) u114 114),Z2658,Z2658⟩,⟨Z3677,(R Z7743 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u26 Z884 26),(R (R (R Z4827 u32 32) u76 76) u102 102),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u7 Z1984 7),(R (R Z5250 u22 22) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2848,Z6926,Z2848,Z2848⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4007 u76 76) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z968 u84 84),(R (R Z4849 u76 76) u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z5276 u22 22),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u52 Z2885 52),Z7049,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4194 u22 22),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1205 u22 22),(R Z4959 u14 14),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2259,(R (R Z5601 u32 32) u102 102),Z2259,Z2259⟩,⟨Z3254,Z7243,Z3254,Z3254⟩⟩,⟨⟨Z499,(R Z4508 u100 100),Z499,Z499⟩,⟨Z1571,(R (R Z5071 u22 22) u84 84),Z1571,Z1571⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5692 u100 100),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3501,(R Z7527 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z742 71),Z4716,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1790 u3 3),(R Z5171 u84 84),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u52 Z2679 52),Z5846,(R u52 Z2679 52),(R u52 Z2679 52)⟩,⟨Z3737,Z7826,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4044 u76 76),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1049 u29 29),(R (R Z4875 u76 76) u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2131 u107 107),(R Z5294 u22 22),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z2946 57),Z7090,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4322 u100 100),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z4992 u14 14) u100 100),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5626 u32 32) u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3328,Z7278,Z3328,Z3328⟩⟩,⟨⟨Z553,Z4563,Z553,Z553⟩,⟨(R u93 Z1592 93),(R (R (R Z5118 u32 32) u84 84) u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2505 u128 128),(R Z5714 u102 102),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3569,(R Z7592 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z794,(R (R Z4748 u14 14) u76 76),Z794,Z794⟩,⟨(R u4 Z1831 4),(R Z5191 u84 84),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6366,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4083 u14 14),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R Z4895 u76 76),Z1114,Z1114⟩,⟨Z2183,(R (R Z5445 u100 100) u107 107),Z2183,Z2183⟩,⟨Z3018,(R Z7136 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4424 u32 32) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1372,(R (R Z5015 u14 14) u114 114),Z1372,Z1372⟩,⟨(R u126 Z2377 126),(R Z5651 u32 32),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3380,Z7407,Z3380,Z3380⟩⟩,⟨⟨(R u93 Z644 93),(R Z4618 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1663 1),(R (R Z5137 u84 84) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2617 52),(R Z5753 u107 107),(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3644,(R Z7694 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4773 u22 22) u76 76) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1923 u103 103),(R (R (R Z5238 u22 22) u32 32) u107 107),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u126 Z2807 126),Z6895,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4140 u32 32) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z4917 u14 14) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2243,Z5502,Z2243,Z2243⟩,⟨(R Z3069 u107 107),Z7198,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4474 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1427,(R (R Z5046 u14 14) u114 114),Z1427,Z1427⟩,⟨Z2427,(R (R Z5675 u100 100) u107 107),Z2427,Z2427⟩,⟨Z3433,Z7479,Z3433,Z3433⟩⟩,⟨⟨(R Z704 u94 94),Z4667,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1723,(R Z5154 u84 84),Z1723,Z1723⟩,⟨(R Z2662 u116 116),(R Z5800 u107 107),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3696,(R Z7751 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4831 u32 32) u76 76),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1992 7),(R (R Z5255 u22 22) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2852,(R Z6961 u28 28),Z2852,Z2852⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3955,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z921,(R (R Z4837 u32 32) u76 76),Z921,Z921⟩,⟨Z2030,(R (R Z5261 u22 22) u102 102),Z2030,Z2030⟩,⟨Z2860,Z7005,Z2860,Z2860⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4152 u84 84),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u71 Z1161 71),(R (R (R Z4926 u14 14) u22 22) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2248,(R (R (R Z5589 u32 32) u100 100) u107 107),Z2248,Z2248⟩,⟨(R (R Z3119 u116 116) u128 128),Z7206,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4486 u100 100),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5060 u22 22) u32 32) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2448 u103 103) u107 107),(R Z5680 u100 100),(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,⟨Z3446,Z7496,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),(R Z4683 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z5159 u84 84) u107 107) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u52 Z2668 52),(R Z5816 u107 107),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3713,(R Z7763 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4019 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),(R (R Z4857 u76 76) u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2086 57),(R (R Z5282 u22 22) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2908,Z7071,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z316 7),(R Z4215 u22 22),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1222,(R (R (R Z4980 u14 14) u32 32) u102 102),Z1222,Z1222⟩,⟨Z2266,(R (R Z5607 u32 32) u102 102),Z2266,Z2266⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7253 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4531 u102 102) u114 114),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u93 Z1580 93),(R Z5094 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2482,(R (R Z5697 u100 100) u114 114),Z2482,Z2482⟩,⟨Z3519,Z7554,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z751 71),Z4730,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5178 u84 84) u114 114),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u52 Z2684 52),(R Z5855 u114 114),(R u52 Z2684 52),(R u52 Z2684 52)⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4056 u14 14) u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1058 93),(R Z4882 u76 76),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5301 u22 22) u114 114),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2952 121),Z7103,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4339,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z4997 u14 14) u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2323,(R Z5634 u32 32),Z2323,Z2323⟩,⟨Z3351,Z7295,Z3351,Z3351⟩⟩,⟨⟨(R Z569 u28 28),Z4586,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1604,(R (R Z5125 u32 32) u84 84),Z1604,Z1604⟩,⟨(R u57 Z2518 57),(R Z5730 u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3578,Z7605,Z3578,Z3578⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z4757 u76 76) u84 84) u102 102),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u52 (R u4 Z1838 4) 52),(R (R Z5213 u22 22) u107 107),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨Z2755,Z6884,Z2755,Z2755⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z4095 u14 14),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R Z1124 u94 94),(R (R (R Z4904 u14 14) u22 22) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2194,(R Z5451 u100 100),Z2194,Z2194⟩,⟨(R u57 Z3030 57),Z7154,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4443 u32 32),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1378,(R (R Z5024 u14 14) u107 107),Z1378,Z1378⟩,⟨(R u126 Z2393 126),(R (R Z5661 u100 100) u102 102),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3388,(R Z7445 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z683,Z4631,Z683,Z683⟩,⟨(R u65 Z1689 65),(R (R (R Z5142 u84 84) u102 102) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2629,(R Z5762 u114 114),Z2629,Z2629⟩,⟨Z3661,Z7718,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4781 u22 22) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5243 u22 22) u32 32),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2827,Z6909,Z2827,Z2827⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3983 u22 22) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z938 u3 3),(R (R Z4842 u76 76) u100 100),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z2044,(R (R Z5268 u22 22) u107 107),Z2044,Z2044⟩,⟨Z2869,Z7027,Z2869,Z2869⟩⟩,⟨⟨Z287,(R Z4162 u84 84),Z287,Z287⟩,⟨(R u71 Z1169 71),(R (R Z4932 u14 14) u22 22),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2252,(R (R Z5593 u32 32) u100 100),Z2252,Z2252⟩,⟨(R u126 Z3207 126),Z7216,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4495 u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u93 Z1490 93),(R (R (R Z5064 u22 22) u84 84) u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2453 u103 103) u107 107),(R Z5684 u100 100),(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,⟨Z3470,(R Z7512 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z722 7),Z4695,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5163 u84 84) u107 107),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u52 Z2672 52),(R Z5827 u114 114),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3719,Z7799,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4027 u76 76) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u52 Z983 52),(R (R Z4862 u76 76) u114 114),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u57 Z2095 57),(R (R Z5286 u22 22) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7078,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4235 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z4985 u14 14) u32 32) u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5616 u32 32),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3318,Z7265,Z3318,Z3318⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4547 u102 102),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1584,(R Z5098 u84 84),Z1584,Z1584⟩,⟨Z2491,(R Z5701 u100 100),Z2491,Z2491⟩,⟨Z3546,(R Z7578 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z776,(R (R (R Z4739 u14 14) u76 76) u100 100),Z776,Z776⟩,⟨Z1823,(R (R Z5182 u84 84) u114 114),Z1823,Z1823⟩,⟨(R u52 Z2691 52),(R Z5862 u114 114),(R u52 Z2691 52),(R u52 Z2691 52)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4071 u14 14) u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1072,(R Z4887 u76 76),Z1072,Z1072⟩,⟨Z2164,(R Z5308 u22 22),Z2164,Z2164⟩,⟨(R u121 Z2957 121),Z7123,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4351,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,(R (R Z5001 u14 14) u100 100),Z1341,Z1341⟩,⟨Z2334,(R (R Z5639 u32 32) u114 114),Z2334,Z2334⟩,⟨Z3357,Z7340,Z3357,Z3357⟩⟩,⟨⟨(R Z625 u29 29),(R Z4595 u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1649,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1649,Z1649⟩,⟨(R u121 Z2550 121),(R Z5737 u102 102),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3610,Z7626,Z3610,Z3610⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4762 u76 76) u84 84) u114 114),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1893,(R Z5218 u22 22),Z1893,Z1893⟩,⟨Z2764,Z6888,Z2764,Z2764⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),(R Z4107 u14 14),(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨Z1129,(R (R (R Z4910 u14 14) u84 84) u102 102),Z1129,Z1129⟩,⟨Z2204,(R Z5462 u102 102),Z2204,Z2204⟩,⟨(R u57 Z3034 57),Z7167,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4451 u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1387,(R Z5035 u14 14),Z1387,Z1387⟩,⟨Z2406,(R Z5667 u100 100),Z2406,Z2406⟩,⟨Z3415,(R Z7452 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z691,Z4643,Z691,Z691⟩,⟨(R u65 Z1698 65),(R (R Z5146 u84 84) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,(R Z5777 u114 114),Z2655,Z2655⟩,⟨Z3672,(R Z7737 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z856 65),(R Z4806 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5247 u22 22) u100 100) u102 102),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2834,Z6920,Z2834,Z2834⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4003 u76 76) u100 100),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z964 u84 84),(R (R Z4846 u76 76) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2055,(R Z5273 u22 22),Z2055,Z2055⟩,⟨(R Z2877 u103 103),Z7042,(R Z2877 u103 103),(R Z2877 u103 103)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4182 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1175 71),(R (R Z4954 u14 14) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2256,(R (R Z5597 u32 32) u100 100),Z2256,Z2256⟩,⟨(R (R Z3232 u61 61) u64 64),Z7223,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4504 u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5068 u22 22) u84 84),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2463,(R Z5688 u100 100),Z2463,Z2463⟩,⟨Z3489,(R Z7522 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z736 71),Z4707,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1779,(R Z5168 u84 84),Z1779,Z1779⟩,⟨(R u52 Z2676 52),(R Z5841 u114 114),(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z3729,Z7809,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4035 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z4869 u76 76) u107 107),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u121 Z2119 121),(R Z5290 u22 22),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2939 57),Z7086,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4247 u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1233 u84 84),(R (R Z4989 u14 14) u32 32),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2295,(R (R Z5622 u32 32) u107 107),Z2295,Z2295⟩,⟨Z3323,Z7273,Z3323,Z3323⟩⟩,⟨⟨Z547,Z4558,Z547,Z547⟩,⟨Z1589,(R (R (R Z5115 u32 32) u84 84) u100 100),Z1589,Z1589⟩,⟨(R Z2501 u128 128),(R Z5705 u100 100),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3564,(R Z7589 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R Z4745 u14 14) u76 76) u114 114),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z5188 u84 84),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨Z2738,Z6030,Z2738,Z2738⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4078 u14 14) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R (R Z4891 u76 76) u114 114),Z1108,Z1108⟩,⟨Z2175,(R Z5433 u32 32),Z2175,Z2175⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7132 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4366,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1368,(R (R Z5008 u14 14) u102 102),Z1368,Z1368⟩,⟨(R Z2344 u125 125),(R Z5646 u32 32),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3375,Z7372,Z3375,Z3375⟩⟩,⟨⟨Z632,(R Z4607 u107 107),Z632,Z632⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5134 u84 84) u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u52 Z2576 52),(R Z5750 u102 102),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3620,(R Z7689 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4769 u22 22) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R (R Z5235 u22 22) u32 32) u100 100),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R Z2770 u125 125),Z6892,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4130 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z4914 u14 14) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2213,Z5489,Z2213,Z2213⟩,⟨(R u121 Z3055 121),(R Z7192 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4463 u32 32),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R (R Z5043 u14 14) u114 114),Z1391,Z1391⟩,⟨Z2418,(R (R Z5672 u100 100) u107 107),Z2418,Z2418⟩,⟨Z3427,Z7469,Z3427,Z3427⟩⟩,⟨⟨(R Z701 u94 94),Z4654,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5150 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2659,(R Z5794 u107 107),Z2659,Z2659⟩,⟨Z3689,(R Z7744 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4828 u32 32) u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u7 Z1986 7),(R (R (R Z5252 u22 22) u100 100) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2849,Z6927,Z2849,Z2849⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4010 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,(R (R Z4851 u76 76) u102 102),Z969,Z969⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R Z5277 u22 22) u107 107),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨Z2888,Z7050,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z305 7),(R Z4195 u22 22),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1207 u32 32),(R (R Z4960 u14 14) u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2260,(R (R (R Z5602 u32 32) u102 102) u114 114),Z2260,Z2260⟩,⟨Z3255,Z7244,Z3255,Z3255⟩⟩,⟨⟨Z500,(R Z4510 u100 100),Z500,Z500⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5072 u22 22) u84 84),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5693 u100 100) u114 114),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3503,Z7536,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z745 71),Z4719,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1791 u3 3),(R (R Z5172 u84 84) u114 114),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u52 Z2680 52),Z5848,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3738,Z7827,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4046 u76 76),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u93 Z1051 93),(R Z4876 u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2136,(R Z5296 u22 22),Z2136,Z2136⟩,⟨(R u57 Z2947 57),Z7091,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,(R Z4326 u102 102),Z334,Z334⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z4993 u14 14) u100 100) u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5627 u32 32),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3333,Z7283,Z3333,Z3333⟩⟩,⟨⟨(R u4 Z555 4),Z4570,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u93 Z1594 93),(R (R Z5119 u32 32) u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2506 u128 128),(R Z5715 u102 102),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3570,(R Z7593 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z798,(R (R Z4749 u14 14) u76 76),Z798,Z798⟩,⟨(R u4 Z1833 4),(R (R Z5209 u22 22) u32 32),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6390,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4086 u14 14) u107 107),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1115,(R Z4897 u76 76),Z1115,Z1115⟩,⟨Z2185,(R Z5447 u100 100),Z2185,Z2185⟩,⟨(R u57 Z3019 57),Z7141,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4427 u32 32) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,(R Z5016 u14 14),Z1373,Z1373⟩,⟨(R u126 Z2380 126),(R (R Z5655 u100 100) u102 102),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3382,(R Z7413 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z647,(R Z4619 u107 107),Z647,Z647⟩,⟨(R u1 Z1666 1),(R (R Z5138 u84 84) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2619 52),(R Z5754 u107 107),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3645,Z7701,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4775 u22 22) u76 76) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1925,(R (R Z5239 u22 22) u32 32),Z1925,Z1925⟩,⟨(R u126 Z2813 126),Z6896,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4142 u84 84) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z4918 u14 14) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2244,Z5504,Z2244,Z2244⟩,⟨Z3071,Z7199,Z3071,Z3071⟩⟩,⟨⟨Z436,(R Z4475 u100 100),Z436,Z436⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5047 u14 14),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2430,(R (R Z5676 u100 100) u107 107),Z2430,Z2430⟩,⟨Z3439,Z7483,Z3439,Z3439⟩⟩,⟨⟨Z705,Z4670,Z705,Z705⟩,⟨Z1724,(R Z5155 u84 84),Z1724,Z1724⟩,⟨(R Z2663 u116 116),(R (R Z5802 u107 107) u114 114),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3707,(R Z7754 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R (R Z4832 u32 32) u76 76) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u7 Z1993 7),(R (R Z5256 u22 22) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2853,Z6976,Z2853,Z2853⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3974 u14 14) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z924,(R (R (R Z4838 u76 76) u100 100) u102 102),Z924,Z924⟩,⟨Z2032,(R (R Z5264 u22 22) u102 102),Z2032,Z2032⟩,⟨Z2862,Z7017,Z2862,Z2862⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4154 u84 84) u107 107),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1163 71),(R (R Z4927 u14 14) u22 22),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2249,(R (R Z5590 u32 32) u100 100),Z2249,Z2249⟩,⟨(R Z3120 u128 128),Z7210,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4487 u100 100),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u93 Z1484 93),(R (R (R Z5061 u22 22) u84 84) u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2449 u103 103) u107 107),(R (R Z5681 u100 100) u114 114),(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3447,Z7497,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),(R Z4687 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5160 u84 84) u107 107),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u52 Z2669 52),(R Z5817 u114 114),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3715,(R Z7765 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4022 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u52 Z977 52),(R (R Z4859 u76 76) u107 107),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u57 Z2089 57),(R (R Z5283 u22 22) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2914,(R Z7072 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4223 u22 22),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1223,(R (R Z4981 u14 14) u32 32),Z1223,Z1223⟩,⟨Z2267,(R (R Z5608 u32 32) u107 107),Z2267,Z2267⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7254 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z518 u3 3),(R Z4535 u102 102),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u93 Z1581 93),(R Z5095 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2485,(R Z5698 u100 100),Z2485,Z2485⟩,⟨Z3521,Z7561,Z3521,Z3521⟩⟩,⟨⟨Z754,Z4731,Z754,Z754⟩,⟨Z1819,(R (R Z5179 u84 84) u114 114),Z1819,Z1819⟩,⟨(R u52 Z2685 52),(R Z5857 u114 114),(R u52 Z2685 52),(R u52 Z2685 52)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4062 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1060 93),(R (R Z4883 u76 76) u114 114),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5302 u22 22) u114 114),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2953 121),(R Z7108 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4342,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R Z4998 u14 14) u100 100),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2325,(R Z5635 u32 32),Z2325,Z2325⟩,⟨Z3352,(R Z7322 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z599,(R Z4590 u107 107),Z599,Z599⟩,⟨Z1637,(R (R Z5126 u32 32) u84 84),Z1637,Z1637⟩,⟨(R u121 Z2544 121),(R (R Z5732 u102 102) u114 114),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3579,Z7607,Z3579,Z3579⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4758 u76 76) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1871,(R Z5214 u22 22),Z1871,Z1871⟩,⟨Z2757,Z6885,Z2757,Z2757⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R (R Z4099 u14 14) u114 114),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R Z1126 u94 94),(R (R Z4906 u14 14) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2196,(R Z5452 u100 100),Z2196,Z2196⟩,⟨(R u57 Z3031 57),Z7155,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4446 u32 32) u114 114),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1379,(R (R Z5025 u14 14) u107 107),Z1379,Z1379⟩,⟨Z2401,(R (R Z5663 u100 100) u107 107),Z2401,Z2401⟩,⟨Z3390,(R Z7448 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z685,Z4634,Z685,Z685⟩,⟨(R u65 Z1692 65),(R (R Z5143 u84 84) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z5766,Z2632,Z2632⟩,⟨Z3663,Z7727,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4782 u22 22) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1946 u46 46),(R (R Z5244 u22 22) u32 32),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2830,Z6911,Z2830,Z2830⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3990 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u3 3),(R (R (R Z4843 u76 76) u100 100) u114 114),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z2047,(R Z5269 u22 22),Z2047,Z2047⟩,⟨(R Z2874 u103 103),Z7038,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨Z290,(R Z4163 u84 84),Z290,Z290⟩,⟨(R u71 Z1171 71),(R (R Z4933 u14 14) u22 22),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2253,(R (R Z5594 u32 32) u100 100),Z2253,Z2253⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7217 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4498 u100 100),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5065 u22 22) u84 84),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2454,(R Z5685 u100 100),Z2454,Z2454⟩,⟨Z3471,Z7515,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z723 7),Z4699,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R Z5165 u84 84),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨(R u52 Z2673 52),Z5833,(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3722,Z7800,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4028 u76 76) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 (R u4 Z986 4) 52),(R Z4864 u76 76),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u57 Z2099 57),(R Z5287 u22 22),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2928 u128 128),Z7082,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4239 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1230 u84 84),(R (R Z4986 u14 14) u32 32),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R Z5618 u32 32) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3319,Z7266,Z3319,Z3319⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4551 u102 102),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1585,(R Z5099 u84 84),Z1585,Z1585⟩,⟨Z2493,(R Z5702 u100 100),Z2493,Z2493⟩,⟨Z3547,Z7581,Z3547,Z3547⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R (R Z4740 u14 14) u76 76) u102 102),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u52 Z1824 52),(R Z5184 u84 84),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2719,Z5866,Z2719,Z2719⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4072 u14 14) u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R Z4888 u76 76),Z1103,Z1103⟩,⟨Z2166,(R Z5309 u22 22),Z2166,Z2166⟩,⟨(R u121 Z2961 121),Z7124,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4358,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1358,(R (R (R Z5003 u14 14) u102 102) u107 107),Z1358,Z1358⟩,⟨Z2336,(R (R Z5640 u32 32) u114 114),Z2336,Z2336⟩,⟨Z3359,Z7349,Z3359,Z3359⟩⟩,⟨⟨(R u93 Z628 93),(R Z4602 u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1653 u94 94),(R (R Z5131 u84 84) u100 100),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2551 121),(R (R Z5741 u102 102) u114 114),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3611,Z7627,Z3611,Z3611⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4765 u76 76) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1894,(R Z5219 u22 22),Z1894,Z1894⟩,⟨(R Z2766 u125 125),Z6889,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R Z4115 u14 14),(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u7 Z1132 7),(R (R Z4911 u14 14) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,Z5469,Z2207,Z2207⟩,⟨(R u121 Z3045 121),Z7188,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4455 u32 32),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1388,(R (R Z5036 u14 14) u114 114),Z1388,Z1388⟩,⟨Z2407,(R Z5669 u100 100),Z2407,Z2407⟩,⟨Z3422,Z7461,Z3422,Z3422⟩⟩,⟨⟨Z693,Z4646,Z693,Z693⟩,⟨(R u65 Z1700 65),(R (R Z5147 u84 84) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,Z5784,Z2656,Z2656⟩,⟨Z3674,(R Z7738 u28 28),Z3674,Z3674⟩⟩,⟨⟨Z864,(R Z4811 u76 76),Z864,Z864⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5248 u22 22) u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2836,Z6924,Z2836,Z2836⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4004 u76 76) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R (R Z4847 u76 76) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2076,(R Z5274 u22 22),Z2076,Z2076⟩,⟨Z2878,(R Z7043 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R Z297 u102 102),(R Z4183 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1182,(R (R Z4955 u14 14) u102 102),Z1182,Z1182⟩,⟨Z2257,(R (R Z5598 u32 32) u102 102),Z2257,Z2257⟩,⟨(R (R Z3233 u61 61) u64 64),Z7224,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z493,(R Z4506 u100 100),Z493,Z493⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5069 u22 22) u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2472,(R Z5690 u100 100),Z2472,Z2472⟩,⟨Z3498,(R Z7523 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z739 71),Z4711,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1787 u3 3),(R Z5169 u84 84),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u52 Z2677 52),(R Z5842 u114 114),(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3733,Z7823,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,(R Z4042 u76 76),Z35,Z35⟩,⟨(R Z1046 u22 22),(R (R Z4871 u76 76) u107 107),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u121 Z2126 121),(R Z5291 u22 22),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2940 57),Z7087,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4251 u22 22),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1234 u84 84),(R (R Z4990 u14 14) u32 32),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2310,(R (R Z5623 u32 32) u107 107),Z2310,Z2310⟩,⟨Z3325,Z7274,Z3325,Z3325⟩⟩,⟨⟨(R u4 Z548 4),Z4559,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u93 Z1590 93),(R (R (R Z5116 u32 32) u84 84) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2503 u128 128),(R Z5706 u100 100),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3566,(R Z7590 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z787,(R (R Z4746 u14 14) u76 76),Z787,Z787⟩,⟨Z1829,(R Z5189 u84 84),Z1829,Z1829⟩,⟨(R (R Z2740 u54 54) u61 61),Z6038,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4079 u14 14) u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1109,(R (R Z4892 u76 76) u114 114),Z1109,Z1109⟩,⟨Z2177,(R (R Z5437 u32 32) u114 114),Z2177,Z2177⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7133 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4422 u32 32) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1369,(R (R Z5010 u14 14) u102 102),Z1369,Z1369⟩,⟨(R Z2345 u125 125),(R Z5648 u32 32),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3376,Z7398,Z3376,Z3376⟩⟩,⟨⟨(R u93 Z635 93),(R Z4614 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5135 u84 84) u100 100),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5751 u102 102),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3633,(R Z7690 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4771 u22 22) u32 32) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R (R Z5236 u22 22) u32 32) u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R Z2771 u125 125),Z6893,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4131 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z4915 u14 14) u84 84) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2214,Z5491,Z2214,Z2214⟩,⟨(R u121 Z3057 121),Z7194,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4464 u32 32),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,(R (R Z5044 u14 14) u114 114),Z1392,Z1392⟩,⟨Z2423,(R (R Z5673 u100 100) u107 107),Z2423,Z2423⟩,⟨Z3428,Z7471,Z3428,Z3428⟩⟩,⟨⟨(R Z702 u94 94),Z4655,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1706,(R (R Z5151 u84 84) u114 114),Z1706,Z1706⟩,⟨(R Z2660 u116 116),(R (R Z5796 u107 107) u114 114),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3690,(R Z7745 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4829 u32 32) u76 76) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R (R Z5253 u22 22) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2850,Z6938,Z2850,Z2850⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4011 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,(R (R Z4852 u76 76) u102 102),Z971,Z971⟩,⟨(R (R Z2080 u102 102) u103 103),(R (R Z5278 u22 22) u107 107),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u52 Z2897 52),Z7054,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4203 u22 22) u32 32),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1210,(R Z4962 u14 14),Z1210,Z1210⟩,⟨Z2261,(R (R Z5603 u32 32) u102 102),Z2261,Z2261⟩,⟨Z3256,(R Z7248 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z503,(R Z4511 u100 100),Z503,Z503⟩,⟨(R (R Z1577 u29 29) u32 32),(R (R Z5090 u84 84) u100 100),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R Z2479 u64 64),(R (R Z5694 u100 100) u114 114),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3505,Z7541,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z746 71),Z4723,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z5174 u84 84),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u52 Z2681 52),Z5850,(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3739,Z7831,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4051 u14 14) u84 84),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1053,(R (R Z4877 u76 76) u114 114),Z1053,Z1053⟩,⟨Z2145,(R Z5297 u22 22),Z2145,Z2145⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7094,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4330,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u121 Z1276 121),(R (R Z4994 u14 14) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5629 u32 32),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3337,Z7284,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z557 4),Z4571,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u93 Z1595 93),(R (R Z5120 u32 32) u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2507,(R (R Z5718 u102 102) u107 107),Z2507,Z2507⟩,⟨Z3572,(R Z7594 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z799,(R (R (R Z4751 u22 22) u76 76) u84 84),Z799,Z799⟩,⟨(R u52 (R u4 Z1834 4) 52),(R (R Z5210 u22 22) u100 100),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R Z2745 u61 61),(R Z6410 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4087 u14 14) u107 107),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1118,(R Z4899 u76 76),Z1118,Z1118⟩,⟨Z2186,(R (R Z5448 u100 100) u114 114),Z2186,Z2186⟩,⟨(R u57 Z3021 57),Z7147,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4431 u32 32),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1375,(R Z5018 u14 14),Z1375,Z1375⟩,⟨(R u126 Z2384 126),(R (R (R Z5657 u100 100) u102 102) u114 114),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,Z7419,Z3384,Z3384⟩⟩,⟨⟨Z679,Z4623,Z679,Z679⟩,⟨(R u1 Z1672 1),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2620 52),(R (R Z5755 u107 107) u114 114),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3647,Z7707,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4776 u22 22) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,(R (R Z5240 u22 22) u32 32),Z1928,Z1928⟩,⟨(R (R Z2821 u102 102) u114 114),Z6897,(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4144 u84 84) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z4922 u14 14) u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2245,Z5505,Z2245,Z2245⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7202,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4478 u100 100) u107 107),Z440,Z440⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5052 u14 14),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2431,(R (R Z5677 u100 100) u107 107),Z2431,Z2431⟩,⟨Z3441,Z7490,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z707 7),Z4671,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,(R Z5156 u84 84),Z1726,Z1726⟩,⟨(R Z2664 u116 116),(R (R Z5805 u107 107) u114 114),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3708,(R Z7755 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4833 u32 32) u76 76),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1995 7),(R (R Z5257 u22 22) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2855,(R Z6993 u28 28),Z2855,Z2855⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32668 ok32668)
