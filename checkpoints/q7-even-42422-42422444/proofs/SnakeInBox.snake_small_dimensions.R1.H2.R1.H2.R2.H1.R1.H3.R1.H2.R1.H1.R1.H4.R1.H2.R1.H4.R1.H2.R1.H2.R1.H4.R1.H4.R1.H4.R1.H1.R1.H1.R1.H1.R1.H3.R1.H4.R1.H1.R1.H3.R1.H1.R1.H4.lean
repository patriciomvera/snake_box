import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s41816 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 747674506507845644) (lf 57349)) (node (lf 88253503491431971867082756) (lf 1026930672914726952) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 126458200129730) (lf 954868679756480570) (lf 126458200129730) (lf 126458200129730)) (node (lf 15906676909) (lf 1103466580496564236) (lf 15906676909) (lf 15906676909))) (node (node (lf 1400971) (lf 109960491499578) (lf 101165404782618) (lf 1400971)) (node (lf 130303739076749) (lf 94566456180780) (lf 130303739076749) (lf 130303739076749)) (node (lf 925775) (lf 7896107289032050409536) (lf 925775) (lf 925775)) (node (lf 8523800631) (lf 1103500666028621846) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094675) (lf 1026906483658752028) (lf 7969849215037097885734) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 119852807700532) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973401673) (lf 963880279876485192) (lf 5973401673) (lf 5973401673)) (node (lf 3178773) (lf 1130534359360454692) (lf 3178773) (lf 3178773))) (node (node (lf 8043492070650799079562) (lf 9150611967044938924060) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015575691422) (lf 1117019159478976564) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181475939) (lf 1035945570495938646) (lf 7181475939) (lf 7181475939)) (node (lf 3244369) (lf 1130514570298343492) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597573) (lf 85771235967004) (lf 7453340366678639755276) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 1026938369496236072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502109321) (lf 1080973869248479290) (lf 119310502109321) (lf 119310502109321)) (node (lf 110621361578709332567638062) (lf 1130514566540247052) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 112711552835717) (lf 136347495383051) (lf 765702099425329184) (lf 112711552835717)) (node (lf 7449600047) (lf 8412634126500250615852) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 7896161332227578953792) (lf 14430150867) (lf 14430150867)) (node (lf 16712130777) (lf 1130507970409906202) (lf 16712130777) (lf 16712130777))) (node (node (lf 10537312389) (lf 900805692213379100) (lf 972885284000301124) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 1116998268757737524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885001) (lf 1117002667207360584) (lf 16711885001) (lf 16711885001)) (node (lf 3277089) (lf 1130534359494672422) (lf 3277089) (lf 3277089))) (node (node (lf 86321998758028) (lf 1035922479140667432) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235326147) (lf 100062672142390) (lf 15235326147) (lf 15235326147)) (node (lf 15369789605) (lf 1080983765792981082) (lf 15369789605) (lf 15369789605)) (node (lf 3277151) (lf 5682263782215928414216) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630683653) (lf 1026915279751708683) (lf 972858889278324756) (lf 4630683653)) (node (lf 1333091880732508168) (lf 94561892728876) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 927853687049044106) (lf 1080980466318344250) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974931) (lf 1103478675661520916) (lf 974931) (lf 974931))) (node (node (lf 1302673) (lf 774704900767809564) (lf 972888576092618784) (lf 1302673)) (node (lf 62126769446957) (lf 1026915280154820652) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531270608053633044) (lf 8855419045659984740416) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3187075) (lf 138000520839200) (lf 3187075) (lf 3187075))) (node (node (lf 14429905047) (lf 8486367050803601473564) (lf 14429905047) (lf 14429905047)) (node (lf 532539) (lf 1035940071326974004) (lf 532539) (lf 532539)) (node (lf 9224371956382669815962) (lf 1035940072937799756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522861) (lf 138001058758704) (lf 3522861) (lf 3522861))) (node (node (lf 10671579287) (lf 131948911951912) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342723) (lf 7896107283534492270646) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892519) (lf 1103464381204840456) (lf 1892519) (lf 1892519)) (node (lf 3539303) (lf 828759097586614280) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1122313) (lf 119856096297012) (lf 7010456384819777716246) (lf 1122313)) (node (lf 95668988559498) (lf 8412535047308448284716) (lf 95668988559498) (lf 95668988559498)) (node (lf 1062970472097415308) (lf 125351439925306) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056403) (lf 1103472078725873686) (lf 2056403) (lf 2056403))) (node (node (lf 3288473609) (lf 7822194192156302082076) (lf 7453340379872779288612) (lf 3288473609)) (node (lf 1080961229026328720) (lf 900819985864507444) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104422856315822102) (lf 8043699260418551283784) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3227913) (lf 1130494776941264932) (lf 3227913) (lf 3227913))) (node (node (lf 118759605059732) (lf 7896161312436369653788) (lf 118759605059732) (lf 118759605059732)) (node (lf 69823350956087) (lf 1080981565829988404) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658223678075989245982) (lf 1080980466318524500) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277119) (lf 138002266783818) (lf 3277119) (lf 3277119))) (node (node (lf 11208532131) (lf 7114014760) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167502018) (lf 9150548930943806783542) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136355549855972) (lf 1103486371437723656) (lf 136355549855972) (lf 136355549855972)) (node (lf 3359091) (lf 6493920523659648335884) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548869) (lf 3506559) (lf 972854491231813644) (lf 548869)) (node (lf 94569074278532) (lf 981896874993221672) (lf 94569074278532) (lf 94569074278532)) (node (lf 5973286981) (lf 1035933474257109050) (lf 5973286981) (lf 5973286981)) (node (lf 69826572574827) (lf 1103472078054785036) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 42334217805837) (lf 117653516009483) (lf 7010501423015074758682) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 8412580083304722071596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 925769) (lf 900825485704495168) (lf 925769) (lf 925769)) (node (lf 16712130791) (lf 1103512760656707606) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 1116978477548339228) (lf 828759099868315690) (lf 12013723795)) (node (lf 101717107957911) (lf 131948912001076) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901717) (lf 8855419050058031251528) (lf 8120901717) (lf 8120901717)) (node (lf 3211543) (lf 1130500274633703462) (lf 3211543) (lf 3211543))) (node (node (lf 1286173) (lf 85770363551772) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 8456585268) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 1080981566769725526) (lf 15369789635) (lf 15369789635)) (node (lf 3424597) (lf 1103500669518282826) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335443) (lf 3489988619) (lf 6051225691885624573972) (lf 1335443)) (node (lf 100617059360931) (lf 1026940568519524392) (lf 100617059360931) (lf 100617059360931)) (node (lf 50032947060803) (lf 963882476215304250) (lf 50032947060803) (lf 50032947060803)) (node (lf 131957436235950) (lf 1103512759985618956) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7527046280383705464964) (lf 981890277923356679) (lf 999889283538255904) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 918828890439909420) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 8855392024062220468288) (lf 14698602707) (lf 14698602707)) (node (lf 2056429) (lf 1130514567479771162) (lf 2056429) (lf 2056429))) (node (node (lf 954848892909928580) (lf 981870486714007580) (lf 1071975470918910040) (lf 954848892909928580)) (node (lf 12953526455) (lf 963880277192015924) (lf 12953526455) (lf 12953526455)) (node (lf 52232909840411) (lf 8043744298613848326220) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 138001058709546) (lf 3211559) (lf 3211559))) (node (node (lf 120956816359564) (lf 94566456066088) (lf 120956816359564) (lf 120956816359564)) (node (lf 15235375299) (lf 7527136373262611120182) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 9150666049822886068324) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490145) (lf 738665108095631368) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074084997) (lf 3892740107) (lf 7969732111551181389844) (lf 11074084997)) (node (lf 58827026571307) (lf 954857684640104492) (lf 58827026571307) (lf 58827026571307)) (node (lf 5167996997) (lf 1026938369496236090) (lf 5167996997) (lf 5167996997)) (node (lf 679987) (lf 1130507970007253012) (lf 679987) (lf 679987))) (node (node (lf 1433739) (lf 918820090991149084) (lf 7010510435711887654948) (lf 1433739)) (node (lf 91882494582086001678942224) (lf 1035922479409578028) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307415701) (lf 1026926276613275712) (lf 119311307415701) (lf 119311307415701)) (node (lf 3252619) (lf 138001460477984) (lf 3252619) (lf 3252619))) (node (node (lf 10134659209) (lf 864776898818342940) (lf 10134659209) (lf 10134659209)) (node (lf 532533) (lf 112158642372660) (lf 532533) (lf 532533)) (node (lf 14832804045) (lf 9150666036628746534988) (lf 14832804045) (lf 14832804045)) (node (lf 3260721) (lf 1103492971191943216) (lf 3260721) (lf 3260721))) (node (node (lf 14966579351) (lf 864791188308672552) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 9150485880549023481910) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911015) (lf 134699301470216) (lf 16040911015) (lf 16040911015)) (node (lf 3457387) (lf 972878683709308936) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9740205152082650513412) (lf 7113965579) (lf 7010501420816051503126) (lf 9740205152082650513412)) (node (lf 26941055131661) (lf 819749698637578284) (lf 26941055131661) (lf 26941055131661)) (node (lf 909391) (lf 126450951569466) (lf 909391) (lf 909391)) (node (lf 1728691) (lf 1103475377260806166) (lf 1728691) (lf 1728691))) (node (node (lf 401425) (lf 774704904928591900) (lf 8781623046772594769956) (lf 401425)) (node (lf 3691421747) (lf 981884780365135924) (lf 3691421747) (lf 3691421747)) (node (lf 16577667287) (lf 918844283602698312) (lf 16577667287) (lf 16577667287)) (node (lf 3178765) (lf 1130500274499485732) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 8043744272225569259548) (lf 1269787) (lf 1269787)) (node (lf 69823216672799) (lf 1035947767908483124) (lf 69823216672799) (lf 69823216672799)) (node (lf 1004422578034032798) (lf 1080980467258097748) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195205) (lf 138003608961118) (lf 3195205) (lf 3195205))) (node (node (lf 11476983971) (lf 900825483422728232) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 8855419040162426601526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136355549839560) (lf 1103492968507588616) (lf 136355549839560) (lf 136355549839560)) (node (lf 3252619) (lf 7453151215494289850380) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286731) (lf 85765396856843) (lf 7453232280287582666764) (lf 286731)) (node (lf 125355869642884) (lf 1117004865827602472) (lf 125355869642884) (lf 125355869642884)) (node (lf 1477229061188648968) (lf 105561572507706) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 62129856897103) (lf 1130496974353940492) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 81000834017453136398098442) (lf 125351036928007) (lf 8191120065332397817882) (lf 81000834017453136398098442)) (node (lf 3288719399) (lf 864785694911365164) (lf 3288719399) (lf 3288719399)) (node (lf 12396716463577138528272) (lf 7896125303430559924288) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16577781943) (lf 1103472078994309146) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 7379517370382741323804) (lf 7969903260431649685546) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 918839882200645684) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762043093) (lf 1035937872572366920) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162395) (lf 1103489671985922086) (lf 3162395) (lf 3162395))) (node (node (lf 15944730714125) (lf 94561892663336) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953567416) (lf 864791188308705334) (lf 12953567416) (lf 12953567416)) (node (lf 1035953273856082082) (lf 1026940570264436826) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408215) (lf 1103503968992739416) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1089541) (lf 136348770959400) (lf 828747003763834900) (lf 1089541)) (node (lf 126456052375714) (lf 1117018059967332392) (lf 126456052375714) (lf 126456052375714)) (node (lf 58829979607107) (lf 112157300195386) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407076245678) (lf 134700106776596) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647185) (lf 1026932871938015243) (lf 101166881308704) (lf 647185)) (node (lf 12819226791) (lf 9150539918246993887276) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 8412679173491640680512) (lf 14698569875) (lf 14698569875)) (node (lf 1941725) (lf 1130534358689366042) (lf 1941725) (lf 1941725))) (node (node (lf 10256777044238822162438) (lf 1080949679992553500) (lf 8191327250706466537534) (lf 10256777044238822162438)) (node (lf 136352328261814) (lf 109958276907060) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558295504352788506) (lf 963882478899740748) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408169) (lf 1103492970789290026) (lf 3408169) (lf 3408169))) (node (node (lf 4228128799) (lf 109955995041832) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 8412580088802280210486) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012121219110) (lf 1117019159881777254) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424613) (lf 6272631650169745866760) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221601413) (lf 109955995041803) (lf 828759098391920660) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 1035922479140732972) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871749) (lf 1117010363385823290) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007267) (lf 1103500665894404116) (lf 2007267) (lf 2007267))) (node (node (lf 1695919) (lf 1116978477548240924) (lf 7969759141945038684196) (lf 1695919)) (node (lf 132503030849709) (lf 1080958476085968940) (lf 132503030849709) (lf 132503030849709)) (node (lf 9002984002601856041108) (lf 1035933475868033088) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3416479) (lf 138002265882656) (lf 3416479) (lf 3416479))) (node (node (lf 14563860617) (lf 9150485866255372320796) (lf 14563860617) (lf 14563860617)) (node (lf 434205) (lf 116555346772020) (lf 434205) (lf 434205)) (node (lf 1826911) (lf 9150548947436481200212) (lf 1826911) (lf 1826911)) (node (lf 3506485) (lf 1130525564072607792) (lf 3506485) (lf 3506485))) (node (node (lf 2214830097) (lf 100064014286888) (lf 2214830097) (lf 2214830097)) (node (lf 112713432342661) (lf 918834386655871030) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504023753) (lf 1103473177297993736) (lf 15504023753) (lf 15504023753)) (node (lf 3285391) (lf 8191327221019652587528) (lf 3285391) (lf 3285391)))) (node (node (node (lf 109960827576452) (lf 136348770959412) (lf 972878684648833046) (lf 109960827576452)) (node (lf 26941055082509) (lf 954857684640153644) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695947) (lf 131948912394298) (lf 1695947) (lf 1695947)) (node (lf 2007253) (lf 134702523662358) (lf 2007253) (lf 2007253))) (node (node (lf 96766755176584) (lf 819740897712701468) (lf 828759099599880230) (lf 96766755176584)) (node (lf 12282388643) (lf 1080963973643681844) (lf 12282388643) (lf 12282388643)) (node (lf 16577716439) (lf 8855392028460266979400) (lf 16577716439) (lf 16577716439)) (node (lf 3293453) (lf 1130507971080994852) (lf 3293453) (lf 3293453))) (node (node (lf 50031738707987) (lf 9150548916650155622428) (lf 50031738707987) (lf 50031738707987)) (node (lf 96114251522628260181950494) (lf 119855223881780) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1004422578034032798) (lf 8855419057754612645974) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162443) (lf 1103492972131467326) (lf 3162443) (lf 3162443))) (node (node (lf 15235113123) (lf 1026926274868150312) (lf 15235113123) (lf 15235113123)) (node (lf 15503794371) (lf 8855464076158700388406) (lf 15503794371) (lf 15503794371)) (node (lf 1630363545429098570) (lf 1103503963624030216) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3449251) (lf 5682272791614206427148) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864776894657298439) (lf 882806691430170636) (lf 77978150488493595035746308)) (node (lf 56628003282983) (lf 1035944469373550632) (lf 56628003282983) (lf 56628003282983)) (node (lf 1777865) (lf 981894675969933370) (lf 1777865) (lf 1777865)) (node (lf 61030076833871) (lf 138001058463756) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 112710479126669) (lf 7114014731) (lf 8191210137324945391642) (lf 112710479126669)) (node (lf 4228243499) (lf 9150485875051465343020) (lf 4228243499) (lf 4228243499)) (node (lf 5704933395) (lf 918839884214009920) (lf 5704933395) (lf 5704933395)) (node (lf 206716307161176) (lf 1130496975293464602) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10182981046450943836164) (lf 8412535038512355262492) (lf 999900284157935664) (lf 10182981046450943836164)) (node (lf 100617327796375) (lf 1026926274868150324) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885015) (lf 1117002666804592712) (lf 16711885015) (lf 16711885015)) (node (lf 3293467) (lf 1130522264866586662) (lf 3293467) (lf 3293467))) (node (node (lf 2214830093) (lf 954857684640038952) (lf 2214830093) (lf 2214830093)) (node (lf 5033730115) (lf 963870381587251254) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 1080983764853407834) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391835) (lf 1130534363252768862) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630585349) (lf 94567328596012) (lf 747678904554356756) (lf 4630585349)) (node (lf 26940786663433) (lf 136347495776296) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 963886874261880890) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194289) (lf 1103473178103300116) (lf 16175194289) (lf 16175194289))) (node (node (lf 647199) (lf 117654858416135) (lf 882809985133166624) (lf 647199)) (node (lf 35737416622121) (lf 8486484153190006341676) (lf 35737416622121) (lf 35737416622121)) (node (lf 46734814781461) (lf 963875881829974080) (lf 46734814781461) (lf 46734814781461)) (node (lf 1720444884563640382) (lf 137999849668640) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12282159251) (lf 7527136358968959959068) (lf 12282159251) (lf 12282159251)) (node (lf 3959775259) (lf 954875276826345524) (lf 3959775259) (lf 3959775259)) (node (lf 9224371956933029675210) (lf 9150566957436944203852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244331) (lf 1103503965905731626) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 119852807651368) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150469) (lf 9150449851752004452406) (lf 55530505150469) (lf 55530505150469)) (node (lf 1958119) (lf 1103458883646619656) (lf 1958119) (lf 1958119)) (node (lf 3359079) (lf 828753600028393480) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7231862348606289805445) (lf 116553870114827) (lf 7969849205141493235732) (lf 7231862348606289805445)) (node (lf 783720904639398026) (lf 94566456131628) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990904631520952460) (lf 119853881704506) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023651) (lf 1130534358286712852) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 774704901707366428) (lf 909828290805055524) (lf 2214731789)) (node (lf 132503030833297) (lf 1080958477025542188) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775720983) (lf 1080969472141819968) (lf 52232775720983) (lf 52232775720983)) (node (lf 3547567) (lf 138003608223776) (lf 3547567) (lf 3547567))) (node (node (lf 14564139157) (lf 8486421093999130017820) (lf 14564139157) (lf 14564139157)) (node (lf 35738356244535) (lf 981902372551442484) (lf 35738356244535) (lf 35738356244535)) (node (lf 8523604047) (lf 9150611997831264501844) (lf 8523604047) (lf 8523604047)) (node (lf 3522871) (lf 138001461477438) (lf 3522871) (lf 3522871))) (node (node (lf 2617548835) (lf 116553870164008) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 9150539923744552026166) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712081637) (lf 1103478674856214536) (lf 16712081637) (lf 16712081637)) (node (lf 3408241) (lf 666609712812425228) (lf 3408241) (lf 3408241)))) (node (node (node (lf 352267) (lf 864791188308672523) (lf 7969876227838769135638) (lf 352267)) (node (lf 97318390292645) (lf 1035922479140782124) (lf 97318390292645) (lf 97318390292645)) (node (lf 1958095) (lf 131949851967546) (lf 1958095) (lf 1958095)) (node (lf 8121147479) (lf 1103489670912180246) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 918820090991247388) (lf 909828290939273254) (lf 1812127763)) (node (lf 1387137825643986964) (lf 109955995090996) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1777753) (lf 8412679177889687191624) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 1103500666968145956) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897410068490) (lf 9150566931048665137180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935550638) (lf 1117018059967332404) (lf 105565935550638) (lf 105565935550638)) (node (lf 729121) (lf 1026938369899003990) (lf 729121) (lf 729121)) (node (lf 3342667) (lf 1130525565012131902) (lf 3342667) (lf 3342667))) (node (node (lf 29140078370853) (lf 918844280247222312) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503909059) (lf 1080963974583681078) (lf 15503909059) (lf 15503909059)) (node (lf 16175177957) (lf 1103463281961631756) (lf 16175177957) (lf 16175177957)) (node (lf 3187075) (lf 828747003226963980) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3408255) (lf 765688905285763084) (lf 90117)) (node (lf 88255274414894044026257412) (lf 1117002666804314152) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 126458200178888) (lf 963875879145439290) (lf 126458200178888) (lf 126458200178888)) (node (lf 15906480301) (lf 1130488178260787212) (lf 15906480301) (lf 15906480301))) (node (node (lf 1663115) (lf 112159514787898) (lf 855768595756744730) (lf 1663115)) (node (lf 792728653582860428) (lf 7379562415175108132908) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 630857) (lf 8043681241621995257920) (lf 630857) (lf 630857)) (node (lf 7986798679) (lf 1130522263792844822) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 1035913683047710748) (lf 7969876236634862157862) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 125351036928052) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120901719) (lf 8412697192288196706376) (lf 8120901719) (lf 8120901719)) (node (lf 3227925) (lf 1103475378334548006) (lf 3227925) (lf 3227925))) (node (node (lf 981871590655615114) (lf 1026906485403975708) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1581121) (lf 126452293746740) (lf 1581121) (lf 1581121)) (node (lf 6778806339) (lf 1117010363385987158) (lf 6778806339) (lf 6778806339)) (node (lf 3342673) (lf 1103500669115629636) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204363) (lf 94560953106439) (lf 7969849200743446724620) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 117654858416168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490495625) (lf 1117002666804314170) (lf 13490495625) (lf 13490495625)) (node (lf 110621361578709332299202606) (lf 1103500665357533196) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 112711552966797) (lf 136348770959418) (lf 792723697592205344) (lf 112711552966797)) (node (lf 11879702699) (lf 918828889097732140) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 8412670166292385923136) (lf 14698586323) (lf 14698586323)) (node (lf 16711884985) (lf 1103489671180615706) (lf 16711884985) (lf 16711884985))) (node (node (lf 14295474325) (lf 918820090991296540) (lf 999906881764573252) (lf 14295474325)) (node (lf 9076626847213796245654) (lf 105561572507700) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117012018962530504) (lf 8486457149184428113996) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3195173) (lf 1103478677137915946) (lf 3195173) (lf 3195173))) (node (node (lf 120956816408724) (lf 94565113888808) (lf 120956816408724) (lf 120956816408724)) (node (lf 1663171) (lf 1080963973643714614) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 1117012562812010586) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 666607513789169672) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 94565113888779) (lf 6272631656766815633428) (lf 4630814725)) (node (lf 1333091880732491784) (lf 864785690750517292) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 981897982156300426) (lf 1117009263874179130) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974899) (lf 1130500273425743892) (lf 974899) (lf 974899))) (node (node (lf 1433745) (lf 85765396955164) (lf 999910174259494944) (lf 1433745)) (node (lf 62126769446953) (lf 8855464070661142249516) (lf 62126769446953) (lf 62126769446953)) (node (lf 1531272257522401300) (lf 9150566950839874437184) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195139) (lf 16443179040) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145171) (lf 864776897476165660) (lf 118209782145171) (lf 118209782145171)) (node (lf 483381) (lf 112157300195380) (lf 483381) (lf 483381)) (node (lf 14832853205) (lf 1080976068272013388) (lf 14832853205) (lf 14832853205)) (node (lf 3178801) (lf 1130507971886301232) (lf 3178801) (lf 3178801))) (node (node (lf 12819095707) (lf 136347495333928) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853827) (lf 8043681236124437119030) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040911075) (lf 1130485978969063432) (lf 16040911075) (lf 16040911075)) (node (lf 3359083) (lf 7969786148149640167432) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9740061023700435124228) (lf 125351036878859) (lf 8191048005539336503318) (lf 9740061023700435124228)) (node (lf 1417261) (lf 8486322023603420708908) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1080989262411497530) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 1130493676490096662) (lf 2056371) (lf 2056371))) (node (node (lf 139273) (lf 8043555121041219354652) (lf 7969849213937586257956) (lf 139273)) (node (lf 1080969475564880016) (lf 918834384642424884) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14564384979) (lf 8486421118188385828936) (lf 14564384979) (lf 14564384979)) (node (lf 3260681) (lf 1103475378200330276) (lf 3260681) (lf 3260681))) (node (node (lf 972878684649324680) (lf 8412670146501176623132) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 34638576148527) (lf 1117010363385823284) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245099727) (lf 1117009263874359380) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309887) (lf 134704671424600) (lf 3309887) (lf 3309887))) (node (node (lf 11476967587) (lf 131948912001064) (lf 11476967587) (lf 11476967587)) (node (lf 7822338331541218279556) (lf 963870384271835190) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131956832239816) (lf 1130507969201946632) (lf 131956832239816) (lf 131956832239816)) (node (lf 3391859) (lf 828743704692031500) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286727) (lf 3539327) (lf 828752500785184780) (lf 286727)) (node (lf 125355869642914) (lf 1026932871938015272) (lf 125355869642914) (lf 125355869642914)) (node (lf 4899512329) (lf 105560230330426) (lf 4899512329) (lf 4899512329)) (node (lf 62129856929871) (lf 1130493675819008012) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 80999653353768227677749252) (lf 117657073008698) (lf 7969732114849716273178) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 864785693569187884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 598033) (lf 8855337980866691924032) (lf 598033) (lf 598033)) (node (lf 16712130775) (lf 1130534358420930582) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 85770363109404) (lf 7453340383171314171946) (lf 14161207443)) (node (lf 105015777091751) (lf 136347495383092) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865737) (lf 9150566955237920948296) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227927) (lf 134702523793446) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236565) (lf 1116978477951549468) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 1117024657037197364) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 1117010363788755030) (lf 15369789603) (lf 15369789603)) (node (lf 3473749) (lf 1130522267282505802) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597587) (lf 100059182333963) (lf 6125012668180596998164) (lf 1597587)) (node (lf 127005875298467) (lf 1080983764853276712) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829040083011) (lf 981896874993221690) (lf 58829040083011) (lf 58829040083011)) (node (lf 1080995317645164718) (lf 1130534357749841932) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7527046286980976582794) (lf 981890281211904064) (lf 792724797103849504) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 7896161321232462676012) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 9150539929242110165056) (lf 14430134467) (lf 14430134467)) (node (lf 2056413) (lf 1103500666297057306) (lf 2056413) (lf 2056413))) (node (node (lf 1237015) (lf 1026906483658801180) (lf 1071978769453793374) (lf 1237015)) (node (lf 136902151184567) (lf 981894675969933364) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224275530) (lf 8412679180088710447180) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227943) (lf 1130507971483648042) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 100059182432296) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 7822284278442500816950) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 1080989263351119972) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3514795) (lf 747672307484590088) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 9328607284) (lf 828753600833699860) (lf 13221568645)) (node (lf 58827831877675) (lf 963864884029063212) (lf 58827831877675) (lf 58827831877675)) (node (lf 5167996941) (lf 1035945568885194810) (lf 5167996941) (lf 5167996941)) (node (lf 1666396739890462770) (lf 1103489670777962516) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695883) (lf 963856087935942684) (lf 7969741127546529169444) (lf 1695883)) (node (lf 91882494649641645491191824) (lf 8855473077860397006892) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 121510330671253) (lf 1035933474525855808) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260675) (lf 134703328296992) (lf 3260675) (lf 3260675))) (node (node (lf 12416376981) (lf 7527172387765978988572) (lf 12416376981) (lf 12416376981)) (node (lf 532525) (lf 963886874261880884) (lf 532525) (lf 532525)) (node (lf 14832803997) (lf 1117004866230616140) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 1130514568956166192) (lf 3309873) (lf 3309873))) (node (node (lf 14966841503) (lf 918834384642424872) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 900819989488533558) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577781927) (lf 137997836353544) (lf 16577781927) (lf 16577781927)) (node (lf 3506539) (lf 999900281473581064) (lf 3506539) (lf 3506539)))) (node (node (node (lf 9740205152083120300038) (lf 9329000500) (lf 828753600967917590) (lf 9740205152083120300038)) (node (lf 3020251173) (lf 864785690750566444) (lf 3020251173) (lf 3020251173)) (node (lf 6375989323) (lf 1080990361923141690) (lf 6375989323) (lf 6375989323)) (node (lf 9224480056518695862450) (lf 1130496975025029142) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9731940489) (lf 8855211860285916020764) (lf 828755801064947750) (lf 9731940489)) (node (lf 3959873587) (lf 1026920777309929524) (lf 3959873587) (lf 3959873587)) (node (lf 14564384919) (lf 7896161336625625464904) (lf 14564384919) (lf 14564384919)) (node (lf 3195149) (lf 134702523777060) (lf 3195149) (lf 3195149))) (node (node (lf 50029725442067) (lf 8412679153700431380508) (lf 50029725442067) (lf 50029725442067)) (node (lf 96111964126363120197550110) (lf 119853881704500) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610177982622) (lf 1117009264277127252) (lf 122610177982622) (lf 122610177982622)) (node (lf 3227973) (lf 134706147819630) (lf 3227973) (lf 3227973))) (node (node (lf 12013854883) (lf 918839882200645672) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167501956) (lf 9150566945342316298294) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030076801099) (lf 1130514566271811592) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375481) (lf 7969660049559096819724) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 85771235524636) (lf 828755799320117260) (lf 286739)) (node (lf 1368103) (lf 112158642372648) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 918844280247222330) (lf 14564270277) (lf 14564270277)) (node (lf 69826572574799) (lf 1103478675124649996) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 81000834017453136398098436) (lf 125351036928011) (lf 882806692369694746) (lf 81000834017453136398098436)) (node (lf 4228259887) (lf 7822320301741961707564) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 8043699256020504772672) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 1130493676758532122) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 7527091322972686172188) (lf 8781650071668893925418) (lf 1220629)) (node (lf 135802102669463) (lf 954868679756480564) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384981) (lf 8855473093253559795784) (lf 14564384981) (lf 14564384981)) (node (lf 3195163) (lf 1103492970520854566) (lf 3195163) (lf 3195163))) (node (node (lf 1946378261) (lf 864785690750451752) (lf 1946378261) (lf 1946378261)) (node (lf 12953567408) (lf 900819985864540214) (lf 12953567408) (lf 12953567408)) (node (lf 1876069) (lf 1035947768177016922) (lf 1876069) (lf 1876069)) (node (lf 3424599) (lf 1130525566756962392) (lf 3424599) (lf 3424599)))) (node (node (node (lf 872488965) (lf 94561490010123) (lf 7010456383720266088468) (lf 872488965)) (node (lf 126456052433063) (lf 125352782102568) (lf 126456052433063) (lf 126456052433063)) (node (lf 99739700883462732043010058) (lf 1080976068271767610) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 137998641659924) (lf 1974385) (lf 1974385))) (node (node (lf 253963) (lf 112157300195339) (lf 107764488110112) (lf 253963)) (node (lf 16040452263) (lf 954857687458938924) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 963875880487796800) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 137455329968348) (lf 134701180551200) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10256777044239291965446) (lf 1116978477548388380) (lf 8781650082664010203198) (lf 10256777044239291965446)) (node (lf 4228341803) (lf 1080973869248479284) (lf 4228341803) (lf 4228341803)) (node (lf 122610379350171) (lf 8486484170782192386124) (lf 122610379350171) (lf 122610379350171)) (node (lf 3457321) (lf 1130514568553513002) (lf 3457321) (lf 3457321))) (node (node (lf 6375612447) (lf 112155286732840) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 8486367065097252634678) (lf 55530505183301) (lf 55530505183301)) (node (lf 1612353544697692198) (lf 1117024657037197418) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3457381) (lf 828752500516749320) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074183301) (lf 112155286732807) (lf 882806691967041556) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 94565113954348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 117656200593466) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 1130522263658627092) (lf 2007251) (lf 2007251))) (node (node (lf 927837191354318986) (lf 85770363011100) (lf 828759099465662500) (lf 927837191354318986)) (node (lf 132504104607919) (lf 1116987273641803820) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003002017000365523092) (lf 1080969471202246720) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3449251) (lf 134704670638112) (lf 3449251) (lf 3449251))) (node (node (lf 14564139159) (lf 900805695837372444) (lf 14564139159) (lf 14564139159)) (node (lf 368669) (lf 1080980466318344244) (lf 368669) (lf 368669)) (node (lf 6376087639) (lf 963886876946251860) (lf 6376087639) (lf 6376087639)) (node (lf 3522869) (lf 1103512762401538096) (lf 3522869) (lf 3522869))) (node (node (lf 4362346525) (lf 105557411708968) (lf 4362346525) (lf 4362346525)) (node (lf 125908377215173) (lf 9150503894947532996662) (lf 125908377215173) (lf 125908377215173)) (node (lf 16712081639) (lf 1130494775062216712) (lf 16712081639) (lf 16712081639)) (node (lf 3309935) (lf 8781623031379431981064) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1138699) (lf 8456142859) (lf 999900282413105174) (lf 1138699)) (node (lf 3288702989) (lf 963864884029112364) (lf 3288702989) (lf 3288702989)) (node (lf 14966972619) (lf 136347495776314) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 138001058545686) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 85765799706652) (lf 7969786164642314584102) (lf 1204243)) (node (lf 12282388627) (lf 1116992771199516724) (lf 12282388627) (lf 12282388627)) (node (lf 14967038103) (lf 9150539933640156676168) (lf 14967038103) (lf 14967038103)) (node (lf 3326221) (lf 1103489671851704356) (lf 3326221) (lf 3326221))) (node (node (lf 85231410240267290920763402) (lf 963856090620674076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691372719) (lf 1035953265466703924) (lf 106115691372719) (lf 106115691372719)) (node (lf 778329) (lf 9150566962934502342742) (lf 778329) (lf 778329)) (node (lf 3195211) (lf 1130514569895690302) (lf 3195211) (lf 3195211))) (node (node (lf 8338730055520019054755) (lf 105560230330408) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430101705) (lf 1026920779055136822) (lf 14430101705) (lf 14430101705)) (node (lf 1630363545429098538) (lf 1130525561388253192) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3473785) (lf 6051225687487578062860) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 918820095219302428) (lf 909828289194442764) (lf 1138821)) (node (lf 56628540153895) (lf 116555346772008) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270217) (lf 1026930672914726970) (lf 14564270217) (lf 14564270217)) (node (lf 69826438324303) (lf 1130507969470382092) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552868493) (lf 9329000506) (lf 7969903251635556663322) (lf 112711552868493)) (node (lf 7449468971) (lf 900814491930394668) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 8855355995265201438784) (lf 6107619411) (lf 6107619411)) (node (lf 25233924214) (lf 1130500273828397082) (lf 25233924214) (lf 25233924214))) (node (node (lf 10537312403) (lf 819740901202378780) (lf 882809992917844030) (lf 10537312403)) (node (lf 105015642742935) (lf 1035933474257109044) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762026697) (lf 109959619362888) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178785) (lf 1103503965637296166) (lf 3178785) (lf 3178785))) (node (node (lf 86322065875085) (lf 963864884028997672) (lf 86322065875085) (lf 86322065875085)) (node (lf 1614019) (lf 981884780365168694) (lf 1614019) (lf 1614019)) (node (lf 1603336999258325028) (lf 1117012562409242714) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440987) (lf 5460866824533992112136) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409392645) (lf 918828887084204043) (lf 765693303332274196) (lf 1409392645)) (node (lf 26940786647049) (lf 8456585256) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416455883) (lf 981901273039798330) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177905) (lf 1130494775867523092) (lf 16175177905) (lf 16175177905))) (node (node (lf 647215) (lf 117654858416139) (lf 972881979022753824) (lf 647215)) (node (lf 62126769446959) (lf 981879283881033772) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 8412697187890150195264) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884563509310) (lf 134701583253536) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14429642899) (lf 7822284264148849655836) (lf 14429642899) (lf 14429642899)) (node (lf 34638576115755) (lf 963882476215304244) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224371956933029675162) (lf 981896877409255500) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260715) (lf 1130525563669954602) (lf 3260715) (lf 3260715))) (node (node (lf 4228112407) (lf 125351036878888) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021381) (lf 864791192469504054) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040911015) (lf 1130480481410842632) (lf 16040911015) (lf 16040911015)) (node (lf 3408231) (lf 7969741112153366380552) (lf 3408231) (lf 3408231)))) (node (node (node (lf 73735) (lf 116557561364532) (lf 8191264177221939052564) (lf 73735)) (node (lf 783720904639398026) (lf 819749694074175532) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1062962225558880396) (lf 1080983764853276730) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023635) (lf 1130488178931875862) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 7084324429206577840156) (lf 972878685588357156) (lf 3288473613)) (node (lf 132504104607889) (lf 1116987274044571692) (lf 132504104607889) (lf 132504104607889)) (node (lf 12618104422856315822162) (lf 1116998269160849472) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3383707) (lf 134706147213344) (lf 3383707) (lf 3383707))) (node (node (lf 14564139145) (lf 918820093004709916) (lf 14564139145) (lf 14564139145)) (node (lf 35738356244527) (lf 1026938369496236084) (lf 35738356244527) (lf 35738356244527)) (node (lf 8523603999) (lf 1035944469642133588) (lf 8523603999) (lf 8523603999)) (node (lf 3391803) (lf 134703329247300) (lf 3391803) (lf 3391803))) (node (node (lf 2885984291) (lf 119852807700520) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 954863185017077814) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175112393) (lf 1130500272620437512) (lf 16175112393) (lf 16175112393)) (node (lf 3441009) (lf 6051198665889813790732) (lf 3441009) (lf 3441009)))) (node (node (node (lf 614411) (lf 1116992772475125814) (lf 738675003700281370) (lf 614411)) (node (lf 97318390292621) (lf 94565114003500) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 136347898544186) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 1130511268676403222) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422773267) (lf 954848888547082268) (lf 972878685722574886) (lf 3422773267)) (node (lf 1499191) (lf 112155286782004) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 963880278534307912) (lf 5973401685) (lf 5973401685)) (node (lf 3260687) (lf 1103503965503078436) (lf 3260687) (lf 3260687))) (node (node (lf 120407194837147) (lf 981870489130188828) (lf 120407194837147) (lf 120407194837147)) (node (lf 105565935550622) (lf 125352782102580) (lf 105565935550622) (lf 105565935550622)) (node (lf 193520355442720) (lf 8855464093750886432854) (lf 193520355442720) (lf 193520355442720)) (node (lf 3391821) (lf 1103512763341062206) (lf 3391821) (lf 3391821))) (node (node (lf 55528357437477) (lf 954873077803057192) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503909071) (lf 1116992771602710582) (lf 15503909071) (lf 15503909071)) (node (lf 16175177933) (lf 1130484879725854732) (lf 16175177933) (lf 16175177933)) (node (lf 3219847) (lf 7010456379322219577356) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 101164465258508) (lf 155653)) (node (lf 125905692565667) (lf 954875276826345512) (lf 125905692565667) (lf 125905692565667)) (node (lf 126458200178882) (lf 981890277923356730) (lf 126458200178882) (lf 126458200178882)) (node (lf 1957999) (lf 134699569905676) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 116553870163979) (lf 972862187813208090) (lf 1155085)) (node (lf 1062946280693907620) (lf 7527136367765052981292) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7583932489) (lf 8412616123096857378880) (lf 7583932489) (lf 7583932489)) (node (lf 7986798647) (lf 1103503964563554326) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 85769020932124) (lf 8191327237512327004198) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 126450682773556) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882121) (lf 8486484168583169130568) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277077) (lf 1130496976098770982) (lf 3277077) (lf 3277077))) (node (node (lf 981870491076804746) (lf 1035913684658733084) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4362592305) (lf 131948912394292) (lf 4362592305) (lf 4362592305)) (node (lf 7181492323) (lf 117656200757334) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 1103512763743715396) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335435) (lf 94560953106443) (lf 8191264172823892541452) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 1117010363385823272) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270217) (lf 109959619084346) (lf 14564270217) (lf 14564270217)) (node (lf 110621361574202983892762670) (lf 1103503963892465676) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 6346382602072256233604) (lf 8456192011) (lf 101166075904032) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 8855355984270085161004) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 8486457142587358347328) (lf 14295916739) (lf 14295916739)) (node (lf 1121531563521802424) (lf 1130511268944838682) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14295408773) (lf 954848888547131420) (lf 1071964475802632260) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 918844280247222324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 8855392030659290234956) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 1130500274902138922) (lf 3227941) (lf 3227941))) (node (node (lf 120956816408716) (lf 1080958476085461032) (lf 120956816408716) (lf 120956816408716)) (node (lf 1728707) (lf 1116992771199549494) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 1035953265735155812) (lf 15906676901) (lf 15906676901)) (node (lf 3408225) (lf 693629111553441800) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9463472261) (lf 94567329153068) (lf 828752501322055700) (lf 9463472261)) (node (lf 1400875) (lf 900814488306352172) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 116556688949306) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811091) (lf 134702523645972) (lf 811091) (lf 811091))) (node (node (lf 1695889) (lf 85765799608348) (lf 6272640672762163413028) (lf 1695889)) (node (lf 62125695639569) (lf 9150611975841031946284) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510330785989) (lf 981890280339488832) (lf 121510330785989) (lf 121510330785989)) (node (lf 3219847) (lf 16845832224) (lf 3219847) (lf 3219847))) (node (node (lf 118209782210711) (lf 8855301932278463594524) (lf 118209782210711) (lf 118209782210711)) (node (lf 483373) (lf 1080976068271767604) (lf 483373) (lf 483373)) (node (lf 14832853197) (lf 1117004865827848268) (lf 14832853197) (lf 14832853197)) (node (lf 3211569) (lf 1103489672657010736) (lf 3211569) (lf 3211569))) (node (node (lf 14966579355) (lf 8456142888) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 8486403093894271664182) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007335) (lf 1103466580228128776) (lf 15504007335) (lf 15504007335)) (node (lf 3391851) (lf 882806691161735176) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9740205138888510980100) (lf 126450682724363) (lf 6272631657866327261206) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 819749697295401004) (lf 26941055131685) (lf 26941055131685)) (node (lf 647243) (lf 1117018059967332410) (lf 647243) (lf 647243)) (node (lf 1859795) (lf 1103473178237517846) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 8412490002516081475612) (lf 7969903257133114802212) (lf 3288604689)) (node (lf 1080969475564863632) (lf 954863182198259764) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14967054551) (lf 918844282260521032) (lf 14967054551) (lf 14967054551)) (node (lf 3293449) (lf 1130496975964553252) (lf 3293449) (lf 3293449))) (node (node (lf 118759605059720) (lf 8855392004271011168284) (lf 118759605059720) (lf 118759605059720)) (node (lf 69823216705591) (lf 117656200593460) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245099679) (lf 116556689129556) (lf 122610245099679) (lf 122610245099679)) (node (lf 3350935) (lf 138003206307928) (lf 3350935) (lf 3350935))) (node (node (lf 12013838499) (lf 136347495383080) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 8412697182392592056374) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136354878750920) (lf 1103489669972656136) (lf 136354878750920) (lf 136354878750920)) (node (lf 3424627) (lf 7010429357724455305228) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548871) (lf 774704907143184412) (lf 7969732107153134878732) (lf 548871)) (node (lf 1026915284114751620) (lf 112157300195368) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 1080969471201902650) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856929839) (lf 1103473177566429196) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 81000833945388945089052676) (lf 119852807700491) (lf 828753601236353050) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 8855301941074556616748) (lf 1433647) (lf 1433647)) (node (lf 7583899665) (lf 9150485886046581620800) (lf 7583899665) (lf 7583899665)) (node (lf 16712130743) (lf 134700509429786) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 819740897981153308) (lf 8191210146121038413866) (lf 12013756563)) (node (lf 105015777091735) (lf 8456192052) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901705) (lf 981894678385999944) (lf 8120901705) (lf 8120901705)) (node (lf 3277079) (lf 138001058676774) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236557) (lf 94561490010152) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624272048) (lf 131949851967540) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007363) (lf 8486529214475047567450) (lf 15504007363) (lf 15504007363)) (node (lf 3490133) (lf 1130525565817438282) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597603) (lf 112155286634503) (lf 6272586620770541846548) (lf 1597603)) (node (lf 100067236438178) (lf 119855223881768) (lf 100067236438178) (lf 100067236438178)) (node (lf 58829979623499) (lf 1026932871938015290) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957436039342) (lf 1130485979774369812) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 7527046286980775231620) (lf 105560230330375) (lf 101166210138144) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 8412670155297269645356) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 954868682575216704) (lf 14430134419) (lf 14430134419)) (node (lf 2007277) (lf 1130522264061280282) (lf 2007277) (lf 2007277))) (node (node (lf 10256632915856606773254) (lf 1035913683047759900) (lf 7969876249829001691198) (lf 10256632915856606773254)) (node (lf 16711622839) (lf 1026930672914726964) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275482) (lf 8855401037858544992332) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260711) (lf 1103489672254357546) (lf 3260711) (lf 3260711))) (node (node (lf 2214846491) (lf 3892740136) (lf 2214846491) (lf 2214846491)) (node (lf 55530505150531) (lf 7896071254737473241142) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892455) (lf 1117019159479009382) (lf 1892455) (lf 1892455)) (node (lf 3375461) (lf 792708304429383688) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000375941) (lf 105557411659783) (lf 7969759133148945661972) (lf 10000375941)) (node (lf 58827831894059) (lf 981879282806980652) (lf 58827831894059) (lf 58827831894059)) (node (lf 5167947789) (lf 117654858416186) (lf 5167947789) (lf 5167947789)) (node (lf 2023669) (lf 1103492969312894996) (lf 2023669) (lf 2023669))) (node (node (lf 1433759) (lf 1026906483658653724) (lf 828755800930730020) (lf 1433759)) (node (lf 91882494649641645491159056) (lf 9150620983040286703660) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9003002018649834406084) (lf 8855473088855513284672) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3285391) (lf 138001863180320) (lf 3285391) (lf 3285391))) (node (node (lf 14563860629) (lf 8486403079600620503068) (lf 14563860629) (lf 14563860629)) (node (lf 532509) (lf 1026937269984591924) (lf 532509) (lf 532509)) (node (lf 14832738461) (lf 8412679184486756958292) (lf 14832738461) (lf 14832738461)) (node (lf 3391797) (lf 1103500667773452336) (lf 3391797) (lf 3391797))) (node (node (lf 999903581552459926) (lf 981884780365135912) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747322053) (lf 7896125297933001785398) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175128805) (lf 1103472077786349576) (lf 16175128805) (lf 16175128805)) (node (lf 3539307) (lf 1071957875511640072) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13490004101) (lf 131948911951883) (lf 7453250300183650320406) (lf 13490004101)) (node (lf 24741897609229) (lf 900814488306401324) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 1117019159478976570) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 1103478675795738646) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 9150359765465805717532) (lf 7453250308979743342630) (lf 11879456909)) (node (lf 3691405347) (lf 1035927976698888244) (lf 3691405347) (lf 3691405347)) (node (lf 14967038163) (lf 8486457146985404858440) (lf 14967038163) (lf 14967038163)) (node (lf 3244301) (lf 138001058660388) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 963856089278496796) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251527134608856825886) (lf 1080983764853276724) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 122610177917086) (lf 8412697199984778100822) (lf 122610177917086) (lf 122610177917086)) (node (lf 3457353) (lf 138004682702958) (lf 3457353) (lf 3457353))) (node (node (lf 15235080355) (lf 954868679756480552) (lf 15235080355) (lf 15235080355)) (node (lf 13893181635) (lf 981884782781349942) (lf 13893181635) (lf 13893181635)) (node (lf 61030076604459) (lf 1103500665089097736) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408249) (lf 8191020978444014092300) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548883) (lf 85765799510027) (lf 8191120057635816423436) (lf 548883)) (node (lf 30239321546787) (lf 963886874261880872) (lf 30239321546787) (lf 30239321546787)) (node (lf 1646789) (lf 954873077803057210) (lf 1646789) (lf 1646789)) (node (lf 69826572574767) (lf 1130500272888872972) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112709673787525) (lf 126450682773515) (lf 972878684917268506) (lf 112709673787525)) (node (lf 7449485359) (lf 7896107278036934131756) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 8412634137495366893632) (lf 5839167571) (lf 5839167571)) (node (lf 1117028512710705334) (lf 1103473178505953306) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 46732801187861) (lf 7896026204447548293148) (lf 882806693846089776) (lf 46732801187861)) (node (lf 105015642841255) (lf 963875879145439284) (lf 105015642841255) (lf 105015642841255)) (node (lf 136903762043081) (lf 1035937873914544200) (lf 136903762043081) (lf 136903762043081)) (node (lf 3244315) (lf 1130514568285077542) (lf 3244315) (lf 3244315))) (node (node (lf 18143888187405) (lf 900814488306286632) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953518256) (lf 918834384642457654) (lf 12953518256) (lf 12953518256)) (node (lf 195719848542276) (lf 8855473103149164445786) (lf 195719848542276) (lf 195719848542276)) (node (lf 3490135) (lf 1103512765085892696) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409359877) (lf 94567328546860) (lf 7969687075554907602964) (lf 1409359877)) (node (lf 26940786663461) (lf 126450951569448) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 1117004865827602490) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210993) (lf 1103472078591655956) (lf 7584210993) (lf 7584210993))) (node (node (lf 385035) (lf 963886874261880843) (lf 118759604551712) (lf 385035)) (node (lf 16040583343) (lf 8412679162496524402732) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 8855401031261475225664) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 137999715434528) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517546408279781031942) (lf 85770363158556) (lf 8191327254005001420868) (lf 84023517546408279781031942)) (node (lf 4228341787) (lf 1117002666804314164) (lf 4228341787) (lf 4228341787)) (node (lf 122610245066907) (lf 981896876067078220) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162411) (lf 1103500667370799146) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 116553870114856) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 864791191127326774) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892579) (lf 136347898544234) (lf 1892579) (lf 1892579)) (node (lf 3506533) (lf 7010501413119470108680) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221666949) (lf 112155286732811) (lf 972878684514615316) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 1080958476085526572) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793849485) (lf 1026940568519524410) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007219) (lf 1130525562193559572) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 774704901304713244) (lf 7969786163542802956324) (lf 1187857)) (node (lf 106114751766673) (lf 94566456573996) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834291348) (lf 1116998268758081600) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3482023) (lf 138003205521440) (lf 3482023) (lf 3482023))) (node (node (lf 12416360585) (lf 8043699236229295472668) (lf 12416360585) (lf 12416360585)) (node (lf 11658630516849915559964) (lf 1117009263874179124) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 8523604059) (lf 981901274113589332) (lf 8523604059) (lf 8523604059)) (node (lf 3359031) (lf 1130534360165761072) (lf 3359031) (lf 3359031))) (node (node (lf 10625612834976808796176) (lf 109955995090984) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111478853765) (lf 918834387998048310) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175128777) (lf 1103475376321282056) (lf 16175128777) (lf 16175128777)) (node (lf 3342703) (lf 5534689831825006821388) (lf 3342703) (lf 3342703)))) (node (node (node (lf 106507) (lf 100059450884103) (lf 7969849206241004863510) (lf 106507)) (node (lf 3020201997) (lf 981879282807029804) (lf 3020201997) (lf 3020201997)) (node (lf 16040714443) (lf 8456585274) (lf 16040714443) (lf 16040714443)) (node (lf 8523817079) (lf 1103486372377247766) (lf 8523817079) (lf 8523817079))) (node (node (lf 1543675923) (lf 864776894657495068) (lf 855785095410728998) (lf 1543675923)) (node (lf 100067571941522) (lf 100064014286900) (lf 100067571941522) (lf 100067571941522)) (node (lf 16577650839) (lf 954873080621727816) (lf 16577650839) (lf 16577650839)) (node (lf 3162383) (lf 1103492970386636836) (lf 3162383) (lf 3162383))) (node (node (lf 85232590831888008332066826) (lf 981870487788011548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691372703) (lf 125351439925300) (lf 106115691372703) (lf 106115691372703)) (node (lf 6376071201) (lf 981902374967394390) (lf 6376071201) (lf 6376071201)) (node (lf 3244363) (lf 1103500668712976446) (lf 3244363) (lf 3244363))) (node (node (lf 1351717) (lf 1080969471201902632) (lf 1351717) (lf 1351717)) (node (lf 15503843529) (lf 1035927978309894198) (lf 15503843529) (lf 15503843529)) (node (lf 1630363545428901930) (lf 1103512759717183496) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506553) (lf 6125012663782550487052) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 981870490002604060) (lf 972878683977744396) (lf 1204357)) (node (lf 56628540203047) (lf 1117009263874179112) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646729) (lf 1035937872303685690) (lf 1646729) (lf 1646729)) (node (lf 69826438291535) (lf 1103489670241091596) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95118293049477) (lf 131948912001035) (lf 8191264180520473935898) (lf 95118293049477)) (node (lf 4228243495) (lf 7822338316140471222316) (lf 4228243495) (lf 4228243495)) (node (lf 5839151123) (lf 9150503900445091135552) (lf 5839151123) (lf 5839151123)) (node (lf 206716307161176) (lf 134702523695130) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14295408787) (lf 819740902544556060) (lf 972881985465417790) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 105560230330420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368585) (lf 9150666034429723279432) (lf 14564368585) (lf 14564368585)) (node (lf 3211553) (lf 1130525563401519142) (lf 3211553) (lf 3211553))) (node (node (lf 121506572230797) (lf 981879282806915112) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624713411) (lf 1026920777309962294) (lf 13624713411) (lf 13624713411)) (node (lf 195719848296484) (lf 119855224012890) (lf 195719848296484) (lf 195719848296484)) (node (lf 3473755) (lf 5682227753418909384712) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483134469) (lf 981879282806915079) (lf 101165002129428) (lf 2483134469)) (node (lf 1333091880732508196) (lf 131949851967528) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 120410282221763) (lf 1035944469373550650) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507124990128) (lf 1103475377126588436) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 81605370723245044590002182) (lf 136347495776263) (lf 999903577189629984) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 9150566939844758159404) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531272257522516036) (lf 8486484164185122619456) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1720444884026638398) (lf 138000118136864) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12282224791) (lf 8043645193033766928412) (lf 12282224791) (lf 12282224791)) (node (lf 34638576050203) (lf 981896874993221684) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029609626) (lf 8486529206778466173004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309867) (lf 1103512761998884906) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 126450682724392) (lf 6375596055) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 7527172402059630149686) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2023655) (lf 1103463281693196296) (lf 2023655) (lf 2023655)) (node (lf 3424615) (lf 6494019600652427411464) (lf 3424615) (lf 3424615)))) (node (node (node (lf 188423) (lf 117653515960331) (lf 8781623037976501747732) (lf 188423)) (node (lf 95669055742090) (lf 7084369473998944649260) (lf 95669055742090) (lf 95669055742090)) (node (lf 1062970472097464460) (lf 1117012562409111610) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023603) (lf 134700240994326) (lf 2023603) (lf 2023603))) (node (node (lf 139277) (lf 7379472334386467536924) (lf 999900283352629284) (lf 139277)) (node (lf 864788446912544912) (lf 100059450884148) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151126) (lf 7822338331533634011208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 138004682096672) (lf 3178761) (lf 3178761))) (node (node (lf 101165137297544) (lf 8855355975473992138780) (lf 101165137297544) (lf 101165137297544)) (node (lf 69823350956091) (lf 1035945568885194804) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451415) (lf 8855473099850629562452) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178813) (lf 138001864130628) (lf 3178813) (lf 3178813))) (node (node (lf 2886000675) (lf 125351036928040) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 8043744286519220420662) (lf 125907840311429) (lf 125907840311429)) (node (lf 16711983305) (lf 134702523547656) (lf 16711983305) (lf 16711983305)) (node (lf 3457393) (lf 6124985642184786214924) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1155211) (lf 105557411708939) (lf 747682203089240090) (lf 1155211)) (node (lf 95119232770189) (lf 1080958476085575724) (lf 95119232770189) (lf 95119232770189)) (node (lf 647241) (lf 7527172407557188288576) (lf 647241) (lf 647241)) (node (lf 8523800679) (lf 1103492969447112726) (lf 8523800679) (lf 8523800679))) (node (node (lf 5570256915) (lf 963856087936040988) (lf 999900283486847014) (lf 5570256915)) (node (lf 30239992635415) (lf 116553870164020) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603593) (lf 8855401035659521736776) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293455) (lf 1130525563267301412) (lf 3293455) (lf 3293455))) (node (node (lf 120407060603027) (lf 1026906484061798428) (lf 120407060603027) (lf 120407060603027)) (node (lf 105565935485086) (lf 126450951569460) (lf 105565935485086) (lf 105565935485086)) (node (lf 1859683) (lf 9150611998930776129622) (lf 1859683) (lf 1859683)) (node (lf 3490125) (lf 1130534361105285182) (lf 3490125) (lf 3490125))) (node (node (lf 55528894308389) (lf 963880277192015912) (lf 55528894308389) (lf 55528894308389)) (node (lf 117661570236610) (lf 900825483422728250) (lf 117661570236610) (lf 117661570236610)) (node (lf 16175177901) (lf 1103464381473275916) (lf 16175177901) (lf 16175177901)) (node (lf 3416479) (lf 7969687071156861091852) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3473791) (lf 855760899175350284) (lf 286725)) (node (lf 125905692565637) (lf 963882476215304232) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 1026926274868150330) (lf 1646665) (lf 1646665)) (node (lf 62129856929895) (lf 137998104789004) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 24740152582149) (lf 116557561364538) (lf 6272631660065350516762) (lf 24740152582149)) (node (lf 1062946280693907596) (lf 8043645201829859950636) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 925773) (lf 8486403099391829803072) (lf 925773) (lf 925773)) (node (lf 7986667575) (lf 1130525562327777302) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403111059) (lf 1080949679992504348) (lf 8781650069469870669862) (lf 10403111059)) (node (lf 101717107957927) (lf 7114014772) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385289) (lf 981894677043822664) (lf 5973385289) (lf 5973385289)) (node (lf 3162391) (lf 1103478676869480486) (lf 3162391) (lf 3162391))) (node (node (lf 981871590588432522) (lf 1080949679992946716) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362592289) (lf 136347495776308) (lf 4362592289) (lf 4362592289)) (node (lf 15504023779) (lf 9150666042126304673878) (lf 15504023779) (lf 15504023779)) (node (lf 3391829) (lf 1130534361507938372) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597579) (lf 94567328481320) (lf 5682272796012252938260) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 117656200593448) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 954875276826345530) (lf 1663051) (lf 1663051)) (node (lf 131957436235982) (lf 1130525561656688652) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 7526974222789667537028) (lf 9329164346) (lf 855774093314916384) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 9150503889449974857772) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 954868681233039424) (lf 14295916691) (lf 14295916691)) (node (lf 2056411) (lf 1103492969715548186) (lf 2056411) (lf 2056411))) (node (node (lf 117108525670533) (lf 963856087936090140) (lf 999917876880851032) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 954873077803057204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905995) (lf 9150539935839179931724) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162407) (lf 134702523826218) (lf 3162407) (lf 3162407))) (node (node (lf 990878240020267148) (lf 1116987273641295912) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1859779) (lf 100064014319670) (lf 1859779) (lf 1859779)) (node (lf 15369543845) (lf 8855473108646722584676) (lf 15369543845) (lf 15369543845)) (node (lf 3440993) (lf 828747002958528520) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000343173) (lf 100064886702132) (lf 7010501419716539875348) (lf 10000343173)) (node (lf 32438747504683) (lf 918828887084269612) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 981902372551442490) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 1103486372243030036) (lf 811059) (lf 811059))) (node (node (lf 1302667) (lf 864776894657396764) (lf 828753601907441700) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 1026915281496997932) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 117112149942421) (lf 8855464081656258527296) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227907) (lf 134702925594656) (lf 3227907) (lf 3227907))) (node (node (lf 963870386419851410) (lf 9150449837458353291292) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 483357) (lf 1117004865827602484) (lf 483357) (lf 483357)) (node (lf 14832853149) (lf 112158642618444) (lf 14832853149) (lf 14832853149)) (node (lf 3244337) (lf 1130511270421233712) (lf 3244337) (lf 3244337))) (node (node (lf 12819095703) (lf 100059450884136) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 900819988146356278) (lf 117111747289283) (lf 117111747289283)) (node (lf 16577847527) (lf 1130488177992351752) (lf 16577847527) (lf 16577847527)) (node (lf 3441003) (lf 909828288926007304) (lf 3441003) (lf 3441003)))) (node (node (node (lf 79791760605864921497911300) (lf 7113965575) (lf 828752501456273430) (lf 79791760605864921497911300)) (node (lf 3288703019) (lf 8855256905078282829868) (lf 3288703019) (lf 3288703019)) (node (lf 778319) (lf 125352782102586) (lf 778319) (lf 778319)) (node (lf 1859763) (lf 1130494776001740822) (lf 1859763) (lf 1859763))) (node (node (lf 270353) (lf 8486276978811053899804) (lf 8191327236412815376420) (lf 270353)) (node (lf 1466419) (lf 963870381587218484) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 9150503904843137646664) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326217) (lf 1103478676735262756) (lf 3326217) (lf 3326217))) (node (node (lf 118759605043336) (lf 9150539909450900865052) (lf 118759605043336) (lf 118759605043336)) (node (lf 69823216672815) (lf 1026940568519524404) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610177982670) (lf 9150666041026793046100) (lf 122610177982670) (lf 122610177982670)) (node (lf 3547567) (lf 134705074077790) (lf 3547567) (lf 3547567))) (node (node (lf 15235063971) (lf 8456192040) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 981884781439172662) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136355549855944) (lf 1130511267736879112) (lf 136355549855944) (lf 136355549855944)) (node (lf 3506547) (lf 7231790286609372577804) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 155659) (lf 85765396856839) (lf 828753600296828940) (lf 155659)) (node (lf 125355399856260) (lf 1080976068271767592) (lf 125355399856260) (lf 125355399856260)) (node (lf 5973286921) (lf 1116998268757737530) (lf 5973286921) (lf 5973286921)) (node (lf 69826572574823) (lf 1130494775330652172) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81000834017446539126980612) (lf 119856096297018) (lf 7969759136447480545306) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 9150449846254446313516) (lf 3288719403) (lf 3288719403)) (node (lf 925713) (lf 900825487046672448) (lf 925713) (lf 925713)) (node (lf 16577781975) (lf 137999044313114) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 7084369465202851627036) (lf 8781505956480817807402) (lf 14161240211)) (node (lf 101717107859607) (lf 900825483422728244) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441764553) (lf 9150611991234194735176) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293463) (lf 1130507971215212582) (lf 3293463) (lf 3293463))) (node (node (lf 2214830107) (lf 819749693805658152) (lf 2214830107) (lf 2214830107)) (node (lf 106115624272048) (lf 136347898544180) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007331) (lf 8855464095949909688410) (lf 15504007331) (lf 15504007331)) (node (lf 3359063) (lf 1130534361910591562) (lf 3359063) (lf 3359063)))) (node (node (node (lf 873787397950750852) (lf 112155286634507) (lf 6493947549655459119124) (lf 873787397950750852)) (node (lf 126455515504802) (lf 125351439925288) (lf 126455515504802) (lf 126455515504802)) (node (lf 58829979639883) (lf 1035940071326974010) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317645164718) (lf 1130488178797658132) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 253969) (lf 105561572507659) (lf 972870983906312224) (lf 253969)) (node (lf 16040452267) (lf 8486457131592242069548) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 8043744292016778559552) (lf 14698569923) (lf 14698569923)) (node (lf 2007261) (lf 1130525562596212762) (lf 2007261) (lf 2007261))) (node (node (lf 10256777031044682629126) (lf 85769020981276) (lf 8191264200311683235902) (lf 10256777031044682629126)) (node (lf 16711688377) (lf 1035937872303685684) (lf 16711688377) (lf 16711688377)) (node (lf 1558297154224209946) (lf 9150548943038434689100) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309863) (lf 1130511270018580522) (lf 3309863) (lf 3309863))) (node (node (lf 2214846487) (lf 105557411659816) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021443) (lf 8043645207327418089526) (lf 55531042021443) (lf 55531042021443)) (node (lf 1612353545167495266) (lf 9150666050922397696102) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3391845) (lf 101164196823048) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074117765) (lf 105557411659787) (lf 8191120062033862934548) (lf 11074117765)) (node (lf 58827831861283) (lf 1026915279751774252) (lf 58827831861283) (lf 58827831861283)) (node (lf 1495237412451287052) (lf 1080981565829988410) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056437) (lf 1130514567077117972) (lf 2056437) (lf 2056437))) (node (node (lf 1695903) (lf 85769020833820) (lf 7010528450110397169700) (lf 1695903)) (node (lf 106114751783085) (lf 1035922480751755308) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002018649834406036) (lf 9150620994035402981440) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3318163) (lf 134703730999328) (lf 3318163) (lf 3318163))) (node (node (lf 12416376969) (lf 8855337961075482624028) (lf 12416376969) (lf 12416376969)) (node (lf 434221) (lf 1035944469373550644) (lf 434221) (lf 434221)) (node (lf 995415378645057692) (lf 8855401042256591503444) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3473717) (lf 1130522265537675312) (lf 3473717) (lf 3473717))) (node (node (lf 2214846493) (lf 1026920777309929512) (lf 2214846493) (lf 2214846493)) (node (lf 125907840344261) (lf 8043699250522946633782) (lf 125907840344261) (lf 125907840344261)) (node (lf 16711999717) (lf 1130493675550572552) (lf 16711999717) (lf 16711999717)) (node (lf 3244399) (lf 7969849198544423469064) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13490069641) (lf 136347495333899) (lf 828759098526138390) (lf 13490069641)) (node (lf 3288703013) (lf 918828887084318764) (lf 3288703013) (lf 3288703013)) (node (lf 7449862223) (lf 126452293746746) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 1130500273559961622) (lf 2007269) (lf 2007269))) (node (node (lf 11879456905) (lf 774704906270769180) (lf 7969759143044550311974) (lf 11879456905)) (node (lf 3691405331) (lf 100062672109620) (lf 3691405331) (lf 3691405331)) (node (lf 14430134423) (lf 954873079279550536) (lf 14430134423) (lf 14430134423)) (node (lf 3260685) (lf 1103486373316771876) (lf 3260685) (lf 3260685))) (node (node (lf 50031738740763) (lf 8855401011470265925660) (lf 50031738740763) (lf 50031738740763)) (node (lf 96114251527134608588390430) (lf 1117012562409111604) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122609909481630) (lf 981902373625217110) (lf 122609909481630) (lf 122609909481630)) (node (lf 3490121) (lf 1130511271360757822) (lf 3490121) (lf 3490121))) (node (node (lf 12013887651) (lf 981890277923356712) (lf 12013887651) (lf 12013887651)) (node (lf 14430052547) (lf 1026920777712959542) (lf 14430052547) (lf 14430052547)) (node (lf 58830516477995) (lf 1130522262853320712) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424633) (lf 8781316788803793485836) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548899) (lf 85771235573788) (lf 828759097855049740) (lf 548899)) (node (lf 30239724216359) (lf 1026937269984591912) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490495625) (lf 963880277192015930) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324327) (lf 134702523580428) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 95118293082253) (lf 7114014727) (lf 7969849208440028119066) (lf 95118293082253)) (node (lf 3154468903) (lf 8412616112101741101100) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 8486421113790339317824) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 1130494776270176282) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931262867980292) (lf 8043600157037493141532) (lf 972878686393663536) (lf 10182836931262867980292)) (node (lf 105015642841239) (lf 981890277923356724) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384969) (lf 1080973869248757832) (lf 14564384969) (lf 14564384969)) (node (lf 3277083) (lf 1103500667102363686) (lf 3277083) (lf 3277083))) (node (node (lf 2214830101) (lf 918828887084204072) (lf 2214830101) (lf 2214830101)) (node (lf 1597507) (lf 954863182198292534) (lf 1597507) (lf 1597507)) (node (lf 195719848542244) (lf 1035947769519194202) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359067) (lf 1130534362850115672) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483101701) (lf 94561892663307) (lf 738671705165398036) (lf 2483101701)) (node (lf 22542605918217) (lf 131948912394280) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385855918090) (lf 112158642372666) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 202317723713584) (lf 1130493676355878932) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 385055) (lf 116555346771979) (lf 122058139484192) (lf 385055)) (node (lf 1450033) (lf 963864886713696300) (lf 1450033) (lf 1450033)) (node (lf 48933972369477) (lf 9150548936441364922432) (lf 48933972369477) (lf 48933972369477)) (node (lf 1720444884563640414) (lf 134701314785312) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10671546515) (lf 7379562406379015110684) (lf 8191327257303536304202) (lf 10671546515)) (node (lf 3959840811) (lf 109959619084340) (lf 3959840811) (lf 3959840811)) (node (lf 122610245001371) (lf 8855419052257054507084) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195179) (lf 1130522265135022122) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 117653515960360) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 8855301946572114755638) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007335) (lf 1117024657439916144) (lf 15504007335) (lf 15504007335)) (node (lf 3539301) (lf 7969732104954111623176) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221798021) (lf 112159514787892) (lf 999900282278887444) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 1116987273641361452) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062970472097464516) (lf 1035947767908483130) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056439) (lf 1103512760522489876) (lf 2056439) (lf 2056439))) (node (node (lf 1140957193) (lf 6715389547731715719196) (lf 882806693040783396) (lf 1140957193)) (node (lf 132504104607917) (lf 9150666019036560490540) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761367) (lf 105561572851776) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 134705073340448) (lf 3514795) (lf 3514795))) (node (node (lf 14563844233) (lf 8412634117704157593628) (lf 14563844233) (lf 14563844233)) (node (lf 1564735) (lf 116556688949300) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 8855464092651374805076) (lf 8523604055) (lf 8523604055)) (node (lf 3424567) (lf 134702926594110) (lf 3424567) (lf 3424567))) (node (node (lf 1335331) (lf 112155286781992) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 954863183674900534) (lf 125907571875973) (lf 125907571875973)) (node (lf 16711999689) (lf 1130496974085505032) (lf 16711999689) (lf 16711999689)) (node (lf 3375473) (lf 5682263784414951669772) (lf 3375473) (lf 3375473)))) (node (node (node (lf 221195) (lf 100064886734902) (lf 8191210135125922136086) (lf 221195)) (node (lf 11068262641749675245580) (lf 1026915279751823404) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1827023) (lf 1117024657037197370) (lf 1827023) (lf 1827023)) (node (lf 8121147495) (lf 1130507970141470742) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 900805692213329948) (lf 882806693175001126) (lf 1812111379)) (node (lf 3557072917) (lf 105557411708980) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061571222) (lf 8043744296414825070664) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211535) (lf 1130514568150859812) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897477251082) (lf 8855419025868775440412) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864796144030826654) (lf 1080989262411497524) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 778273) (lf 8486529212276024311894) (lf 778273) (lf 778273)) (node (lf 3260747) (lf 1130522266477199422) (lf 3260747) (lf 3260747))) (node (node (lf 55528088969251) (lf 105561572507688) (lf 55528088969251) (lf 55528088969251)) (node (lf 15503909065) (lf 100064014712886) (lf 15503909065) (lf 15503909065)) (node (lf 1630361895557480490) (lf 1130534357481406472) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539321) (lf 6272586616372495335436) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 1026906486276390940) (lf 999900281742016524) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 116556688949288) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 109958276907066) (lf 14564270277) (lf 14564270277)) (node (lf 110620845065368920025317422) (lf 1103492968776024076) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112710479093893) (lf 131950724382778) (lf 747687700647411744) (lf 112710479093893)) (node (lf 7449468967) (lf 7896125292435443646508) (lf 7449468967) (lf 7449468967)) (node (lf 6107586579) (lf 918839885556187200) (lf 6107586579) (lf 6107586579)) (node (lf 25233924184) (lf 138001058578458) (lf 25233924184) (lf 25233924184))) (node (node (lf 117108525670547) (lf 864776894657544220) (lf 909834889216999492) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 1080969471201902644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 1080973870188331080) (lf 16711885013) (lf 16711885013)) (node (lf 3244321) (lf 1103512761730449446) (lf 3244321) (lf 3244321))) (node (node (lf 121506572181645) (lf 1026915279751708712) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161584323) (lf 1035927976698921014) (lf 14161584323) (lf 14161584323)) (node (lf 15369789637) (lf 9150666044325327929434) (lf 15369789637) (lf 15369789637)) (node (lf 3490139) (lf 630578716770140168) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 981879286095626284) (lf 855765297221861396) (lf 4630618117)) (node (lf 1333088032240467976) (lf 819749693805723692) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8043708269824413548682) (lf 116555346772026) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974947) (lf 1130496974890811412) (lf 974947) (lf 974947))) (node (node (lf 1187979) (lf 136347495776267) (lf 972885277557686304) (lf 1187979)) (node (lf 62125695672361) (lf 981879285223211052) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531272257522515988) (lf 981890278997311552) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3162371) (lf 134701985955872) (lf 3162371) (lf 3162371))) (node (node (lf 14429708439) (lf 8412580074508629049372) (lf 14429708439) (lf 14429708439)) (node (lf 11584834533905444192282) (lf 1026932871938015284) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9224362949183415074970) (lf 9150611993433217990732) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326251) (lf 1130534359763107882) (lf 3326251) (lf 3326251))) (node (node (lf 6375858207) (lf 7113965608) (lf 6375858207) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 7822320307239519846454) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 1130484879457419272) (lf 16577781927) (lf 16577781927)) (node (lf 3457383) (lf 7969759126551875895304) (lf 3457383) (lf 3457383)))) (node (node (node (lf 319495) (lf 119852807651339) (lf 693636808134836246) (lf 319495)) (node (lf 94569476931722) (lf 7379517379178834346028) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854107422429315212) (lf 119855223881786) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056419) (lf 137998775877654) (lf 2056419) (lf 2056419))) (node (node (lf 2214731785) (lf 7527046286976412385308) (lf 1071957877390688292) (lf 2214731785)) (node (lf 1080969475564880044) (lf 864791188308672564) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12618104419557713788950) (lf 7896125307828606435400) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3211529) (lf 1103473179177041956) (lf 3211529) (lf 3211529))) (node (node (lf 118757323341960) (lf 918820094346887196) (lf 118757323341960) (lf 118757323341960)) (node (lf 35738356211759) (lf 117654858416180) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825364451359) (lf 1035944470984310868) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244351) (lf 134703731900490) (lf 3244351) (lf 3244351))) (node (node (lf 3422904355) (lf 126450682773544) (lf 3422904355) (lf 3422904355)) (node (lf 125908377182341) (lf 8412679167994082541622) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712081609) (lf 138001058430984) (lf 16712081609) (lf 16712081609)) (node (lf 3482023) (lf 6272559594774731063308) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1269899) (lf 109955995090955) (lf 765696601867157530) (lf 1269899)) (node (lf 97318390243469) (lf 1116987273641410604) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583948873) (lf 7822320312737077985344) (lf 7583948873) (lf 7583948873)) (node (lf 8523800663) (lf 1130514567211335702) (lf 8523800663) (lf 8523800663))) (node (node (lf 10134659219) (lf 981870486713958428) (lf 1071957877524906022) (lf 10134659219)) (node (lf 34638307581975) (lf 117653516009524) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 9150548940839411433544) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326223) (lf 1103512761596231716) (lf 3326223) (lf 3326223))) (node (node (lf 711654513434574986) (lf 8855464061865049227292) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 864796144030826654) (lf 1080990361923141684) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913040483) (lf 1026938371241181270) (lf 6913040483) (lf 6913040483)) (node (lf 3211601) (lf 1103492972534120516) (lf 3211601) (lf 3211601))) (node (node (lf 55528894341157) (lf 981894675969933352) (lf 55528894341157) (lf 55528894341157)) (node (lf 126457663258818) (lf 918839882200645690) (lf 126457663258818) (lf 126457663258818)) (node (lf 15906676941) (lf 1130485979237498892) (lf 15906676941) (lf 15906676941)) (node (lf 3359103) (lf 738667307118886924) (lf 3359103) (lf 3359103)))))))
set_option maxRecDepth 524288 in
private def p41816 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9a47808e2b009e02940c491ef06f20e0c76e847f1bee08240aa802923b6068a23fc23901ca480402f81d50e361c7c39086c10d921b3437a86e10e9202f4035847f059947be06180c9240a3cfc12782a71eaa099478082691c56013c05282b11e42077414680cd05f60c348f78e8aa42f017c10f87270d821b740709201242a001403151ef809e082401491db1d6206d407c91ef242a05546fb521580be08e4096821f24271c343e8872ca3df1aac0d1483f825a018c413c707066f1fe436e424f907e3db41c58f55104e093c19b820b1e0208d479091ef06160e0241fc82723de0df2413c827107d47be127833705620a9c7908f55046a082c780483f8d4e20fc41e9203240a3cfc06081cb038e070c7cc8e8b1d6203e48f7837aa42320043f0520f87163db2902c081240945a60419168a4131b3c39748278d4e209a127c6a7133a093c413c1cb03863e6475886bd8a520dea127c9a31322209c9028f3f049a093c19b91ad0b02208c41286a7133a26a4901835724120de41be82fb05620a9c7908f55043e1cac36486f90d7a02f4906c0e51db91af6369842f0d7a17c4905c8030f8b1ff43e252099eda0e0c4d18991104e481479f824d10462094901838b23e23d52903c72f017a1b3c37e51f98d4e47e2902c2ad04b9480e9008edc8417082c00f8210a40306ac35381ad035e3ac474591ff80fe47e28fec1dd043d47ee2b68f98a3a3474474551f9820e061a8fbc2c723eb02f43a191f38ff21bd28f8c6a701d20b1c3a186c10dea02f4232837aa3df3ac476e8ad70da601dc3538529157629d412681750e26479636286f701ce02f256bc1890316063472c8e2b108b013405246d38d4e11ac1bdd1791f1d0cde1bd86d315a60d5c56b82b1054e3c847aa8337134e45244d44337847237dc7b691e500e2056c422833695af1b4c1bc838103963e6456b8df723c63db41c58f55047208ec7908abd1e01478e35389a90aaa267256bcf6d1dba3e640ad85751f2d2b4e06080c307012b361588abd83c208b21bdc37b0da71b4c55e86a31ed92a6e15886db83c208ba369cabd06ae1b6c56d86d3084a176c2e88df71eda2b5c56689a7061619f479086b904721f7640386370dab1b543ee46d38db62b6c569835715322a6c2e68acd0b0a19f42d787bd0da6201435c4a9b89122b5a36dcabd09f20d5c8eb91e30db619dc56785cd153547b6038815b23d3030406180ef23cf0e541be4a9b95b2122454d51e58d52197c3278049009616aa36dc357157a13e48eb8ad50d321fac36d87b923ce2b642e691e5159d479e55e84f90d321fbc36987db0fd61b6c1ab91d723c62a6c31b84851552479c56789a923d237dc11c85c11e4147a6353917923d147ae1858394a3d31aac354845708ba0f7436851e78f722b548f2c5850b5d478e56a84f9084a176c2e88df715b22b3c4d486770b0a1a643f587ef0db61b4c3dc87db0b6208e431b51d78cea46cc35c4abda3ae478c55e8ad2a3c7195c327832d0d4947861cd91d4a3bf00840168208957b475c56d8abd15ae1734566867d0b0a477c40286d30f7a16ba8efcadb06ae1ae255ed1d706ae0cdc2448a988da303ac03843378d4e47742ee85d115622b4c56d8abd14fe2b3424b867d0b0a1ae440186d10f8a1f8c2f983370c95477635586610c9e0f4c26651db8d4e476603f8186a3af0d5c422d14915aa211454d85d1159e161433b869b156f1fac36d87b90b5d21163538abf150221147cb86ab0cc2193c282850b156e2acc267919d023a0614477816d1d61452633a9148a3ab198432b83ff080211dc27b51d386163db28e8c30d1ed9473e33a869a86f70de41978f6c86f30dec0668378a39b1ffc36d87eb0d35472e15a86312393033c1be51c78d260ca40a082f10641471633883cd0a92133236cc6d90eb1470e33885110d4947060f581ed0cd546362a6918ca37f12fc3c6869d0daf1b5c3fa51b3a3661ffa8dec141064546ee04c8460a37319dc34c51b78cea1aea8dac7ed0e9b1ff43a651b38db61fac34e51b18d06136a8d7c0d10add46b653b8343149d46ae33a869ca3530b0c31b51a783ce00ba8d2c57b092a1e9c3c484bea3471a0435d51a190021d528cfc1230345467633884a10a26152c09184cea3370d245275199892e12fa8cbc5450d651f963f2864a8f131fc43c4479790021e5a8cac79710021faa8c9c4db0f0a1e3e400878ea3230e4c8c7c2db05a6034a8c6c099034909661568258a3170aac12d51898a9217fc1ec8456a30f1fbc3f887a6a30b1a041b08300a30713f48c0c495097945fe00e802b07c545f627984ed022145ee1d1915aa2f3020c23883a3088945de16491758e4e1fe43a151738fa21c328b8c3ff0b6b16d42de866aa2df032c01741e783ca079c335516d88e20ff28b5c0831be645a62398444a2cf1a2c2b3516588f6034a8b1c6590cca13da8b0c0ef00e1457e2118070a2bb0aa4317515b810611c421f51598cae13dc626456b9bd614a46f945678ad6033c2b351578cc2194c8aac54d0d65454e157825ca2a31a6c2cb914f8fda1ebe3fe87aea29b19a432d81c103860c828a5c42d0a61452634d86b90fd6451e40087fea28b043c0c04d4f8a0614246a751438cf61a728a0c945068e303289fc4a5094e00ba306c60b0c1a02f289ec553093614aa89dc5030a1a320289cc21b0479) (q (ReplayFast.packedGroup 6 0x3a4c75a8efd01ca11bc910807d0312062c052804d1c6d493e12782b100fa4934006883d053601e40e181c7039606ac06086a9050a493c7608e9b1cde3d4423792591bb60114052818901ce488602e9220a4b3017401b80df23e7018c05e91f30db9493e12782b100fa4934006883d038e072c0d58265146a03a414d8079249e1d0c36086f524ab39cc7b4805d08de02f2927c29b0c6a0b22918c2b1146b0c2c116483d856208b41858f28801b1aa4158807d249a0a1412786ab0d4e007c014802d243220f492a80c1019e06ac0e580a9014a11140d18447031200340e38a34801b00a490c81d70d520ac4926828500f20a6c927805d001a496474d8f511e9603e423785290bda10dc9188174a4b71f4438b52598476099492b8f6102aa37aa92bc29b00f21a9c23685ed1576094c39b86c50dee02f40728e8f0a523b62006cee91d263ad477e8ef701f203940065255856247ae1be91eb0701494e7a0823b1bbd493e35482b1249a0a148e8838106160c6c73951d18052486401686a7019e072c0e384451cde398c72d8e7f1d0e09942f68529157528d68e88e6a907b1aa4158807d249a0a14127883d061608ac4d08a35246e3ca2925c0c123cd28d63548a351476183c31e8a36a46f092c4f3861713bd26864d189a90c2e268241ec029243200b400f86a9056201f492682850d4e0de45698381070602a405280cf0356072c0e384470312111491b8e6f1cd6397c7438e631cb639fc14a807901ca11bc2948265107a47da91bc6a9050a01748e89237053601e47a58ef71da23e3413280e508de47da91bc5ed13460d144f051d19d7a3c9474c8f3b1e66039414a807701f2003623785290019093e354824f246e01f48e891f10562492c142924d83d20982925d1f124723db2923c38303a948e61c5921f86160de28f8d1d11e0248dc91c8f2123e208dc6fb920f808a480e20e8070a3e3480c8f8520d85f60e0c92551f1a3a23c0479081d900be48dc03e9239049e47c47aa82a704f63cfc03c8297241e48341c082fb043e1cac3f486f901a6118c05e520d849e48dc13d8f3f052e01e402f81cb1f321b4c05e86f90d921cac8fe82fb2419483e0738edca41b483c1bc52018e5a1b36366870d025947c68e88f011e42076491b807d049e098c35482b7050a0ab4130802924323ac403b91f1241a474a8f8c2ad246e01f491c84630da6034c0e58f98a3a70a4402f80bd23ee1be41c186c906f21cac17d821ea3a348dc127826304fa09fc79f8f5500f20a3c8e881ab0396071c0e18f991d163ac476e86d300ba039405e86f90d921cac8e98f2123e247dc8fe91fb87060bec1bc51f1847237dc7b69247243d474691b824f04fe3d5413e8f3f051e01e413191fb0312489c758924f23a20ac41c0837d06360e0c745805d036a47c28e8cedd246e093c13f8f55249a37dc13e8f3f1e42017c927828f00f2098c90091d106f20e0c8f85251866e1c9a926d1fb0312489c9268eb0a49f47ec0c492271d6248dc127827f1eaa474c79082391bee49367b6924782aa3b740c58e58a3a70ac40f091d30459485e0da812ca3f73b74353924701a2485c6fb8f6d02b63e5c2ba91faa42f48dc127827d1e7e491c1588f2104fe3d54147807923a20de41c1847ea3a348dc127827f1eaa08e413e8f3f03ba0a3c17d921723a1492e1639175043d49263fc8726a48f48dc127827f07020df4920c329072948de91b80c7248d48de715824f247e3b7406c82a700ea1aac9208f3f246e491c0e581c703863e647458eb1034a063407c805d0da6480490f80bd052e3c8411682fb025a1c24362871302ea05cc2aa824d1311491e127923f054e491a91bc24f247e0a9c91b9247a41e0df291bce2b049e3b7401492191d6206349208f3f0d520a240f08f21052e017c01680d9240201d435380cf0396071c2228f991d163e3c36980f90a5248da922c7fb0e254906715824f247e3b7406c9201054e01d413186a704f209847808029005a00f490c8eb1031a022c37486c10e2249041be80cf0396071c2228f991d163e3c921c0f90a5205d2920c24f241e48fe354828705160204156923aa473093c35480bf0182030c1be82d524720a1c91ec28b2477078c1305239849e0304061837d05aa3d541c18ad3018a02fc13186a7013603ac2218edd072a37dc7c792010616016c03d8f21052208e48f8523782ea48d605e92338e261dde3fd86f6801b05d438987170d8a1b3437b8777017a0034219424f849e3db2918c7170fa21dda123c05d00f21a9c90f80bd048e0924917cc750aaa316290fc0f900ba487a916c6ab00fa01fc0d288210496205a915c37d01a60e0c231922983aa02f48f9871aa44f1a9c912c07f03052b5e56b818d00fa38aa911c37923df0e041538394849f47bc1278f5507160df490ec0c105b9485636086dd00c5093e9028f3f049e099478082691c56013c03e828f23de1a9c76e9201243637dc90e8189014a0304569818305f60c341858eb11d163c8407c81dd2429487602d80e524020a3c03c921d0396071c0e18f991d163ac4369922181f202f490fc6f70df21b1436487130e1605d42a9812ea43b0a3c03c838106fa0c2c1c1847f1e41486e027807d0d5603ac10480a5005205540d192198386476a8f7c24f240a3cfc03c86ab01860324066828d05620a9c7908f5504ca) (ReplayFast.packedGroup 6 0x39aa362c9a1135216b4304917922ed0cde8e98239049e481407483371bae11a43624337a3a608d407488232592093c19b829100be48140aa8e7b1dca398c71b807903ba03d4366861c9cf7481473d807900ea486c7084e7b81d2208c12783370522017c9028e7b1cd64954096870d0fa21bec05e846d0d9139ee024815b0c9e1aac3308155099e4abc07488232592093c19b829100be1a9c0ee921b042208240d480250052061430e87d10e1a4acc7418e2d0b4e39ec25d8dff032a2382959c12d01f203d4717461d80be1bec39680bd0c3a089a957d1d3046a03a411c8823056e093c19b805f240a1aac3538e5f1d7a372c9598eb500f2055471980f5025a1c1c90d82090ff2381c0d4802500521ba401d81850116064474751d3a592093c148805f0d4e268c41286090c3645e495392af01ca4b2a411d2c9049e0a4435382fb06f20e0c8e989a3104a208c95780e522f24b2e2f68ed0a3a70bec1bc83830522017c90282350472085496592cd1bae3b9490d91d31c214b36148805f00f24b34304861325a3094c967c0bd0eee1cda966c0790522017c7a082cb0c361d0c12987358ff21cd2965c0db24de0394703921b1d694b265409237868629628e9c07523a11b1602f824f052a01e405e86f70d8a1cdc0ee82530bda49fa364c6a722f23cca360c05f052a02f437c86c90e561bd4360874303ba4a1c8fe91d30b5a0bec91b837914760e0c30782cca58f0204156825d04c2098c0eb91d2a58b1fa439552c3825a39aa960c2350472373a95fc27104d23b92959c6ab003a01140248047243248fc70381a51d6a38cc747819104e208d44604337838e0c341bc8381070603441568337029e49ba19bca3523d60cdc75e8a351d32053c0a581531bae38fc95988e325771c7c955c7e90dc10cde51a92bb029e052c6e392ab1c5e0cdc47152bb829e052c0a992ab0d821b7438d92b31b96238c71952b38d4e07540c58e530ada15d472a52ab80be0a5437a8727017a11b493f8239250e186430e8a3aa4ff1a9c8bc8dea91c7017c11c92aa80e7093c14a800d08d2496403988e3038e28d41868e9706f23ae41c181ad029e052c6e98e3b00b6062c91448e3801a01cc92c8e6711c606bc75c407380e601dc03c8e971e0a070c93f525981ca3ae2471c8e3001a399c02e824f08d20a5405e86f90d921c2c92c8f0525660174353812f09ae159c78e85530aae36748bc85ed1e29496604082ad04ba098491f801f03c63b8411d8dd301d6480a471c00d1cce01741278469052a238c7828081055a0974130826300523ae490c80e5035e3a5c03b8635254d238e0068e67256601741278469052a01e41228eb901ca06bc05e86f50d821c6c95d82fb06f22b4c1c188e324b2383c131826500fa3b8402780a5257b06240ea52bb80ba01e40d7846924cd4ae68bc8f14a56f017405e926b02694ace07980f925654ad61ce8460a567486474b52b1819e0e02937c0e501c2372a665cccb24de183c66b52afa40a039475e52ad835e06d474752ab806a018a954c7fb0dd54a9e8fa82c8a54b0bec8fe52a38d4e4992908c64b24221eb2950c04f01494a4e9499296a53f1fec39b5269a4d21caa94ec05f250d4a0e23b9282a2ef3c546f5928701c245da94dc1ad031a02f404692998dea1fe4374529780fa011405252958c122612949c6ab252305240d1528f8d56011402381a6a51b1824565528b8df202f2944c1d704c14a1e0ee8220a50b198c32b8323072a0de2941c6a724f14a0603b80791d363c9493fd1db055a49f60148260a4f70ab413051f9835a06bc74d91f91cdd49e62798570a4ef1a9c2369275a2f23d2a51ac07f23f1238e03c826901b64962006c00d247e481412788e3146a3ca2936c70b0259495607980f924323a6251ac24f001a238c1588079146a0e541bc837d05f60c6c0d581cb03864952932d1791d51498e07c9266a4c328dc12589e2a4af018c002812ca3a303a423492629e83498405e4823934626a4411861b23ed28d6127800d1e82238e91f920505621aac353830b070208b406380cf0356072c0e1802d03ae07840d28445146a47447608e9b1c2a3ba47928f511e960634294826d11c5474602e91eb23a2499492b826504d2382a932c2951da238847548f8d01ca06342379220a3a31aac0d286a71c223b9474c8ebd1e663cec138818d0a52238a51ac1c7018e48148e88e6a801b0ac400681e1146a0ac412792650356072c0e381c3072a0de417d926ca4e749ac05e5267a4ce02f2938c7e90e1549be66c8cd30c2e3332936c07d249a47ac92a8f4093eb27cc4fb860913e9495614a8e731d8a3a7c02e80f901ca04b492a926b8e1649a63f486f8a4cf1b3437d52658562479a931c0bd0c6a498637e82cb0d9f1b3c3a5525fa4be3abc0de8e5aa4bf06d40dc8e86a4b30a5435382c723ee1d0c005805d0d8239ac39a917904a6494e2f68e7ea3d701dc03c8e98801b0ac400691eaa49f185c5284ac181d247da41ece9b036a39ba123c7f90e0d003600686a9056201f49268285049e1aac32f864f018206ac0e581c7038620f403c829b24b2493c116822f0616494c0228071015202940c481a3023600bc1e085ab0baa3a7c5608265048e49760738ec095832b040fe8a5914a6182452a424784ca39bc7a8846f048d2b065608ac70c122b0a92ccee91cc6))) (q (ReplayFast.packedGroup 6 0x114273c1a903090cfe273875b09ce0cfc1b292f88eab052c1c844e78f0e1d5472d86a722b23abc2b384e7245f3ab42bc8e8ea2b31a9c91747558f0e226c63a833f25c64bac1ab86a7146a1d544978183030a033406080cf038a00740808e870726397c71686b5032a3a2c6ff862d05ae02923aaca350f0e1a9c62c8c750eaa04048ed81c50aaa3a1a3aac787146a2e8463a86810d56193c3308755099e45649668c72a2b31a9c62c8c750a2231342b392c88eab28d43c3833f25c64bac1ab92ed0d5630fc3aa92f3160e0cbc1c981a918e61424741815b1b8608dc731827f0f330d3c53d4755987e2c1c3c38ba118ea1a0419f92e325d60ba418292f30eaa0cbc4008c730fd6142434e4787974231d434086a718b20cfc97192eb06ae04ac17f878707220cbc5838c73250245649668c3f092e142434e87ed0ffa1e6497dc5550a594b3663a86a718b21aac3278661099e467427c8c4d0d3a126c2ae87ed0eb214b28acc89b0d4e316463a8661125e060c0c280cd038a00a41168e3b1e3a04542ae8c3f189a144c8ac5281867e4b8c97583570f0e226c5d08393160e0bfc97686ab0c9e198474b8e2f03460a946a1892f045a3a4c90d8115003e07f40768c3f18c2029c1ec84d28f0f0cfc97192eb06ae1e1c63991f9865e0e423c3cba118ea1a043c3850923f230fa3c3c1130d4e316434e87ed0ffa1e1c8fc9199187d47e60918b0706a224ba36bc6d70f19350e1528abc867f0cfc6a192f51d423d6409592811c921aac327866123f23ddc2678c3f09763dbc2838415183d47e63538f5918b231d42aa8f790ace14648fc8330a5031a9c62c8c750cc204048ed81c51ef215740ac9158a3f347e47ac5223846a3bc26a1cd43067e0de48fcc6a718b231d41978e3718e5202e35580cd0182202c16e4ecd87160de271bd2fb239d0cfe19f875b86862bba19fc3410eb60cfc7ac8d43a446070c74f433f867e4be41a092ed0d561a9c97e8ad307164c0c1c080c901a20a3415682b1056a01cc12782151c6e28d43629219030600a400e802b01e606a4104820f088a028c13191f90d523b0476885a71d9a18f431a84491a8547e6039805f049e4c148fc926f0472375c6e181af259947e694091f91e4a49dc6ed825301be4b3a982c07300be093c353815b260a39bc94091f91e4a3d3c12987390fd21c2c09784d709b215c47a853058d4e039498281af036615b4743530580be4b34799807b23a138de12786ab1d1e3a6c74c80e50472371c71b8049259a05541318269034602947015303a5fa4be40e181cb1d5e1a9c98252fd867e4be43538ea125fa3d0c98181c51ef24c161a19300a60701fc353818703061aac014801d0202202c10452fd856e0e4a405c27f035101ce0398f088fff1704119475b86862c723acc7fd0f310cfe1a192f925fa2e1c19f86a716d61a043ac876710164bfa19fc2eb0ffe20043d686a716d61a0497686a90602086c5be85cf0bae2dd459893032346200c3fe875b0f320cfc1a28347048a14b4529890505121914051859507662d0a981c6a7260315545b547ff8d4e2dac34087ff25ff155435d52fd8d021a9c1a18b6b0d364bee3f588010ffe15548db52f986862e228c3c57b230e1a723f7c7f10fdd4bde37e80bca5eb3a8451a8e76a5e739cc978ca351d3d4bbe3fe8786a5db27841a189bea5cb098479552e387064b949718c74a5d74b9460552e99d2e3a8433186571cb60c9c17f92e517414b9e1c58e9ea5cb4b941ac836519ad4b965fb835d17694b8e1b08ba0a5c319fc2ab86baa5bf3dcc2368f7ca5b701fc96d52dd83860e0296dc25f04ba00a406691daa5b3075c12f4a35838228d296ac07f0d4e4b5296bc07f0d4e00cc01a8e1b1c924b56080819b03090cde40087ff236d08461088336a3cf3a642f68ea884230adc8f3800d04223c3411a82391dda377c8f492858092480a8f3c211056e0ad494291e68ad715ac6e3455f82de157c7575285856a084415b80cf038e18c42e49284a5a70a3c1488f04a59711ac95c52c98aba3a1a92ac1c7061a0e028f1c23b1dc11b160809218866f26441a1898c84230adc19b8073056a1aac8e986c5019e070c0e5863124aa068c0918159024208444cc89a723c614247c9421182aa0adc03982b50d8a033c3188211047616ec6e94211856a1b14067862d0c624b2477085cd04214b2615a86c5019e4abe2dd8630a4ab495446a92ad8686236292ac0cf0182031c92a8845255a4abc0c685bb1d714abe2dd8e96a55b16ec70748458182031c42252558d561a9c354921b014a02ac0108051088a115a90dd21b24aa37ec0c58e02a4ab06540c68e2ea43738cc74781911c0d474e197832d06f10cde19b82b50d8a0ad406791778b7218c2362c38106520df219bc3370d8a38dc0d586a7146a208c12792050d9a17b48bc8e7b9da206bc73f4e37829e2682411ca7b0686294a362c337016606ac148805f240a1a9c3628abb134629ec56a8239258205bc2af8dd71b8e07748ed82530052007401580f302021ce4106916b1b7e1fa42d38deb0d8e379c1cc804100311b1619b81ab049e0a44109805f240a1a9c36685ed104626848ed8029003a082496086c493434ab472d81ad1cbd208e1279205066e1b342f681ab0d4e0c3451a838101a24a8c0dc81ad24f23b62366c1ab1d7a06b40d78e99146a) (q (ReplayFast.packedGroup 6 0xa749c281ab019a016c06f80d71c0e4b549af8e331d7a03d490091fc939b382c9b6829d270a06ac06780cd00b627343e886fb0e5a087c11280110b5a02f4318939188de1b4a4e6d38527262732934d269044927367059385146a070c331865704260c9c35389cca6db4e1451a81c30cc6195c1098327038a06ac02d86a725ae3b247bc80df00c61b7437187f90fa21c1c9c981330aae2fb2705c169261a070c11b8e0b26da4e1c778536da6da03340608e0b05c608dc0719385146a070c331865704260c9c0b4930d038a06ac067805b27224ddc3e893a1274a4e7c9ce924d1df94e960e293930c723e629d1c6391db94e863538bed06ba2e6a9cfc05b046e038c0b4930d019a033c0d581c5270a4e449bb87d1018e1aac35386a90bda4e7495a8f8ca73b4e1451a81c30cc6195c10983270d4e1ad49c98beca73745e476853938e1a06ac02d855302654e469ca939b0aee3bf29b6c0cd0182382c171823701c64e1451a81c30cc6195c1098327038a2eec9c89393272a4e7477e86b50c723c02705c23701c64e140e281ab019e0334063805b07064e4414e9393272a4e747728efd25b64d7c13082d71c16075c316807526da3c0435a836ea73b07149cdd343273315dc79d53978fa21d829cacebd26863ad29c9c29d270a05a498681c50356033c066805b26ee1f4438687210ec20dbc9be8ed90d6a4d6476e537d8356031c02d86a726f94e469c28169261a07140e181ab019e0334063805b0d4e3b2477880df26863cac9bb87d10e1a1c849bec12d03aa03cc9be5385838a070c9c282ff271f3b249c6c5771ef14e2e2f69389a2f23dca9c3d3431e56033c06080cd018e1aac35386a905c6493431c8f7d0bda3dcc95ac443256a11129c2c169261a070c51a805b1cbe39dc06f829d270a0e4c92382390712456443e8365115d456651a8e5f038639dc1c481c51d0e4e040d580cd017a47dc37a82630ff24b6c3a18e6b059a092c319915918214e1651a880b1bfe00cc0e28e872702070c73b829d1cbe037c0d5805b019a4e0c05e86f70ff61b0c37a87f90e361b743748169261a030406386a700c6085421581850312075404583831c5b098c16e442b946a397c06780c70d4e00ac0798101088a00647168e7f08560654046480b946a07147439381038639dc14e8e5f01be06ac02d80cd270602f437a87f90e361b7496a8e2d006a018c11b8e6310164a829c1c07900ea39ac9af8dfea7031a9c235937fa2f239fa9bec18903094dee23380bca48f3d0c17f8e6e9017062451a81ab1cc6397c923880aa6f306ac06080cd0d520a2475a924705b94dde14b81dd00f21bec39680bd044e16b430c86310da63e629bac2a725b94dce07c81b500f20cf417f8173267249c438a5371a5c6302a3bbc019017a1ddc361473d8f461cf291dc6390c513ba67748f25010248ea9b7c30d1d994db63af87630fd21e8c39586fd044e02f42d6846f0da60aa43185369a6d23ac29a1c1e326854dae2228ef6a6d30cf479f5367888a3d2a38cc1b700ee1c623b5c7e90ed54d960f18286a6c70a34076935f1e0a0a6414d8f0f1e420e2c9b0c63905c54d7e03e827b04b94d7623184691e424d6e15493598c7218b238cc36b02e61d8c3d18718a6af0d0c4905355a53202f29a9c04f04fa078c10453518ff64d3e37b80bca4670cf405e923302e54d3606f8eb8a69703dc07a8e97146a399a959c6a7256604b403f80f303094d26792833d1e854d1e0409280a68b03b416e5343810209e412f5341a5760752918c1e124614cfe1a18c62a67b016c06b808b00ca4cee95586eca67303e40965337867a094299acb3706863092999cb650686314a998cc5f265f0d0c5b8532d8936154c296532b83864ca6153837ca64f125c25e532580f20942991c34906822c1a990cb85068631c20c1c07f0d561a9c15282dd018203b40c1931fa3b604040d444e780fe1aac353801d00a6013c273531d857a0afc669531b868631d2986cca7067e0184986930706524c469888b06a6330d145835317868629ea98ac6a905160a24989c2a304c14c461a08b1ca61f33541a08c72a61b0cfc6538061260e0ca4985c3430692302a984c34119ad4c1e51a86630cae05743628320a60b016c06f81af03aa04b4938871ea6071f4439d52fd989a0d0c5af522f8d4e159a653d22f194e38bc0ac8e9ea5f31cf43d186f0a5d33a4c926c0ed04fe0b72653ce9f067e3a3c65381b113420c347504ca7994e3a6c355811303463a7c19f832925e6486c9508e9301da01f417d92fd1d424ba418782a51cb6493416e805d25663a648f582630e1a0a640ed87d125f14ba619f8e9f06524bb474b92e9046e053c6e352fd994e3a6c355811303463a7c19f832925e6486c9508e9301da0bec185830d054e3a5c72d82dd00be0764959826304f61c3474c91eb0fa20a5c97cc73b04a54bce4a18341125d329e35581130346329c966c90525930d0c4974ca79d1e1aac089833f1d3e0ca432786612592133c0e98ca716394b26089921b1d1e039419f8e9f05f64bb40a9815b1cb626846e3805d256600d411d82390e0e3a4c74b87f9009e0c2c0f086dd0e863a84104806505260e2413184890595329e08a8ca6a54301f4076827f25414a060f482ab04c1456651a80cf038a18b474386b51d151e1e152822c8e671f7c399475b803a) (ReplayFast.packedGroup 6 0x495e06f835f0356033c066805b046e076441f9257053e1e8c758872f25d121e60d592b90dd6037c02d807726721c1c38687f90fa21b7437d872d10f238542158033046e018a95cc0df04720a4441f487980b606ac99c870d0fa21cb438387f90dba1ba437580df019e033443c92b9107e018c14f8007006e49b4974c22325c716b431852b981be0304066805b046e0b74171826325c64ae414f863924d94b8e03b80cd018e075c00382611c224b5e0c6808aa5731bec03b81ab017a1cb406780cd0d4e089c2d6863124da186430e8d9d18ea05b44c4526d9e7e4d0c780487980b606ac99c870d0fa21cec39686fb00ee037c06780c1019a077414b80bd044e16b416e863104c6094c12893770c320cf40e58f7c8dd7037c0d580c1019a016c375807726721c1c38687f90fa21b7437d872d0e7621e411c823708564d7c16e82e3249a098c77281dd052e18e412980bd044e1864780442b8356033c0668ee903ba0a5c05e822724ee16b43188f5486b70e0c1af86ab034a0d6c37580770d560d7c0d2805b03561bac99c87070ff21b7438687d10e5a21e411b82390e161fa438a80f903120334215817502e614a49368ee91ea209140e59348a4db03349af924d1dfa3b940e593731de121e606f81ab019e033402d883f00c60a4414b829f000e00dc774822326be16b43188f3e8dd7037c1af81ab019a1bac41f8291052e3a6c9af8e988dd70d7c0668239046e21e2215c35f0356016c353842b0fa21c3499c92648857037c371842b0dd521e69748e9a88571cb4355835f034a1a9c8bc8037000e033477b8879047210aa43cc0df0356033c066805b107e088c14e829f0b5a3dcc31891f08dd71aac1af81a5019a016c0318239046e273477b842ba49a3d2a1adc35f0312037c09581ab00b61a9c74b807701f24ce4386870b0fa21fa437d871502e605d495c80770356198c32b85291e3a072c1938f0f25c60d6c21780bc86bf06ac06780cd018e1a9c3318657146a070c0e2842b10f20d7c3758327269a3c3c78e8eb9274e4ea478292db04c2098c014802d030a11140c48f1500f649b41c493a11e124e4c9af87d11c1e1bbc045526da74e4d340ea93050e424d2c3e88e3b0dde4b540458e0e8dd74d1c9d9926d274a1baa936c07900f61b22375d34706be21e40e181ab00b61bac7958ebd01be4de405e86f925ae1fa4002926ca6f34d1c06780cd05424abc79f52d790f24d1c75e80df03863cac9d9835f0356030406680c700b61a9c37a86f90ff21fa4374871b0e1604b49be80f307060e240c28f2503120b749da826301151bae071835f10f2070c0d5805b0dd6001496b812d053249ca375c0e306be21e40e181ab019a031c02d86a70dd6061401480f3025a1c343e886fb017a0a6414d822f0b923df2375c06126f24e740e19379277606249d9835f10f205a498681ab00b602f437c86fb276a1fa43e886eb0e161d84134824b02663d0c2ab8370a7770a641478f42a6f34ecc0e181ab019e033402d937901c64ed405e93b985320a6c9578f7ca76b0d7c43c81ab00b61a9c37a86f90df61fe43f487d10e361c2c096813301ea4ed49c9937d0aae4ede1a08c5ea76b381c96a8e32a6f306249a38169261a06ac02d808501ae1bac131824904da02f437a87f90e364de40f084e704111bae06b835f10f2070c0d580cf00b6022c99e86ed0dd6101c3f487fb0e161bdc09980bd09ae0a6414d8f7d0b92100a9d9d34706be21e40e281c30356030406680c700b61a9c7bc8ed91e76037c03c8299276602f437a86f90ff21fa4374871b0e164df40968383071203cc00280f51ea2061472a82dd03124b54131808b1c4d4ece0e286a727634eb49d7d1791f194eb606780cd08da4abc7cc435f86be071417d842b1e3a4d1c79d8169261a033c06680c70d4e08b4016880b088a3e649d5c5ed1f190d7e21581c30356033c06680c700b61a9c944934d1e1e3ae496593a727523c1496d826104c600a401681e3030a111477081891e2a01ec1af87fb0dd6022c707935f1e120e24149823b23ed0d7e37b871d017a0d7c0ea53a9885605a498680cf019a273478a85ed22ee3c829d3c033006a383c96a8e3aa5971a9c96553a588de202c369539f85423cfa9c2c38905994e0e35391791ded4e069a38ee526db033455e528985f603343ff4879885605a49868a351cce4d1c73589cd1cfe17b443c49cd8d4e45e243cce8b1017033c06692ae885705a498681c5038628d40d580cf019a031c02d86a70cc6195c1098327270a273472f8e771d0e037c14e938110f24e0c40580bd1bfe1bd437b86f900661fe43fd87e90dd21b0c3959159046e398c9a18e6b03ba10ac11381850b5a0624318808b1d16092c35a8ba6a2b3033406391fd043e4a247354879946a070c4e68e77053a397c06f93850cc6195c109832702d24c3402d83931cde08e41c4887922b1273603089cd26da4e7606f926f1d814db64e69385146a070c331865704260c9c0b4930d038a06ac06780cd00b64db411c82371e863d447608ee926ee1f44386872127264e849be536da70a06ac9b6829d107d480606680c723fa087c705d2891d7920fe02d92570f461cbc10f8013000e20fa4e6d385038a06ac06680c700b6382c9b6829d2402273492b87a30e5e47f410f92891e75495e02d86e50e1e495a900ce0b26da)))) (q (q (ReplayFast.packedGroup 6 0xbec17180e3052e4e8c2379262941306ac06080cd00b64b947a18ef105ba0b8c9a1924d0c724e1c1318f2b1c363df414b80d708de4b424e5c0cd02560ae471d8ed9070611fc06780c70d561a9c33186570d523b9419389cb24ae0a4414b92471e5609849af802d1c36111422e8f73089614a45045257a5ca03e403b81ab019e016c35380e308ce02f437a86f70df21fe43fd87e90dba1b0c38987730e5608842d691791ee614a40ba818924ae0e5c00492a387fe101c03352578182031c02d8019086600c40198447014e386a756c7fd0fc71f8c32549cba5ca06ac02d89cb1d5a087a4e5c0cf019a031c35586a70d520a4414b8f431e5609849af802d1c36111422e8f730896272a772c47f0572033435586a70d520de417d89cd1da214a47728291052e3b0475e935f1c0e11742258a089dcb016c0d592011d5b1cbc3d1870f267138ee1c1847f05720d7c3758e8e938f078c145474b93a21d261ae89c68dd701dc17f829d03560304066805b26721c343e8872d0e76480411c82371d824e5416e81dd067a098c12846e18fd21c2c99c447f85723ae2215c6a727420d641b08c5e86b71a9c5d78cc506ca301215cc2b906b610ac0e585771e3910ae0e580df06be06ac06780c700b61a9c21586eb1dca1d2c38f87210fd21f4436386e10e161cac37d874908fe018c11c8217042a3a6c7a8807701f202f400c846b072e4d9a23fc0df0356016c0018005025e11fc11c821726f63d4223fc4d701be033c066805b00d6101c23f8ee9052e4a1c308c5ad080511fe0198007000600c406f81ab019e033402d82911d5a0b3405e8221031218cc308862d08fd1d2e37581cb01be06ac02d81d503121d2c383870d0ff21f4436e87430df61cb471d80630062000c003803317d23ab60d580cf018203340638291058e0b3405e822104c618cc30880a50c5a38aa71dc1cb04722fa62bb8f508e9706ac06f81d508560bec1bc86eb072a072c1af874b04723a6c7a8818b0aea390c0ac8f4e8e9706ac06f81d508560bec1bc86eb072a072c1af805b1d5a01dc07c8e3b025e1d1c3a58be90fd21e8c7a886e10dfa0a44035847d01793ab6757857517d23ab409780f502b238ba772c6eb01be0d7c0d580cd018e016c11b8e190dba1b843fc87e90e0e1c7c3a381d51c763a6c14882c704c6099412e8e989c7706240e581ab01f2062c0c6812f17d23d447138e5505220b1c131884497d31a9c2a9855714591bae21582fb03963b342bb8f688857072c06f835f0356033c066805b257210ac98692571d363a4c9a18e9926ee1f443908e9f03aa0e2c0c486ea885706ac95c80df00b601dc07c9339260a1c1c3868189031a1fe43e886eb0dba1bec3968e1908560e2c5f44e1980b608dc01b806297d338649508eec86b70ae406f835f0356016c1ad8e3b25722fa47508f4301f24ce49828707031206343fc934b1c361b7403292a1006e3bc25f4c1ab06b638ec95c82b901be0334063805b053a20fc11b8be904ba4a8c07c9339260a1c2c0c4818d0fd21bac3af839306d60cf470892a11dc94a8e1af80cd018e0974060930d1d363a6417086391d6217b49514be99c7606ac1ad80df053a20fc11b92b90256198c32b832705720d7c06780cd0d561a9c5f4930d1d363a4c9a1827f034a1bac16b862d1d623b868bc91e697d306ac06f829d107e08dc06780cd00b61a9c03b80f926724c14386870b03121f443f486eb0df61d7c1c982d7017a0dac316833d02da49b45f3860b17d138ee1ad812b06be073415c80df0356033402d8e971e1e03e499c92d7260a1c2c707818903161fa471d875f108a3b84782829906c70cf41b5435b82560d7c0e682b906b63a5c787818f06c53b86131805b26be09f47848ee1052608ec01b82c700c64ba6955874686c74b5c707835f1d2e0ae406f81ab019a031c02d81d525961c841b1833d0fa23c143a4826104ba4d7c0f182631e123b8411d82c6a5af0d7c74b80770572037c0d580cd018e016c0c681d525961c8419e87d11e0a1bbc12e82630066022a965c0f900ee4ba40b9435b82560d7c0e680df0356016c35382ff1d4203e41ad818903aa4b5c38f435b86be0bfc750807701be04ac0d580c1018e016c9a592cb006200cc01b80391c363bc47b780a5014e4a841318453248e3dcc11c829108ca47da15cc38305724d341ad52cb86be3a8407c812b039a037c0d5805b0d4e019436e87f90e0e4b2a9b1c41307f94b9606680c703ae0774972534b82560d7c0e6840f2696101c067840b1ede4d761cd83fca69b0d7c17d837905fe04ac0e686a70ace15e49a5c4e51eed4ba6353871525af1fa438592cb825e21e626b856686b70e0c15c82fb06f20d7c0d5805b0d563a5c787807701f20d641b08f0d06b606240d181730246056438a8c451e321fa438584fb025d0d6e0e9893485730e0c06f835f03560304066805b06b61bac74b807726721c1c38687f90fa21ba436e86fb10f202f415c8ee1006e018c11d8f091e1a0b749b1826325ae383a15cc0df0182031c02d82b900c600c40198e0f25420294784827d25a50ae61af8e9700ee0e0c06f80c1019a0ae478492a105ba383c13192b580664b5a43cd2cb1e3a072c787838926ba3c22375c35f0356033c06080cd018e1aac35386a90dd64ae443c8e9b261a495c749934305c618e475892b523cd) (q (ReplayFast.packedGroup 6 0xdbc1b58609194e32fc0b681d493eb0d7c15c934723d606ac02d8ea11efa182c05e8ee123ed182e305861319ad0b0606780cd0c5a0b0415f926113ea3df2930c2bf0582274c15f82c1019e0334316835f05724d1c4fa936899a70ae406780cd25c618b40068393268e0d7c35392e524c233646608c0d19a6092c79f8e991e561ad40b8816d06ca3cec0e493051cd549869a38389057a498479552e585724d1c06780cd25c618b400688af07260d7c0d5805b25ca47ac7a08cd9181a334c30d93691ef94b961c48f7d08d20e241af8ea105724d1c8f581ab00b64a9c05e8ee184761be47788ee10fd24db473b870b05f64ce2971c6a9240218f296bcf79039239da95ac6f5017948561c4833d14d53b867708ef0a403202c15c4ee19eb20c3c9b648afa7760a4c79546d38d4e11ac93246bda42a1bd223fcee51d350ae606780cd22ee0ae40e3847f0c3b187414f82a11e1d1876790829d1ef911fe07182b9038e11fc1af81ab019a031c02d861d1e423ac476e8f7d1f321b4c03b80bd0dea1fe436e86bd1e7e09840f18e191e011af61af8eb100ee06ac02d86d3017a1bdc3fd87370e260304353833d03ba09441318ad70d7a05da30ec0e30572071c23f835f0d4e187478e8f791d5e22bc79d833d1dc211b49d74ee1915e3cec0ee835f1d5e01dc0d5805b0d4e02f437b87fb0e6e095c665c5ed275d22be1af8eaf00ee06ac06780cd018e016c3538261005a075c0f184451dfa3e3411b803708da4b5a30ec0e30572071c3538ee107261874457920119963ae47878f151e121ad495a4ccb819a4b8c6658239046e3ba2971c1c70726033406386a703ae076497282611dd21ad475e8f33256b0e242948cc4999711bc0d5805b00ee02f437d87d10f421be43f4872b0dea1fe43a181c707261bac10f82fb25c61ad495a8ccb1da214a421552e38b5a11bc0d580cf019a031c7b98f2b1e8614a4130825d005a098c20282c909ae183c2b052b58d6a332c1c492b50855332e03b846f0d4e331466592b58a523d2a457c2b9038e0e4c237835f035603340638e971d423a3c74d8e990d6a08e41c48261115e075c665461d8572071c770839308de0d7c0d580790c3a3a5c7508e8f1d36077411c838919953b8623780e306be1a9c95a930d1d2e3b841af81ab019e0334063805b04c24d7c9a1802d03ae380c7498075006608dc96bc0bd25471bac37a85ad0ff21b7495152b588de038c0d5805b00ee02f437a87f90dba18742bb8eb91c324e52931c33518bd480606780cd018e1a9c2138445005a0984364461d81c61a9c15c81c708de06ac02d8077017a1bec3e8876122f206ac35389cb22b218747b951598d6a0cf41c3836c93971a9c4e58ec89c1717b462c49cb9da20cf42f6852918b11c9e20283ff0de3106427b42b9857211fc74385771cbd1bae90382208c3b14a430cc5ed0672316223fc2b90392399c23f82391cde3b941af8e5b039639dc11b8e63268639ac19e860d00ee0a7472f80df0356016c30c8e8b0d4e095c39b87fb22f21bdc73f846d017918660e482b91cce11fc11c8e6f1dca3a2c11b8e63268639ac35385ed26fd11fe15c81c91cce072c73b8e5f019e033423f83891cde1bac306835f1cb601dc14e80df0356016c30c872f0f461bf423480bc8c330a7410f835906c2279a23fc2b90392399c306835f1cb601dc0e58e77053a397c06f86630cae0c9c0d580cf019a016c353847f044216b430c86311cde3a2c8bc8e7f08da02f437a86f70ff21fec37487370c3a39ac19e85ed04ad1866306835f1cb601dc72f80df1cee06ac02d82b707264bac71d8e8b0c32332a306c0cd018e075c0ee82611cd511fe02d82b90392072c73b835f1cb6399c72f80df08fe01dc14e86630cae0c9c0d580cf019a1cbc39387a30ff21bf43a186f1248e0e4c16692eb0c6618343168e8a8de3072415c8e5f01be0d7c72d80771cce072c73b829d0356016c39787a30dfa02f439587e90ebe1ce437880cf019a187473581dd067a0db412b861b0dd74d64745461d86be072472d80771cbe037c06680c704ba4d7c13192b51bfd11fe03b829d0356033c06680c70d4e4564397872b0f461fa437e875f017a0dac19e8e6b04c200b422284651cfd0ae60d580cd00b6198c32b812b057211fc4e58e0b06ae0a7417f83270c3a498c96b80d70dd64804703872b26be1fa475e875f06c54b5e0d582ff053a187441f46eba4c60d5c1c986eaa50f098c12e526386be3a3a30ec35f1d1e08dc11c82ff053a06ac06780cd00b601dc76080e3272a077419e8ba706d61d7c3b087e90fa21cac30e822725c63b7292bcf2926863bb2705c2b91c163b22772c0cf019a4d62665c29f00b6038405e86f50df21fe43f487430e560b3411086330c0e16b46654e3b8522033c06686310c5a16b4319822122ea0b32705c0cd0572282476c89cb08fe0d7c0678e8f1c763b947058291052e0a7c7608ebd1dba481416b862c9c170d7c74780770356033c06680c700b63b141c58ec101c2495c76e86310c5a16b431982cd0e8e1fa43958221250e382a92bcec108de4b1c3608ebc9c770d7c747807703560304066805b047208dc7628ec1272a3b341c5925693970ae41af8e3b1412272c7474a0983963b224e5c0771c760e0c23f82b903560304066805b1db2272c11c823714120de4760939524af) (ReplayFast.packedGroup 6 0x45da1afc00500c908461328210858302f411b803705731be4955806682e3038c15c80cf019a1a9c0b89179255e4b920b8c17106be0ae49a391eb0356033c066805b0d4e0b040e581c924a648043aa917915ae488438987fb0dee4b2c05e522182ea05dc07c833d1ced2b5e06680cf0572072c929835f268e47ac0d5805b2442498405e4755a4020b040e581710d4e1d5456b917925be0cf462f8c590c364d3256bc7552402033406782b90582072c92981c902e20d7c9a391eb0356030402d86a7017a1bd437b87f90ff61b7438987370ee62b5c8bc89cb01f205e419e8f73269610e49bdc00900c9272e73b8e7f0c1610e23aad201019a033c15c82c10396494c0e493472442272a160c2b9268e1d5490080cd019e494c127829b058248e47944755a4020ae4160938302e20d7c9a391eb0356016c05e87552472071c127835f05724d1c8f581ab00b602f437b87fb0ee605c4353937b22f24e0400a80f9087239fa9c0d37b0d4e45e41af82b9268e47ac0d5805b017a1be43f4870b0dee1fec3b986f50ff21b740b88e7326da135c9c084391ec14e06067805b072e00241fe840700c94dee15c93471e511d5637b87fb0ee61cdc38991eb03561a9c0e6875502ee05d400a92d7067a3df48bc84391ee54b5e9cc8ebc8eab06ac06080c70d4e06243aa8ad725ae3b248bc818b031a3dcc7248e1b0bda013421b8447014d4b5e353833d18be31648bc86b527552b5e76e8f7d15ae0cf41318179002609423aac6a71e563af49bb8f3b1e7e1ad40e9875519891bfe37f80bc84ab0cf42f6835304a9332e74385291cfd0db67cc852906f505c615c81ab019e0334353836d03960724665925302e24b5c8bc92af25974b7c19e92cb26f33a2c2368e7ea597016c96552d7a68e4abc9105253a7724d1c79592af1dc105c6665836d03920d7c15c934723d606ac06780cd00b61a9c05e86f70ff61c4c39b9179255e49840b88173002603e412b92531d1505c61b68ccb24c21be43f4870b039615440d586a702e20cf496b52618df21fa438586f50ff21c6c0e582b9268e3cac9308ebc9997332c9008469269b11941bd52218d9211b479f4ccb86da072c15c93472402332c8fdcee126f5332e1b681c9240205b40c4835f05724d1c8f581ab0182031c02d86a7017a1bdc3fd87130e6e1dcc4e59179031e3b745048ed10c1617b421a8255088e022413180ab1c0d272e1af82b9268e47ac0d5805b017a1be43f4870b019a39ac99c884585f61ffa1b6c35f05724d1c8f581ab00b64df49c1836d039a4804127829b017a1bd437c87f90fd21c6c385884513963a1c8fd8ed89397211415c934726fa0d7c1b681cd2402093c14d938323d606ac353852922f2488473f484586be0ae49a391eb270606ac02d937d06da0734900824f053602f437b87fb0e6e1a9c0c4816d270205b40c4835f05724d1c8f582c1270606ac02d937d06da0734900824f053602f437b87fb0e6e1a9c29491791da2062c0c68e4f1c424a84422826326f10db615c9383268e4df41af91eb0356016c35381c726fe0cf414c80bd13961bdc3fd87130e6e48040b9801304a2095c131836d19963e621b6c35f05724d1c8f581ab00b602f437d87d10ec20b0406080cd0a520dec35a934d06d94e0e06780cd0d4e4abc9c893b09397062415c934726fa071c9bf8299067a0d7c8f581ab00b61a9c05e86f70df61fec3e887370ec248044e58f9927033b648bc818b031a3e3472a8e270bda2114131825493974dfc14c833d0d4e14a41bd86b506da074c8bc89ca86f71a9c1bd537f8d4e3de48bc85291ee54df636485291e754dee795829b1ef94b5e96b887926d947ee0ea91fb26714de61af82b9268e47ac128825503b63c042f69382a6ef3af40c58e3ea6db016c097536b819e030406386a70886029c71085291c4d4d9e11982dd05f60e0c1b5534d87060b72972c2b9268e0d7c971d30d24ef479c75844398bda10e2930c35f05724d1c74c81ab00b60724735933925960d640ea4f6d8d4e1ad4294897a9dc30a649cf4cd785f608b2669c4d713eb03e4097480b94123b621b8d2391ed10b0615c82c106e23d0c405800c86e30ae4160837124ee202c7aa49a38bda095c12a801306a605ca305c299067a005400b81790862095a1b8c35f05724d1c8f582c11e4a0a640d5805b017a1bec3e887610df21fa4385835f05823a6c15c93471e4a0cf40d580cf019a031c02d86a910163d5476083711ea2072473780f9025a4b2c17d8189031606347218e1526da0a144224371a68e3c9414c833d0d4e1ad462f83710a520bec7a58445005a08b2160c2b910160b0415c800d1d92268c15c9347001a0b041af8edd1d1e3af41c9833d181617b430549a385720b0400683851d91182e353939a85830ae49a380cf019a031c35386a925c618b4006839319a60b04305838905863df479589f5005a078422282851ee617b44d149f585720334370c5c1045d182e97182b9019e0334316800d0726334c1609347115e0d7c35489f50c163ac479f9215050a078415c934706be4da475881ab019a016c1168f6d05f60c3c1b58e8b0dc21d7a305c35f05724d1c8f581ab019e0334063805b0d4e182c8fb823b19ae08b49c092eb005a07842f6936a99af0d7c15c934723d606ac02d860b017a1bec3e887610dea1fe438d86a705f6))) (q (ReplayFast.packedGroup 6 0x15847bc8f0f037245e47b9935b0c3a3df405e86f50dee1be43fc87fb0fd21b7438987730e163dbc1cb80151b2e101c20783fd1eee135c275812f1ced1e86353846708ca4eba2b0c2c126b618742b08f1d0aee3ae22b0c6a722f201dc0db805b017a1bdc3fd877304aa485420785610f420cf462f93c3277d1e8637b87fb0ee6095403b93c524d915862038077036e016c05e86fb0fa21e8437b87fb0e2609541cb8015002e0ffc1fe81790b5a135c19e86eb085249b411b856124ae3e4c0a98e86a42b1bdc3fd87130dea1fe436e81b704aa01dc02d93c1242a0cf41afc35f02f14f0e21c93c6a42b1a9c8bc86f70ff61dcc0db825500ee05c493693c30d6a34342b993cb054648549bb8433090e36829e5c6c91e6e10cc20984491e5d4f2602d80bd0dea1fe436e8067000e1baa9bbc08104ba4a8616c80d28583095403b805b0d4e118c1608f79037245e423c8f730c3a3df405e86f70ff61c4c3b98f6f002a05e41a381749edf10e42198f2b08960dc470d4d978d4e45e47b9825500ee016c35586a9072e002400a839900ce05d47b7823703123bc420a85a700ae4a8422e83e48583118c12a807700b61a9c0db84790c3a02f437b87fb0ee645e46cb82c124c64ddc9e2833d0872317c9e3c6b51f194f1635586a70d524f0c35a8483086634ec364837108b94f0e7c68f3b08660dc42258e26a6ef016c12a847908c601dc0db861d017a498c0b886f70ff61c4c37d87d10f42365c160840f080e1bf43d187d30df21fa43958397002a005c0bc937709ae10042d6822706ca12243115377836e118c21485611d0e3e4c2759376a4c71bdc3fd87370e2606dc03b837b24da182c9e24d978d4e3c747908a2d8d6a498a160c6a722f21bdc3fd877304aa4f049e193c505821ad46ce8d0d07ea365c34185850c0e36842ed85df145a36446d1823722a10b060db846301a2032c12a807705814f1637b87fb0ee61c4c0db8463018a032c12a807706f649b4219833d088e112422581771f0e38ac0c48051014d4f0e35391790df61f443d086f70ff61dcc12a93c324da0cf460c83f3188d4f0e0db846301a2032c12a80770ac20b061608f8d08723cea2b0c6b50ac14f0637a87f90dba4dea9dfcf99277b15dc76e53b98b5a48ea9bbc6630cae4ddc0a38153063d4dde0db80d1019601dc01480f301fe09840bc8175067a4dda9dac6a70ad94ece05e926b025d45de15a9176a76305a40d689a11d924eae18d8380a7531a9c9d2c08308894e8614a829f1e114e7e17f939d8bda2e829cdc2a501a5268e389873713454e662349395a55e0dea9c9c38918154e1e353817108ee15c426b805b13ea4a0c7454429836e01dc214537b80b64dea4d1c33d053206dc03b89a2a70711ec9575381871224da669c17100b61a9c94184771cce334c2b8537f80b6491c0998e6e840308041a482c684ab09540b8935f8d4e4d3623b856ca6970a8403b81b702e21a9c782928308ee39ac2b880f905fe135c95b526d8dea1fe436e8f3f01024a047908e1924d9494e23d9253255f0acc957525382e211ec0db855f0d824a0c35e8f051e4a39ac4f0c2390eab0bfc41f46c185260a7478446bd855e45da2afc47b26b510a607c82ff256d0956353917901c609521b8c2a326bd09563aa86bd1f323e3423682551ef210a479d85ed0abe3c741b8800c8abf1d5435e8f9908523cec03b816924423d4411c8a3b0d82157c4f0522182e20a9c910837c885301dc0b8805b01024a041568f1d04c20e0414f81d703c60bec77e8237043e1cbc3d186fd24a602f212ac7550d7a3e64236807700b606dc15080bd0dee1fec389873708524d1c79d85ed067a095412b801302e510a63aa86bd1f3211b403b81b700b60a8405e86f70ff61cdc78e84291e7617b419e81dd04ad10a635e8f1d0eaa3e642368077036e016c15080bd08523d4411c8635054202f437a87f90e860e14166442981021bdc3fd86c30dea1fe437486bd00ee016c151935f04ba0984713826303ae00cc8ac808b085205ac00c52e5818a0b8a039c0731e1948061ce80ed08c11af635391790d793df61278f7ca2b300cc04746bd8eaa14a47c79391037201dc02d80e30d7a0a3405e86fb0fa21d849008f3322b23dcc15882a71e2a3d2c965c2390d8148067c786a9055a0a8c7b9863d1e961ad431a833518f11af629480e30eaa3e3c9c881b900ee05c402d86bd242a4802951c5771da1485602d80812502098478a802d03ae078c14f8ef7017a08dc01b92a28d7b14a407187551f1e4e440dc807702e2016c35e92019e660a6c05e86f90df61fa43e8872b0ec245649bf838106fa0bec9008f1506163d82900c05b23fa08e47b0838b1e9545662948f8f03720a6c29491591da11af606587550a523e3c9c881b900ee016c94082611e2a078c14f8ef7017a08dc01b86bc8eab1a9c8bc92011f1a01dc02d80e308ca1d54068828d05520acc15a82af1ea23c747bc8f3b047207740db9214a4c3189c3198267254d494e0d68ed8a2eb08e4166917523f948861c58f688583016c94082611e3a078c14e82c11df948063aa82b305520a340688529037201dc353920122f2488215cc2b90179488602d8f4b1e2a038c23381dd0472485605e86eb0dea16b43fc86270e8618cc13382c8a4031d5415785290d913886710828715af09a490a475588f2) (q (ReplayFast.packedGroup 6 0x24986805b0d4e3ac48bc91e71d524d0c1b8825d00f63a4c7018263017a00dc2259299011d334e0dd8e8b1cfe28b62f68e6a93eb0bfc09649cb855211e49ac483d853a3c123d0c07f244e061c08086fd81a603b40d44439801205c43538ea11e5601fc21c460b801205c43538ea91e6610e693e818686f706ec0df8e87146a3aba004c0e300110d7e02d917486b70e24602425588560d6a07ec6a7275d03ee23186bc80e7097c13192a6801309540b886a70cc6195c004846308d211943d0837b273245dc8bc92831ee63c5492983271cfe0cf417f8b9a802b1a9c93a4009802a095435386a901f618f4004800d23e203f431a8a2b047201ca07ec01501f6002400691f124c61aa431e807702d205c402d8f0901fa02f40dc883d25063d4207ec17100b61bdc37c87fb0fd21dcc39580fd1e4a0204156826107023ba40eb82fb046e087a07ec6a722f23d2c12a80770bda10e421b8d99073212147a384151a0d002600a86a901f618f412a807702e2016c35386fd145a00249a391fb1e5e06dc05e86f90fd21c2c07e86351de2316c705833d13ea15c207ec0fb00124d1c8fd807700b6095400a86a90c7a1bf479781b7017a1bdc3fd87730e6e1c4c37a87f90dba05a4353860a801328b40b886a701fa03ec30e86fd002a1aa431e825500ee016c0048f7d1e1e3cbc31a9339047202042d692a70dd6098c96c400981f6187403b805b017a1be43f4870b0dea1fe43a186fd002a1aa431e82550d4e002431a8ef11b42316c1ae82cd0472334c78e400986be020407d861d00ee016c05e86f50ff21b7437e8a2d06f63c8411c800900ce101c207840b1f2e3e1c1cd83fd09ae13ac2148e8a801301dc02d80bd0dee1fec3b9871304aa00c40048005000e00cc219817524f238ac223818904c602b21afc0fb0c3a01dc02d80bd0df21fa438586f70ff61dcc39b87130d4e095437e9179145a05c41af857119a64e1c9a584f309ae10a44e54a2d8dfa005435480fb0c7a0954940934723f63cbc0db8a2c9e5f1a9c7be8f2b0c6a45e49d84a2d80ee016c05e86f70ff61dcc39b87130dea1fe436e9347002a1aa407d863d04aa05a435384771c1628b4305c37b1e7e4da43058f2f27414a0623b92570d4e095407d80150d5218f437e91790c3a0344065807700b64a047be8f0f1ee618d411c8d99254e17b4131825d1e554a0612a80fb002a1aa431e847701a2032c1af826104ba075c13192791e423bc478e527980ee016c05e86f90fd21cac12a823923ee087c17d842a86bf01dc02d80bd0dee1fec3b987370e261bd43fc86dd002a1aa407d863d04aa05a43538e0b1de20dec79f93690c160d7c797cc5b090a10ca778c6a70c6a1ad46d046fd802a1aa407d863d04aa01dc02d86a71e863d549ca81b722f20a8404092811e9602f478486f90fd21c2c79792791ea21ad477886fca4f305c4353857109e6135c9bf46fd836e01dc02d82a1017a1bf43d187d30dee1fec3b986f50ff21b7412a86b50c461224243937b08653cbe00a808125023c2412282a1036e095403b805b0d4e034423b82611dd23d440eb82370d6a1bac778cd9d0c0e368207dc0fb08f245da07dc0fb0fc711e495740fb82e21a9c23c80fb01fb06dc0da925724f239da07dc7e308f2095403b805b0d4e03ec78791790d7a08e41488f731e5602f437b85b90ff618c431387130ee603240618633254e098c13482651c363bc402780a9014a111c0c48437049605da07dc7e30c0a095403b805b0d4e0a4c05e86f70ff61c4c797833d18b2317c0bc80fd01f616e462b85850cfa16bc75687ba9e5f1f8c14984790d7a4efc2dc840708160ffc1cd8f2e8fc7181400a825500ee016c3538f43036e45e423c86bd1e964abc79293490d82316462f85b9017a17bc62b86f70cfa1fec2d787130f7605e43fe80fd01f61f8a99cc63526710d7e12a807700b60d7a9dfc07700b602f437c87e90e561bdc3fd87130dea1fe43a186dd04aa3c1479582392792019c2d68005000e189c0bc821f0c660d6416653b19ee617b46cc53a184aa01dc02d86a702f2316c002801300ce0afc12853958d4e4d247aa8c5918be182462d53398d4e36846cc86171b29498e30e93a123e1186696982971e11005600a861908c611a42329394a4731a9c19e86b518bd186600a82a502e218640db93b08c33186400a8171054a0e0418d82fb24720d5c931934726724abc7be4619a4c600540b88619255e4efc9af8f78a77f4d1c12a817126be382a4fac4d700b613cc4fa8e6a9c171a9c79d8f9922f20cf47058f8c8c3300549a382550d4e4f0430c8551002a4d1c12a86a7277e1ad462f833d278715dc75e53c1802a0a949ac9263802a0a949a3817124c60d5c1c0923927620bec18d8479049e4ce603b805b1e520a6c05e86f90fd21c2c99c8e72a4db3674934c5571add498e931847724ad498e00a934708f2095435392630c333cac7be91790c323dca931c015268e11e48fd807700b602f412a86a724c628b4934833d18b2317c30b85c118ad49a623b8f3a945b1a9c5165257836e06e47bc52218bda3ca200ac01502e24d7c92b85772441495e0b882a706fa0e2c7625215a4d202f28fec29723f93dbe0c68f6c85831fec3b94015802a05c435382c10ad9365e04082a301a515860418442858311dc00ac25500ee016c35382c10f42) (ReplayFast.packedGroup 6 0xd7c31984790c590036039800c849327340718015088a05c4158838106164d1c305824902e200541c08061260d092600a817106fa00249868f2f1d320a3c12682491d3611e4316918f05ae20e2305c015088a05c4158838106160df430583950d4e01fc0b8818701e600a49138189002a0ac41c0831b05f60df41c1934700b61e8477880c508c601e491580bd0d7a397a305c015088a05c415883810616002474f4445802a198c32b84450c1628d43808619a6564dd41c583228c17037c0048e8e888b00540b886a70cc6195c222828d06fa0e041c182fb0c1601fc51a9227030e0c8c0c4802901e60e2c13086191de1182e00a8171051a0df40048e9705224b9c74d4445888a00543058469049d182e222846322ee0052222c60b002a1b4c156844500f201ec799444580124c3407e80150c161b4c15682b50e4e093c02d80bd0dea1fe436e84450bda4b2c78a46d38d4e01fc0b8818701e600a49138189146a005402d837d070209841c182fb1de201e405e86f50df21fe43f4871b0e1607540968e5e8c1703f40048e9b1d523a5c232823900123aa403d801502e2016c05e92c70df23cbc74c87e9056a1cac952838081fb005400481710cc6195c153837d07020e2c9788322802b1a9c00a93890012005497a8ea10d4e01fc0b8818701e600a407e8701261a01ec3058f0f268e3cac21c85ed1efa0acc36988af037a4e0c7bc48af80b61af405e46d388c64aba35ec05b0df21fa43858cd70259182e004801525ea182c0d78ec88c1703f400a8f4300124bd475086a700fe05c40c381011c921c0447186dd0ff21c1c37a829100f603cc02d80bd025e118c23584d70ae23de200ac6a722f20052215c635092101ce23a92ae802b002498686bd002a4d1c7978a3519a61af400a93471e5e1a9c03f8171030e0404079802b005203f43808a351dc2016c0398e7f1c9e3ccc01a8079085602f423193988857016c37a86f90ff21fa436e870b00ca04bc096840709ae0bec21540738d7a00549a38f2f0d4e01fc0b88187020203cc015802901fa1c0451a8ee100b601ec3698009261a4d1c516805b0dea1be43fc87e90dba1c2c03985ed1c7e4b0c01a82fb00ca04bc20384d7085708b406883fc80e71be43f4870b0dea1fe436e805b1cb200d4032812f080e135c2e08400802b1af407e861d00e628d445780fd0d7a18740398701146a10ac4f0801488571af430e80fd00e601fc51a87010d4e05c40c3802901e6182c3318657064e38bc23292db04c601ec353807f02e2061c079922703121c0451a805b017a1bd437c87f90fd21ba436e870b1dd227d421593a70116383c031827d23c510ae03d805b017a1be43f4872b0dea1fe43a186e904c600249868239059247dc303842b0dd60894216800703b20bfc0478e6304fa37fa4fac05b1cde27d47844e2f8d4e01fc0b88187020203cc0159227031228d48f38f871e8d01ce00481711d623cbc74d8ea91d2e01ec236807303760dec9418e5a80e708e4070808100124c3402d80bd0dea1be43fc87e90dba1cac7178e5b05fe485410f860703ae01ca717c23901c2002474580ff11c638ba745c0810012016c70c80631d2600c401c81e3005e0e6c7524e0b87120752516ca2d1d151c9e7a58f250bda3d52305c0d104c2182a35ec479255e1af2369c46501791af623c86a702e215b407e84790d7a01fc51a81710d4e061c01585b90cae198439346bd8d8200240b886a71d363aa474b80e104721af42b884f31cb606ec3aa46bd80121af474c807b1d3608e4070805b06f63abc36985b924c1278678a89e11cfd22be0dd81b11cbd1c0606f80e11d811116353807f02e2061c0808f251c7e238c78244438b7608ba21cd3bb115e3c9207ec009261a1a9c4e580fd1efa4e2c07e843905463caa07ec9cb02e21aac35386a91c1603f49a382a50f423cbc0418443088a48049cd40fd8d4e45e44e5861d1c160024986817100b61a9c331865722ea01fc51a9227030e1e841938189005603cc08082a301fa15c426b8f871f2e17b478a8e7f1c9e077427282ff006a3e2c09887070e1a1fe43e887010e5a046411384bb0b5a1b247c04f97946a3ccc73581bb23cd3e1e35381710ae2016c7458e591e7e3c840dd82ff006a07742728ee91f2e1c1c38687f90fa21c043968119044e12ec2d68f870d9310541ff40fd85461a9c03f8171030e03cc51a8009261a016c1bd8f4723ce1b2407e8f151cfe077435a82ff174e04b4125870d14d21f44168872d17f2181c11351e78d4e01fc0b8818701e628d4004930d00b601ec23685ed1e0a39ac17f812d0e1a1f4437d80bd01be3af27a3c00906f61a9c03f8171030e03cc51a805b1e7e3e64774807927221c343e886fb1e8e02f28bac009261a05c402d8eb11d2e3aa4797807b08da4d0c1b882a326ee4d7c7498e0306f63abc0ec823701ae1ad43758a3d8c0e28f27a3c0df1db91e8635586a70f413cbe00492e29de339ac9828ebc9c17034406589cb001205c4353847706f63bc49a38ee11c16061c01486e09de3002423b837b1396187407180d1019605c43538e0b146a061c01480f304c245e4305c46300124c3402d860b00f202f437c87e90e163ba42f68f1513ea39fa774c05b1d1627d4790460b88c60344065805b0c163c14735807b05fe02f493592c29c17038c23180d10196))))) (q (q (q (ReplayFast.packedGroup 6 0x78c0eb801f01f6030406786310c5a10a407e80091ba6372c93792c100be0e2471d4429803e002407e8dda81f71aa404082af04ba09840f1828b04c61b040db8077001203ec214847b01a603ac23f8dda88531b040db8077085211fc075847901a511fe0048dd31b9649bc960805f071247da214cbe91d8102260398089085200246f580cf019a18b431880c107263b443d087128853022406780cd0c5a18c406080730cc6195c1c9883d03920c9c23f8429067a1e840048dd31bb6372c6e1838905fe2e42214c1c90d8210a223fc6630cae022406080cf019a18c4316883d039211fa41ec073072609441ad87a1808a03f62ea8070811301cc0448f33067a3d2c35383931da20e2407e872f8d4e301460885551f191c4e7998f4b0d523882382c28501511c0637d80bc8da7198c32b8f510c1714a40e68255029e0c9a1adc6ab0d520a1c0d2835b067a182c36985291db22b5c71346d38d4e301453a838904d2381a305c6a71d8238547a8818d0a5224a21adc6a71e4a384475e8f3b031a0e24294893c84a300243538dd71bb6372c2b5833d06b502260448f05067a01cc78486a707263ae41c48c050a5203f478e41cd8cc6195c18f838f04a9022603981cd0d821a9c04480fd01d6017c0db807725ae0cf40ee86cd0dee1fec389873704a2098c94b860b031205dc0b980f919951b3623280bd01d24972305c0eb2525022603983930d561a9c354845d034a03f4044447f864e1b4a044c6a9050e1a9c96b833d0e0214a44948c2b180a29d404481d31c0d073635386cd01fb11ec2b6407380e6031c06681ab01fa3a847548e9700f6017c14e81cd0d7a3ac49a1837104ba11b47498e0304c600f4225808701b23a3a0e6c2b708fd03f603980cd018e002407e8de3039a20f479541cd80e603f47b987051efa17b430581cd141200246f180c10c3b483c7b986ab0d52386c22e81a5089606344ad460b83924e3a07ec073019a031c00486630cae1c1430e80fd1bd63c5430583271cfe0bfc397883d1e651cbe78a805f1f1e01dc0d5833d03ba2e9c5d0861b0c2e089c39787a304924bda305c0fd0012182c6f540fd8e0a187403980cd018e1aac33186570f420c9c07e934306e209840d2837b00ee00243538dd31b8637dc6e58dcf1b76017c17f846d007a063406c891b253610b448b40fd80e6198c32b87a1064e1c1407e48af80be4dca07ec0fd0182483c369487980121aac6fb856b1be6372c91c8dd706e2069443acf6f1b751e8603981c90e0a18740d580cd018e1b343d0883d86f609823d0c07725ae0cf41268f991db211b42f689a301ce1fec37b889701790936294824c8e0b3b9403944298d4e3af47828e6b08ca039c43c84288da71aac354845d034a1c1419e855f0f420bfc75c86d31c1d1e8672f86d31bfd1c1675e8f051c2239ac225818d05fe244a380ce271db21b4e0c6844b12451b360048df30aee372a2afc6a717422e6c2168b94886305540d1431b867a4e7207ec0091bae0cf43664073801201cc04082a304c203f41bd8dc681fb01cc04082a304c2002407e837b1bc503f603b831b00e60204151826104ba098c1b89343036e03f41bdc0ef06db007c90140fd801237ac0048df708da374c02f80fc863701cc23c82a326ee18b207ec0091ba6373c6dd829d007a112c06e8087a6aa023a039c073010e1af40db81b524ae4a0c73b4087810e3a842af837a810f157c92b4073a3d61a9c07e89cb0d7a0db4039831b0ada4e3a039c6630cae0c9c03986a7067a021c78a8e7f1f1e017c0ee80f905fe2e9c5d086b50c2e3e3411384770ae21cbc26b87a30e1e04d2043c33d0cc6195c19380730d4e1b340778087063610c462c8a2d0bda0bfc7904431867a1b3407780870d4e15b4218431b88ee0c6a218c52919960bfc78e4087867a1a9c43a887717362e842178529145a17b421880f91e423e6423b81dd0ae2135c21481350e1a1c2c3e887e90d961cec38a801904a205cc018808704c606240528e2a8d9b00246e98dc3273e37da1b6c9cb0d7a198c32b80fd064e3cac7828e6b1e7e0bfc9af86a71e764df435a8bec81fb03f44e5928300e64e3c94186bd23d60db4222833d25061a9c23685ed112e316429489a323ca3b621b6d28306da09347cc46bda4ee329a305c14f1ec10c6e18d8445a5463e3218dc46300e60c6c7bc8f1d1f323b6402f80e726a2268a18dc529049a15dc764424da4724ef2124c0e71da105c600480e71b9503f694192d680e701cc14c82971e1d01ce41e8f2a802b14a47b4400d85524d82004c171002a092403982b106fa0e041c182fb0636002400689a101fa11cc3d0400d801201cc006801480130054039817105620e04185837d072a093400a807302e20ac41c0831b05f60df41c193470f42002407e847b049d093600a807302e20ac41c0831b268e092492f93831e5d01ce3539179002a05c4353807300fe061c014927b00e628d400a824d0012093a1afc7d10e0900261248009261a1b342f68e7a849b00540b882b506fa0e041c182fb01fa11ec8bb40fd8d4e01fc0b8818701e6489c0c48a35049203f498281bd1db103f672f81b31d0d01ce07e8249015e02dc00a800902e2016c74b8e9b047201cc0409205055a0984131837d0702075c90640738012092405780b7002a05c47978e99056a0df41c0838305f6) (q (ReplayFast.packedGroup 6 0xa949a38a3501f647ec516805d0da60b8c1c1861d08ca01ec07392288def0d6c9a380091bd6375c07d85ed1bed187675e85ed1db9005e00b80ef0c3a01ca369c60b0aee3af42f693a28c17182c79d401786b601cc0048deb01f637dc00493471bae17b42368299146a370c02e8dcb036201ec1528171017a1bdc3fd87370ee61b4c0c1826304a6005c0ed84351b9e112c9268dba8da71bec3e88761053200246e581b105f60e0c1b786b51be607149af46bd8012377a1adc35b04933b247ac80091bc6056c12441cd839a09521adc073146a198c32b832706b603bc30ed2030c37011c03f86ab0d4e1d6a222c0ef240507362168e73039a0bfc78641cd839a2ea2218c63905c10dee0fe915086c7017402f8e6686b705a419f8a3500fe00243538dd31bd6372c6e1805f053a01ec0d882ff011237dc23685ed1bae4b6c9a18371054609841318dcf1b7600a406c803d010e476c21681c517da1ad46f9408980f6017c00482a902e2119405e86f90fd21cac044822703ae07741308dd681130aa49dc407380e64d1c04487e30d790c6e159844281f70a942dd923a811303ec7b98073268e3cac044831b1efa17b47a180091bc61aac35386a90c7a18d46388d9902da3d64218898686373b24957847b271903ee044839300e64d1c00480fb1bd63d2c7688f330e260e2419e804501d63044605872f27063e3c3048617181a03f4604425183c2083a126c139022103ee0398089072603ec9a3825106b60cf418d824d24061a9c06080c50ad90d6e354863d1e4a3cfc75e83890c6a0cd4606424da5ae093419e8f511db20e24471431b8d561a9c3548047008a4a3c025921b08be24a4497842d1245094603982b301120e4c07d93470d561aa495780cb018a11ec1ad80450b7601c4117842303c2115c38240fba68e00246ed8251270603ea044c0891ee601cc9a38f2b088a3df42f680091bc603bc30e8ec8849315e47bb408986360dec36980091bd603bc03984451f1e4d1c79981b723f60a948f58089049211a405e861b06c51b4e02e86d31cfd0d8e07782a50dee1bec3fd87d10e6e1d8499b83631c59186e9a38f33001237ac0eb81db045e3bdc02480fc86f701cc9a391eb088a0dec30d474b80420ffa1b1c33d01de06dc152838305ae0d8c9b382fb01fa007c3c3408981de0a949a386a70d520b8c170839101120a240228071065208cc1fb856686f70a941bd86e08c3706dc9a391fb001237dc6eb846d0bda0cf444b89a30abf1fec37b81710179111618d8073054a11ec9ac431ba71e111492b8073054a4d1c8f5855f10f203bc30d82e3268e0c6c02481e101fa08ba30dd257268e47ac1c880890637186c76c80e708ca3b8418d861b1f323cec19e85ed03b6225c96782568c3709349e1455f8fc601ca18dcefd0aee3ad2044c3291a8501ce0448ea900e63a843608e9b07263a3c1c4855f0c363ac474d8ea10cc6195c354863d0c6a0c6c19386d383924a0a30dcea11d2e119403d861b01ca06c402f80bd0df61f443b086f50ff21d0c1c493851e82098c3698e990102454a369c0091b8e329c125826906d63034701821b01d61e84604461b88f618cc2dc86268abf0224049ceaf0aee3a3a044c08900e63dcc03b8ec9035a024c96f938f1e863b240728f0f00be0a447be83930d5218f431a855f0102186c12e826104c6078c91192a68c37033406893b48abf039402f8291017a1bdc3fd87371e5607742f68253263a28da049c093271d11fe157863088530124038409388f63d0c76480e5035a3c3c148805f0012378c03b86cd0dea1fe437493b5019a0304318862d0f4203f470d803100920634225809308fe4afa18dcc0d19b20d945db41cd8abe0d745ea4089811201cc36081b700ee198c32b83930852031c06681cd1e2a3d2c7c78ed100be0e24072891b1f1a07241938e7f25d60bfc5c88bbb067a186c3048f33250e3d020e6c429019a031c03983930112198c32b81cd03920c9c18d825d08fe09f43698eb91d82397c75a82ff046a1d2c43a46d384c6198c32b832704aa1b040db80770da60e2407292eb085e272c4f08e6700ba3d04304833518212786975805f1e8247dc304823517760bfc73149cb9e423c0402f823523ed1b4e3318657064e3c24923838710e90c6e3318657064e0e4c36086d313963ae475e8edd1cbe0bfc18d49cb84aa06dc03b838901ca4bac2178a2d00ba02f437d87d10ec2272c2f68f0505fe21d24e5c1b71e423cfc17f83628da71c9c9a49370839b01cc1c98009039a1b4c6ed48e38d4e301460585290c1717b47cc442980e60e4c04486c1036e01dc353860b1e2a3d2c7c78ed100be0e2407288e3123610a47c6491b9da23e3c0db80770d4e4e4435a80bd198a304437a816d0ff2245e38d81d491c73d2c76883891f1e0e4c3548f33067a302c60886090c7a3032305c0730c164d7c0e64875866a2e42214c56d00be0204068825d04c647420e6c073072602240e68429107b03ac907442980121a9c6fb8dcb0ad637cc1c486b5198907361c986ab034a20f421486ab034a20f476e8ed90a523db40e68155243510a61c484291c4e063419a891e907b00246fb8dcb10ea37ca305c39300121a9c6ed8429269a3d4223fc0810d5248f412e44298cc6195c30540fb801237dc6eb8dcb0bda0cf49c9408980e6022404082af04c2) (ReplayFast.packedGroup 6 0x2240b941838c06115a044c08904ad02462b6856f095214fa044d3030e2d01ce3d18762802b005c3318657002a28d430c4015802e01cc56982a70702005490280c72626007c03d81ab038e072c9a1837104c6480c00481831b8500560398015002e3b3435e804515a6480a00ac1cd194e005c15380730702072c0e38ecd0d561a9c32b8661034a024400a8d9d12ea486c044815709ee49a200ac0170702072c00a4091801215ac04841cd802e01cc76681cd002e0a9c7728380839b488412740899db206347134073802e0a9c1ab86ab0c9e198c32b80730646071c1be81cd01120dc490281a505ae052490d815102821a9491792cd04aa005474f42558d4e25ec4bb8979012718248a44089839a195c33180730646024c04486ab034a052490d92cc812703bc32b866306461aac0499291252d024e00b81c7054e03bc03e80d3008a198c32f827f00e207cc09c83ed005d022600b86570cc601cc19181c72506024c3558017034a073415386570cc601cc19181c706fa1a9c12a808906c63b62044c6ab034a1a9c04483638a5220740a4921a8113032c79d860b0112389a1adc7650ef1095600b86570cc601cc19181c7054e073407780d31e5217b423c91f0839b01cc35e40898c5a063416b922d101901ce17d8017054e01ec355838b26de0df44d081cb00e602240e6934306e248140d2826304aa060a0e6c2fb0112005c153838b06fa0304063936f0d56198c32f86a90cc207341ad8045249a01c40aa81f30346044401780a70782115a1adc01707161aac0d2825582aa486c97941cd85f6022400b82a707160df40e580c126de26841b1807b0012374c6f98dd708d60a5c0ee82dd04c6094c2af8736812300246e58ca70d561a9c0d28dbb031a25d2044c073002e0a9c1c5837d0396031c9b789a106c601ec1ab86ab01124d0c1b8920526260694131801f03060d6c0aa92b324361c1c38587f90fd21ba438a80911d1e490c405409184c601ec0e68e03089602420e6c07b01f205d49b5842d0123036404841838012371c6e5856b1b9e36ec07c803d031a036404581750dd202f63fc87108113005c153838b06fa4dbc4d080c70112072c06780bd0bda4d6c8f840bd9d7a3cec0ad85751e6d02260048dd31bae0a5c2f680891bed01ce00b82a707160df40e580cf26de26841b186a71cce396c72f860d1d0e332c23580bd00e632fc1a08c58817b005c9b782a707160df40e58e5b1996397c35586a706e206946ff818d127a0d04494407380f639ac51682970c6216b40739207044d005e05e8f6100e6005c05e86bd02d2198c32b8a3506420cfc1c781831eb2073412a9347087109560398017017a1af40c1861b02d2198c32b8a3506420cfc1c7807f0d561a9c3548255085e07349a386cd23b6061406680c1038a08b40f08285015206a40ab85710d823b12366c61b146a00a4080822d02c2030c0c3c42500e1060e039861b017a28d435586a9030e0304038835b25aa060c0b0435b8d561aa422e418780e6186c05e8a3500fe1aac35386a9244e061c08081a902c203ac03881838842115a05ec0090306005c0398009017a37ac7a58ed102aa03941c4815b1f160d6c0e286d286b73e2c51a8e7f1c9e03d402e8ed11cf6489c0c481d50e3e1fa4385812f09ae13649178f8c817b005c1ad934708720e4c03980bd02aa056c2b8805d03761b3406681c50df21b047198ed51db203d426c86f68d8306ec37a80e507121b0237cc46b27591b0602e807b00fe1a9c3608185031248a237acf4f0aea3d42360c05d005203cc11682fb0d8204b2366c073002e4d1c21c85710376017403f86a7030e03cc23286cd0dea1bde360812e8deb3b5426b84d9245e3b62366c073244e062400b9347087215c40dd805d00f61b34072838924511b36039805d002e4d1c21c81691c861f8c393833f05f60924360c70d0fa21bec366457180f6005c9a38439072601cc51a8e5f1cde0e242b886f70fc64de22b8d347115a1f8c51640bd80f628d40048ddb24de370c6e5805d03760e243608dbf01ea15c40e28df308d602f437c87e90e1604b409782fb0aa609522b8c009146a370c02e807b0d4e489c0c481d50e3e1c843f487d10e161bec09780bd09ae118c23585711be51b060048dd71bb61aa496a8dbb050e09a41998a6a86b700240c1800906b637ac768815b0af23e2a1adc073002e28d43318657064e0e4c12a8169067e10bc1ad815502b628d41b186c100f61bdc0dd86cd0df21fa43858705038a1c4c0c486f501ea394c2b98e548e2706ec51a836300fe1a9c0c292b301e60bfc0978f1909b23c72382ca3506c601fc3539227030e062407986f48d9b01ec36646f583761bd437c87f90fd21c6c385812d05fe3c2475c92591c151bde51a8e5f1cde06c40728389017a1bd43fc871b03aa3a0c2ba81891d0e0714913435b84aa05a419f842f00f61b0451a836300fe00243538dd31bb649bc6e18dcb05fe06ec1c480bd0dea1be43fc87e90e361c2c1248dbf02024af40c2424981ea04b200bc0170491060e6f1815b1eee15e4764401786b64d1c0398a3502d2198c32b86a9002e0e441908183067e350c3c382890dee007c96a80ed00e2187620d8160802f01cc1ad80170f0e00a48ed81c502d20cfc37b80c102b606ac03f86a7030a18747688f8b0da715d47c6461d8312))) (q (ReplayFast.packedGroup 6 0x23d45918b1506ca048c7588b129d9313ec8d24ec59d620d5c1c84ec19d623ae4633878b0eca3af62bf85969d73125427d84be9d6b086c30791069d431d843d64aed8d1a1a2c3448ea106860d1c0898b8316ba240c576812306ca2d3c758c49509f64b8425f8ea58f122012750c689160a0d441a4892d18120cbc75086890d16312c63781130ce6048c1c88c3d06ae125425f8785228e3a9435d4ea18d123a82757c68d160a0d441a78349125a29e46048ea9865e0e441ca82a705aa0e040e181c7034205840ae809d0a4201c2752c68b1896155c6374ea19d4a31b42848503187a312c8ce8ea09d4b13e43458c4b09f630f475281231d413a9632d84cf0a963a86582835112593a7e254853a9d3704040bf4e998c121ae274bc4a323893a4e25184cc9d1f0cbc3524e8b87460ffa743c5fd0bc53a0e2ca879f0f8d0fae35386b287c30f8401083ea9cff197c3594e7b80a2114c1ce83e29cef15542bd4e738a86128c2674e6f8fda46aa735d2ef0f5e165432284bc9ccf19bc3594e638946134a72fc6930641396e1e98e598942134272ac4a1099d394e1ec85aa9c9f1a4c0a083208beb18242fa4e498d26050428984f68a5f15542974e438fea1a7271fc2ad06f938ee3f6869c9c67049c2694e2f8b1616240174e2d8a1212f41d584609c57128c29c4e2785a24a82710c123099d386e16b8392912b05640d1486590ca0d0c44a4e1585ae18f2708c07b00f237fa707c7ef0f8d381e9968e038f361fbc34e4dff8b0217da6fbc4970a6137ce15692dc9bdf00741044deb8a9a4634069807d0349379e2a2853e9bc70e6c9b14ddf80a2029a6edc053041d375e6ed81b51bad376e6ed9061037a42626edc1bb036e06fc8314dd7837206dc83b4dd38076017406c808b0492373e12386e8811706540454dcb8cde083a2b1c563095214e26e3c1c1020e05fa6e1c60308bd36fe0778dbb8096457a66bc1bb05fe04b21d0c29703ba0e82047c0dd007e113404745c7806e019a2e1c5c30b8e19aa2c8c5910cd5334e2a486710d65332e2a586b2874f0e9c1d2866a997f01e414c923297db49441104be9892e14aa5ddc1d91c322ede928821e975311dc2024ba788ce1dc25d0c1c701a52b5e019840b089a019499d808c946f0e2c1bb480d852e077403c805f25164b144064431855210c2516c1cb13c1282628784a1238927d607f814693c30ad48b249cb8e061bb24d1c6330bc52686226808c92f3152426749778066018a4bac02d041d246e20a83fc91c716e420248ad83ce083a44bc12f2426089a43cc39b07c521d601683e48c5f19b4359435f856a18ba00cc35f003120761cd8404901b087c17d83769017135c2d684049003152435947fda556019a3fdc4790ff30e6c1ff47f1873610541f347d581161f5437647e9a55601aa1b1c1ad031600d41b147e7881e01aa3f2c39b07cd0e8604592f904a50e7e1d0839f0cd51f8603187df904e1c5a3ead2ab00c51f4e2a581a4864b125c1d884bc863b0c7432e83248fa31cec9cb836a810f01d404346eb80be1baa044c29901111f2603c93368f870a4c9c247bf80ea4cf2124c1af04911ef60d7936c8f7306bc95c47b380ea45622b5c0090ad51ec602982088f57030c92547a98d4e45aa033c05b00cd018e02d806280d3016c034406580b60192035c05b00d5087e02f821e811f01d4047425380f2094a0bac07702e905e603b8178811701d4045443580f610d20bbc07702ed088e02f8222844f017c113422180be0882112c05f044904d602e8134825f0174097413180ba04c2099c05d026504b602e812c886701ec219443780f610da046c0750119095e03c82568f471fc43f247a18fe21ef23c9c7f10f251d5e3f887568f3f1fc43d8477b8ffa1dea363c7e90d8d1c963f487248e071fa438147718ff24ad235fc7f90d7d1d9e3fc87708ea71d9c3a947418ece1d023cac7ab0f511e363d5879e8f071eac3ca477d8f561e323bcc7ab0ef91dbe3d5876e8ee71f7c3e4476d8fbe1efa3b4c7df0ed91d963ef87b28d972004365476390021f0a3b0c8010f711d763b287d48eb71d943c147378f461f4a390c7d10e411b0e3fd86c28e5f1fec3b447238ff61c8a325c7e70c951b2e3f0864a86ab1d741aa40198d960062363c6c700311b0e36180188d7f1afc00c436381be016c1b1472b80b606b40708239006a062c1b14727855a098238fc05f23f91c5e07c805d242d05ce0d681728e271a2c8e147118102462a12cc08104b110fe041843e815b01f405640a980fa02a2220c08308810986040826084b7020412d425d8102097212fc08104bd133e33884ce8a771a9c29d453d8d4e14f229fc6a70a7d14e63538538814f01f405340a580fa0292055c07d015516ae33785aa89ab19c426a44d18ce21342266c6710999134e33884d28d4b19b4352470d80fe45120c0c07f030105fe03f817e830b01fc0c245418d4e150200ac42700291c2e04093128e0f002493f4705874645b237dc04922c11be60048df68def00246f946f5801237ba369c0091bd51b360048de68d8300246ed461b8012375a30cc0091ba518360048dce8c1700246e545718012370a2afc0091b7d10e60048dba885f00246e343c18012378a1b8c71f03a90d8e9a0806282e701dc07b818b02e509563018284839b0a4c0728389058d022603c81b7067a) (q (ReplayFast.packedGroup 6 0x433c83282ff218940ce216852a9147020c03f8543206521c643888a2a07f092c216910b20da0bfc8765033894614fa816c07d010201fc7c08288a04f006c0128208a043408417f902720be06547f8502180fa01fc83e902b032a3fd2804cdcb0511401e2fe82869fef01f4040807f1fee41fc0ca902c9f330a247cbc01b004a083a7aac07d00fe3d467aa8f51207e06448034f559eaa420a7c7c6d90fed221e37d839486730ce44438f8d868e204e1a188129f17020c03f8f79895214fa7b7c03300ca4cec3d943399ef2008c0638f6f028e467444380cb019201f403f8deb034a151c19c48478686211a19cc34310b6215c430850910d6020c040807f085a444419c909a9f0f14241a1885a9f031ac40d24f79910e008c0638f6f028e01f403f81a102963dcc438c34310e1221e01180c7028e3d6440b8f6f1ef2052c4438f731145221e7ac88170046031c7bc8113028e4674443887700fa01fc33d81a50a8e223c24b8509237d3de67ac88171eef01f403f81a09ee71a2c3524f6f80fa01fc0a681a09edb032405f82e09ec31a2c28c86a49eb30d444254f55a06606547fd4f51831606347f24f4f832240227a5c2ab03d208ba7a3c82702593d0e15286da940b014405449fb942e28141d989fa83e307bc0f8866a9e7f01e414792f68d930e6c3644f3b81f23b6279bc441274a151474f4f3380f611ac3b84f2f889211348104f2b9e5644dc2bb90c09e5715cc2bc90c29e53070c0bf4f258cfa1ae2790c40b22413c7623c8402866f0cdc3f54f198b02454278ac4970a593c3e8a7869a9e13112c2248fe69c1f383c2f94f058c6e1b543f94f018eba1cfa77ec5ed08693bde15382dc9de317b43104ee981020ab40694ee5856208b2770c0f501f23f5a76ec10d23b13b6602e93b29dab015c0174ed18b1a3b06348866a815b16ac2ff860101593ad606880c5045e007c0384eaf8c6a0b32754c1c1020e051a745c4e515db11dc2014ae788e23a2a46cc1af24e604ca3eec1c3055a0dda172c78d10121e743b986090be218fc35b42df85ca030c16f46738a9a028c0d4435f8d1a0d7c3398341068e0d0c1a288d90d161a24326865715ce2c5447a8adf14860d94970880325de1d643ee86b30bfa180c58f848716211f762a5854d0a8e2c4c58887dd162d2b9e1a28343068e0cbc5768ae711a92bb61978341068e0d0c1a288d91d52240c47e88f106ca4b8440386d5072a0adc16b8ec1120d23665918a591d52242a339c35f0d1a2bb446c8351069e19cc49a8ea9150123663398b0c8faf0a9c1c0467395da0cbc1af868d0ce60d441a787d711b22b9e1c88395054e0e0406081c3038e068c0d0815d0a9a011405447d78ce60d44576832f0d120d7c757868d0d163aa44938557072a243416b82cf12622314119860f043643f487f847b22b919ce576832f0d120d7c757868b0ce62bfc2ab8ae71d6a23cc1a98a411db20e3c16b8ed516121f5c3078ed09db323cc1a98a4106ae4b8440386d5072a3b5615b82d716123b0630786369d6b0e441ab92e110064bbc3ac8ec095cf0d7c576832f0d1a193432b86b315ce29041a988f307220e549ba81a295db1a34345864d0cae3ad4576834b069a0d2452088f315fe2b741b092e110064bbc3ac8ae70d663b062a5854d0a8e2bf457d87dd16012bb61af8eb515ee0d3c5358351123e1a2c60186891d5e19cc32686570aae3b0435b880325de1d6457686b30bfa180c6068ec5890e2ffa760c61718152bb62a5854d0a8e30045ff8c050fbb125427d84bd089244f21afc68b0ce6044c576835f0fba3ad47608ec506a20d2448f8c03181a048c3078c011d72155c3c28ed1a28e1ada762cec106be1f7475a8aed02261a34345867315fe2b745848af706c2183c1a686b911e6200c09192ef1d722bf2760c35f0fba3ad4089868d0d163b0457f8add15ee0d841a688f302463ac457e4ec186be1f74089868b0ce6193432b8351069e0d2448f8a6b1806048c2fe8c010d6612542a38c050aa63ae427d91929d6b30441a48b0c95cb2c341a78a808fbb2b9419783910d1a0e541538381038e030415b8357024604841af8aed02261a2c33986a102ca01c42ef85dd0fba314c6228b0d13ce319c0fe8ec08fbb1f746278ec518812b96197835f02261a2c326865715ca0d441a78927126a23642ab8ec5124a147c75a89210a02122449885fd0d66150c8b391269d6b196c8e285df1246121c4984ae5865e0d7c089868b161a2bfc479835314822b947628afc95cb0d7c32686570a3e2b943598ae78bfa180c584848715f52b963458aff161a155c2a185490996459c57d8ae51606121c58485df15f214041d9913495cb2bec2ec848716110d7e576868d0d1619cc1a38343068a0d7c091851f11aa242c47e88f106ca0bac97088030f5e2b942a1854911fe23e424d8ead0afe24042ec8487120d2b9632686570cb61acc26686010756241448085850b290d7e5768ed1065e0d0c089868d0d160e441ca8357054e0e0406781cb06be2b9457a8eb115cd0d7e3458343068a0d5c75a82eb06bd3ad65258a491d6229621afc2b7054e0d5c346868b0d1219cc16b835f04663ad45b287dd16c13ad63398eb51daa161476c47dd8c1e1f7435c4ed99d622e2275acb5716a626d42ab8eb49dab125436587851d713b461a183470682044c346868b15be) (ReplayFast.packedGroup 6 0x218c03a886d04ee121c42a427784ee180c41988691c2216043e3826f0ef31e7c2cb474180ea21b413b860110660afc41445318cf2380c89e40758d6201dc03d80750bf617e4434885510c638443e587790f1a113c1d583b3076e214442c874110be14c489e849310ba1f3628784cc8e831ac443485f910c638443e5877900f601d42fd8855089e0ecc42883b710b20eac3e387ef0946133427c851b0a1e21bc910885c84ef01d403c8f8d10da17f42fc883310d2218c70887cd0e8209dc0fd88289f1b21a47c687cd0e824af495a8864a57b3e343e287d90c0e18da95acf8d0f8e1e7c95e886f256a20cc300860310c621542c085950766175c42852b5a57a21bc414807500f209dc0fd92b49f1b4af47c6886ea57b4af403d807910e617d443452bd8f8e1fbc8e788729f1b01ec7c68e112573219495ac5cf10c54ace0fd8ebca55f0a9411952a58f5e1cc2951c029003a083a950c30704614a760f08230a53719a41915299904e019294bc9f502cd073613281cca52711ec885c1cb0ad942160ee910a9ffb014c09444df89fe125426f4f4f9ffa3d3c84252918d0619e433f8db0a51f344468a86071a35344630786091a214a1e07782e293f30edc1da89f88fab00cc3ea4535821e14d24f0c0eb13c14a0e0ec829d043d4a0646f88e5076e238293fc2790b4e078c106527d894614ea93dc1c51d35021e06e8469010d49e62c7802e98cb2de41a18c64a36719d48d944338732112421952778b72457a388c1e90e211f5606b87d4919b16ec11946298c52233446a81fd11c923360fc81fb120118a646088cd03fe230a313c62701a218a293ac60f0d7220143ab87a10602191c2d852738cb2194432f8665238249ae152822ea4d301dc07c81b50eed431633b857f218a1a6a8fdd1fb0d35498e2a681a8a4c3152426951b3a3661ada8bac1d922e949762928568a4b314dc0c05257835e039476c5253841216aa925d3250e7a3cfa923c2fb0fb9404603a807b20211b5e24b86d69ffb06540c58ffca487151422e523d8cf2390e26d87831c8548ee0ca923a8d8701e40ee86c2a477036404652398d260c9a08cc03b0322046238ac7030e2948ce30180a4939700ec06c89caa45f1994269476f8d321dbc2084fbd85220a5c7de522d85fe1ee2915c7f30d3d48a60ec821ea44f183c2d752238c1e0d8479252218cf21a7236bc6d70979486e070823905221dc476c86dd000a018a90bc1dd0dd5485614b929c977708dc5dd5211866e473a907c5fd0d6548369628220a2eb08d48ba42118422186a900c0150da547f634c91fb8d961faa044c1dd01111dbe3b787f4a3e317a42f385870b5547ae14e8754a3cf152472a49cb832a272a8f2c24702593e9633a86b69f470bfc14e88d89f43180c05184609e7706d479d4f9f8a861aca7cecf9d1f463e6c0c68fa09f3b3e747cf81911f493e760ca818b1f39272e04689cb0231478e2bf8594a3b712548d851d185ae0e528dac2e923693f0e11a82371f85471697482c8a3870d5c19351b58afe3af43429210a34b1cbc1de51978a8e1aca8c6c239046e434a400c5fb1001462e3019196a2ef1a4c1d3517585221baa8b6c547035125ae281896aa2d7076414f82208ffb1ff43c051678042009c0169165a27e13428b0c465089210cc1de876b8ed61dd28afc47907fd45762e086daa2b30ac49d55153818a030c318514581ee06440ba45358a6a476289bc52902f1449e0da80f90269448602e81bd25ed444629b917aa2170a5c11345638a8a10ec2b151078eba187a83fd07f0c3d43b61a48b088f3b1dcc3ce50cf86520e42862c7ed0f5e1652861c4a121371a4c33550998c8e0be2818c3b5205f16042ca502d87661652321c6430eca165c31f86470d3646d417c46438e9e1fcc17c86430d350b962aa82e50c8a1904810c5f124161ada172c55505ca3fc2809c3b51cd5401e35881a5034601340544ff78c123a0e2c08e830be13fc62aa852a9f1b181c2c285f087af180c0518286878b0f141eb802e9f0f0adc31b4f77a1d643e42f690fe9eb31e7c3ed4f5582260be25f6c51f0d4920e65f68066903f207c84c8838911f228c4474f2f867203240638381072121de138901290e307ec2ce4861852e1dc240fc345103d212e3be84bc8c971df432548478bf21aca41ac42d2279204e2a6845c8fef40f4818818d1fc50ce68308339065e21c484d88130fed208681782352051204e409881f868620d2409c84710960324012822d0716204c40f902d1bb63dda40fc85b0c060d1c33d808300fa01fc40f881b10421a6c2c087ed0f5e16542268f2f066a3fc242dc07d00360204012820f0511204e42580c9004a08b41c5807d00fe19bc30086b310b6068443b881290b7044c7c6867b0fa6151c7c3869d0fda4bbc1a1885b2332218243bcff71eaa0cf4810484b80fa020414382830c023e5a40bc07d01020b5c80347f7865e21c443b909b10721fdc7ac88168fef40b40fa8f770226212c17482f90ea61fdc84150c18d620a1a84dc34521311f4e03e807f0fa542661a7884aa10719ec34d507f8e6e4bda83bd037031a3f6a7fdc36522913fc67f88ff505fe3fea810c07d00fe40847aa506d810601f422e503b83f6400e2c085969fef02047fb9003031a064481d50039fee01f40408fdf0316400a830c0c9018e020c1c08016a0bf)))) (q (q (ReplayFast.packedGroup 6 0x4552a24c39d22b5511e1a78abaa88b136c3c9879a97ef19d433d8bf6a88701340524a8b86922a2a9f5c12309a923a647493eaa88317ec31753eba7d624129e3c555278d50fe1b092e0a827504c590543d8d22163c335543b83fe07f44d354398a9620caa1bc549013e0f6c2305435869e2a0a4cec1ff133950ce0fd89c4a863453c34c542f8d1e19aaa16c51d099d50ae0729174a853150c251942780ae014c26943a98bf20ea2a12c5f90ac2456c23a8e150751508e2fe8e14a84316041bd89eca7ef3c3c817520ba7da482ca0d53e9a7ee294a425c3b52062212c3da48db91b64fa29f9c1ff03fa264a9f4d3e927e5236e1a4835111b523961a888e4a37715348dd48e9869e0d44474541f8a0e0ed425e4a8f86922a3aa0ec05707cd506e30b867d0d6d47f617491fca8330edc735541783f64542a0ac3b727e34fc43c584bc951f0d3c5474a8786920d3c54354138696295aa08cb1706962932a07d40f06920d3c548540f94b20d2c5914a1783f2285a47dca4906a623eaa06c1fd1351502e1a988f0a813155c35b540786a6240aa02c3531201500e3b087eaa80315fc33b9150a7ff0ba434286caa7fb1e0c33f84950aae136a9fdc34912014fe61a78a88a7ef0d2c58e5395a72a2c729facb8f0c2e2e029f0d3e11645493e9278a5891b70d3c46d53f391aa0d2c47a53f18eca40ba9f7c6050c790ea6016802107514fb62c286170be14fa61a693e891c30d3c47048e5869e23929f5c35314a52a2e1a78a8aa7d30d4c52143a987520e7492953e78b56176c1f153e5809e029a9f1c2b705091fbe3f78804a7c3185c58d4e6f9cd639ba9efc34912814f7647c834d16214f6e194838ea7b307f446353d789f635f29eac3b723014e569ca8b88a7a70e8c2388440a7a3125c8fd53cfa79a20561a8834310294f36408834710914f2e932835126ad4e3633d8be2928f251c9c653c78aae35b2939d3c724e538ce2a483db1c654f1e1a4834317f94f161a18c1ea7870d0c60653c1805200ac13080d127494efe24b80a31c594ef61a08b04a7770d0c62153b98686303a9dac34318214ece1a493b1868630129d7cb0106822c5a9d6c34318b14eae17482f8a74f0f3c45844ab895600ba716c5091c5a1a7a9d1c54d0c5d4e8634083610d7138b62a687ed25de38b29cfc34711fd47ee2c2867723f54e763be87b4a73711d41578261005a4e929ccc903069a2c6a981d30310091fbe3f791aaa72b0d8457753938ba24e462448b30a71f192425f494786a20d244a3538d92120d34590496586a225923cfc7ed0d3517d62fa86750f3d4dfe3f6869ea6274dfc989498586a226129c5c67d0c1e1ada9c4c351130509de2c08276a70f3af431b9385846a16c29c1c06d00b1356e6ad8d60a5d7175c5be494392864baa6adc60f1ab54dfe1a8834912914df685885772231344e30486171a254dee30486171ab94de6304861716fd33ae281850d19d54dde24b8ff0a6eb2c5c5898b211646465624b8ff10cea46529b9c4ad0cd54dc61da936f9cd61fb29b6c351127d4dae2c0837a9e433c847e453698042083a8cad1950d354d9e23a863ca52f4a5c0b25363868631ca9b0c2d505154d7e9af8343069230029afcafd06822c4a9adc34116194d663038d5e866f0cdc34e53518c1246ca9a5c5570af54d268d586990cf22d92964c3b523054a8696492a0a6871df43fa91aaa68315141f54d119a22345a99ec3cf0b554ce630491d6a66f015c23043d187a2118298ec907069a2c7a989c90b069a2c8a986c3dd260f081c2d553038fde473a792c60f1e494be61ee846091b3017446c47798ef21f1a4a8c5070a12254297ac67522a14b2e96b92caa5e70d1c47a5057a07a15dc82b442182c210840ae52f196320d34480493ba5e20d441a4893aa5e323ec1a68b12a5d724141a68b1ca5cf2c241a38906a5c7040409452df8a0e142427d8cfe924b4b7c1a1835112494afe95f8ed78ae615e476b52df91f60d1c57e52d996fe185c5c652c986a24b2296bc34906a20d0c48f494386920d444a152cf8cea19ec57a52cd96060d1c48052cba58649fa963c50909f62d8a961c34d068223ca95fced30aee3e4295ec3311ec54ad6283850916694a865838347120949fe47a834715ed49ce587834115f1499647b834715f132fe0db8cbea0131ab480452278cfa489a8b0c39922c13abe0748eae89bf19e426f49e180fa278208cc0f702311b0e02f86c285cb18241725137837244da861c6712185268606e89a0811700ec0454ad781ba2b5a3e4c2990f911f0e07287c28f7f00cc3df523b83d64a828acc05724fd10ce2328432919b0a944664f8d838a4962701c03b247522c62a68fa090fb071c8ac424980ba09223d9c0d70f651eae07687aa8f5300243d4486d80ee1a9c03d926490ab1a9c0c2802b244a033c9d281c3002d14d60e285348b6f16dc93946d1808a1b42421c32f1ec121062b0844109460e7426947cb8b0a17da3a0c0750e821f2c2fe8343113920ee23b84e51bc520de25188338246134a414c349068621f23a0c74100e920961a188988f970d0c1a788368e83121c3a0479f8f8e1e363f7869a8e831d0430085ff0f191d063a088b10c060d3c420478d869e20ea3a0c34f0e82180c4598e110b021f1c3cf8277105d1d064218e110b021f1c3cf882504ef07f42cb40758e82) (q (ReplayFast.packedGroup 6 0x3149d48cca9507548c54184831509548e1a09522aa4b0d0c521552394da120c537511985e24462a89c5f92a2618f2a90ca990a0e2ac2a8fc1c902c9547653c861714f5544e1f585f90cde544a607cc0f0d65544e028915301521534a8e80d1019e0df4a895507aa0e0cc2a8ec05122a602a42a68631056a544e00b86b2aa0f04e40af521b895253e28e5d5132a0d0fae2d383eaa2330bcc01750b786c20d944e95073856608ba607d1cb002d302e02f921a87d7028c2fc866f181639ec1ce854b07d6456a3dcd0fd1f96446483987b9216d2ee660783651771546e168822f24021aca995c5571ae5302e2fc866f18160a14a8d854b02461acc00b932b0345546e02880a310f154661a09500aa2f038c5dd550ba39e1fd43ca95170af5302e13d80510146542c2fc863c976b2ed430b8bb296432c848d993e10686302c30b8c08a7c34f8458e5517870e4842a8ac34118f5544e11d82351f715446680950f890634c2a86c17b0345542e2fc950b0c720a12a85c5f90cde0abc23f8261019e11d40168e3f002e332c1f154f38a9644fc017811f099d308e6118341069226b2a71c34313cd308ea7189ae966b308c1a18b349ad70d24a794cf59ad6142467a5509991a0d2495a54f396de1554a7953bba7762d52a81c157034146f634991bca9a3540c1a494d107622cdaa81c34916913316a818c448daf1a7c66286d729a151d6690922d8906352a80ec14106391f567e487d5203932ae334831e97330d741b08b9897b351d45ec4c8da45a32342838caaa45b14249164d6b9a42141c6b5511da23a445c1c490b4aa0f43c48c68fc0a7732c841a4834116152c869dc8b209027028c4094bab98020d945d5550586c20d745d2550386862d5aa80cc350906308a661c55519854ed69da8b22a9ff1d5c40254fd820604143354be18cea2f82a7dc54b0351370e2a68dc2a9f3151c29c4bfd86862ff42418bfea9ef30942418c36a9bf51bca6f54f585d6086c8c254f3a32a4c0ca3e54f1890634e2a77cc8d09063272a76c343186553ae58784831621465659b8483169130461a18c051802465460854e9896214eaa73c6771b014b7e34d91cf25bd53961a18c76a9c70d0c4e954e195be0d9457b54df968a53762418b32a9b71224a2e8ce0a6074c0c7d253b786923282662d3b719892aae555850b09fe2a52555caab0a0a2a4aa6ccb0f29af160481645f7848a109c2fb50e5a1a243942f690e8a1b3433486f85ed21b153561cd8400a9a716042f851c38cfe470aa53c497092a35c21bfc2a706fd519ea3394a69e0b182478291aaa99b0edca6654d1995a0d245ab54cf869e2d225f0c67f0d022f82a66c3b519cd532e1d98870a993152c26754c78a06353238cc2a101ee1c628c7d18f07295316234829b0e0149e6347866b0b1b163493c54c38bf60f3422b51c38f1e451c24d855d09ba1aec09591c293270d241a7899284cf182413354178b02505a19bc675066d48ae915859695830a4c56047ef8fde4b82703c5031c0d53061d5945aa97f27141a789a8a97b0d3c5ab47a385d21a043d154bb8bf611823cbc7971e2948ae3b2922a84cf099c3ec87af0f8a400c13594a8a4970a3c92554b981d218d414a92a6a3fb19ec8fe54b783f6453e34c914f200552d604f9262a967020c069499d83fa2672a58c2e90d0e1e8aa57c49f05de3ab2a20c5111ca950ce563834f16f55036a06834f28655036a068a588ef31534a20426f82d214b2133c5810c6e099c13787792951519e1a49466a94f529c58f54ad8aaa155c6b854ab8246147c26754a98b0217ca946c6172519529e1a78a8ca94b4a9412154a3892e4fc2a50c5850d0a181ca4fc21b0b6152760a581a2a91b0f34a2d479d8f3a17c2a1ac02d096550468d08302a7f35044a1a519ba3364fe458c5435a86a2c3aa08c34929194fa61da8b24950f2a1ca084a8b95164fa28cdc34b2335526e1d38404a9334e742ce534da69a13daa4bc0c50add381e33c8e06a92b183ca3b549388e61582a48c60928ad523e21383ab08ad52361a58a44a9171e6c3c49326a913155c9c54d418c0e3502645c4870906322aa43c487090633c2a42c6092741520e30486810d6d473633a91cd28bd52062398440a3070ec48c1547f82d2068a00cc2ef05da006408b473983b61b1c39c93249c9f0ca4727547d968e120c59a5239828248e2a3dc01f005a0f8aa09c14119d53b0633785871d814bee24b92fa9c1f383c34d4a8f951e504aa3cc6810d714be62a685ff013e4be267ac50d19e951de15f9456a4eb1a0493a54758a0e2f22a39c2e90cf60c0296fc67717054ad695a8b350a0e2d5295ad2b50a1a2c9a916c50d18fd3546368815c99d74b7c6758d50a0e341c487d8fc9222e42d4916911c9aa335442808cf2a8e319d433d867717e9494e01680210b12494aa37c48709122c92980d301171151b62818b28a8d7161430385f296b32d645b8855316c92d662ab855516b151a64d7834b1319519e52a834b163d15a60628568a8cb15cc2bc90bca26342ec2bb9130a8c70a745dd546181a2031417048478cde211aa2fc6091f490b9621682e4a8bb121c2418d089a2f121c2418d16a8b7152c091851d09a951660b4914a8f1b1e343ed54579e0a473aa2ac4a10a221332a29c47907f951462ab85032365513e2ae86b6a89b079c104544b8bfe) (ReplayFast.packedGroup 6 0x1fac8a391b70aaa1cac1a78ab8950b02245428cf50bf2157c667c5470a9a173495a826b05952a160448a850bf2157c2a3854d064b51d434f87ed25de0c945b7c345246d2a161948a849533007c01693e6912b151c2a68894950b17e4044855f0a8e15342e68895912a0b2a4e4cb6f0686317244ac9c91cf51eae07a812e8abf0b5c14544f5856a0e021f5c0df03a902261f5866f0bf202242a586b30d4e197c44a8e53284a0fac33785f90a961acc00b865f0b56014472984f523a21eac05444f587d619bc2fc854b0d661b4400b865f0b560f2c30685cd07161b041088a030abe39fc92a84f523a9225633785f90112152c359919f0cc2152c0cd85a709a513d62a5889485972a141a2950081130fac2fc81890596173427a85470a9a067c0ce808900a20f8c0168a030bf2333c50240898bf2173436885ab0cce16242c58a0301120e441ca82d30b6e059c29191bd02ba04fc1c04a0385ae0a143a2c727072502268ad86d104be02241c5863d26020ad4067824b86520e02044c3930c7216dc1c183290112057c27c852309ae1d1470a8a991cf6280c542824b03f235ac8874e7ba2924844135872a9c2b2afc81f8ada957f51c434c87ed25de0c941a28abe953327245018a8503f251f2542ca99154d2726135836306ca0d1451f4745939201e454287451f6a432484490a721c241a482380df08ca0a5c0d680f71db12a1654286c328e238ea4e4d043210e4284832905f1f6203dc98247458e8a2724199834f14fd1d16135833306c72be42418afa84d70d0c1a7951d14ea1554981408986520e0c0958153011209ac67a92b50e8a0d8c457c34f2a410d8e67a9471239e2efc3f582e9282109ae457826b212e3f3c88090bb06c64162135c26b066653da457d08f1f7e43bc857904d06c708dc1b1426b915e09aa4e4d3d114ad09ae1358333148122be13582f70666547482e4089811233d43a28579214d1d163a28bd906ca54023a2cbbf0a1214341b28c148113434486590e52092422c04490e289eb17e42e686d10cde1acc32f86bd0c1a16ac73d801707161b0427a81a302961d12108d20504211d160ac91e089eb39ec00b92191cfe45fc051825f04210f062f682528597169c9a983eb0da217e433785cd0596067c0cd86b30d7a186c35386570cc210bc0c4832902b2527494e86f50ae2186467588af269a13dc0e583c0859717341f586d10596153427a82d70726157c2fc91d106520e0406786311c291b0e9778325068627245ab8b3707622d22192cc4518be30941928c368abf0ad4a1144f58bf213d2165d353009e0e0c2fc86330cde1acc35386cd0d7a186c2af8041222e082413180a305ae509436080170da60a3c91883990c32068c9379219059603cc3618744a22f068c73fc02d00521a9c8ec9219019e33569d4801689eb013c66a43eb89ea152c1f585f90cde39fc88b86630d654ed69da834926b54636395918c9cff152c2fc866f1cfe16aa88bc4f50a960fac03e804f222e0814a8a819b2a5744fc2694833a27e20ca88bc04f09ea0fac104802903c220dca8a854b0da2066c8ec84d309aa070c0e0865b222e0572a8ad4f909e9541633086b2a9f3152c8cf53f58a964faa41bc54b106d445e9fa8330977f14345df4a9989062a6255dcfc9222e08e487d4569818215a255ccabb0c2e2ae2a68c31f27eb054c1934e5f828246f472f82b1045d4dd60cd8166a23b44748eb8a8ea6030ad431852538d4e211a905c47707fd465e33790b6998745241ae834b0aae29ca542ca8515b530466618c1126e9454e63d835917f533560548ccf81da454a27ac5f90b9a13d46678cd4a23b0d041a5951c99ab447407682dd01a20ffa667c4f507d617e49294cc3998633549058cce811303dc04444f5a32e162c27a809d014601f498086d7005d4c068cb85a1014613d48cb915b0b1602742e686d10bf219bc98082852a36067c0ce84010cce199403e802f02760442980c27b23970984157863c8daf151c36b51978bf20fac2d5827f09ea173488ed15f0c7942de35391968daf12c40be86d7181f520429f46d78a8e53e429d844102fa45ba27ad5090dae17e42c483eb0b5609fc2e6866f09ea0e8c607863ca0e305ec29d44f5805a1b4435583a70c7a41cc78e869309d213d41bc833120e141569f791488daf17e42c483eb0b5609fc05185cd0cde198c36b90550d6542d62ab90959676120c59450558a8e4d9c2b046d7805a00ac17a86d70c79280e85b8a029ad74fd45c3472ba602155430b8b688daf197433480a30da2181460790731e3a11e42a3819f033a18c406682b50dae4d34184950920aa42547e4911721f642d488e872a8daf13e436b8d6b17fb2ff4a754d6b9ad646368a491b306920d742aa8b008daf4ed4a6886d72a292efe5df8509179142de2418a1087d717341f5503f97f631ec6da8d4b207e368a5dcc691223219aa4f3d505177127464e889e706b227da4e4cb57264e2dc23a4d0b70e922722863d1cb1f664634863552996260d0c60055278a1a3052a91c0c301820df2a89d119063d454e8a9863c84974f440fc8a39049627929e8cb0b04962e1a542cdb5049631ea1f5c6d107d6014454280ed0152114c16e82a5240215344234abf95022b6c56a8ab3157e2b3c53482eb27a12a4e2848a92950b0fac2fc866f2a2639ec1ce8453140a))) (q (ReplayFast.packedGroup 6 0x40e60d880e70dfd40168028fdca06b3fac81a818d20814016815818d20713fe6802818b1ff142060c89080a7cf28c44e181ff134d4f460fc81fb16f129869e88aeb03f229829e8c1fd03f628fa9c3c03700c918b615a862ca6ef009c1f2537386520ce29b0c0f9025d4d5e9ab88f6a687079c6ed425b83e2096a995c52503014c9634b85e8a63f215421740338066019298ac10b028d4c362138538a5870074961530594aa4c061a18a7ca3eb07140bf471da48a1c72757c29523ea3aba961c02b07c944c6a329130a57707a4155822ca52303bc15282e2a4fb11c41d18404a4cf16dc7a185aa860b017402f83048d6f17f414245598c26156435b5255856608ca929c14102c948ee07091c500cd48de2a9857aa463119424847ef8a061fba90ec49509fe4d0c25f52198cee185c35b51f78d4e151c31750e58c1e3fea560c60927ee1124a694ab788ce06fc56047d18eda201a1b3c1bf06ce439219dc6090cea161455b91ce83bf0cec0ef87d126494396074846723ed1dce2c087650ee643942cb4ccf8c12333c1c982b728ad478602b8362a3ab1ebc977859d05ee1302215c0e90855472e0cd81808573016c15c51b7a38208c2419c5c10d9103de01a80f70316037c0ba883300c9467e91d8405293600b418882308f5706f426c87aaa31b03dc0d68174a30b150c93e517f81c2019a8a9c6e300c9449607a849d09b938862a58e20a23b152c091942ca2370bac1805117892a136a887c0df03aa4aec03251098a12461a7c3c6d51f0d1e363c68636a2034e84a7f9184a1df1ebc3e28ebd21cb52a40fa82450509438e2bf8803100a201c3d787a10daa4e1a870c601245e16aa86dc0e92495434695580649d5f0a547574dc38146370a866c54b295543262a494c2a16b180c9864e538bfe394a4f0c1cb13c142be1a492c2811703640454ef78a8e3bda749c5431d253e8e02f8fa288b70174933445988b61ac422c50a7835e1eaa850c40b00720192396c72d0dc6018c00382209e7701dc79d509b8092469a84bc2d5059e034a847c7af0b3942260e9857aa10f14242868ceea0d30a2c14482cf04c141962aa91a2a0bf025c9b0505d80a201540d0445f80fa020c22f504d8286412690584f6a08f050c191500d82720c8a7d8c0eb01512f66064802e977f199c32c83209067491436f432583960df2135cbbf17b1022604485f9064a152c54c85cd04d5129e25184a723b109ae13580891f62403410283250fa6081c2a58832a087456c00b4fb184d60c94044854b079617e433785a705120a2c3598f4b1b7e1a9c8ad9200864b173404483250a9a17e4230826b01123ec4192459f8aaa4caa192c59f064a5464a774cdba2a6336a2cfc0890bf2167c2a6846104d602242cf8fb18b4e3ec281fc34316553ec62a685f90cde40344e9c6c50d651b0e0678561002d167e13580890d86167c10285f9207e08142fc866f0df6546c7d880cf1bdd167e80685f905120204337859f13a64c543594fc98b16274a5fec34106c22b723eacdbf1f92436c3ea823721f51b0e54183250a8e1b0c5fe854706924634a85503fa3960a1a541ca83256940362fc8289051616ac168858b04c1093608d824c8d8733d4361937e9f9f4a44a734d6ba9164dda541c34315090b2e1a08a4084d70c94165826b150613e4a8483d927d5330e28689b098232d24590c343186d09ae13582cb011217e45418a9987b21182547c68f26e509ae1358325151d274e2fc8a9890ef442443b90cc8753446c89186b522490d8e041836284d709ac1d447458d4e330a1d4c325281d09ce1b0835d14b509ae6b5826b059602242fc845d01120b2c13585f904e6169c230427385960224192874504d62c841d480830bf219bc23092f90b3e09cc81f89d303f20d1457b49d3868a274a139d03f1822148c806827321a930463538c111987446470a4c11a07e0cc4869827320152c862e685f91822109c22e42118d82005c108860c84d70c94a0793d3064a09ac2e68b212a16154490d950b223a1ad46614b21864a17349e9826b1642154490d8fcea07f54945354fcf8aae42d47dfc34318052a0e1928d6b29d60d3c5414fb5817e032416e4fb18bf219bc35986a7275215841e484609ad70d241a0834b1481211e1ac8af48e8b1d1416592528e8b0c94423872b059602242fc874508b9211e19289a10e5635ac00b82cb108d3bde0be94e89cf70a8c12e4e158952426a6f7c6b3263e069229ec0910a7935ae1d484408e57034439542cb8a960b2c192950885970c942a6854704d71734a078bfd05962a3ca8586b504d5333e1ab9148957f033490e49a1aa463bda395c0c505b90c9604485f90cde0c942a586b3157e17e42a5872a8e8b0ea49d2403f807e2682395c66f0d66197c36287450b550c9604485f90cde1cac19286b30e8a2afe16b87b1a47e0e4a3a2c1a5035239fc3d843258e56022419285f905ae0a1c1028744864b0c946678cf4912b070c8ec43258a9a151c2e6889507220d5c19248958a9a151c1948895157e51d255cc0291bdd1cae04485f90cde1cac359865f0b561b160d281a900fe39fc08086c500aa005c1b1c39d005d09ae8d9855504d60d8c1a28a4c950b1424a9348afa2b616241ce85aa8e5715342a385f90112157c2e68a8507220d5c1928cf5256a09ac4574325864a0b2e16591ab23ae) (q (ReplayFast.packedGroup 6 0x40407f80e3026e1ef47518e790e2e45cc371840f270d1ef616b866d02220cc417d80af01fe11140798137081a058e9c386dd048e54bc09885791cb904de16b866d02220cc417d80af02b2040407f84451d5655c474087df270d044622280e3015e03fc73884450cde3b0c03080f300560074336867102ca10641f38f5b21421b7412387bd09ae148a057c2d1005202bc32a8653026e04440e1864d05ae19b4222806102ba0cc43708326815f02bc222866f254600a416881630272054c083822d1d86410474e8eeb1c8a3c2c0c5823705ee230a0b1c66f2546111405780231c4e038c015801d0c66058c20c84630cde19c41f38ef308164284373875b092211242388ef482c71954329811105ae03cc3378445015e008c71380e30056007433885fd08320f9c337866d0c7217940b18cdf0dba386485085c11e21337e336866f0bca16b435787671ef611c423b83fb0b82115c7898f1b1e221124219840b19be15746744f7ba492091c11b8cd7044645ac90a82fb1ef61f7479e41638b5a3a2473c90a10b821b747329249046e45aa057d169088a018433792a301e60b5c77c8037257a0bec09c81631d0202bc09691730dc655c40718064aae31114015801d0cde19c420383e708163e0a057c2fb016e02bc0dd8bbb1eea0c2c78b52bd8cda4af28b4c44505ae01848b455079dd63914a75d52f1a9945a627c866f254619b4a75952f2a0e3baa222c01d088a45a2a97c66d0ce254bc27d850316a954be337866d0ce213ec281952ea9d735342bc8e30a2d30b5cab781391b820bec33792a31b9a03cc3368dc922d2101c2f28639035e04b42d68df50e1e48242e08dd1053e076411351699b9253ac8b4556f8cda0cc46ee54eb8af237b40ac8ddca2d33724073866f2546373416c801d0056008c33882d10c6655bc31c8df508d245a43bf8491088e0fa46f28449089a37a46dc847329d6029a8b4cdf51b7a00ac01186550ca6098c94f92a9011636e413d8dd50536076c12985ed1bd211cc8b480d30a6e04dc088556f9b9255b62bb8df09d9f112c0ca8eceaad73d2c7a18288a01300b40109008aad3373c09954ef80a253baab3c6af0cde19c41f0805708ba55961ce83e6aac7118470e93d30f66112c7bf4ef185363bc2299c1c50a664892ab0c56d0a7a034aaafc10d02fd55765ed8c4506b232b265ccc5317c60d6465c49f1935e4fcc4f8555b8936136aaaccc8706922cba752cea5264d555e196831caaab03bcaa9c04b00e1554600f802d07cd216e2fe885aa0f7032405f807d01020b8c1435077892a13fc25f50358bfe41da7a7cf4f206941de2a483d908bd1e761e987cc8a5710b43ce852a8a7b1a9c06580c7010601fc29e50378532116a814c60322a93ffe83b902883233ffc83d8191206d40060c89000aa9f13241f3554d8c1251daaa5c02d00560bd2a58c5fd0c5d1f1e24d842d29621f1c2f8522f8a920f649178e52aa9319e4a1851f5805612bc6f391f50a7150c6a18902e8f63028c30182d70f6245527fbc46108ba0eac2138ff6938f048c339417d8146180c0be817b005e55244e383d6aa93180c84b843b08b9551e3008e66a60f18041ef9306aa8b0a24aa1c0ed014d55062c582051ca554fe33786710fe23d1299dd33b0f6554dea9b8b54aa7b19bc33685e8aa771ab4040807d050e207aa9ccb6109122ca2a9bc3b7168d54c60128081003601f4804881e8447076411b8222aa5f35640fe8a1c91a7260c0fe88d292eb015c4ba83e69a9b54bc27c811312a2057c6a6866d1dae13cc963552f82262544a97953109f2057c8208ed72a6b13cc7545531aa623532a99c1fd11a154c633681150a120d0c499552f822613e44a881670652057c0a08d4d0cda14241a48cb6a93b15e475953b78cde19b42f04d4d9dae13e4089895102be059c357866f0ce207242798d4d276e3aa40a3949d25462584759818b1d214ede3388b4b06524edaa93c0df00c92546a93841d02261abc36881a90cda19c495a811512a1549e357866f0cda19c435695270af2107436885e51c0a170475b952f1b7e3b2c2308409089a3372a97ce0503ea19c43568ebf051609c411a89989a9b19bc3388a151a9a07f45a555278af2549aa96c66f0092083c0f1820b0d5a1b4437d8286aa4f19bc759820b0092083c0f195258d5a107422286d1050d54760fd8a48aa370bdca005519853e0a447a9551583b2542e1488220aa13114c1f449638cde19b44b18980aa0315fc9ff54ff81c64282a77c66f0ce21f92a75c0d3038a41024b1c66f0ce214244b146fd8d5e1bf2757c0e91d5d53a63488326a9cf0fdc2f4549f8d0a527a707c5850c0e383a9f1c24527c5530e15b8772999719c466554ab89ca1c12a45ce6b1c7521d600f8874a8fb15241ec84cc9f1f0d9433d911b1f1e473a737c3b11cdd51962a28538a237086c88d542d8d520a141084ddb83c2376a7cfc6710d4e3e7a7d2c5551f491dae1cc84350ed60efa7d8c0451f61509653b8a4103fa2642a08ccd5073a005aa07c14b1ca939262508e48a32719d49fb5031a062142ca18508180aa1332819d181092a464a7fcc49b20653fd630485f28c5b11ec31647299fea42047fc42018e524b14391874704014fae2a584d28f9b12843e650418d5e068a7fac1951ff133460ca818b1fe932ae32d8caa9767334460483651765) (ReplayFast.packedGroup 6 0x6bc07a824904f609fc3848f351df24a7c0ed87c91d56039c2bb8dfd0f7a3e420b9c47902e50946337825082e70c6c2e4802d080900ee07b8263007637447858155029e38e47328dd3107a383201dc0f702e600ec06c83a182a6377206cc0f71c3d00ee0b98149029e39140b982d7029205440a780f705a23d8c35782b704c653ac775924d04f206a470b8f2701b20654045803b0742258c37692c50e3e5294801417382e603dc13183e91c0237046dc8dd31b7a056470fc5791bd938060b983e902aa056c13185790eff388c7408dd31ca10fa607b864d0caa0b5c13183232ade385c7388dd31c8a055c2bc8f6282e709fc13d80f70efe0fa40b98dcc8eff09ec07b864d0caa0b5c19181732add0fa61f4827b0c7238f407b81731b8237543bf807901ce11a40ac88d92a5e37b23bfcdc11baa36f40d7807901ce11a407a845a87d318e413d80f71bea05ce022952481ef02bc33682d701ee0fa413d877f06620bec0b9830b061a380406f86391c3e2eec71ec297053e3cf270fc0df00b63c0c7328e1f1e3e01e40d791732989387e3388e6504921c5c71c8e9503361242700c77f05ae19b4198817306160bec1f4827b01ee3aec75b82972a2d05ce3bf866d05ae38040a981731cba056471880f51d8e06ec71e833105f618e40718edb08d237f20b9ce3d00f21dfc700815307d203dc01b805b01be05cc73a81b1053218e4744846925164aac03290a1080e53bc73c417381be03dc71e81db0efe38040ac83e904c606bc70f8e47053201e402d86391cae11a49a7928b253e4aac12990a10bda392c0b98e4c9c3f037c07b86550c9a0b5c336877f066238040a9832705f600dc3378e1f049138f632a864d05ae19b43bf83311c02054c193815905f60fa413d80f7006e19bc7348e3d1d76092406f8e1fa2e61b8c03284070b821792700c3e904f6380479a85791d7538061f480610cda0b5c3bf80f704f60cc47008e1f02be19c4057849103360bec13181db1d3a3b1c72e87b31d193a761f4866d05ae1dfc07b827b0662380470f8e9d0af23dd274ec0f703b60fa4030866d05ae1dfc0af8671015e12440cd833105f6098c2bc8e811d561ece3d987169c3f0bec0a5830f1c6238f47238e3901be0a645dd4e0185ae19b43bf833105f60fa413d80f700c2044c0af830f29d63b4c79a8f1701be0a5c5dd4dfd80f240da3d9c709253e1f223bfcec301be03dc1f4827b1e4e076c02d86391ed611a43bf86dd270e428420394ef1eb51dfe14d807904c61cd43b88253035606cc2f681371ece11cc7af43e981ee00dc16b87b301c6019436e824707d2385c33683310efe0bec6fc8e0102a638141248dfc9c031dfc6fc94eb1c451dfe336833105f605640a58e231bfa387c70243e981c61ecc07b803700ca1b7c954806104c63dbc047844708960fa416b87b304c61efc0c480e301ee00dc03286df2552023c7b786dd048e02bc336867106620bec700877f025205640a580551d963e0c73c8e1faa5e38660d781328eff1ecc13187bf0312038c7b7844b088e03dc01b80650dbe4aa404780af0d5e194c725877f1c9938060c484470d5e194c0ca8ecf1d961dfe1ce877e87d319bc3388f5b1ebe0f841ce83e900aa107c0b347b38cda19bc20385e50c7203dc16b826301c6103c70087b30cda19bc2f28e190b8219b47858f17066205640a982fb1c7239946e98eb68f67098c36f92a909061eca700c5ad1c52170470682371c3249448b54ce981ae3dba3bfc4412902456c067817f0a751246026812882e70144337867102e504462248cdf0bda1dfc160843481ef0b4416b80f701be035c759924d1c0903de337866d0bfa03dc08884070c721794248827f29de3bca248c40700b61abc337867104c612447798eff07c2103c223845d1df252ac2e087f11df63b7c14f8e090062021c0d98eb28923101c357826304f2559c2308f2d1f0a0a6cab185c127a61ba47888f7f0e6a07741e0411181ee02bc3388263022212444ef8ecb1c3a1efc0c481951ffa392a4efc0570cde19c43f847bd88c6071409b44918ce23acc7798e090f7e06240ca8e35087f0154094411181ee19bc338827f1de601440888173873a5422088c0f704fe3bcc0288eb3015e19bc33886331dea044403280351c6a04a405183e10af2107c77c411188ca19bc33886e70eb615e42488ef9088e107c1f040f785a20b5c1318633075600e43de811104fe102c03292ab0dce1e0407b8cdf1de903de13f80650dba02f413d8ee3015e19c4319875b0aee3bec23980f70ac2111c45880a1092204a47c684691c6a3a4477f817325260cf477740f78a4a14dc74881ad0ce2019407b86dd1c6a02f40268129031215e40ba8ef901f20534730411184c60b5c16887bd00720eac05786af0ce217f4319846102223824205827920120194373875b0aee38944ef847b19be387c21f85250a6e38040d281ad01ee3ff46fc4cdf889248c24efce2908d2520424884491c3d0446131840b007204423efc6df2552023a3dec0391d6649342058e05022304440474445937a0d0c4ef41378cde0b642fe8e271b2e01f47cc4111a1a21bb2057c66f254602bc0888159026e058ea4e8ef8826f111407186710cde1ef400e802b07ce02bc33682d70222101c19882fb01fe11140798163026d1ef622282d70cda044419882fb015e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f5c1d181c1038607147ea8fe51fda3a2426b84d907fa106c7f5436d843207347ee836d00ee000c0078fd70382070c7ea8fe52532335a1b6cfd9039a3f741b6829d1fca072c5d9c5771fd90db6067836d1fde16e43648fe7043207347ee805f03561b6e94583a5a55642821b6c219038e07347ee805f0356033c14f928b27924aac11b90a100ca3f6c7f38031000a0e6c20a85a707fa1fc41f284d723ce3b6410ec4eb1fa908660738fd8838f16b40e38f9b083a3f640e68fdd019e0ffc2018ae707360e9426b8fe908b201ec784813f1faa3e8c7f281c303963f5c2a08fed0a5233820e3c36d039a3f7414e821d04323f9436d81c686db16b4067836d0d923f9a1b6c1cd1fba017c0d5803921420db436e821b048e1dc403b800f1fae04b40e08fd491b30bfc941482788de11ac7f78fe9074649da36dc82700d50db60e68fdd00be06ac8f980771fae07040e1836c8c5707c4130436d8eaa3f92072c0e51fb1071e0e381c31bb63f520e6c1cd0c563e6c700836c8c573a8c0e68fd901be016c0e48fed038e3f9436d81ab00c64aac31592bb1fbe119c184462b9c02073631581cc908b37847f241cd9faa07347ec462b976621120e6cf9b0db6037c7228fef11b207840f48fdb1fbe00dc03186dd0dca091c3678e951fca07343154e958356070c74a8ee1025d39167cd84691c8a3a8e01b8ea31fb5391636d928901be06ac7228063001e3d1a722c05b0db606ac06f92890fc247cc7eb82a103863f92422c36d1bf637e40b0830706220e9c726436d819a0db411646db8db61704066836d045d1b6e0668f9b0b821b6c1198fdb1c8a3f547f1830b108a3f6246cc0cd088518ae3158fe0908b03344228f9b01be3f9406780cd1bf637e47518fdb04763f847f1862b1fde0a842e0822f1e96467c7ef84d707d201e47f6846f11b118ae06780cd0c7216ec3154ea3819a457274ed2bb00f23f7a74dcbb31f353a562dd84d7005a3a3623c8404973b0a6c7f7828f1fc216ec5ce4e1f838e051a548c465073210d2311cfef0c6a11a407485ad051a034426b83f715223f5402e81bb1d123f741558fdf1e7e1cdc30f86230bda1ad47f48fed1c3e45e2744c1bb00ba0bfc44b928b256e4b140098226912f003c008889695230fe45484e1f9c3e135c2798fd50b5a14dc7eb8e891fc20a347464e89851a0a941538fdd1fca077417f8e889d1b03a479d4e89844e484c8934e75a4a2019a5cec0d501de3e6c7ec8b9d1fba030c11780d501de3e6c7ec8b9d1fba07ac0f6802d018a37ec6fc840509c6395a5cec1af052e08dc5dd91eb05f62e747f14e719fb2145c72b4e6983663f62732cfe31fb2056c72bc5791fd5393620e85c11d6a0ffa723c0ef01a50c2603c8299251501b603683090627054c7f1406d829e050423284691fd23fbc04183a324fa1c1472386910b9201b4a8943098282118c6fd8df902ce0c4c18484691fde16e4a4d4e4788c6020c23384691fda3fbc1d183fd00de28b2722c2371fc60c3c7ee4e3d873e3b52718c38b1fc5387e2348fee86db0db4062841d005a17041ff4e1784ca08d41644e01861e3f8a6fec29b04a63c0430f4de186163f8a6edc7171fad371603c921699b70bec5facfdf17e71f747eb4bb382b63f8a375c29100be1bac95381d703ba098c12c8fde9073000c00888388eab1d547ea4bb19fae06b47ec4b9f9fb206b40d98fd72a6a3fb25cececd1fc92b6e06f8fd895230ff4535c4f309d629767f689e78ae63faa4b1c14f1fc5254620a9276907b025c0d447fd899e388474d47f78bf6401a3dec5790ae642a23d9c50919451dfe07b834506962bda394c7290fed0d665d98c6f06b22fd2376cbf319920d6463344f189da2ec41b28c0689db0d841ae8b9c89d32ecc1b0835d173d138e27484e30cd509ce1398a5d14d60d94548427384e629a41ac8a8087d313b427891c08743279c66d431b8afe16ca16ccadb0a122aca168cef3089a3822135ca4704930d0c53741878d2613da09bc54720e103de1a4834f068629aa06cc54d08ad02be22684491fd1022e07187fd19bd00ee07b803b1b92022c01d80af02b638c44a88ed2815f00ec761408b80760554761403b81ee0b5c01d82fb2ade022c0ab80d881170b5c336803b05f60cc47228263015e385c07b956f011639c40a880d98af24af2045c08b0dda49c43368671214e15e426b92bd0836148a057c2d70cda00ec17d83311c8a03dcab782d904fe011477594eb030e4af201dc0f705ae098c01d826b063655bc6e080e7035e02bc0ae8dbd0616374c07a82491bc236e4384827b04fe4a7c6ea8dcd03b637f43e4846308ce371409b81c51be102be16b80f7063609ac6e0956f01b200ec057864d0caa0b6416885fd02b20c842e0956b045e0e84016846307fe145c20243a1835e039c338807d04f612440cd8dd51b8a01e407c845b053637d4516956c863700ec18d80d905b217f40c38045268e0a2218dc04904a109ae06c80f702a20e8206cc31b01b200ec1f481491ec609ac03682512a0d09ae3368671282609aa1f4c31b01b20b640b0804724050c6e01d80f7015e19bc33682d70bfa0cc4187830b063637040af8de11bb637341f485c12ad50fa6338826304f612446ea819b03b61ecc6e2431b82aa0c6c2bc8e508637055433682d700760cc4185830f04c62544740877f1eea) (q (ReplayFast.packedGroup 6 0x3f5409a86dd048e08c411782fb056204cc0dd8fe48887110c7f5840f043200b41cb839b07463f9c7f484651e9641cc7ef8fef0c6a0442221c4191d150c4695783079fc60bec187830b06220c1c7ea85b71fc9104ea938fd886db08e407287e8825f3f540dd8754821f0e6c4a84107854a041a085c079240e4212083cde1045902c60838fd519ae041c7ea80b106da3f747f182ff1fca39947cd810f021616b417d8845016a104c0978a371fc104be0838fd51cca3e6c087810b0b5a2114079802b01ca08e422184790e5a45cc09784d707fa101c41c93c888872114072810f021616b47328f9b047237147ef81071faa02c417f8fe505f61364375844300ee0e0c5f944d98c6a3fba221c0e50dd60b34008920d0e8d104e15382ad1fc23f7c07282391b890db62e0810a8263119c7f6410f821611a42dc8fee8217041c7ea8cd70056042c202810702623e6c10c84d71faa03cc097810f22e611a437185751fdd04c6015810b197d043e015810b07fe101c20284d7020e3f5442280f3025e3b648b9800322a5042e0838fd5108a03cc231847708e23fb47f481bd00f6086476c8219020e3f5402e846308ee3fb40de884508e23fa403d87710dba00ac26b84d908023fac209841b1fce42847cd40b1816211dc7f681071faa118c0de821901e621142388fe900f6116a058c02b01620ffc2d683fd108a08640878fed09ca3fac7328f9b06da04c42078fe10e1e45cc08592090dc63f740328007044d0db601580b107fa043c7f684e51fd62114098870f22e6482420786e3026a110c7ee410f843200ac05883ff0b5a0ff425684d7020e3f5442280f31bf637e40de8467256e01dc44b8fd71fba04342e240b1821e45cc37185c31f3602c47ee810b1fc204d607290a110663f9a085c02902160a9409a40b18b863e6c08791730dc61c3c9048407108a110c1b68fe10162042a2e1c41b08eb395c7ec436d882a0db2221c239039a001c10f410f820e3f5466b810e8263041c7ea80f309ae04c2087c1071faa03cc096410b820e3f5402e884501e600ac08782a5054e0a8c7ee8fe51fbe06ec03c810b04324a2a087c1071faa2114079802b004602d46fd8df901a6391c06a8f9b1fb206bc096845b22e601dc00186e31fae0194086810f080e45c209ac46908863fba085d271258a04d44059084820f2114079802b020e3f5c03b85c30e76172c7f782a9056a0abc1598fe11fca3f7c7ee80e5067a017c0858ba91fda11d47f4913708d648d2085c5cb1fde042c0848b9e8b97042c0848dfb1bf216d43e485c30b963f841528fdd00be041c7eb873b00ee21144f3934f12c62b6c7cd47c9820e3f5c2e185cb1fc20a9c7f282a31fbe0cf41528fdd03ba1cec068884501e600ac94f924504ae05e42f68525274a3fa22e5c5cb1fba00a4084810b1bf637e47f1830f0b8a08c22e5c5c3018600742e5823924063e6a2e5c0e50e76170c06881071fae01dc01585cb1fda11bc3e48f9b176216b465fc41d07fd2ec607280c322ea4a147ed47c98e76017c0838fd700ee211494592ab0b860344015813b00d6101c1fe45cb8b86042c084802b0b951f0e7ec86350f85172e06885ca8e77041c5d845cb9bf637e427985b50809170e2e18fe5016a0e041868fe28b871cec08581091bf637e42e1802b0e7608640838fd700ee21140db85cb1fba017c70092f70e7a03cc01482611fbe077465f83530f9139169d284410a8a14ea700cba91fda11ac7f4847588ea3a325d4c4f31d191cee10c8fef0e7604ec0838fd700ee21140db85cb1fba017c4f386ff06b600ac5d48fed24fa10047f484150a5210cc7f34ba980562ea24f3c109020e11bc2368fed1fd245f493e473b9fde16b40838fd7036e172c7ee805f108a00a41308fdf03ba0cf439d87c91fc6098c0a78f9b08d2371411b8ab91fb51cee03b884501e61cec94f925b269e05e4236852522f23fa22e5ce0113cd17162e285cb0cd5279e014822c908b279c1468029045a279c7228fef05422112722c9e7051a00a42214b9f9bf637e42e149e79fba0a5c7ef828d0052098223ac4751e6d1b6e0df8b9f061a3f92271c05b08ce086436d41ed9bb637ec6fc83e91fda07ac0f684e313cd376e0168405080211dc7f6841913cd335e0d78fd8976706ec955805d04320c247ef86dd001e1dc414e8fdd0b763d2a2dbc1bb00ba08642e4839f0dba4aac1238133025a135c007882702e63fba1cfc2191bf637e48508fe7073e0194203840f1fd616dc2e084e3080117260dd805d0432000c0028037025a3f6c9388f430b923fbc413c46905424a2a38bc05f1fbe01e436e877107833f940d88fd8839b08e48bf41c785360f0205ac1c71f3602d420380c11fc6056c7f5955308123f9a0e3c0b5080e08640e68fdd019e103c2058feb1fce1b246f1883b0b5a16e426b84eb1fda3fbc7ea8827053e3a2479d8fe503863f5a05ac219039a3f7405a846908ce11947f78fed1fd207240e581c507463f547f28fd705fe071c7cd871722e61b8c2bac95106db42847f341c7816a11947f484671fda071c7f5841b2955071e2bc8fd8816b3f6405a8fe503963fb40e385751fd5071e1b68e9a816b08640e3836d1f363f6405a8fd503922eca05ac1cd1fba017c10c80b503560a7494592c505fe089c009845a816b08640e68fdd019e01ec03b80b51fd2) (ReplayFast.packedGroup 6 0x447f080af1fca03967328f9b1a863f6c01b800d062201b47ea81bb01aa016c3c392bb03d63f7c2df830925560e7a008c0af1cca3e6c008823b047204bc7ed81e11fb9004600680d51cca3e6c0368fd51fca06ec00891eb1fb900460578e651f36004401b8fdb03c20034061822c802301b47ea8fe5037639947cd805b001a03548f980af1fca01b47ea800d018601e400180111fbe03947ed81e3025e044436e924902622af47ee413185fe087a097c00d018639947cd8239045a3f72088c00d01aa39940318f9a81cb02bc0368fd51fca39947cd823b01ca3f7417f882a81cb3a74057c0af1fba399400680f11cca0c1c7cd40af85f601b47ea8fe50376003406a80c51cca3e6c02d91eb177608e47ed8fe10027003c3b8928b08b61b7496280132142089c7f385ad0d91003e006806d1faa03547328f9b00f2003c7ef812d22b245cc7f386e3214101b6189847480b3140c2848ca0801b044400684771cd23fb2006ce651f36003402c8fdd047204440368fd503763f9405a81b51fae01fc0de8fed145a3fbc31a8ee91fbe04bc14880e502621b7437292490d9e48541648e170b5a098c7ed91df080901b6097806d001a01647ee82911cca3e6c11c80b1016a051c17d81310dba492438f821f044a3f7c00385ad010249f440e80d31fd23f9c15780af1fdd04c60978e651f36003402c8fdd04720394034806b1fce101c9ae412f822229ac7ea81bd1fda139423a411180da003402c8fdd052239947cd823901ca04447f3803908160ae441c807b0b5a3fa45738e7124f904460978fdf010201b400680591fba0a447328f9b0472039402d80b507360444945807b1fd211c477480d31fca0abc09885ad0c4620e42038704826301ec7f484710d9104460978fdf0102003405a811102620ffc77480d307fa3f941578622826339947cd805b001a039402c8fdd052211c47f4823908ee3fb4799874308f23fbc31a82cd070604bc7ef80b5026238fc7f24131801a01647ee829101ca39947cd805b08e23fa411c84771fda3ccc3a184790f863fba097c06d001a01647ee82911cca3e6c11c80e500b602d403c81dd1b8a3cfc94585ad0e7a1cdc95580691fce0e6c0888ae722be0ffc7f48fef01a217b431a8eaf04ae18841c1835d101a3f92088ce651f36003402c8fdd080e0db2034c039081601a2036c4671fda003402c8fdd052203947328f9b047201b40978fe508d211947f78fe9010628b2036c0b1016a01b40a384f302610166099805905563f7c1598fef01a200340728e651f3620cc2e08fe715ce04447f4413380b20a341558fdf00f239947cd85c107da04cc7f640b9851e0fa202cc5c1026900367328f9b1fc200347ee85c1062100367f080b506de003423484651fde3fa415494b2801b02e41b781ed1fbe0a5c03c8e651f363f8c10c8fe100b2016c05a928b258a421417d82a31fde0aa4006833901a50a8e7f0805903da3f7c14b82191cca3e6c02d80b900f24a2c962908505f60dbc7f180b1016a0a8c7f4808301a60a9c7f282ff1faa051c0a984f314b90a8e7f0805903da3f7c14b82191cca3e6c02d80b900f24a2c962908525ee1cf437f875d03ba0a8c2f682a70c4a095c1b28fe481730dbc0f68fdf03ba3f8c7f08059016a02e41e082a70716034c00682e305ba020c7f7863304c63fa42f68dfc86df07b47ef81dd052e39947cd8fe304323f8402c805b01a2118c23b847108f23fb47f48fef05461b6c0de8fd4854717b403c86ff25ee1d7439e861f038e18cc13182e083db3f8405a8d9708ee07b47f6408b8072102c045421da576350c14440af881602bc045839900d2181c36e87670869016602c800d1fde13647ee85ad06de2b9c7f4846d00f60a7c7328f9b00b602d410c821d0546365c16e847704f23fb47ed8237006e39a48f9421d843201640068fef09b23f742d6836f15ce3fa4236807b053e39947cd8fdf03ba04447f3839b0d921004905872b1fda098c0e385730e7a3fac890821c822317b42368039081602bc1cc876b0222164c4d1436f880e13647ee8059001a3fbc14f84151fce104c05a8d971fbe39947cd8039043213647ee8469072e020c06982a706dd0e5e23482191cca3e6c7f480af073217b421a83a50ee9016626c8fdd0b5a0164319863905a60b5c7f7829f072e106423a441388ee11c47f68fe900f60fb21cbc219016a11a47328f9b00b615d457384771fd23fb403d8e311fca1ad40df86ff0eba3bc473d8fde80b313647ee85ad1cca3e6c02c843105c23fbc068828d054e0a8c7ef86c91fce00e420983ff15ce0e5c7f4846d1cca3e6c10c840b251e0442209ce651f36101c10c846906df1c5c209405989b23f742d68e651f36016c05a82cf04320dbc20a8fe7007201647ef8079052e07741f68fed08ee034c03f802701063f5c2028fe909e611941cc92691fa90fb620a8fe71cca3e6c73484e280b3105473280b1016a09e46cb805907da0fcc6ed916e86df0b3c2d684d91fba02d4573857508ee0dbc23c8fee86df3fb47f4846500f608641c18e651f36016c14f8e311fca1ad40df92f700e60dbc10d8a3d147515d6069802707fd13662d68e6506223e6a111c223006e39d2221d1c1045d0fa613282c8846301c475a874a83db15dc7ec413583da1b82099c31108ee37ec6fc8fe10886101426b84f307d2))) (q (ReplayFast.packedGroup 6 0x46c45a8849321990e9626b8b890bbe17542ed8b8716fa26fc5ba850324421fac3a3914707491d0e251911c8c232e1c28192210fea2e24319840701122dd49fe8b51094650e41d5886710d2431424c43d5824a0f54268424384862d7c3a18b870c22210c23893948c232e245af82430c222df43a18b87137e1aec4028757108611c458e8aef29ea2c1a3a1c74317124c0c30294230dc11d1e8d991b90c0a1fb43d792b32846294a3a1cb89163a48441ae8b068c2318cc43388690b5a17542e98b31170e126628691ab0fea1e5419b91b3054211f42bd91072071090e5af8b89170a090c5ba8499170e18449c98b7c8c23183c8d984f90a122d440888487168512665c285dd2721090e5af8b850c222df44df824309c10eee11581f284872e145c484891662121c5a18481091e219c43487430bae2e1c19b91b323561b8430a86350fda1fcc3fa92ef1cd61ccc3ca83ab075e0eec2bd88b1036224149458197255612fc03284990482090c0ec87768e8714242eb8b868e7b28245a846118c222e2239dc67d0e6f183c871938a8e5b4c544fa84ce8e3f0f0c266452d892e4664296811328fd1c5e3448e8e82db05b448283530d66180c529470f8afe527a37fc6a323a11bae1db93d5273a16520b6c9050d4e21546538b0702da2daa270cb51233a4a8224ed1b1093a04b427046e38a1639ba370d31914a51b6e36d8daf0c2e36ca36dc6090c1e36b2100cdb11b6e181c6da40db846a076413880db007a080235ac5850c2e16c2316c1b303620cda312ccad022a25222b2c565026d188e0fc81fb16ed18862ed80888c2315fc9c587d1244d172e2a484cc8b9301e496845c580aa553a2e1c587285d16feaa583a686430c8419182b1088516de2bf82188b2f1d643d281970af515d62508e55099a01541cd83e48a630d0c53f44e38f42527a26cca4909570d0c53844759b06144c6b14471865a3d8221ac503229d0e965af8b1d160e0d7497043258416083c2fe9364849711ec15a83a503960694192862d00fe092c8c744318686278a209c34313b91016a728b8a87db2e341a18c7887d330841a18b328783125433c91be864b0ad419243a58a8e4a4a1cfc5bb24a90c460bf8185038a14e2003c46d000d0c261848311141509a6042826910ed0e5e1d383fc86df2cb41b6cb2506270edc593431193f60c241d88a00861327e44fd430788c215149d2845885ff1824a544105820a12aa164c5fd1f3d0b1e02680a684df09bc2a482c70a3e352a163c26f0906147c28e8d2085730e9c200426f84de15246a3851d0906346a137c26f05920b1c21682b88593150c13782c909f2147468685130a623402164c483058f15241a88b488573150c1a88b7084df262415c898b0a92257c2a1897b085a0b1c4a9850f04de25ca163c5490906257a15cc54912be146c241895285572e645d642a3a9b6517469b426f8a0614c212cc25904de3eb411b90aa84df08ec11a8faa84b3428c7d48239213d095e2fe87f6843f1ebc3a690990b2d08661db859483db0f6c93041eba54a400a0f4c603051506f6a568da08377196c3348320826b1394099c477015d04c625186751ce6134c27c812f875650c2088c4a128f9041e2898e5481cb18042d540bb87ca01440d440b784de068a05ac4ff27a902ce9fb80b1875622c2057c1cb0add01b630188128027199c32c831e8023114ca24400f8202472a006c0e7174d001e1cc8efc8007000c17d8011000e3f72001ce65001a03c40088fdd000601b47ea800d015e3f940078fdf173a3f6c0f08106801f02bc7f280111fba003c0368fd51cca3e6c00680d5016202d40f480131fae1f8401880371fb609e410440af801a00447ee800f00da3f547328f9b000602ec05b80d5054217247f780630dba2ecc8f240139e5209648ec8547107900467f1806d1faa39947cd800d01aa00447ed803700060a747f282911fc20e2c00780b1016a004c17d87e11fae3ca48b691d880270cc4351815e8023000c14e8fe505223f841c582971fbe0a7c0088fee801f000c7328f9b001e3f74148829f053a0a5c11b8fe11fde3f947ef8fdb1fc60e2c008c63904f20b7a007c003017639947cd800f1fca0a4c7f0830701c9000e001806d1cca11a47f784651fd20e8c93b841902bd000e00880031fba003e6f08007801a030c3ff4003801e01b47ea800d01aa39947cd80131fc202bc1c180030dc61b9439086cf1fb20b1c0d7835307d5000e007800d01aa39947cd80630166000c00340af801e00440578007016701b466b8fd4800f004c7f0800f00da3f5400680d5018a39947cd805b0ee24a2c8f98c0b0dba4b1400384d700d608842038610815f01b47ea800d01aa39947cd807900ee02cc7ef8fd7248e20fa009c00f002201b47ea800d01aa39947cd8fd9035e20fc7f182fb0716004c03c807717e9004e0368fd5001a3f640d780d5018a39947cd805b0ee247cc36e800500721f9c76c8fe71fd6135c6f1400f802201b47ea800d01aa03147328f9b00b608e411b8fe11fb63f8c1c58fd9035e003c3b886dd2142004c7f380051db2135c1cd891a801f01b47ea8fd9035e01e403b8cdb001d004e00680d5018a39947cd90a100ca3f9c20785a700ae3fac3f885131bc500460368fd5001a03540628e651f36016c7f281bb00223f840578fdd05fe2eec0098fda815f) (q (ReplayFast.packedGroup 6 0x136c64e878310121aec1ae8c348233126ca228ff881571dd4289851d07fa1c1423b87370802147c27c80ab1a1a33dc68586790232341c2e68d03229e27fc0fe8b2a82331cdc68493511a0d02ae289851f0a3a1c14a29840107fa032c23b87370efe1dd43e484f90fce46cc289851d0e0a0ff423b873709f2147ca2980cb0efe1dd420087c90fc21f9c3e18463019e03140688669015649840f683ab005e1e941308edd01e604246eb83370d320a843f987690822122c08c9091213a418c03c85ed08b60d9462c411980b601dc9a7924502f2046419e904e82331d1c8c340ab8a261cdc3e1877f09f219a425a82610fee3b743ff87e9223202ac4058119036e0cda055c0ab013a461c241818b12a91fa639b87f709f2144c76e87ff0cd212d41c0880d0232202c05594230fd120360db81ad217902ae502943901551fde82787f720b5202e81287f720291ffe848909d0fef17b42418d348fd346ac3f59147090634a45e7943f19251f9e39b86690fce1fa40f694f08fd3366c06880cb22321e941308c5d17d60d9489785ed22191f9e0658669090634e40f691190f4a31745f5836522651f8638283fd08ee1cdc3f084891b3d1f8638283fd08ee1cdc33487e1231249841d584891b3235c4aa48d8e8fc31cdc15147c99aea368c3e484891b411f2627c86691b3a09bc26983ab2a9217346c847758a2614741fe80cb0e0a11dc39b80c50eea16543e484831a751f262ca8557090634a23e1c6790cea35d23dac59f1b451e9606780d1019644641c0477f823a049401747758e6e147c28984f90cd246243ba926103da0eac88c926d0efe35d45ee8d731ada1a04a18477f8aae3644aa48da28eeb152426481250246116491984568d6b19f435a475d89fa4ff2137c54b04dd1d5e33f94088eab10f48fa43eb835e0faa215c46908551b5e01486d68ca3112454843d58a3a0f5226ec65109b91d2e131877e8067035c01946b785ae1ada3a3c18b23191cf62878e5a8c2b1a5c30a455f8bfa157a39bc5431c5507060e091fe8e3717f4501471588d252e236bc01d0dad1b8609194fa8c5b1a9c70a46158cea3f3a309c5472a190f46178943c812b02541e8459599ee155c686445d8e0a11720f9c20b03e514ee105820f03c6430208cd1450e2a0462296c053234d06d60da936088a701441ce845307c9138632d929a89bb1964333865f0571127621188b085630ac4119448f876e1424a454425a6de1a7a0b6c16d26210d562fe8cca84871d5c18041d58afe05f610d85b282db05f45af816d0a0610945c3416d82fa2d7c5c48557084a2e1c0b6833703aa2bbc1b48365170a46cc33f86990fea1e54309861504860e0c4338869091215ec2478b310ee21b84131874706aa065c28e921d16a107560b68b85171210945c3817d16be155c8d9867f0d321fd43ca86130c2a0cdc1c1886710d20bec2bd848f0c5a1dc4380871b272e07541b5442582fa2d7c5c4867f0aae05b45c284891662175c39b424382fa2d7c33c850316d612745a186990fda1fd43ac8795227a4cb491b84270dc2063c3018813120907561a381d482fb13840be850909b905f60b68b8510862e1c0be86a71712090c5b585551f26122437b8425166105f63a586e110862e1c1218371120a05b45c28595171246ac3f692ef0eb214b45b584a9026e486c21e854d0a76158c43586030146425c0be828b040e539a296c54d0aaa1224598852d0e791d2e4df8843170e05b45c28b7d06e224142ca854d1712183ca3b8a530c061acc33785e08dff1a1488d4595968612760b68487170905b63708e1b02da4a821cfc32f23a105b60b68b5f073e2dac24e85571711127637085fd23ee2e1c1648b51031205b45af8383022d0e7e1ab816d16be127437085250aa6508c8e88605252616545c385d30dfe0cac4df839f16fa441410d8aee8b2b475c5c4416d8b2a2cc40b684e08b2b177c5c385950a1213822cac6e105ae176c5ba92a10bbe2e1c2fe85d516fa46e42bf87ed0f5e3af42ca81f507560a2c0518b4328322d44381c54b0f9905b626e870302da2dd4809937e82db1c0c0b687ed237217345be416d8d2e120c5a1875925de1c0c203874b16a2404c5ba8b890cde0224482816d0a8a2dac97d819323311d2e37086710a921ec40b647038a1a13764218b8686e306249504117892a19e4284869d22121fb43f592ef0f1e41dc8c084dd224a01040d7811701ce1c0c1b8471780de184604b80f0848715445c48675048512762818501170e177c59843a58bf63e7a121c24309ae159c1d28b85093a2cc43088b870a0648843f5878f0e8e147438b47478a0648843f5878f090e2d0c74b8717a22e2d42308c49d16620e945c28b890a42184458e87170e6f17745be89bf0e6e2dd2308c49d16620e945c2824309ae159c3a3880310124bbc3ca84870c222d0a3a3cb8929124baa308c3830c222d4427d8eb92112044c4828673151518463a18942893b0e942448b84874b090c26b85671712219c4348633074a2cc42808611120a1d1c3c187950af6073c0e88b070e962e1c3f791b309320d94413927109391d2e26b85d315d91d1e35387b50fea4d245c385d90ba62dd45be89bf0afe4acc8168a53168617f42a2862e8c230e9459886a71712151c30885d90ba62dd45be89bf0e8e1ed495994b114a51d1e280878327fa) (ReplayFast.packedGroup 6 0x24125a1cb3516860d0c59b8b3315c20d9495a8b51a67205b25a1c797183630546108b9315f230943408351239e24843f68a850f8a280c7358c130756370c2138c1f0c12534a4fdc60913f52cc60f8825e9317262c57c4b2d95c20d0c5c947638f5a1d8ca544b1d89365402583d13f099d112e583844b08924062583d11f089a406a05dc54b099e135425280ba946f0d0c51b4aefa2320c8a4ffc9ff13a92ba6142828915b703b41714abdaa960e5a548c669072d2a2e0e181a292230d444884a7f86a2252a46ec8dd06a20d4c52248dd91ee0d3c46e4a6b8f76527a49bca5d126e0d445874a5d86920d3447b494d965e0d444a64a59848a0adc1eb4a5383fa275251ec645043128de1a78a6c9417180c3174a058fe63e1c1c94a03a83238ea500c1fd23691e5e3cb878493ff0d0c4d84797868a0d0c522478594da0d3c57c459792420d4457c41938aa6064c8cc8ec90f0a063c3cb41938326165c78a49fd8c06028c14449fb8daa530c31b49f9885a3a0a4fac34302d9279e014943493bb50649bf49cb982a0d0c59349bf86862cb24d1ccf3299a343a4c5c37b13a90f1e1e385ca8f471e8c4024989a1ce3f4411b9104930f42942bb90dc92ef08d46e849639f5e15dc7e5495f843649d24aac5431cc5254e92486dd0399254607c852502e925263008cca927319dc303878c83d3028c0f4493184763eea48dc8e5280a293a386c4a30e1923ae475835114a90ab61568310920b24146098487184124162418489186522fe2a584d4917b142452448bb808e01c20c8c1911ffd0dbe1b78b4d07622cfa0c8c191032a062c7f940dd81ba03a480b426584ca402a45cc5fb0c79001e2238006823319e408c489786ca3032435c77f09a110d633c8434896312c4257802e90d3012410745758ba615d2433cffd087e16aa423c32d0d1a2fb22f9c69b0fda1f143c682650be5211633b8e0e907f42bc47a483d809e083a2f7d3dd069217ba41cc34706862422415cd4f1b0e13ec6b3481d9af6155c6d54231883a39342e0802d0462030c117481399c6348c1da8d3c8b3315fc0fe8598901b15542a98d008be311242f8480ba416458a404c351069e4ab2400c1fb03fa296236dd4e70bc1068636d81a08fff06840d4854711291b6e8b681c08a6b01e4147928a84031b6c10045338a6a49ec29984ce8fef15fc81647e98cfa4bfa2bac5df0bb21a2c250851128aa1c4ca078575078e41223f3c51102211f862508513099a1f2472447698a2e05040b087690052040c1fb8e5e8f930e6c90547c380364dda3d2c1f501c91e0e19881608eeb0a4407494ff047247123b4c14102c2494c02381288eaf2c3449a81151889035e06b89768e8f211c586473785c60a0a376c66706411aee2848c268bdf0d4449c45eb81ea272a278c351130d136e0e1955e891713c437643118cba195433186690c5506f6973834306a224c2084c1091c3d04be188853e8157144c28e80ab05e206f409744118936157426d41bd88021c141fe84770e6e13e420891890b9a122c08c86990fd6451c0de8bc109062f320dec737266606f41b28c17090630a20dec6bb20ca1ae40de860924d9122e0bc82a288231c141fe84770e6e514c208867902f21a643f59147091617ac5cd834315d117ae8a385eb18be2c042ab943f069e4d446028a752846316a2f5d147265e13b61b292e0891749b46ce8be718b211d61b291a28823046497e866908222d6c1a18c48882350c41d59439036f06dc57f834711f906de1a88343124d04be289851d0e0a0ff423b9453015607bc178851f09f20b9c09781b71a3233fc2088bc8836f144c28e870528a60ff423b80ab03de0bc427c851f025e0b9c0db8475090634bc5e984118d0e104223ac4831a8906de289851d0e0a0ff423b80ab03de0bc427c851f025e12240db84ed1b6506dea2983fd08ee0b9c2f5848a825f147c39b89c8823319ec33a8be2815702ac28e85130a3e0ff4065877f023206dc097867909f211d423b80d128a617ba097c4f908ea0ff40658669025e19ec33a8be31a0244640f6950e825f1004a29870509f219a4097855504de340426983ab091236242e694311afd04be0978d010912120c6c484ed1a6104be097874726a233f23a3c5cd284633e454a94b713f904be3348489090604bc2e6942309da34ac54f94b7140d13b633184998ce22002097cd2d231249840978d7a88eb10042d6817919f6361445c88bb0aaa122424c41b7880216b41fe846309f212d427688bf08ea346445e8db50936154c33f84db0f221e0c3c9875910121e9c99692e10eae39dc15081b701ce122483f44ed87fa032c23b848b01a2514c27c85ef0cd219fc2768d21223207b491645ef85ce0984208448b98a20d0c5b141198e0a0ff423b80d10196514c17386690232462493081ed07564464130848b261e17bc65b834916c517be27c85eb882213b65f0868717f5122e27c848b17ee1a743f591470f1e13b424d855309b513b66c28cb30aaa2e6435d448b89f2122c276943117c24e32276ccb11afe15542768336891713e433c84118936154c26d87910eb23ab489e85eb0bde444a08cc4f9023205e427c95110cea15542088c91066e0e1c8c34411890632041a48b2882f319e424d85531c8504660bc81191a8a120c68c417999fe120c69741198aa651d424d867f0232)))) (q (q (ReplayFast.packedGroup 6 0x1e3c3f9876d0fda4bbc24a8b0f23060bf464b85cd1b552c3e6458b0f0b9a0ba48fd8c86962b1a5c63f8089091232a24f6c131017654a45ee84950ba227b424a8b1b05d647ea4f6c5d105d20d0c8fd8c088f3f176c65489ed0ba2528465241318cf602ec098805901ee1a643f687c514b2028c3018ca319621254716413181760164686867b0d321fb497787af20062c5417b834318021a643f692ef140641dc64840bb8cf602ec89d81310f3d20d62518c0f230904c6a2d83ab0e861ebc3ac902f106902ee33d86990fda1d6409181311ce622fc1d59431017620d6a468bf3192a32c441a8cba8263147405dc54b0ce21a5c05d80891b5a0f642ff9505287102ee09181310176368c339919a81771a5c05d41318cf61a643f687590a96048c0988da309063252098cc81190a31f4647855702623fe46414daf9f4203da6d6cc8b090636ae2448c9a9917322c63e4da38cf61a643f687af0a9616049fb94d7075650e424980f723fa3e845884d9f8756044c45f49f9876e27e2175c2e905d536769d380889b370d24461417d8b0a05f2093d2d724fd047e093811f1c5d33fe11c8cfe86c722c41b1806c9b2f50fc5bd4d8f95fa280c57d49eb869a18a24f4c35127b11c0e81783ab0b0219ec4f4870313d60dec588848f162527ae4f68a0313d527a62c089e906f6536458849e993d6535c4f44a43a7e627c40fd8a42962b2c5458880b5162536164d793e1293d360e6308a031861290652093a1171935ce5e48b1a85d70bac57b4d71a9ae17ba6b1d36d16310bf624a867b05f929668a78581286225f60fa83ab0bed24e604b80d285fb16148fd85b305fa137a422c84514b224e21b8c37112f9202e2c3880a9abf14244ee44118cfe10420bcc50302f11d560e192248daf15143aa46c580561b5a18bc6ab0d89042618b81089aa71aa4385c28b0e160a22022c6ab008a011c0d440db8522036a6a3c05b23e509a615b8268801b06cc0064d45853a3a22111c23704451ff61478e168533129c3fe41df8532077a549ca932a410cde34b83368bef27f42fb8dc29a7b27ec9894d399e3205b2549c50d15252586284850312c134c632d8a909a5b1c1422b4d299c8a115a691d1cf13f61fca690c09924c534665a983431881264e4c99468895712ac524834515f912ae1a784aa9a1f343c9e18b1e9a1f0d048764d0d959e301c1a18b1894bf072c3eb4a41a5b205b2479c16514be387a46aca4111e62352685c509136932fe5a784ff16b923ce1a288f291c30d4447048d786a232fc46b4d09a94e12f25efc6790cf62f7a681d39906a24f7a52fc16701fe059249fca5f27f624fa680c50f1cb133fe148923a8e3f1474267851d0e3e1dfa67ec509169933ee9de8b1a97930d0c1a48c08977714245e444e98bfa2eec35b435989d20d62668d00519a2400483e4cf98a12531a581c34f068a2c0a67bc5091abd33ce2848b4e918333cc460834f118533ce1a8835313192dbe1a98a8095cb2dbc5724ce399c60d141a18a3e99c7296c1a78adc97b714245ed4cdb94ee335e5818345149d0b2e06180c1018a0e048c840f781ee1d2c1658a4294830d4c1a38a4099a714747494c9f876e327a65fc34f281532de5dd82849967307c6124bb1976239ca653c60319a5305660a8ca095e32bc41a18ba2994329541a28b08993b144c2508549078e317e3bf810698bb299c1a28ba298734c9c5b648eb91d630e41a9890694ef0d0c1a78a76933f267c1a789ba98b305641c84beb9e962faa624c04f00a606a25e0c4ad17812fd61e58bf498730d3c4754c2594a20d145824c1f869e0d0c53c4c15869e4c02605d3ed0aa24c3234ec69d0fda4bbc3a6938f05f130160668bf781820b82218c43113812fae5f5822e971314245c44bf58b0e0f7c5c94bf387a6516a5f6cb1506822bfa5f5c2a505092f9e1948375027a0c725f0c50318712f767df8b149793140c6a94bc18d2641325ddd3e5050d2ece7a1838e8223144c088480b8b12202a567c34106922c0a221cacf068a31ba0ddc1bb0885159625485649763128c2a1812f020214fa4c8cbb106860d3c4c84bb1935a0d144c64bad868627125d4c99d13712e9e1a18b7a973f0304a4b4b9d8ce219ac35584ce973719c435384a30cd52e4e338913f17711c5e0698e270e2d2e262818a14970f4c2c0b649f7938a0d244fb4b858a92129489f877f07b613525bec56f038a14fa41ec285107a0a1a55fc03b157d2dd684084ce96d70d1463541178aae045a5afcb7b165b0d0c6334a8385e6403252fc34d06a22c624c5c37501a51fbe03688b100ae55923c2d48719b9190e08993ea8b2f2cd419bc0bb26ae0d1c2cb80bba4e6190c19b878509f2048c71080bb0cc212623c2d33523561fac8a387850fde0d94832903f05921e5a3f7d3351836307c2c0867513151e165c9878505920d1452f4785a3561fac8a38bc31f4a0d14302942314bd0cde541864324e62cb499a833706ca475c30283450686508c52243378c8649cc596933523561fac8a38c1b182a2d7c1ab83370fde41942a88c171832151c74f817b1be61f5c4ee8c1307ae1e125afce1b0f092d462a38e9e9687028c2a681a48c872cd49e58b2d16861e5c3218343166e2ccc5a884f90246294a5a8c36516a1190e3cb8c1b0c862be2529c0bb014653ea321cb5f0226294c3214b5f8ce6) (q (ReplayFast.packedGroup 6 0x7a41eb88b100da078c8f08ef72781016602c90e08033006426f8adf06862e4226fc34909870d0456e44b78a4643ea1d6c6d105150bae28e83d30b561994268416b8c8a130200cc019170d04c651e91d4822313fc50140b3a45e0f64aa08059840e54aa00cc0f700b2044433d80190d361fac8a383ac80b3006402c80b302220d241a08b09108a2c142e8848924e5044609888db16960442098c0590032044434b8d9d215d049e040807d0511044607b80b380b20064857867b0166343200cc0f7024e01642a682eb00321a9caa340198986006402c816b05d612dc34b81110c0604c42e88c8d06621f52261c67b0032016417584b70d3613e42618672896f0444a9442eb80b205ac175867b1ac64504301869b1a7a1fca177c5130942172a175c01900b219ec17582ee893f16049fb897d200504c633d869b0fd6180c0988845277e32f2175c67b0d361fb43e282eb1a1a16049fb8a59096e3ab2177d19d05de328a0b5c0f702d61a5c310812682d7137c00c8059093e19ec0b58d63127614248a789e915ed137e00c8059093e144c2a484a1099a0eac504867b1ac624dc2869430893f19ec8ce849f0bf61a6c3f684df19764efc65144df8f5e02c4817449f8aca216c2b18e2703d207d433d869b0fda1ebc8018d0c8773161430b949e875b0d2498e948526250d362e88b36826332a458f8cc111fa333202cc05909be236a02cc4df04c604c400c867b0bde01641a6834906821a6c28685090fe6297449d876d075a24042e88d030bb6230ca50931c875b19ec34d87ed0f8a1ebc40785930b024fdc801893d07720eb447f405989be17bc09880190cf614342848937127612841ea80591ac61cf41e985d11032044c08e8d030d361fb43a687c50e0610b49f6931280b3137c0988509127613e433d869b0fda05ac9fb83ab1d2601620b5c34325e501662f783ad0f5e400c021826313d21f143ac88f5109a2c5c2168059093e05ac8a544df826200648ce879f09bd1ece2848b388f3f14241a0834915f9137e0988019233a19ec26f869b233a1a5c64685090fe61db48ce879e89bf19ec3d9850905df5084589413181ee0bbc09884df069217bc243931d0bb622aa26fc2ef04c604c426f8018927b144c33d8e9307560d249fb92f089bf450c3f687c50f5e19ec1a68349068217bc49f8945101e160426f9431229e145c1d58043075a3a4c47fc8ff085a52bc02c48fd8b0a125c9ff42ef85de04c48a187f30eda0d2447e893d168a51bc2e88c0e927b23f40988b1511fa04c41a482ef22861fac8a385d1090e290247ecb4b05df04c400c88fd06820d241778afa91fb0d041a4919d15f90bbe33d8a03159d04c607b82ef0bde04c4455c483126d05f63008f9e82630bbc33d86990fe61db40be85d10bb604c240cc5430f390bbe33d86990fda4bbc3f5817d00320bbc17587390f4a125c99386cb0b0a35cc2e8927307622c441a18bfe8f4b4ec458b47398c02465a261c7f30eda1fb4977874d0cde044c08d8121098612fc8cc83ab0926191438186a70a8e3e2c71780e503ea081417a92792756361458d4703962e22ac9d58e2f0f490bbe8ce952882fb03dc00c867b02fa0bbc6b184df9276280c2f742ef9a1a19ec34c87ed0f5e1c0a0bec2630032467433d85ef0d3224fc3f694310f5e0eac4a28cd30cf650c41d6914f00861a643f687c50b021fac0be8351068e213458b842d00b2127c17786ca82fb19eca1883ad229e010c34c87ed0f8a160440c88f5127a0d0c8fe842d093e016670894d31bfe0a6c39c401992aa05f400c8059075e1434a368bf3161d05f600c805902fa137c4aa867b0d361fcc3b6931d069a122447b85d11206528446144df89be23f400c80f70bfe1a5c19893a70a461f563ea8c018b4e22c23eac0a304c606240f488b1043a1f5226fc17d18fe1a5c47e85230cf61a6c3f5878f0fda4bbc4aa8c01181241dc089833102c204ac26f4c7f82fa006402c83490ba20d04584867b0d361fcc3b68487181f2d04a5089b298132cec2438b6098032ce45c2c48716a505f65c280190cf6016434d87f30eda25542e6834d02f92e1600c8b4b8d2e18824f6c6d11b7e0a2a47ec9550032016447e8b4b170a0d3446d931d13da122428e88f6970b2d2c1ec85491b5d2d2e5a5931d090e17ba5a5cbf3162b0d0448248fd92aa006402c869705fa23f20bec90302fa230a47ec34d0cf61a6c3f5914711fa50fc48542fd97e6022200cc05905fa00641a483af8a12140c5a5401985fa01641d7895525e219ec34d87ed0f8a1604a18914f1c22010c33d869b0fda4bbc3f5834d1276203c00c88fc875f2c546864019892a0ebc83b80190d952c5617e867b00b21a6c3f68349229e07d4a1883ab0f8a16041a080f70bee363a4aac34900b122fea2d932485fb016417e90af09f219ec34d87eb228e048c45f83ab27ee255217ec059215e19ec34d87eb228e0bf44aac3491b2e2d6a17ec1230cf650c41d5834905fa50e44aa849316b248f2587c34d0a0623f217ec34106922bfa098c2fd06a204c458f49eda06a55045c2947c80b301640934945926e35c449f42fd918e2514a508940826326bca508b1a81770d9499c405993da04c405d8697162a01642ff808905fa028c71684951902122465a42fda8ce12249fc4059817601644f68131162a2f7433d86990fd6) (ReplayFast.packedGroup 6 0x10b415140bb929e0d0c0b689c5198602ea4a7c9d7090a27523c2c445192243945d6471b94fe253a2bec991097b19ec0c7871b097a0064570878512ba180482f88af0d361fac8d0857c92bb2fcc1a785030a1a467454a478595c2063c00c84bd12b21c6c33d86990fd646844ae860120be22bc2becbcf129112f64ac871b097a0d0c54244bd92ca256438d84bd01ca161c2be8343172d15f633d86990fda1c6c1748965097a03942be8ead0b0e2b845e68497090e34d464a8d32897b2f3457089650cf62564300818f0032417c6dd84bd183e17443c2848919b91e162428784983f1a5c2f386271732107c3c68fd3047643a225ec3ab0d321fb43e292ef0c0212f49938645090e34d469d8f0527c63fd25e6c9650e362b844ac867b0d321fb41748bcd075603942be8587183e3ab25e6c67b0d321fb49778bcd1871307e33d86990fe61db463f84971ad2307c6924c7f9b4236641dc8d94987331fc69b4bcd8cf61a643f692ef179a1fcc3b68c1f264e36641dc8d95184b17441514c1f8cf61a643f9876d1ac20ee46ae85d1290d2f3e32f801701ca0d5c6dd94730d7a4b0476686c0979b36849938d68950b2a142e88509172d2d2e300858b1c5e02748344ae195c22592571c34317c12b8639c818e94ff0d3c53f4a75868629d253fc4870491259638d834f0e36259400c834315ca333c53d496592b24c0438d495d869e09241a78487260125665a5818e92230d3c98b48fb8cf61a643f9876d12222b9238dc16d0e3623ec38d816d090e19ec34d87f30eda25642e894dc91f72d1464a88fb28dd256e61c8b5292b32e341dc8b7e929f121c498ca47068a2bea489ca4d068a2c0238dc18f0d2e0bf400c8fc90e36173446ac16d25be1fcc5728c250eda0ee2340c1570d0123267e4871a831f4b2c0c788c91f92244c38d88d4922723242ed834306a22484241892292230ee460f48dd92ca2d4a464c1bd11ba23241a8825891bb232424389129193237433d869b06a21fcc3b684871192256ca5089590ba212244a5490d868624b246ec8dd090e23e246ec16d11be32541a388dd28dd23ee2e88b4091bf121c4d948dd8ba22c12467c35106862432460c1bd06a20d0c24389229043230c3aac347135909662438ae2831f063c1e982590c02039433285890b160f5465487548f970d44467425984b2235ca058a3e84b3063c2e885db118223ec12c47558a3a21aa12cc16d11d63254612418f91ba4b2c46f818f04b2173416b875507260d5c3e5867b0d361fac8d09473043614344a64755a596237412c86b72576157c36888df05ae0b240c789310a260e4c4108755179e05e45e6482186ae1a7c3f591a10b9a51cc10d882106a22562410c69f0fd646841ab947304361734241894c8f971434488425984b2063c3e5848914fd1f2e1a8895c8eab120c4884259831e120c1a88487129d063e0c78ae309062b820c7d2cb11ba19ec34d87ed0f8a063c68882590b9a1adc1648d03048a33c40b6842d0f950966a378d12831f237c96588dd29be157c35b82d705921b4495d8931218e144c0ac82591c361d540c78b3d02f22cea0c7c18f090623da0c7c18f032e208481548df91be347c69ec3431189347e1a888df9362120c4d948dd9a3e23742418ce711bd347e1a788d491f723ac1a78351090e237a404c80911a9238647088fa9a2714345994d118a1a2c92681c50d165d33c62868b2a99cf0d4c1a88a469973120c4ae40d7a676035a043c29f010d2ba620f852284533d2c1148ae8996b2eac16380c304c129a664a8a6896df3d2c86348ef91de2dbc49a48ef868a0d1c4774cb18a122ab239bc08100fa02fc0648736995302045d54ca58a2639623b1c763200516460f3859089f7310c27d8c50987b121c6174bd7890e30c25cbcc3d187e310464a8b9693b3276424789d6972b121c5ca4bd197de2f5c6af8bd09947360c61f4c95a106500ca504c9193c6323e24389d69917125427d941494d716048778a6a990f4f5c6ac49719712289427d8a1c92cf259c27d8970857f0afc3c64c85819e05fa605cc0b28352c5e33f867d1aed268e58b89a2990300bc08280ff09ed31fe9938d248b6315fc2d8476b89121daa5f0c50917c1303ea0d861721de200a604c4fd12cd2fde1d3916f29352ece0d480a9018247625cccbb326f6356a340cfb103510aae1558cb884871a0435c824310090aae15583651732300a5d9cd6926b235925d5d54505092c5e58b8bb31ab10d76aae8bab06ba0d845cb4bb387620ed469f4b1787660ed46934a41891229023dac5531b21167e2cf87b50aa6362a589c65d0cd21bc2587d4710d352b3e3158282927b1aac35386a9002e504449e438181820e0254dc1ad035e10bc51a857094bb039c6a24a5980560f9a520cd1d090e339a51ed449002e48fc56993e493532a6c5d948fd854e0b822e5c5cb206a44fa422c8fd108925f64d3899b28a226a2498c9311f863edc11c90d4926343cc49890ca92ab01541f342cd8522038411c8063859a4ba4031494591e60e4249ec4610ac116f62de8396901b11346744595901a165247ed28f11f924ee23b935c91ff18243038d8091fb344c68f48f589063522455c6072529213606892b0908b344468d480f872a1f561c887d7054e2fda3cfc5090a1a33c2381c7af0f8a40bca4794d28bdf3b442c68bb889bf))) (q (ReplayFast.packedGroup 6 0x2652222c809069e473c3f687af068607f42ce83b3077629b2211c313013a473c3f687af04d6108c24784451365123e404848f09060eec4d8448fa39e1fb43d78445a07605b2211ca470906291440483bb8a3a1b12189d1cf0fda09ac189834f07760d3c8e787ed0f5e0d0c0fe859d14e20edc53743138cea0c4c21189b3091e26d2211d1cf0fda0d143d7887115fa0edc498433796820edc5a743138cea291c2478a4884d7004c8d68013160502764c8809d15c909361a78345161902760098cdb0cea02741a7941702d902761358013013a20242a5919d02461b847d881a31d52057c28e8483066d07560fe8a54813b004c04e94bf239e267c3f683bb069e26cc6af89b4813b004c04e943303aa52f46af94ce83ab2aa46af8ab2813b004c04e83830d2e473c3f6842303aa0624126834f03f60c4c2228b390baa539c08b8b3a888b0d3c33a91cf0fda07ec189848f0baa2e12126c67509b2123c13541d5a39e1fb43d78675049a23840ea848f19cd108e5818aa1090e2b0c24185d5152d0eee3d78997131a2664098c3b702610e3e34d834f259d0c4e3d7834f0b3a0c4c9f48b388627532c1894353876e1672126d1cf0fda1ebc48d834f10e20d4c47083b711f1075631492810b3902764c88013013a50cc40094010885027604e80130d2e07541dd838f239e1fcc3b687ed0e9a093446b834f03fa0d449d5951b11cd09363d7824d14a228fc1dc88e88777004c34b891b071f467409186e103463ec4754815f0a3a17920ead1cf0fda1ebca38854b123607541a7824da566501a0eac1d503fa0d44a0088e683ab473c3f9876d14a2075451f409da8e2004c1268f0f013a0c8619082eb85d61424685834f13310c862ce8ebd19e633dc8e787ed069e087c25d8aae85d707ec0fe88bc849b264467188d5069e23ec98b41c1856a0e4a05dc4f50c79027667e834f1961004e05d8013013a0e3c2c380e50c0217441759307079619bc12688af0b5a07044f68949002e1af4369921f002a0eea175c09d0b0e0e3c07286010ba251ec385805110f1093635388a309462ee2114c04b02bd02760e0838f0c020bac00980bb0642027420a82ea813b039439b82290cbe551c072858b0cb2199c3328601013a38bc09c824d064e067439382888643176c175414382860c8204ec09d02424e0a114c22917d50e3e00980f685d7070434b86210bcd0a8e0268cb484b31284289886a8383004c965418f8c4a2c8a064c0d12391004e0e085d1038203245f98012823f199408f93ea819302ec00981c105460bac30084ef06ae063c15b873901920e3c1d584bd0c2a1a643f687f30fd64bbc36a914704b10e3e30083290b56499c32c858b150641a403e8b4a84b318541c79327230234246ba8e991add0326194866f0a2e1a4c0a0825901920f120c7c0bb09de0bac30082a3065207040c78285048a0ab49a391bd0846107c30a8445218e2e22222c69915761fb497687c5088a51ac21844bd9a9e2eec5f0834302da0cec65f438f973218dc68c42eb8e360a8e2ed81c0802707042e881c1097a02ec00983750a3a0a8c175860110110bae28e91dd07a619bc17585ab024a047433386590b162fda0c7c601098a0a12064c6650cbe1bb2009c1c101920f4c2e880bb06520e3c404860100260392064c1c10ba202ec064857d031e0ca480e91c724d50f1621185aa819307042e880bb0382176c2be82b71012180406486150d321fcc36a92a1037a121c31b8f051a810326194901d0282471c7278bbf045e0bcc2d580c9078915f69ed80ba897b15f415b80bb03821da42ed84bd0c2a06f43c692a1173213fc47f4769901207042e8857d05ae0adc3b486750cee26145c147698d321fcc95081bd0daa333c31b860711560d1c63744efa19e02ea262c0e50b161c9a25ec3290ed107060e084f901761a5c2be84ef01121e7c30082d523e2554c25e83df0796131403e827b29e600a44ae479f838213e42778697011202ec36286970f3e421c6678cf48d8b0ca409186e11f62059a151c8c927a62ec20e0c4ef0afa02ec34b80890546256430082d523e2554c36281c092bb2d2c017825f0bcd131630091f105aa554c26285e683830ca409194f903820572362c60123e20f2c1ef866f0d4e1b1445184a316962ee42f3477b802e0e2c35e42a38d2e13bc044857d056e19bc4ac860123e20eaca3d9069010a42dc1519195068653da227d31b02d90a8e8d587ed0ef64bbc1518f05089d256634b84ef011215f415b8c1515ca3c14488c91102d913be2be80bb09de161c40482d501ca377caa98959098b180414480810b0e0394348866f260e0f2c88c9069268e2e6c4579201098a07c24acc8090c0213bc2c380e50afa0b546ef8289059e51ec130471183223d447ce946319a113be2be869710120b5c2f34013a4ce004a1ddc6c10c1a1b4c305861900f62a6c232942a84bf0bc41dd41ef8d224814388825f04ba2cc40f780d129d213bc548494f8fc2150c464c4a10a261a4c0a0934c8e371c6c60a478589121e5a2bed2410175131626286b2897b13e467582598652494a0c7c961068e2f8205dc0bb12b22bc412c8343172902ee0c78697097a15f417e80ba889f05b42278343186102ee05d84308afb00642be84bd119202ee31980bb0ba21e12464c8c90861113e3198d1685471e7c61c844f1a2e) (q (ReplayFast.packedGroup 6 0x13461da8b3887cb25e41f284d08a63125427e884a89df20e458583511265127624e8a57068a2c2a24ec34f0a6111be9638b548877164c40983b70dd9108e52088f51a390fae0f88baa87cf062c99643d78b26290a143d37902d90206040807d050d0f1e3688071009611820b0c14124a622ec0b0438f8da2118219ed0731e8618f2190c0cd019e18c2175c09300310b6602583e685970f9c4aa94b4813f153404f933685332f2467d421598d20d1456441f7878e53ca0e5c54d24c6069408d889481fb47bc1c84093888a085404989c701fa024c8ce844481fb072c0498215088a03f42fd84991f3e455c00b81230dc2004493040fd842a03f40e5891115ca17cc98286091409072e22282150a9a024c09181a315160464253829909a613e41d59431122105ee0fd899081fb473c34f869b0cf621e205dc3030a59024e2228215012602ec34b859301fa1b6c164417788ee558207ec0a304c606242f4849d080e04dc37a80fd205104de20f88b081fb37b43df8e228177028c2a681a505ae386c6f983d6812702ec4888c1501fa0d5c0498ae481fb02ec60a89110d2e03f409b87ed239e0e3c16c41378f5e0bac80140fd8b021a7c9158a050c12503205dc445017608542fd915701fa072c09b8593060a05da07ec445042a17ec05d80cd04ba0c1407e84450b2605de2fd842281fb11141c881ab0706062429290b70aca184c0bd82c90296055462c8eab1d023b4c6f68f751e6a0cf40bb871d07d502ee22282150bf607dc2c9881f059603f43eb80ba81fb0c142fd91570d2e46442ea80fd0642108e8bc87f101b10c8621d85632486379c75485230336057a0fbc32128e21a643f687af03ee108c4c841f7a00605b41a781f68847164c53081fd11a90c86a388f0f06410c1609094b485932b8c1d74215813a07d422282c909f20c1410a8423088a45448ce8118884718fc34d87ed043e367c8474215860a0b241a186bb060a02740fa8215084618fc34d87ed02621962211d2f510590c1616484f9013a07d422292cf0d361fb43d7859d07564fd410a82c90846121c3d942c9813a07d410a869f0fda1ebc2ce82c9075611142c988be859302740fa85930d3e1fb4164922b0c7e0d0c3d7900319450c0e016936885930274162c1f50d3e1fb43d78217a00605b210ac4450b26085404e88ab25460b5c1648393112a53e210ac633115e0b5c04e839303ea0d5c27785930cea473c8a492110fda1fac23787af0e9a468480182c502da2f441749473275650048a8859d060a0c0c10b8215008203d42c1861f0f9e49c436387ab116e280c45944ef89de1ce2457c5931157082c04e487997b614342818bcb14122f8a222c4452595214e1a888d2898b1314189444590a61114262486b86a22472429c313088b20248e787f3088a180c95089fb037a111441ac603097917ce8e787ed0f5e0d3c0b685812006328433a86090be520be2ab8968905b4544915867b17b511162228351088a1da40fa83471a7219ec56e4445905a1da40fa8444905b23c433d876903ea34e2400c21b16e50a8e151870a8f3f19e408844c1876e13023b4c09d25951ce65ab8d5f16911bb61d98cec8b970f642e546d58a8620d22c7c02b1781097e2c7825e878f12941e346c58d4e45e400b84772215096e96d825a89d30b5c2744625834a06a408088948be3121c616442388462d12222c4450d361fb43d7844fa0064a82222c67b119d0e061c092cc886b20841ddc3511a7907dea008ac8813b07dc009809d088a0eec59694e303fa0d0c2278435233a314a1ddc09d03ee0eec277cb210686357c62244c586a20d0c49a43bb813a07dc0098b2c813b07dc04e82630706004c8e787ed0f5e11141dd862509de121c26244efa39e1fb43d784310d8a17c427746c5a9da473c3f687af09060d0c2188c2103fa53042ce4659890e3462312c625068630b2312c487267d17c68e787ed0cea04c41a189d926d630fa2bec343185515666f68f4d04763be2222c1f7118207dc222835106862314491848303fa2484a0085d51259111622281f6898b1314277c34303fa13668018c30898b473c3f591470cea283c506882f105a3a64a488ab7239904c63d78130888b004c1c0c34306a224aa0fbc1f7013a004c5bd8b490702357c5ab94f9233a05a45b28e0716e20b242438b8c870307dc189c90b068e2c32124c0c304910b165068d5f143509261c0839283ef092404e8263239e1fb43d787c5058a0eec0b6902f2006010c0fb84b506262d148e686090aaa12248b094d28627473c3f687af205e0eac3e2858129ae0c4ca2d8b3283ef473c3f687af20061fac8a387c50cea11144d98853168a07dc2ac91cd05fe3a64a4881bf0666436a1ddc09d05ae17f41c9835720a90b168e787eb228e1fb43e287af0cea098c0b69003098a0eec4d9885311f22d140fb8347239a0bfca48855905890eee3d7816d205e16041dd44c5a39e1fcc2fe84bd85ae4fbc3b944bb960a0d1c481448fa7de3e92162c55b058a492a222c4870847357c5a943bb8f8a06f4189c6090be1092604e824900262cfc189826b85ae4902124c013167e004c04e824904d60c4e2438b7684d72bac8e787eb228e0b5c35b839306ae37cc908906525c215445b38b5116b5092600992cc813b2b94135809d0626108c1a7824910120d3c22284830776) (ReplayFast.packedGroup 6 0x53fc2248399234a1b7a023c27101ad00fe7cb80ba801b0f3c13d800d087242b4275805d21ee011c7dc94ff00721b7436f80bd255204348468097007e443c07c900e812f10e42b48129201e42b4086908d0316412c13d810300ba43dc0238fb929fe1b743b380970a4a10cc87c83a3092202ac749410d80ba43dc0238fb929fe1b743b3809704f6030408681811f1a11fa094c05d21ee011c7dc94ff0dba1d9c04b90ad04f603040c681db211a43e408681810a4a10ca023c09700ba42b413d80c101d6403c0ba818d032a4234825810d0302011c09481571d2505d602e90f701d6403c04b827b087242b4275803f0dd202f40ba810909b615a48358951211905d60778097001a01bc27e409780ba43dc856800d0312025c0ba80ef01d643c48078f81089a00fc8dd86f30eb610ac87f824b21ea0e341c48c7d0af2106c87d4175812e42340c4805d21ee09ec21c90ad09d600347dc94ff00722b5c36e910f201e02f407cc0ed21e20e242b490f50a4a04240ba80f920d5025e0c4805d21ee09ec21c90ad09d6197433480d501863c2c0dc8fb900b653fc56b92ab201e03b404b809921e2096c88890eb21f2119429a41b98312017487b827b087242b4275800d01aa03bc07590f1201e113401f86ef0de61c843ad842b21fe092c0dc405d80ba20ec87d44fda1e242b487a838d270113ae0d881af21ea042483541db832a076a23fc525086643e221cd0ad09ca0a6e2bc90fa83b7076c825427b84f605c20ccc19915ad09ee1e780c51e163c3427284190b7a2bb2006c00d02e343ec02ec5792159003620380c50536043c41785b909d613940b88ae720d643f407780eb0896404402e90f1201e42b413d86e9001a0a3c23f90ea853743fc14d83cfa1fa15dc856429b88d2101c06a883b295643dc87c840b00f611247dc80ef01d6054485690f1201e41ac13d829500ba06bc9aa427b9c06055c82541db83120634846810124b106e670590f482e33ee420586c921ed05be0518ff681f719bca2540ad93860d44468408789fa476a008c6ab0c02004404385a704fa1182043c011268e1df442a886d0d4e198c32f86570cc2111c30082630b060f3c1e489ed263e183430c805f015a0a2c21c9201007a4e6c3d486f90372021a056d3470c32017c353826304f61b0411a80ad24ee1be2056c6050c6a1c5431e8a2b02de278a008c65f216a1a9c3be860104c6239c14480ad04aa00446df80172402186c369860d02e222541ab887d01f6076c2328f7d0ae217b414d805d0b91239e30086a70d56169c46bd17908ad225654d860a8efb30043be854d0cde028c3008673168604041828e2f13a616aa3bec08300d91c9e3938c6c82d7166c3be816a8e7f3a94832472786862e0233fc67f0c12513a2c1c66f0b561aa433544e98d0a19f45fd418597660612125c9e1049511ae292856686b7160c52b41c7838e4f9a116cc490411071e0e393d12876295a0e3ca3127a22b12003c0210056009c01686a70012234c46b8633045a186402f89cd002e1b4c900837915a62134393889500f61b041c1861b1f7a50b40ee830323be098c00382b5145a2e8437b925f24de11ac7a0400784c6186c37c81c70b4e176439f86cd01120d6c00384e8845b1aa43c3822d056618f246bc8d70b72189a46bc8d70042234c35388e722f24802473c02111a6235c30c86f9053e017c01686c1139a005c369872708da186ca16860b24de07742f691df1536098c2e448d78d4e00b477288d5a2f2005a469c6d100e20314569893c919f4f140b648bf8d4a1a242f148bd83ea027237fc3650dfd22de5948343182d22ce1038205005d22be4b089669083366c46346e1965e0d0c60e44a7852208d491440db83b2036c11a950a87af0f5c4f88b1903f22a2224cccc703a625fa108caad142e2d32106c05700a21c2a0f7c1ef024608442c9849909f21a7c3f687af0dc2129c1d5820c894f152c26984a703451b860f78123042246742c9849909f21a7c3f687af0a3a152c33880cf1516210400b820d075634c426944998baa294a108c5930416027407b420d8b3a40bc0fa816d013a07de1a481fd13e507be1d281ef1c6617ec2a5859320da0bac45781f709321b842ea801700da47b410686bd04220c2c90046e1a872004437048af8ce20f448bc801700da481445741ef8b260bac8bc90c90bf650dc2a5906d227e1984338806d03de22be105825e90f33f1c7e585291f4d1ed63da93c71afd21862ff933c90971c14a6a845690732af41fe427984f2082a417c5b91e3920b68ce91e71bbd207e03c88609027279c0f347d78a4235423dad3c70f691f3e06680c105c51d263a489d08f67034497247ab803a296239cc5670c4e21142ca912a8e3b1b6c2a5812300b11bd63008f4b045e499c0618cb68c3b18740ae46ed8aaa20ba0a1c6932232050c01746db8c02162c10285aa8ccb1994983913e8d8f079c1f546bb87de1dfa2b2c6930ac9036693e94d501b119ee25186a70ce250a4a26461f8092054457746138a9a17fc6f743dd87920f7488c433d83c20cf22f9d14d094d160e558811511d90b0e458806d0756109c6b540f183fa547204dc09b01e10af616182bd14a907562c181d51349160e0fd81ff13810dd65d4899d03f629320ddc68d0cda06ec18e414586ea051418e456585e6411a2b1c3750721))))) (q (q (q (ReplayFast.packedGroup 6 0x1aea0b0c01b0142430c2c584a10359028628986ab0f3a197c98380110d4e12842669449002e02840b0830d07f6442c0c341618d7a47a403840a18d561f8202ac01f07d5006e238801a80a307fc965401b80a2199c00d80a10c024c1c02a82f1233a144c0b085cd0dea253c5f392ca82c3179c1fc9119017e41ec194816080a30284178873d00a21aea050d19d0141015600d82f100a9028600d82f305e2198c34984a10ce2144c1778ca5099a00fc35882a280ab1524301845f1939006e00d82f105e601441cd802e80a3031c45188c880370bc4050805500ae0144106801b0d6214440d481d48143128430180a103da014c385401b8042006c2508b750d62083412c44ad887e4b2a0eac76909dd050e2be8b3c80470754561401d8052008c015877f003a1a4c0a181591902105425682f30f56163c3628ec08287050c25a41ad835a397a25ac5650056007401480230d26320423b883282870bcc0148023005612b400e85170b8a055c33786bd035a050a253c4d500962c1a21bc557086d124695d92af050910fe197843e84ab086432284c083f307f40fc8aa0814f128472c87c909ed02960528255014d11fe2d28e87041505ae0fe83b705f21d3c3a8876502d510e61a18c4a81f310e407c8b5a887307f421c44738d0a1d842d9446fa4ee508a231c61908ab0114469404d809a437411b8fca88830d44486412f888204ba21fc35f0d490b265168392858b0b24281850d116e0b145f9843e858b143445b82c505d613e46bc8bdf16b61a6c1a783510fda2ad44b587590a9638840918743138e124c6b681a328b234aa21cc1f915690b1627c84390652115421f854b058a388222ac123087f140c0db44398a062fb41a18349180510de2a9897a846b08d486b43e787ce48da219c32b0d790d961b29478883715242ba440d8a9a068c93186d126ea1f5c28c8ea8877b194c1de43e380be207a1e7c679206102ce81a80b2845b04345c541d38c9e215435486ab1cfe08b413f8def03861a9c273820f03a61b0a1e0c6a714790efe27f83c0877b198469843b1869227a202cc6db00b10e8e353800720850e3601b8953094d0d9e4df8c1a85830b5c2af86b70da22dba12bc25705810bb634f879726e212aa162c5f3034502ce2a480b28583478c3d787d90f5a451c3078f252716488c1b386368577183ca2b429b9ca6004a13dc4470ed1098645e900284b74b249ce87f684af1c3c75091e28497333c0b641ff8bb218820fdd36302d9076e30b83b90fa24e8205ec727017a00320e9c0112a8d06e62c485aa835b19bc2e1419fa8361f4435a419994c226ac4c781ff139d0636a068a33158e07e45bd418b838e3baa0c0c1d307ad05d66de8dcd29d637b20b7c54d0c0605ba094cbd5090e2fe2086cca1021a2e348e787eb228e040c7d28b6c821b2e348e787ed25de04a40868b5302060a1c2e88b330a16256c1d88b45025b1df40de4103961204345a9810306820d1c0de8b8d022e2d84096855127a6486a096c10d16a6142434f87eb228e05b40818b4502524864241812d16fd05c62a285ff0d4e399a094c10d16a614245bb8d5f0d3e2d143f687c5025205c41d5816d0b0230542fb81bc82e304345a98509084a2dda094c10d16a614241628b76821b06f45c6810d16ee04a40818b4528a2120c143812d8ba20fa2086c10d025346745b0410d82062d1408683ab0766516c1f4410d8cf204169fb816c820706f45c691cf0fda1f143d7867502da040c5bb9003093e0752081c77d1829040610d800c81ff1054a6a40f9936e07ec52540f3872a23f41c840d78cee13a205ec44b1422086c5e9400da15a15dc14d90fd0832139423b83fd0042003205dcb7d0acd0036026800d00e205740e4856e812f22fc2f4405d875e11ba026c05d21f601342b990fc809b013483581c908ee13cc2b7404d812e3ee420e804c812f04ac02e806102c9017620c804da15a02ec02e80f9029a41ac0d780d70a3200340ab8fb9017a43dc01c805b09f2044c786809729fe22dc36e86df048e1cbc07f804d28860b1c24892e3088e03cc846812d00ee1a1c08090f908aa282a080c7670732194421983bf077a1afc2c0849723320bb432540ffa1ee066480740f98176055c7dc80d7017a43dc0c480f915ae403a07cc09703120034786819b033e423407c8077035a0fa40ab80e7001a3ee402d803929fe443c36e838309021dc414682bb05c643c207cc2570c5d035e05d805d0a4642b4272857721f902ee05e90f721f602ec7dc840d01ae017407c8ceb001a05842cb40d7a1f6017407c92b506920d3c06b8c8d23a22a4a06bc05d017a03e405d90f721f63ee42068ceb1e163c341a7835115261efc36d8601201e47c403e804d020a179c34780d707f214b207cc0bd21ee00341e78f731176159c2928fb929fe1b743b3843321f211cca8f856e81af040c02e8f0b1e1a040205ec05500ba3c2c78687e507360f8c22380d7211a02f421f8029020603fc83580f90203161c54794fd0d1233ac25b40f987362b9c20083ff24161fec87c84d701a2118c87e81b50a521c24160843704c23dda06bc05d00aa1f941cd83e30bfe01fc0808e2f10ce02f602e80550fca0e6c1f185ff1e163c348aa40bb801a22ea02ec1710a3a144c02e40978816055c7dc405d899243dc25a81570e0a3ee487c840b0072) (q (ReplayFast.packedGroup 6 0x20bc31e43af853601421d2c077161d0e3e579821b13850a6e16b924105350d364358af486431b442af42af855e4d9c318429b8c020b5c31e85cd064213d470d422788722d72074c0e908ce0e920dbc57f00ee1fcc3b6922682cf0d240b341978f5e0d3c176859d10e227fc0c689b50dc626ca0b3ca4f1492292c3cf8a4681674944113400981660d0c2e880b302ce065c00480770fea1df41a78a37095629cc3ae8ae4832f00242e880b300ee1fd41a181971826309c614875d186d065e05980770fda0d0c00485d125de121c2e68c41189e460c1f441678012174405980770fda4bbc3fa8343124a4f2c0db90770eba1d5a004c167101202cc1a181970ba200242a485cd1209065e03b87ed0eb240d4445889b111e220c7fc855d114d00262c3829b040a059c0fa80b30d2201dc3f6874d0cca0d3433186a7001201dc1a182c50fe61ccc0cb823f042601dc1a187eb06a2249c49491c31269065e1a888c482cf1a5c2e8816701121df42c3829b01660d0c0cb83878b4e1c721a6c5870cde1a445fa81170cd5065e4408883090a227a0b3c0b30b9a01dc2c3829b06861a443f591470cf60d3c12b8a7314f629f433f8ae4822f19a41738f5509a503ce19480f6816717440cb946f0b0e03cc03b87eb228e40d42a485ff07b20e3c3c293072a821df405980110b962e4c0ac86d702da2d642b3945f22463f2c2058b3681e7174434b8587022e17341a6816701e60e520b3c5d10d2e148c2e6834d02ce044c086953909120efc593434d8652045e08b85d10b9a03dc3be810d091224da08bc3af00ee1fb4977834d022e065e2e6810c822f1fd43ca87eb228e1fb4977845b25c24d2c24383871672045c0cb8eb888b7121c59d434d96ca2d5c5a49183069901de03b845b0036473c8ce88ee88b71a7c34d8677239e1a5c67a83f719ed114ea91893c888b17fc54c407580ea351a20bc075104d0fae03a877687b701d492b43d580ea3e8a1e1c07508b50f0603a8700874f01d494543a580ea4bda057c47b015d08be5ec822e82d70edc0fe816b0c8e19242cd939d09810dce94e849086db17840e785e281e717a407795530df603940794339912e3362186ccc9193e32b2178cd4b1a5e3ac469342ed86da0ecc26842c78a3e10fa151d3ad02d909b612b891284d32db41a18c5a84cf4ecc9d7410197ca36340808a2884af0d3c53a424d86863062114c87704d209b4869420d85f6088a0f6c05510d104be8ef8ab9025d07864308012839f148421f408780ea095a03dc1cf0ab615ea03cc05f00b6090203ac08700ea473c0f04077858a1a7a03ac07900ea1fb411481ec80eb19bc3f6875900ee01ec126866f0fda0d0c03a875900ee01ec439852f041a217a126c89d114a17e4297888d216e4f3a114c7c51c22093203cc079104a05b403cc1e1010e01ec03c85f4810f021c114424d93ea2262114c829109e0d0442441ed91260d0c43141e184522292043c1e103da021c42f83431119021e21f851f0a42210c043834304cd021e126879b0f261e2442e885110b2126c2a9941f010e4ae2133c24d0f361e4c3c48885111221fc24b8553283e021c44985cf10c9093603b807b1bee44f445a420da16e0832114c34310e508361a3881083c307840f6c86f068622820f0c66d03c201d485b93cc83c31d0433690b710290756588834115f506b61a1834917fd040e126874b0206027413185930415040e08182631011040e8e787eb228e0d3c0d6826302060d145808fa502da099c30b8b0903de32ca081c34f035a0e940ea8102835b098c34b824d069e473c3f68345095614243d782ed035a08b40eac26702d906b64d692b30baa2c120c3c373131500fe00d919d007d05861fc85e6817b20b4652408188a60a2202ad365051500fe4a38445127d005e504801b094246741ea81610f9a3404358801701020fbc12c86db25961ac401f853b04924f9201fc28b04920b1a00bc3f707de12841ea8a09233a550c28781611a02334c8bd811d0f9a1ac400d821d002e10fc16b8055007e02f4225881b06a2215a05ec76905d622cc1c0403f80361c9c01f8831020221ea02ac01705ae143c21f83f707de058400d8339007f178436d8258802f12841ea8a09233a550c0b087cd0d62006c10e83f71a02334c8bd811d002e19c400c80bd0d16177401f8054817b0cc405e4161a33a143c50481610ed2061c21f84ee830f46749654161802e0f4c25083d50ce222b4345919d00360f4c27782eb0701005e2878a090036128435486570cbe198c35386ab20c22e743e68b750786512400b8ad3233a317c0c382c717560a2c95d8160830f1a9ca2483c103c2058620b9200803b509c107401b803a028400d8e4908ee061c0d683f902c20fe434984a10ce2079c7cb92a31c7a09620d6ce4908ee19c43f083ff0d5645da0c3ce4908ee0074050801b0d26128433883f707de05842c8401d803a10540c3401d803a144c8ce801b0d2612843388e59099a049435886ab024e2eac1d381f10efd061e00e85130282028443a92c30f860e6c3bf8229005d007628981410942282430182ef12f20f6c093801b094213240c3839b08ee482c00e81618d4e442c66a401d894219c400e85ee80ab015415140a18036028486181610282144c405416182c2006c05090c30b161284349873d0a1e20640a5934d018e) (ReplayFast.packedGroup 6 0x101c01e866f0cda0234131803b250e17841718adb0b5a03545cf8175030e02cc6e4956f1ba237c46ea81b305f6017c2338297021502ce33681811ece3c6c79c8e250662077414b803305f602ca0c0c66d0ce24afc2bb8ae91c0a2034765417583aa023401d82e3007a2e7c0ba8eb30aee3bea0bac1d5011a00ec17180d50cda19bc2f085ad250e101c01e821108324af46f6820d1e2d02360ea808d080e00f4337820b03020b749a280ef01aa0bec32686550cda19c4a91831f29a20c9c09c814b034205d40bf80df0e2222ba0eac0f70caa0a9c32686ad01a2023401e86af0cde19b433886530076178420c841d082a0fc42b7822b06620c9c09c816303aa134c0bf8d288457193432a831f252d0846337866d0ce201744b8952f03fa33e46be419f98f631dc3048c7282c719b49dc403d833e050401e40df9da63c5c7ba8ef901be0a740b140f38cde3e5c84b820a807b08ac0cf803d01e6193432a8323071653a20c5c66f0cda082c0c541db8d5e1ab41e3419f83b600f407985ad09ae19bc336803b05a60b6c10595310c7208441c5822b07f6034c09f824d033e071a126ceb31cc23bbc77f8edf08d22972115c5c101e5084607985d5002a00f4337803b041619b43388eeb038e024c108850b041f3d8c27281999ece15dc761403d833200f41bc41998cda00f41988f570cde0e84175848a8303023433683310cde082c77583d703320dfc0c683611ead00f601e808d957e1f3a01ec655007a0a9c1529238807b0bec07984d70cde076c01d872b268a082c16e8fb51c8e03540a083f7002a083c6dc8dcd1b92370401e8181035e120cab4808c841f076c01d8fb50e56391c079814107ee083c00a934505f61abc115840f1da605640d488da845703cc1fb80150cde082c9a284d70ce208ac7048e61081e102c70c8ef91de61c240ac83e1255238d42238e02845703cc1fb80151f6a1cac337866d0ce2071c0c0850d0c521bf4090815908161f947c1420f802a19bc10586711d863774775840b03023d6c31483e107360b2a0edc0f307ee54f2079c66f0cda03cc2f041878cde09e20b1c1d9046e2edc2e340f381e619bc336841d0bc903ce337866d0bca19bc01d80f30416061c336851703b6071c0b141db8076067e049819e80eb19bc1058f631df23c5c6f68f9501c611a41c58199046e063401b829f00ea0da47ba419f8cde336a079c18701e600ec337866d04160cc4ab7800d1dd608dc4c9418781e600ec32a91bd24720ca44d040f38076061c07985170cde19b42f24187854a49ac077801f004a01c411982dd238e0fcc0c340f3854a00ec11980f324a5064e090811b054a00ec356907b15b655ac115802f009e0fc400a404f880e54f200ac015009e211c1bd4015a66a272c0c981db049a076c3cb837b002a0d0c9e5819f087e13e41618904833f00541f481db0f2e067c1b38193069210b41b94015802a174c1bd41db8f2e00540cf836706f6174c57c83e929be0d1c47b816f02d9067e0ed8015802a1b820c9c4db06f619b485b93ca809f136c1bd866d033e174c1f4819306a2013c35390b70c5e1514243894a809f064c1bd819f24e60cbc2e7836713fe0b1c1a8834f03fa210c344866d0b2a159c7b490dd1f2e4a8c18188130966426c1078fcb009e1efc80f419386f6067c939832f0ba6210c45b82c7087e13e459b8b270aae537c21d8b2b0ace3da422a854d032623da22ac4db0c5e0dea21dc37b09b619b485b9264885b05bc64441db8b9e0dea0cfc0152ab2067c1b38015178a076c00a894d06f6210c00a8d1506f619b426d90b71a0a1554676843f09f210b42b3832f23f23da41ab877908761cfa0edc2c706f5067e1bd85d903b6067c216c015129a0dec19784db0cda42dc39c41db86f6210c0cfd559002b4f2c0cf80150f2e076c8e8927283b70cb41bd419f8b5a1e5c2f1877d09cd00562d680150c4e21140cf84550df1067e26d837b2746136c0cf801507d24cd40ed8ccb085a33946708b2519ba16142aa84970f464e2a216c48707d10dce6448c8305ca31f20edc4db23ee0dea0cfc01507d24cd426d837b0cda2f1c2748bbd05ca42dc5e14015a66a136c1bd91f7033e2f0c2aa837b09b61e5c8fb819f17864cd423186170b5a17641b3857f06e619f48108c0f085a00543bc8bbc833f4cd4231861706f61e5c4ff85d906ce136c8fb821b14d6076c0cf82d70aaa320a231c37b0b5a1e5c4ff85d906ce136c1b991f7178e341c10d846306aa33bc24b8a0102d913a61f493350f2e1df40b7836689b71e5c1bd86a90d6252c430184e686f7136c1bd93ca89b72cd427482eb00ee1fb43d78b371a36136c801437b86f613a459a82eb00ee1fb43d788cf205e0eac33a87c50f2e127c59282ed15820fa4a1c866106a90dee2748b35119e160433a837b13fd13a69e5879706ce1df4939829b09cf24141a194de89b707f44ff426584ca2fa20ead35f0a120752269cd0d084b4d7c6af81ac83ab4d7c68689dd084a0eac45881ad835a0752240c48703a90996240876a845321dc1148265202d134661383431671132624493ca89830e2c47944b78f0a305225ac1a102b9124613f809c88bf30b41a18b3e83830aa40e0412f8a86128c8ef8ab9025e321436a445b894619bc85b85a928710e8e35e8ecd074510de21b86ed12e510e60ad861e877f))) (q (ReplayFast.packedGroup 6 0xcc356863d0c0a19bc33685d50b760054035807594625144519406b8cda19c40358a1d0a6228e2035c64d0caa19c4175832706ae475c50f83cf147501a601b80330d5a18f4337866d0ce201a42ea85bb002a02345108a25142a288c51383b5232501a63368ed7006619bc3388069144228944db8a150c2a0d4450188cb140e0d3c0f4899a80d300cc01b86ad00ae18f2030c0330ab1015e0b9808c809f13fc6a6403780f200cc337866d276e16b402b8061006e37647918f0701c601ac90a403780c2015c9db8079006e013c034406ba4921b7403a806a809f038c02780150d5a00cc337820b107a075c2d6806b0dba4924a8580851e0501a60308431012a4eda030c057276e01e4337866d011a01a404785e90b720fdc20c8df51bda18d4030408f8d5a00cc337820b107a075c33682391e0617a4042c407051e098c337866d0ce2277c78894ff0dba1b9c39a875b04a616e41fb84191e3e3c5c31a842b058a359c6d48c8b1b0d01a602b86ad006619bc03c808d041620f400f93b70cda37647918f0701c617a4a9f8039080e19bc95185ad006616e41fb8f5308d2019436e924907c642140d582fb028e39b40d78ebe80af00cc33780ad0416078c9a982631b96015c0348dd91c26023c7a2406980d202b40f18dcb00ae19bc105826326a601e404282391c1a3c44047c44d081633a2042c0ad26a6078c6e580570cde082c13193b70cda36e46f2808f089a1bcc2f4875b080e10ac0424069815a4d4c0f18dcb00ae19bc1058263276e10c405980950c6a01a42dc8f8480d301a436f92a9011e16e471440b3806637647098f450fbe01a2056c033006e3b9c03c8f0703b23764071866d011a4edc2d6866f0bd2101c2e386dd249208842dc9518806f01e40468431276e00dc04ac635010b16e46fa4037a76e01e40468431006e18d42dc8f1e806f4edc03c808d0862021401b85ad2a2a492436e804f0399021631a8084811b023404a8dcd04723b7a04ac23b12ed02360198dd91dce08dc78340858b723bfa03cc66f0cda17042f04075880e17a2030c66d0ce220aa021c23b22fd00f603a8de50086373201dca1d076e2842019c03b006619bc33686390bd100ee019866f0cda179403c80610066005401e866f0cda19c42f4803b0416170438280851bea37346e88de908da071c02f829f03b22aac0c68ded1bba19d40a981590ede37046e48dbd0732010c07a80e7035e0faa042c66f041600cc01e866d01de5554368807103b6008404283fd05a21cac45581c680f300f401980610d5e19bc33686710d5a17a401d820b00f211741f0808505a2071c04e816707ad02160308033002a00f4337866d0ce22a745538aa115460f3c54f40618cde098c105806080eb00e401b8ef280c301d41318033002a1abc337866d0ce201840778dbf0da2076c70e89a308121da43408e2280c301d40308db91b9a19bc131866d038e19c40c691cf0fda00cc01e86af0d5a1c14a7784571bd237941848197089207e459f40618066005401e86af0cde19c435680790816018470e407980660054205840f006600f4336867129de148c7c1407580ea00cc01e866d0ce233ac13a8ef880eb098c042807504ea3baa03ac0330cda19c4357866f02b206a403a83e10ed2071c4d18ef280eb00cc01e86af0d5a1172030c45d07c100cea98803d006601d40308329072221f430e8079083202ca03cc05304a1018603a8213011a00f415b866f0cda19c411992bb1a8623342ea809500c201e40568b5516c605b402e849527e254dc07681c713fa19b427740ed83d608f2056c66d03fa3bfc1a1819e80f319b43378075011a08cc2ea80611b5219bc356866d16f20d3c1a88ac51302087405184871a7d018604a82b700ea084c01e867102320b1434c87f30e6608f43f692ef006619bc049808d046617543368061045a35ec6ab82f720ed018604a82b700ea084c01e81190d5a233416286990fe61ccc11e8241006e018403c80331a8602743378093011a08cc2ea878703ae101c35780e3270e1b7c9558723015a107c23080ed05c2098c09b820306e20d44a488982815b00f426081811ee9025603a808d04661754019803d056e19b4338843112e2025408c866f01261e345198609145d0256338803d0cde19b43568a1d138628c45128a39015a12541a79415134e2844051821c80eb107404a8033083219bc1b6803b041618e401e80b300ea0844a4e40b386523d8c1088eea812b107404a85ad0066101c01e86af0cde19b433886ad0166030406280d501da0b54079810b128a2ba423088ab0315042e17d800d1bba088c77540b3812a0234019839101660fd45d040b38832059204ac03307160ca401e866f0cda19c420e84150b721064059805d012a0d0c04984fa816737b47c18f7500b6038ca7f92ab0301025667c8c86811b00cc01e80cd01a20a9c15282a9059e0e4420c8329083a01d42b78ed680670234152866d080e1abc33786710d5a02cc94385e105c603dc56d85bb01aa0874085803304a20254269816282171ab407b82a515b60874943803d042200f413181f50cda042c0ba894683033b4c7ca81b1082d05d6357866d0ce21ab413d876908c22ba47118ce91bd9042e3578193035102ce01d80f680673acc7758dcd1c123bfc187830b00b600cc7308eef255606bc20b408d83aa) (q (ReplayFast.packedGroup 6 0x2cf2015c005007a013c1338045008e03ec030857d007a013c02380610b260054242834300550186002803d009e099c022804701f6176400a8b6d090a2cf2023c04f002a0184023803d000a099c02285ad0bc61de42418b3c80c300f4002804f04ce011402385ad0bc61de41a18c551856018461d835504ad018601e8267008e013c00a825b1086311a023c03d00c2174c023406180c209a2022c32b087e10cc02291ed0721018602b804f807a018c238803d00c6177c0278515087e33040308cbb266222a40028baf00ca098c0338069197a183c058808680d3175c01e4067807a018c28a843f009e177c66084871925019601e80630a2a10fc5434063807a17740319331009e00f40e785df195e175c4f78cc10aae1cec65e4063809e00f40e78cba80c3177401e405789120052029c36b00e603a201ec04f007a1e92027c34106922c0201ec9c9266200f4049804f036e09a44e4803d012609ac029404f80c2013c4e4803d012601dc3f687af000a015c04e81f5200636646c98d3503de04c46aa405780ae272401e809300ee1fb43e287af266219d4002849f0545018602b804f139200f4049826b16d9015e4e4803d00a7015c049404f80a6013a02bc0770fda1ebc1ba9003288e085a029c053139200f404980770fda1ebc13b93ac808f2da41a18c56807b00f4023826c80a727241259330808f27249988047000a1df414d80531a6a0cec6128d3280a7121c023404f93720d0c4ed4047853609a201ec03d18a9010e15b855109bd00f61a18b66806f121400a4033876a0052015cc550bb2316a007c5d1002900160028343273d001649483511601000e001803d2a79000e015803d000a00cc356800f075a000a007d52d0009000e00286d1000a00dc0aa815b002a003c357866d0ce206a40218003008e3acc7048ef9032a30246a64047801e19bc33681c6800700cc71a8e4104e2000a021c015000a19bc3368671158a2ac41ad83b5008e392a007c05308f6003c02980430226015c030803706520014037814f02b618142a8930308f619c43268655145a0c9c15980d3038a41040c78063009e3312031c0331eea3d341c48ed280c300140378037029e056c019866d0f0654ec16440578086005402b8037000a00cc337866d02b63d342f286d12a5a16b42dd8e231df2036c78b40578a0a3532021c037000a00f400a80430a1a05547284053806e010c95f404780961f92021c15b000900de01b803d883a001201bc037041e20ba01cd0a71b9e380a01bc005021e10747ad803188120052015c0330d5a18f2007c6af0c9e01fc04180c7012100160028047083237b42bc8dc8800b011c20380370c6600cc356863d01c6175420c8415000a3e0c7a68039001e3be4030804301161b947c486cf01720abc79a400f80663d3401b80470baa101c319866f0d5a082c19e826319fe3c5a002c06909ae011c0198037082a19bc3388d4d000a003c0188039007a0c94725820b2546015c7fe400f800a01a426b8d4d008e00cc01b84150baa038c356866f0ce2018c36e8247001e082c951833d04c601d40158ffd00ae014c192405781464f4a015c0370c6600cc72087751c71003e0028047006e00cc356863d0c0a175402b85510cde19b400782af050a071c981818c801f001403484d71a9a011c01b84150056015c3578e351cc206d47489111038a14dc00794ba80c7011c2038064800b01a426b8047082a00ac033804701c6101c0318781255600140324067806600dc35687e30c79018e023803701c6101c319866f00c6082c131800500ea019c0238407006e18cc0198cdf1e9101d60238407006e18cc0198074800b00cc00280391e8a3c447bf8e7908ca0a441ed8eca80eb3d1467f8f1080cf33fc66f8f1280c7038c01e808d00c601d40478047080e023403386e50d9e1b749248247006e18cc73e8ef51e2606d41c687fd11b20b3475382fb1e623dc41c187dc80c7011c2038033007a023401b86331e8a3c441488cff0696018a034c047006600dc20a84190baa038c356863d080e19bc336867100d205cc93e8303007a023403386e70eb625c403c408f808e101c071808d00ce1b9c3ad80370c66337a03cc047080e00dc3198f8319be3e22015c057008e101c01b80330cde19b433886ad039213cc31e841900d205cc181802b011a051c17d80af12e2037a023c047002a103c0238015006e00cc356863d0812043c6f24047808e023c6f6404780ae00cc337867108ee02140478f4d1f060f84a77839b0ff2111c711941d00f2011c77c408f80ae00dc01986ad09ca0efa042c40b002901e62e0808c80c70384031405780ae01e474285771cb901e695f8153033101d601b8633006637640458f4880af04ac01b80330d5a18f4337864d0cda194c02b86f100d716e42f24057806600dc356863d0cde015c181806988f2238a02bced7006e00cc356863d00d2015c09580330d5a18f430286af0cda19c4035807500f2287439386830afe1bac5088a390e061eec2d7407980661ab431e8605025601ac03a86710c2a1a643f9876d00f228642bf85ae80f300cc095806b0c2a1ab431e860500ea044403c87690066185434c87ed25de1ab431e86050d5e19b4081897d23020a141d582af030501e601986ad0c7a1814336810312fa07a4a288a1280eb19bc336807480d7) (ReplayFast.packedGroup 6 0x4bbc3d7814304aa0edc10c83530c7e0bdc08241438202027408080770fda1ebc08e81f509b104c6080809c823b04dc08e80770fd6451c3f687c50202050c0a38675026205241a08c9b1d320ccc17f414986823262098c0770fda0edc0988104828f050c9848143020201dc3f687af0b2640bc1a0830c828727d403b87ed0f5e04041304137826e040426841378cb20476080811d084904ae4fa8c30823b09ac0784103985e0d0c5a0410182060474081812b02020bac03b87ed0f5e04da08ec11d0257040417580770fe603c441a92a082070bac080810300ee1fb43d7812b028609dc95041438202040c17580770fda1ebc07886030b261f2c8018d2310a504de80189428257040408182eb00ee1fb43d7843103fa400c278411d82020ec4081410181e2040433941198a9a028c0d3860300e639fc6a9410181e2040c17580770fda028c089821f03ea040405541119f2e1cda081c2eb00ee1fcc078860302da040c25e82eb02da03c4301810d1a4601dc0b680f10fda1ebc81783ab042e07d43e285810bee0c4a081c2eb00ee1fb43d7821703ea1f140b680f10b0240bc1d585f7259503c6078811881f702cc00240f181ee024c03b87ed0f5e164c801818d0206044400280f7012601dc3f687af200603ec3f591470eb2164ca1283470c520d0c7d28e37131a493c19a81ef25f603c2088c0fb01ee024c03b87ed0f5e400c0fa809d0bf602cc40440fb81ee024c03b87eb228e1fb43e287af05f60e0c07d81110232160480181f5013a503433a8609239a0bfc74c94d30aa206fc0ef84270d96124c29394650009046607d8822822303ec53e83430219042e29c800481f703dc04980770fda0d3c3d7817b042d03ce8c28004807f1a5c07b803f09a501961798e5e80bb54cc484403b8d521a9c355800501f600ec0f4828524820e4c1ca884d1be6442c2b081a302aa15aa01dc0fb0d4e001408080a300760174079842f0dee14a4383405d8d5600ec0d180fb02021aa4353865f0cae19840aa86d102920e440e783c500ba297c37880651ed1017607d810101461aa432f86d1078a1aac01d81a302aa0e441ab81cf02ae53e40a481130d4e195c330856309223d949a68c6527760bc44b8816b00b900ee07d810101460b3c32f86a90cc24b5451a810b0da2073c88e83c502220ca4776842100763d72088c6a725ba2352085ca3525aa1a9c32b866101e6057437b8329065e12441d186f10b3d040635586a90e1639fc0d240fb8d5603ec35586a703120e0c9208393109a2b34312910b014609f42b081010c16225436086190dee1b4c93792d300be3ccc48b41018d561a9c1c9862504fa4904426910b072a474c1ab8c49000a195c354866111a6053c0aa86f1034605a473f92dd067e20f40e0829b0ba2093c1008e371c0e23fc6c440fb84fe074c0d240f38d4e524c3bd403b83ea0274632953703fa00ea04fc5fd0165019e2f88ba700ce18247fd405388be336c03b87eb228e0bec04f8c671122182433a949126061ae42ad83850526014a04fc347068624041a1809f056e52445bd409f8146180c02a828b013e4a8c1b140eda246447c294909281d3433446d40e78c6a4e12001c0030f61038e00186c681c3000c2df40df800620e206dc0030c25034e001920e8197000c15c40c780062b3a05cc0030b6902ce00190b68163000c31540af80060e5a056c003268502ae0019028812b000c8db4091800618b2047c0030e89023600183d08117000c0f840878006079a03cc0030cd501d649a941b1259019e1a18aea80cb167c17587b480b30f34a2d8809079a334c2a4860311ad013e00186a723150126032804f00921bec033807100b2221c96540598d2e0924198404f809e01641ec82ef0e0a462202cc065009e169c02c407380061aca037c01529be0d442448cb880b30064027805900de01cc00395470006150c00280070d2e01842f381190d361fac3c791470fda1d34252806700ca07d42da82c505ce01d417c811306a2459c21b826f082224544b6948312dd01d6a37822c80e701648ef806480df0164030869702c10166030807300ca013c34b801500b212846528513023a1334355806f0006409c10485e703ca49e2037c8b326e6143479040598006013c039806700ca01bc102807508020ff406580590cca459435580ab0b6901d608e916f07f901be030806f002901ce033806500c2013c00a820700df12244754067809e019403387d3070d019e033854b00ca013c0918c4903462ae422d818480cf019c027406982264eaa032c04f00260194033c77d00c212da032c015091201840de40638a8a0012030c04f00c21a5c044880880c30ebc027c2eb008f34340278047012629da027c047002a013c030809306a2120c4ab4061802a011c027850d01264e248d587eb228e180c1a8891900c20014832848906ae386c4bf406180064d02027c04701262cb400a850d23561fac8a3803d2649011e0498015264a000c5bd91cf0fd6451c02382d70bfa123c00286a70d6615142418b3e808f2dec8e787eb228e246c5bd8cd7007b000c16b85fd091e42dc002c267000a013c015c483002900160238143007a0014015804f065e47e420681cb101e066c5a14047809e00f42ec843f000a00ac19791f923a2174c158820b02020dd4023840d0ef2055c306404784ae)))) (q (q (ReplayFast.packedGroup 6 0x8c421c400b89460012004c6d10df607b2000c00b00021734007800b000200fc00480a10ba212da000c00f0032002c00780010d2e0bf4002803f0016003c00080770fd6451c01e877d02f2004a01ecae51f4a0a1c1a1834f251a016a009c0410686004c050871a8027089c6278c5306763132000c001001e002c0be8001001600f40b88012807b003c0058171025d00062628005008600fc03b87f50f2a1fac8a382fb001e01441c1800b007a202413180a1058a38dc7d28e7708d201ec15080008087202401f80770fd6451c007805100160a6c050843726060a1c1a18075125d00fe0078051001600f434b804907a6016400981f5007e010c14d801700ce1a541d287ed0e9a230401d854b022e3cbc36d811f0cca01e2021c00b001e01245f9803f0016003c02485db008500fe005800f0ba20122007c00b007e003c005803f0ba2002c028804700c20d0c14d812d002a120c61940618016011c34b8051053608b4007803e80b71e640b64047808e00fc005800f8912003a023c00b007e173460a403f807e002c01e804700b601841d287eb042a110c8a3806516d62b2a032d54d0c1229e41b28a6280b7011c032800b0efa110425d404780ca00fc028800b007a011c14d877d037a016c9504047a8e201841d287f30fd61db48d0808f0122011c0448a670dfe2b62048cad115aa29948728a7a811f023c1a28c71292a31d2047c3a50fe61db4a38804718ba0d140474065807e002c01e806100c9022654083b914b50196033834301220194044409181222e8a032c06517ad02461d287f30eda02240488bd726410246032808f877231e2044cc3d18d5019e34b822d02da121c5a0806586763254094405b867632541a64047808e0cec534404395ca32cc474833b11d500fe01f84c50016019c01f805b037a4a8419d80430881016e34b822d02da131419d84bb00871744264403f80a20ca401f40418d2e08b40b68487011e304201fc00b007e143416280150ba2010402185470a7a016c3be801307de22ca021c00b007e010c97c8013040e016a021c00b007e143400a8065058a0fbc02140658a1a00542c581e1040a016e28484aa808700fc162800b0a1a00542e8804100a208bc8b781450ada05043498b13064501060148064807f062403380770fe61db43f692ef00a20e0c005803d008600140488093095602245729327008201dc3f692ef264e125c3f591470eb200fc02d8ff10aaa1124a2f82648127189c002818907061df4049805a8123002c2e88015000a12240c4806700a20e0c02dc10d068631e402d8c408087019c005803d013a161c00485d1012200540218489021a02ce1a189048087151c29e800b0d2e17fc3be83dd23e24be4021409d813a30545728cb306765254411409d8a8e14f403b87eb228e1fb43e2877d0026081410384b1013a043499083ed0686302c635409d8c4e024e04984871821024e04982870c1e18241a18c688127122489484190029023e19d810281134bbc25584bf0c8a19045728c1519660aec19d816d01ce1a72033c05100160a6c0ff880880b7142403b87eb228e1fb43ac92ef05f6466471b8fa50e324bea028c05b00a2002a02dc00b01ee343c965877d09021df41a183491d89014e0628452808f181c15f40438b421a5c2f3902723be023c0044019803205c400540198a861a9c005954700161a5c00c82fd106e0f4c25b4019801604bc009400b803200fc1c0400183a2473c3f98733007e0d441a3836b0ebe4e5c39283c100be016c000800b040608fa00cc03f003205b41a18c6080330064021803f00a60d0c0238c6280a700fc34b822d008f121c0294043807e336c01f8043007a011c04e808918c1010e01f8047013a006401e8093239e1fac8a3945f2922010c03340938126318a04ec03f16bd024e01f91cf0fd6451c5f884751f1e20741fb8da680cf00fc0334089a39e1fac8a3803f17de3e3c2768da507ee35e200cc093003209ac04440198bfa00fc00c82d7016600141c98b5f06ae38da049c03f19b5022601f8d0c807b00fc01e8413007a0eec049869701e2022404e843081e302742ed8430813b00f41a18c8e807b1a5c01e809d10420bf421880f100b2015a078c09d007a1a5c41082fd11be10c204ec03f137500f601f89bb013a26cc01e80b7890e10c201ec9c51a1646ac3f591470eaa230c611803d132102763aa88c301271df44c840618bb6018201fc2eb00ee1fb43d78101007e04143b4403f85d601dc3f687af007e03c42a5809d0126085c10f8113016e0a040d4409383ea04c45c382eb00ee1fb43d78093007e535c81794c10029027604e8661199600fa05bc09d007e12842a582eb00ee1fb43ac87af094600142498217043e0d24089813117ba154c05b409d85d604040958769007e048c08e803f020204ac3b4809d00ee1fb43d793eb075640bc0fb816c8257027403b87ed0f5e00fc0fa859d075650e4965411d80ee1fb43d7859d075600fc801809d042e087c3218942813b01dc3f687af007e040404e81f50b3a0eac08e93eb042e044c10f411d80ee1fb43d78101013a04160fa844e8127050c04980770fda1ebc080809d03ea400c09540b580760d5201fc2eb0202164c03b87ed0f5e4bbc09b811d020a051c12a80b506a60bdc01f8afe828f04140a1c1010359041609b80770fda) (q (ReplayFast.packedGroup 6 0x48fc84d700ba174c4268402802300040e78001002200fc2ec94de807f004402c94df0086004401f802b167100fe00085d3007e012421f84f900a20044024909500020cbc008843f09f246043c5876510e200ac8e88a4680b3000401f80430022012421f84f9136626dc4da89bb23021e2c3b280590ba616dc4de405980ae10c201fc01100860bb41b74011802200ee02e80568023000402e8011003600ec0228779182900ee0008011065e0e5418291f900ba006c2a680070ef23282003c001065e10fc354800723da00fa00dc03b0155004600081cf0022006c02092cc8023015c404801b00222ddc1cf80008023000402c8809009210fc27c85d900222d844838b7f171a282c341855700c6556c3c8879325de1d643d383e71d710166000801b00862d342ec805716a501465ad8b7b162e014200dc00100ba0184019843f09f2006c4048a0b02da528c03b401b80020cbc02e806100660124031846b00b2006c89140598002017402c80490ba65352030c0590002010c19791d111c101760e7800080b300040e780570002010c024843f09f22d845a9849500664fc40b640518aae40ca024c8430001010e1638000807f0004317884d14be00fc03b93a90ad501062e78000807f070c07e403d8bae000200cc54b003100763de8f2b21ce14a4845401b8aa615545b24019895a0006000809080071c1403240018006000402e83430085000e000805d00ae0142000c04100b2007400d805d0002005c00c808f000617440808581068603c4024401d80820074005911d01110076047805d00060d0c482804100ee329a00dc01b003a180c047401d80ba01ac24380a080370174020801700ce02040808329007a00fc00d801d0926002c030809d00d5006e00d8040807f010400b807700c211ac7b4401d80ba019c19480810002010400b808d007e0184235801d00d6437404980b6807f0004046805d00ce01ec020803f01061c7a01fc001011a019c02e832901021a44020801700ca016c05d847b003202c400e90d9012602dc01f409d803216040a1852a8103019c02e80010ba201ea033c041002e152402c806707b234b2033c04100b201742f44001811e010400080030bce01641a1808100cd0196005814080b703348d74041811e000c04480410226019c04783430ce60202020c041011e019c1a1806502060274080816b00b605bc00c409d80ce1df4040c48700b5013e076808510f1010e02b822c8037152c0444017a33a02242508511087e013ca64801b002e236a00dc04f0a22396404087f9013a013c38980810bc6006c3458511014e04fc21f80a528821ac431e82b701ae1284a6491e71cb24b0c995814f018a010c09783ab127e02e442081fd107d02e605c802b11f102e684787310692231c4879139128102960278511021e3962040c04f0a22479c04e8e59258621d4a2086ab0942006c17a80b8809f049c09284a1219a0274345801b009e17f42ba841b10b61aac26580e301c20962027c51109424334345813b09ee14cc250868b0a2204ec27b843f013a049c083811107f21dfc1fd8125219a03a400d837919aa02b404580a5023e013c06b93d328aa180c04040a5819a03043e780a5018d013e08f80d7009d04ee288813a820f03a404e85e281d3144421f84a1002e03a204ec5cf094217743458511013a515408383cb209204ee0a58f72824f144421f84a101d1027625090cd0fce17743458511087e1ac4355809d07be0f2c2d384cb014e04ec09388da825f3d3c0978f9c824f049c071802e813b1774288868b0e261aac250801b194a052c04e84f68037211c00d808e820b0414085403d807a08b20a3c0e700e5051603e893882870d0c078414181ae042a049c10103fa000c04941378016035c26740618aaa154c030401588fa0052098c48d002904be2078014825b140400a412b8a0e0052094c5250a9d047e292856c823b14948ec40058a7e001208bc5410009043621e8004820b12bc00240e78a8e001206bc543000902f6254800480ef1a9c00240758a921112033c0670141013e2b78f790ad9010e28980bc8007000c033822c8007013c002804300060062027c487009e01da01ec48700ed000e172807700ea1df4001803c80eb0404172807700ea0d1c0b7803c816b0ecc00a409f93d60f5a04ec0e1241501e62ef80668093016c02487c700f101ae02d834300ed019e048805d8002023a023c0470ba6023a023c0470ba60002023c5d30121000616b85fd00020a6c0234009853617f40048320808f01ac31e4003868e01d2000c0190002000c0444001a846386c15a8817000203040628717011100062ea8e1b05ae0e5419483570536040430285fd013a43bc3dd8773100e035c2d880e7008e000404f80050fd227e403340018536040416b85fd196e09143b183510001011e02380b50111011e1a1804680830d0c020400180020172081c001277504060008c6481e300040cf40e780020e3a050c001080902760008726812700040e3409180024ee2047c0010939022600084ee80f7000421140798002314203bc001168d01d60008b0a80cf00046a54065800231ea030c0011b15016e0008c3480a3000463b404980022e92023c0011885010e0008b8e808300044f2403f8002284201ec0011211006600081fa802717fc1e481b8801f) (ReplayFast.packedGroup 6 0x4df4aa98429046900860098047003e011426488dd02ae00bc020903d02b600cc829804b00e22e7c82b400f8026010400f8157008a003c03f802700fa020c39482d90896116440d400f803e004c0a88047005a003c01184c90041008e083811b054e0432007c02d01f2007c181800e80431b4406e8013008e10c400f815702a2008401682fb21a64144858901720de188c6e940218026011c21886d1003e055c0a88025004600841414025805a0bec822906721be429407a81af08d20a541e14013803e00bc0094021805a03e49a38323055a0c72009c02d003e018401d86bd005203e401f840301fe20bc20080cb09ba3a2c01a81090632003400985e3004218ec0218025046e258a012c01f008a018418483a90035008600f8061008a22e4863830900a1004e01080c501a2007c030800101ca004c0a983110152009201fc01f00c200ec35e8403005a03440648146807700b400f815100c200ec0868eb5080500ee00f80610192100a014c01f00c200b4014803b02a201c41188105063900ee01d8001003e018435e85a708fe100c06880cf007e139c021c01f1d161c1442580d900c6371c027403f805a03340a34029803e0184014403b803e0c0c03084008073015c01580d6805b012401d8039005a004400f8045008e015c0298041007e010c04c802321a60d2415e4053808e2c52021c11900da22c41ce8954807f1fbc105403b807a00b201cc01f007201140044039805a00e4024803d003e00bc071804709f2010402b80bb006607f401d4039805a011c05a801f00c2015a016c01f00c200b400f80fb0d7a038401784008063021488a402d803e0184017802d018a100a016c071005300842004025805608a402b8aa48047188c011400581ce001200fc0fd012100760218747014d005601680c5002a011c1ff4015810e030406180b9003a009407580d5018a00b400f8155029e00a402082d904620ff426b8015007e00c483a9059204642ec2268038807f44b42bc90b8802b135c0878165025642fc83c9103002a0f52014c0c5005a0ffa00fc0c5005a00fc1fe401d8052030400e801f002e03142b7817f01e5007e00e8123026d007600f8123004a03ac00e807500dd007e012801909aa00742d180eb00a5007606280250032030400b925d005a03ac00f808b10ea0154301845100e60f940d4870d0416007404f8190803b082c314801c80e700940aa809680a7014c0394055804a00640608029023a03ac0778055034a2022045c0250032133426a865b02aa0242043c0f9010d0096062802d07fe0094045860301ed022e02384e6810f01340484025804a01340208047012d00960458041010e170433480250052007c2c680c304ba07ca045c02d018a0ff400b8087008e0104aa880bd0cc2030c0458159060e139a045c611013604a40394087802200b407880c515a63354045808701ee031406080c3028a0a220b3c5a7015905960878033024d02061a18080800f001c6b9409f800e027a029c00700a500062ec800082c7001c19c40c9800e03220b0c0070531056e003849882b3001c56d4153800e1eca0a5c0070e91052600387ce828f06ec0004143800e0aaa0a0c007179104fe0038d0c8277001c68740f7800e03da097c0072651049e003848a824b001c1ac411f800e09ca08dc007250d044e00393b48223001c1eb410f800e0d72086d5570001041e0039290820b001ca914103800e2ed2080d0cd000103f61af800081f71a8400040f98d1a0002078c689000103b628d800081d3001c5ff40e3800e2f7206dc007192d035e0038c9a819b001c1be40c7800e0de205dc007198d02e60038376816f001c58d40b5800e2c7a059c007135d02c60038b18814f001c59140a5800e27ca050c007199902760038ade8133001c16f40938d460002048c6a50001023e0038a88811b001c5464089800e247a040c007172101ee0038af680d7001c6034067800e3032032c80115d50186290800080bb048c00840598bba0002026c32d000101260038c22808b147c0004043800e2ff4a70403f9ec20002017c5190001000e00b893b0005006e00389f68023001c9654009a6be001e000832f000e00441dd80010012176400d4009800200240e7802f000e0db401f804511ca004201ac04921ad002600081cf005e001c0088043070607f41b6804d0c66016410592a312ea002416b8ffd20a63f144d49115006a0b340064059800200440fe81cf009a00bc42194d521ad013600081cf087e02d4019803f0092055c3688151214a411480585eb20cd01260428fb2808b00bc160403f800200bc1b681cf04160c0c237402f805e00042eb8007099100eea4c9180805f00042e980070379006e003803b0379001e003805d003602cc008401b8002073c0008391072a0a9c00d825d060a210c2a6800728c20b846028f6d1bd6348404c811b01b60474105803f0bc615bc12f802f021a041201fc01b072a1f54003c00100ba00fc2a68779008a47e41828007072900fe01f83950c7600048e8884300ba176407d820b00860f842358051061203e44c3403fa3a200041ca863b23f21764105843f0d42135c021805d07c2174c01f80450ac6051c235804d00a2032c18481090091014685985772245013618a80ca8093135c2358a83023a01240ae8553009901263689502807f))) (q (q (ReplayFast.packedGroup 5 0xc19b40178226002c0b68609205e3d648d44015802a4d6c0054015801a000c010800b00f2011c00d93a1100620143d787a10e1e2d3c019902f02d9002e0538015002e02dc023800b0169005e05880b3001e003404e870f0f821b6437f807a802b000405a805900ad002e01e805680070034001801708d6002a001c0030017002c08080108007000c01e8059018e005c00a8143024e049424d801d0296280400f401581da44c2001c045004600540638017000611ac8984015802a017409b4015802e050c011801908d6154c01280272aa602fc00a84a6804f005c0a1812d0aa611ac01180251f2603f400c815f0e5a033c06f4025802e050c0968f9301fa00142638167029626242e08094804700640638017099a1354005800508d644c40a1812d0aa63f4404291348043011c0078160803f004c00dc4c30139004e1a48080801f185c007800d0b5a4c8c081400f801e185c0b6400f8692004c0078a010091003e00780130b26183c249801f0012005c00c80e3099a126c1d5807723c6006c09d80d30221007e00986170c1e1254071857f05d219f401084730b661eb43e086d90602058c00f85990149008610d80a4803f005c03c80330011006e3d687b7163a1d4c03481368027183c1a4813f00020d0c033400582aa0012007c093000900360268005800a10d4009800f0082011c00d800d1f5d006e00d80210026007c030800f0082011400280470b723f3401190c71f8225d431a8fc511ba00cc0ad4023805a007c030800f002600bc38280050d7a011c07c8153029215bc0578de3077a557c01140218b82004a00dc013001e0104023800d8b82007c017804500c2003411b801b010a0ff46f1830321ad006e006823902a6431c4ba8030800b004c00f80450082001409080210fe2007c0a68013005a01840078041005e1af407c87050b8204d427080ad0036070c011c023022d006e016800d00be004c00780470b5a0bec066812f051a1ee4863822508ce006c21892c50ab604c41d34021803e00140a68013005a17040864005805a007c030800f005e1af407c815d000a042406480ae800b004c00f8041008a0084002905d0fe10016016801f00c200bc00987050b8232ac0028023803e0184017800f0e0a11ac0274021805a003c0ae8139027a004c00f8061005e00840ce87050b8232ac08e810b00b62e7c0bb4021896a003e00985c10026003c01e801f02a2055c368802d01f22a0c3ff810c801f007c03080130082011c00f804509922374010800f12fe04545bb400f8026011c00f8045099223740078033003e05440178013008e00b401184310b7600340868133020a) (ReplayFast.packedGroup 3 0x34009800b00022cb2006c991001e0034671400f80160d3c0058013001e0bec08f400f801e0ba410d910112be0d3c04780010119004e0018009001600540068012802b002c024857f043600542cc84730f590056500821b03fa1a1425c821f0f760c6a005c049002a002c00b8059007a2dca00bc00b002e01040b04017802a005c02b8b76802f002c00a8001008e2dca005c00b000204ec00b80568017002c2d6801516f6003c0068aeb00ca0d8400c401780b2005a00cd3a10486201432384e2802f04fc00ac0f7002a04ec089816d002e05bc00840178006005c089816d0c12160400591a90fb61e84176803d244e)) (q (ReplayFast.packedGroup 2 0x1b32007c00b06a20d0c044400d801a002c1a180e8801b003401b8001001600f40a0400d80020034007803d0141003e03c800d800200e4015804701b5000600780010026002c1a1806a8003003c006801100021df402c8038801f0d24005400d801a0d3c005400d801a3054009800b0692015c02c808e801b) (ReplayFast.packedGroup 1 0xc020800102c1000e0058349000604fc0048001000a00cc01e8006800b003407b800f0156028c3398317000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41816 : (runProg 6 (evenMask 217) (s41816,get4 s41816 0) p41816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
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
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h40 h48 h64 h76 h80 h84 h90 h93 h99 h104 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u112 := (R u48 Z2454 48)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s41816 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R Z6933 u80 80),(R u1 Z3 1)⟩,⟨Z885,(R Z5132 u84 84),Z885,Z885⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5511 u93 93),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u126 Z2816 126),Z6038,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4376 u93 93),(R (R Z7297 u28 28) u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R (R Z5234 u93 93) u127 127),Z1121,Z1121⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5589,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u57 Z3031 57),Z6218,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4946 u90 90),Z7601,(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),(R (R Z5332 u90 90) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u48 Z2247 48),(R Z5679 u127 127),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3412,Z6400,Z3412,Z3412⟩⟩,⟨⟨Z647,Z5045,Z647,Z647⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5410 u90 90),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2512 57),(R Z5810 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3691,Z6608,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4108 u117 117),Z7003,(R u65 Z23 65)⟩,⟨Z940,(R Z5159 u84 84),Z940,Z940⟩,⟨Z1859,(R Z5529 u93 93),Z1859,Z1859⟩,⟨Z2849,Z6080,Z2849,Z2849⟩⟩,⟨⟨Z292,(R Z4415 u93 93),(R Z7399 u80 80),Z292⟩,⟨(R u7 Z1149 7),Z5262,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),Z5608,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u116 Z3105 116),Z6260,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4967 u93 93),(R Z7744 u28 28),(R u76 Z477 76)⟩,⟨Z1390,(R Z5350 u90 90),Z1390,Z1390⟩,⟨(R u76 Z2288 76),(R Z5707 u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3472,Z6448,Z3472,Z3472⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5068 u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1695 65),(R (R Z5427 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2590 116),(R Z5836 u127 127),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3754,Z6732,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4231,(R Z7078 u80 80),(R u1 Z44 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5194 u90 90) u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1920 u117 117),(R Z5548 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2940 57),Z6126,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4904 u84 84),(R Z7475 u80 80),(R u71 Z320 71)⟩,⟨Z1197,(R Z5299 u117 117),Z1197,Z1197⟩,⟨(R (R Z2161 u46 46) u58 58),Z5629,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3318,(R Z6308 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z529 76),Z4986,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5368 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2347,(R Z5746 u127 127),Z2347,Z2347⟩,⟨Z3534,(R Z6496 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5085 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1739,Z5445,Z1739,Z1739⟩,⟨(R u116 (R u99 Z2649 99) 116),Z5962,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,⟨Z3792,(R Z6829 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z141,(R Z4284 u90 90),Z7179,Z141⟩,⟨(R (R Z1075 u93 93) u117 117),Z5216,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1976 u104 104),(R (R Z5573 u93 93) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2959 121),Z6178,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4927,Z7533,(R u7 Z340 7)⟩,⟨(R Z1231 u84 84),(R Z5315 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2214 u35 35),Z5655,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3353,Z6352,Z3353,Z3353⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5012,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1560,(R Z5387 u90 90),Z1560,Z1560⟩,⟨Z2427,(R Z5783 u117 117),Z2427,Z2427⟩,⟨Z3610,(R Z6548 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1759,Z5479,Z1759,Z1759⟩,⟨(R u116 (R Z2714 u84 84) 116),Z5994,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3833,Z6890,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3885,(R Z6942 u80 80),(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5140 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u40 Z1829 40),(R Z5516 u93 93),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2827,Z6046,Z2827,Z2827⟩⟩,⟨⟨Z267,(R Z4387 u93 93),Z7311,Z267⟩,⟨(R Z1127 u94 94),Z5241,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5594 u117 117),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u121 Z3046 121),Z6230,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4950 u90 90),(R Z7633 u28 28),(R u65 Z427 65)⟩,⟨Z1370,(R (R Z5337 u90 90) u93 93),Z1370,Z1370⟩,⟨(R u48 Z2254 48),Z5684,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3424,Z6408,Z3424,Z3424⟩⟩,⟨⟨Z652,(R (R Z5053 u117 117) u127 127),Z652,Z652⟩,⟨Z1614,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1614,Z1614⟩,⟨(R u121 Z2541 121),(R Z5815 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3710,Z6658,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4127 u84 84) u90 90),Z7054,(R u65 Z31 65)⟩,⟨Z954,(R Z5166 u84 84),Z954,Z954⟩,⟨Z1876,(R Z5533 u93 93),Z1876,Z1876⟩,⟨(R (R Z2873 u117 117) u127 127),Z6098,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z296,Z4437,(R Z7408 u80 80),Z296⟩,⟨(R u71 Z1165 71),(R Z5267 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2121 121),Z5614,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3197 126),Z6272,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4971 u93 93),(R Z7765 u28 28),(R Z491 u90 90)⟩,⟨(R u76 Z1426 76),(R Z5354 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2310,Z5717,Z2310,Z2310⟩,⟨Z3500,(R Z6456 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5072 u84 84) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1704 65),Z5432,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,Z5860,Z2605,Z2605⟩,⟨Z3762,(R Z6779 u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4259 u90 90) u93 93),Z7091,(R u65 Z64 65)⟩,⟨Z1027,(R Z5198 u90 90),Z1027,Z1027⟩,⟨(R u40 Z1925 40),(R Z5553 u93 93),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u57 Z2947 57),Z6136,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4910 u84 84),Z7492,(R u71 Z325 71)⟩,⟨Z1205,(R Z5303 u117 117),Z1205,Z1205⟩,⟨Z2177,(R Z5642 u127 127),Z2177,Z2177⟩,⟨Z3322,(R Z6316 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z574 76),(R Z4990 u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5372 u90 90) u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2391 126),Z5750,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3548,Z6510,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z749 71),(R Z5089 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,Z5452,Z1744,Z1744⟩,⟨(R u99 Z2658 99),(R Z5970 u80 80),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3806,(R Z6844 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4299 u90 90) u117 117),Z7206,(R Z165 u12 12)⟩,⟨Z1079,(R Z5221 u127 127),Z1079,Z1079⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5577 u93 93) u117 117),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z2963 121),Z6186,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4933 u117 117),Z7563,(R u40 (R u7 Z344 7) 40)⟩,⟨(R u57 Z1239 57),(R Z5319 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u99 Z2223 99),(R Z5662 u127 127),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3372,Z6360,Z3372,Z3372⟩⟩,⟨⟨Z599,Z5021,Z599,Z599⟩,⟨Z1572,(R Z5392 u90 90),Z1572,Z1572⟩,⟨(R Z2449 u112 112),(R Z5787 u127 127),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3633,(R Z6560 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z849 65),(R Z5115 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,Z5485,Z1763,Z1763⟩,⟨(R u116 (R Z2718 u84 84) 116),Z6006,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,⟨Z3854,Z6895,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4059 u90 90),Z6965,(R u1 Z13 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5146 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1842 u35 35) u52 52),(R (R Z5520 u93 93) u127 127),(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨Z2831,Z6056,Z2831,Z2831⟩⟩,⟨⟨Z271,(R Z4397 u93 93),Z7340,Z271⟩,⟨(R u7 Z1135 7),(R Z5246 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u40 Z2053 40),Z5599,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u121 Z3059 121),Z6238,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z436,Z4954,Z7674,Z436⟩,⟨Z1376,(R Z5341 u90 90),Z1376,Z1376⟩,⟨Z2271,(R Z5698 u117 117),Z2271,Z2271⟩,⟨Z3441,Z6418,Z3441,Z3441⟩⟩,⟨⟨Z657,(R (R Z5059 u84 84) u93 93),Z657,Z657⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5418 u93 93),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2556 u117 117),(R Z5827 u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3718,Z6690,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z35,(R Z4184 u84 84),(R Z7058 u28 28),Z35⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5181 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1888,(R (R Z5538 u93 93) u117 117),Z1888,Z1888⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6110 u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4531,(R (R Z7434 u28 28) u80 80),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),Z5275,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z5619,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3207 126),Z6292,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4976 u93 93),Z7791,(R Z517 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5359 u90 90) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5724 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3509,Z6470,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5076 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,Z5437,Z1723,Z1723⟩,⟨(R Z2635 u52 52),(R Z5868 u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3778,Z6794,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4267 u90 90),(R Z7118 u28 28),(R u65 Z68 65)⟩,⟨Z1044,(R Z5203 u90 90),Z1044,Z1044⟩,⟨Z1956,(R Z5557 u93 93),Z1956,Z1956⟩,⟨(R u121 Z2951 121),Z6154,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4919 u84 84),Z7508,(R u71 Z332 71)⟩,⟨Z1212,(R Z5307 u117 117),Z1212,Z1212⟩,⟨Z2186,(R Z5646 u127 127),Z2186,Z2186⟩,⟨Z3331,(R Z6328 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z581 76),Z5000,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5378 u90 90) u117 117),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2401,Z5759,Z2401,Z2401⟩,⟨Z3569,Z6524,Z3569,Z3569⟩⟩,⟨⟨(R u48 Z773 48),(R (R Z5101 u84 84) u127 127),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1751,(R Z5460 u117 117),Z1751,Z1751⟩,⟨(R u116 Z2695 116),Z5978,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3823,Z6878,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4308 u90 90),(R Z7253 u28 28),(R (R Z190 u67 67) u84 84)⟩,⟨Z1088,(R Z5225 u93 93),Z1088,Z1088⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5581 u93 93) u117 117),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6194 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4937 u90 90),(R Z7578 u28 28),(R (R Z386 u80 80) u104 104)⟩,⟨(R u121 Z1276 121),(R Z5324 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u99 Z2232 99),Z5669,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3378,Z6368,Z3378,Z3378⟩⟩,⟨⟨Z618,Z5027,Z618,Z618⟩,⟨Z1579,(R (R Z5396 u90 90) u127 127),Z1579,Z1579⟩,⟨(R Z2453 u127 127),Z5793,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3661,Z6578,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z856 65),(R Z5121 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1794 99),Z5496,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6018,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3861,Z6901,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4069,(R Z6993 u28 28),(R u1 Z18 1)⟩,⟨Z924,(R Z5152 u84 84),Z924,Z924⟩,⟨(R u116 (R u99 Z1852 99) 116),(R Z5524 u93 93),(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨Z2837,(R Z6064 u28 28),Z2837,Z2837⟩⟩,⟨⟨Z288,(R (R Z4407 u93 93) u117 117),Z7367,Z288⟩,⟨(R u7 Z1143 7),Z5256,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2093 57),(R Z5604 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6248,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4960,(R Z7694 u28 28),(R Z462 u12 12)⟩,⟨Z1381,(R Z5346 u90 90),Z1381,Z1381⟩,⟨(R u76 Z2278 76),(R Z5703 u117 117),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3447,Z6436,Z3447,Z3447⟩⟩,⟨⟨(R u30 Z666 30),(R Z5063 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u1 Z1666 1),(R Z5422 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5832 u117 117),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3735,Z6708,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4200 u93 93),(R Z7069 u80 80),(R u1 Z39 1)⟩,⟨Z976,(R (R Z5188 u84 84) u117 117),Z976,Z976⟩,⟨Z1897,(R Z5542 u93 93),Z1897,Z1897⟩,⟨(R u116 Z2911 116),Z6118,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4605 u117 117),(R Z7453 u80 80),(R u7 Z315 7)⟩,⟨Z1187,Z5287,Z1187,Z1187⟩,⟨Z2145,(R Z5624 u127 127),Z2145,Z2145⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6300 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),Z4980,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u30 Z1455 30),(R Z5363 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2342,Z5730,Z2342,Z2342⟩,⟨Z3521,Z6482,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5080 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1731,Z5441,Z1731,Z1731⟩,⟨(R u116 (R u99 Z2645 99) 116),Z5954,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,⟨Z3784,(R Z6808 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z87,(R Z4275 u90 90),Z7141,Z87⟩,⟨(R Z1070 u93 93),(R (R Z5207 u90 90) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1972 u104 104),(R (R Z5562 u93 93) u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2955 121),Z6168,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4923 u93 93),(R Z7525 u28 28),(R u7 Z336 7)⟩,⟨Z1224,(R Z5311 u127 127),Z1224,Z1224⟩,⟨Z2196,(R Z5651 u127 127),Z2196,Z2196⟩,⟨Z3339,(R Z6340 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z588 76),Z5007,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1554,(R Z5382 u90 90),Z1554,Z1554⟩,⟨(R u48 Z2409 48),Z5777,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3579,(R Z6536 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5105 u84 84) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,Z5471,Z1755,Z1755⟩,⟨(R u116 Z2703 116),Z5986,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3827,(R Z6886 u80 80),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4319,Z7268,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5230 u93 93),Z1103,Z1103⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z5585 u93 93) u127 127),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3021 57),Z6202,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4941 u90 90),(R Z7591 u28 28),(R u1 Z398 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5328 u90 90) u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2242,Z5674,Z2242,Z2242⟩,⟨Z3385,Z6386,Z3385,Z3385⟩⟩,⟨⟨Z625,Z5034,Z625,Z625⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5406 u90 90),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u48 (R u40 Z2472 40) 48),(R Z5803 u117 117),(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨Z3670,Z6592,Z3670,Z3670⟩⟩,⟨⟨Z875,(R Z5127 u84 84),Z875,Z875⟩,⟨(R u99 Z1805 99),(R Z5507 u127 127),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u126 Z2809 126),Z6030,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3866,(R Z6922 u28 28),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R Z6934 u80 80),(R u1 Z4 1)⟩,⟨Z889,(R Z5136 u84 84),Z889,Z889⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5512 u93 93),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u126 Z2818 126),Z6040,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4380 u93 93),(R Z7298 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),Z5235,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u48 (R u40 Z2041 40) 48),Z5590,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u57 Z3032 57),Z6220,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4947 u90 90),Z7608,(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),(R (R Z5334 u90 90) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u48 Z2248 48),Z5681,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3415,Z6402,Z3415,Z3415⟩⟩,⟨⟨(R Z649 u93 93),(R Z5046 u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1606,(R (R Z5411 u90 90) u127 127),Z1606,Z1606⟩,⟨(R u57 Z2515 57),(R Z5812 u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3696,Z6614,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4121 u84 84),Z7005,(R u65 Z28 65)⟩,⟨Z941,(R (R Z5161 u84 84) u117 117),Z941,Z941⟩,⟨(R u116 Z1860 116),(R Z5530 u93 93),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2850,Z6086,Z2850,Z2850⟩⟩,⟨⟨Z293,(R Z4416 u93 93),(R Z7400 u80 80),Z293⟩,⟨(R u71 Z1158 71),(R Z5264 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),Z5611,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u116 Z3117 116),Z6262,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4968 u93 93),(R Z7745 u28 28),(R u76 Z479 76)⟩,⟨Z1391,(R (R Z5351 u90 90) u127 127),Z1391,Z1391⟩,⟨(R Z2289 u112 112),Z5712,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3489,Z6450,Z3489,Z3489⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5069 u84 84) u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5428 u93 93),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u116 Z2598 116),(R Z5837 u127 127),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3756,(R Z6733 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4239 u117 117),Z7083,(R u1 Z45 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5195 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1921 u117 117),(R Z5549 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2941 57),Z6128,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4905 u84 84) u90 90),(R Z7476 u80 80),(R u71 Z321 71)⟩,⟨Z1200,Z5300,Z1200,Z1200⟩,⟨(R (R Z2162 u46 46) u58 58),Z5630,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3319,(R (R Z6310 u28 28) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z535,(R Z4987 u117 117),Z535,Z535⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5369 u90 90) u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2380 126),(R Z5747 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3545,Z6500,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5086 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1740,Z5446,Z1740,Z1740⟩,⟨(R u99 Z2651 99),Z5964,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3801,Z6835,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4291 u90 90),Z7185,(R Z162 u12 12)⟩,⟨Z1076,Z5217,Z1076,Z1076⟩,⟨Z1977,(R Z5574 u93 93),Z1977,Z1977⟩,⟨(R u121 Z2960 121),Z6180,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4929,Z7535,(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1233 u84 84),(R Z5316 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u99 Z2217 99),Z5658,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3355,Z6354,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z596 76),Z5015,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1564,(R Z5388 u90 90),Z1564,Z1564⟩,⟨Z2438,(R Z5784 u117 117),Z2438,Z2438⟩,⟨Z3611,(R Z6554 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5112 u84 84) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1760,(R Z5480 u127 127),Z1760,Z1760⟩,⟨(R u116 (R Z2715 u84 84) 116),Z5996,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,⟨Z3835,(R Z6891 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3886,(R Z6949 u28 28),(R u1 Z10 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5142 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u40 Z1831 40),(R (R Z5517 u93 93) u117 117),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2828,Z6048,Z2828,Z2828⟩⟩,⟨⟨Z268,(R Z4388 u93 93),Z7316,Z268⟩,⟨(R Z1128 u94 94),(R Z5243 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z5595,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u121 Z3047 121),Z6232,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4951 u90 90) u127 127),Z7654,(R u65 Z428 65)⟩,⟨Z1372,(R (R Z5338 u90 90) u93 93),Z1372,Z1372⟩,⟨Z2256,Z5685,Z2256,Z2256⟩,⟨Z3425,(R Z6410 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z653,(R Z5056 u127 127),Z653,Z653⟩,⟨Z1637,(R Z5415 u90 90),Z1637,Z1637⟩,⟨(R u121 Z2542 121),(R Z5816 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3712,Z6660,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4131 u84 84),Z7055,(R u65 Z32 65)⟩,⟨Z958,(R Z5169 u84 84),Z958,Z958⟩,⟨Z1877,(R Z5534 u93 93),Z1877,Z1877⟩,⟨(R Z2874 u117 117),Z6100,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z297,Z4440,(R Z7412 u80 80),Z297⟩,⟨(R u71 Z1167 71),Z5268,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z5615,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3198 126),Z6278,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z493,(R Z4973 u93 93),(R Z7767 u28 28),Z493⟩,⟨Z1427,(R Z5355 u90 90),Z1427,Z1427⟩,⟨(R (R Z2316 u46 46) u61 61),Z5719,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3501,Z6460,Z3501,Z3501⟩⟩,⟨⟨Z705,(R (R Z5073 u84 84) u90 90),Z705,Z705⟩,⟨Z1712,Z5433,Z1712,Z1712⟩,⟨Z2611,(R Z5861 u127 127),Z2611,Z2611⟩,⟨Z3763,(R Z6780 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4260 u90 90) u93 93),(R Z7097 u28 28),(R u65 Z65 65)⟩,⟨Z1032,(R Z5199 u90 90),Z1032,Z1032⟩,⟨(R u40 Z1928 40),(R Z5554 u93 93),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6138,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4912 u84 84),Z7497,(R u71 Z326 71)⟩,⟨Z1206,Z5304,Z1206,Z1206⟩,⟨Z2180,(R Z5643 u117 117),Z2180,Z2180⟩,⟨Z3323,(R Z6318 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z575 76),Z4991,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5373 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2393 126),(R Z5752 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3550,Z6512,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z751 71),(R Z5091 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,(R Z5453 u127 127),Z1746,Z1746⟩,⟨(R u99 Z2659 99),(R Z5972 u80 80),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3808,(R Z6845 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4300 u90 90) u117 117),(R Z7217 u28 28),(R Z166 u12 12)⟩,⟨(R u30 Z1081 30),(R Z5222 u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1992 7),(R Z5578 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2964 121),Z6188,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4934,(R Z7568 u28 28),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),(R Z5321 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u99 Z2224 99),Z5663,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3373,(R Z6362 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z606,Z5023,Z606,Z606⟩,⟨Z1574,(R (R Z5393 u90 90) u117 117),Z1574,Z1574⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z5788 u127 127),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3635,(R Z6566 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z851 65),(R Z5116 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1764,Z5486,Z1764,Z1764⟩,⟨Z2731,Z6008,Z2731,Z2731⟩,⟨Z3858,Z6897,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4060 u90 90),(R Z6972 u28 28),(R u1 Z15 1)⟩,⟨Z917,(R (R Z5147 u84 84) u127 127),Z917,Z917⟩,⟨(R u99 Z1846 99),(R Z5521 u93 93),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2833,Z6058,Z2833,Z2833⟩⟩,⟨⟨Z273,(R Z4399 u93 93),(R Z7354 u28 28),Z273⟩,⟨(R u7 Z1137 7),Z5248,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,Z5600,Z2083,Z2083⟩,⟨(R u121 Z3060 121),Z6240,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z440,Z4955,Z7686,Z440⟩,⟨Z1377,(R Z5342 u90 90),Z1377,Z1377⟩,⟨(R u76 Z2272 76),Z5699,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3443,Z6426,Z3443,Z3443⟩⟩,⟨⟨(R u30 Z658 30),(R Z5060 u84 84),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5419 u93 93),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2560,(R Z5828 u117 117),Z2560,Z2560⟩,⟨Z3719,Z6692,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4191 u90 90),Z7059,(R u1 Z36 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5182 u84 84) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1893,(R Z5539 u93 93),Z1893,Z1893⟩,⟨Z2878,(R Z6112 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z308 7),(R Z4539 u117 117),(R (R Z7445 u28 28) u80 80),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),(R Z5276 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2131,(R Z5621 u117 117),Z2131,Z2131⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6294 u80 80),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4977 u93 93),Z7795,(R Z518 u12 12)⟩,⟨(R u30 Z1449 30),(R Z5360 u90 90),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2325,Z5727,Z2325,Z2325⟩,⟨Z3512,Z6472,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5077 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,Z5438,Z1724,Z1724⟩,⟨(R (R Z2637 u35 35) u52 52),(R Z5869 u117 117),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,⟨Z3780,(R Z6796 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4269 u90 90),(R Z7129 u28 28),(R u65 Z69 65)⟩,⟨Z1046,(R (R Z5204 u90 90) u117 117),Z1046,Z1046⟩,⟨Z1957,(R (R Z5558 u93 93) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2952 121),Z6156,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4920 u84 84) u127 127),(R Z7512 u28 28),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1217,(R Z5308 u117 117),Z1217,Z1217⟩,⟨Z2187,(R Z5647 u117 117),Z2187,Z2187⟩,⟨Z3333,(R Z6334 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z582 76),(R Z5001 u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5379 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u48 Z2402 48),(R Z5760 u127 127),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3570,Z6530,Z3570,Z3570⟩⟩,⟨⟨(R u48 Z774 48),(R (R Z5102 u84 84) u93 93),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1752,Z5462,Z1752,Z1752⟩,⟨(R u116 Z2697 116),Z5980,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3824,Z6880,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4311 u90 90) u127 127),(R Z7254 u28 28),Z194⟩,⟨(R u30 Z1090 30),(R Z5226 u93 93),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2018 71),(R (R Z5582 u93 93) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,(R Z6196 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z387,(R (R Z4938 u90 90) u93 93),Z7584,Z387⟩,⟨(R u121 Z1277 121),(R Z5325 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u99 Z2233 99),Z5670,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3380,Z6370,Z3380,Z3380⟩⟩,⟨⟨Z620,(R Z5028 u127 127),Z620,Z620⟩,⟨Z1584,(R Z5403 u90 90),Z1584,Z1584⟩,⟨(R u48 (R u40 Z2459 40) 48),Z5794,(R u48 (R u40 Z2459 40) 48),(R u48 (R u40 Z2459 40) 48)⟩,⟨Z3663,Z6580,Z3663,Z3663⟩⟩,⟨⟨Z859,(R (R Z5123 u84 84) u117 117),Z859,Z859⟩,⟨(R u99 Z1796 99),(R Z5498 u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6020,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3862,Z6918,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4080,(R Z6995 u28 28),(R u65 Z20 65)⟩,⟨Z926,(R (R Z5153 u84 84) u117 117),Z926,Z926⟩,⟨(R u99 Z1853 99),(R Z5526 u93 93),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2839,Z6068,Z2839,Z2839⟩⟩,⟨⟨Z289,(R (R Z4408 u93 93) u117 117),Z7384,Z289⟩,⟨(R u7 Z1145 7),(R Z5257 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z5605,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6252,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4962 u117 117),(R Z7733 u28 28),(R u76 Z467 76)⟩,⟨Z1384,(R Z5347 u90 90),Z1384,Z1384⟩,⟨Z2282,(R (R Z5704 u117 117) u127 127),Z2282,Z2282⟩,⟨Z3469,Z6438,Z3469,Z3469⟩⟩,⟨⟨Z683,(R Z5064 u84 84),Z683,Z683⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5423 u93 93),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5833 u117 117),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3737,Z6713,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4211,(R Z7070 u80 80),(R u1 Z40 1)⟩,⟨Z982,(R (R (R Z5189 u84 84) u117 117) u127 127),Z982,Z982⟩,⟨Z1899,(R Z5543 u93 93),Z1899,Z1899⟩,⟨(R u116 Z2917 116),Z6120,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4607 u117 117),(R Z7457 u80 80),(R u7 Z316 7)⟩,⟨Z1191,(R Z5288 u117 117),Z1191,Z1191⟩,⟨Z2151,Z5626,Z2151,Z2151⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6302 u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z523 76),Z4981,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1458,(R Z5364 u90 90),Z1458,Z1458⟩,⟨Z2344,(R Z5731 u127 127),Z2344,Z2344⟩,⟨Z3522,Z6484,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5082 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1732,(R Z5442 u127 127),Z1732,Z1732⟩,⟨(R u116 Z2646 116),Z5956,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3786,Z6814,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4276 u90 90),Z7160,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5208 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1973 u104 104),(R Z5563 u93 93),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2956 121),Z6172,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4924,(R Z7527 u28 28),(R u7 Z337 7)⟩,⟨Z1228,(R Z5312 u127 127),Z1228,Z1228⟩,⟨(R Z2210 u35 35),(R Z5652 u127 127),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3341,(R Z6346 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z592 76),(R Z5008 u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1555,(R Z5384 u90 90),Z1555,Z1555⟩,⟨(R u48 Z2411 48),(R Z5779 u117 117),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3591,(R Z6538 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5107 u84 84) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R Z5472 u127 127),Z1756,Z1756⟩,⟨(R u116 Z2704 116),Z5988,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3828,Z6887,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4364,(R Z7293 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R (R Z5231 u93 93) u117 117),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R (R Z5586 u93 93) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),Z6204,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4942 u90 90),(R Z7593 u28 28),(R u1 Z404 1)⟩,⟨Z1341,(R (R Z5329 u90 90) u93 93),Z1341,Z1341⟩,⟨(R u48 Z2243 48),(R Z5676 u117 117),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3386,Z6390,Z3386,Z3386⟩⟩,⟨⟨Z629,(R Z5035 u127 127),Z629,Z629⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5407 u90 90) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z5804,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3672,Z6598,Z3672,Z3672⟩⟩,⟨⟨Z877,(R Z5128 u84 84),Z877,Z877⟩,⟨(R u99 Z1808 99),(R Z5508 u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u126 Z2812 126),Z6032,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3868,Z6923,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R (R Z6936 u28 28) u80 80),(R u1 Z5 1)⟩,⟨Z897,(R Z5138 u84 84),Z897,Z897⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5513 u93 93),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2825,(R Z6042 u80 80),Z2825,Z2825⟩⟩,⟨⟨Z247,(R Z4383 u93 93),(R Z7303 u80 80),Z247⟩,⟨(R Z1124 u94 94),Z5236,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u40 Z2042 40),Z5592,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u57 Z3033 57),Z6222,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4948 u90 90) u117 117),Z7627,(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),(R (R Z5335 u90 90) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2250,Z5682,Z2250,Z2250⟩,⟨Z3417,Z6404,Z3417,Z3417⟩⟩,⟨⟨(R Z650 u93 93),(R Z5050 u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u30 Z1608 30),(R (R Z5412 u90 90) u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u57 Z2518 57),(R (R Z5813 u117 117) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,Z6626,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4123 u84 84),Z7024,(R u65 Z29 65)⟩,⟨Z942,(R Z5163 u84 84),Z942,Z942⟩,⟨(R u116 Z1864 116),(R (R Z5531 u93 93) u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2851,Z6090,Z2851,Z2851⟩⟩,⟨⟨Z294,(R (R Z4419 u93 93) u127 127),(R (R Z7401 u28 28) u80 80),Z294⟩,⟨(R u71 Z1161 71),Z5265,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z5612,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3120 u128 128),Z6264,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4969 u93 93),(R Z7747 u28 28),(R u76 Z481 76)⟩,⟨Z1392,(R Z5352 u90 90),Z1392,Z1392⟩,⟨Z2295,Z5714,Z2295,Z2295⟩,⟨Z3491,Z6452,Z3491,Z3491⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5070 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5429 u93 93),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u116 Z2599 116),(R Z5853 u117 117),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3759,(R Z6764 u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4252 u127 127),(R Z7085 u28 28),(R u65 Z62 65)⟩,⟨Z1023,(R Z5196 u90 90),Z1023,Z1023⟩,⟨(R Z1923 u117 117),(R (R Z5550 u93 93) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2945 57),(R Z6130 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4907 u84 84) u93 93),Z7489,(R u71 Z322 71)⟩,⟨Z1201,Z5301,Z1201,Z1201⟩,⟨Z2167,(R Z5631 u127 127),Z2167,Z2167⟩,⟨Z3320,(R (R Z6312 u28 28) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z538,Z4988,Z538,Z538⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5370 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2382 126),(R Z5748 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3546,Z6502,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,Z5449,Z1741,Z1741⟩,⟨(R u99 Z2655 99),Z5966,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3803,(R Z6840 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4295 u90 90),Z7203,(R Z163 u12 12)⟩,⟨Z1077,(R Z5218 u117 117),Z1077,Z1077⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5575 u93 93),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u121 Z2961 121),Z6182,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4931,Z7553,(R u7 Z342 7)⟩,⟨(R Z1234 u84 84),(R Z5317 u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u99 Z2220 99),(R Z5659 u117 117),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3357,Z6356,Z3357,Z3357⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5018,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1566,(R (R Z5389 u90 90) u127 127),Z1566,Z1566⟩,⟨Z2440,(R (R Z5785 u117 117) u127 127),Z2440,Z2440⟩,⟨Z3613,(R Z6556 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5113 u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,Z5482,Z1761,Z1761⟩,⟨(R u116 (R Z2716 u84 84) 116),Z5998,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3837,Z6892,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4056,Z6955,(R u1 Z11 1)⟩,⟨(R Z913 u84 84),(R (R Z5144 u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1833,(R Z5518 u93 93),Z1833,Z1833⟩,⟨Z2829,Z6050,Z2829,Z2829⟩⟩,⟨⟨Z269,(R Z4391 u93 93),(R Z7322 u28 28),Z269⟩,⟨Z1129,Z5244,Z1129,Z1129⟩,⟨(R u40 Z2049 40),Z5596,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u121 Z3048 121),(R Z6234 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4952 u93 93),Z7657,(R u65 Z430 65)⟩,⟨Z1373,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1373,Z1373⟩,⟨(R u48 Z2259 48),(R Z5686 u127 127),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3427,(R Z6412 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z654,(R (R Z5057 u84 84) u90 90),Z654,Z654⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5416 u90 90) u127 127),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u121 Z2547 121),Z5823,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3713,Z6664,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4145 u84 84),Z7056,(R u65 Z33 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z5171 u84 84) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1879,(R Z5536 u93 93),Z1879,Z1879⟩,⟨(R (R Z2875 u117 117) u127 127),Z6104,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z298,(R Z4453 u117 117),(R (R Z7413 u28 28) u80 80),Z298⟩,⟨(R u71 Z1169 71),Z5271,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),(R Z5616 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3204 126),Z6280,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4974 u93 93),Z7772,(R Z514 u12 12)⟩,⟨(R u76 Z1430 76),(R Z5357 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5722,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3503,Z6462,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1718,Z5434,Z1718,Z1718⟩,⟨Z2613,(R Z5864 u117 117),Z2613,Z2613⟩,⟨Z3775,(R Z6782 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4261 u90 90),Z7114,(R u65 Z66 65)⟩,⟨Z1038,(R Z5200 u90 90),Z1038,Z1038⟩,⟨(R u40 Z1937 40),(R (R Z5555 u93 93) u117 117),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2949 121),Z6146,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4915 u84 84),(R Z7502 u28 28),(R u71 Z330 71)⟩,⟨Z1207,Z5305,Z1207,Z1207⟩,⟨Z2183,Z5644,Z2183,Z2183⟩,⟨Z3324,(R Z6320 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z576 76),Z4997,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5376 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2394 126),Z5755,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3564,Z6518,Z3564,Z3564⟩⟩,⟨⟨(R Z754 u80 80),(R Z5094 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1749,Z5455,Z1749,Z1749⟩,⟨(R u116 Z2693 116),Z5974,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3809,(R Z6847 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4303 u90 90),Z7232,(R u76 Z182 76)⟩,⟨Z1082,(R Z5223 u93 93),Z1082,Z1082⟩,⟨(R u7 Z1993 7),(R Z5579 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6190,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4935,Z7572,(R u71 Z363 71)⟩,⟨(R u57 Z1250 57),(R Z5322 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u99 Z2226 99),Z5667,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3375,(R Z6364 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z609,(R Z5025 u117 117),Z609,Z609⟩,⟨Z1577,(R Z5394 u90 90),Z1577,Z1577⟩,⟨(R (R Z2451 u112 112) u127 127),Z5790,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3656,(R Z6568 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z853 65),(R Z5117 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1792 99),(R Z5487 u127 127),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2735,Z6014,Z2735,Z2735⟩,⟨Z3859,Z6898,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4067 u93 93),Z6979,(R u1 Z16 1)⟩,⟨Z919,(R Z5148 u84 84),Z919,Z919⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z5522 u93 93),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨Z2834,Z6060,Z2834,Z2834⟩⟩,⟨⟨Z286,(R Z4403 u93 93),(R Z7358 u28 28),Z286⟩,⟨(R u7 Z1139 7),Z5249,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),Z5602,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3069 u127 127),Z6242,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z459,Z4957,(R Z7689 u28 28),Z459⟩,⟨Z1378,(R Z5343 u90 90),Z1378,Z1378⟩,⟨Z2276,(R Z5701 u127 127),Z2276,Z2276⟩,⟨Z3445,Z6428,Z3445,Z3445⟩⟩,⟨⟨Z663,(R Z5061 u84 84),Z663,Z663⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5420 u93 93),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5829,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3722,Z6698,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4192 u90 90),Z7064,(R u1 Z37 1)⟩,⟨Z971,(R (R Z5183 u84 84) u117 117),Z971,Z971⟩,⟨Z1894,(R Z5540 u93 93),Z1894,Z1894⟩,⟨(R u40 Z2888 40),Z6114,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u7 Z309 7),Z4555,(R (R Z7449 u28 28) u80 80),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),Z5279,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z5622,Z2136,Z2136⟩,⟨Z3231,(R Z6296 u80 80),Z3231,Z3231⟩⟩,⟨⟨Z519,(R (R Z4978 u93 93) u127 127),Z7812,Z519⟩,⟨(R u30 Z1450 30),(R Z5361 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2334,(R Z5728 u117 117),Z2334,Z2334⟩,⟨Z3517,Z6478,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5078 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,(R Z5439 u117 117),Z1726,Z1726⟩,⟨(R u116 (R u99 Z2642 99) 116),(R (R Z5871 u117 117) u127 127),(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,⟨Z3782,Z6797,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4271 u90 90),(R Z7133 u28 28),(R u65 Z70 65)⟩,⟨Z1047,(R Z5205 u90 90),Z1047,Z1047⟩,⟨Z1959,(R Z5560 u93 93),Z1959,Z1959⟩,⟨(R u121 Z2953 121),Z6160,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z334,(R Z4921 u90 90),Z7518,Z334⟩,⟨Z1222,(R (R Z5309 u117 117) u127 127),Z1222,Z1222⟩,⟨Z2188,(R Z5648 u117 117),Z2188,Z2188⟩,⟨Z3335,(R Z6336 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z586 76),Z5004,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u30 Z1521 30),(R Z5380 u90 90),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u48 Z2404 48),(R Z5764 u117 117),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3572,Z6532,Z3572,Z3572⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5103 u84 84) u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1753,(R Z5463 u127 127),Z1753,Z1753⟩,⟨(R u116 Z2698 116),Z5982,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3825,Z6884,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4313 u93 93),Z7261,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1093 30),(R Z5227 u93 93),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u71 Z2019 71),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3019 57),Z6198,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4939 u90 90),(R Z7588 u28 28),(R u1 Z389 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5326 u90 90) u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u99 Z2235 99),(R Z5671 u127 127),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3382,Z6378,Z3382,Z3382⟩⟩,⟨⟨Z621,(R Z5032 u117 117),Z621,Z621⟩,⟨Z1585,(R (R Z5404 u90 90) u117 117),Z1585,Z1585⟩,⟨(R u48 Z2461 48),(R Z5795 u127 127),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3665,Z6586,Z3665,Z3665⟩⟩,⟨⟨Z864,(R Z5124 u84 84),Z864,Z864⟩,⟨(R u99 Z1797 99),(R Z5502 u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6026,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3863,Z6919,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4092,(R Z6997 u28 28),(R u65 Z21 65)⟩,⟨Z935,(R Z5155 u84 84),Z935,Z935⟩,⟨(R u116 (R u99 Z1854 99) 116),(R Z5527 u93 93),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨Z2842,Z6070,Z2842,Z2842⟩⟩,⟨⟨Z290,(R Z4411 u93 93),Z7385,Z290⟩,⟨(R u7 Z1146 7),Z5258,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2099 57),Z5606,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6254 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4965 u127 127),(R Z7737 u28 28),(R u76 Z470 76)⟩,⟨Z1388,(R (R Z5348 u90 90) u117 117),Z1388,Z1388⟩,⟨(R u76 Z2283 76),Z5705,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3470,Z6440,Z3470,Z3470⟩⟩,⟨⟨Z687,(R Z5065 u84 84),Z687,Z687⟩,⟨(R u65 Z1692 65),(R Z5425 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5834 u117 117) u127 127),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3738,Z6715,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4221,(R (R Z7072 u28 28) u80 80),(R u1 Z41 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5191 u84 84) u127 127),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1902,(R Z5546 u93 93),Z1902,Z1902⟩,⟨(R (R Z2928 u104 104) u128 128),Z6122,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4713 u117 117),(R Z7458 u80 80),(R u7 Z317 7)⟩,⟨Z1193,Z5290,Z1193,Z1193⟩,⟨(R (R Z2157 u46 46) u58 58),Z5627,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6304 u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),Z4983,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1461,(R Z5365 u90 90),Z1461,Z1461⟩,⟨Z2345,Z5738,Z2345,Z2345⟩,⟨Z3524,Z6490,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5083 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1734,Z5443,Z1734,Z1734⟩,⟨(R u116 (R u99 Z2647 99) 116),Z5958,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,⟨Z3787,Z6818,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4279 u90 90),Z7169,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5209,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1974 u104 104),(R Z5564 u93 93),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2957 121),(R Z6174 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4925,(R Z7528 u28 28),(R u40 (R u7 Z338 7) 40)⟩,⟨(R Z1229 u84 84),(R (R Z5313 u90 90) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2212,Z5653,Z2212,Z2212⟩,⟨Z3351,(R Z6348 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5009,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1557,(R Z5385 u90 90),Z1557,Z1557⟩,⟨Z2413,Z5780,Z2413,Z2413⟩,⟨Z3598,(R Z6540 u28 28),Z3598,Z3598⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5109 u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,Z5473,Z1757,Z1757⟩,⟨(R u116 Z2706 116),(R Z5990 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3829,Z6888,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4371 u93 93),(R Z7294 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R Z5232 u93 93),Z1108,Z1108⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5587,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u57 Z3029 57),Z6210,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4943 u90 90),(R Z7594 u28 28),(R u1 Z405 1)⟩,⟨Z1355,(R (R Z5330 u90 90) u93 93),Z1355,Z1355⟩,⟨Z2244,Z5677,Z2244,Z2244⟩,⟨Z3388,Z6392,Z3388,Z3388⟩⟩,⟨⟨Z632,(R Z5043 u117 117),Z632,Z632⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5408 u90 90) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2507,Z5805,Z2507,Z2507⟩,⟨Z3677,Z6600,Z3677,Z3677⟩⟩,⟨⟨Z879,(R Z5129 u84 84),Z879,Z879⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5509 u93 93),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u126 Z2813 126),Z6034,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3875,Z6928,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3884,(R Z6937 u80 80),(R u1 Z6 1)⟩,⟨Z909,(R Z5139 u84 84),Z909,Z909⟩,⟨Z1818,(R Z5515 u93 93),Z1818,Z1818⟩,⟨Z2826,(R Z6044 u80 80),Z2826,Z2826⟩⟩,⟨⟨Z259,(R Z4384 u93 93),Z7308,Z259⟩,⟨(R Z1126 u94 94),Z5239,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5593,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u57 Z3034 57),Z6224,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4949 u90 90),Z7631,(R u65 Z424 65)⟩,⟨Z1369,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1369,Z1369⟩,⟨(R u48 Z2253 48),(R Z5683 u117 117),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3422,Z6406,Z3422,Z3422⟩⟩,⟨⟨(R Z651 u93 93),(R Z5051 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u30 Z1609 30),(R (R Z5413 u90 90) u117 117),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u121 Z2535 121),Z5814,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3708,Z6628,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4124 u84 84),Z7037,(R u65 Z30 65)⟩,⟨Z943,(R (R Z5164 u84 84) u127 127),Z943,Z943⟩,⟨Z1871,(R Z5532 u93 93),Z1871,Z1871⟩,⟨(R (R Z2872 u117 117) u127 127),Z6092,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z295,(R (R Z4420 u93 93) u127 127),(R Z7402 u80 80),Z295⟩,⟨(R u71 Z1163 71),Z5266,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),(R Z5613 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6270,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z484,(R Z4970 u93 93),(R Z7763 u28 28),Z484⟩,⟨Z1393,(R Z5353 u90 90),Z1393,Z1393⟩,⟨Z2306,Z5715,Z2306,Z2306⟩,⟨Z3498,(R Z6454 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z703 u94 94),(R Z5071 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5430 u93 93) u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u116 Z2602 116),Z5854,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3760,(R Z6769 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4256 u90 90),Z7086,(R u65 Z63 65)⟩,⟨Z1025,(R Z5197 u90 90),Z1025,Z1025⟩,⟨Z1924,(R Z5551 u93 93),Z1924,Z1924⟩,⟨(R u57 Z2946 57),Z6134,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4908 u84 84),(R Z7491 u28 28),(R u71 Z324 71)⟩,⟨Z1203,(R Z5302 u127 127),Z1203,Z1203⟩,⟨Z2171,Z5640,Z2171,Z2171⟩,⟨Z3321,(R Z6314 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R Z545 u67 67),Z4989,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5371 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2384 126),(R (R Z5749 u117 117) u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3547,Z6504,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5088 u84 84) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,(R Z5450 u117 117),Z1743,Z1743⟩,⟨(R u99 Z2656 99),Z5968,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3805,(R Z6842 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4297 u90 90) u117 117),(R Z7205 u28 28),Z164⟩,⟨(R u30 Z1078 30),Z5219,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5576 u93 93) u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z2962 121),Z6184,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4932,Z7561,(R u40 (R u7 Z343 7) 40)⟩,⟨Z1235,(R Z5318 u90 90),Z1235,Z1235⟩,⟨Z2222,Z5661,Z2222,Z2222⟩,⟨Z3359,Z6358,Z3359,Z3359⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5019,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1571,(R Z5391 u90 90),Z1571,Z1571⟩,⟨(R (R Z2448 u112 112) u127 127),Z5786,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3620,(R Z6558 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1762,(R Z5484 u117 117),Z1762,Z1762⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6000,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,⟨Z3840,Z6893,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4057 u90 90),(R Z6961 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5145 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u40 Z1836 40),(R Z5519 u93 93),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2830,Z6052,Z2830,Z2830⟩⟩,⟨⟨Z270,(R Z4392 u93 93),Z7339,Z270⟩,⟨(R u7 Z1132 7),Z5245,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5597 u127 127),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u121 Z3058 121),(R Z6236 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4953,Z7659,(R u65 Z431 65)⟩,⟨Z1375,(R Z5340 u90 90),Z1375,Z1375⟩,⟨Z2270,Z5696,Z2270,Z2270⟩,⟨Z3428,Z6416,Z3428,Z3428⟩⟩,⟨⟨(R u30 Z655 30),(R Z5058 u84 84),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5417 u90 90) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z5825,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3716,Z6672,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4147 u84 84),Z7057,(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5179 u84 84) u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1885,(R Z5537 u93 93),Z1885,Z1885⟩,⟨(R Z2876 u127 127),Z6108,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4467 u127 127),(R Z7430 u80 80),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),Z5272,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z5617,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3205 126),Z6284,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4975 u93 93) u117 117),Z7784,(R Z515 u12 12)⟩,⟨(R u76 Z1439 76),(R Z5358 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5723,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3505,Z6464,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5075 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1720,Z5435,Z1720,Z1720⟩,⟨(R (R Z2634 u35 35) u52 52),Z5866,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,⟨Z3776,(R (R Z6783 u28 28) u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4263 u90 90),Z7115,(R u65 Z67 65)⟩,⟨Z1041,(R Z5202 u90 90),Z1041,Z1041⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5556 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2950 121),Z6148,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4917 u84 84) u117 117),Z7503,(R u71 Z331 71)⟩,⟨Z1210,(R Z5306 u127 127),Z1210,Z1210⟩,⟨Z2185,Z5645,Z2185,Z2185⟩,⟨Z3326,(R Z6326 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z580 76),Z4999,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5377 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2396 u112 112),Z5758,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3568,Z6520,Z3568,Z3568⟩⟩,⟨⟨(R u48 Z762 48),(R Z5096 u84 84),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1750,Z5456,Z1750,Z1750⟩,⟨(R u116 Z2694 116),Z5976,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3821,Z6852,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4307 u90 90),(R Z7238 u28 28),(R u76 Z185 76)⟩,⟨(R u30 Z1087 30),(R Z5224 u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1997 7),(R (R Z5580 u93 93) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6192,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4936 u127 127),Z7574,(R u71 Z366 71)⟩,⟨(R u57 Z1251 57),(R (R Z5323 u90 90) u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u99 Z2230 99),(R Z5668 u117 117),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3376,Z6366,Z3376,Z3376⟩⟩,⟨⟨Z615,Z5026,Z615,Z615⟩,⟨Z1578,(R Z5395 u90 90),Z1578,Z1578⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z5792 u117 117),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3658,Z6572,Z3658,Z3658⟩⟩,⟨⟨(R u65 Z854 65),(R Z5119 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1793 99),(R Z5495 u117 117),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2738,Z6016,Z2738,Z2738⟩,⟨Z3860,Z6900,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4068 u93 93),(R Z6982 u28 28),(R u1 Z17 1)⟩,⟨Z922,(R Z5151 u84 84),Z922,Z922⟩,⟨(R u99 Z1848 99),(R Z5523 u93 93),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2836,(R Z6062 u28 28),Z2836,Z2836⟩⟩,⟨⟨Z287,(R (R Z4405 u93 93) u117 117),Z7366,Z287⟩,⟨(R u7 Z1141 7),Z5252,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z5603,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,Z6244,Z3071,Z3071⟩⟩,⟨⟨(R Z461 u12 12),Z4958,(R Z7693 u28 28),(R Z461 u12 12)⟩,⟨Z1379,(R Z5344 u90 90),Z1379,Z1379⟩,⟨(R u76 Z2277 76),(R Z5702 u117 117),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3446,Z6434,Z3446,Z3446⟩⟩,⟨⟨(R u30 Z664 30),(R Z5062 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1659,(R Z5421 u93 93),Z1659,Z1659⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5831 u127 127),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3733,Z6700,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4199 u93 93),(R Z7068 u80 80),(R u1 Z38 1)⟩,⟨Z973,(R (R Z5187 u84 84) u117 117),Z973,Z973⟩,⟨Z1895,(R (R Z5541 u93 93) u127 127),Z1895,Z1895⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6116,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4575 u117 117),(R (R Z7450 u28 28) u80 80),(R u7 Z314 7)⟩,⟨Z1182,(R Z5284 u127 127),Z1182,Z1182⟩,⟨Z2138,Z5623,Z2138,Z2138⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6298 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z520 76),Z4979,Z7837,(R u76 Z520 76)⟩,⟨(R u30 Z1452 30),(R (R Z5362 u90 90) u127 127),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2336,Z5729,Z2336,Z2336⟩,⟨Z3519,Z6480,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5079 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,Z5440,Z1729,Z1729⟩,⟨(R u116 Z2643 116),(R Z5872 u127 127),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3783,Z6802,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4272 u90 90),(R Z7134 u28 28),(R u65 Z71 65)⟩,⟨Z1049,(R Z5206 u90 90),Z1049,Z1049⟩,⟨(R Z1971 u104 104),(R Z5561 u93 93),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2954 121),Z6166,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4922,(R Z7523 u28 28),(R u7 Z335 7)⟩,⟨Z1223,Z5310,Z1223,Z1223⟩,⟨Z2189,(R (R Z5649 u117 117) u127 127),Z2189,Z2189⟩,⟨Z3337,(R Z6338 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z587 76),Z5006,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1553,(R (R Z5381 u90 90) u127 127),Z1553,Z1553⟩,⟨(R u48 Z2407 48),Z5776,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3575,(R Z6534 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z811,(R (R Z5104 u84 84) u93 93),Z811,Z811⟩,⟨Z1754,(R Z5469 u117 117),Z1754,Z1754⟩,⟨(R u116 Z2700 116),Z5984,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3826,Z6885,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4316 u93 93),Z7262,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1099 u54 54),(R Z5229 u93 93),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5584 u93 93),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3020 57),Z6200,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4940 u90 90),(R Z7589 u28 28),(R u1 Z392 1)⟩,⟨(R u30 Z1305 30),(R (R Z5327 u90 90) u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2238,Z5672,Z2238,Z2238⟩,⟨Z3384,Z6380,Z3384,Z3384⟩⟩,⟨⟨Z623,Z5033,Z623,Z623⟩,⟨(R Z1600 u93 93),(R Z5405 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u48 (R u40 Z2463 40) 48),Z5802,(R u48 (R u40 Z2463 40) 48),(R u48 (R u40 Z2463 40) 48)⟩,⟨Z3666,Z6588,Z3666,Z3666⟩⟩,⟨⟨Z868,(R (R Z5126 u84 84) u127 127),Z868,Z868⟩,⟨(R u99 Z1799 99),(R (R Z5505 u117 117) u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6028,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3864,Z6920,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4100,(R Z6998 u28 28),(R u65 Z22 65)⟩,⟨Z938,(R (R Z5156 u84 84) u127 127),Z938,Z938⟩,⟨(R u116 Z1858 116),(R (R Z5528 u93 93) u117 117),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2848,Z6078,Z2848,Z2848⟩⟩,⟨⟨Z291,(R Z4412 u93 93),(R Z7398 u80 80),Z291⟩,⟨(R u7 Z1148 7),Z5259,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2102 57),(R Z5607 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6256 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z473,(R Z4966 u93 93),(R Z7742 u28 28),Z473⟩,⟨Z1389,(R Z5349 u90 90),Z1389,Z1389⟩,⟨(R u76 Z2284 76),(R Z5706 u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3471,Z6446,Z3471,Z3471⟩⟩,⟨⟨Z696,(R Z5067 u84 84),Z696,Z696⟩,⟨(R u65 Z1694 65),(R Z5426 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2589 116),Z5835,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3739,(R Z6716 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4224,(R Z7073 u80 80),(R u1 Z42 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5193 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1919,(R (R Z5547 u93 93) u117 117),Z1919,Z1919⟩,⟨(R u57 Z2939 57),Z6124,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4715 u117 117),(R Z7464 u80 80),(R u71 Z318 71)⟩,⟨Z1195,(R Z5291 u127 127),Z1195,Z1195⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5628 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3317,(R Z6306 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z526 76),Z4985,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1473 u61 61),(R Z5367 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2346,Z5741,Z2346,Z2346⟩,⟨Z3525,Z6492,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1735,Z5444,Z1735,Z1735⟩,⟨(R u116 Z2648 116),Z5960,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3789,Z6825,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4283 u90 90),(R Z7173 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5210,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1975,(R (R Z5565 u93 93) u127 127),Z1975,Z1975⟩,⟨(R u121 Z2958 121),(R Z6176 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4926,(R Z7530 u28 28),(R u7 Z339 7)⟩,⟨(R Z1230 u84 84),(R Z5314 u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2213 u35 35),Z5654,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3352,Z6350,Z3352,Z3352⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5011 u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1558,(R (R Z5386 u90 90) u117 117),Z1558,Z1558⟩,⟨Z2417,(R Z5782 u127 127),Z2417,Z2417⟩,⟨Z3609,(R Z6546 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5110 u84 84) u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1758,Z5475,Z1758,Z1758⟩,⟨(R u116 Z2709 116),(R Z5992 u28 28),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3830,Z6889,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4375 u93 93),(R Z7295 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R Z5233 u93 93),Z1114,Z1114⟩,⟨(R u40 Z2036 40),Z5588,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u57 Z3030 57),Z6212,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4944 u90 90),(R Z7596 u28 28),(R u65 Z415 65)⟩,⟨Z1358,(R (R Z5331 u90 90) u93 93),Z1358,Z1358⟩,⟨Z2245,Z5678,Z2245,Z2245⟩,⟨Z3390,Z6398,Z3390,Z3390⟩⟩,⟨⟨(R Z646 u93 93),Z5044,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1604 u127 127),(R Z5409 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2509 57),(R Z5806 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3690,Z6606,Z3690,Z3690⟩⟩,⟨⟨Z882,(R Z5130 u84 84),Z882,Z882⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5510 u93 93),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u126 Z2815 126),Z6036,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3880,(R Z6932 u80 80),Z3880,Z3880⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41816 ok41816)
