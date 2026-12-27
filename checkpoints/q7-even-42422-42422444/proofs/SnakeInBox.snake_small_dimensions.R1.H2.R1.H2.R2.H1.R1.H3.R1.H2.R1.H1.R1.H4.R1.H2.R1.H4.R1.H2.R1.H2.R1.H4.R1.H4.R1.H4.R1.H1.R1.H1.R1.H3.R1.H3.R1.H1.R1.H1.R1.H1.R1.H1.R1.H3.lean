import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s22784 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412679151501408124952) (lf 155653) (lf 155653)) (node (lf 103915728511117) (lf 981886981804605498) (lf 103915728511117) (lf 103915728511117)) (node (lf 135254360342678) (lf 137999850209318) (lf 135254360342678) (lf 135254360342678)) (lf 3350935)) (node (node (lf 647199) (lf 109956263641116) (lf 647199) (lf 647199)) (node (lf 34638307581975) (lf 8412724213885960978504) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 1130525566220091472) (lf 1843297) (lf 1843297)) (lf 3359031)) (node (node (lf 48930482233353) (lf 900814491930394668) (lf 48930482233353) (lf 48930482233353)) (node (lf 13624713411) (lf 1053967664244621396) (lf 13624713411) (lf 13624713411)) (node (lf 1925227) (lf 936830093333495828) (lf 1925227) (lf 1925227)) (lf 3408241)) (node (node (lf 2617548835) (lf 864791189114060854) (lf 2617548835) (lf 2617548835)) (node (lf 128657491845314) (lf 1130525561388253192) (lf 128657491845314) (lf 128657491845314)) (node (lf 1859763) (lf 11812012080) (lf 1859763) (lf 1859763)) (lf 981868287690506264))) (node (node (node (lf 872488965) (lf 810742494416699420) (lf 872488965) (lf 872488965)) (node (lf 1958055) (lf 1008911876090331200) (lf 1958055) (lf 1958055)) (node (lf 66526426865737) (lf 1130514568956166192) (lf 66526426865737) (lf 66526426865737)) (lf 3244303)) (node (node (lf 1812127763) (lf 136347495530524) (lf 1812127763) (lf 1812127763)) (node (lf 1414164371814629402) (lf 117653516222540) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504023779) (lf 130851011411976) (lf 15504023779) (lf 15504023779)) (lf 3178821)) (node (node (lf 85231410240267290920763402) (lf 8634112148975479734316) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907571875973) (lf 8855446079352376918102) (lf 125907571875973) (lf 125907571875973)) (node (lf 1957999) (lf 765696604954247194) (lf 1957999) (lf 1957999)) (lf 3416479)) (node (node (lf 125906229436579) (lf 981884780365381686) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449747535) (lf 134700107087892) (lf 7449747535) (lf 7449747535)) (node (lf 16712130775) (lf 852038) (lf 16712130775) (lf 16712130775)) (lf 8412526029114077249560))) (node (node (node (lf 13221601413) (lf 1008905279020367900) (lf 13221601413) (lf 13221601413)) (node (lf 132504104607917) (lf 1026926276613275712) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107521051) (lf 16846143582) (lf 6107521051) (lf 6107521051)) (lf 3244315)) (node (node (lf 46732801187861) (lf 119855223881756) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564735) (lf 119855223881804) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 7453250294686092181516) (lf 125909316706469) (lf 125909316706469)) (lf 3244369)) (node (node (lf 2214830101) (lf 98961684267060) (lf 2214830101) (lf 2214830101)) (node (lf 48933166964805) (lf 1026943868799320160) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856913457) (lf 104464611000356) (lf 62129856913457) (lf 62129856913457)) (lf 131948911755271)) (node (node (lf 11879637157) (lf 1026920779055136822) (lf 11879637157) (lf 11879637157)) (node (lf 132506252353737) (lf 1130514567479771162) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056427) (lf 999903577189843006) (lf 2056427) (lf 2056427)) (lf 819738703521300504))) (node (node (node (lf 106507) (lf 864793387331960860) (lf 106507) (lf 106507)) (node (lf 6863008549520194945170) (lf 1026930672914825288) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 630813) (lf 138001863344196) (lf 630813) (lf 630813)) (lf 3244331)) (node (node (lf 118209782161559) (lf 136347898544156) (lf 118209782161559) (lf 118209782161559)) (node (lf 175926222913568) (lf 1035945568885194836) (lf 175926222913568) (lf 175926222913568)) (node (lf 135255904018658) (lf 738671709728833556) (lf 135255904018658) (lf 135255904018658)) (lf 3342687)) (node (node (lf 35736342749209) (lf 981883683269722164) (lf 35736342749209) (lf 35736342749209)) (node (lf 48933703852041) (lf 1117019159881777254) (lf 48933703852041) (lf 48933703852041)) (node (lf 811059) (lf 11140792358) (lf 811059) (lf 811059)) (lf 125351037075463)) (node (node (lf 15772000427) (lf 900822185693216826) (lf 15772000427) (lf 15772000427)) (node (lf 5704933445) (lf 16845668388) (lf 5704933445) (lf 5704933445)) (lf 1720444884563509310) (lf 900803496814116888)))) (node (node (node (node (lf 286739) (lf 963853891597418520) (lf 286739) (lf 286739)) (node (lf 8707655931444491223180) (lf 8634112156672061128762) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106603593) (lf 1130507971483648042) (lf 48934106603593) (lf 48934106603593)) (lf 3383707)) (node (node (lf 3288473613) (lf 1026930672914726940) (lf 3288473613) (lf 3288473613)) (node (lf 11437512780695877238806) (lf 8634103157169387765832) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510288929) (lf 16845176920) (lf 6510288929) (lf 6510288929)) (lf 3359035)) (node (node (lf 88520954912905) (lf 963864884029325356) (lf 88520954912905) (lf 88520954912905)) (node (lf 15235375299) (lf 1053968763756265556) (lf 15235375299) (lf 15235375299)) (node (lf 1630361895557480490) (lf 7010501420816051503126) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3359091)) (node (node (lf 11208532131) (lf 8486367065097252634678) (lf 11208532131) (lf 11208532131)) (node (lf 128657491845314) (lf 1130493675819008012) (lf 128657491845314) (lf 128657491845314)) (node (lf 2007269) (lf 96762929397808) (lf 2007269) (lf 2007269)) (lf 1116976278524887064))) (node (node (node (lf 1409392645) (lf 94563637493788) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446957) (lf 963875879145603136) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287234073) (lf 1130534360165761072) (lf 53332287234073) (lf 53332287234073)) (lf 3178773)) (node (node (lf 14161191059) (lf 123151745450012) (lf 14161191059) (lf 14161191059)) (node (lf 103916399583387) (lf 126450682986572) (lf 103916399583387) (lf 103916399583387)) (node (lf 15772475619) (lf 855758701897170952) (lf 15772475619) (lf 15772475619)) (lf 3162439)) (node (node (lf 120409073868947) (lf 8855491092258906521644) (lf 120409073868947) (lf 120409073868947)) (node (lf 125357547602052) (lf 1035945570495938646) (lf 125357547602052) (lf 125357547602052)) (node (lf 69826572574799) (lf 8781505947684724785178) (lf 69826572574799) (lf 69826572574799)) (lf 3441023)) (node (node (lf 15369412773) (lf 1053942375477051446) (lf 15369412773) (lf 15369412773)) (node (lf 6375989319) (lf 1130534358286712852) (lf 6375989319) (lf 6375989319)) (node (lf 16577650871) (lf 13959364688) (lf 16577650871) (lf 16577650871)) (lf 810731504266543128))) (node (node (node (lf 73735) (lf 1116991671687872540) (lf 73735) (lf 73735)) (node (lf 3557187619) (lf 109956800544840) (lf 3557187619) (lf 3557187619)) (node (lf 1126021967331868826) (lf 16846274670) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3211553)) (node (node (lf 99516071190675) (lf 1117015860944044060) (lf 99516071190675) (lf 99516071190675)) (node (lf 69823350956063) (lf 1117015860944044108) (lf 69823350956063) (lf 69823350956063)) (node (lf 9003074083391570215076) (lf 792710507210866700) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277139)) (node (node (lf 2214846487) (lf 1053941275965358132) (lf 2214846487) (lf 2214846487)) (node (lf 57729796874311) (lf 1117015861346893920) (lf 57729796874311) (lf 57729796874311)) (node (lf 1657386792662138928) (lf 8191210142822503530532) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 98961147199499)) (node (node (lf 96768164659336) (lf 9150666024534118629430) (lf 96768164659336) (lf 96768164659336)) (node (lf 16107962577) (lf 1130494776672829472) (lf 16107962577) (lf 16107962577)) (node (lf 2056429) (lf 107758045675588) (lf 2056429) (lf 2056429)) (lf 7896044216647034552344))) (node (node (node (lf 1155085) (lf 1008908577555300380) (lf 1155085) (lf 1155085)) (node (lf 1387137825643986964) (lf 1117002666804412488) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701915) (lf 138002668585030) (lf 69825498701915) (lf 69825498701915)) (lf 3440941)) (node (node (lf 963870386017198226) (lf 7084387488397454164012) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 141300197630113) (lf 117656200593492) (lf 141300197630113) (lf 141300197630113)) (node (lf 135255904018598) (lf 765693307493105684) (lf 135255904018598) (lf 135255904018598)) (lf 3457381)) (node (node (lf 35736342700049) (lf 9150611980239078457396) (lf 35736342700049) (lf 35736342700049)) (node (lf 114362699776136) (lf 1130480481410842632) (lf 114362699776136) (lf 114362699776136)) (node (lf 2056437) (lf 8781505954281794551846) (lf 2056437) (lf 2056437)) (lf 125351037140999)) (node (node (lf 1053944578930204834) (lf 1053944574500241466) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 48933972254741) (lf 1130534359360454692) (lf 48933972254741) (lf 48933972254741)) (lf 17248952545) (lf 1035911484024651800)))) (node (node (node (node (lf 1204357) (lf 8486529178191163850776) (lf 1204357) (lf 1204357)) (node (lf 1450155) (lf 1053944575842664506) (lf 1450155) (lf 1450155)) (node (lf 66526963769431) (lf 138000118513706) (lf 66526963769431) (lf 66526963769431)) (lf 3260681)) (node (node (lf 5435957257) (lf 5637767196) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974220161190) (lf 8855473093253559795784) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 140752589668560) (lf 81372987424776) (lf 140752589668560) (lf 140752589668560)) (lf 3277119)) (node (node (lf 84122707067016) (lf 1116987273641623596) (lf 84122707067016) (lf 84122707067016)) (node (lf 55530505183301) (lf 1080992560946430036) (lf 55530505183301) (lf 55530505183301)) (node (lf 9224435015574619766954) (lf 792716003695263766) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3375481)) (node (node (lf 29140078338083) (lf 900819989488533558) (lf 29140078338083) (lf 29140078338083)) (node (lf 42336231399437) (lf 137998105100300) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 114361960628286) (lf 8121147495) (lf 8121147495)) (lf 7895981166252251250712))) (node (node (node (lf 4630683653) (lf 819754091852234780) (lf 4630683653) (lf 4630683653)) (node (lf 1369155862660481040) (lf 1116998268757901376) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 103972048106303450790821912) (lf 2007110) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3162391)) (node (node (lf 1220629) (lf 131948912214044) (lf 1220629) (lf 1220629)) (node (lf 9224227823600260169882) (lf 8456405068) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15772442787) (lf 74773770731528) (lf 15772442787) (lf 15772442787)) (lf 3293511)) (node (node (lf 119859250946194) (lf 819754093865517108) (lf 119859250946194) (lf 119859250946194)) (node (lf 56630687948871) (lf 8855473103149164445786) (lf 56630687948871) (lf 56630687948871)) (node (lf 13503521126143666995278) (lf 91270202834976) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 102258473926663)) (node (node (lf 1368103) (lf 9150548930943806783542) (lf 1368103) (lf 1368103)) (node (lf 53331750395977) (lf 1130514567211335702) (lf 53331750395977) (lf 53331750395977)) (node (lf 1693419988264484952) (lf 15972810856) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 819738700702728216))) (node (node (node (lf 9739988966106397196292) (lf 100060658843676) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282405043) (lf 1026930672914759752) (lf 12282405043) (lf 12282405043)) (node (lf 745557) (lf 1130517868430622782) (lf 745557) (lf 745557)) (lf 3227941)) (node (node (lf 810731505810817156) (lf 1080989262411497500) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953575611) (lf 1117018059967332428) (lf 12953575611) (lf 12953575611)) (node (lf 61029942616103) (lf 8781505939988143390732) (lf 61029942616103) (lf 61029942616103)) (lf 3277145)) (node (node (lf 4228112411) (lf 1008905279020630068) (lf 4228112411) (lf 4228112411)) (node (lf 57729259986953) (lf 9150639028225121796196) (lf 57729259986953) (lf 57729259986953)) (node (lf 1153054011731837136) (lf 90166933520420) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 1026920777309929479)) (node (node (lf 11812520072) (lf 864793388674187322) (lf 11812520072) (lf 11812520072)) (node (lf 5839151171) (lf 1103489671583268896) (lf 5839151171) (lf 5839151171)) (node (lf 2105533) (lf 114356189265990) (lf 2105533) (lf 2105533)) (lf 7896071238244798824472))) (node (node (node (lf 81000834017446539126980612) (lf 105558753935388) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517816152213) (lf 8412679177889687191624) (lf 99517816152213) (lf 99517816152213)) (node (lf 105784551419033653416149022) (lf 16845176902) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244337)) (node (node (lf 18143619768341) (lf 8486340038001930223660) (lf 18143619768341) (lf 18143619768341)) (node (lf 9445602264933595480224) (lf 1117012562409111636) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731273498697) (lf 9932685332) (lf 57731273498697) (lf 57731273498697)) (lf 3391851)) (node (node (lf 87046201075363972919787536) (lf 7084387493895012302902) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1663051) (lf 1130500272620437512) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 11409358890) (lf 2056439) (lf 2056439)) (lf 774702701744455704)) (node (node (lf 24741897609229) (lf 981886979388637242) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775721031) (lf 16845684774) (lf 52232775721031) (lf 52232775721031)) (lf 3195139) (lf 1008889885857841176)))) (node (node (node (node (lf 1597587) (lf 1026904286380720152) (lf 1597587) (lf 1597587)) (node (lf 1400999) (lf 900825484228100160) (lf 1400999) (lf 1400999)) (node (lf 66526426882073) (lf 16443113520) (lf 66526426882073) (lf 66526426882073)) (lf 3244301)) (node (node (lf 1204243) (lf 125351037075484) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 1053952272424058952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 107761266884616) (lf 1859683) (lf 1859683)) (lf 3408193)) (node (node (lf 32437673631771) (lf 9150548925446248644652) (lf 32437673631771) (lf 32437673631771)) (node (lf 97926681079912863791333380) (lf 131949851967572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175177957) (lf 909809594007109654) (lf 16175177957) (lf 16175177957)) (lf 3473785)) (node (node (lf 10773132750418740527108) (lf 1080963973643862070) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5167947789) (lf 1130488178797658132) (lf 5167947789) (lf 5167947789)) (node (lf 8523800663) (lf 13153910852) (lf 8523800663) (lf 8523800663)) (lf 7379508360984463310872))) (node (node (node (lf 11074084997) (lf 98961147199516) (lf 11074084997) (lf 11074084997)) (node (lf 1974449) (lf 981890280339488832) (lf 1974449) (lf 1974449)) (node (lf 6376087627) (lf 16443375696) (lf 6376087627) (lf 6376087627)) (lf 3293463)) (node (node (lf 46732801122323) (lf 1008923970718318620) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953559221) (lf 1026940568519524428) (lf 12953559221) (lf 12953559221)) (node (lf 57731139018789) (lf 720652912099065868) (lf 57731139018789) (lf 57731139018789)) (lf 3244363)) (node (node (lf 15944730714125) (lf 837768495193604148) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768226848774) (lf 1080983765792981082) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040943847) (lf 765702102512386084) (lf 16040943847) (lf 16040943847)) (lf 5637373963)) (node (node (lf 12282290339) (lf 8412724203990356328502) (lf 12282290339) (lf 12282290339)) (node (lf 101553310987325458780586000) (lf 1130494776270176282) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140754200477940) (lf 882809987549134910) (lf 140754200477940) (lf 140754200477940)) (lf 8486322012608304431128))) (node (node (node (lf 9740205143287027277830) (lf 1035927976698888220) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12550856883) (lf 109959619117128) (lf 12550856883) (lf 12550856883)) (node (lf 794701) (lf 1103512763341062206) (lf 794701) (lf 794701)) (lf 3260711)) (node (node (lf 47832447000599) (lf 1080990361923141660) (lf 47832447000599) (lf 47832447000599)) (node (lf 1581121) (lf 1117024657037197388) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798918) (lf 693635712381304852) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211615)) (node (node (lf 6375858207) (lf 1080962874132299828) (lf 6375858207) (lf 6375858207)) (node (lf 57730333745221) (lf 8855491124144743727206) (lf 57730333745221) (lf 57730333745221)) (node (lf 1153054011731607728) (lf 107763280150566) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 1026922976333217803)) (node (node (lf 58827831877675) (lf 8633941019886220738618) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134467) (lf 1130534359092019232) (lf 14430134467) (lf 14430134467)) (lf 1153058959936815292) (lf 7896107267041817853976))) (node (node (node (lf 1409165) (lf 1026926274868150300) (lf 1409165) (lf 1409165)) (node (lf 1098977826827436180) (lf 963880279876485192) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123160269373654) (lf 1130525565817438282) (lf 123160269373654) (lf 123160269373654)) (lf 3391797)) (node (node (lf 48929945346057) (lf 9150449846254446313516) (lf 48929945346057) (lf 48929945346057)) (node (lf 4765294659) (lf 1080987063388209236) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 8781505944386189901844) (lf 66528037642341) (lf 66528037642341)) (lf 3244399)) (node (node (lf 15033704600) (lf 8264979114614571089974) (lf 15033704600) (lf 15033704600)) (node (lf 99739700883462732043010058) (lf 134699301781512) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056419) (lf 999892582073565226) (lf 2056419) (lf 2056419)) (lf 900803493189877784)) (node (node (lf 103915460059301) (lf 102263037788218) (lf 103915460059301) (lf 103915460059301)) (node (lf 122609976631447) (lf 1130514568285077542) (lf 122609976631447) (lf 122609976631447)) (lf 3260675) (lf 1116976278525345816))))) (node (node (node (node (node (lf 286725) (lf 8486466127796380549144) (lf 286725) (lf 286725)) (node (lf 103915460010125) (lf 8412724206189379584058) (lf 103915460010125) (lf 103915460010125)) (node (lf 135254830145686) (lf 1130534359494672422) (lf 135254830145686) (lf 135254830145686)) (lf 3449251)) (node (node (lf 9961593097067841011718) (lf 109956800512028) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 11437260579116744491030) (lf 9150593976835685220424) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510338081) (lf 1130534362313244752) (lf 6510338081) (lf 6510338081)) (lf 3408183)) (node (node (lf 88520954929301) (lf 94563637755948) (lf 88520954929301) (lf 88520954929301)) (node (lf 14161584323) (lf 1080989262411497556) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 81370840498196) (lf 61030076604459) (lf 61030076604459)) (lf 3441009)) (node (node (lf 2885984291) (lf 864791189650931766) (lf 2885984291) (lf 2885984291)) (node (lf 14631395522) (lf 1130484879725854732) (lf 14631395522) (lf 14631395522)) (node (lf 1728691) (lf 855780692129726512) (lf 1728691) (lf 1728691)) (lf 1026904284635299864))) (node (node (node (lf 1409359877) (lf 819749693805658140) (lf 1409359877) (lf 1409359877)) (node (lf 1958079) (lf 1026926274868248640) (lf 1958079) (lf 1958079)) (node (lf 48933972287513) (lf 1130517867491098672) (lf 48933972287513) (lf 48933972287513)) (lf 3260687)) (node (node (lf 10134659219) (lf 8456339484) (lf 10134659219) (lf 10134659219)) (node (lf 1414162721943142426) (lf 119852807913548) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772459235) (lf 7231979435594699227144) (lf 15772459235) (lf 15772459235)) (lf 3195205)) (node (node (lf 85232590831888008332066826) (lf 8855473077860397006892) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125357748953282) (lf 9150593984532266614870) (lf 125357748953282) (lf 125357748953282)) (node (lf 62129856929895) (lf 792718202718519322) (lf 62129856929895) (lf 62129856929895)) (lf 3359103)) (node (node (lf 12148121765) (lf 1008906378532257846) (lf 12148121765) (lf 12148121765)) (node (lf 5302214727) (lf 134700107366420) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 15972810822) (lf 16712130743) (lf 16712130743)) (lf 8486313005409049673752))) (node (node (node (lf 11074183301) (lf 1026919677798285340) (lf 11074183301) (lf 11074183301)) (node (lf 16174817457) (lf 1035933475868033088) (lf 16174817457) (lf 16174817457)) (node (lf 52232909840411) (lf 2007144) (lf 52232909840411) (lf 52232909840411)) (lf 3277083)) (node (node (lf 83417800140907063963435012) (lf 1026943867054456860) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35738356244535) (lf 1026943867054456908) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099008066820260036) (lf 765688908372852748) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3260753)) (node (node (lf 2214830093) (lf 1008905279020564532) (lf 2214830093) (lf 2214830093)) (node (lf 57729259987013) (lf 8634112177562782056544) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856716849) (lf 11006574628) (lf 62129856716849) (lf 62129856716849)) (lf 94563100622859)) (node (node (lf 11208532105) (lf 8855473083357955145782) (lf 11208532105) (lf 11208532105)) (node (lf 131956429430984) (lf 1130517866014703642) (lf 131956429430984) (lf 131956429430984)) (node (lf 2056411) (lf 104460584681534) (lf 2056411) (lf 2056411)) (lf 7084387477402337886232))) (node (node (node (lf 221195) (lf 102259682131996) (lf 221195) (lf 221195)) (node (lf 1482805) (lf 1035937872303784008) (lf 1482805) (lf 1482805)) (node (lf 12839366270349736509468) (lf 138001863475268) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3309867)) (node (node (lf 118209782145171) (lf 810742496564248620) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691421873) (lf 1053959967663112276) (lf 106115691421873) (lf 106115691421873)) (node (lf 1108016365720846502) (lf 91269397528596) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375461)) (node (node (lf 35736342732825) (lf 8412724202890844700724) (lf 35736342732825) (lf 35736342732825)) (node (lf 57730333745161) (lf 9150666053121420951658) (lf 57730333745161) (lf 57730333745161)) (node (lf 679987) (lf 122056931524646) (lf 679987) (lf 679987)) (lf 125351037075467)) (node (node (lf 129205167038635) (lf 102260219150394) (lf 129205167038635) (lf 129205167038635)) (node (lf 5704933397) (lf 1130507971080994852) (lf 5704933397) (lf 5704933397)) (lf 17249018097) (lf 83568521478168)))) (node (node (node (node (lf 548883) (lf 8412724187497681911832) (lf 548883) (lf 548883)) (node (lf 8707709976289488486540) (lf 8855473085556978401338) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526426882133) (lf 138000118366250) (lf 66526426882133) (lf 66526426882133)) (lf 3178761)) (node (node (lf 5435957261) (lf 1035937872303685660) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503480342) (lf 8855464086054305038408) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332287299617) (lf 138004682096728) (lf 53332287299617) (lf 53332287299617)) (lf 3391803)) (node (node (lf 720660063086346376) (lf 1008900880974118956) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1613893) (lf 1080990361923141716) (lf 1613893) (lf 1613893)) (node (lf 131407411765419) (lf 738672808166719510) (lf 131407411765419) (lf 131407411765419)) (lf 3391859)) (node (node (lf 11476967587) (lf 9150449851752004452406) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 1130494775330652172) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007221) (lf 909823887658270768) (lf 2007221) (lf 2007221)) (lf 83571339657240))) (node (node (node (lf 2483134469) (lf 981879282806915100) (lf 2483134469) (lf 2483134469)) (node (lf 62125695672337) (lf 981890277923520576) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526963769369) (lf 16443228222) (lf 66526963769369) (lf 66526963769369)) (lf 3195157)) (node (node (lf 10403111059) (lf 125351037141020) (lf 10403111059) (lf 10403111059)) (node (lf 9224227824150620029098) (lf 128649974677580) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15504007363) (lf 8781505937789120135176) (lf 15504007363) (lf 15504007363)) (lf 3211591)) (node (node (lf 12483518610) (lf 1080958477025542188) (lf 12483518610) (lf 12483518610)) (node (lf 125357748953220) (lf 9150639020528540401750) (lf 125357748953220) (lf 125357748953220)) (node (lf 69826438324327) (lf 84668301492250) (lf 69826438324327) (lf 69826438324327)) (lf 3473791)) (node (node (lf 15369281669) (lf 1080963973643927606) (lf 15369281669) (lf 15369281669)) (node (lf 7449731143) (lf 1130496975025029142) (lf 7449731143) (lf 7449731143)) (node (lf 1117028512710705334) (lf 14898937944) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 6863008534118911098904))) (node (node (node (lf 188423) (lf 98964502642716) (lf 188423) (lf 188423)) (node (lf 3557187603) (lf 963880277192048712) (lf 3557187603) (lf 3557187603)) (node (lf 1126021967331803290) (lf 1103489673596534846) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3244321)) (node (node (lf 99516071190661) (lf 123153758814236) (lf 99516071190661) (lf 99516071190661)) (node (lf 69823216705591) (lf 123153758814284) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099008066820014244) (lf 104463000387596) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3391829)) (node (node (lf 4228128799) (lf 98964502839348) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453641) (lf 8855473108646722584676) (lf 44535120453641) (lf 44535120453641)) (node (lf 1657386792661942320) (lf 8781505953182282924068) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 98961684070411)) (node (node (lf 11812520100) (lf 1080963974583681078) (lf 11812520100) (lf 11812520100)) (node (lf 5839167571) (lf 1130496975696117792) (lf 5839167571) (lf 5839167571)) (node (lf 2056381) (lf 107759119417412) (lf 2056381) (lf 2056381)) (lf 8412553050711841521688))) (node (node (node (lf 42334217805837) (lf 1053944574500093980) (lf 42334217805837) (lf 42334217805837)) (node (lf 169328347742228) (lf 109959619182664) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825498701911) (lf 16442392646) (lf 69825498701911) (lf 69825498701911)) (lf 3522861)) (node (node (lf 117659959230615) (lf 837764093791649836) (lf 117659959230615) (lf 117659959230615)) (node (lf 869299194305052832) (lf 1008926169741606996) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1108016365720846502) (lf 792714904183635988) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539301)) (node (node (lf 53330676293657) (lf 1026919679543509044) (lf 53330676293657) (lf 53330676293657)) (node (lf 13490487432) (lf 1130488177992351752) (lf 13490487432) (lf 13490487432)) (node (lf 2007267) (lf 91266445148198) (lf 2007267) (lf 2007267)) (lf 125351037141003)) (node (node (lf 1417261) (lf 1080966172667117626) (lf 1417261) (lf 1417261)) (node (lf 5704818709) (lf 1130496976098770982) (lf 5704818709) (lf 5704818709)) (lf 17248952513) (lf 1080947480969445400)))) (node (node (node (node (lf 1335429) (lf 8634103130781108699160) (lf 1335429) (lf 1335429)) (node (lf 1450151) (lf 9150666026733141884986) (lf 1450151) (lf 1450151)) (node (lf 53332287348761) (lf 1130525563669954602) (lf 53332287348761) (lf 53332287348761)) (lf 3326217)) (node (node (lf 3288604689) (lf 117653516156956) (lf 3288604689) (lf 3288604689)) (node (lf 1107989974220161174) (lf 9150620998433449492552) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 140752589668512) (lf 82472499068936) (lf 140752589668512) (lf 140752589668512)) (lf 3309887)) (node (node (lf 87971199107208) (lf 94566456393772) (lf 87971199107208) (lf 87971199107208)) (node (lf 55531042054213) (lf 1117021358502264916) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175177963) (lf 104463671476246) (lf 16175177963) (lf 16175177963)) (lf 3408249)) (node (node (lf 55528894275619) (lf 100061195894838) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436448837) (lf 1130517865075179532) (lf 5436448837) (lf 5436448837)) (node (lf 8121147479) (lf 12751405118) (lf 8121147479) (lf 8121147479)) (lf 9150359763266782461976))) (node (node (node (lf 4630814725) (lf 837768490630152220) (lf 4630814725) (lf 4630814725)) (node (lf 1369155863667154960) (lf 105561572671552) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 103972048137830297584074776) (lf 2056262) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3211543)) (node (node (lf 15944596496403) (lf 136347495596060) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953559227) (lf 981902372551442508) (lf 12953559227) (lf 12953559227)) (node (lf 8634112179769926238370) (lf 81373255860236) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342663)) (node (node (lf 18143888236565) (lf 8043600170231632674868) (lf 18143888236565) (lf 18143888236565)) (node (lf 98530627489893313900199942) (lf 1035947769519194202) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507192090855) (lf 10738139168) (lf 132507192090855) (lf 132507192090855)) (lf 5100503047)) (node (node (lf 1324087979878400006) (lf 963870384271835190) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 62127843418185) (lf 1130525562327777302) (lf 62127843418185) (lf 62127843418185)) (node (lf 206716307161192) (lf 882809985267433534) (lf 206716307161192) (lf 206716307161192)) (lf 7896026202248525037592))) (node (node (node (lf 79791760533807327459983364) (lf 100061195714588) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12550840499) (lf 1035937872303718472) (lf 12550840499) (lf 12550840499)) (node (lf 745549) (lf 138001460691006) (lf 745549) (lf 745549)) (lf 3162407)) (node (node (lf 98966046916740) (lf 1117018059967332380) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953575607) (lf 1080990361923141708) (lf 12953575607) (lf 12953575607)) (node (lf 57731273252903) (lf 76972793987084) (lf 57731273252903) (lf 57731273252903)) (lf 3342681)) (node (node (lf 6375596059) (lf 1026919677798547508) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852101) (lf 1053967665586847844) (lf 48933703852101) (lf 48933703852101)) (node (lf 1153054011731837104) (lf 93469628776486) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1026920777309929483)) (node (node (lf 11812503688) (lf 8043645209526441345082) (lf 11812503688) (lf 11812503688)) (node (lf 5839151123) (lf 137999447277600) (lf 5839151123) (lf 5839151123)) (node (lf 2007277) (lf 6980042822) (lf 2007277) (lf 2007277)) (lf 9150449835259330035736))) (node (node (node (lf 11543879812) (lf 963875879145439260) (lf 11543879812) (lf 11543879812)) (node (lf 103915996881045) (lf 8634040106774604464200) (lf 103915996881045) (lf 103915996881045)) (node (lf 105785658223678075989245982) (lf 138004682096710) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3260721)) (node (node (lf 13745439023113) (lf 837764097147093036) (lf 13745439023113) (lf 13745439023113)) (node (lf 1153027620231053472) (lf 119855223881812) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 66528037642343) (lf 9932832788) (lf 66528037642343) (lf 66528037642343)) (lf 3441003)) (node (node (lf 87046201075363972785569808) (lf 837769591349788726) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 50033081294923) (lf 16442785800) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023651) (lf 855777393594843178) (lf 2023651) (lf 2023651)) (lf 810731499300290584)) (node (node (lf 26941055082509) (lf 1026922976333430842) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775720983) (lf 1130507971215212582) (lf 52232775720983) (lf 52232775720983)) (lf 3219847) (lf 1026904284635758616)))) (node (node (node (node (lf 1597603) (lf 8855473066865280729112) (lf 1597603) (lf 1597603)) (node (lf 1564843) (lf 7896107289032050409536) (lf 1564843) (lf 1564843)) (node (lf 53332287332425) (lf 16845766704) (lf 53332287332425) (lf 53332287332425)) (lf 3326221)) (node (node (lf 1543675923) (lf 126450682920988) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 9150666034429723279432) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 9127378952) (lf 6913040483) (lf 6913040483)) (lf 3440961)) (node (node (lf 32437539397651) (lf 8486484153190006341676) (lf 32437539397651) (lf 32437539397651)) (node (lf 97926681115941660810297348) (lf 136347898544212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175177901) (lf 720660608680460314) (lf 16175177901) (lf 16175177901)) (lf 3539321)) (node (node (lf 10773348923200854310916) (lf 1116992771199696950) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436465227) (lf 1130491477332590612) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 13154058308) (lf 8523800631) (lf 8523800631)) (lf 810731501447970840))) (node (node (node (lf 13221568645) (lf 98961684070428) (lf 13221568645) (lf 13221568645)) (node (lf 16174817457) (lf 8412724209487914467392) (lf 16174817457) (lf 16174817457)) (node (lf 6376087579) (lf 16846028880) (lf 6376087579) (lf 6376087579)) (lf 3326231)) (node (node (lf 29139004497941) (lf 1026938369496236060) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953559213) (lf 1035947767908483148) (lf 12953559213) (lf 12953559213)) (node (lf 1603338648727339076) (lf 738667310608580620) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3342667)) (node (node (lf 1946378261) (lf 8412580087702768582708) (lf 1946378261) (lf 1946378261)) (node (lf 98531217821735768159698950) (lf 1117012562812010586) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957436268774) (lf 765702103586127908) (lf 131957436268774) (lf 131957436268774)) (lf 125351036682247)) (node (node (lf 1499303) (lf 8486511180285328752694) (lf 1499303) (lf 1499303)) (node (lf 101553901283135817486237712) (lf 1130496975293464602) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140754200477940) (lf 936853181466984510) (lf 140754200477940) (lf 140754200477940)) (lf 8633895965198249279512))) (node (node (node (lf 13490004101) (lf 1080963973643681820) (lf 13490004101) (lf 13490004101)) (node (lf 12282388643) (lf 963880277192114248) (lf 12282388643) (lf 12282388643)) (node (lf 794653) (lf 1130534361105285182) (lf 794653) (lf 794653)) (lf 3309863)) (node (node (lf 84023517438318590189256710) (lf 1117019159478976540) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356162593) (lf 981902372551442516) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214782563847118798886) (lf 693635713455046676) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244383)) (node (node (lf 1318945) (lf 1116991671688134708) (lf 1318945) (lf 1318945)) (node (lf 48933166948361) (lf 9150639029324633423974) (lf 48933166948361) (lf 48933166948361)) (node (lf 1153054011597390000) (lf 11140644902) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 1080969471201902599)) (node (node (lf 10994520700901422022666) (lf 8855301948771138011194) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14430134419) (lf 1130494776941264932) (lf 14430134419) (lf 14430134419)) (lf 69826438225983) (lf 8265042148516679974936))) (node (node (node (lf 139271) (lf 1035933474257109020) (lf 139271) (lf 139271)) (node (lf 9002857884217955877012) (lf 8265123239698251857992) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15034212570) (lf 138002266128458) (lf 15034212570) (lf 15034212570)) (lf 3424565)) (node (node (lf 18143619751945) (lf 900814489111822380) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033730115) (lf 1117015860944044116) (lf 5033730115) (lf 5033730115)) (node (lf 62129454227529) (lf 882786896731209748) (lf 62129454227529) (lf 62129454227529)) (lf 3285391)) (node (node (lf 15033958561) (lf 8412553067204515938358) (lf 15033958561) (lf 15033958561)) (node (lf 99740291179273090748661770) (lf 1130514566271811592) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056403) (lf 93465468403754) (lf 2056403) (lf 2056403)) (lf 83567984214040)) (node (node (lf 95119232770189) (lf 8486484160886587736122) (lf 95119232770189) (lf 95119232770189)) (node (lf 135254830145746) (lf 1130517866820010022) (lf 135254830145746) (lf 135254830145746)) (lf 3293443) (lf 83571340115992))))) (node (node (node (node (node (lf 548869) (lf 8855401009271242670104) (lf 548869) (lf 548869)) (node (lf 6936768500368374268044) (lf 8855464078357723643962) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1108007568553951382) (lf 1130500274902138922) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3482023)) (node (node (lf 1140957193) (lf 963880277192015900) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 1008916276150272072) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690018385) (lf 138003608223832) (lf 53332690018385) (lf 53332690018385)) (lf 3424567)) (node (node (lf 84122774184073) (lf 981879282807177260) (lf 84122774184073) (lf 84122774184073)) (node (lf 15235326147) (lf 1117018059967332436) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098570) (lf 1071938082557329428) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3457393)) (node (node (lf 2886000675) (lf 8043645207327418089526) (lf 2886000675) (lf 2886000675)) (node (lf 15705137346) (lf 1130488178260787212) (lf 15705137346) (lf 15705137346)) (node (lf 9224480056518695862450) (lf 8781505959779352690736) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1035911484024258584))) (node (node (node (lf 2483101701) (lf 900814488306286620) (lf 2483101701) (lf 2483101701)) (node (lf 1450033) (lf 1035933474257207360) (lf 1450033) (lf 1450033)) (node (lf 66526426865689) (lf 1130525564072607792) (lf 66526426865689) (lf 66526426865689)) (lf 3293455)) (node (node (lf 10403094675) (lf 117653516222492) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559963) (lf 123151745450060) (lf 105016045559963) (lf 105016045559963)) (node (lf 15369789635) (lf 855758700689211400) (lf 15369789635) (lf 15369789635)) (lf 3227973)) (node (node (lf 85232590957989897477251082) (lf 9150620983040286703660) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 109964384813188) (lf 1008923972731666518) (lf 109964384813188) (lf 109964384813188)) (node (lf 69826572574827) (lf 10335485978) (lf 69826572574827) (lf 69826572574827)) (lf 3383707)) (node (node (lf 15369347237) (lf 1026920777310175286) (lf 15369347237) (lf 15369347237)) (node (lf 6375989323) (lf 137998642249748) (lf 6375989323) (lf 6375989323)) (node (lf 16577781975) (lf 13556711498) (lf 16577781975) (lf 16577781975)) (lf 8855247886883911794712))) (node (node (node (lf 13221666949) (lf 1035926877187244060) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 9150666030031676768320) (lf 3691421747) (lf 3691421747)) (node (lf 122610245001371) (lf 2056296) (lf 122610245001371) (lf 122610245001371)) (lf 3293467)) (node (node (lf 83418980732527781374738436) (lf 1035951066443415580) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 69823350956091) (lf 1035951066443415628) (lf 69823350956091) (lf 69823350956091)) (node (lf 1099008066820260004) (lf 765688909446594572) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3293521)) (node (node (lf 1946329101) (lf 1026919677798481972) (lf 1946329101) (lf 1946329101)) (node (lf 40136939708425) (lf 1035951068054077536) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454063665) (lf 11006705700) (lf 62129454063665) (lf 62129454063665)) (lf 94563637493767)) (node (node (lf 11879637129) (lf 9150620988537844842550) (lf 11879637129) (lf 11879637129)) (node (lf 15034097864) (lf 137999044902938) (lf 15034097864) (lf 15034097864)) (node (lf 2056379) (lf 1071961172301512766) (lf 2056379) (lf 2056379)) (lf 7379535382582227583000))) (node (node (node (lf 352267) (lf 102260219002908) (lf 352267) (lf 352267)) (node (lf 169328347856932) (lf 1053952271081701448) (lf 169328347856932) (lf 169328347856932)) (node (lf 1826911) (lf 1130534361507938372) (lf 1826911) (lf 1826911)) (lf 3375405)) (node (node (lf 100065759912082) (lf 819749695819005996) (lf 100065759912082) (lf 100065759912082)) (node (lf 106115691323553) (lf 1080981565829988436) (lf 106115691323553) (lf 106115691323553)) (node (lf 130857387704486) (lf 93468420816916) (lf 130857387704486) (lf 130857387704486)) (lf 3391845)) (node (node (lf 53328528777241) (lf 8486511179185817124916) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912455598217) (lf 1117021358905032810) (lf 114912455598217) (lf 114912455598217)) (node (lf 1666396739890462770) (lf 11140923430) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 128649974611979)) (node (node (lf 15771984035) (lf 1008908577555447866) (lf 15771984035) (lf 15771984035)) (node (lf 5973385285) (lf 137999715713060) (lf 5973385285) (lf 5973385285)) (lf 17249018081) (lf 963853888912982040)))) (node (node (node (node (lf 548899) (lf 8486511163792654336024) (lf 548899) (lf 548899)) (node (lf 8707709974640019669132) (lf 1035930177333149754) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106603545) (lf 1130514568553513002) (lf 48934106603545) (lf 48934106603545)) (lf 3211529)) (node (node (lf 2214731785) (lf 1117002666804314140) (lf 2214731785) (lf 2214731785)) (node (lf 105015642742935) (lf 9150611991234194735176) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025113761) (lf 1130534363252768862) (lf 123710025113761) (lf 123710025113761)) (lf 3440955)) (node (node (lf 720660063086346376) (lf 1035922479140995116) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 55531042021443) (lf 1117019159478976596) (lf 55531042021443) (lf 55531042021443)) (node (lf 9224444023324234498250) (lf 91269531746326) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3424627)) (node (node (lf 8338730055520019054755) (lf 864791192469504054) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436448843) (lf 1130496974353940492) (lf 5436448843) (lf 5436448843)) (node (lf 2023543) (lf 96764003287088) (lf 2023543) (lf 2023543)) (lf 6641602569237720039448))) (node (node (node (lf 4630618117) (lf 1026915279751708700) (lf 4630618117) (lf 4630618117)) (node (lf 62126769446929) (lf 1008911876090396736) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526426767385) (lf 16845881406) (lf 66526426767385) (lf 66526426767385)) (lf 3227925)) (node (node (lf 12013723795) (lf 126450682986524) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029082) (lf 131948912214092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504007331) (lf 882780299661443080) (lf 15504007331) (lf 15504007331)) (lf 3227975)) (node (node (lf 14631002258) (lf 6863008549512073887796) (lf 14631002258) (lf 14631002258)) (node (lf 56630687899719) (lf 9150666042126304673878) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076833871) (lf 909811793030365210) (lf 61030076833871) (lf 61030076833871)) (lf 3539327)) (node (node (lf 125906229436549) (lf 1116992771199762486) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449862223) (lf 16845553686) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 852056) (lf 2039929) (lf 2039929)) (lf 7084369463003828371480))) (node (node (node (lf 319495) (lf 837769590141796380) (lf 319495) (lf 319495)) (node (lf 3959873587) (lf 981894675969966152) (lf 3959873587) (lf 3959873587)) (node (lf 1126020317460381850) (lf 138001460543550) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3277089)) (node (node (lf 83572884127876) (lf 1035953265466703900) (lf 83572884127876) (lf 83572884127876)) (node (lf 11732417495893935570974) (lf 1035953265466703948) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1892455) (lf 9395961868) (lf 1892455) (lf 1892455)) (lf 3178841)) (node (node (lf 6375612447) (lf 963869282075836468) (lf 6375612447) (lf 6375612447)) (node (lf 57730333745223) (lf 9150621013826612281444) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507057660081) (lf 909817290588504100) (lf 132507057660081) (lf 132507057660081)) (lf 1026919677798285319)) (node (node (lf 96768164659336) (lf 1116992771602710582) (lf 96768164659336) (lf 96768164659336)) (node (lf 6107603027) (lf 1130500274231050272) (lf 6107603027) (lf 6107603027)) (node (lf 2105589) (lf 936856481612562500) (lf 2105589) (lf 2105589)) (lf 837753102030815256))) (node (node (node (lf 80999653353768227677749252) (lf 102263037575196) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915996995749) (lf 8043744296414825070664) (lf 103915996995749) (lf 103915996995749)) (node (lf 69825364451415) (lf 16845045830) (lf 69825364451415) (lf 69825364451415)) (lf 3178801)) (node (node (lf 117659959222418) (lf 837764094328520748) (lf 117659959222418) (lf 117659959222418)) (node (lf 1153027620231151792) (lf 1026940568519524436) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 62129454243941) (lf 792714905257377812) (lf 62129454243941) (lf 62129454243941)) (lf 3457383)) (node (node (lf 87045020344130017658339344) (lf 9150620987438333214772) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13960290440) (lf 1130491476527284232) (lf 13960290440) (lf 13960290440)) (node (lf 2007251) (lf 792726998811541546) (lf 2007251) (lf 2007251)) (lf 1026943867054456839)) (node (node (lf 26941055131685) (lf 102263037722682) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544182333624451366932) (lf 1130500274633703462) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 17248821441) (lf 963853888913047576)))) (node (node (node (node (lf 1597573) (lf 8855464059666025971736) (lf 1597573) (lf 1597573)) (node (lf 1564849) (lf 1080966173606936634) (lf 1564849) (lf 1564849)) (node (lf 66526426882121) (lf 138000118644778) (lf 66526426882121) (lf 66526426882121)) (lf 3178765)) (node (node (lf 5436088337) (lf 119852807847964) (lf 5436088337) (lf 5436088337)) (node (lf 1107986125593821334) (lf 8855491107652069310536) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1153045214564843680) (lf 91268592222216) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3350935)) (node (node (lf 87971199090824) (lf 8265105209906579554348) (lf 87971199090824) (lf 87971199090824)) (node (lf 55531042086981) (lf 128651317035092) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906726117) (lf 10067050518) (lf 15906726117) (lf 15906726117)) (lf 3424633)) (node (node (lf 55528894341157) (lf 981884780365316150) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 1130525561656688652) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147447) (lf 12751536190) (lf 8121147447) (lf 8121147447)) (lf 6862999526919656341528))) (node (node (node (lf 9463472261) (lf 864790088797028380) (lf 9463472261) (lf 9463472261)) (node (lf 16174686381) (lf 8265105220901695832128) (lf 16174686381) (lf 16174686381)) (node (lf 103972048137830297449857048) (lf 16443326538) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3227927)) (node (node (lf 29139004465171) (lf 8456405020) (lf 29139004465171) (lf 29139004465171)) (node (lf 12685107381) (lf 1008923970718318668) (lf 12685107381) (lf 12685107381)) (node (lf 1876069) (lf 666609716570521612) (lf 1876069) (lf 1876069)) (lf 3162443)) (node (node (lf 18143888236557) (lf 7084387492795500675124) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217785703672605851654) (lf 8855491117547673960538) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194347) (lf 10738270240) (lf 16175194347) (lf 16175194347)) (lf 5100503051)) (node (node (lf 1324114368157466630) (lf 9150566945342316298294) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 62128917192781) (lf 1130534358420930582) (lf 62128917192781) (lf 62128917192781)) (node (lf 206716307161176) (lf 7674728344649111994430) (lf 206716307161176) (lf 206716307161176)) (lf 8264961083723387158552))) (node (node (node (lf 9740205138888510980100) (lf 1008906378532012060) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148170915) (lf 1080973869248512072) (lf 12148170915) (lf 12148170915)) (node (lf 745501) (lf 1130525565012131902) (lf 745501) (lf 745501)) (lf 3211559)) (node (node (lf 98966248267908) (lf 125352782102556) (lf 98966248267908) (lf 98966248267908)) (node (lf 12819325111) (lf 1117019159478976588) (lf 12819325111) (lf 12819325111)) (node (lf 56631493189671) (lf 82473304375316) (lf 56631493189671) (lf 56631493189671)) (lf 3178845)) (node (node (lf 4228112407) (lf 1035926877187506228) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874309) (lf 9150666049822886068324) (lf 57729796874309) (lf 57729796874309)) (node (lf 1085498367919390896) (lf 96768163708966) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 864793387331960839)) (node (node (lf 1400875) (lf 8412580091001303466042) (lf 1400875) (lf 1400875)) (node (lf 102157552558725185994768402) (lf 1130514567882424352) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2007229) (lf 864774699795087384))) (node (node (node (lf 1155204) (lf 981890277923356700) (lf 1155204) (lf 1155204)) (node (lf 1098981675319574692) (lf 8855401035659521736776) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123710025195735) (lf 1130517869235929162) (lf 123710025195735) (lf 123710025195735)) (lf 3309873)) (node (node (lf 48929945346069) (lf 864785691555921964) (lf 48929945346069) (lf 48929945346069)) (node (lf 1153027620096835744) (lf 1026943867054456916) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 62129454243913) (lf 9932963860) (lf 62129454243913) (lf 62129454243913)) (lf 3457387)) (node (node (lf 123708011454617) (lf 837769591886659638) (lf 123708011454617) (lf 123708011454617)) (node (lf 58829979623499) (lf 16845438984) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 8781505956480817807402) (lf 2023635) (lf 2023635)) (lf 819738698689249304)) (node (node (lf 1351106279510458404) (lf 1035930175722389562) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48934106488855) (lf 1103489671985922086) (lf 48934106488855) (lf 48934106488855)) (lf 3227907) (lf 1035911484024717336)))) (node (node (node (node (lf 106663500726404) (lf 9150620972045170425880) (lf 106663500726404) (lf 106663500726404)) (node (lf 1958059) (lf 105558754033728) (lf 1958059) (lf 1958059)) (node (lf 66526963769429) (lf 1130507971886301232) (lf 66526963769429) (lf 66526963769429)) (lf 3162383)) (node (node (lf 1812111379) (lf 128649974611996) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 1080973870188331080) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 9127526408) (lf 7181475939) (lf 7181475939)) (lf 3522881)) (node (node (lf 50031738724379) (lf 8855464070661142249516) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926681115943860034904068) (lf 8634058128869695373398) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15906676909) (lf 738675007189975066) (lf 15906676909) (lf 15906676909)) (lf 3187075)) (node (node (lf 12148056227) (lf 100064014467126) (lf 12148056227) (lf 12148056227)) (node (lf 5436465223) (lf 16442884116) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 13154189380) (lf 7986798679) (lf 7986798679)) (lf 7896017195049270280216))) (node (node (node (lf 10000375941) (lf 963869282075574300) (lf 10000375941) (lf 10000375941)) (node (lf 12953460909) (lf 8634103152771341254720) (lf 12953460909) (lf 12953460909)) (node (lf 6107586635) (lf 2007128) (lf 6107586635) (lf 6107586635)) (lf 3162395)) (node (node (lf 46731190542357) (lf 1035947767908483100) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058221) (lf 1080983764853276748) (lf 12685058221) (lf 12685058221)) (node (lf 1603338648727339044) (lf 738667311682322444) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3178833)) (node (node (lf 1946378253) (lf 900818887158333492) (lf 1946378253) (lf 1946378253)) (node (lf 1646665) (lf 8486529217773582450784) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 792723700276658212) (lf 1974385) (lf 1974385)) (lf 125351036682251)) (node (node (lf 1892519) (lf 8486529194683838267446) (lf 1892519) (lf 1892519)) (node (lf 101553901350691461298454544) (lf 16845586458) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712122612) (lf 104460584534078) (lf 16712122612) (lf 16712122612)) (lf 8855256894083166552088))) (node (node (node (lf 13490135177) (lf 1116992771199516700) (lf 13490135177) (lf 13490135177)) (node (lf 12282388627) (lf 981894675970031688) (lf 12282388627) (lf 12282388627)) (node (lf 696397) (lf 134703328313412) (lf 696397) (lf 696397)) (lf 3162411)) (node (node (lf 100615582834835) (lf 126452293746716) (lf 100615582834835) (lf 100615582834835)) (node (lf 175926223028272) (lf 1008923970718318676) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143526567) (lf 720657310145576980) (lf 131407143526567) (lf 131407143526567)) (lf 3277151)) (node (node (lf 18144022470681) (lf 98964502904884) (lf 18144022470681) (lf 18144022470681)) (node (lf 57729259970569) (lf 1053968765098475622) (lf 57729259970569) (lf 57729259970569)) (node (lf 974947) (lf 111061815083046) (lf 974947) (lf 974947)) (lf 5637767175)) (node (node (lf 10994736873683535806474) (lf 9150449853951027707962) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14698569923) (lf 1130496975964553252) (lf 14698569923) (lf 14698569923)) (lf 1720444884563640414) (lf 8412616101106624823320))) (node (node (node (lf 253969) (lf 1080969471201902620) (lf 253969) (lf 253969)) (node (lf 1098981675319459988) (lf 8855419050058031251528) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15034212566) (lf 1130534361910591562) (lf 15034212566) (lf 15034212566)) (lf 3473717)) (node (node (lf 48930482233365) (lf 7896107278036934131756) (lf 48930482233365) (lf 48930482233365)) (node (lf 5570601027) (lf 123153758814292) (lf 5570601027) (lf 5570601027)) (node (lf 66527500738633) (lf 81369766608916) (lf 66527500738633) (lf 66527500738633)) (lf 3309935)) (node (node (lf 123158188531864) (lf 8486340043499488362550) (lf 123158188531864) (lf 123158188531864)) (node (lf 99740291233317385788735498) (lf 1130517864806744072) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056371) (lf 104465416306736) (lf 2056371) (lf 2056371)) (lf 83568521084952)) (node (node (lf 103915460059277) (lf 8634058113476532584506) (lf 103915460059277) (lf 103915460059277)) (node (lf 122060220809366) (lf 137999850078246) (lf 122060220809366) (lf 122060220809366)) (lf 3318163) (lf 8043744270026546003992))))) (node (node (node (node (node (lf 155655) (lf 9150548914451132366872) (lf 155655) (lf 155655)) (node (lf 8707709976289488486564) (lf 1026922978078392378) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53332287348821) (lf 16845717546) (lf 53332287348821) (lf 53332287348821)) (lf 3547567)) (node (node (lf 2214731789) (lf 981894675969933340) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 8486529204579442917448) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690018337) (lf 16442523736) (lf 53332690018337) (lf 53332690018337)) (lf 3522871)) (node (node (lf 88520954929289) (lf 94566456328236) (lf 88520954929289) (lf 88520954929289)) (node (lf 14161633475) (lf 125352782102612) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098538) (lf 1071938082557460500) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3482023)) (node (node (lf 3422871587) (lf 8412580088802280210486) (lf 3422871587) (lf 3422871587)) (node (lf 15705260235) (lf 1130491476795719692) (lf 15705260235) (lf 15705260235)) (node (lf 2040053) (lf 882802289893998640) (lf 2040053) (lf 2040053)) (lf 1080947480969052184))) (node (node (node (lf 4630585349) (lf 94563100622876) (lf 4630585349) (lf 4630585349)) (node (lf 35737416605713) (lf 105561572606016) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769417) (lf 138000521297968) (lf 66526963769417) (lf 66526963769417)) (lf 3326223)) (node (node (lf 12013707411) (lf 119852807913500) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648923) (lf 125351037141068) (lf 103916399648923) (lf 103916399648923)) (node (lf 15369789603) (lf 7674701293364533772296) (lf 15369789603) (lf 15369789603)) (lf 3342661)) (node (node (lf 85232590957989897410068490) (lf 1035922480751755308) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026930679425286276) (lf 9150621006130030886998) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826572574823) (lf 855768597501820954) (lf 69826572574823) (lf 69826572574823)) (lf 3408255)) (node (node (lf 12148056197) (lf 1035927976699134006) (lf 12148056197) (lf 12148056197)) (node (lf 7449731147) (lf 1103512760522489876) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 13556842570) (lf 16577781943) (lf 16577781943)) (lf 9150395792063801491480))) (node (node (node (lf 13221798021) (lf 1080962874132037660) (lf 13221798021) (lf 13221798021)) (node (lf 3959857203) (lf 1116998269160849472) (lf 3959857203) (lf 3959857203)) (node (lf 1126021967331868874) (lf 16443621486) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3178785)) (node (node (lf 83418980840614172431630340) (lf 1080987063388209180) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 69823350956087) (lf 1080987063388209228) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099004218327990436) (lf 792710506137124876) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342673)) (node (node (lf 2214846491) (lf 1035926877187440692) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852103) (lf 9150666047623862812768) (lf 48933703852103) (lf 48933703852103)) (node (lf 1657386792662138960) (lf 855774093852000292) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1080958476085460999)) (node (node (lf 11879620745) (lf 1035927978309894198) (lf 11879620745) (lf 11879620745)) (node (lf 16107839688) (lf 1130534358689366042) (lf 16107839688) (lf 16107839688)) (node (lf 2105595) (lf 936856480001867844) (lf 2105595) (lf 2105595)) (lf 837753099212242968))) (node (node (node (lf 614411) (lf 981886979388424220) (lf 614411) (lf 614411)) (node (lf 169328347856916) (lf 1080973869248577608) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332690034775) (lf 138002265882694) (lf 53332690034775) (lf 53332690034775)) (lf 3391789)) (node (node (lf 117657945956498) (lf 8855256905078282829868) (lf 117657945956498) (lf 117657945956498)) (node (lf 106115557105825) (lf 1117010363385823316) (lf 106115557105825) (lf 106115557105825)) (node (lf 135255434215590) (lf 765693306419363860) (lf 135255434215590) (lf 135255434215590)) (lf 3424613)) (node (node (lf 53330676293661) (lf 8855464075059188760628) (lf 53330676293661) (lf 53330676293661)) (node (lf 13960290500) (lf 1117024657439916144) (lf 13960290500) (lf 13960290500)) (node (lf 2023669) (lf 130853024677926) (lf 2023669) (lf 2023669)) (lf 131948912148491)) (node (node (lf 15772115115) (lf 1035930175722324026) (lf 15772115115) (lf 15772115115)) (node (lf 5973385237) (lf 1130514568150859812) (lf 5973385237) (lf 5973385237)) (lf 17249018049) (lf 981868287690899480)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150593950447406153752) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488437388) (lf 8855491099955487916090) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332287348809) (lf 1130517867088445482) (lf 53332287348809) (lf 53332287348809)) (lf 3227913)) (node (node (lf 3288473609) (lf 109959619084316) (lf 3288473609) (lf 3288473609)) (node (lf 855784546461073558) (lf 1026930674659786824) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 141302345375905) (lf 138004682096744) (lf 141302345375905) (lf 141302345375905)) (lf 3244351)) (node (node (lf 87971199107220) (lf 1053936877918912556) (lf 87971199107220) (lf 87971199107220)) (node (lf 46734412161093) (lf 126452293746772) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224444023324234498218) (lf 765694405930991638) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3252619)) (node (node (lf 1351717) (lf 900819986669961270) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 1130500272888872972) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523817079) (lf 107764890763326) (lf 8523817079) (lf 8523817079)) (lf 774702704428941336))) (node (node (node (lf 2483200005) (lf 1035922479140667420) (lf 2483200005) (lf 2483200005)) (node (lf 1369129474381414416) (lf 1026926274868314176) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 103971162662587912732344344) (lf 16443277380) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3277077)) (node (node (lf 14161207443) (lf 128649974677532) (lf 14161207443) (lf 14161207443)) (node (lf 9224218816401005428890) (lf 136347495596108) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15772442819) (lf 74772696842248) (lf 15772442819) (lf 15772442819)) (lf 3260743)) (node (node (lf 14631256219) (lf 7084369478396991160372) (lf 14631256219) (lf 14631256219)) (node (lf 56630687883331) (lf 8634112174264247173210) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826438324303) (lf 84669375381530) (lf 69826438324303) (lf 69826438324303)) (lf 94560953008139)) (node (node (lf 8412526040113556504708) (lf 100064014532662) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1712209) (lf 1130507970141470742) (lf 1712209) (lf 1712209)) (node (lf 66528440295513) (lf 15972810840) (lf 66528440295513) (lf 66528440295513)) (lf 819738700165857304))) (node (node (node (lf 581639) (lf 864791188308672540) (lf 581639) (lf 581639)) (node (lf 3691405347) (lf 1008916274136842312) (lf 3691405347) (lf 3691405347)) (node (lf 794715) (lf 1130514569895690302) (lf 794715) (lf 794715)) (lf 3195173)) (node (node (lf 98966248267922) (lf 1053967664244621340) (lf 98966248267922) (lf 98966248267922)) (node (lf 106115691405495) (lf 1080989262411497548) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029942616135) (lf 9396092940) (lf 61029942616135) (lf 61029942616135)) (lf 3227993)) (node (node (lf 2080595991) (lf 981883680853753908) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964745) (lf 8855491123045232099428) (lf 48933166964745) (lf 48933166964745)) (node (lf 141303419117745) (lf 999889283538681892) (lf 141303419117745) (lf 141303419117745)) (lf 1026919677798285323)) (node (node (lf 11141415048) (lf 864793388137316410) (lf 11141415048) (lf 11141415048)) (node (lf 6107619411) (lf 1130507970812559392) (lf 6107619411) (lf 6107619411)) (node (lf 2105581) (lf 107759119564868) (lf 2105581) (lf 2105581)) (lf 864774696976515096))) (node (node (node (lf 81000833945388945089052676) (lf 105558217064476) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915996995733) (lf 8265105225299742343240) (lf 103915996995733) (lf 103915996995733)) (node (lf 69825364418591) (lf 138003608223814) (lf 69825364418591) (lf 69825364418591)) (lf 3211569)) (node (node (lf 1253401) (lf 8043618180232095678508) (lf 1253401) (lf 1253401)) (node (lf 1153027620231151776) (lf 1080983764853276756) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66527500755045) (lf 104463537258516) (lf 66527500755045) (lf 66527500755045)) (lf 3359083)) (node (node (lf 87046200935750735069642768) (lf 9150666023434607001652) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 114362699776136) (lf 1130496974085505032) (lf 114362699776136) (lf 114362699776136)) (node (lf 2007219) (lf 792726999885283370) (lf 2007219) (lf 2007219)) (lf 1026943867054456843)) (node (node (lf 26941055131661) (lf 963872580610719802) (lf 26941055131661) (lf 26941055131661)) (node (lf 1761367) (lf 16443031590) (lf 1761367) (lf 1761367)) (lf 3187075) (lf 981868287690965016)))) (node (node (node (node (lf 1335443) (lf 9150611964845915668504) (lf 1335443) (lf 1335443)) (node (lf 1958065) (lf 1116994970625966138) (lf 1958065) (lf 1958065)) (node (lf 48934106505241) (lf 1130534359763107882) (lf 48934106505241) (lf 48934106505241)) (lf 3195149)) (node (node (lf 5436219409) (lf 123151745384476) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974220062870) (lf 9150639012831959007304) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 140752589553824) (lf 104462731952136) (lf 140752589553824) (lf 140752589553824)) (lf 3375425)) (node (node (lf 1269787) (lf 8486466138791496826924) (lf 1269787) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 1117024657037197396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906726061) (lf 855766398478565398) (lf 15906726061) (lf 15906726061)) (lf 3449251)) (node (node (lf 55528894275589) (lf 1035927976699068470) (lf 55528894275589) (lf 55528894275589)) (node (lf 5436448781) (lf 1130534357749841932) (lf 5436448781) (lf 5436448781)) (node (lf 8523800679) (lf 130854635290686) (lf 8523800679) (lf 8523800679)) (lf 7084360455804573614104))) (node (node (node (lf 10000343173) (lf 900818886352863260) (lf 10000343173) (lf 10000343173)) (node (lf 1581233) (lf 9150548936441364922432) (lf 1581233) (lf 1581233)) (node (lf 1794139) (lf 16845979722) (lf 1794139) (lf 1794139)) (lf 3277079)) (node (node (lf 46731190509587) (lf 981902372551442460) (lf 46731190509587) (lf 46731190509587)) (node (lf 12685107373) (lf 1008926169741606988) (lf 12685107373) (lf 12685107373)) (node (lf 55531981545509) (lf 693631314334793740) (lf 55531981545509) (lf 55531981545509)) (lf 3195211)) (node (node (lf 2214830107) (lf 837768492375031860) (lf 2214830107) (lf 2214830107)) (node (lf 98531217821732469624815622) (lf 1053962168028708954) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194343) (lf 91270471270436) (lf 16175194343) (lf 16175194343)) (lf 5637373959)) (node (node (lf 1324114369164140550) (lf 981884782781349942) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 62128917192777) (lf 1130491477735243802) (lf 62128917192777) (lf 62128917192777)) (node (lf 206716307046488) (lf 882809986475393086) (lf 206716307046488) (lf 206716307046488)) (lf 8412535036313332006936))) (node (node (node (lf 9740205143286557491204) (lf 1026920777309929500) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148170899) (lf 1117002666804346952) (lf 12148170899) (lf 12148170899)) (node (lf 794709) (lf 138001460822078) (lf 794709) (lf 794709)) (lf 3227943)) (node (node (lf 1237015) (lf 1053968763756265500) (lf 1237015) (lf 1237015)) (node (lf 105565935583414) (lf 126452293746764) (lf 105565935583414) (lf 105565935583414)) (node (lf 61029808136231) (lf 84672327663636) (lf 61029808136231) (lf 61029808136231)) (lf 3162463)) (node (node (lf 6375596055) (lf 1053941275965423668) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 1080989263351119972) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445818464107209818288) (lf 104464745218086) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 1026922976333217799)) (node (node (lf 58826892337187) (lf 8486367067296275890234) (lf 58826892337187) (lf 58826892337187)) (node (lf 14698602707) (lf 137999447556128) (lf 14698602707) (lf 14698602707)) (lf 1941693) (lf 900803493995544600))) (node (node (node (lf 11543879812) (lf 1008911876090232860) (lf 11543879812) (lf 11543879812)) (node (lf 1098981675319574676) (lf 9150548940839411433544) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 123160269373654) (lf 138002265997386) (lf 123160269373654) (lf 123160269373654)) (lf 3375413)) (node (node (lf 48930482233367) (lf 8855301941074556616748) (lf 48930482233367) (lf 48930482233367)) (node (lf 1597507) (lf 1035951066443415636) (lf 1597507) (lf 1597507)) (node (lf 66527500755017) (lf 855765300040679444) (lf 66527500755017) (lf 66527500755017)) (lf 3539307)) (node (node (lf 12886220952) (lf 8043618185729653817398) (lf 12886220952) (lf 12886220952)) (node (lf 58829979639883) (lf 1103489669972656136) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023603) (lf 909820589123387434) (lf 2023603) (lf 2023603)) (lf 837753097467166744)) (node (node (lf 1351104630041640972) (lf 1080966172667183162) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 52232641372183) (lf 137999849930790) (lf 52232641372183) (lf 52232641372183)) (lf 3252619) (lf 1080947480969510936)))) (node (node (node (node (lf 1089541) (lf 9150666008041444212760) (lf 1089541) (lf 1089541)) (node (lf 1564839) (lf 981890277923455040) (lf 1564839) (lf 1564839)) (node (lf 53332287332377) (lf 1103489672657010736) (lf 53332287332377) (lf 53332287332377)) (lf 3211535)) (node (node (lf 5570207763) (lf 131948912148508) (lf 5570207763) (lf 5570207763)) (node (lf 1414164371814629418) (lf 1117002667207360584) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181492323) (lf 9127657480) (lf 7181492323) (lf 7181492323)) (lf 3547567)) (node (node (lf 50031738740763) (lf 1026915281496997932) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907571876035) (lf 8412724221582542372950) (lf 125907571876035) (lf 125907571876035)) (node (lf 1080994218402152620) (lf 91269800181786) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3219847)) (node (node (lf 15369281699) (lf 963870381587464246) (lf 15369281699) (lf 15369281699)) (node (lf 6376005711) (lf 16845537300) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 720966) (lf 16712130791) (lf 16712130791)) (lf 8043591147639215128600))) (node (node (node (lf 11074117765) (lf 981883680853491740) (lf 11074117765) (lf 11074117765)) (node (lf 16174686381) (lf 8855464081656258527296) (lf 16174686381) (lf 16174686381)) (node (lf 6107586587) (lf 2056280) (lf 6107586587) (lf 6107586587)) (lf 3195163)) (node (node (lf 46732801155093) (lf 1117012562409111580) (lf 46732801155093) (lf 46732801155093)) (node (lf 864795044787683500) (lf 1117012562409111628) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1603336999258325028) (lf 91268860657676) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211601)) (node (node (lf 18143888187405) (lf 900818889976905780) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120453701) (lf 8855464099248444571744) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856913489) (lf 792723701350400036) (lf 62129856913489) (lf 62129856913489)) (lf 128649974218763)) (node (node (lf 15503646887) (lf 8855464076158700388406) (lf 15503646887) (lf 15503646887)) (node (lf 101553901350691461164236816) (lf 137999044624410) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17181909236) (lf 909831584239665214) (lf 17181909236) (lf 17181909236)) (lf 9150404799263056248856))) (node (node (node (lf 109961364447364) (lf 100064014286876) (lf 109961364447364) (lf 109961364447364)) (node (lf 12550824083) (lf 1008916274136907848) (lf 12550824083) (lf 12550824083)) (node (lf 696349) (lf 134703328460868) (lf 696349) (lf 696349)) (lf 3195179)) (node (node (lf 118207768879251) (lf 131949851967516) (lf 118207768879251) (lf 118207768879251)) (node (lf 175926223028256) (lf 1026938369496236116) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805726941351) (lf 738671708655091732) (lf 135805726941351) (lf 135805726941351)) (lf 3318163)) (node (node (lf 35736342749213) (lf 9150566944242804670516) (lf 35736342749213) (lf 35736342749213)) (node (lf 57730333810761) (lf 9150666050922397696102) (lf 57730333810761) (lf 57730333810761)) (node (lf 974899) (lf 114360350015526) (lf 974899) (lf 974899)) (lf 5637767179)) (node (node (lf 10994736881380117200906) (lf 864793391492759610) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14698569875) (lf 1130500274499485732) (lf 14698569875) (lf 14698569875)) (lf 1720444884563640382) (lf 9150485864056349065240))) (node (node (node (lf 647185) (lf 105561572507676) (lf 647185) (lf 647185)) (node (lf 1499191) (lf 981894678385999944) (lf 1499191) (lf 1499191)) (node (lf 14967062742) (lf 138002668650576) (lf 14967062742) (lf 14967062742)) (lf 3522869)) (node (node (lf 48929945329673) (lf 8486403088396713525292) (lf 48929945329673) (lf 48929945329673)) (node (lf 5033746499) (lf 1035953265466703956) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642313) (lf 909808494495481876) (lf 66528037642313) (lf 66528037642313)) (lf 3375473)) (node (node (lf 1335331) (lf 9150422830154240180278) (lf 1335331) (lf 1335331)) (node (lf 129207314768067) (lf 134699301928968) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859795) (lf 11811881008) (lf 1859795) (lf 1859795)) (lf 963853888912588824)) (node (node (lf 97318390243469) (lf 8855419042361449857082) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108007568553951382) (lf 1130525563401519142) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3326211) (lf 8265105198911463276568))))))
set_option maxRecDepth 524288 in
private def p22784 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f022ddc5c30b820e1c300407b80f6306c62485c311fe16ec1d083ad075631a46f38c6e91ff170c2bd8571012e023c0448b9316d2379c083805f002239aa2ddce630ca601ec10f85710af213ac0988c1b189217242e385bb0aae23fc0f78b851726150c03f48ff8b8224844938525124516ee0fd81310b8e170c2bd85710ad2379c5bd81ef1236249c47f85bb07f6249448b846d082a32125bdc06517162e145ca8e8518fd2dae020807696b30d3c60846538436087c2b8857909d604c46248c1b0b92171c5dd8e6d0aa601fa2fec5c50b8228342928a0880ff17142e18b311416047446c407b843e07ec2b8857909d6312460d833d00f6086c03f8b8d17d6302c04483ab0bfa2dbc02e85c90b8e15c42b48553182a16e460885411616206c2128b5e8bfb00843298055036a182c00685ef0d520cd203fc13100f6086c737833d043e15c42bc84eb1892306c2e185c100fe2dac5ac83870bf92d6602e8b5896d7170c049808f01122e1c5b48de71cfd01fe03f809701122e4a03dc33d043e15c42bc84eb0262306c624807b043639bc7438b6b16fa01fa5b5ce7b0bfb170c2e086010bfa024c0478b6d16d62dec5c08503165d18061d383ab18cd17f60fd85c50b8617042fe8bf7177e319c63f85030cae282459785f7023e3a0a2fec60118fe196c32985fd16f61ac473e46018b8a170c2e08bb917f2140c17f8a09165e0cd408f86b30106180431346538ca6196c2f785fd0c161ac46304e87843e086c0fd8c4918362fac6058b6f0756023c73d8c0d05fe0cd435486b10bde17f4305865b00aa000c0da4e858cae054c2fb8e838c42020a738c0830c3a18842f785f70c161ab4630ce7100a901ee10f81311892306c02e807b16b23182640c083066a1884631c70f0d59318610d8c0696b30cf40fd85710af213ac2e485c70ad201fc1b285530b7231842a0881b16b22c2c5af866d084a17bc5fe865318fd31860fd8c7118c630041d582f918fe0cd45e1c65b0dbe1ac203fc06503f615c42bc84eb0b92171c2ab807f18c231fc32986570bde17dc336862116b2150c6348bc319020eac0a9808296b317142e08b59141607641184c6180ca17142e08bfb17722ffc1d0854302a62d64505808303b218945ebc675046107ee026804f17ed01fe03285c50b86170403f83a10a862d645988a0b03b208c433685ef0c3a194c0418c7f023e2ee203fc5c317f631a463f83ab1d0501ee19e821f0ae215e42758c491836170c03d807f0126025c0fd8c6117ae2fec6348c7f1d07196c2fe86b106723a061f7847e97af17242e385c30b82379c2a98e7b17ae2f542a0850316b131862e18e831bce086c5e541fb812e01ec73f8e8118c207ec741c21b181d07ee02e80350b9617242be857b0af215c42b4836509860fec07580e704fe005c05181b7039609dc5f581fb035d3a0610d8c129cff310403d8c6117e231fe0c281b498c3025c03f807b0cb617f43588c33067a0cd419c82f907e231fc1b28c609cfb0bfc19a4e7b8b8617041c34e798b96171c2e2857d0ae20a5417a82d69257081c03b492989a2309a491c5c1124624a4295892a8cdf1c7c33746358e1e18d273bc5c90b8e154a73ac6351ce71c3c31046758bfa19d2738c005066939be031806517752df604b808f16f918c638e86309c8b020c722860a9cdb150460a46438df6190a735c3fb01cd39a610f82949ccf1c743294e658e3e18fa731c5cb0b92086c1054e618e3a1aa272fc63f1cbb1c7c30f4e5b8c8e05ba72cc03f00e5196605180e48c6f18dc37d86589caf192472ac71f0c55394e01a80769ca317f432d4e4f8e4e1bc639086f09c9b196c04185fd0c4904c62e285c30261392e2e285c3025d39260c281b2826302ac0984e47810619b4722c71d0c39390e5cb872b807a01ca382c72b0a92181630287049c83163c2ef8e3f9bba16c26f0c1a91c0d1a1e2c78de08c0f181c3434e1d9c3a1a2271ece251c6338c43914e3b81c20a5271cc58f0bc1385e70b86889c6f16d471ac2671c671c4c33cc7210cf138be2c58e2e8c071c54301869b05b938c630487110b6938be12882769c5b168c2c385e70b7538ae2c385e30b7138a62c785b49c4f182434b4e258b361782711c2df050e1a5c340c7250d0138860b382de8cf719ec16f86030d35387e3918e1d8e4a19da70dc24504cd386606c82868e1b1c342b24e178e4a1c4270ac5870b71384e3018685050d384638b867a9c1f005c00c84b29c1b1c8c39286fe9c17166c16382849c13004400c8324855f0ab410d82ae9c0f162c15c827495a7381c56984ed09f22b52569cad909de2b4a703cad1159e13cc56645bf8bca16fa157c5c5055d381615d85d88213042402f4e038df618da700c2b504a609d26ffc10702ed37f62a882170ab537ee2b9857f07fd37e62f385be9bef167c2de4df5820e05e25c0c4371bce2e0236bc71d0dad37ce05180cc91f323e415b89dc9be3161c2df4def877237b6354871d0d79100e201857507f9123e24785d897032dec2218b809bd7162c0d484ca9bd30c041c14de7891a11ea0d6c36500bd06860d681a1003937962d984bd1bc71c4c372c7210dc937862d98ddf8bbe37763888b218e4a1c8a57ccddd15f2102c5904ddd882210745724ddb8b2a16d26ecc5b50abe09926ebc24d05860a7a6eac22903e90ede1d983b71591) (ReplayFast.packedGroup 6 0xeac2e185c10c421c3c356833306720bdc1c085f6981f0d2c10b8c49075615c42bc84eb0b863a5423d848108fe0fbc031804905fe0ccc35486ad0e3a1c3c35e8621077a0ee41ba8a111793047c0414a118a7a17042e28a110a4e0dca5d8c6210e1e1ab430e871d0d7a0d2c02485c305fe3a1c19984d707de2fb423c85431761282e26b8a1517d90dce2e285fd141506de74a85c3036e0234048837318d2379c5e943739d2a06dc0468091011e2fec1bb829d0b86170410983870b8615e42b885c10b8a085c27583731bce2f545ec8bc90a063a3a1b9cc751906140c1b94bfb8b862f346f38c2286ef170c1bb8de704222f2a1bbc211181d0dce2bc85710b8217147488bfa836f170c2e08387036d0a061ab83b8836f3a541408b5d18ce06dc140829d0b8217141b9837713d12d762e1847b0902054402483a3073a18044918c751bce2f5463b82170202308416d805916ba05c2140ce77050139fe0248e7e9cef06dc03181510092020c310870f0d5a187c38f829d1d2a170c220847f07de248c199863f00c6002c73b4e938092316e0028054976312041de41b78b8617041c38e9518b618040a88e9500c6012404186210e1e1ab40db8219181a302c10c82ff0092170c23f83ef16b20cca0dbce991d2a06dc140c44118cd06de03181510092020c310870f0cae1ab430e871d0c163a745fc85f7036a06dc006800304fe0a0419d805117620fbc7494e9d80c6012404186210e1e1ab42e182ff1d3a11fc1f78333069e2ff274ec2ff0092020c310870f0d5a170c26b8e819d020cea74cce9518b631f4300815100c6012404186210e1e1ab463982ff1d323a6e1a78c8a9d3301242e18e8106653a5e1088c1698b73a5c74c83a318b53a5e0a880630092020c310870f0d5a3a5c74cc21d18153a5e2e1847f07de012462d82ff06660d3c10e8c109d2b10ec6204a158b8e17242e085c5075e150c2ab8a150a56283a749c0ef01d53a462758e8f89ae2822746c4d3191d39f608e88d698cb01246398e7d18c93a2e01080709d0f0e6c02482ff1d0d3a260248e8786960cd2738c08f0752134c7384e85870e313a73fc4cd1c99316e10e8c0c976b32341fb8bb4978f2ed462d80a1053a049a5d9c219180d2eae73785c30b8a2eac500812701422eca5d5cbc7053a2eac60985db07ee11ca1bec50306f939f6013834500a939e630786c09ce30d440248e709cef115409046018c0231cc1d18c7c9ce718740414e6d85b60a744744be3810623c430e871d0cda389c60481ed17c539ae26b8c7e9c9b39340da470b8e421c2c2b24e1d8b86171470e82c3058e28024c2c5c30b8a261451c82cb13a538d60248e349cc70a741664e5f8c1e19c272ec04900b1391e01e80749c6b00940284e2785b608ca098c131036d38762e185c5136e0b144bb46918df61a42642c6350c8117c600780831cba17c2331c6df0cc52f1e5e3829d182d19160a880630c891a9638786a498f708445f546b38d2a1aca322c2cd02421a4c36f864498e3187c0414c61853a020c72f8120987f301414e8c1c98030124042806d00a62f9e307861897bb0a740ed4bdb80ca076a5e2c2c505b92f06393868b8e421a2a5dfc6c70d2a186a0ffc1ff1cb12eee0ba849697731c5434d4bb39766176c5da4bb78b1e16ca38ac7170e29189631280828d971c843654bad848e099a344c2dd1c4e1a225cdce3304c92e66119853d0a752e567258bbc9727166423585e0971b091c13249a9884a26a25c4c4ef1bc92e1612682cb05411c8e39287231c7118ae315871f0c192e0e12382a10d121c9438885b2970308945bec22300f52dee73d8c6696d32da45bd8b8302662e125bdc13f026a2e625b4cb9b176e04e45c34927848e249a48bcb69122e2e32329c04d1c92194c0db4b6983e607bc5ee4b5d8c96183e387860e963b140c5fc407b9cf601ec61b492784ca387415049258e4a1a22491c34f18ed248613288ff9c6616ca0efc65f0cde08c203dc07b175a087c03d8e79043615c462485c30b8215ec60385031c962ef40ef8de71882110c61f83ff07e62c720efcc490436301c28188ff074e019c60d85c90b8e155c61d80970a86077a48bc1ed1711042601b810891ff087c5f846f99c6a16ca2fbcbf909ae319a03dc07b0bee1be230bc71f0c2d23c672382308df3087c624865d97ee133c60045f780f631242f7c4d709a231c20efc185009a17142e185c1166a283c0ef811f0bde020c3368621046617dc16c865705ae09fc72441df8c3a1974041811f03bd182630487230bc1195659086e28ca7135c60541fb8e3e197a098ce730cad01fe0268c7e80f704c46248c1b043e15e42b884eb0ca601ec03f81eb03da195473d81fb0a0639645f341fb8c0207ec2e185c1165e14c437c85f70cae31fc5dc844117f119560f681eb00ca07ec2e185c10a8217f411581d916ba2cbc29486550106047c5e2465583f618842fb865718fe17ce72c8bda80ff194c032821f03f604c4624807f1772061463f86550be6197c0ee85031cf62f022ddc525166501fe329821f0ae215e42758c49183639ec73b85bb00fe150463d45bb8b8617042818441165d01ee329821f03f615c42bc84eb0262312460d8e6300f616ec47f81ef11e123fe0328b8b170a2e1c63f8093028e3932478c5c50b86170448d88f1124220bc281811d070e)) (q (ReplayFast.packedGroup 6 0x1c7433685c11c9239fc1638b988713000c1c08059043a0e2460a836318210e060a881470702189a2abc55700b2047c03180490106187c38f863f0cbe196c5f9829d024e00240ed81eb03de07b42f9c5f31715196e310870f0cae187438e866d009217047248c7f04fe1334269853b0a7a08cc70e8c568aaf016410e8c0902a22d641c44059824a306a001cb7b000500161628232800730cc1d78125023e170c2bc85710b8e17242e080050aae000c10f8c4909d601645988bed09ae16ee2dd8b2e80070ebc09285c70b9200142ab834b023e01242e18003043227fc32d8627189211fc23d854300b20fbc2408bc88cb700140018219023e018c02485c30b82020c30f871f0d6e196c6248c0906fb0df4742465b800a000c10c80630092020c30f871f0c7e187438e86bd0c16047c09283af0b8e17242ab89ff0696196c14e86a88cb7170c60b854316720ef42ed848108f6304a001c3af024a171c2e480050aae047c03180490af215c427580030106054462480591839000e2b8857909d60ebc2e385c90aae0d2c2e1861d0c421c74387860b0d5a195c50583ef08fe196c00180598a862cc2001c3ef0092300c5da805500b2000c07781b304fe03aa32dc5710af213ac2e18c1d17da30a461285db09ae2cca002c2230442170c00281510c4e11fc23d83ef0902196a002c34b00c6012459a80830c3a187c310871d0e3e1c3c305863f0d5a195c354829d17e6392402a805904fe0014077833307de03640758bae966b2cd41a5821d0713018c02480830c421c3c32b861f0e3e18fc30e871d0cda182c08f85c117d630241c48055099a0004001853b024e06cc29e82c304652cd6092821d18091aa608f806300921aa24ffc5c30b82171461f8c2913fa280429289fe9663170c2e08b39166a14ac5984bd3983a2eac6144125842604925bdc39d07362dea5d5c5c30b8a0a742ed8a009723140c633491b823e018c6468c131cf631e41bec2ff06f91aa6093800100a9189e0a8815318a9049610a8124826304c40414125824a047c10b8c4d08e731245f985c30af215c42e085c509ae13ac59789fb166614941088b31181208d40ec891a824b049410b81b78b8617041c38600824b04940db815100c6012410b80830c421c3c35682f70676187438e86470c16170c23d848118d2379c5e98c6d020205bc71a813517ca07fc5c842f78b8611fc1f7804918e63a6c17b4125823e170c2e28217024a2ffc60185db14020a7463d412582a2018c02482170106047c2e185790ae2171427585f7024a135c4fd8b33053a04f62ed82111825049630f871f0cbe18fc0a8811f00c63a5c14e8185024a049c0ed809d03d62ea409e8e42865f189c19741b7975611cc5f981b7023e170c23f847b042e0fbc2408c49189a170c2bc85710b820d2c50584d709d61aa45998b2f0e3a149435e83bc979f1aac5d8c71f0d6d11ce2398bab873a0e8410b8c7288e706dc2e1847f07de085c03181510092020c310870f0d5a282c30f871f0d6e187438e860b0b8231cc636836108e60e1c6334473823e018c749837d08e5282e024834b05ed06de0db8c4d036e047c10b85f78b8617146378c730bb6280414e84738422302a1c4c0490106187438e860b00aa000c726432f8bb611ca0dbc11f00c601242e185790ae217041ce834b042e13ac0db8c5517e631240a984d701062ccc597861d0c42149438e870f0d7a1ab41de846b05ed06de10b834b073a047c03181170092170c2be85710b820544041861f0c42188c38f870f0df618fc35686dd05ee0fbc1978389003208440db8baa865f188438786ad0c3e1c7c35b85710af213ac1ce811f00c60cbc7448a0b0bee135c1be8c7a941732341f88c8a865f170c17f832f18f231f42ed8b3285ef0ccc19c82f705fe303c2fb8c7c92470844604462787e22ff20dbc29101d9047e74a81b7023e02340478091070208545fd411f823e30ca2fec0831cea036a08fce950b8611fc1f781b700c6012408f85fd0442312410f83ab18a60e041a781470202020c30e86210e3a1c3c30586ad00a6001419945fd823e248c0db8e9500c601242fe8c4907560cec356870f0c42020c0a3807b0703170c1c045fd8bfa0e8c2e181b70b82088c74245fd836e17f41a7822318a517f608f8e950b8611fc1f78063009217f4041861d0c421c74387860b0d5a316c19945fd836e3a542e1814704460e066288de7179d047e49185c31d2a11ec240847f07de06dc0318049073a0d2c1c082211892087c60e8543077a1b04363870f0d2a1ab431383390106047c50a438186960e7449185c31d2a11ec240847f07de06dc03180490cb631242fe811f01062ec41c045fd8ae215e42758a0b0bf9196e1a5839d0092088c10e8c0917e6061432d833305ee0bfc6078c4e8cb7170435486b10e3a1b7c35e865b077a06d429e84cd0a75248e1098922979313346114923836e3a540318049042e31241d58bc906761ab438786210106051c4918215179d248e2e18de7042a314219dc3ab0b8611fc1f7804906760bdc17f8c0f0bee248c19c4c0f8b8617041c4433b8756170c23f83ef00920ccc19d834f09ae2ff25e4c1b7042e31245e484d7042a2fca5e4c0491d2a170c23f83ef08f6120410b8c490696303c1c083ab0ae215e42758063179217f61d585fd18470ce46f683bc8703) (q (ReplayFast.packedGroup 6 0x1347244373828e0dca286c5870b7d13ae2c38df68997161c6fc44c58b12131213cc58b04f109ee2c5827a8993170428742ad8b8a0ab2224c5c30891131e2e085108897170c225444d8b861132223c5c3088d130e2c484c288ef162426544738b12131a220c58909910e262e0850c84ef162c13b427d8b1609f213ac58b04e90e062c385bc8563171415842ab8b8a0aaa1bec59f1c550dde2c58e00800300045b84375820619621b9c063013a04cc090433b895e0072197c2bb040d0bde2d085b885e7024c16d822e85e319bc32f42eb891a11da170c03500e9076e36f8692836f01340a88e631c92195c387868e835b0bcc2e882ea824f1a5435d40838e3a18f2039ce4b177a30b4041815b024e08642e585c30b8e17240d681db053a06dc0e18207186e0b846f3855b044201cc2e385c90b86379c2ad85710af213846248c3b142a0dca039c5c10b8a309c0398c2917f614fc50742e1853a170c2e28c1b1882110c47781ed17c1076e5d98126836f00045ba4083985a171c2e581ad05e2049c10c85c90b8217140418c2117aa303416d829d13be27641108c7d0a4a154c4ed4083824e06b42e385cb05e206dc17b832f053a076c10c85c90c02020c0e1892a81070a740a882191cde15e42b881c309c20b8404185cb0b92082c2e28c2917b2245c736432f82a2171c2e582f1043239bc2e48c05182e2f2c1d3809305b6070c2a98c150a821d6c5f140838106140c50842f78442049a041c08305ee2f340448b8685ef024c0438b8e85c3013c61940838106187438e861505c22f345ef8b8f026a00ac0f8806c85c3245c47841db8b8617042e28037006a2da4433886b06ea218a0dbc2190002170c2e085c516de2dc40db8b6c835b084c093c127172904f601d81ac824f30b461b813d0882049a0dac04d036906de14e82db13b2274c1ba89ce8367188c041413d842204f20bfc84d058e218209ecc07042e04f45ca416d80320ca209ec5710af213ac2e085c502da313c5f98c4d189211cc26b8503027905b62b8857909d60a740b68bf918ce31f426b823906e505b614e85710af213ac2e085c502da140c50485ef0cb905b62b8857909d6170c2e085c5180631cc64784d313f628241ba89e6827b39f450441318df618ba092c5430775047e16d816c80e730846028503185100161e0855a800739843054001972a00045be821500030004048808f011a047c001800500e62fec5e98c2480e7084c002811f000601cc6248e7b189e140c5f98c490b8615e42b885c109d6313426b8b2e80f71a7c34e82e080e717142e1811f000a0a740018a010b8227f42bc857109d627ec2958c031d1a31ca002c11f0002023c0488003011a170c0028bfb183a30a46028c250432176c5f6807312522cca039c001011e00140018c05043205fa002c9230426000463d808d01220ddc0018e97023e17dc2e185790ae2135c275813d1665000e000808f023e172c2e38217183a000c110807280030494000807b0446000600081b704420014626811f024a049e2e585c700e6000e176800280e715f42b8829080b305dc24940058002170c2e083a31d0a00041d483a3000a39ec5ae40059cf631e2001ce1d13090006092800100f6088c000c0590006047c03180490702020c30f871f0c7e197c0028131000231341c080630b8617042e2829d13fa049c004809d03b607ac0f781ed1cf62e44039400182620014001838100c60124041861f0e3e1adc08f85c30b8200041be8c48800304c400280030702018c02480590002086404186210e1e1ab430f871f0d6e197c31f811f0b8617042e2829d13fa2804093800b001202740ed81eb03de07b40398bab0a563a0448d407397522e5c5f4804300e504c65d98000800b0884000c0030702016403180490712020c30e861f0c421c7438f870f0c1619b431f8657036604c4626811f0b8617042e2829d13fa39ec0008b1d18050006001838100c6047c14e8127000202642e285c3140201247248c7f00a209fc00280ef01ca2f1a098c1b3026231320bfc5790ae2138a098c1b317ee06cc001838100c601241c480830c3a1c743368059024a047c2e185c70b9217040bf813118e6001459b85230aa62ce2002c5c30b8217142958527000a27f20bfc1b3181504c6041861d0e3a19b42e085c50262393413f817f1c3a07a40f5822e8367000c1c0806300920e2404186210e1e195c30f871f0cbe18fc30e871d0c1601640d982f7053a2fcc7358c4885ef15c42bc84eb023e018c2e185c10b8a27f4500812713f6002404e852b03b62ea463281eb03de01140398b96836715c41c4857909d6000c1c08059023e018c02485c30b8217140d98bf31812312426b8b2f1c9a2ccc0bf852503d207ac47841b3823e000c1c4838100c6012404186230df61b74310870f0d5a06cc601833b065e2ffa0d9c11f00060e242b8857909d60e0403180490106188438786570c3a1c7433680590b8217142ab82f70a7a23c411981eb1c3a07a413f817f03650bde2b8857909d6047c2e185c105ee135c2dd8b3085ef018c02480830c421c3c356805905ee32347388c8e8aaf170c2e28c170ca6135c4fd82cb16650e2600183810aae0e2462680630092020c30f871f0cbe18fc02c811f0b86171414e8a01024e00240ed81eb03de07b42f980490106188438786570c3a) (ReplayFast.packedGroup 6 0x32360f1820699171034209841915f532160bc8c1102ed306e2c8849b183616ca0dac4d70369320e30c8627033531fe71885dc98fb111409645fd8292024c2fe4bab97b6198c5d54c7b827e04cc65b4c7982ae0fdc06d468f8d1e192a63bc02902720312365c1f300e117d623885f50c750fb636583ec98eb07646eb4c738a4e0b1c5ca4c6f98de326c1ad8d9898df0d3c1a08c9898c3123c089436398c237241b18dca98c30d6c6304c6d868a0d441a78dce98d3061432e4c678e462eda632c8ff1c3531861ae8dd298b7155c3884c578942131262ac57f0ae61002629c5eb182d13a633c826a89cb13a42b984e498a3163c2ee4c4f83021972626c2c51c71312617f83789753053c5d44c418cf2099261fc49b097530ee28c84c28d5309143544c379cbe08c2619c2c71c4a0b74616c61d0e59194601383450ca130a625084e6984f053c0a88e22984b0be41a08332984706040da4209877208243604c21806a017a60ec39b07160de418b86a50d7115661ec83090b09040e08180e68aab15542e785588d3b053c050813301e21a72577c75b0b6d27ae4fb845d13d52af655e845308a22ab255ecaef08ba2af25aec2b316b91e863d08c1d0f0602fc4554c1d817603043f947a18f42210c05e895298371c4c37284ba982f171415985d8982b16442d84c138b521612608c5ed1c0930362d18e149817127425d440587ae1012604c31109fa12ea603c58f0b61301625084c2942b131426180471429300e2d483fa965f149424e8b2f0a09300624e86e30bee14125ffc523093e14125fec31f064200725fdc05d022105b6008816c97f30b1c16f4bf7844a15225f9cc951ab20d146ad45039aa635742818d6697db18f43814beb893a12f4507ca0f0dd52fa60d1820497cf068c13e4be59ae2333c0f78d8097c70bfc2f842f582ea0bd25f0cb210bbd2f7e28c85d897bb14842ef4bd980ba0daa5eac5330aa52f4e21280bf1c6d2f362fc867c97970b2c3434bc98e2619e45c64bc7893a12f237ec3a30df9181e2ca86069787384c3944607850e16d4303871a93a7162c4e94bbd8b2a0934133867f050d2ed62ca824d0586388a2a5c2250a952ece09c8cb8975f33cc692813919992eae0328624975302842fe4b99830206625cbc0cb04f92e562cb85de972300e402f4a9189fa13e45484a8b89e613dc2778a8a8e471c8c3884b8f9bc616ca5c5c49d097d2afe22e8abe970f15245c1c6050e310a2e3ad8dda85070a0c2af828a96fb2f9c036469f80621a7a5bdc3e9085d18ae1ad83e900a618ac06245fd809617f25bac04700392dc62d08b6f8bca38525b6c5a70b090bc611782f117b52da61d584cf066903b605580ec8d37384434d4b5d859e09641554b59859638f259cc49b09792cde0d182748bcf179c2ec40d587ae1122067c0d50022033a59ac5250bbd2cc628985d8965f12ec31e86f28bc7178c2ec4b1d8ac212fa195c5190ab50c8e1918015065528561808324942338542b984c4941f18541324a0b8b520a4a500c5eb0486154a4ffc2b9035209f24fec5e90782125a4fdc245058e0a1a4f3c57f098a130c02383030649274e15c85d8930b094413c492b857209da332c5f70cc924a62518388924716a407083fe86df01741b7491b8bd6090c17a49178e2616d2477c4a7094a0072435c2b70bb11d6e5dc82de8e4b18040fb472183c60aaa151c24705451c7e03380650e191c7638a86f28e2f08f4176470f8e2a16d2386c49d0a111c2603383a70c411c1e02080748dfb0bfc1a883350006015237dc0ab02551926036864902dd1bd6265850d02f51bbe1eb8475088d1bb608a80e489630294095433b89620cea374c2e502ed1b9e0328c608dc31a1419242e985d20b9c2ec46df84a209d236ec48d02f91b560108357072a1b4e02986d197ce01ba367c4a30985153e728850e8a9b153c2a685d882430a740a881208d93033406a80a704e91b1e17c83328d77028c07646b7808e0c92324c6170c911ad6123829e8d5b0e5403746a984ca19e434c82dc8d4f036c701853e8d47188472d469f87d2031234ec0db190a048a34ac0c5026304c429f42098c1e0152102c2090bae08120efc1df03b91a4e00b80ad04ee06ba347c60f00a11a1618283030b0919fe34086768cdf178c6f8466b807e01d2333c0e7052f16a4148428f851e15dc14b465f97860cd232ec04d1c99196e2ca8b828caf00dc068465380ca2f72140c091050119460308c00855f1714157464f80c23a2a02ac04900a90146024805080af012402b40538092014a090c063024101c6030807083bb01940ee412380c6048a19bc04f066d0cd6027833480db0184036437b80ce0dea199c04f06650ce6027833881b7012c06d437980ce0de2037c06100dd0bde2c382f68c9b1c5c386463f8e2e1a1231ec7170dcd18be39086668a231c3c288462d8e1e1b3a313c70f0ca1188e387862c8c431c74739461f8e3a1ad230ec69f0d39185634f867e8c031a7c33545ff8e0e1bd22fdc7070dd917e638386e88aaf1c942ab45f78e4a1bba2fac6950dc117ce34a86d28bdf1a5436345db8d2a1a9a2e3c6df0df90f5637d83d48b7f1bec36e45bd8df61b422ddc6fb0c9916e638f86a28acb1c7c32745578e121592231c6d508c50f5636483d4801f17fc00745438bf6003a29fc5f9001d14462fa800e8a1f)))) (q (q (ReplayFast.packedGroup 6 0x117c28c8371163a09a41be83710a322c741348899032a228c28c8899093a146c1b88dd91a121bcc42885050a42392a134c5191132065424e85cf11363a6c3798e110c7a09a425e824509de214460688a0963b22640ca83711d522c741bec37d11412c7644c81951146163c1f38b1c9d533a6c379863d07d62e2a752c07b08ba3a92753c25916ba0b3c2d1821905213a9628d8ea388be209a750c45d08be20e274fc45d12893a762e78e889cfb115c42a4b89893616445c4432d893e14ac1964e7784860bb25e6cbcd04d5389e22d89509a9306ec1474d4787ae300a11ac4a10b4e08d2684c49d048a166c749867d0cee17e42ab83e117151de605f8778963b16d438986e50cf209ac13283eb16392e6e0ca8a3b9736376a326c4571475179e2da87130dca19e45c583eb04d5178e22b88408aa308646e744958b4a0fea105c461154d07de22e889883eb164473b407b9d2207d40fb820b0c9a224422c88a9116a20ec4148e870b8a22ac24e819500f62d7415985e710a622cc2cd8de509fa220c121800480f7082c32681f7105220ec45581951122116445488b51d0e17141b8887100f622cc2c385e3070a006c00a8307061206bc7138449114a0a9415385850b461254429407b893a17a42c78de509fa01ec44141f79d22082c0fa864d1d0217a42308ab11282240c74385c506e22a9c0ca81f7155e161c2f18c171d160e1400d8015060e0c240d78e2708922a8415282a70b0a168c4c9849581da0b1c6848d4907ee351a0fbcaa7032a12742c784951d162d7474e867d0bfe07da24ac49d0bd2379427e8a4900f70f040028551092a0894290815b00f61412326c45d08be20e4748845f08ba228c44e85c506e2226424e8e7d1142161c2f18385060e0c24713844911260a9c1e585990b0a168c2cf88510c9a3a6a73ec45f08ba22642c7845f08ba209c0ca849d1cfa17a46ec86f30a0a379429084fd0aa20f044404e9d954e3a5c4c94e9b91461bdc44d4e9982ea124a74bc1951d27091413241f783ee1412742c18f18ad2c7e205841d163d1bde24f852b0a0918061e0855083ef148450041f584160dc40ea8e911d263a5c0fa883b115e20a444888ab032a1c3437986f70c7a18045c5839903ed07d62308e811d0e240c4a08aa7155e127438681950de61bdc31e8601097a07d427e82251d093a5e749845d08be228444e837103aa082c748845d08be226438686f308ba117c41c8dd98e2a384422f845d104e06546ec83e704d53a561598259059e0ab2749c5c5070a0c1c2f182a908913a4671f83849d1f39f4740889108b222a2740c45b08c22a9273ec45d08ae117c44b420b856e082c1b881d50b8a0adc2f18e811d0e39f4746c8b308c22aba745ca1d08c221c2743caab08c222ba73ece871122116445485e91cfa1624455849d0e1a1bcc31e8c0911063a261e084909d0f116c2308aa5156239f42c48aa70e1a1bcc38a8bb709fa08fc742c00514913a062e282b70bc6117422b845f112e227445188a11cfa163c2b685670b12226438686f30e2a16d420583fb112508d60df84e6841708d41c2820b002a01d273fc52b1c9901ee03d86f69cfb17a44354e7b87be04a42244e7789de16ca73ac5a509c139ce0d282069ce326841638af29173102c45c4b9b848a2e6a435c5c510d51d2e3a5840289d313a42da4e6f89f213ec54b4e6d8d1a1c3e2c7870e9cd70b0c1454e63858e0a2a72fc019002a034272dc3d9003939462f484909c9b166c16385de9c9706fc2724e498bda12441d785469c870b145db8e170d6938ce5d68e33176d38fe1848301098538f62798b111bdb37b43944c1589e6305271ac52709e63902718c0ab025938ae27c85489623165c29385dc96132c245884e278b420fea584c5271611388e292852b1615387606080bf0f15384e208842714b513a627487129c0b007412f8e0187b616122f1c5870bc512562f484949bf30b142ef46bb8d76044a2f3c5870bcd2c3e2918b0e8e471c8c2da432d865a13626fbc5251c8137b638a8bb68c9b091432686f29b93149c5ca4c9b89a6326a64cc71d182932360d2847698ef08742a94c6d814a034a60ec41b083a101c53b4c1b88221fb2104c09104112d662cd8b588c93021c32446e782a21b9a349c0a30d252e662778c1a96730bec60e4a918a2e3232494c09d18ed1b2e01586ca86c731b41b14767804a2e623b2c4ef15211ab604586ac800b17a400246d581161b523b1c0931c4d1d261cd8c988e8713b459c473f858e3892327c0850c9d1cbe1298dc88e4b145449446658e92146c28985190cca118403080650e7e1cbc392873c8ccb146429e86650ec50a8e031806505451c9638f81950e4a1bda332cded00c201943b387430a2606543b281f70cca1c7a6f6c51b0ecd373e12c82908e97300c1ba47498e9211743a54dc9856a0aaa6ccc4a30a2a131263dc58305290cde17c83368d7703ac35d81149767010c069489588a2117c22e8894952731ec5d98d1a8b3b16742c9859916c11f9e546845108ba1f9a546c7ef08aa1df227ac4fb09ea13fc5a64a8b89da13ec27c8a92950f2a345458a8696fb00845be4cb9806e028c08280cc996f209c4168315105112b6256801c9937163c71f85dc99330bec1c5837896fb02145be8050991f00cc1aa84b9063111ee222847a8ab300542ac825101a1) (q (ReplayFast.packedGroup 6 0x3cde16282de9e5314d43924ec184a2304a333c667051d32be1a18cae8bfb02842fe467f9d2619fc4fd49dd9e52277275fcec11d7d3cbe14a80af0b093bde2d48e009da3095412b801c94bf096c12e801c8fb71f6c3eb842b14bd1f6e212841d0fb5377e2c78dde9a5f35ec6e1829d1a5d31fe2c78c7e93bb2774165898a9c27086c14849119da2384c77b8afa8fa724443e94ecf8b520f6c12e85848837106c7978ece9e6b27e45c6895c9e6703841474b7d993a2df46664f31980616a45a4c5830521106e54f8b1b08362d22797c421083a2a124bfce4d12fe177a796cd931afe0b6c69947cd85861f32795c9d10596260a794c2c712ff0b144bf4f27814e02a42c24ded84ba0a42594c2c51b9128c62c88b28923337b462847d38fa628c2488c9190816246421287d08ffb244420584250ff92cb61168baa95c7056c24b4adb88321fda48cca2908321f3a488c7ef08322b6a211c9191222108c2068a76946f2c5c40f840d16591f4e51b840d0fa5242627c890894e71494484c2c70d0d1fb6210842d0fd91e46484840b084a1e42484c90908321e3a47eca730842102c47e4a739212105447d4a6594ca10842058a7294cb299420a8ae29e4b286420a8a289e473c8c210840b14d93c8e56d841514b9246657387f9082e29a2488c7df0812201a3c9c911123210343c94f2181ca100278fc49d1811272e2c7859513953c7624e85049e3707445c881ca9e3313c45af4f1787820db24e9c5ed0a3e274a4cac45108ba265254ac19515293c5678382749e270b1c16e4aed8a4a2e1c60342838cba0a0a4abc45d12ad17e62fc8aec9e2330b42ef4abf8b3e2dba3d4cabf08a21ea255fcabf15e1182623286089e1f08643974f0d88561fca785c41115bd191604e86449d5b11644c944bd9d5a12f2784c5a50b0a12b625584ac8bcf06542f34b2588162c9273bc4f91bda3ae2391c58f0e452e4e2f58e768e1f2e4c38787289717104420e8908941f283c5c54f07833a069c00e4e3b8b4e06fc6f1c4ab09cd12fe2d48e3a874f165425f4379874e0de2564c40b1475179e2f383e507ce2b225f0c5b11bc62f1a3ffc42508161ffa561c45d15851bfe5f086fe9e0b06cc2df84709e07091405f82669e0319545e34eff8e7e387c7494efd893a141a5f5c245032a2faa34dc69b04cd3bee22c8aa69df3147c2ec4ddf9bbe16d277bc42914d13bd60d484729de70f642c24ef18a4a3aca2a4c2290a913bbe19084729ddb11645504b839d622e0c60a4eeb8e3217ec26d4ee9894239d2773c18f1dcb12842394ee38a32315a770c51908ed190e321853e9d0b14647424edf8a4a151a76ec01300360c92227c03b03990df61be844e96db16242508b6c9db7292422c8a5e9db311942fb4ed7835611da768ced11c253b5620e8421084a1f6a62dc591093e316c60a4ed38b36177a768c41f08462a0a767cafd084e29aa766c68103623b2e12285950509384e40787df08361fe260ececd183a384c7654ecd9da23b3c7664ed195ba2bec20a8a5e9d9f102c2108a6e9d9b2a0c2048b229d972b9c2078a689d93163c2ca8591138d3b1e073828e894f129c0cf84409d8b127c29185069d8706f42734ec18856104421387d89d7f3afc20c842d14dd3afe3ed84150ffd3af60d584729caf031472b816e9d770c041c24eb98a4a314275bc5a7037e12842714eb588da3142759cb87176d3ac629384f30a8d3abe0e184e48aa32d741678550969f065427c8a958b1e3aba544ca9509f213fc5444a95969e13f454a4eaf976e31066f287130ac23102756c55f141d21ae28d886a9d57091471b4dc786be0d641a68dc69d53378c2d84327808a0c9a753c4a7033e131274ec51918092f362d2858495932f345c548a19592228422c88c89593118422d8ac8989f024c6274e9b858e376c731871109062c847124e4f9c9e3a2622c845b11313a1e7438a2108c221da743c45908b621ba727cac308c2230a465ce4f159611844654e4f88b2376622d88a2928b25144a1c94308c221024a2c45908b620e2421c94508c2210a5cac52b0dee393c5ca4cf188a6224264cc99308a62682301c6030b652e3e2298a1c95db2bcc2298ab095d72bb455bc453154d0ac612c82b08d530b1c3544941971e302a3d4c453155d113e3d48453089e2a9248bcaa908b22bda3d4caa308b22baa375c6f709de3262358c94f08a62502332c45f10f117fe228845d1571171e2e386b080f701ec1c345f988a2117456045f78a56165c2ee44bf848a1c2c48b437d88a2117422b8ab684d302f43d441d78ace15ac270407b84d23a1c6ec807b04d2075c45a83710a3222ac28d8829032a1274448845911523a744418311097e1b8c37585f70c2a1bdc2828e93115a1484725885283af3a246ec807b04d21464332837104163a6c2308195093a2ac455781d7143a3a9c4c982451d023a741be8a49019e1f8c05d82670cfa17e45c584bd068633c20ebc195093a173c6068993048a3a4c163867d0cee19e435485ff16421a0434c82270dee1c34282873f1c162fe40eb852f029a1972752c7a11c353a266ec826900f614642e78e9b08c2082c558858f032a12746f284fd14923a247404e9b8a363a6623089029bb309a458ec94108c220ea379c45d114109a6134845f0c7b117444e426988ba09a21bec5cf1d3109a67528ea100f6) (ReplayFast.packedGroup 6 0xc8c62e44ed8b0e0f9c534416789da0f9c2c4858702cd13b62c483e709da13f427f8b02902b10b427e87f289db162453084f914cd059e5828b1709f629a2058c5890b0e162c05881671022205440d84ed1039206e2c4858711a520560b388110b0e3eac45048118b12258c21289651f56206c40884f310292596212841d101a13bc40549638b123ecc7d5881709de3c3457a481795ee10ac3fa44ed902e25a4276896e901b1074212880c922f22cc05f884890373ecc27c84ef1035234e5828b1709da2c3240bc5890b0e207405f881f09da205a40dc4251035059e2b585671d8502c62b585671d863bb42c388d301620f9c58640b1816232bc4b1816707ce3eca0b3c05d0b1217342c385d30b163eac11c81670aa6088429a81cd031e245c20e8965168a34245a149638b12161c4d389c5137a107427c89bb1f56270a469ceed12c6234c4dc805d0b9a174c4b682390aa62d0611081d09373161c1f388b291a716242c3858b11a5258e058805d0ace15b427784f31df610744b1840107f60db406b80e108ca26e42468114937316242b785d50b9a174c59f89b9047209142a9821d04460aac5a08e2b17853bee2c48fb31f563bec57a49638b12162c4b18fab12cd3ece2c48fb31f6b13cc27c8afe9f6716247d8cb0309de2c2a469cb0512d20304469496d8b0e162c4b684ed162e03044b7496d8b0e162c58680c112d93bb62c38eed07ce2b9a7d7c2391f5b06ec0e84eed87ce162456f84f909fa2b9452d8fab1dda2b727d5c5cd0ba63ea61e08dfc90031094400481d8b0e162c40e80bf12d93c962b585671e493c067808b349f4f145c25484c898fb029463e4fa5896211327d1c19509791ffe3ff87f09e87069428e84c49def3bdc00e430787ae0c1a72bc049011e06ca607c5c30bb12d262298892964f026c0a48e5680e7303c180807294870b2c126829e8ccf12a47a14271964e20742068b0c81a300e408280a303860394333827101a1275e2ba8b489313290c4eb82cb13113e8604280548d13375c16186889f3f06fc0e54f9d862212ea65acc2d17f1320e65a8cd9026a3372015c02b03e6320c36546738b7619ca5a6c02100d920ae229882a8d1f028406d41738d1e05ca19ac2ff07460cd259ec02100a521ce1b8844685430934150428d851a06b2178c18303da0bc2130c01b0032098434245a38bb6186a1c0c5a307011f462f284968b8f02ac0734167967a2bfc20e8b4c82cb11ac0b2816b02ce1dfa0b2c7d102ca21ca239c309089a3aec23945318b8e14c27bec51914010a2628a8f7c809b012c02682888e93151c3a48f1c865f146c197455b8bae156a620c0a301d112f6620855d0979310662085b29f37056c4fe4c37811e30dc02a4f998b420e027cbc1a91f2e09d42eb85d114213e5e2bb85811c2a173c262470f88221c3a7caced1003a032413b4f67856a09ea751cea31205399613a85d709891e4e28c81a91d4e37ac2628279060a0114064801c8bbb164429585dc861315fc226830907091e463c887928db311c40918e650db12f2e29384f3179538ae50182cb13712fb63438eb305823d9a3a1c5270e862fb47154f938952138a7c8c2b90dbd3e3e15d82ec9f1b090c2f585531b9308840e546559b9219543a14f8b808e3cf233fc59b0cfd2f0e2cd8bc31c49049604b81249f130bec019853e9e97008c04e8133011a048c7a580529f0f0ea46124f85873a0fd461240c78c6639540634f8387460bfc19946d386b60e443694f81815631f2315c0230c553dfe03a801507053df625184c89eeb3dd434c43198d4a0c627bdce1f17593de639f8f77985a3cda0dac3ab030206d27bac68b1ee13dce0608e1a9ee3091c1504c9b885632c226bc4d719353dbe08b8b849edb091c2ab4f6b8a3617ac12085529ed301d41074721856e1c827b3c22505d93d1e0788f669e87144c7a34f418572246a740c45f1d012a4615b8a908d9702243654c27856a3d02081c0a30205197e0a38c2683f307e47a181af043a1c920dac4d70cbe06d27b3c1491e753d961ab802700a52ea60318ba89ec700dc02f4b37857a2cda7b0c4c31d4e2ff27afc05d078d3d7615e85d89eb701141924ebd84ae09da3adc75b0b6532c605d8e368d371a6c79b4caf80ba0384088425b84ba096c2508e3b17fa3af452f4cad99e632740798d1486c70d8c6568caf19613d6607184009eaf038c14a4ef794be3bda7aac0dd0529248e07089230b06282a5c0c239145714dc2aa4a1f9702287c22e8a2a9ea711dc26284a506493d4610a80729e9f16042b982929e9b06ec14a4f4b9cca183226fc4df0b093bce23284928f570b143d54edb8b5203842004a4f9db6115c22e8a4e948f011406849cd939a291a1c3c38700e528c62d48ef28b3b16745184f258a6e138250dcf250816108450d4f4988ea03525c7cd45199e07c46b84b8188a22e3a000cb8100013d1e29984c88d6b07b435a4e018b4a380269cc21909c9331e28c84c4998717442a94cbb997635b466381f11a7932ee65d81ed03e6330a65dccbb03de34e27a2c2c50541304e1eb8c129a83084410b84c8999735f466581f31a811ab601686ac9e87062c0f44f4184a609da79fc0ab01c93cf6180801c9e77026c06d4c0f981e01ca183c30707053ce607382948cf719ec1324645853a19124fdc59b13f5273650b82c31399))) (q (ReplayFast.packedGroup 6 0x51c34744db8b2e136a2f0c16b0bc103ee0a380fa812b025478b4c7b80ca395a624c08f1cb904961d08124967b0e8c62444ab8b4a12aa197c08516790906120832e989700847d0417d820e05f2609c5a51bc52f7e1f88f868b3b16b42ce46cf8a2a1b3a2b8c5c10ae215e4273853a8ab316a42ac4a7f84ba3cba0fcc18b03f11a4e008869294f7162c7604a6d8b86304a2cec58f0b39108e3eb842288d729b453f846b14f52e1e2fa8f3a8d1f021c625414f829e1a3a5a6c1ef16990d0e1a18f2496cf15d463d46f58dea1aea2f0cf37177217823f6c7ed1ed52d962c48bde96c32e1c2d9495797723cda4a4c95712912d7e28e82bb047a39ca382c22909e6149c3828b1096772cec08e88e096b72d6c5af852b16c52d6e292852716b5296e5b08b670a462d92404cf95019638ba26dc49f0a56136a102c21d04091fb615d822317251f6657484251011131e263821d07111bfe37f85468faf1f5c20a87ec8faf1f5c20c842514b51f5e3eb840b0fb1335620080a31e4133260d88e0a853b354c14e8d56998b087c0e44cbd84ea32b62bb8e1497bb149c7594bc98a2a3dd22d1c02d062e168c037455d893215745ee84c889070b1471487230e36120c65645e1885638a2244c2c50b1e2f242f087230e5a1224656c61d1e6d1a765e187270e5a19e4345861d0d3a2eb25e4c4650906035408b89c48d3b3cdc34e8f44953f2f2471447dd94c210943ee44fb89f613e454f40fb81f63d2a490c4ef0b222482009c013002e03323c2c785195a02f406087a2995b1fd405d8954982f17b460b46438a4a3bf2178c29d05e1048603181830c860482315c09d0c55046e033811a96eb02a472d4b5596ea0a3a5a5c1bb05a63cca3b2c5e9166113d63b284f516aa13f427b8b4a96ab13d45aa84b509ea3c62649c4f90d0d324628b81e3056e0832645c2c302c6059a598c5c1166123be7b08ea711de2ff476b4b339d26387c7264aef89423bba56ec251019609e22c6c16315dd13862c6858f0b222ccc2ca8e4b136d12ae25584e0897f094425f458d8b1e16445998595136e16341118c1e95170af40d186de929f11745264847929e02f405f8846929f22c405d8958902f205c45380bb129d205e05e80bf107d107e645841f084a10ac56e480d901a205a0f6ca8b199232f40f68cc495cf173c2eb82ec883f322c5918c8b083e2b9a3ffc7ff101e1fe42038806983732b460d8cd501fe324a60dc0f901ea32423ffc7ff083a306a149c5750b060a4a658c24519613d762c58f5c9f5714841444fa78c4603127c9cd9908e53e3604988f09f130a1c1f98e249adf11f42244bf783b2290a103c5171f4e081c2908bf69a7f02940964d3b8b0215cc14847c38a3a069462b47c181263a0a3d5c7ab0f820b1c16587c295172a2c6b781f11a7d2a2e0f981ef1a752a1e15c8e2e8ecb2a1c3b28a8b15353d9e1298f669453104420e8a2880ab009c1ab80549eeb128c22044df888a0e0a26ec4dd09bd3b561d08e8298d30234080805292cb133c1a8896506712dd60e281ac961b052c3104a0d8d0a2dd202ac09100a9244604b854507791fc60328c688fb724443ed8ed5085a109c3f84a0b808603324eec42508562bd24e6c51b047e2c324e3c77d08a21e024c4c989141a0b0c4e3497d938229041618a068fab1f544c382cb13a91f5616382c512f51f364c482c7058a25f23e0c7ab0f9a1f523d5c7ab0f8120864ee89cc8f1f09a43fd478d94be282a3b8c7710f1a20a405f88208f1b02ec05e88e28ee31e3c3b880c10f193d967018f889e4b0be45b44f17873a122c1a383bc9e2318cc0fd86529e1b011c1944efb807a034a776c04501a539960488361077a39e40294bbf977e0eea70ec5331f251eb600583328f0b1e1445680bf10891eae3d587ac84d33874134884a92f30b14163897894670fa41a087d691f726bc4fc82c31465209647d845f104938ae22e8a4a9bdf28541914d0988be11845544cb5837e0742641cddb1c2e375a549ca93190532be0d48ee297c732d439f469b847e154a079c0f319dd17c6123869a82370e8c5f141198232046c2f84c5d8a323e32625c13502dd1c5e15d8716983f06fc273858105212fd62b985771cc92f46095844c96ef3aa460549f193e21154228886493e3219c22f89f0968b116423088689687078c15b807504192c3615e81a3040d29a61628f111e6d298e12580b504cd27161628f751e6d270e18a8c0a830f084c27141818302061c13248ff8b2a23fc74946cd9cc21b324dec5310671000e0018f8293771c4459085670ada2c4423283fa92db11843f1481b869e206a4b2c00300ad10be18b8459085d246e1ce8def1f0522ce0aa8f3a903b02447b2481587ce10ba3adc05d1e2d13b60ba891a85b722fc22888b2816302c462141678b2a1d6a058c0b109da059c5278589084213f42138af482cf02c40b3834d06b220720b3c8151dda02c427681670b1217342e982db07d22984277896514c50b6e40e85890ace15bc2ea85cd0ba615b420083fb01c225bc24683230472246c7928bd10aa6307c1108223043a2fd462582ab09a60b6c4c44815816213b440a858b12da0fa44dcc7d7127a02ec441496f8b9a174c6fe496d816216244b4c323185d20562c48421102913b62c484ed069a0d6440d49658a6e08e42a9496386462dda40ec5891037) (q (ReplayFast.packedGroup 6 0x93433c868b04ce0a8408e82688ca324cc22a88308ab717442ad45bf823a2bc4060895e85ef0b7c5dc8bb684d32bcc060896083fb07f413442db858a17c416f8697164238e43244269803e0ffc17b82db04d21e2c45a842511c109a622f8868817709a43c788b50176257216dc2bd07fe007c101811705ee0b6c24487a708ca0b1471c872d0c3a3cdc07e8141138d0b6e08b8203057a0aec1ff801f05ee174416d846500b10b6e16d86490b7e1e6c22f87728b7f10942df883a8c93257c22a884885b73b0416d85f58ff2117c3c442db9d8217c40b182da8b7f0b140b1845512be3ddc71c45a190aa212a17bc5d105ed08be00c801501a5080e15d83ff143d046e08d864a816739cc4e8401f8166007c0fec0e1024316a42008293043e2d9a08bc3ff056e27c200fc01f056e0ffc15e82bb03d62dc408b4119925a21340608974822f174416b849702b61244232812f022e04844308971126a23e44ef82450b2a04643914121824205c64bb8455109904865f18939142e21b4122828b0b2a05c471b411782b6045c09082c30516349c7bc8b3a8243045c090817f936e115442f4171818223ea090ce5b058a21744da811d1a4d045e08b898d1316213c497858f0e46091c08cce3701823caa08bcd251b2602d4165811d1471029e05a817e803f0adc1ff812f1a4a04646bf85d10166007c24980a7020e03841ba811701de04820afc4f51b59048610081eb175e2df208cc0b3003e0adc15d81190806038416b41198166174400f849301de12041ff83ef057607ac08c8f7f03fa080c090815102be05c42df822f1af2168468745bf9a9e342c2d0c443074a17d40a7422f81de0fbc0c186530cc218d40a78d1482e335dc6a68d1903063c440a7415f87de041c6d28151193a01240478dab02bb018c22183a51e0904866e08dbf1ae6054c22183a508e21b6c2df863518f6053c6548dff1a2d04666c980b30ba2007c249811701de0ffc1f782b70576333404489230232048468a83751b562ebc22180b510cd04865d483a51b5504662e880b3003e124c08b80ef07fe07ac0538375020e36946f48c9d1b362ebc3288d9e814f100c00fc01f199a02cc2468d33028e03bc24083ff057a0adc15d81eb1efe07f410182010e0e057c01a80a71df6043c07082d71e5a05c46758d891b0635b469e8d87013a00bc099804f05f20482053c14701de0fbc00c809901be043c053811905ae3cb40b88d11009605720b8c093045e19cc0b8415f8226045406f8efa82bb018c6b68d3d1b16361c68881831eca053a08dc635029d02d62d080b510fd007e24680b30902007a05bce091dd9007e07783ef003e02da08cc5a91cd21e3200fc2bd01de07ac06f8d33026a051c324801f0052034c67940b79a2a053c31a864b0b2e34ca05ac2cb109d02ce41a83ff057a0adc0f580cf025e02cc66c8cfd00c6013c43a8a9319ba3dfc0fe820304021c1c0a38cff19ce337c6758cfb07460bfc0c18033012604645d540b3856e04bc15e82bb0eee1e5408e8d2b02ee013c15b82bd0eee1e5408e812f019e0aec5498f7f03fa080c1008d1b1a5a348c6908d1d012600bc0c180b502ba02cc08d40b5809e02d43cb879b02be02dc08d40b5809e030405a87cf02be046a3cac8170fde03043cf4777918a1ddc3ca48c5817602f449b48758bae172c2ea8c8490ab11544b0483587fe0af442a82b707fe0aec15e88c5138e20d443a8b7105b5231646288c0911f223c27e88d4918b114445a487782b63bca43ac9f10b1e16d43898679175a3c5c72d843b102d21a622a8af290ab20fc228883a908333c4453483590ea114443847a78baa172c2e885d7190a124a34ec8b508ba228a32dc45f12b912262448917017a02ec4ad44898ff21e2406087a687ff0adc1ff84839e921bec23a840287ff0ffc15d82b7057a196c465848308b6228422b8865091221c2241c45b1092120c20e883a8cb70af44a182b710d220d42d482bb07fe1694465865b08be232443b88c510aa2f2c77788c71dae0f9c5d6465b906a16a415d83ff056e16944658573086e0fbc5168afb15ee268c4bc869d08ca03547a1811715ea13bc32d4835919620d442082bb1d0d210642082bd1289210615b884108b63c92420c3d7108211242328951189a0b141238bc11cb61c9c39686790c3a099c16f83e7026622a24a8c2b710d32d144f24841822e3c64232883511960aec15b82bd1082116c22f846112a221a45164951857a2542434cbc113c92106797884110d221dc5e0cc4d1782387a797c45910de115c41d8f2588b212244314f19856e1bec202483587fe2282241c8490906212a419c2c30541120e22d8833090620d22d0c2c50586217a1ffc2b71d1e16841eb8f4908ea0ffa2f1c45f0bc5389e713883a9e2f39b470f4b87875a2e1a34ecafd0d3a268a4abc9571c513bbe2cd82cb0e4616d4232871301aa1a2c7b747779dde219405f87769ddf030405d87c68d3b0b0c126869d0e7d0ffe37d83fe9daf0b1c2cd85d10bae19dc33c8b210d32177c16e8521044a154a1fec3d701aa1bec1fe4ec19ef63132759c1331e6d39ce22f88609cbb06947704e5b858a1c8a72bc12b1e9125f622f88d48fab1f544be4e2589623d2270fc2c51ee101fe150829f029e18dc03f4de38b0215dc10c821d09c526ce1658e248d1f16542c789b28b2f) (ReplayFast.packedGroup 6 0x1a2c1628a9f0d6a2f1248bc5350c01158e2b189769003245c4008ade92ef07dc105c20b11551e0e3c1845f0fe5200e3328a2e8feb200c57084190fe925c622e8a249007109420588028ac713bc2b189610ac613bc4b6c45f12d7117444d49619a1222b24aac94708ba25524afc23f1521202e405841d0fe5156e12185eb0ab6219c1e082211e35256e0ba89fc8bd717ac57385528ab717ac2ad82ec92a7254c4fe423b847628aa4a9c2e512a3088c2aa494f9e162bd21efc5d719850f761ee83df070a04ac225494d94e2102c530494388c2114c45342df8bd22b8c16f4799885a10943cc46f988421be23e5ca1909fa28ba3e2c7c509fa1f2a227c047089d1e760b68a0c8f371e743cd841912991e7620584250f3924fe7508b1c8ce708fc3394939883224d64b6877c8fb31f6420584190ff524ce49e84fd12a524be49f84fd12d5238653584fd160d206640c84fd0fc1158e2b185371c9523360df85a71bda3b1a3c3c45f0f0d158e2d688e1119a13e42778b0b08ba2b4a1f6c5b509d238dc38984b90ac60fb2496c4751a8d2336466892391a2117c58148cd89e6238449188cc924f08dc43349238b5a118456949178832102c3f948e191c224561118e4a83ef117c0fb490b84ba3d5214cc5c7053123e676c844688b3116456748e18b4e307a465c54105b9232653f8f38918f069c56e48c5950213fc59f488d911a2bfa45fce891585223622f88cc910b309c1298e07033a069c2c585c516ea3c240648884910f2dd45e643d987b23c22442c2530566381c0d382af184e220605280cc81e303c4593487784860f142aa48758a662802434c2b91725219e0ba81ac90c317a4249446988d611a42368a6e90bb05341d6816908a23c123ffc1d50ab90bd62f682f48cbf197c3ff47f1859609342c785a11bb639ac38987110e362d640a6868b0d0218741d68a43050a2f1404987f089f72a3c27d8a9c906320c44414817902e221c229888090ab073c426c03b00bd21261148b608ef302f43bc4835802609ea418c88d081622123ffc88308c229223ccca5d08a6292205ec0c1017a1e623e7c253166d1be6228894e862b0c54440465f88be1ffa231c7cf14cd04de12688330586181c32f82df014204dc091808308c50fae123894107d61be240bc46108aa29323ffc45d11011fbe4c88b9b12011f7e4f384468f9f117452a47bf81923c52101c19d1e0e12bc3284171840605c23d9c1d51f5518062f486008f4f028c073479f85721e5e2f6817505dd0cce1ce83328f1713cc3c5440588ea10123c7c46518fd1e360d48d988f1716442918b6080fb01f402947738bd21dca3c4c3f51ac11dde0c783768ee7146c7ae449b89363baa396c5230a8d141628285468e3b2e2c48a840b12151bce5448b511cde2d8a36dc3ab067115ee2d4840118aa15ec2c1865a8d1f164c347468380ca01840338cc08ce7146c002465b94623bda20fc41f0ffd194e02783ab19010c6e1f48031063519462e185850c930f7c1ee801c8c73272452282c3142518a625184c68bfb086426440f381e6325a2f8c2bd17cd16fe2058ada816b294c55483131599029e05380b510d9119e234846714f114161c585048b43376c6ee8e4c8877305438e8ec48827118422e8882881b2944230888887ff00ec19442f788ba209a134c2691d190b6e423878701821e92151c46115610a862308aa084d3117c3794205840a09a43df840b0f6509a62068425136108163d8899f083226b2101c3ef1d7e2a0c20987de83fb2d6c52d417f967a2f3c7c141719d7e201c53b8429164505262bb858109c5045e278849b1f39036e2e885d7047e154c2eb81a5040a323203fc2c505ed007e00f83ff06f9007e1ff83ef057a120400f820316e205c408b82c300fe036c0bf81fd0ce61a2c150814904d20f9c4534269858619cc34582a1013a19e4749802f049a0f9c134843b17c509a62e8815b01fa124c06284650c522f0c3188f4683fb036c0fe83e7116907f61f7817f0586194c13486830d32047476582dd124e06c4112818f039505fe0bf865b109505fe16184810ce61a2c150814907ce20ea0a4c24d0b2a197c08e8133102e29a45f18b871769036e2e883ef0c92036c58d80c111c1036e24480ef01b627145f185bf087622fa06dc2c3049a12040ad849308ca1cfc6198bc30e4e024c0a48f470d1618d4150864b0b7e05ba03fc1710406045c161824d056e007c0fe8b7107fe0fbc15e807f0c92099c33b867916421a04492869905420a8c59d859b0be225fc39f89fb178a0eb407b85fc80ff05c4101811705860ffc2e8801f16e20fbc15e81eb01b619442d086730d160a8403f815b05b62ed423280d7080501fe2ca82c3049a0fbc2498465189a0b6c6198bc3012603dc0a7863902fe01fa339c5d10d321c9c16f8877189919462ca82c302ce16cc0ad87130e22124c3458b2108ca0a84626884b023a258203fc24d0e4e1ca4345863f050a01fc14342058e0e081206dc595058609345de82670df219dc33c8681124a1a6476582a105be0b7432f80a101ee024c06d807f0c7205fe2798bd682e3080c15e81fd056e0ffc00f8b7102e205fc33984650ca21b6c760885d08aa26d236dc6510e5a030436d89ad02662f02339c5d10926056c33986510db61cb61f388528db703044d0811d138919ce2f886508ca7))))) (q (q (q (ReplayFast.packedGroup 6 0x168430387230e2205340b483ad049e1a0414141498cca0b1c145872302b611940b288611585050649d80c108b205ac077820b0cca0b1c2d08ddb05161c8c1d6871b029a187416e8093117e120422f873d0e761a8a060c5e10182052406084e90fba21a2060c93b0182035c26684e90d1e27942da87130cf20504470892f1ee623520a0c9330b6a1c6c30e87110d022c84389867914763aac0b08f730f9605047314161848a22ec416873d10f206442d08e630e7e3c4c70583ad012611bc32e40c1927613a406b868f13a20b0449984e913ca091450b8e3711c20304447414985a221a206bc161003e035c0a4893b0cbe13fc21081d91605052606b8161003e10340a481a312762a3c27f8b570a36109a0a4c65f1276035c0b084e909fe0fb44df81a31bb61c4434087cf09d226fc2c784cd140a09341658ddf050a14840d881491c0e1fc451f4427847e27341078c210432073220dc5e90aa510360b0801f01ae068c13e827501963b440de8c1287db058400f81d901ad08c66ed871b0c3a16841d68e631e2605347c641d9834627346f1827481af076406b88e1125e20641f684e9046227021f6c4e909fa2644118c595048a2f4a06bc0d703b305842d681d911c224bc1f6841b084213ec28d823f04610fb64be84e909fa2a644c8849d0b2a0fb41f183a683b305840ec893b081a197c27f84211605103649d851b047e1034210842715ea08c62f485370aa50766077816103d60fbc49d81d908b238a438987110e3619e459086810c3a126432f84ff046228fa24cc93b02c21164714871b0c3a1c443408b210e2619e407781eb07de14f424c82318e7e16841d68e631e26053404982310ce218d4256874f0e9a23c2256ce1b1e7627ea24cc16112760764401445989d22694133c4e910ad076600f823d0fda0bd432f88c509fe11620b0c16102d7238449d897c82c3076431b81d904ce0fbc49d84ad110a058416084e913ca0fbc24c876b0ed21fcc58087cb0b42398c391852f029a05a40b58ab71e09126633285a10a42117c74d845d08a212ac46183850dde2ae20b0c4e9127622144f2872f043207542d283ef0c9a16bc3b587690fe61f2c6ed82c70b42398c38987230a4214bc0b0816902d61bc42718f05093210e4284464d947a204c7318163119d16be27489e50e5e08640ea85a507de199416385a11bb6398c39185210a5e1c4c38d8e9b08ba11440a684e30de2187424c82dd0a12024c03387611e0912b626684ad0b5e178612181bd1e3516be27487d50b5e1e7c32684810bc21fc433245e193aa1f143ac87570b42398c42e87228b5f261c3db87530ea226944bd8e5b0bc2255c42e8dde895b13a42d6865f09fe1bcc4df891d140a376c70b8bf683b3099c27484ad0cbe13f427f85af13822d4c583891f140e2d5c21081d90fba27446418a408b5f13a413384ad0cbe13fc27e85af06b210844d28b0313e61f7416583231b1d16be2748267095a197c27f84fd0b5e1f7449147ef88be23423eec2d7057213b429b88768b5f13a432f84fd0b5e1f546c9479f8cbe13f44f987f10f95193632687f11d36280a2d7c65f09fe13f4434879f1606115c59f44ad8b1617141298377184e06740d380c9095a221a133c26711c224bc3ee85af08422a3c54c85e712011f76497897d09d213f43f7426784ce035e06b86379276284c3ee40d78c6e24ec49984e9127638a4388868105821c8c2328ddf0a4216944f28ecb048a06c430384e301ae37ea133c2671276197c210820a84cf03bc31b84cd1276099c4ef865e84cf13a4499826713c9277e49d893312760b041688a171cda277a50bc4e90486279451d8e29031e1c4476681ca927713f432f46378cbe18dc27e893b142710b421087f2927713f449d89339d3e24ca49dc4e913ca09142c787a11c6d18de31b893b0cbd259e22e8ea2927713a427e84ff08420d644d28b0313a21f2c19182c71b1d18de32f80ef07de133427484fd09fe38a438987110e3619e4590861d12ce2794133893312921d3c3a6893b1cc6393439f8f13029a3a6c228852f01263c12133ce290e221a0459087130cf20fbc1228a3b04ce284c39f89fb1c16055c79d86371845284e71487130cf228bc7b9887893cb269442bc45f10ad259e4e88967137e2c0c7b988d093bf13fc27e84e90b5a1bcc4df891d17ee28124e8cb93048614dc1ef497f81ba242c0e1811092db3c9c066488b87b625fa2adc461111513a62ad84f309d2158e4b6896089d308d42b140bf817e1094274455b8ab6271c2ad89c988ba117c44f49c7955a118445849c58bae23ba4dbc649088d26d60d486de8f0f1e1c3fb49b18356067c00e48738dee1194439498b85a60a3a2adc5630a323a3c2ad83c10bd237f2418c45508c22aea2adc563046a26c40d5898b0ab620c44b8c65f09ee3422418c5ad106213dc21088ac8ab7158c74782350a32156c4d881ab0bd208e42a9898b044606ec4da8e09051e039c0e881071e5a197c74584f712e126d669d84c29317262c070805f1f5d26c62b1851908ee3d4c01d8239037607322adcf7d0446156a4c5c5a9131526b62c485c109463b3a4d0c41d08162ad24cfcafd08222ba24c6ca29146a102c51648b9917222a24c5c51913ce10024bfc5a91eb1043e0bd810e8d6f146461d86b7098925e67078f268d6b38a438d861d0e26) (q (ReplayFast.packedGroup 6 0x6fc48a8290849f0b146fb41cd8002056c7478c4513a5056e0008169046208ec53982608183239422f8822800313a40b4815b03ee000406040d98fc610645504001800211bc0d485550b12097c06c84a1039a315c2e485d704f6093c06688870152029423987fd08aa13ea12fc00108de37840d4855509fe13cc2b181cd18ae175c13d80cd047602a4052825f08e627c43f882608aab06a4237827904ea03244e2454b8a561682237c58104aa095c5fe8ef488af26ac21287bc88370ad43df8c268183030449f410d88c211bc22b40c18182036627f84f30ac5030620d80011d1e043427484ff02d208c406085550b5e152c3be841901b222922a5c4250a9516be22f84610fc6106406c8aa08aab16541188a3b0b6a063c3888c571642173c24884651d7209822a5c45d0ef5030627481690b2a0174297823b01820982297c5ed177507360d58aee8183091429280c11c9a2ccc1128729031e073431f8cc88a13102c45d44ff82b612aa271c3d708ea1252256c5bf15ca109440242dd85ba107421587b088af236427788d0888f225427d846108aa2a8a086c41b02b612ac2798231127e043406c8562846308c431e88ae8463117c2308aaa821b13a40ad84ab09e60004130841b075e149427184fb04620c8475d8365021a117444d889308ae102c3c78446821b098425585251d1e25844528457088e1134232848d01da31b463f810d127108c627984e902d212b422e889b1dce08c2256ce8f12c222947728c05031e175c51d8e931666106433e8871095a1df227dc8951081138e274816902b612ac27980011d1e098420d83af08be118422a8d0915422a8c27183211d760d9422b8447089a119424680ed18da31fc08684190fc5138e7478ee5180a063c2eb8a3b1d262ccc20c867d04761f8c256c6050a960bd2255c9c9138d0366774822101b104560ba811489330aec11e82f488df13cc27c888c88b30454051811288af15d42bf8ec2884f344c07c8c968837056c0fbc1f7041613e44e341f7939213e40fb440d939a086410e84e482b700040ad86731d1d0fb603d844a86df1f344c4430b8bfe2baa16fcb1f129d0b763da84251345056e0008e8f0bd20f040ad82678a3237f20adc26102b6099a168c75b049b05dc4fe415b9d1e00041e0815b12a621a20adc00102b63a3c4ad85e90782090c2aa85210922119462887270cf213a40b4824d12c213bc752884284bf097c15a81a9055e02947b342c393ba202a151c24303a2088410f85ea8543267c22b8b24851723ec22e899d144e0b0c4f642858b06095c79042838a6e06f4272415b82b6099e00084e902d23a3c2ca83c10bd208ec13082c705be1244304869684c31a7422f82a284773a2c22f845d10dd05863d8845f0ee905260a4816082b7056c00082611e8208ec0bc4261848601740de81d0849f095441a423b87822e020adc00102b614647718e8f078200140e3836c82b713a40b4824d163a000474783c109d205a412788ab10523a5c33c89fd04761a640ad8e8b17f222d2127c4e902d209147478001078211847518aa715560654507830b13fa08ec1b78176849b165422f845d1d46226444e85e7107108c622f845d11262b2441c416982d207664c9846110a505a622f845d10a103662d28c288003197c27b800112e225ac45640d78a3608fc06d8c8d034a02d6383820e80e70c3c05a40018cbe000403984ff138d03061638f13185a2cd2039c65f000213fc4e4400181821f0c0608ee3035201cc00085ad01820364771818f0a3213a406b8a1b183a17a40b48521032229ac4c78b331279064620a816b8542229206bc0c11dc63a74023816b064901ce0608ee303520304771800101b2063c28c84e900e61a3c2da87130cf21a2c06b81d9032217a40b485211bbe31fc232807b13ce3a2c22382c7193107664ae8a3b135d06460b08a3b1c4d058675689a281af058479a894911c624c45fb893680e700040608e9d094213a42d281910b120b5c03980d682c328ec4c1897511ca1ad44d740d9818232bc060816103b210840c880d883b307642f48e8e83b305840608ee3031e146427481690a42076422f885f1476212a0ecc51918fe119403d89e7088e22520c8c5191d4e17147718e9d008e12842c485a51c0a05ae29b84aa82c305842f4816b0842293a0b5c0c102c217a4771818f09d2052451d85e282c3030400082bf09d20b5c0b08e9c82d3154c0b2c1c109c905860398b648003197c06085190b12314c0b280c11dc63a740d482431d7605a420a800102c2229422a8f2282d3030474e84e91dc6059475d81a9031e058464c8a3b0d61058677185191d4e3a74023864902c1000606084e90001059606085190b12314c0608e9d0a323aec70489e717a222520b0ce9d1c122f420a4c45f1cf9035e13086b6800316947718e9d008e16241928c1304c2070c00080728183030432f84fd09fe2c0c32f84ff09fa1fba060c0d70182197c27e8141882a108456f40d9881638aa060c93b0182146c06b84e90fda03644d288e115be1f2c11f82c70b421c3c290841b15e9036649d897d01ae030449d87ed04ce146c0f5853d09d21a3c11f85b50e222c8422b845d1446168439f85210aa617a43b7876d0461030649d80d7099a03040a0845901b225f447040d982921dac3f98adf0f9603646ed8e63058e) (ReplayFast.packedGroup 6 0x103c2498e8e883b2b1c20e8aac881f0ae42078b9309fe090c74783c112a1103e15c8e8f0b16103c4ff85f104ee15f42df85ed1df116fe20782b904fa069c61382771da2095c2c184470b270dfc5e8440f8bee0ae474785ed0b26103c0e382ed035216fa31fc18f0b3d17de15c8e8f0bda164c20781c705da088c75745bf831e0b042cfc9770956158c32a82608b2713fc2c58e070afa15dc2c0896d00b608dc0e9454d884a03622a5c4e911410b0e1618b89101914b656a846111b514260f6813089ff3a3c20782b9092613865c8805f006e09f2079c0f31a25103e7478237057217b420744d986ea3af40724357892e15341e3433f89b20cfc1a283571b7513666da8ca3069636ca1ecc5c1095238041ec801c89a337a426340c78136031c79d43b59536295c1da8a82867f329419f8ca6892b3a5416784538b8e0a3a065c0cb0b610f9e2298c9482e305c475f83e6892708dc17a44798926197a20bc479082d03e66b080f91a19124e637836288d711ac26884d31b4511ae6ad84cf1acd11a6211815e88cf36a46cf833f1b35114e6ad834b1abd105e20b8daa887f0cec264443d9a6e32fc0f88d52881329945958b1308122a5a21cc019002a0332214c6c904f9032e38c85fb01950e9e1d38140882f11a42358467150910566008bc68043008c0108cb2881f074410f82ec87fb149437f43e787ce10a4207880687cf203c20b8b2287630ec456c43c3878636a21edc27504ee010c6f942858b4a0a14200827504ee0f6c50543d783fa19321e9c4ff04f90f462cf8e14874f1084205845114fa29d42d480e108090de6205842108ba1be44968a4a865b1e6454640cb902e032c1e883a707a60de4196845511450f4e559845511250f462298461118222dc19688bc874f20c444d4379958229341968aba82c73a64414415b893e14ac2fb83f109b104c60988461105504c641384551209032e2c984e108aa2d2203dce1f1d662eb2017c02f02d100ce0c784bc805f08c40ad8e8f0066058c01780cb0bd201ec11d825f112a0e9a03dc47507fa11d41eb84930e96309a017c15b0066058c7478595000201ec11d85b30e222c840178895127e04c474288fe8263250c5588e7f1551032e0ad80d702b6032c74786710bd2146c2c58f5d0b6a0b5c1c340cb84763a3c0b1802f81de00044bb893f026200ba03dc6ef08ea01ec1fe403382c600cc065825f02b50b7640b84150a59032e06582dd0066165411d80010b661c4c1d386e508be0de21d3c595000216cc389868b12ee12744a08de5031e0ddc1d38461120631d44f143a7996e31d443240cb8196056a1bcc40b06f2224a065c0330196058a1bcc9c311750b7632e8032847f06a41bb4033806624fa105c9e1082a27ba019c15b0002058c019820b0b2a16cc38986791c361d6c1f381910cbd082e2ca85b30e2619e420c84611ee62a942088aa082832b9420a8a66806724fc0ad823b000223fc0c780331dc6152a019c163000200cc49f85950b661c4c33c80ef0262082c7b98508826f05044a640338476058c11f893f005f0004077848112ee16542d987130cf2386c47f802f0e221a04122804d0e361874378868b093a2ddc38f803317d6064c31f83a708c2298c22a843d07a204dc28886610d722f6c77e83790e1908fe4a2823b0002058c0778e4f1d0200ce2ca8be116ee00cc2d987130de21c7c24e87110d021a2c33c82451c36064c1d3863f009a10fc1e883d30d29032e15e851b0be2068c11f80cb1ed1097e3c981a90b02331a0b1c5bf04be058c4d487ba84bf058c0b081630b7e00042d68425040a260c16e825f08ea0f5c4d78495134e2edc3888b210e261bc429586f70bee1a1c1b884390dde39c20b1c163085718dc49a41638b7e0004216823b02c6197c2ca80010b661c6c30e826102b63e6c5fc41638b2a16cc38d861d084a10ac454816317f22bf22edc229095914fe3be840b0efd0f5605282ae826316542d987130cf2386c47f802f0e221a04122804d0de2127438f8941032604c422f870b14c6118422a82fd0a7e003c1ea85db082a0c5a098c02f0b661c4c378849d0e3e25040c9870b013e0bf4098869e8ce3170c3b946658a4a1d22331c979019919760e6823b0a97158c2a5826085b70b6c42387f68c9b14ec6d7463f9bb61c442ca824507c1150e2bb8284887f3a5c21ec0330e3e12742ca82451c36064c1d3804d05fa027c2a1853f0cc60f5421e843f0e1a20cc5ed40bd817a1de441b463d88be1174449463788ba117c3bd46358a3237aa1c6c52317fe0e342a3452d8a5a118422a8ab28a5b2d2445b4331893e14b419884d88bff02142ff441b84a6106a315c085169918262cc8f888ab300642ac4607875625920b9c08d02e517fe01686d28bd7054c36c45e78b2a32c22f1c0ff0c5517860498b0c8b9f145c5a142718fea09c22dfc0011b5916d62f4886a883322e420e841111491036206840b084a1f22206c7c7083227ba0e6c1cd034610342f88e07047a378c7238be8881b0734545840d02b516be20f8dac8b430c4c18887e2839b07340d48bf5037a30a227fc0450d91056e0ad84aa89f70b1c6ca41cd85060732279c4231b5911ce189831113c507360e684aa87c312744a083e10aad09ee13d8a79081629aa237c421085a1fea13dc41508422ba212fc995193107360e682510b4e))) (q (ReplayFast.packedGroup 6 0x15c0de82b9049a030c0b68057057208341ff83010405083615c80c300ae0f6c0ce8f071f16080e07684fe837b030c426832303520f6a061c057018603ce15c824d1d1d030e02b86350cde030a06fc883062a2222039c1a3076e13dc03940c3857200f415a80a90cbe030c16b8d8f0cbe0f4c061c4f1076a1f54189836f10421eac3ea8c3f1d9210b475440af80ae0ae4747824d007a09cc7b183da8153015c15c803d092617441e885be80af0ae401e82b505ae0af41318203067a02a407980ef00ba06f4057850d01be044437d820d005e14ec0fe8821195633e46948023013a015c3068e55018604e45b58cd0841b00f410180f301be155405485d704a60cfa06fc03d040603cc057850d00ba06f415c80ef01520cf415a82d7057a175c1318273008a032403b8277005e14ec0fe88211956352c668820d03e207cc6ba82111b0902be01e820301e6017415c80a9056a175c12b84ff04aa09cc0ce81a7047e044437d80df015e0f5212ac2b9007a080c079805d04ae13fc05485d7067e01140648276837b080c21480f3857200f415a82d71d1e143407985f7007a02a42eb878d037a094e0ce81a702da08fe7c5833b098d06f63c680a9047e0cfa079c2b9007a17440548e8f04a6143415a85cb0b1606f4139819d035209b407985a50f39094e09e8252847f011421c8328815300f405485d11be102a6054823f0a760ae401e82b5061508fe15c803d056a175c6f580a9047e063c145859e847f0cfc05482b9040600f42eb8deb056a0b5c1ed805d19720a0c1938c55051609a411f8d9284a705dc24b40a9857216fc101803d0bae0ae415a82d7057a162c25480a904de016c02e8d4104a6067413683d90516364c3c887d319de363c6be83e9045212b458b4253807a0af410185d71bd609bc72982b90952350402e805b01520ad413c82551da2150c107828b05ae094c665879084a70a2c16b8dc304a609a2137c36b040503ce14580eb05ae03cc14240a98952175c2e5858b04de09cc0de805b00ba03346a08327015213740e541bd837a073a19fc4d904f109de19d8276864f350423942038406197a13bcd4104ed080e15c803d056a080c193828b035218fa101c203067e3e5c191433f840600f42e8833f06d109de13b85fd03910cfe7478203057200f415a833f078e04243e8433f85ae0a2c1e3833e84070c9c15c803d056a0b5c10185f71b320c8a101c2b90b7e0c9c01e82b50572080c27a846689b300f42eb85811a820a0c239c5fd0395119e16b828b083736e46de83411b850c9e15c83271d1e2afc2df440f805e1ea2193c03d056a1e3415c865f05ae0c8c14583c7064d0f4e0d189770b420c44239831309fa10b41e98a1d191622421e9c85113361ebc2c6898087130e2416582c7139d0e264b982c513010da66568278861700bc16b85e48507085c6e4423f84e212b43ec8527047d09de10b82210391094e55e84f9061508fe256880119261f62074c0e91c462c22101c1a9179103b6257838881d32c645878b14807b00f474782830a1a0174074823f08361f3c12985c50b160f4c233875b0b561a141b48203055e147c0768c60840700f413b80e906ee3a3c28683d308ce16ac20d801904a6162c101840e88cf00f4141842980ba06f4272821703a10f4e20d801904a60ae420786ef06fe16fa1dbc4f709fa2bfa141c0e9047e3a3c1db850d05060ddc0c789770ac62e2413443b781d208fc191865f078e119c6e383b71b9a0d1c6e543b786a60d046e8427d84521d0a106c02500ae18342b281990ece060c6b482191ae9068e0d1820d160903a6747850d01d23a3c15c858b07a609a213ac5330c0103a601e82b904ee0edc7cb81a904fa09d4064858104aa03a42df43b792ee3a3c15c83b7095608ec145826102d2158c293859f1212063c2be8268884f3ec458b43b785720b5c2758269095608ec130816909f213ea1dac8fb1e560b14163897484ef069c5cb425780ba3e6437a420f80320dfc3248bd080d721b44f6806b11e50836187831315a1068e1888313155d05861db83b481d32f2428a8f3d098d00f613b82571d1e143415c80e9166e068c2f88673085200f42138269005e145c106820f0a86075411281610fa60814344840c82c31eac0b084ab04c218dc11d8e350fe21f1a213c2571d1e143407481a30be210a402d8b3705720b5c2a18c410516109a1e9c765005d03a615c85bf1d1e03a42c5876481d30ae416b84d9035203a43d582858bea1e0c3c384f91b2903a626c82b905ae0a1414581a901d20ae421381c704d2364c6be87910bb61f4a074c69301d10a1626c81a9031e0ae41e9828509c2167a213c4271b2513863ea882117120dba26cc2570852016c1edc1d30426073a1eacd6f06f90f4e1ed86930a8603a212bc4e104ad0c9e6c88d9506aa363a12bc25704ef094c6138377034e0f5406642579d1e0c9c13b857716de0ae419382770aee0b5c747825718361eac32683d284af09dc12b84d90dd90f4e2118d92864f0ae416b83271f2e06a413a83d31dc2160c2bb8ee5179200bc29d8cd5104207f42118dc4864f10e419384788c9b10143f3428b84760a2c16381688bef14ec01785e5904207f46cb45bf805e09a22bec5e5197913fe01788a089e30dbc27887d48927199c2998d388713144c29a8388881f04b415742b98572) (q (ReplayFast.packedGroup 6 0xbd40678ae7043601e429d81a8816f16a472b80e3080902d623b80b70a3a02d205bc013016e3b746cc8089019a2dac06885d7034e07a40f682f50215069e1678ae681a30344223410b8ee2340a068cc5d1b322dac00980b71dba02242c480d10a760acc0f481a70076042c0d4ccbb0ee234140618260821705d408541a79c123b741928f3d06062f42085c1c9051a042a054c0a9098906760d68107051d036606c854d08161f9205ac2bb0169064676e84a6831b116477641859bee38d446b413781a2111a044c08918ba04da0b6c03b06ca0c9209bce8f0956366404480cd04c208c42928bb712321c6423286051c910486009893e8083173c0208c90821f17a46074105980e1c445908447046223e42b140ed88de29ac21287e081a317b460740cd9b320002065c51304e9001628c8004815304ac184405980b222941e788a680b30f341e588b6807b1b3c0004013807a0e041348013151600f2009c0130352032c4da85d7015211042b98058819316442b140a9802606a40658377130a26d42e582510b1603340648555008a1b8476e85751e7a02a2066c0130352032c4c2804504a203340518bf51e99032e00981a9057202266cc802e8027004c04481cd007a169c0df8e1c811300f4009808904a20ad41bb8c27055e069c44082d51e1e0a3c0828fae811300f406880890196063c00982b904de3a3c496824d09d23a3c07680f386f20cb2076c23112ee097c2b140d18b3a0224065818f007a16b406880ed084613a41188be112ed03b606880f30025034615c803d09d20224065818f1d1e1674009875b04f204dc50d827b14ca2f1c371856306f22c842958df90415032e01e810f011200f436f85d10bae13a400980d11d1e3ea406540d1824203b401e8985011203441b88fa50aea0162090c03d0dbe17442eb80131f523a3a065c2dd0b3a032c11840ed8cbe10840c840d1846225dc2b186eb04c102ce22982ac811300f4059816d0112069c0ce85c104a2162c2d4865b052a12bc0718f068113004c059819d034e03b40b68121007a13a42d6818d030a3c6c28985010a7a00141b5841f1ca6022410d80d1051d063600980b3033a069c0768121007a13a42d68e2f030a14d41ef418589e6071c1b5416d802602cc0ce81a701da070c1b58478824302cc0908273041a004a090c0130a6a0482044cd6b19a635ec6c68089030a07bc0ef40ed82da0ca47c580ec824300f471785d10166069c00985130242063421f84c90ae6242a0c6c013007a38bc2e885130422154a0a0c30f06262262090c1c10aa5043e2d4805983760162059c03d130a02cc01b81bb039d02ce01e898504a202cc06680a3021e004c2898535099215cc7a640b386ee162c009803d04a2261446380c90a26043c21f80b30e5613a410b8508821f086410d821105060a3a059c33b051615d40f28fa4802700f400981cd0b8206fc2d3858b095229fc02c8e3b1e0d01661288291130a0854142401384f200f427482b90b16083c059810f0b52004c2e28377184e069c3314013857200f427482790166043c009818f058624b416b4013857200f427482790166043c2d4820f04a2162c4c286df002610e42e885cb09661614536837d00b20fe4090410f84061ddc13840b384ae00f4463858b016612fc07081b90af502ce15c80b3057a0ae401e84e9041e02cc1be810f0dbd04460a0840b084229d2087c5d1157a043c1d7849108ca098450f83270261043e2ce826113e2287c11882c507f902ce10780b3033a063c01e826f0b3a0ae446382790c92043c1508bd106e23e2c5ec8a6504f604dc274841506f2388a087c18f057213a406480dd17f60444087813714ca09ec0e1828f05823c041d340b3807a083c46382b904f209444c280c9016606e40e58211042a34ec0c640b38c922f441b8823b12ee13a413082310ac612ac59786f7172a0f9437882c50e0202ca138c5ad0fb220043e98791095a09f4138420f841e095e1bb818f04ad0a8615082df131a106457c871d04521d0c23089a11551083e107830b0629083e15c803d09d209e41078203062a063c24182c2862b0ae401e820f0dbe174418a837d00b2119450f8131157a17e4193c7050ac50c5601e8985057213a413c820f0406389474742038b5a1f6420687d30f2212b41388b290a4e080a185c2b9057b063c16b420f857a063c10782b905af27c450f85f9058a167a15ec03d118e261436f80c90bae0cec0dd8d410395083e01e82bd033a0b5c13988c7041e202216bc8c71c5e175c16b819d0c92164c78342d781ba25fc088857303860a3c111821b09910af601e88c704a2162c4c280c906760a2c2ba8bd103cb0dfc00e81b903ca0632145c6510372384c0c64285852a0a0e65c81c884f300f42748dac84bf16445f040b384be02cc4fc89f504ef149c2a4425f84be23b2137c1bb097d09b612f826390ca11844f1425f88be1174431425792ee2e242b14255875a3e32129c533095239d2050c0a10bd508fe2018422841b162c3b28e8e840738342a441bd8d0e030e2b18527095502be76485b30e222c842b184ab047631cc0b440a997a2111a02bc4ad146d00f601e80af00ae1d6c747403d815e015c12f82b9007a0ad4747850d0cbe0c8c14582d70152106c0398db3069a36da057c057015e030c0d48cc70b0209e2061c0570cde) (ReplayFast.packedGroup 6 0x2b5c0658a5881ab13f4277802f0a2603540098a25128e265c52986730c023a8c2908195166502de27e8025005e02dc06ac0cb0cbd02de012802f0a26245c27e84ef0ab5029e012802f014e257c05b80d5002603cc4a540d58026045c49f40b781aa0094017895f0026038c7d180b681ab0094017895f011203540658079199e0e641918d9c81ab004c1688bb70e261b9406a8a95022a209206ac0d512a9029e053826082c7144c5ea40a7804a00bc28985e9014e0e2434385210d362edc38d861d0e261a2c33c8013127e2a5447a882700f623aa053cbb70e222c84389868b0dca0094017851308c2117405386870a42180432f8c090ac215740ea829f10c9050e2898874804b0094747409f89d2027a012c025018302244bb4025818200942748f910bda027c11e871705823e7c0de8260813f027c49f4117952a013208acbb70e261b9454a8461022e20ba06ac461022e20da060c08912ee009406a84e9013e030206ac5ed0482032610d8716818300947c8893e804b05ac04481f70112009424c812112ee027e7d1804d92ce058a012c089018200944bb8013127e12f40c9819702d208c42ca8245093a16cc632844712821c4c38c8711086e1bc438586050d021c7c04f82fd009a144435c87490a4a0982012c08912ee03040908fa3002600940b485950b66319438987190ee21a2c30282bb047a081c54881d504da290c13040c182d612aa012c1150182009424c80130112050c49f80c90b5a16cc38987190de21814223843701aa158c118833d0e5a2ffc4bb84bd032e2e641f28b38828704540608025093208f42e0851715223b242d9856302d209846088bcb1376103208ac16b13960304012849900260b6c22b8c6512b210943d240c1804a1264009816b1d9216c43898679022a0304044897709562e64130863717060e4c3f14115811225dc0b580131d9216c438986790956098449f856302d22e0c5cc8f030bce0e4c44840c18f0a1e8c70d87b8804b004c04480c1004a045402e8237198a219a08ac65f084225dc130893f152a058a012c0c102ea03bc24082d9031a017408a8c9d1a66350c395802502e6050c666418d9d9216c438986e5011225dc32f83231a8a01e469a8d9d199e050c25b814081ab108c23a80d51e7e08fa0c2c0010a2614d4500416b888e17b4121816b0002144c29a855282d7170c0b5851b0ce612646088567190e1f5c20284751e7e03520b5c243018213b4433822307bd0306009808904c225dc2c7816b0181057628a862882a7054c0ae40c18ee20304632893e83030174151416b952a24fa0a0c4bb06220504448415b87ba112209bc8af116222b40f182068223149428240f39f46241a050c3ad0141038e230884a816f11744894089811208d402040a99e7a26da020c0f3019a16742d987190e2217ec5908041015236640b582310ac6056c13040a9808203cc205863c808304dc079859d019a02a408885b30e222c8438c86050bf61c4c3788679016e07ac009804102d608ec49f82310956158c13080e3071a2cd4127843b09b60cc4116875d059206045d54041815203cc2ce80cd022216cc3888b21016e2f240208261047612ac2b18b2904c504de079859d019a02a408880b703d6004c09b863d04c20f2c2d987190bf6117c22e823b127e08c4255856301c60614399824f18b610ec198822d059209245d5413781e603340548111016e2f24020859d0b661c44590823b04c212ac2b1845d08be2ca4431411181ae02da082c7950f0102de0548013019a366405b8105019e08ec11884ab0ac6148c3c582290a761dc468341059d1e03cc05b80a90b5a04141268422820b146407980b71b3202a40098089019a16241188563088e16dc08787130e321c4415f82610de217ec59082590a56136c37b85dd1c8206c41b88465058204142258575053103ce0448e8f125a111a05bce8f016e3664066875b0a7608c425582610a4a36c205bce8f1b3202a404480cd01e602dc2d480e1080a111a079cee101e614647a9803b043e073a079cd990152022406680f3022104c6149840081e73b846cc80a9011203340798111816e03841498eda816f16b42ce80b71436102447e827b0222149442440f38b12331c2bc85810ae61b8401d823903a502de2ce85b10e32181411d84ab0cbe09842b18eb101860ecc2a48ea2815302a474740b38b5202ca054c08905a604c411e8013015204c405b80cd00f208440678b8f01e504c62f68f8f0026022443380cf0bda02a416c80cd03a601e40e582ed15ce086415984c508ee07b47a783650ee21bec6598ced19d2340466d8ce119ee022c17840058486001205bc5ed02ea14bc05b8365031a0452079c77119e902a67478c5d011202a409885ad084624b407941318bda05d41e3849681c708c42558aed04c102d612c82b3059e2d7410c80b2815302d411e80b5002602a41088079019a033c6bd8d5119a6340c0f8877081533a3c05a80a90bda05d405b82e3019a16246448356816f0bbc2eb847681533a3c05481751c12038c09580b505ca084403c8089019a02dc5c78130816f02dc7c980e7052502a670480e31b3204dc2eb80a8826f02d42f68589026e17241ab40a98152111a085cebb0899038e05a808904222d7205ac0891f3e02d2068c19d039102d67478d99002602d42eb85190a3a)))) (q (q (ReplayFast.packedGroup 6 0x23bc00b80dd0195010600985c100b2005c4d6804080b3016428a819080b32d2c0708e2d0a2a128c05980cb03760374169815d1a8203444eb819d02563e2c6b78058808314544778e2d01c2004c2e08017018208d402081131361010602087db013d044e28a84a31c7e131a070c2d301c2249c00985c1002d03862d481310bda038411b82ec81c302cc37d8f49022606ec4eb80e11bce300a070c1130166050c17386fb1e9203846f4836681c306ec0708f1a822708dc0d640e181c205d45aa81128287050c2c084c7046e2b9a0a1c5a903760a42059c1e716b901ee16782b304b202cc03d414180021a1a09dc12711fd04de0d28088824f063c044411580023bc2010c34b0041044606a8e8e8043008402940d581aa038e2f4826681ab146474886cf0946032428c8dee81930f047474059983a016205dc18b002606ba057c39b07160a0203fc0230df9016e3188e6107ee0ea43d68c7880b30d8c20b4017802e06ec24a8059067a02bc2f6800501aa032408a84e900fe016c02081c7019e01dc09b80bb05b604443b88db117ca2fb429d850b03f101fe6b2827f03a2073c64f82111ae2143c733860b00fd02be0718e2d0b5e13a420f80d5015e0f5a03fcc4b03fe333a02cc1bb002e162405384951c5a049c2748141046a16742118d610b62033c388813716421e1405d82db1c6a38f41608465051e367c2e384d51a4a112409d805900fe3db44f8414198ba090c5c881d0824f38b421180cf091233ca04fc09f078504567168268802f033c16981490376049c2f681151c5a0b6438b80170486050c14785c70422050200bc05b0bda1c5c14780e7002e06bc0e54149846e3eb20a1c4890f4202ec16d8771169e24fa0a0c27f19c633bc66b81b719c904de679840d0fb238cc3cd41279c5a107c2a58dac814f15d4053411585a6233408a805f0022039c6a44115822a38b4093824308d1049e2f6871703760a3c0e480e7002e00440d741179ab60ea46b141159c5a0b4c0b888cd02be090c0bc81ac82230b6c05d85270f0902de2d480b6819317b40648b5e821b033c6818dd31ad602ec26b878481ab162406a40e384860b4c0d6817900ba3eba06fc6cf1b3226b418f89b081ab169c12d81bf09423adc2b888c8819706ec4c540af8d9e366425185150642067c0dd84d10c920b4c057828e818314647538d99135a3ca47c586ce816b15442d480b4816f09747ab40af8b8e35ba053c57f0b06232204fc161168e0ec454d407f907a20fc2368eb51622148472588448087010c0d7407b859e373a012c4b50026003c0c7807f127e027c01984f9029228ec20e800f031e01fc03d893f013e00cc27781491d2619dc51d8245005e029c057845b14422b2c12982c7004a2ad2057c8970822094c44940a7801e063c74986790d322894562889b1c420b1c057407b813e24fc03f807b09f213bc27e80b7158e266444f865f0b2a091464d80a70fd502de000814301823b24562889b14a6091464d81810fd1027e03f800f00f613e406580b709de000406a809f15ad032e03d818503ed03060a1899680ff3a3c007818f00fe24fc25e84f9171212ac16c802f001e027c2b140a780ba0f241b6409f8bd2058c299816480ff118403f809f09f213bc43f800111ba050c46f409f813e00ce019800e813f117441d407f8b1e003c0c7807f0002379424e845d115d01fe03d84fd001e063c5c481f70826158c0658e8e80f7003c0c784bd127d009659086810c11003e00780c0803f007c15f400f80263a3c130809f00fe029c27480250112163c5db87130e221bc4590893f047608c42238fa3097a013421b8197032601ec14d800f08be1d7406f84ab0a4a39dc7788b350c863c740ac83a51659037e62185b4801f163c4a0849d01e62edc38c86050e261bc437287110e6622440a083e1061a037c125800f0ce6049c33284aa80f72edc38d861d0e261a2c33c858f00f6218c1f58890813f01fc05384e9004a24fc11d8fa3009a145c04f80e304c1027e12c809e81c72edc38d861d0e261a2c33c80e300f7117c03d89e281c72edc3888b210b1e218c44882471c6604541f18556813f1c8410a8a9080ff004c03f845d08c2029c2748089127e09847478fa3176e013438987190dca1bc4302809f046212746058f1f0222037c33984aa813f2edc38c8605056e14044af8a91095604dc1128bdc80ff24fc04f80a7004a13a411d8fa308c21174118826110ca1cdc39c858f058a01fc63386870c0605342928254813f24fc05384e901c612f40c9809f03d61404230845d0219045672182c50ffd043613088650e6e1ce42c78e43058a01fc30181dd18ce1a1c04981fb075a0534638409f813e029a071c025047502be6ec8aca814f3a3c05380e3015e13e405bc89f08be2ab2057c02501c6048405784cd095605a411d85950b661c4438d8b210d02187405b80f38ebe117c39a40e3811207dc0578013004a118422e84cd095605a411d893f0e7216542d987110e362c84340861d016f098447f8245121227ec78982c70e7e382c2948157189e059a057c01304c2120401280890b5a02dc56980ae816f0094044810d0b1e2edc388871b08c21174340861d016e255443d8859097a0b1c0b38c6513f63c4c0cb809301e102de5db87190c0a2e641c98eb10955029e012802f014e13bc27e80b701aa) (q (ReplayFast.packedGroup 6 0x1ab4080861900163e9a00bcd610a7a357c045804519c600a4034800d1ab60d1c1ce8039071e357418080951a62039c00b84df1bd2347c21b805b192a020c010405b860204441ff40179abe356c1ce8d61068e14f40068bf11ac6121473283bd192a1af402d8d0d1ca2005a073cd5f0a7a35846ad839d008a338c014834700720e3c07c8d5c812b0e740228ce300520d1c01c838f1aba022c006848b012a1b0c2dd816f0b2e053407340f99abe35846ad834707de0c046b280710709039e68f84df1ac5020e0228ce302720274305860d0106185c091804519c604e40a88d57043608540734017820e005c0be40cf808a338c099809d001a3584067869f192a03d46ac40f7808a338c320837301ee35541088215053903de0a380f71ace356c0a38063009e0eac3e040f7801a085c1118d550176355a07ac30102d9033e0228ce3011a178c6ac8de91ab610dc1a780fa817b10dc6f440bb8126047a057c81d1cf202ba022c0451ab502de1ac8d64814b009c63440459ac201146ac8341001a391c65f80a51aba0e4405b8d0d197232542ff832f006e182c1f7861f02062cf409a8d30816f02946ae83a31c8e32fc0228d59072235841a0800d07ea1b1c0bf86af086e380c0a78160814b391c65f80b71abe35847478481001a02ec68683f5014a045c2468d310226046c2cb40bb816e357c6b080451ab20d04747800d19723254197860b1cc22f7c6b1848d1f0234c409880ce814b35840228d5906823a3c240800d07ea1b1c3578e030b7a053c2198d1f001e029405e40b79ac201146ac83411d1e12041ce80bb011603d41dc8c950d8232e46318f851a1901166b08e8f090200346ad804f01ee357c3838cbf00c201146ae83a301fa03e464a832f010a00dc305861107de0fc405b85bb1ac6123469886bb0b2e347c25882d5161a355a07ecd5b01a73584051c34d1ac9011607b8d5f1ab6358407e8c95069e03dc6af80fd192a0c0475d8707197e356c0228d61001a0cbc30586310652366406980a3014a343468f83f5029d034e0d080d281fb0c041b28f5a81ef03dc1d780f906da3d6a07cc0f702d601747ad40f7802608ba07ace8f0902003405d881d1cf20a02073cd530c563552067cd1f1d1e1204006835b0daa17fc1978d5f1aba18442dd85971a6212341ba81030b520c1c1fd40c1865e021436840bd80262eca05dc3951c8e32fa05bc3f50f4e343203dc48b1a6101c629e85011ab614d46b3846b075626f202ac6cd086100de1a7803680970d3c1fa803780060cba006c0f71a62015464a80f91ac203fc6718375014601c400682d50255003607b8d3100aa325407c800d1abe012c2468d630902358407f8ce302060fbc1ba8037197e021402480ef17de2fc468f8f4902a635742ac838280e300346af80f71a62012c2468055192a03e46b080ff19c6040c7988374802f004c00b80ea80ab00346af80f71a6201542468d631ac203bc09e8d5900e20cf41e0850d1aca356c17c8bdf0d5616e400980ef019e338c423831b09f21222038c0551ac203bc7b1805f19c6004400980f5017a343421680e716e2122202ac0ef00aa05ac671405581ee34c46b080f51bea343201bc2e1006d012e07b8d3101de05e2006c00d05c2003401bc07b1c8e338a006c00d1a1a00dc65f80f71a62358407c80f5192a338c0848d65067a012c10a8d568097356c1fa804b011601840aa82171ace11ac76a8c630db5003600680ef01ee34c45f880eb0026005c0bb400d997e003401b80bb0116356c02780ef0cb2338c79f8d1f0272039404c82151aae1b9c02a400d806e32fc006807080f7059c64a407199c602dc13f80f71a6203bc0bb82d905ca01ec6ab812b1a3e04e432280558422354a006c00d1ab202dc01b80f71a6203bc5f8805506060c1453d8a4680ab011437480c0806f03dc69880ef1ab60e746aa8d650a8a00dc65f808b02f205dc24082d912221b1433a82328073022c5df806e806f03bc19e8f1a805b0d846b0400d801a00ae1aa8d64801b32fc006802b192a0e5401680bb00aa0824306861708b61ab2015c00d192a355465f8149072a1864360864f024a07bc6b3821d1aa5003665f8395005a01c401c80371a6e338c6b284b901fa3554365802b0c32003418c40fd872a00b405d80fd0d4a0c741f48d6081fb0e5404580f71a6203bc3608171077101c66b28071017632fc0e38d37072a03f43528c8f02bf0be46ad40fd872a022c30c86c102be1ab205dc3a1042e359a038cd65002632fc1ca802d01160ebc07b8d3101de35540e5854501fa347c0b183bb0d7e185c03881eb03de05e40bb8d530bda02ec636832b05b6338a07ec545072a022c07b8d3101de03f41df8171890205e207ec6bf0c2e1ab409c80cf19c503de07e80f682030e542d140fd8202338c07e8d608203040464a80ef0146004c32b416b8026033a0b3c0ff1ac105960278d5a826304fc09840f79ac203dc6864163873a356a098c13119c504d609a843702c334fc68f415f88b60ee20a4c60f1895050e1af8d64826304d4089cc7d1a3d04060808d6081bf2e945d185d881bb063c06640d184521aa2065c8730bb902f605e89b88183297c14b40b396620e1c2ec409f8b22126c0fa406580ca3a0a02cc059038a071c2358d451aca06d46d840599942133c64f40418a2a004c2e0804101be) (ReplayFast.packedGroup 6 0x358c0048021020e325401b834f197e3e0c38386af1ab216f45bd4021805234c40038d5d008a338c006817701d6039479f86ef015a347c4958443020900260058bef17e2002401080291a6200c4246800902ee0b4c7984009805234c4018848d1ac63584015800b1ab6001c6ae800d020e325401b834f197e19ac0044031805600a4698800b000e35746ad804519c600346fa8c951ac200dc1a78cbf1f061c1c3578d590b7a0fa4218866b001d00ae6ad83ef1ac20fc46b1847d1ab635841f88d6307de00a4698800b000e35741d18bef17e212042468d5f068e005c64a810701d600860538020802f001c6ae804519c600340118091015e014c6ac86130bde0ee41c78016804301146b080291a62001c671800d02ee03ac2e38e951c5a2a1c68f844d091214fc3fe811d0819002e6ad8d0d0f12002c68680071aba356c01080d31f0500860228ce3000e357417f83a3001a1aac3578bb11c060dec4598d570446086c281400b808a338c686809b000e35746ad83a3005234c4006800b1abe00ac6ac8391197e0b8464a8bf30042358c246803107de11f2018c0310d8e1abc3598e030c2601f479d402b9a1a002c6af8d5b005234c43838cbf005632541b280391ac6055c01a4039891a0f1201acd6107ea011467180071aba003479d863b0d66028c7c1402b800e3574006804b1ac1002e0038d5d071e0e2c0058cbe8053001c6ae80290746356a014cd6100aa00e46ab814b1ac2001c6ae8067008a338c0148c9500460234024402980560594014402b810e011a014c0291ace00e46ab814b000e357403386250c4219d4323802b197e00d403b81eb042e0bcc6aa402b82960114671800d027e02ec01540298072355c0a58d61000e3574033804519c60034290803f197e00a4043813f01fa01246ad804f05fe194c38480590c8e02ec6aa40498092014202ac0a31ab501467228c68807f002c0b28d61016e358401c8d57007e021c0498cbf1aaa359402886a11cc20d0c6ad4051800e357417d804519c60c6c25c81ff1a6d00fe0038d5d00ce052c01f8c9505f6011467183e900623a0c35283170722011e1708cbe807f01241ad808d1c8a029201cc21b1ac2001c6ae8d5b05fe35941a68223042a359c281846b1aaa2da42a08530805b1d8c2f0866c804331e41fb863b0d661b1a004c3f1008a338c0068707001e35641f4805517bd001e0038cbf00f2011467180211ab200c40048d1f013a018c0038cbf03d600b400a8035007e0e1464a8d370a0201240f08d5303060774330815f0a2100b60038075197d008600380178e0e32fa005c7071ab100260038cbf0012002c6b14009800e32fc1b880171abe0b8464a80910011005e0038cbf06e22fbc5f8800b1ac60b8403a8079192a002400a808f011a0e146aa8d310a2e0ba4100848f02f5002e2228f7e800f35840228ce30052005c6988087027e002c6b180071a3e11146f48d5907d23e0468680f1090211ea003c0171a620114671813f000e008431180ce8043192c07b40179ac20114671800d005a32540428d5b069e0cbc00b8d1f0272178c04180bd1ab1005e0168c95001a35846ad834f065e18442de860d0b72182c7308371002e358c0228ce3088a00846f482eb1ab20fbc1f482f9184a0cdc218831b075613bc04f402d805a356407a8020805b356c6b08039007634341a0802d1ac900ee6b0804519c60034083805f007628cc6ac40399ab635840228ce3001a0cf401080f51ab235941f4802d1a1a041c01c8d6307e22f7c35586af1caa16f449484311a3e13a479f4039820e1b7426587f909d2000401286cf0fe500b66ad82f9008a338c1f4804f00520184006809b07ea00b46128337010211ac79d80c70d4e0874319863b0492354c2dc85f303060c6c4908430805b0fa401486ab0d5e16e42de842e804301146718145000d002e1b88017008a338c6b0800d010e053409f8487000e05bc07a864b1ab2318c0054017992a0214004cd611aba01146718c95004600340048d5f06c2014c30885bd090a0114671800d1ab60fc440a40099ac201146718c950046003400483c507920cf4029860b1cc2005c75d8d5b1aca0fc40384017802e3582004cd61008a338c64a8023001a01443058e610dae002400bcd5900172f7c6ad40098902358464a8de9086e11940228ce3004600346b28d5b022e0fc430384711ace05641118d568007000c0294007801607440058c951abe00b40058c9500420024023804519c600e404e8d1f000e02646af808b00520034060832f071e183c6ae83011e7a137c0c58d631aa60e7c10a8d5702b20192005c009008a338c01c809b1a1a027468f8099002e357c6b2800d038e35542a2800b08c60d7c6b0400b80ba171c0728f9909d2207a004c0691a6e002421e81f304223552004cd65039e34dc0228ce30072027468f809b1a1a00240058021002e357c0458029001a01b430c8c630c4e18b40cc819b0172016c42a8d6106be118c27c810700f610d202dc33d00ba356c2e383ef066500e66af83971abe356c1ce8d610286022c0228ce30052003403780390c32186c63186230bde03141dc8407067235942a2846b0057085c6aa40219abe35640158d5f1ab200340228ce31ac21ab430c862301160fa434f800b0201005e6af808b008a338c014800d1ac2005c6ac835307d2))) (q (ReplayFast.packedGroup 6 0x3adc504400f80022edc3888b210e3218142c788e90eaa27644ed801b008e2cd476f822b0041001e1308001176e1c4c33c8007004500361308001176e1c4459087130de2000c01185c504b2003c0cf81ab08a200343248b6d0462032c2b1400b82760482003c0150241000e1308023000e08ec00585150006008c003823b00160384044818f0026001409080170cee2c84131801f018600740b4401f8046002c0ae84a30a2a285409080230016001c11d801301c202240c780170b5a185438d8263048e057428a8e3f1c5219dc49286811642120401f8027086e138c06c820508561184012400b8046002c11a80230112063c0008bb70e2619e40908e9302d1002e011800501d214ec0008db0800f008c002800705b200bc011823501d212ac0a082c9006600045db87190c0a17ec38986f105b200bc13f858f0a922d842a38745121a243c01a849f09b6153c28340078046001400381d9004602240c7858f09d200c4230804d001622c2003c0450242163c002801f058e1a343948e4d0e7e148423282890e4a07546eb8089031e067c47f8007007a27dc01d8de88047008c4bb40478a02149401940179d262e3400b40078b1e3a4c00388fe8087063c005403f82ea00fa01cc2cf05661e5c05a40238026008c49f402d80721154016403380022462001c003182d00c6556800b120500a612282c70cf5009e0ae8de90d9d00962cd82cb1366011c5c285df01420a1a011c033004900660498030801b22545518461114d001e33b867916421a6446585de800715b42e985870b9a17542b38023000630f400c805d03ae003400c80230006001c2e985cd0aa6017461e858700ae311c60c8541188500361f78401016232e45d38ba101be204400640198cbe30f42c48c31068225a2006c4cf0a59000e74780031872003432f8c43069230c2006cc43000e30640018c390a8a006401185670ade17542b485cd0b0e174c61e821d04460bb4615800d04420a4431c800100ba14e440840038032008c2b585670b0e009c6218c3d1862088400184e709a614b47af8810804f0f1c00cc5890b0e25bc1e0865f18860c8c6178019034614cc00040238046009c064896f0047008c00381d2804f162432f802716fe31ac1a2832318bd009e32f8589004e2de41a08962804f197c2c4835b1035008e0118b73004e310c6188029099e08846234029985e30c41a880071832023c2c485d50b9a174c2c58f0d060230d403f833500521acc72f861301de3122013c00703a1008e02480070b1217542e685870ba6162c60c8b73188e009c0e88c43031215041ae8c3703d6010c0148c3d07d2008c5818b17196a0092024cb41000f310c02480010ad6159c11b8239000d01262b585d31a81001e2b785d50b0e174c10a82171a82084c108800705220aac41081fd18b1011e2cc82cb1c3100ce2748032808b06ac044403f9362017422c403b9cf602a2010c39f02b2008201ac097073e00d2010c2cd03b600d2004c18f09d2008433487030012010411d40219c221c540108264805b00b43514039805a3c1201bc02d036500d60168624806323c4016c0f308ba118439c402b824e3a4a014cb9d173e1762011c4271f6a234a010c55f09d216ca00fce110e2a3a4c06e85b2803b0b2c769401b8a02045200cc33d00e500462ca86a9058e063c0084015824e2e32008c0cd0c05002e2d987130e3218bc30280099baa1ecc2a44005802227f4005851913ce035422686ef0b12043c2e185e9000a002400d8019002a12945e88f5309860a9c50682390aa614dc28685aa8013002c28c89e701aa11342c4810f002217a400980db0472154c1118221001204a40d682be80133a9c004844f0039001600285e9181a09a2004c477098612944d8400580123a740108001011216b42c485190016043c2618573094a0c2472e8013136204a405582bf000a090c50084050052088c232822110ce108c08640098112130401080010b121464005810f002217a429e89fd1c12279c50a810b025621ac15482a51cb21a0c11c8d351b4e36846ca8d810746002200bc11904d5002e005801110c1002e005801113f9002e23f8519002600442c485e9001608e42a982230166008c445812d002e06b400f402396e21ea428c85e90472154c11185210042035c03c800b08ca1624000802f10ce314c097891901da334c697806a802314642f48011091a37f2008c0210a32394474880230022088c28c8e5100423a4401180110bd208542a940238a3216242f4848f0046088c7a885528023008428c85e909220f04014801102ea00ac00980db00160afc1588e311a9100ae00881750a3200842f48491078200a4286840e802317a424883c100222e441518176802314642f48a110026038c28c8021091a0f0400880299d221f7a008c51900520f0409680111ea500a601080890f5212341f6815a8047162428c810f0bd202ca010c1111e51005e16a82b0801b17642b782aa8017084463b4009809e00b2003c217030d000e015800b1ab600a469880071aba0114671800d0012357c00b8df5192a0f9c01180910005005e0048d5f005600a4698800b1ab6001c6ae8481002e0b8465f808b071e246c19e803a802f00246af80071aba356c1d18c9507ce005a004c02b0016356c0148d31000e35740228ce3001a00c4240848d1ac2) (q (ReplayFast.packedGroup 3 0x8c00284aa800f008c1308005024213a4066818f000e003447b88e70e8e2ccc008867f00523bfc1d681570031003600380030242008c066818f04c2163c05f84e9000a120422f887d10b61d0459980110cfe00a451d8eff075a089c0ab83f30059001e01182610006048402680cd031e13a422f845d10a2034443740018002008c09080070112063c47f8168800f098400080030046001413f800d0072001c22f845d13d227ac16c8bb70e222c8438c86050b1e006c0238b351dbe0e7c0ac82cd012e1a443988036801b003413f82610006008c002845d000e003c47589eb00022edc38c860504ee08a42a4801b0a42) (ReplayFast.packedGroup 2 0x747850d04d2008c09b8e8f00460004002804102d2008c0028089031e09842c780030242001c01e80bf1476108432f831f007e18da003c00b0045001613080230242001c5db87130cf200ac0028261000e000c22f80010b1e008c00480891046010c42740098242000c22f80230002022400482f6800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22784 : (runProg 6 (evenMask 217) (s22784,get4 s22784 0) p22784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h78 h79 h84 h87 h92 h99 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u20 := (R u84 Z970 84)
  have u23 := (R u87 Z1129 87)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s22784 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4870,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1116,(R Z5565 u127 127),Z1116,Z1116⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6444 u116 116),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3328⟩,⟨⟨(R u7 Z315 7),(R (R Z4991 u78 78) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1358,Z5687,Z1358,Z1358⟩,⟨Z2454,Z6680,Z2454,Z2454⟩,Z3572⟩,⟨⟨Z564,(R Z5257 u127 127),Z564,Z564⟩,⟨(R u65 Z1692 65),(R Z5775 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2719,(R Z7165 u116 116),Z2719,Z2719⟩,Z3827⟩,⟨⟨(R u1 Z814 1),(R Z5432 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1918 u102 102) u103 103),Z6020,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u121 Z2962 121),(R (R (R Z7695 u28 28) u92 92) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4743 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4921 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5601 u102 102),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2256,Z6512,Z2256,Z2256⟩,Z3385⟩,⟨⟨(R u1 Z398 1),(R (R Z5010 u78 78) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5708 u102 102) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R (R Z6847 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3632⟩,⟨⟨Z620,Z5303,Z620,Z620⟩,⟨Z1754,Z5799,Z1754,Z1754⟩,⟨Z2825,(R Z7339 u108 108),Z2825,Z2825⟩,Z3875⟩,⟨⟨Z899,(R Z5465 u106 106),Z899,Z899⟩,⟨(R u7 Z1987 7),(R Z6142 u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3047 121),(R (R (R (R Z7752 u28 28) u92 92) u99 99) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4793⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4945 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1223,(R Z5642 u127 127),Z1223,Z1223⟩,⟨(R u46 Z2304 46),(R (R Z6560 u28 28) u92 92),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3445⟩,⟨⟨Z459,(R (R Z5035 u78 78) u127 127),Z459,Z459⟩,⟨Z1553,(R (R Z5731 u102 102) u127 127),Z1553,Z1553⟩,⟨Z2596,Z6976,Z2596,Z2596⟩,Z3691⟩,⟨⟨(R u46 Z665 46),(R (R Z5363 u102 102) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1820,(R Z5842 u127 127),Z1820,Z1820⟩,⟨Z2885,(R (R Z7522 u28 28) u92 92),Z2885,Z2885⟩,(R Z4109 u78 78)⟩,⟨⟨(R u84 Z997 84),(R Z5498 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2073,Z6272,Z2073,Z2073⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7791 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R Z4812 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4966 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1282,(R Z5666 u106 106),Z1282,Z1282⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6616 u108 108),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3521⟩,⟨⟨Z529,(R (R Z5056 u78 78) u127 127),Z529,Z529⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5756 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z7093 u116 116),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3757⟩,⟨⟨Z764,(R Z5396 u127 127),Z764,Z764⟩,⟨Z1836,(R Z5868 u127 127),Z1836,Z1836⟩,⟨(R u57 Z2946 57),(R (R (R Z7593 u28 28) u92 92) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4529 u102 102)⟩,⟨⟨(R u87 Z1053 87),(R Z5522 u106 106),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u46 Z2141 46),(R (R Z6364 u28 28) u92 92),(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R (R Z3234 u61 61) u64 64),(R Z4848 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4875 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1125,Z5577,Z1125,Z1125⟩,⟨Z2244,Z6460,Z2244,Z2244⟩,Z3341⟩,⟨⟨(R u7 Z337 7),(R Z4996 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1365 u28 28),Z5694,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2467 46),(R (R Z6696 u108 108) u116 116),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3589⟩,⟨⟨Z583,(R Z5268 u106 106),Z583,Z583⟩,⟨(R u65 Z1704 65),(R Z5779 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7206,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3833⟩,⟨⟨(R u65 Z840 65),Z5438,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6048,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7714 u99 99) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4749 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4927 u78 78) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1197,(R Z5608 u106 106),Z1197,Z1197⟩,⟨Z2260,Z6532,Z2260,Z2260⟩,Z3412⟩,⟨⟨(R u65 Z422 65),(R (R Z5014 u78 78) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1481,(R (R Z5712 u102 102) u106 106),Z1481,Z1481⟩,⟨(R u121 Z2544 121),(R Z6852 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3642⟩,⟨⟨Z644,Z5307,Z644,Z644⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5810 u127 127),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2833,Z7369,Z2833,Z2833⟩,Z3883⟩,⟨⟨(R u84 Z905 84),(R Z5469 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1995 7),Z6168,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3060 121),(R (R (R Z7759 u28 28) u92 92) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4798 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4950 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1244 57),(R (R Z5653 u102 102) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2344 u110 110),(R (R Z6568 u28 28) u92 92),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3470⟩,⟨⟨Z469,(R Z5040 u78 78),Z469,Z469⟩,⟨Z1563,(R Z5736 u102 102),Z1563,Z1563⟩,⟨Z2611,(R Z6990 u116 116),Z2611,Z2611⟩,Z3703⟩,⟨⟨(R u7 Z710 7),(R Z5369 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1824,(R Z5852 u127 127),Z1824,Z1824⟩,⟨(R (R Z2900 u54 54) u64 64),Z7536,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4271 u102 102)⟩,⟨⟨(R (R u84 Z1017 84) u92 92),Z5506,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z6300,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z3197 126),(R (R Z7799 u99 99) u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4817⟩⟩,⟨⟨⟨Z247,(R Z4972 u78 78),Z247,Z247⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5670 u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2404,(R Z6636 u99 99),Z2404,Z2404⟩,Z3530⟩,⟨⟨(R Z543 u67 67),Z5222,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1652,(R (R Z5760 u106 106) u127 127),Z1652,Z1652⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z7116 u116 116),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3780⟩,⟨⟨Z775,Z5406,Z775,Z775⟩,⟨(R (R Z1866 u99 99) u108 108),Z5956,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u121 Z2950 121),Z7604,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4565 u106 106)⟩,⟨⟨(R Z1074 u69 69),(R Z5538 u102 102),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2151,Z6400,Z2151,Z2151⟩,(R u126 Z3304 126),(R Z4854 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4889,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5583 u127 127),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2248,(R Z6480 u108 108),Z2248,Z2248⟩,Z3355⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5002 u78 78) u102 102) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1389 u92 92),Z5699,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z6738 u28 28) u92 92),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3610⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z5275 u106 106),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1724,(R Z5783 u106 106),Z1724,Z1724⟩,⟨Z2770,(R Z7244 u108 108),Z2770,Z2770⟩,Z3858⟩,⟨⟨Z869,(R Z5453 u127 127),Z869,Z869⟩,⟨Z1931,(R Z6076 u99 99),Z1931,Z1931⟩,⟨(R u57 Z3020 57),(R (R Z7736 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4775⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4937 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z5615 u106 106),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2266,(R (R (R Z6542 u28 28) u92 92) u99 99),Z2266,Z2266⟩,Z3422⟩,⟨⟨Z440,(R (R Z5018 u78 78) u106 106),Z440,Z440⟩,⟨Z1499,(R (R (R Z5716 u102 102) u106 106) u127 127),Z1499,Z1499⟩,⟨(R u121 Z2551 121),(R (R Z6879 u108 108) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3649⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5317 u106 106),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1782,Z5829,Z1782,Z1782⟩,⟨(R Z2848 u23 23),(R (R Z7413 u28 28) u92 92),(R Z2848 u23 23),(R Z2848 u23 23)⟩,(R Z4065 u78 78)⟩,⟨⟨Z917,Z5479,Z917,Z917⟩,⟨Z2041,Z6212,Z2041,Z2041⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R (R Z7768 u28 28) u92 92) u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4803 u106 106)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4955 u78 78) u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u121 Z1265 121),(R Z5657 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6584,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3491⟩,⟨⟨(R Z490 u106 106),(R Z5044 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u87 Z1581 87),(R Z5741 u102 102),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2620,Z7008,Z2620,Z2620⟩,Z3729⟩,⟨⟨(R u7 Z719 7),(R Z5375 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1828,Z5858,Z1828,Z1828⟩,⟨(R Z2925 u116 116),(R (R Z7562 u108 108) u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩,Z4345⟩,⟨⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z5511 u106 106),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u57 Z2097 57),Z6318,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3203 126),(R (R Z7825 u99 99) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4829⟩⟩,⟨⟨⟨Z270,(R (R Z4981 u78 78) u106 106),Z270,Z270⟩,⟨Z1322,Z5674,Z1322,Z1322⟩,⟨Z2423,(R (R Z6648 u99 99) u116 116),Z2423,Z2423⟩,Z3547⟩,⟨⟨Z547,Z5230,Z547,Z547⟩,⟨Z1656,(R Z5766 u106 106),Z1656,Z1656⟩,⟨Z2669,(R (R (R Z7130 u28 28) u92 92) u99 99),Z2669,Z2669⟩,Z3803⟩,⟨⟨Z783,Z5418,Z783,Z783⟩,⟨Z1871,Z5988,Z1871,Z1871⟩,⟨(R u121 Z2954 121),(R (R (R Z7650 u28 28) u92 92) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4734 u78 78)⟩,⟨⟨Z1082,(R Z5543 u106 106),Z1082,Z1082⟩,⟨Z2194,(R (R Z6412 u28 28) u92 92),Z2194,Z2194⟩,Z3319,(R Z4861 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4893 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5588 u106 106),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2252,(R (R Z6494 u28 28) u92 92),Z2252,Z2252⟩,Z3375⟩,⟨⟨Z387,(R (R Z5006 u78 78) u102 102),Z387,Z387⟩,⟨Z1393,(R Z5704 u127 127),Z1393,Z1393⟩,⟨Z2507,(R (R Z6840 u28 28) u92 92),Z2507,Z2507⟩,Z3615⟩,⟨⟨Z602,Z5283,Z602,Z602⟩,⟨Z1735,(R (R Z5787 u106 106) u127 127),Z1735,Z1735⟩,⟨(R u126 Z2809 126),(R Z7279 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3862⟩,⟨⟨(R Z885 u20 20),(R Z5461 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u46 Z1942 46),Z6108,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z3030 57),(R (R (R Z7741 u28 28) u92 92) u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4787⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4941 u78 78) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 (R u84 Z1215 84) 87),(R Z5631 u127 127),(R u87 (R u84 Z1215 84) 87),(R u87 (R u84 Z1215 84) 87)⟩,⟨(R u46 Z2297 46),(R (R Z6550 u28 28) u92 92),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3428⟩,⟨⟨Z450,(R Z5022 u78 78),Z450,Z450⟩,⟨(R u126 Z1539 126),(R Z5726 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2576,(R Z6942 u108 108),Z2576,Z2576⟩,Z3665⟩,⟨⟨Z657,(R Z5339 u127 127),Z657,Z657⟩,⟨Z1790,(R Z5836 u127 127),Z1790,Z1790⟩,⟨(R u87 Z2864 87),(R Z7508 u108 108),(R u87 Z2864 87),(R u87 Z2864 87)⟩,(R (R Z4083 u78 78) u106 106)⟩,⟨⟨(R u84 Z945 84),Z5488,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2052,Z6244,Z2052,Z2052⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7774 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,Z4808⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4961 u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u121 Z1274 121),(R (R Z5662 u102 102) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6598,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3503⟩,⟨⟨Z503,(R Z5048 u78 78),Z503,Z503⟩,⟨Z1606,(R Z5750 u102 102),Z1606,Z1606⟩,⟨Z2634,(R Z7064 u108 108),Z2634,Z2634⟩,Z3752⟩,⟨⟨(R u7 Z725 7),(R Z5379 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1832,Z5863,Z1832,Z1832⟩,⟨(R Z2929 u116 116),(R (R Z7589 u28 28) u92 92),(R Z2929 u116 116),(R Z2929 u116 116)⟩,Z4399⟩,⟨⟨Z1032,Z5517,Z1032,Z1032⟩,⟨(R u121 Z2123 121),Z6348,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R Z3210 u110 110) 126),Z4840⟩⟩,⟨⟨⟨(R (R (R (R Z297 u69 69) u72 72) u78 78) u102 102),(R Z4985 u78 78),(R (R (R (R Z297 u69 69) u72 72) u78 78) u102 102),(R (R (R (R Z297 u69 69) u72 72) u78 78) u102 102)⟩,⟨(R Z1338 u92 92),(R Z5679 u127 127),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6664,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3564⟩,⟨⟨Z555,Z5245,Z555,Z555⟩,⟨(R u1 Z1663 1),(R Z5771 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,Z7144,Z2677,Z2677⟩,Z3821⟩,⟨⟨(R (R (R Z806 u72 72) u78 78) u79 79),Z5424,(R (R (R Z806 u72 72) u78 78) u79 79),(R (R (R Z806 u72 72) u78 78) u79 79)⟩,⟨Z1893,(R Z6002 u99 99),Z1893,Z1893⟩,⟨(R u121 Z2958 121),(R Z7682 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4739 u78 78)⟩,⟨⟨Z1107,(R (R Z5550 u106 106) u127 127),Z1107,Z1107⟩,⟨Z2228,Z6428,Z2228,Z2228⟩,Z3323,(R Z4866 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4871,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1119,Z5566,Z1119,Z1119⟩,⟨(R (R Z2240 u99 99) u108 108),Z6448,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3333⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z4992 u78 78) u106 106),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R Z1362 u28 28),Z5691,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u46 Z2458 46),Z6688,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3574⟩,⟨⟨Z573,(R (R Z5258 u102 102) u106 106),Z573,Z573⟩,⟨(R u65 Z1694 65),(R Z5776 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,(R (R Z7168 u108 108) u116 116),Z2735,Z2735⟩,Z3828⟩,⟨⟨(R u1 Z817 1),(R Z5433 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z6032,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u121 Z2963 121),(R Z7701 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4745 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4922 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5602 u102 102),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2257,Z6516,Z2257,Z2257⟩,Z3386⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5011 u78 78) u102 102) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5709 u102 102) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),Z6848,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3633⟩,⟨⟨Z621,Z5304,Z621,Z621⟩,⟨(R (R Z1759 u102 102) u106 106),Z5800,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2826,(R Z7349 u108 108),Z2826,Z2826⟩,Z3880⟩,⟨⟨(R u84 Z901 84),(R Z5466 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1990 7),(R Z6162 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),(R (R (R Z7753 u28 28) u92 92) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4794⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4946 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1226 84),(R Z5646 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2310,(R (R (R Z6562 u28 28) u92 92) u116 116),Z2310,Z2310⟩,Z3446⟩,⟨⟨Z461,(R Z5036 u78 78),Z461,Z461⟩,⟨Z1554,(R Z5732 u102 102),Z1554,Z1554⟩,⟨(R Z2607 u116 116),(R Z6978 u108 108),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3692⟩,⟨⟨(R u46 Z667 46),(R Z5366 u102 102),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1821,Z5843,Z1821,Z1821⟩,⟨Z2888,(R (R (R Z7527 u28 28) u92 92) u108 108),Z2888,Z2888⟩,(R Z4211 u102 102)⟩,⟨⟨(R u84 Z999 84),Z5500,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z2077 u102 102) u103 103),Z6276,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7792 u108 108) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4813⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4968 u78 78) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1288,(R Z5667 u106 106),Z1288,Z1288⟩,⟨(R u46 Z2370 46),(R Z6624 u116 116),(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3524⟩,⟨⟨Z535,(R Z5198 u106 106),Z535,Z535⟩,⟨Z1634,(R Z5757 u106 106),Z1634,Z1634⟩,⟨(R Z2661 u116 116),(R (R Z7097 u28 28) u92 92),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3775⟩,⟨⟨Z770,Z5397,Z770,Z770⟩,⟨Z1838,Z5869,Z1838,Z1838⟩,⟨(R u57 Z2947 57),(R (R Z7594 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4531 u102 102)⟩,⟨⟨Z1058,(R (R Z5532 u102 102) u106 106),Z1058,Z1058⟩,⟨(R u46 Z2143 46),Z6368,(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u126 Z3301 126),(R (R Z4849 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4883,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1126,Z5578,Z1126,Z1126⟩,⟨Z2245,(R Z6468 u99 99),Z2245,Z2245⟩,Z3351⟩,⟨⟨(R u7 Z338 7),(R Z4997 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1366 u28 28),Z5695,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2472,(R Z6700 u108 108),Z2472,Z2472⟩,Z3591⟩,⟨⟨(R Z593 u92 92),(R Z5270 u106 106),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1712,(R Z5780 u106 106),Z1712,Z1712⟩,⟨Z2761,(R Z7211 u108 108),Z2761,Z2761⟩,Z3835⟩,⟨⟨(R u65 Z843 65),Z5441,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,Z6052,Z1925,Z1925⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7719 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4750 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4929 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1198,(R Z5609 u106 106),Z1198,Z1198⟩,⟨Z2261,(R (R Z6534 u28 28) u92 92),Z2261,Z2261⟩,Z3413⟩,⟨⟨(R u65 Z424 65),(R (R Z5015 u78 78) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1495,(R (R Z5713 u102 102) u106 106),Z1495,Z1495⟩,⟨(R u121 Z2547 121),Z6855,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3644⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),(R Z5311 u127 127),(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5812,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2836,(R (R Z7379 u99 99) u108 108),Z2836,Z2836⟩,Z3884⟩,⟨⟨(R u84 Z906 84),(R Z5470 u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1996 7),Z6188,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3069 u127 127),(R (R (R Z7763 u28 28) u92 92) u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4799⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4951 u78 78) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1245 57),(R Z5654 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2345 u110 110),Z6570,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3471⟩,⟨⟨Z480,(R (R Z5041 u78 78) u127 127),Z480,Z480⟩,⟨Z1566,(R (R Z5737 u102 102) u127 127),Z1566,Z1566⟩,⟨(R Z2612 u116 116),(R (R Z6992 u28 28) u92 92),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3708⟩,⟨⟨(R u7 Z713 7),(R (R Z5372 u102 102) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1825,Z5854,Z1825,Z1825⟩,⟨(R (R Z2902 u54 54) u64 64),Z7538,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4275 u106 106)⟩,⟨⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z5507 u127 127),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u57 Z2086 57),Z6304,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3199 126),(R (R Z7801 u99 99) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4820⟩⟩,⟨⟨⟨Z267,(R Z4975 u78 78),Z267,Z267⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5671 u106 106) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2407,(R (R Z6638 u99 99) u108 108),Z2407,Z2407⟩,Z3534⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z5224 u102 102),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R Z1653 u92 92),(R Z5761 u106 106),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R Z2665 u99 99),(R Z7124 u108 108),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3783⟩,⟨⟨Z777,(R Z5407 u127 127),Z777,Z777⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),Z5968,(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨(R u121 Z2951 121),(R (R Z7628 u108 108) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4567 u106 106)⟩,⟨⟨Z1076,(R Z5539 u102 102),Z1076,Z1076⟩,⟨(R u46 Z2154 46),Z6404,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u126 Z3305 126),(R Z4856 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4890,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5584,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2249,Z6484,Z2249,Z2249⟩,Z3359⟩,⟨⟨(R u7 Z342 7),(R (R Z5003 u78 78) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1390 u92 92),Z5700,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z6754 u28 28) u92 92),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3611⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R (R Z5276 u106 106) u127 127),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1726,(R Z5784 u106 106),Z1726,Z1726⟩,⟨(R u126 Z2800 126),(R (R Z7248 u28 28) u92 92),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3859⟩,⟨⟨Z873,(R (R Z5454 u102 102) u106 106),Z873,Z873⟩,⟨(R u46 Z1935 46),Z6084,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3021 57),(R (R (R Z7737 u28 28) u92 92) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4782⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4938 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1207 u20 20) u23 23),(R (R Z5616 u106 106) u127 127),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2267,(R (R (R Z6544 u28 28) u92 92) u99 99),Z2267,Z2267⟩,Z3424⟩,⟨⟨Z441,(R (R Z5019 u78 78) u106 106),Z441,Z441⟩,⟨(R u126 Z1530 126),(R Z5717 u102 102),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2556,(R (R Z6891 u28 28) u92 92),Z2556,Z2556⟩,Z3651⟩,⟨⟨Z653,Z5319,Z653,Z653⟩,⟨Z1787,(R Z5831 u127 127),Z1787,Z1787⟩,⟨Z2852,(R (R (R Z7449 u28 28) u92 92) u108 108),Z2852,Z2852⟩,(R (R Z4077 u78 78) u102 102)⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R Z5480 u127 127),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z2042,Z6224,Z2042,Z2042⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7769 u99 99),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4804⟩⟩,⟨⟨⟨Z163,(R (R Z4956 u78 78) u106 106),Z163,Z163⟩,⟨(R u121 Z1268 121),(R Z5658 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6588 u108 108),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3498⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5045 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u87 Z1584 87),(R Z5744 u102 102),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2623,(R (R Z7032 u108 108) u116 116),Z2623,Z2623⟩,Z3732⟩,⟨⟨(R u7 Z720 7),(R Z5376 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1829,(R Z5859 u127 127),Z1829,Z1829⟩,⟨(R Z2926 u116 116),(R (R Z7568 u28 28) u92 92),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4347⟩,⟨⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z5513,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u57 Z2099 57),(R Z6324 u99 99),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3204 126),(R (R (R Z7828 u99 99) u108 108) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4836⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R Z4982 u78 78),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨Z1331,Z5676,Z1331,Z1331⟩,⟨Z2427,(R Z6652 u99 99),Z2427,Z2427⟩,Z3548⟩,⟨⟨Z548,(R Z5234 u127 127),Z548,Z548⟩,⟨(R Z1657 u92 92),(R (R Z5767 u106 106) u127 127),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2671,(R (R (R Z7133 u28 28) u92 92) u108 108),Z2671,Z2671⟩,Z3805⟩,⟨⟨Z784,(R Z5420 u102 102),Z784,Z784⟩,⟨Z1873,(R (R Z5990 u28 28) u92 92),Z1873,Z1873⟩,⟨(R u121 Z2955 121),(R Z7656 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4735 u78 78)⟩,⟨⟨Z1088,(R Z5545 u106 106),Z1088,Z1088⟩,⟨Z2196,Z6416,Z2196,Z2196⟩,Z3320,(R Z4862 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4895,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5589,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2253,(R (R Z6496 u28 28) u92 92),Z2253,Z2253⟩,Z3380⟩,⟨⟨(R u1 Z389 1),(R (R Z5007 u78 78) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,Z5705,Z1447,Z1447⟩,⟨(R u57 Z2509 57),(R (R (R Z6841 u28 28) u92 92) u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3616⟩,⟨⟨Z605,Z5287,Z605,Z605⟩,⟨Z1736,(R (R Z5788 u106 106) u127 127),Z1736,Z1736⟩,⟨(R u126 Z2813 126),(R Z7303 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3864⟩,⟨⟨(R Z887 u20 20),(R Z5462 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1981 7),Z6112,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),(R (R (R Z7744 u28 28) u92 92) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4789 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4942 u78 78) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1217 87),Z5632,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R u46 Z2299 46),(R (R Z6552 u28 28) u92 92),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3430⟩,⟨⟨Z452,(R Z5023 u78 78),Z452,Z452⟩,⟨(R u126 Z1541 126),(R Z5727 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6955 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3670⟩,⟨⟨(R u46 Z659 46),Z5346,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1791,(R Z5837 u127 127),Z1791,Z1791⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z7510 u116 116),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R Z4097 u78 78)⟩,⟨⟨(R u87 (R u84 Z948 84) 87),Z5489,(R u87 (R u84 Z948 84) 87),(R u87 (R u84 Z948 84) 87)⟩,⟨Z2053,Z6248,Z2053,Z2053⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z7777 u99 99),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩,Z4809⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4963 u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u121 Z1276 121),(R Z5663 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6600,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3505⟩,⟨⟨Z515,(R Z5049 u78 78),Z515,Z515⟩,⟨Z1614,(R Z5753 u106 106),Z1614,Z1614⟩,⟨Z2635,(R Z7066 u116 116),Z2635,Z2635⟩,Z3753⟩,⟨⟨Z758,(R Z5380 u106 106),Z758,Z758⟩,⟨Z1833,Z5864,Z1833,Z1833⟩,⟨(R Z2930 u116 116),(R (R (R Z7590 u28 28) u92 92) u99 99),(R Z2930 u116 116),(R Z2930 u116 116)⟩,Z4457⟩,⟨⟨(R Z1044 u23 23),Z5518,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u121 Z2125 121),Z6352,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3231,Z4842⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4986 u78 78),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1339,Z5680,Z1339,Z1339⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z6668 u116 116),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3566⟩,⟨⟨Z557,(R Z5248 u106 106),Z557,Z557⟩,⟨(R u1 Z1666 1),(R Z5772 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2678,(R Z7148 u108 108),Z2678,Z2678⟩,Z3823⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u79 79),Z5425,(R (R (R Z808 u72 72) u78 78) u79 79),(R (R (R Z808 u72 72) u78 78) u79 79)⟩,⟨Z1894,Z6008,Z1894,Z1894⟩,⟨(R u121 Z2959 121),(R (R Z7683 u108 108) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4740 u78 78) u102 102)⟩,⟨⟨Z1108,Z5561,Z1108,Z1108⟩,⟨(R (R Z2236 u99 99) u108 108),Z6432,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3325,(R (R Z4867 u106 106) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4873,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1123,Z5574,Z1123,Z1123⟩,⟨(R Z2241 u99 99),Z6452,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3335⟩,⟨⟨(R u7 Z335 7),(R Z4993 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),(R Z5692 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2459,(R Z6692 u108 108),Z2459,Z2459⟩,Z3575⟩,⟨⟨Z574,(R Z5260 u102 102),Z574,Z574⟩,⟨(R u65 Z1695 65),(R Z5777 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7169 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3829⟩,⟨⟨(R u1 Z823 1),Z5435,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u103 103),Z6040,(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R (R Z1920 u69 69) u102 102) u103 103)⟩,⟨(R u121 Z2964 121),Z7704,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4746 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4925 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1182,(R Z5603 u102 102),Z1182,Z1182⟩,⟨Z2258,Z6524,Z2258,Z2258⟩,Z3388⟩,⟨⟨(R u65 Z418 65),(R (R Z5012 u78 78) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1476,(R (R Z5710 u102 102) u106 106),Z1476,Z1476⟩,⟨(R u121 Z2541 121),(R Z6849 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3635⟩,⟨⟨Z623,Z5305,Z623,Z623⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5801 u127 127),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2827,(R (R (R Z7358 u28 28) u92 92) u108 108),Z2827,Z2827⟩,Z3881⟩,⟨⟨(R u84 Z903 84),(R Z5467 u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1992 7),(R Z6164 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3058 121),(R (R (R Z7755 u28 28) u92 92) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4796⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4947 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1239 57),Z5650,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2336,(R (R (R Z6564 u28 28) u92 92) u116 116),Z2336,Z2336⟩,Z3447⟩,⟨⟨Z462,(R Z5037 u78 78),Z462,Z462⟩,⟨Z1557,(R Z5733 u102 102),Z1557,Z1557⟩,⟨(R Z2608 u116 116),(R Z6980 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3694⟩,⟨⟨(R u46 Z670 46),(R Z5367 u102 102),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1822,(R Z5846 u127 127),Z1822,Z1822⟩,⟨Z2897,(R (R (R Z7529 u28 28) u92 92) u116 116),Z2897,Z2897⟩,(R Z4213 u106 106)⟩,⟨⟨(R u84 Z1002 84),Z5501,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R Z6288 u116 116),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7793 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4814⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4969 u78 78) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5668 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2401,Z6628,Z2401,Z2401⟩,Z3527⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z5212 u106 106),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1640,(R Z5758 u106 106),Z1640,Z1640⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z7108 u28 28) u92 92),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3776⟩,⟨⟨Z771,Z5398,Z771,Z771⟩,⟨Z1857,(R Z5871 u127 127),Z1857,Z1857⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7595 u28 28) u92 92) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4539 u102 102)⟩,⟨⟨(R u87 Z1062 87),(R Z5535 u102 102),(R u87 Z1062 87),(R u87 Z1062 87)⟩,⟨(R u46 Z2147 46),(R Z6376 u99 99),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u126 Z3302 126),(R Z4850 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4884,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1127,(R Z5580 u127 127),Z1127,Z1127⟩,⟨Z2246,Z6472,Z2246,Z2246⟩,Z3352⟩,⟨⟨(R u7 Z339 7),(R Z5000 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1384,Z5696,Z1384,Z1384⟩,⟨Z2489,Z6708,Z2489,Z2489⟩,Z3593⟩,⟨⟨(R Z594 u108 108),(R Z5272 u106 106),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1720,(R Z5781 u106 106),Z1720,Z1720⟩,⟨Z2766,(R (R Z7217 u28 28) u92 92),Z2766,Z2766⟩,Z3837⟩,⟨⟨Z859,(R Z5442 u127 127),Z859,Z859⟩,⟨(R u46 Z1926 46),Z6056,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3018,(R (R Z7728 u108 108) u116 116),Z3018,Z3018⟩,Z4768⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4931 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1202,(R Z5610 u106 106),Z1202,Z1202⟩,⟨Z2262,(R (R Z6536 u28 28) u92 92),Z2262,Z2262⟩,Z3415⟩,⟨⟨(R u65 Z427 65),(R (R Z5016 u78 78) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1496,(R (R Z5714 u102 102) u106 106),Z1496,Z1496⟩,⟨(R u121 Z2548 121),(R Z6859 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3645⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),Z5313,(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨Z1773,Z5814,Z1773,Z1773⟩,⟨Z2837,(R Z7384 u108 108),Z2837,Z2837⟩,Z3886⟩,⟨⟨Z910,(R Z5471 u106 106),Z910,Z910⟩,⟨(R u7 Z1997 7),(R (R Z6196 u28 28) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,(R (R (R (R Z7764 u28 28) u92 92) u108 108) u116 116),Z3071,Z3071⟩,Z4800⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4952 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5655 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2346 u110 110),(R Z6576 u99 99),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3472⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5042 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1574 u23 23),(R Z5738 u102 102),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2613,(R (R (R Z6997 u28 28) u92 92) u108 108),Z2613,Z2613⟩,Z3725⟩,⟨⟨(R u7 Z714 7),(R Z5373 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1826,Z5855,Z1826,Z1826⟩,⟨Z2920,(R Z7553 u108 108),Z2920,Z2920⟩,Z4289⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5508 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u57 Z2089 57),Z6308,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3200 126),(R Z7810 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4825 u127 127)⟩⟩,⟨⟨⟨Z268,(R (R Z4978 u78 78) u127 127),Z268,Z268⟩,⟨Z1319,Z5672,Z1319,Z1319⟩,⟨Z2413,(R (R Z6640 u99 99) u108 108),Z2413,Z2413⟩,Z3545⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5225 u106 106),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1654 u92 92),(R Z5762 u106 106),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2667,(R Z7126 u116 116),Z2667,Z2667⟩,Z3789⟩,⟨⟨Z779,Z5410,Z779,Z779⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),Z5972,(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,⟨(R u121 Z2952 121),(R Z7639 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4649⟩,⟨⟨Z1077,(R (R Z5541 u102 102) u127 127),Z1077,Z1077⟩,⟨(R Z2160 u58 58),Z6408,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u126 Z3306 126),(R Z4859 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4891,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5585 u127 127),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2250,(R Z6488 u116 116),Z2250,Z2250⟩,Z3372⟩,⟨⟨(R u7 Z343 7),(R (R Z5004 u78 78) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1391 u92 92),Z5702,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2504 u110 110),(R (R Z6808 u28 28) u92 92),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3613⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z5278,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1729,(R (R Z5785 u106 106) u127 127),Z1729,Z1729⟩,⟨(R u126 Z2803 126),(R (R (R Z7253 u28 28) u92 92) u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3860⟩,⟨⟨Z882,(R Z5456 u102 102),Z882,Z882⟩,⟨Z1937,Z6092,Z1937,Z1937⟩,⟨(R u57 Z3022 57),(R (R (R Z7739 u28 28) u92 92) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4785⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4939 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1212 87),Z5618,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2268,(R (R Z6546 u28 28) u92 92),Z2268,Z2268⟩,Z3425⟩,⟨⟨Z446,(R (R (R Z5020 u78 78) u106 106) u127 127),Z446,Z446⟩,⟨(R u126 Z1533 126),(R Z5718 u102 102),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2560,(R Z6897 u108 108),Z2560,Z2560⟩,Z3661⟩,⟨⟨Z654,Z5327,Z654,Z654⟩,⟨Z1788,Z5832,Z1788,Z1788⟩,⟨(R u87 Z2855 87),(R (R (R Z7451 u28 28) u92 92) u116 116),(R u87 Z2855 87),(R u87 Z2855 87)⟩,(R (R Z4079 u78 78) u102 102)⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z5486,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z2044,Z6232,Z2044,Z2044⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7771,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4806⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4959 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u121 Z1270 121),(R Z5660 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6592,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3500⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5046 u78 78) u127 127),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u87 Z1590 87),(R Z5745 u102 102),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2629,(R (R Z7043 u28 28) u92 92),Z2629,Z2629⟩,Z3742⟩,⟨⟨(R u7 Z722 7),(R Z5377 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1830,Z5860,Z1830,Z1830⟩,⟨(R Z2927 u116 116),(R (R Z7578 u28 28) u92 92),(R Z2927 u116 116),(R Z2927 u116 116)⟩,Z4369⟩,⟨⟨Z1023,Z5515,Z1023,Z1023⟩,⟨Z2105,Z6328,Z2105,Z2105⟩,(R u126 Z3206 126),(R Z4837 u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z295 u69 69) u72 72) u78 78) u102 102),(R Z4983 u78 78),(R (R (R (R Z295 u69 69) u72 72) u78 78) u102 102),(R (R (R (R Z295 u69 69) u72 72) u78 78) u102 102)⟩,⟨(R Z1336 u92 92),Z5677,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2428,Z6656,Z2428,Z2428⟩,Z3550⟩,⟨⟨Z550,(R Z5236 u102 102),Z550,Z550⟩,⟨(R Z1658 u92 92),(R Z5768 u106 106),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2672,(R (R (R Z7135 u28 28) u92 92) u116 116),Z2672,Z2672⟩,Z3806⟩,⟨⟨Z803,(R Z5421 u106 106),Z803,Z803⟩,⟨Z1879,(R (R Z5992 u28 28) u92 92),Z1879,Z1879⟩,⟨(R u121 Z2956 121),Z7659,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4736 u78 78)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5546 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2198,Z6418,Z2198,Z2198⟩,Z3321,(R Z4863 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4896,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5598 u102 102) u106 106),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2254,Z6500,Z2254,Z2254⟩,Z3382⟩,⟨⟨(R u1 Z392 1),(R (R Z5008 u78 78) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,(R Z5706 u127 127),Z1461,Z1461⟩,⟨(R u57 Z2512 57),(R (R (R Z6844 u28 28) u92 92) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3619⟩,⟨⟨Z609,Z5300,Z609,Z609⟩,⟨Z1738,Z5792,Z1738,Z1738⟩,⟨(R u126 Z2816 126),(R Z7316 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3866⟩,⟨⟨(R u84 Z892 84),(R (R Z5463 u102 102) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1984 7),(R (R Z6130 u28 28) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),(R (R (R Z7746 u28 28) u92 92) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4790⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4943 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1219 84),Z5639,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u46 Z2300 46),(R (R (R Z6554 u28 28) u92 92) u108 108),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3441⟩,⟨⟨Z453,(R Z5031 u78 78),Z453,Z453⟩,⟨(R u126 Z1544 126),(R Z5729 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6957 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3689⟩,⟨⟨(R u46 Z661 46),(R Z5353 u106 106),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1818,Z5838,Z1818,Z1818⟩,⟨Z2878,(R Z7518 u108 108),Z2878,Z2878⟩,(R Z4099 u78 78)⟩,⟨⟨(R u87 (R u84 Z950 84) 87),Z5494,(R u87 (R u84 Z950 84) 87),(R u87 (R u84 Z950 84) 87)⟩,⟨Z2055,(R (R Z6256 u28 28) u92 92),Z2055,Z2055⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R Z7780 u99 99) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩,Z4810⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4964 u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u121 Z1277 121),(R Z5664 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6602 u99 99),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3517⟩,⟨⟨Z522,(R (R Z5050 u78 78) u127 127),Z522,Z522⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5754 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2652,(R Z7078 u108 108),Z2652,Z2652⟩,Z3754⟩,⟨⟨Z759,(R (R Z5381 u106 106) u127 127),Z759,Z759⟩,⟨Z1834,(R Z5865 u127 127),Z1834,Z1834⟩,⟨(R u57 Z2939 57),(R (R Z7591 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4513 u102 102) u106 106)⟩,⟨⟨(R Z1046 u23 23),Z5519,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u121 Z2126 121),Z6356,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3232 u61 61) u64 64),Z4843⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4988 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1340 u92 92),Z5684,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6672,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3568⟩,⟨⟨Z559,Z5249,Z559,Z559⟩,⟨(R u1 Z1668 1),(R (R Z5773 u106 106) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2680,(R (R Z7154 u99 99) u108 108),Z2680,Z2680⟩,Z3824⟩,⟨⟨(R (R Z809 u72 72) u79 79),Z5426,(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨Z1897,Z6012,Z1897,Z1897⟩,⟨(R u121 Z2960 121),(R (R Z7688 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4741 u78 78) u106 106)⟩,⟨⟨Z1110,Z5562,Z1110,Z1110⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z6436 u108 108),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3326,Z4868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4874,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1124,(R Z5576 u127 127),Z1124,Z1124⟩,⟨Z2243,(R (R Z6456 u28 28) u92 92),Z2243,Z2243⟩,Z3339⟩,⟨⟨(R u7 Z336 7),(R Z4994 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),Z5693,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2461,(R (R Z6694 u108 108) u116 116),Z2461,Z2461⟩,Z3579⟩,⟨⟨Z577,(R (R Z5267 u102 102) u127 127),Z577,Z577⟩,⟨(R u65 Z1703 65),(R (R Z5778 u106 106) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7172 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3830⟩,⟨⟨(R u1 Z825 1),Z5437,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u103 103),Z6044,(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R (R Z1921 u69 69) u102 102) u103 103)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7708 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4748 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4926 u78 78) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1196,(R (R Z5607 u102 102) u127 127),Z1196,Z1196⟩,⟨Z2259,(R Z6528 u116 116),Z2259,Z2259⟩,Z3390⟩,⟨⟨(R u65 Z421 65),(R (R Z5013 u78 78) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1479,(R (R Z5711 u102 102) u106 106),Z1479,Z1479⟩,⟨(R u121 Z2542 121),Z6851,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3641⟩,⟨⟨Z625,(R Z5306 u127 127),Z625,Z625⟩,⟨(R Z1761 u102 102),Z5809,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2830,(R Z7366 u108 108),Z2830,Z2830⟩,Z3882⟩,⟨⟨(R u84 Z904 84),(R Z5468 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1993 7),Z6166,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),(R (R (R Z7757 u28 28) u92 92) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4797⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4949 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1242 57),(R Z5652 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2342 u110 110),(R (R Z6566 u28 28) u92 92),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3469⟩,⟨⟨Z464,(R Z5039 u78 78),Z464,Z464⟩,⟨Z1560,(R Z5735 u102 102),Z1560,Z1560⟩,⟨(R Z2610 u116 116),(R Z6988 u108 108),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3696⟩,⟨⟨(R u7 Z707 7),(R Z5368 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1823,Z5850,Z1823,Z1823⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7532 u99 99),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4241⟩,⟨⟨(R u84 Z1008 84),(R Z5502 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),Z6292,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z3195 126),(R Z7798 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4816 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4971 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5669 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2402,(R Z6632 u99 99),Z2402,Z2402⟩,Z3528⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z5219,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1646,(R Z5759 u106 106),Z1646,Z1646⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z7114 u108 108),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3778⟩,⟨⟨Z774,Z5405,Z774,Z774⟩,⟨(R (R (R Z1865 u99 99) u108 108) u116 116),(R Z5872 u127 127),(R (R (R Z1865 u99 99) u108 108) u116 116),(R (R (R Z1865 u99 99) u108 108) u116 116)⟩,⟨(R u121 Z2949 121),(R (R Z7596 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4543 u102 102)⟩,⟨⟨(R u87 Z1064 87),(R Z5537 u102 102),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u46 Z2149 46),Z6380,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u126 Z3303 126),(R Z4851 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4887,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,Z5581,Z1128,Z1128⟩,⟨Z2247,Z6476,Z2247,Z2247⟩,Z3353⟩,⟨⟨(R u7 Z340 7),(R (R Z5001 u78 78) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1388 u92 92),(R Z5697 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2500,(R Z6712 u116 116),Z2500,Z2500⟩,Z3609⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z5273 u106 106),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨Z1723,(R (R Z5782 u106 106) u127 127),Z1723,Z1723⟩,⟨Z2767,(R Z7234 u108 108),Z2767,Z2767⟩,Z3854⟩,⟨⟨Z864,(R Z5444 u106 106),Z864,Z864⟩,⟨Z1928,Z6060,Z1928,Z1928⟩,⟨(R u57 Z3019 57),(R (R Z7733 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4774 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4932 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5611 u106 106),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨Z2264,(R (R Z6538 u28 28) u92 92),Z2264,Z2264⟩,Z3417⟩,⟨⟨(R u65 Z428 65),(R (R Z5017 u78 78) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1498,(R (R Z5715 u102 102) u106 106),Z1498,Z1498⟩,⟨(R u121 Z2550 121),(R (R Z6865 u99 99) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3647⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),Z5314,(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨Z1779,Z5828,Z1779,Z1779⟩,⟨Z2839,(R (R Z7393 u108 108) u116 116),Z2839,Z2839⟩,(R Z4055 u78 78)⟩,⟨⟨Z915,(R (R Z5472 u106 106) u127 127),Z915,Z915⟩,⟨Z2030,Z6200,Z2030,Z2030⟩,⟨Z3079,(R (R (R Z7765 u28 28) u92 92) u108 108),Z3079,Z3079⟩,(R Z4802 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4953 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1250 57),(R Z5656 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6580,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3489⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R Z5043 u78 78),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨Z1580,(R Z5740 u102 102),Z1580,Z1580⟩,⟨Z2619,(R (R (R Z6999 u28 28) u92 92) u116 116),Z2619,Z2619⟩,Z3727⟩,⟨⟨(R u7 Z716 7),(R Z5374 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1827,Z5857,Z1827,Z1827⟩,⟨Z2924,(R Z7561 u108 108),Z2924,Z2924⟩,Z4291⟩,⟨⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5510 u102 102),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u57 Z2095 57),Z6316,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3201 126),(R (R Z7813 u108 108) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4828 u106 106)⟩⟩,⟨⟨⟨Z269,(R (R Z4980 u78 78) u102 102),Z269,Z269⟩,⟨Z1320,Z5673,Z1320,Z1320⟩,⟨Z2420,(R Z6644 u99 99),Z2420,Z2420⟩,Z3546⟩,⟨⟨Z546,Z5227,Z546,Z546⟩,⟨(R Z1655 u92 92),(R Z5765 u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2668,(R (R Z7128 u28 28) u92 92),Z2668,Z2668⟩,Z3801⟩,⟨⟨Z780,Z5415,Z780,Z780⟩,⟨(R (R Z1870 u108 108) u116 116),Z5984,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z2953 121),(R Z7641 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4651⟩,⟨⟨Z1079,(R Z5542 u106 106),Z1079,Z1079⟩,⟨Z2189,(R (R Z6410 u28 28) u92 92),Z2189,Z2189⟩,Z3318,(R Z4860 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4892,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5586 u127 127),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2251,Z6492,Z2251,Z2251⟩,Z3373⟩,⟨⟨(R u7 Z344 7),(R (R Z5005 u78 78) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1392 u92 92),Z5703,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R Z6839 u28 28) u92 92),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3614⟩,⟨⟨Z599,Z5280,Z599,Z599⟩,⟨Z1734,(R Z5786 u106 106),Z1734,Z1734⟩,⟨(R u126 Z2807 126),(R Z7261 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3861⟩,⟨⟨Z884,(R Z5459 u102 102),Z884,Z884⟩,⟨(R u46 Z1939 46),Z6100,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z3029 57),(R (R Z7740 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4786⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4940 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 (R u84 Z1213 84) 87),Z5623,(R u87 (R u84 Z1213 84) 87),(R u87 (R u84 Z1213 84) 87)⟩,⟨Z2295,(R (R Z6548 u28 28) u92 92),Z2295,Z2295⟩,Z3427⟩,⟨⟨Z447,(R Z5021 u78 78),Z447,Z447⟩,⟨(R u126 Z1535 126),(R Z5725 u102 102),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2570,(R Z6928 u108 108),Z2570,Z2570⟩,Z3663⟩,⟨⟨(R u46 Z656 46),(R Z5330 u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1789,(R Z5834 u127 127),Z1789,Z1789⟩,⟨(R u87 Z2858 87),(R (R Z7491 u28 28) u92 92),(R u87 Z2858 87),(R u87 Z2858 87)⟩,(R (R Z4081 u78 78) u106 106)⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R Z5487 u127 127),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z2047,Z6236,Z2047,Z2047⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7772 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,Z4807⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4960 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u121 Z1271 121),(R Z5661 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6596 u116 116),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3501⟩,⟨⟨Z493,(R Z5047 u78 78),Z493,Z493⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z5746 u102 102) u127 127),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2632,(R (R Z7058 u28 28) u92 92),Z2632,Z2632⟩,Z3750⟩,⟨⟨(R u7 Z723 7),(R Z5378 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,(R Z5861 u127 127),Z1831,Z1831⟩,⟨Z2928,(R (R Z7588 u28 28) u92 92),Z2928,Z2928⟩,Z4397⟩,⟨⟨Z1030,Z5516,Z1030,Z1030⟩,⟨(R u121 Z2121 121),(R Z6344 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3208 126),(R Z4839 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z4984 u78 78),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1337 u92 92),Z5678,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6660 u108 108),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3563⟩,⟨⟨Z553,Z5244,Z553,Z553⟩,⟨Z1659,(R Z5769 u106 106),Z1659,Z1659⟩,⟨Z2674,(R Z7143 u116 116),Z2674,Z2674⟩,Z3809⟩,⟨⟨(R (R (R Z805 u72 72) u78 78) u79 79),Z5423,(R (R (R Z805 u72 72) u78 78) u79 79),(R (R (R Z805 u72 72) u78 78) u79 79)⟩,⟨Z1885,Z5998,Z1885,Z1885⟩,⟨(R u121 Z2957 121),(R Z7674 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4737 u78 78)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5548 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2207,(R Z6424 u99 99),Z2207,Z2207⟩,Z3322,(R Z4865 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4901,Z35,Z35⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5600 u102 102),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2255,Z6502,Z2255,Z2255⟩,Z3384⟩,⟨⟨(R u1 Z396 1),(R (R Z5009 u78 78) u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5707 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),(R (R (R Z6846 u28 28) u92 92) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3620⟩,⟨⟨Z615,(R Z5302 u127 127),Z615,Z615⟩,⟨Z1741,Z5796,Z1741,Z1741⟩,⟨(R Z2821 u102 102),(R (R Z7322 u28 28) u92 92),(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3868⟩,⟨⟨(R u84 Z894 84),(R Z5464 u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1986 7),(R (R Z6132 u28 28) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),(R (R (R (R Z7750 u28 28) u92 92) u99 99) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4791⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4944 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1221 84),Z5640,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 Z2302 46),(R (R (R Z6556 u28 28) u92 92) u108 108),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3443⟩,⟨⟨Z456,(R Z5034 u78 78),Z456,Z456⟩,⟨(R Z1547 u78 78),(R Z5730 u102 102),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6961 u28 28) u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3690⟩,⟨⟨Z663,(R Z5362 u127 127),Z663,Z663⟩,⟨Z1819,Z5840,Z1819,Z1819⟩,⟨Z2884,(R Z7520 u116 116),Z2884,Z2884⟩,(R Z4107 u78 78)⟩,⟨⟨(R u84 Z952 84),Z5496,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2056,(R Z6268 u99 99),Z2056,Z2056⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),(R Z7783 u108 108),(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩,Z4811⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R (R Z4965 u78 78) u127 127),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u121 Z1280 121),(R Z5665 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6614 u108 108),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3519⟩,⟨⟨Z523,(R (R Z5055 u78 78) u127 127),Z523,Z523⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5755 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2657,(R Z7091 u108 108),Z2657,Z2657⟩,Z3756⟩,⟨⟨Z761,Z5395,Z761,Z761⟩,⟨Z1835,Z5866,Z1835,Z1835⟩,⟨(R u57 Z2941 57),(R (R Z7592 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4515 u102 102) u106 106)⟩,⟨⟨(R Z1049 u23 23),(R Z5520 u127 127),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u121 Z2128 121),Z6360,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3233 u61 61) u64 64),Z4847⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4990 u78 78) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1341,(R Z5686 u127 127),Z1341,Z1341⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R Z6676 u108 108),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3570⟩,⟨⟨Z561,Z5253,Z561,Z561⟩,⟨(R u1 Z1672 1),(R Z5774 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2683,(R Z7159 u108 108),Z2683,Z2683⟩,Z3826⟩,⟨⟨Z811,Z5429,Z811,Z811⟩,⟨Z1914,(R Z6014 u108 108),Z1914,Z1914⟩,⟨(R u121 Z2961 121),(R (R (R Z7693 u28 28) u92 92) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4742 u78 78)⟩,⟨⟨Z1114,Z5563,Z1114,Z1114⟩,⟨(R Z2238 u108 108),Z6440,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3327,Z4869⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22784 ok22784)
