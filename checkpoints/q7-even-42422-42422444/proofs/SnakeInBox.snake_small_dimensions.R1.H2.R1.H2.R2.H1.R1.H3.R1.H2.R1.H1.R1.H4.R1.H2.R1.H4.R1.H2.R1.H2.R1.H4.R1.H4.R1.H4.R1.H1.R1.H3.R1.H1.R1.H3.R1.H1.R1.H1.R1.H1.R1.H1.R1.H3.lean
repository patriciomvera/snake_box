import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s39461 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539301) (lf 7969660049559096819724) (lf 90117)) (node (lf 88859811120685952352403462) (lf 109962706092076) (lf 882809987549134910) (lf 88859811120685952352403462)) (node (lf 99135754527527676485877828) (lf 9150666023434607001652) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080994217999302828) (lf 137998775877654) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 109960827576452) (lf 1032203) (lf 7010456383720266088468) (lf 109960827576452)) (node (lf 62125695672361) (lf 13422805064) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396716465226540220432) (lf 119853881704506) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023543) (lf 1130507971886301232) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 98964502642699) (lf 792716004769005590) (lf 5570207763)) (node (lf 135801968320663) (lf 8486421093999130017820) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549287205854937160) (lf 954875279644983372) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3162383) (lf 630578716770140168) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 119856096428122) (lf 7453250308979743342630) (lf 18143888236557)) (node (lf 4765294659) (lf 1035953265466703912) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 1130484879457419272) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 7453232278088559411208) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597573) (lf 3482023) (lf 7453178237092054122508) (lf 1597573)) (node (lf 10920940896786848227366) (lf 126455917625396) (lf 1071967769371164742) (lf 10920940896786848227366)) (node (lf 113813212455107) (lf 8043645207327418089526) (lf 113813212455107) (lf 113813212455107)) (node (lf 110620845065368920025317422) (lf 1130496975293464602) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86321394720901) (lf 94560953106439) (lf 999880487445200916) (lf 86321394720901)) (node (lf 131953275011216) (lf 136353669906516) (lf 131953275011216) (lf 131953275011216)) (node (lf 14698569923) (lf 900825487046672448) (lf 14698569923) (lf 14698569923)) (node (lf 1117028512710705334) (lf 134702523088952) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10182981059645553156100) (lf 125353654517818) (lf 1071939182069088278) (lf 10182981059645553156100)) (node (lf 66524279119913) (lf 1116978477548781596) (lf 66524279119913) (lf 66524279119913)) (node (lf 1558297154224275482) (lf 9150566961834990714964) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244315) (lf 6124985639985762959368) (lf 3244315) (lf 3244315))) (node (node (lf 4228112411) (lf 126452293746699) (lf 7453340380972290916390) (lf 4228112411)) (node (lf 117111478853827) (lf 7379517379178834346028) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616103) (lf 137997836746760) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211591) (lf 7010591485112017682440) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409392645) (lf 10469212171) (lf 747674508655378444) (lf 1409392645)) (node (lf 94569476931722) (lf 136351656640566) (lf 130849266532432) (lf 94569476931722)) (node (lf 121509793849541) (lf 8855464076158700388406) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192107185) (lf 138001057775648) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 647199) (lf 126453166161960) (lf 8191183112428646236180) (lf 647199)) (node (lf 1387139475112869908) (lf 15301853284) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 119311307415701) (lf 1035933475868033088) (lf 119311307415701) (lf 119311307415701)) (node (lf 137455329968348) (lf 138001863196740) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10256777031044682629126) (lf 1116998270033264704) (lf 7453232287984164061210) (lf 10256777031044682629126)) (node (lf 1414162721943142426) (lf 100059450884136) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1810645) (lf 1026938369899003990) (lf 1810645) (lf 1810645)) (node (lf 3457321) (lf 7010438362724686807048) (lf 3457321) (lf 3457321))) (node (node (lf 1297071879269613584) (lf 94568469331996) (lf 7010555475006696325162) (lf 1297071879269613584)) (node (lf 8412634141899923931268) (lf 9150503889449974857772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 1103478675124649996) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244369) (lf 8191237149027105013768) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 14362402902) (lf 76972793839628) (lf 319495)) (node (lf 1062946280693907596) (lf 119859653066816) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6376005711) (lf 1116998268757737530) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 137999849930790) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 1080958476085461003) (lf 972858890352525332) (lf 3288473613)) (node (lf 93696104703966975552176150) (lf 7527082315773431414812) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804653084887) (lf 8486529204579442917448) (lf 135804653084887) (lf 135804653084887)) (node (lf 3285391) (lf 1130525565817438282) (lf 3285391) (lf 3285391))) (node (node (lf 50031738740763) (lf 112159515033676) (lf 91266444738592) (lf 50031738740763)) (node (lf 12886466718) (lf 1026930672914726952) (lf 12886466718) (lf 12886466718)) (node (lf 14967070879) (lf 1035953267077333092) (lf 14967070879) (lf 14967070879)) (node (lf 3260721) (lf 8191047997842755108872) (lf 3260721) (lf 3260721))) (node (node (lf 15369412781) (lf 12080021544) (lf 855785091249979448) (lf 15369412781)) (node (lf 40136939708425) (lf 819754096684089396) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 137998641659924) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440987) (lf 972852293282758664) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155655) (lf 3457383) (lf 5682272791614206427148) (lf 155655)) (node (lf 1035927981061849222) (lf 119858310889516) (lf 972881980096708670) (lf 1035927981061849222)) (node (lf 118760746287240) (lf 918834384642457654) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129856929871) (lf 1103483073842315286) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 352267) (lf 810733704162213916) (lf 693635711844433940) (lf 352267)) (node (lf 62126769446953) (lf 125358016593996) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839167571) (lf 1117018059967332410) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 134701986218032) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 963870384875814966) (lf 8191210135125922136086) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 8043735265026314502172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043093) (lf 1026932872340865100) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293455) (lf 7010393326728413020168) (lf 3293455) (lf 3293455))) (node (node (lf 86322065875085) (lf 1117012563684425818) (lf 792724800862027814) (lf 86322065875085)) (node (lf 14161584323) (lf 126450951569448) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 1130494775062216712) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 8781397851398063046664) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597575) (lf 3539315) (lf 828739301008474124) (lf 1597575)) (node (lf 32438747504683) (lf 12080627764) (lf 130849266335814) (lf 32438747504683)) (node (lf 927853687049044106) (lf 9150449851752004452406) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16108085454) (lf 1130511268944838682) (lf 16108085454) (lf 16108085454))) (node (node (lf 112711552966797) (lf 100064618266664) (lf 6494001592850987663380) (lf 112711552966797)) (node (lf 3959857203) (lf 126458199326806) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369477) (lf 954868682575216704) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872496543862660726840) (lf 134702523285560) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 99516339626117) (lf 136347495383051) (lf 855768595756744730) (lf 99516339626117)) (node (lf 136901614297269) (lf 94561892663336) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610379350171) (lf 1035944470984310868) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178785) (lf 7010429355525432049672) (lf 3178785) (lf 3178785))) (node (node (lf 6375858207) (lf 136348770959466) (lf 7453367402570055188518) (lf 6375858207)) (node (lf 125908377182403) (lf 94566456180780) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798918) (lf 137997836943368) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342663) (lf 828737105206640648) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000343173) (lf 12080734260) (lf 747674510937079820) (lf 10000343173)) (node (lf 164929965760554) (lf 14227767354) (lf 164929965760554) (lf 164929965760554)) (node (lf 130305886871693) (lf 1035927978309894198) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175186096) (lf 138002265882656) (lf 16175186096) (lf 16175186096))) (node (node (lf 1187975) (lf 8456044555) (lf 7453367392674450538516) (lf 1187975)) (node (lf 101716973740181) (lf 15436071014) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002017000365523092) (lf 9150666030031676768320) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040505) (lf 1130525565414785092) (lf 1040505) (lf 1040505))) (node (node (lf 100615985488019) (lf 981894679258415176) (lf 828747000811290650) (lf 100615985488019)) (node (lf 69823350956091) (lf 105557411708968) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832803997) (lf 1117010363788755030) (lf 14832803997) (lf 14832803997)) (node (lf 3260715) (lf 675614716265152520) (lf 3260715) (lf 3260715))) (node (node (lf 1400995) (lf 109961632350236) (lf 972870984980430890) (lf 1400995)) (node (lf 47834058006599) (lf 8855419034664868462636) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243913) (lf 137998105100300) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391829) (lf 972852292208869384) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1368199) (lf 14630871130) (lf 76972793921548) (lf 1368199)) (node (lf 7449485359) (lf 131954281152576) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 109958276907066) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 134701315325990) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 94566456066059) (lf 693636808134836246) (lf 5435957257)) (node (lf 105015777091751) (lf 819740902544556060) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568621101266) (lf 1026930674659786824) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3178761) (lf 16442523728) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 112158642372619) (lf 104460584468512) (lf 85232590957989897410068490)) (node (lf 35738356228145) (lf 109959619084328) (lf 35738356228145) (lf 35738356228145)) (node (lf 14967087321) (lf 1080990361923174502) (lf 14967087321) (lf 14967087321)) (node (lf 3391797) (lf 882780298318970888) (lf 3391797) (lf 3391797))) (node (node (lf 125356406571170) (lf 13422362664) (lf 8781532985775163473976) (lf 125356406571170)) (node (lf 57730333745223) (lf 9150449850652492824628) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751488355205353373736) (lf 1103483073708097556) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162463) (lf 5534689831825006821388) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 286739) (lf 3359083) (lf 675616915288408076) (lf 286739)) (node (lf 57727649128487) (lf 136350985551916) (lf 107759119417412) (lf 57727649128487)) (node (lf 1663051) (lf 1026920777309962294) (lf 1663051) (lf 1663051)) (node (lf 62129856897071) (lf 1130514567211335702) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1400971) (lf 918820095219302428) (lf 747678904554356756) (lf 1400971)) (node (lf 91882494649641645491191824) (lf 136353133035596) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5839151123) (lf 126452293746746) (lf 5839151123) (lf 5839151123)) (node (lf 7986798679) (lf 138000521297968) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 1035927979182309430) (lf 882787995705966614) (lf 14161207443)) (node (lf 35737953558581) (lf 9150548916650155622428) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564368585) (lf 1080976068272013388) (lf 14564368585) (lf 14564368585)) (node (lf 3277077) (lf 630578719991365640) (lf 3277077) (lf 3277077))) (node (node (lf 990878240020267148) (lf 1080989264223535204) (lf 828753595599355942) (lf 990878240020267148)) (node (lf 1613893) (lf 131948912394280) (lf 1613893) (lf 1613893)) (node (lf 195719848542276) (lf 1130504670667014152) (lf 195719848542276) (lf 195719848542276)) (node (lf 3350935) (lf 7231889363602151653384) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3473785) (lf 909804095509102604) (lf 1335443)) (node (lf 58827831861283) (lf 112162400469046) (lf 130849266532422) (lf 58827831861283)) (node (lf 1679437) (lf 918834387998048310) (lf 1679437) (lf 1679437)) (node (lf 7584211049) (lf 137999044706330) (lf 7584211049) (lf 7584211049))) (node (node (lf 7527046286980976582794) (lf 105562444922920) (lf 8191102047635353419796) (lf 7527046286980976582794)) (node (lf 12148170915) (lf 14362329174) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522515988) (lf 8486484164185122619456) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1121531563521802424) (lf 138001460543550) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 810733704834072708) (lf 963875882433953856) (lf 84667764310042) (lf 810733704834072708)) (node (lf 1116998273120780468) (lf 981879282806915112) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9224371956933029675162) (lf 1080980467258097748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326241) (lf 666607517010395144) (lf 3326241) (lf 3326241))) (node (node (lf 12819095703) (lf 1117024658312331376) (lf 91266445000742) (lf 12819095703)) (node (lf 125908377215173) (lf 8486367059599694495788) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726941351) (lf 1130485979237498892) (lf 135805726941351) (lf 135805726941351)) (node (lf 3195211) (lf 7453340364479616499720) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1155205) (lf 12885426187) (lf 792710507210866700) (lf 1155205)) (node (lf 11879686315) (lf 868410) (lf 11879686315) (lf 11879686315)) (node (lf 990904631520952460) (lf 900825483422728250) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974899) (lf 16845176864) (lf 974899) (lf 974899))) (node (node (lf 1695883) (lf 864785695783780396) (lf 81369229738004) (lf 1695883)) (node (lf 1499191) (lf 136355548954736) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 918844282260521032) (lf 52232775720983) (lf 52232775720983)) (node (lf 991297) (lf 16844980294) (lf 991297) (lf 991297))) (node (node (lf 963857191810515078) (lf 1080973871060746312) (lf 84669375234074) (lf 963857191810515078)) (node (lf 69823216705583) (lf 136347495383080) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364418591) (lf 1080983764853407834) (lf 69825364418591) (lf 69825364418591)) (node (lf 3391789) (lf 8781325793804024987656) (lf 3391789) (lf 3391789))) (node (node (lf 12013854883) (lf 119857237147676) (lf 96762392526896) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 1035922480751755308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273269289) (lf 137998105182220) (lf 57731273269289) (lf 57731273269289)) (node (lf 3539285) (lf 909801896888844296) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9740205138888510980100) (lf 15436177510) (lf 1071933684510949388) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 116561655005256) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 112157300195386) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 1130507971483648042) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 918833289358835764) (lf 693636812966674454) (lf 9731940489)) (node (lf 135802102669479) (lf 1116978477548388380) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568621101206) (lf 1035937873914544200) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3293449) (lf 138003205652568) (lf 3293449) (lf 3293449))) (node (node (lf 120407194820755) (lf 1117009265149542484) (lf 6979895328) (lf 120407194820755)) (node (lf 4362477601) (lf 116556688949288) (lf 4362477601) (lf 4362477601)) (node (lf 1818840) (lf 1080990362862747750) (lf 1818840) (lf 1818840)) (node (lf 3522869) (lf 972852292208558088) (lf 3522869) (lf 3522869))) (node (node (lf 125356406571140) (lf 14630469672) (lf 1071957873766481976) (lf 125356406571140)) (node (lf 57729796874309) (lf 9150503893848021368884) (lf 57729796874309) (lf 57729796874309)) (node (lf 1630363545428901930) (lf 137998641971220) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3318163) (lf 6272559594774731063308) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3539307) (lf 6789095450437302304780) (lf 1106053)) (node (lf 31339370061833) (lf 109963242962996) (lf 1071964470836527172) (lf 31339370061833)) (node (lf 99739700883462732043010058) (lf 100064014319670) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324303) (lf 137998776467478) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 42334217805837) (lf 85771235967004) (lf 882786895388737556) (lf 42334217805837)) (node (lf 132503030833297) (lf 125358553464916) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 1117024657037197370) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 1103489673193881656) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 109960491499578) (lf 909809595080851478) (lf 1220629)) (node (lf 66524816023607) (lf 9150566931048665137180) (lf 66524816023607) (lf 66524816023607)) (node (lf 1117012018962530504) (lf 1117004866230616140) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3293463) (lf 8781280757807751200776) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 125353654730852) (lf 8191183122324250886182) (lf 2214846487)) (node (lf 55531042086981) (lf 131949851967528) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 134699301781512) (lf 15906676933) (lf 15906676933)) (node (lf 3227973) (lf 765686710423339016) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 3416479) (lf 6494001588452941152268) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 125356540198966) (lf 999910174930747466) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 8486484158687564480566) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210993) (lf 137999849668640) (lf 7584210993) (lf 7584210993))) (node (node (lf 647185) (lf 119856096297000) (lf 828743699994705940) (lf 647185)) (node (lf 819754100241744018) (lf 14630764634) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 119311307530437) (lf 1026926276613275712) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056413) (lf 134702925938750) (lf 2056413) (lf 2056413))) (node (node (lf 7822230220957683957892) (lf 1035933476740448320) (lf 6789149501329412243482) (lf 7822230220957683957892)) (node (lf 34638576050203) (lf 819754091852234792) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810651) (lf 981902373625217110) (lf 1810651) (lf 1810651)) (node (lf 3260711) (lf 5682272789415183171592) (lf 3260711) (lf 3260711))) (node (node (lf 10625612834976808796176) (lf 136348502573176) (lf 1071947978161913894) (lf 10625612834976808796176)) (node (lf 117111747289221) (lf 8855337969871575646252) (lf 117111747289221) (lf 117111747289221)) (node (lf 135255434215590) (lf 137998104789004) (lf 135255434215590) (lf 135255434215590)) (node (lf 3457357) (lf 882780298453483528) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1613957) (lf 13691347020) (lf 855760901994168332) (lf 1613957)) (node (lf 11879686285) (lf 109964048269376) (lf 11879686285) (lf 11879686285)) (node (lf 1062970472097415308) (lf 1026926274868150330) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1666396739890462770) (lf 1103483074916057126) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 927828394321723526) (lf 1026915282369413164) (lf 8191264177221939052564) (lf 927828394321723526)) (node (lf 34638307680295) (lf 1116978477548240924) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038939215151126) (lf 8486484168583169130568) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 16442523718) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 109960491941960) (lf 792724797103849504) (lf 1269787)) (node (lf 96114251522628260181950494) (lf 1026926274868150312) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12913288357382309134366) (lf 1080983765792981082) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3522861) (lf 7231817306008113594376) (lf 3522861) (lf 3522861))) (node (node (lf 12148121763) (lf 131951865233436) (lf 972874283515314224) (lf 12148121763)) (node (lf 1646665) (lf 1080958477025542188) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 1103512759985618956) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227993) (lf 999873890375827464) (lf 3227993) (lf 3227993)))) (node (node (node (lf 900799099506311300) (lf 16107266160) (lf 675621314945531924) (lf 900799099506311300)) (node (lf 35737416622121) (lf 126457259802696) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843434569) (lf 116556688949306) (lf 62127843434569) (lf 62127843434569)) (node (lf 2040053) (lf 138000118448170) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 98965375500340) (lf 747680006213517334) (lf 1204243)) (node (lf 100617327796375) (lf 9150449837458353291292) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882133) (lf 9150666034429723279432) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244301) (lf 138004682096744) (lf 3244301) (lf 3244301))) (node (node (lf 981870491076804746) (lf 1117010363385823243) (lf 122052770775072) (lf 981870491076804746)) (node (lf 12953567408) (lf 119853881704488) (lf 12953567408) (lf 12953567408)) (node (lf 7181475939) (lf 136347898544234) (lf 7181475939) (lf 7181475939)) (node (lf 3178809) (lf 6789149491433807593480) (lf 3178809) (lf 3178809))) (node (node (lf 88858040197222780681601030) (lf 16107044904) (lf 8781623057767711047736) (lf 88858040197222780681601030)) (node (lf 57730333810761) (lf 963869284760207412) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175177901) (lf 134700107366420) (lf 16175177901) (lf 16175177901)) (node (lf 3391845) (lf 7231790286609372577804) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 8191020978444014092300) (lf 155653)) (node (lf 127005875298467) (lf 112161729380396) (lf 104458973921342) (lf 127005875298467)) (node (lf 99135754527523827993837576) (lf 1080962875072053300) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1957999) (lf 1130494776001740822) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 1138814) (lf 7231817312605183361044) (lf 1138699)) (node (lf 62126769446957) (lf 116561923440716) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716465226540187664) (lf 1080983764853276730) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523817079) (lf 1103489672657010736) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 98965375664180) (lf 828744801788035094) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 918820093004709916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549304248486510664) (lf 8486466156383682871372) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3211535) (lf 6124949611188743929864) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 1080983764853276683) (lf 8191120071929467584550) (lf 15944730714125)) (node (lf 5033730115) (lf 1080989262411497512) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 1130485978969063432) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 747672310303211528) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1138823) (lf 3359091) (lf 7969687071156861091852) (lf 1138823)) (node (lf 10920940896786378440712) (lf 12080463924) (lf 118753162035270) (lf 10920940896786378440712)) (node (lf 120410416455883) (lf 8412580088802280210486) (lf 120410416455883) (lf 120410416455883)) (node (lf 110621361578709332567638062) (lf 1130500273828397082) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 95118293082253) (lf 94567060045864) (lf 81370840039444) (lf 95118293082253)) (node (lf 131954281685136) (lf 14228111444) (lf 131954281685136) (lf 131954281685136)) (node (lf 14698569875) (lf 9150503900445091135552) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 138001057972280) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626131) (lf 126452897726522) (lf 747682203089240090) (lf 99516339626131)) (node (lf 66524816023593) (lf 85770363551772) (lf 66524816023593) (lf 66524816023593)) (node (lf 1558297154224209946) (lf 981901275455766612) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277083) (lf 6272559592575707807752) (lf 3277083) (lf 3277083))) (node (node (lf 6375596059) (lf 126453166358630) (lf 8191210143922015158310) (lf 6375596059)) (node (lf 125907571876035) (lf 819749698637578284) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273252903) (lf 1130522262853320712) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 828737102924939272) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 10470121500) (lf 7453232280287582666764) (lf 4630618117)) (node (lf 11476942986) (lf 12214845494) (lf 999917871512141912) (lf 11476942986)) (node (lf 130305886871749) (lf 1026920779055136822) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175186156) (lf 138001460477984) (lf 16175186156) (lf 16175186156))) (node (node (lf 647215) (lf 131950724382760) (lf 828743702276407316) (lf 647215)) (node (lf 169328347856916) (lf 15435907174) (lf 169328347856916) (lf 169328347856916)) (node (lf 9003002018649834406084) (lf 1080969471202246720) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523735103) (lf 134703328395332) (lf 8523735103) (lf 8523735103))) (node (node (lf 10256777044238822162438) (lf 105562176995392) (lf 747682205907861530) (lf 10256777044238822162438)) (node (lf 1564735) (lf 864791188308672552) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 1035945569153761366) (lf 1810637) (lf 1810637)) (node (lf 3522857) (lf 7231799291609604079624) (lf 3522857) (lf 3522857))) (node (node (lf 1335331) (lf 100066027552796) (lf 828755796904312874) (lf 1335331)) (node (lf 8412670170696942895236) (lf 954857687458938924) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273498697) (lf 1103483073171226636) (lf 57731273498697) (lf 57731273498697)) (node (lf 3260753) (lf 882780300735184904) (lf 3260753) (lf 3260753)))) (node (node (node (lf 581639) (lf 14362001419) (lf 1071933684510670860) (lf 581639)) (node (lf 3288719403) (lf 125357211287616) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 105561572507706) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 1130514568285077542) (lf 2056439) (lf 2056439))) (node (node (lf 5435957261) (lf 1080958477897957420) (lf 8781623037976501747732) (lf 5435957261)) (node (lf 105015777091763) (lf 810733703289798684) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610110881943) (lf 1026930673317609544) (lf 122610110881943) (lf 122610110881943)) (node (lf 3318163) (lf 138002266128458) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 1080976068271767563) (lf 96764002959392) (lf 85231410240267290920763402)) (node (lf 105565935550622) (lf 1035937872303685672) (lf 105565935550622) (lf 105565935550622)) (node (lf 14967038159) (lf 9150666049822886068324) (lf 14967038159) (lf 14967038159)) (node (lf 3309873) (lf 8781343808202534502408) (lf 3309873) (lf 3309873))) (node (node (lf 15369347205) (lf 12214255656) (lf 882806686732550200) (lf 15369347205)) (node (lf 48933703852103) (lf 1116991671687921716) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129453998121) (lf 1130494775867523092) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473755) (lf 999873891047030792) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155659) (lf 3539303) (lf 6124994649384040972300) (lf 155659)) (node (lf 126456052375686) (lf 125355869110316) (lf 8781623061066245931070) (lf 126456052375686)) (node (lf 13490487432) (lf 954863182198292534) (lf 13490487432) (lf 13490487432)) (node (lf 62129856929839) (lf 1130504671606538262) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 614411) (lf 85771235573788) (lf 7969687075554907602964) (lf 614411)) (node (lf 62125695639569) (lf 126457528238156) (lf 62125695639569) (lf 62125695639569)) (node (lf 6107603027) (lf 125352782102586) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 138000521101360) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 981884783653765174) (lf 855766399552307222) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 9150539909450900865052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384969) (lf 8855464088253328293964) (lf 14564384969) (lf 14564384969)) (node (lf 3326223) (lf 7231754255613330292744) (lf 3326223) (lf 3326223))) (node (node (lf 86321998758028) (lf 119855828156506) (lf 8781442903887011250214) (lf 86321998758028)) (node (lf 15235326147) (lf 1080990361923141672) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727339076) (lf 1130496974085505032) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244351) (lf 6494019600652427411464) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204363) (lf 3252619) (lf 855760899175350284) (lf 1204363)) (node (lf 58827026571307) (lf 12214288438) (lf 999917870841004102) (lf 58827026571307)) (node (lf 981897982156300426) (lf 7527172402059630149686) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 131957436235982) (lf 134700509741082) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 6346382602072256233604) (lf 100059182333963) (lf 6789149498030877360148) (lf 6346382602072256233604)) (node (lf 3557187619) (lf 14362165334) (lf 3557187619) (lf 3557187619)) (node (lf 46734814781461) (lf 9150548936441364922432) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775325369) (lf 138001058168888) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117108525670533) (lf 136348770959418) (lf 882790193923620890) (lf 117108525670533)) (node (lf 136902151184567) (lf 864785690750451752) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066907) (lf 1117009263874359380) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211553) (lf 7231790284410349322248) (lf 3211553) (lf 3211553))) (node (node (lf 10671579287) (lf 8456585227) (lf 882796791798988838) (lf 10671579287)) (node (lf 117111747322053) (lf 7379562415175108132908) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118798886) (lf 1130534357481406472) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408201) (lf 8781478916191355863048) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1122437) (lf 12214919222) (lf 8781397853597086302220) (lf 1122437)) (node (lf 1351106279510458380) (lf 14362001466) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 121509793800333) (lf 100064014712886) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175169712) (lf 16844980256) (lf 16175169712) (lf 16175169712))) (node (node (lf 1302673) (lf 9329164328) (lf 882786896194338836) (lf 1302673)) (node (lf 12148170901) (lf 16107044970) (lf 12148170901) (lf 12148170901)) (node (lf 9003002018649834291348) (lf 1080969472141819968) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1040497) (lf 134703328591940) (lf 1040497) (lf 1040497))) (node (node (lf 118209782145171) (lf 1026930675532202056) (lf 8191210137324945391642) (lf 118209782145171)) (node (lf 69823350956087) (lf 109955995090984) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832738461) (lf 1035947768177016922) (lf 14832738461) (lf 14832738461)) (node (lf 3309867) (lf 7969669054559328321544) (lf 3309867) (lf 3309867))) (node (node (lf 1466531) (lf 112160655638556) (lf 1071950177185366058) (lf 1466531)) (node (lf 56630151028807) (lf 9150566939844758159404) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454243881) (lf 1103492968776024076) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424597) (lf 999873890375745544) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 15301959780) (lf 1071933684510752780) (lf 1122313)) (node (lf 3154468903) (lf 136352327729216) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1117002666804314170) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 137999850209318) (lf 2056419) (lf 2056419))) (node (node (lf 3288604689) (lf 94567329153068) (lf 6125012669280108625942) (lf 3288604689)) (node (lf 105015777091735) (lf 918820090991296540) (lf 105015777091735) (lf 105015777091735)) (node (lf 999917878962176150) (lf 1035937872572366920) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3211529) (lf 16845176912) (lf 3211529) (lf 3211529))) (node (node (lf 87421711769747) (lf 112159515197516) (lf 107756837699616) (lf 87421711769747)) (node (lf 35738356228129) (lf 981896874993221672) (lf 35738356228129) (lf 35738356228129)) (node (lf 14899970264) (lf 1117019159479009382) (lf 14899970264) (lf 14899970264)) (node (lf 3424565) (lf 74771488571400) (lf 3424565) (lf 3424565))) (node (node (lf 125355869618308) (lf 13690830888) (lf 909828284765225016) (lf 125355869618308)) (node (lf 48933166964745) (lf 864790092957876276) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 1130504671472320532) (lf 61030076604459) (lf 61030076604459)) (node (lf 3211615) (lf 5682263784414951669772) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 548883) (lf 3441003) (lf 675616916899020812) (lf 548883)) (node (lf 31338833174537) (lf 11543756844) (lf 972885277557784644) (lf 31338833174537)) (node (lf 58829979623499) (lf 1035927976698921014) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574767) (lf 137998776270870) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1663115) (lf 981870490002604060) (lf 765693303332274196) (lf 1663115)) (node (lf 91882494649641645491159056) (lf 13691240524) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14430150867) (lf 131948912394298) (lf 14430150867) (lf 14430150867)) (node (lf 7986798647) (lf 1130534360165761072) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 100064887128118) (lf 82468741365782) (lf 12013756563)) (node (lf 31339772813353) (lf 963856090620674076) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711885013) (lf 112158642618444) (lf 16711885013) (lf 16711885013)) (node (lf 3162391) (lf 7969624018563054534664) (lf 3162391) (lf 3162391))) (node (node (lf 120956816359564) (lf 1117018059967332363) (lf 7453313359374526644262) (lf 120956816359564)) (node (lf 46734412161093) (lf 136347495776296) (lf 46734412161093) (lf 46734412161093)) (node (lf 195720049893444) (lf 1130507969201946632) (lf 195720049893444) (lf 195720049893444)) (node (lf 3547567) (lf 765686708141637640) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3539321) (lf 972854491231813644) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 116560447045686) (lf 999910174259544138) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 954863185017077814) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913489) (lf 1130525562596212762) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7527046286980775231620) (lf 109960491499560) (lf 747678908983590932) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 126458467762266) (lf 12148170899) (lf 12148170899)) (node (lf 12544182333624451366932) (lf 8855419045659984740416) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 136905573990584) (lf 1130514569895690302) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 954848892909928580) (lf 981890281211904064) (lf 972862187813208090) (lf 954848892909928580)) (node (lf 136351858475188) (lf 94565113888808) (lf 136351858475188) (lf 136351858475188)) (node (lf 9224371956933029609626) (lf 1117009264277127252) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162407) (lf 7969660047360073564168) (lf 3162407) (lf 3162407))) (node (node (lf 14966579351) (lf 131950456062064) (lf 909818391173873702) (lf 14966579351)) (node (lf 117111478853765) (lf 9150449846254446313516) (lf 117111478853765) (lf 117111478853765)) (node (lf 135255904018658) (lf 1103466580496564236) (lf 135255904018658) (lf 135255904018658)) (node (lf 3244363) (lf 855758701360300040) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221601413) (lf 13422878792) (lf 7010591487311040937996) (lf 13221601413)) (node (lf 97318390292621) (lf 16107044922) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 954868679756480570) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811091) (lf 138004682096672) (lf 811091) (lf 811091))) (node (node (lf 1302663) (lf 918828887084204043) (lf 972858889278636052) (lf 1302663)) (node (lf 34638441930791) (lf 16107159664) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106488855) (lf 9150503904843137646664) (lf 48934106488855) (lf 48934106488855)) (node (lf 925761) (lf 134704670638150) (lf 925761) (lf 925761))) (node (node (lf 963870385950048390) (lf 1117002667811340360) (lf 84669375315994) (lf 963870385950048390)) (node (lf 96111964126363120197550110) (lf 8456192040) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913288357382577635406) (lf 1117012562409242714) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3440941) (lf 693629111553441800) (lf 3440941) (lf 3440941))) (node (node (lf 15235080355) (lf 125354795368476) (lf 96764003139632) (lf 15235080355)) (node (lf 98531217821732469624815622) (lf 1080958476085968940) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 1103503963892465676) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359063) (lf 8191264170624869285896) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760605864921497911300) (lf 868363) (lf 5682272796012252938260) (lf 79791760605864921497911300)) (node (lf 7449468967) (lf 117661166649416) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 1117004865827602490) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 1130511270018580522) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 981883684142137396) (lf 82470351667222) (lf 11879456909)) (node (lf 135802102669463) (lf 85770363158556) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951382) (lf 1080973869248757832) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326217) (lf 138003608305758) (lf 3326217) (lf 3326217))) (node (node (lf 711654513434574986) (lf 981902375571374166) (lf 111057654333472) (lf 711654513434574986)) (node (lf 106115691389105) (lf 1117010363385823272) (lf 106115691389105) (lf 106115691389105)) (node (lf 1802456) (lf 1117019159881777254) (lf 1802456) (lf 1802456)) (node (lf 3359031) (lf 74773770272776) (lf 3359031) (lf 3359031))) (node (node (lf 1368103) (lf 15301640232) (lf 909828286778523704) (lf 1368103)) (node (lf 44535120437257) (lf 918833288486420532) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630361895557480490) (lf 1130514567077117972) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3342687) (lf 6493920523659648335884) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 7010456379322219577356) (lf 1138821)) (node (lf 57728186064937) (lf 117659824472116) (lf 111056043720774) (lf 57728186064937)) (node (lf 99740291179273090748661770) (lf 7379562420672666271798) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324271) (lf 1130534358420930582) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 80999653353768227677749252) (lf 1116978477548142603) (lf 81368558338068) (lf 80999653353768227677749252)) (node (lf 132504104607889) (lf 126458065109076) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698602707) (lf 131949851967546) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 134702523007032) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801187861) (lf 112159514787898) (lf 82470352060438) (lf 46732801187861)) (node (lf 66524279136297) (lf 1035913683316555804) (lf 66524279136297) (lf 66524279136297)) (node (lf 1794139) (lf 8043744303011894837332) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 5534689829625983565832) (lf 3326231) (lf 3326231))) (node (node (lf 4228128799) (lf 126453166194790) (lf 828753597881057318) (lf 4228128799)) (node (lf 97926090784102505085681668) (lf 136347898544168) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099008066820260036) (lf 137997836664840) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3260741) (lf 8781415865796572561416) (lf 3260741) (lf 3260741)))) (node (node (node (lf 872488965) (lf 3383707) (lf 6789149493632830849036) (lf 872488965)) (node (lf 94569476931722) (lf 126456051843126) (lf 1071967769371410506) (lf 94569476931722)) (node (lf 1495239061920104516) (lf 981884781439172662) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856716849) (lf 138000118136864) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 253963) (lf 125351036780555) (lf 7453313349478921994260) (lf 253963)) (node (lf 1482805) (lf 15301689444) (lf 1482805) (lf 1482805)) (node (lf 121510330785941) (lf 1035933474525855808) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007277) (lf 138001460822078) (lf 2007277) (lf 2007277))) (node (node (lf 954862087519248516) (lf 105560230330379) (lf 7010510430214329516058) (lf 954862087519248516)) (node (lf 1414164371814629418) (lf 918833285130780712) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853205) (lf 8855419057754612645974) (lf 14832853205) (lf 14832853205)) (node (lf 3309863) (lf 675614713043927048) (lf 3309863) (lf 3309863))) (node (node (lf 1297054836638056464) (lf 136347898544139) (lf 972868785957175334) (lf 1297054836638056464)) (node (lf 125908377182341) (lf 9150485875051465343020) (lf 125908377182341) (lf 125908377182341)) (node (lf 135255904018598) (lf 1103473177566429196) (lf 135255904018598) (lf 135255904018598)) (node (lf 3490125) (lf 7453367386077380771848) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1105927) (lf 14228185172) (lf 882782498147827724) (lf 1105927)) (node (lf 15906250925) (lf 112163071557696) (lf 15906250925) (lf 15906250925)) (node (lf 1695823) (lf 1035933474257109050) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 1130504672680280102) (lf 2023669) (lf 2023669))) (node (node (lf 1187857) (lf 1035922481624170540) (lf 909808495569223700) (lf 1187857)) (node (lf 34638307581975) (lf 85770363011100) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511405016791359471638) (lf 981894677043822664) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3219847) (lf 16845176902) (lf 3219847) (lf 3219847))) (node (node (lf 32437673631771) (lf 981896878281670732) (lf 828753594659684384) (lf 32437673631771)) (node (lf 106115691372703) (lf 1035933474257109032) (lf 106115691372703) (lf 106115691372703)) (node (lf 105785658223678075989245982) (lf 1035953265735155812) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178801) (lf 693629114103578632) (lf 3178801) (lf 3178801))) (node (node (lf 15369347235) (lf 136349911810076) (lf 1071953475720249392) (lf 15369347235)) (node (lf 44535120453701) (lf 1116987274044571692) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500738601) (lf 1130534357749841932) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277145) (lf 74773770665992) (lf 3277145) (lf 3277145)))) (node (node (node (lf 900799099506311300) (lf 16644104312) (lf 6125012668180596998164) (lf 900799099506311300)) (node (lf 62126769446959) (lf 13422641224) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843418185) (lf 981902372551442490) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007269) (lf 1130525563669954602) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 1080962874132037643) (lf 747680008495218710) (lf 1543675923)) (node (lf 105015642742935) (lf 864776898818342940) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882121) (lf 1080973870188331080) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260685) (lf 5460866824533992112136) (lf 3260685) (lf 3260685))) (node (node (lf 981871590588432522) (lf 1117010364661170262) (lf 130849266532384) (lf 981871590588432522)) (node (lf 106115624272048) (lf 1080983764853276712) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181492323) (lf 1117024657439916144) (lf 7181492323) (lf 7181492323)) (node (lf 3227961) (lf 7010510420318724866056) (lf 3227961) (lf 3227961))) (node (node (lf 88859811084653856798556166) (lf 16643981352) (lf 999900279326097464) (lf 88859811084653856798556166)) (node (lf 48933703852041) (lf 9150566944242804670516) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676941) (lf 137998642249748) (lf 15906676941) (lf 15906676941)) (node (lf 3424613) (lf 666609715362562060) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 666609717644263436) (lf 286725)) (node (lf 100066766635142) (lf 116559775957036) (lf 104460584534078) (lf 100066766635142)) (node (lf 119310502109321) (lf 1116991672091082804) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856929895) (lf 1130496975025029142) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 106507) (lf 85771235426332) (lf 693635711173345300) (lf 106507)) (node (lf 62125695672337) (lf 117661435084876) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396716465226405969936) (lf 1117012562409111610) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8121147495) (lf 138000521019440) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 100064886734902) (lf 8781478923887937257494) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 9150503880653881835548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384981) (lf 9150548943038434689100) (lf 14564384981) (lf 14564384981)) (node (lf 3244303) (lf 6272523563778688778248) (lf 3244303) (lf 3244303))) (node (node (lf 18143888187405) (lf 1080983766665396314) (lf 765703203097755686) (lf 18143888187405)) (node (lf 5033746499) (lf 1117018059967332392) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 1130488177992351752) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 8191102041038283653128) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204359) (lf 3424627) (lf 747674506507845644) (lf 1204359)) (node (lf 89464347826477860678582280) (lf 131953475846196) (lf 122052099571782) (lf 89464347826477860678582280)) (node (lf 981897982156300482) (lf 8486367065097252634678) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 132507192058063) (lf 1130504671874973722) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 112711552868493) (lf 94560953106443) (lf 1071938082556870676) (lf 112711552868493)) (node (lf 1466419) (lf 119861129461846) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 918839885556187200) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121032793) (lf 1130522266074546232) (lf 8121032793) (lf 8121032793))) (node (node (lf 117108525670547) (lf 126453166161978) (lf 765696601867157530) (lf 117108525670547)) (node (lf 11511056563710617616424) (lf 9150666010240467468316) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1558295504352788506) (lf 1026937271729553492) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293467) (lf 6493920521460625080328) (lf 3293467) (lf 3293467))) (node (node (lf 4228112407) (lf 131948912394251) (lf 855775195645329446) (lf 4228112407)) (node (lf 117111747289283) (lf 864785690750566444) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808365639) (lf 1130525561388253192) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260743) (lf 7453313342881852227592) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630683653) (lf 1105960) (lf 747674509326467084) (lf 4630683653)) (node (lf 1417261) (lf 12885426234) (lf 1071975465952804952) (lf 1417261)) (node (lf 112713566560397) (lf 1035927976967716918) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124990128) (lf 134703328296992) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 81605370723245044590002182) (lf 136347495235595) (lf 855765300040679444) (lf 81605370723245044590002182)) (node (lf 169328549208084) (lf 131956831289446) (lf 169328549208084) (lf 169328549208084)) (node (lf 9003002018649834406036) (lf 1116998268758081600) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523604031) (lf 138001863278660) (lf 8523604031) (lf 8523604031))) (node (node (lf 10256777044239291965446) (lf 105562445430848) (lf 8191102050933888303130) (lf 10256777044239291965446)) (node (lf 35738356244535) (lf 918834384642424872) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810589) (lf 8855473100950141190230) (lf 1810589) (lf 1810589)) (node (lf 3195179) (lf 675614715594063880) (lf 3195179) (lf 3195179))) (node (node (lf 2886000675) (lf 10469457948) (lf 93465468256298) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 9150548925446248644652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498665) (lf 1130507969470382092) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342673) (lf 909801896486158344) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122439) (lf 14362435670) (lf 8191264172823892541452) (lf 1122439)) (node (lf 3288719399) (lf 126456722931776) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 981894675969933370) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 137999850012710) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 1116987273641295883) (lf 999880488116797460) (lf 2214731785)) (node (lf 101717107957927) (lf 7527091322972686172188) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 8855464086054305038408) (lf 135804250415255) (lf 135804250415255)) (node (lf 3350935) (lf 1130534361910591562) (lf 3350935) (lf 3350935))) (node (node (lf 85232590831888008332066826) (lf 1117004865827602443) (lf 855785088431357984) (lf 85232590831888008332066826)) (node (lf 12819284126) (lf 1080973869248479272) (lf 12819284126) (lf 12819284126)) (node (lf 14967038111) (lf 1080989263351119972) (lf 14967038111) (lf 14967038111)) (node (lf 3326257) (lf 747672307484590088) (lf 3326257) (lf 3326257))) (node (node (lf 15369412741) (lf 475176) (lf 882806687403638840) (lf 15369412741)) (node (lf 57729796874311) (lf 98964502691892) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500509225) (lf 1130496974890811412) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490139) (lf 8781650052977196253192) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286731) (lf 3228009) (lf 7231799293808627335180) (lf 286731)) (node (lf 31339370061863) (lf 126455380754476) (lf 107757508804676) (lf 31339370061863)) (node (lf 118760746287240) (lf 963870381587251254) (lf 118760746287240) (lf 118760746287240)) (node (lf 69826572574823) (lf 1130507970141470742) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1155211) (lf 864776899690758172) (lf 693635713455046676) (lf 1155211)) (node (lf 91880723694654925561987088) (lf 13691076684) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5704933395) (lf 126450951569466) (lf 5704933395) (lf 5704933395)) (node (lf 8523800663) (lf 1130525564072607792) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 1026920779659116598) (lf 882787995034877974) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 954848891365916700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885015) (lf 9150611993433217990732) (lf 16711885015) (lf 16711885015)) (node (lf 3195157) (lf 630578719320277000) (lf 3195157) (lf 3195157))) (node (node (lf 120956816408724) (lf 125351439925259) (lf 7010591501604692099110) (lf 120956816408724)) (node (lf 14161633475) (lf 1117019159478976552) (lf 14161633475) (lf 14161633475)) (node (lf 195720049893474) (lf 1130500272620437512) (lf 195720049893474) (lf 195720049893474)) (node (lf 3277119) (lf 6789167505832317108232) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335435) (lf 3408249) (lf 882782497342226444) (lf 1335435)) (node (lf 58827831877675) (lf 105565330604086) (lf 118754235842630) (lf 58827831877675)) (node (lf 981896882577490058) (lf 900819989488533558) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16040902862) (lf 137999044624410) (lf 16040902862) (lf 16040902862))) (node (node (lf 7526974222789667537028) (lf 100064886702120) (lf 747678906701889556) (lf 7526974222789667537028)) (node (lf 3959873587) (lf 131955757547606) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 963875881829974080) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437720) (lf 1130534360702631992) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 117110136348821) (lf 9329164346) (lf 84667093221402) (lf 117110136348821)) (node (lf 136902151184565) (lf 900814488306286632) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610245001371) (lf 116556689129556) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244321) (lf 666607516339306504) (lf 3244321) (lf 3244321))) (node (node (lf 12819095707) (lf 9329164394) (lf 909818389160575014) (lf 12819095707)) (node (lf 125907840344261) (lf 7896071249239915102252) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214755541699262988326) (lf 1103463281961631756) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3457353) (lf 7231979435594699227144) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221568645) (lf 12214951990) (lf 7453250294686092181516) (lf 13221568645)) (node (lf 164929764409356) (lf 15301640250) (lf 164929764409356) (lf 164929764409356)) (node (lf 130305886822541) (lf 1080963974583681078) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 138003608223776) (lf 974947) (lf 974947))) (node (node (lf 1695889) (lf 810742494416699403) (lf 7969876226739257507860) (lf 1695889)) (node (lf 12416622741) (lf 16643981418) (lf 12416622741) (lf 12416622741)) (node (lf 1761367) (lf 1116998269160849472) (lf 1761367) (lf 1761367)) (node (lf 1040449) (lf 138002265882694) (lf 1040449) (lf 1040449))) (node (node (lf 118209782210711) (lf 1035937874786959432) (lf 882790194058133530) (lf 118209782210711)) (node (lf 34638576148527) (lf 119852807700520) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 8855473103149164445786) (lf 1826911) (lf 1826911)) (node (lf 3326251) (lf 8191029983444245594120) (lf 3326251) (lf 3326251))) (node (node (lf 1859747) (lf 116558702215196) (lf 7010591507102250238000) (lf 1859747)) (node (lf 56630687899719) (lf 1035922479409578028) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755017) (lf 1130514566540247052) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473749) (lf 74773770584072) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40134926016521) (lf 15436144742) (lf 972854492306014220) (lf 40134926016521)) (node (lf 4228243499) (lf 12885934144) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 109959619084346) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 1130534359494672422) (lf 2056403) (lf 2056403))) (node (node (lf 5436088337) (lf 819754097288069172) (lf 7010456384819777716246) (lf 5436088337)) (node (lf 135802505339063) (lf 981870486714007580) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061571222) (lf 8855473093253559795784) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227913) (lf 138004682096720) (lf 3227913) (lf 3227913))) (node (node (lf 120407194837147) (lf 1080980466318344203) (lf 107757508788256) (lf 120407194837147)) (node (lf 35738356162593) (lf 1117004865827602472) (lf 35738356162593) (lf 35738356162593)) (node (lf 14899970264) (lf 126452293779558) (lf 14899970264) (lf 14899970264)) (node (lf 3473717) (lf 909801896485847048) (lf 3473717) (lf 3473717))) (node (node (lf 125356406489220) (lf 14227767336) (lf 101160439038008) (lf 125356406489220)) (node (lf 57729259986953) (lf 9150485879449511854132) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630363545429098570) (lf 1130507970007253012) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3244383) (lf 666609712812425228) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548899) (lf 3457387) (lf 6125012663782550487052) (lf 548899)) (node (lf 57728185999399) (lf 100067638165556) (lf 107759119499332) (lf 57728185999399)) (node (lf 58829979639883) (lf 100062672142390) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324327) (lf 1130525562327777302) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1155085) (lf 1035913685531148316) (lf 828743699054985236) (lf 1155085)) (node (lf 106114751766673) (lf 117661971955796) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 136347495776314) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 1103486374658949176) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 1116992771199516683) (lf 82470351978518) (lf 14161240211)) (node (lf 66524279136309) (lf 8486484144393913319452) (lf 66524279136309) (lf 66524279136309)) (node (lf 136903762026697) (lf 9150666036628746534988) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227927) (lf 8190984947447971807240) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 1117018061242564708) (lf 828753596270444582) (lf 1302559)) (node (lf 55530505183301) (lf 8456585256) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676963) (lf 1103489669972656136) (lf 15906676963) (lf 15906676963)) (node (lf 3178821) (lf 7453250292487068925960) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597603) (lf 3187075) (lf 76972793528332) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 117659958689846) (lf 111057654382666) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 8043744286519220420662) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913457) (lf 137999044902938) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 253969) (lf 112155286634507) (lf 765693307493105684) (lf 253969)) (node (lf 12282388643) (lf 14630600794) (lf 12282388643) (lf 12282388643)) (node (lf 1531270608053633044) (lf 981890280339488832) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056411) (lf 138001460625470) (lf 2056411) (lf 2056411))) (node (node (lf 954862087519248530) (lf 1026926277485690944) (lf 84669374922778) (lf 954862087519248530)) (node (lf 136352328261814) (lf 1116987273641295912) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224362949183415074970) (lf 8412697199984778100822) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211559) (lf 8191020976244990836744) (lf 3211559) (lf 3211559))) (node (node (lf 14966841503) (lf 131949851967499) (lf 8781559997477323096102) (lf 14966841503)) (node (lf 125907571875973) (lf 864785694911365164) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365720846502) (lf 1130488178260787212) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260747) (lf 855758702970912776) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1220741) (lf 13422911560) (lf 8191183108030599725068) (lf 1220741)) (node (lf 11611234445) (lf 16643981370) (lf 11611234445) (lf 11611234445)) (node (lf 1062970472097464460) (lf 963875879145439290) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 811059) (lf 1130496976098770982) (lf 811059) (lf 811059))) (node (node (lf 1695879) (lf 981879286095626284) (lf 81370840350740) (lf 1695879)) (node (lf 34638441930775) (lf 16644030584) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232641372183) (lf 918844283602698312) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 138003205521478) (lf 3162371) (lf 3162371))) (node (node (lf 963870386419851398) (lf 1117002668079775816) (lf 972862188887408666) (lf 963870386419851398)) (node (lf 96114251527134608856825886) (lf 900825483422728232) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12913148743045081579550) (lf 119855224012890) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3457325) (lf 6125012661583527231496) (lf 3457325) (lf 3457325))) (node (node (lf 12013887651) (lf 126454307012636) (lf 1071953475719970864) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 1116987273641803820) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454227529) (lf 1130525561656688652) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490135) (lf 909801898499457032) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205152083120300038) (lf 1138794) (lf 675621312663830548) (lf 9740205152083120300038)) (node (lf 7449600047) (lf 119860189937736) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 112158642372666) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 138000118366250) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 1026919677798285323) (lf 6789149499130388987926) (lf 11879456905)) (node (lf 105015642841255) (lf 8486367050803601473564) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 1117002666804592712) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 1130534363252768862) (lf 3178765) (lf 3178765))) (node (node (lf 8043492070650799079562) (lf 981902375839809622) (lf 6979977248) (lf 8043492070650799079562)) (node (lf 106115624272048) (lf 117656200593448) (lf 106115624272048) (lf 106115624272048)) (node (lf 1859683) (lf 1117024657037197418) (lf 1859683) (lf 1859683)) (node (lf 3408183) (lf 6272640657369000624136) (lf 3408183) (lf 3408183))) (node (node (lf 56628540153895) (lf 15435874344) (lf 101162049732664) (lf 56628540153895)) (node (lf 48933166948361) (lf 9150539922645040398388) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177957) (lf 134700107169812) (lf 16175177957) (lf 16175177957)) (node (lf 3514795) (lf 6789068428839538032652) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 7231817308207136849932) (lf 1204357)) (node (lf 57727649128457) (lf 119858847760436) (lf 999910174259494982) (lf 57727649128457)) (node (lf 99740291233317385855918090) (lf 7822284278442500816950) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438291535) (lf 137999044313114) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 81000833945388945089052676) (lf 1116978478823964700) (lf 909808493555613716) (lf 81000833945388945089052676)) (node (lf 105564995944592) (lf 14227947604) (lf 105564995944592) (lf 105564995944592)) (node (lf 14430134467) (lf 136347898544186) (lf 14430134467) (lf 14430134467)) (node (lf 16577781943) (lf 138001057890360) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836931262867980292) (lf 116557561364538) (lf 972859989864153110) (lf 10182836931262867980292)) (node (lf 35737953542185) (lf 1035913684658733084) (lf 35737953542185) (lf 35737953542185)) (node (lf 52232909840411) (lf 9150548947436481200212) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 5682263782215928414216) (lf 3162395) (lf 3162395))) (node (node (lf 6375612447) (lf 1080990363735162982) (lf 8781478932684030279718) (lf 6375612447)) (node (lf 97926681079912863791333380) (lf 9150395803058917769260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1130514566271811592) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 6789194527430081380360) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409359877) (lf 105562444922887) (lf 7010510422517748121612) (lf 1409359877)) (node (lf 94569476931722) (lf 12214681654) (lf 118754235842640) (lf 94569476931722)) (node (lf 1495239061920104460) (lf 8855419040162426601526) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129454063665) (lf 138000520839200) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 253959) (lf 125353654517800) (lf 828743700665794580) (lf 253959)) (node (lf 169328549208114) (lf 131956697071716) (lf 169328549208114) (lf 169328549208114)) (node (lf 117112149942421) (lf 8855473088855513284672) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 1130534361105285182) (lf 2007261) (lf 2007261))) (node (node (lf 1237015) (lf 105562445267008) (lf 7231871359099246788634) (lf 1237015)) (node (lf 1414164371814629402) (lf 1116991671687872552) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853197) (lf 9150566962934502342742) (lf 14832853197) (lf 14832853197)) (node (lf 3326247) (lf 6124994647185017716744) (lf 3326247) (lf 3326247))) (node (node (lf 10625612834976808796176) (lf 136348771008632) (lf 999890383721447462) (lf 10625612834976808796176)) (node (lf 8412670172896167502018) (lf 8486421102795223040044) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846502) (lf 1130494775330652172) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178833) (lf 882780299124572168) (lf 3178833) (lf 3178833)))) (node (node (node (lf 73735) (lf 14227767307) (lf 882782499758440460) (lf 73735)) (node (lf 130304007577741) (lf 116561118134336) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 105560230330426) (lf 5436465227) (lf 5436465227)) (node (lf 2056437) (lf 1130507971215212582) (lf 2056437) (lf 2056437))) (node (node (lf 1140957193) (lf 94565113888779) (lf 999880487445594132) (lf 1140957193)) (node (lf 65425170161703) (lf 9150359765465805717532) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610110882003) (lf 9150566955237920948296) (lf 122610110882003) (lf 122610110882003)) (node (lf 3252619) (lf 138004682096710) (lf 3252619) (lf 3252619))) (node (node (lf 32437539397651) (lf 1026932871938015243) (lf 882796790993436704) (lf 32437539397651)) (node (lf 105565935550622) (lf 1116998268757737512) (lf 105565935550622) (lf 105565935550622)) (node (lf 14967070935) (lf 8855473108646722584676) (lf 14967070935) (lf 14967070935)) (node (lf 3211569) (lf 7453178234893030866952) (lf 3211569) (lf 3211569))) (node (node (lf 15369412771) (lf 10470015004) (lf 855785088968278072) (lf 15369412771)) (node (lf 48933166964805) (lf 7084369478396991160372) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731139051561) (lf 1130485979774369812) (lf 57731139051561) (lf 57731139051561)) (node (lf 3359067) (lf 1071931485487497224) (lf 3359067) (lf 3359067)))) (node (node (node (lf 109960357789828) (lf 16644137080) (lf 6272586620770541846548) (lf 109960357789828)) (node (lf 35737416605737) (lf 131954818023496) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396576851988690042896) (lf 117656200593466) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007253) (lf 138000118644778) (lf 2007253) (lf 2007253))) (node (node (lf 1812111379) (lf 1116991671687872523) (lf 765694407004733462) (lf 1812111379)) (node (lf 135802505322663) (lf 9150485866255372320796) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426865737) (lf 1117002667207360584) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 5534653800828964536328) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 1035947770123173978) (lf 6789167522324991524902) (lf 1286173)) (node (lf 12953518256) (lf 1117012562409111592) (lf 12953518256) (lf 12953518256)) (node (lf 15504023779) (lf 1103458883646619656) (lf 15504023779) (lf 15504023779)) (node (lf 3277113) (lf 7231871349203642138632) (lf 3277113) (lf 3277113))) (node (node (lf 88859811120682653817520134) (lf 1032232) (lf 1071957873766760504) (lf 88859811120682653817520134)) (node (lf 57729796874249) (lf 981883683269722164) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676909) (lf 1130534358286712852) (lf 15906676909) (lf 15906676909)) (node (lf 3457381) (lf 7453151215494289850380) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 8781316788803793485836) (lf 548869)) (node (lf 126455045701766) (lf 117659287601196) (lf 104460584615998) (lf 126455045701766)) (node (lf 14497161412) (lf 900819985864540214) (lf 14497161412) (lf 14497161412)) (node (lf 69826572574827) (lf 1130500273559961622) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 221195) (lf 774704907143184412) (lf 7453178241490100633620) (lf 221195)) (node (lf 35737416572945) (lf 119860458373196) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728595) (lf 119855223881786) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 1130514568956166192) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 864791193073483830) (lf 855766397270605846) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 7896161312436369653788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441764553) (lf 9150566957436944203852) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260687) (lf 6493884492663606050824) (lf 3260687) (lf 3260687))) (node (node (lf 1279038238836817932) (lf 1117012562409111563) (lf 6789194543922755797030) (lf 1279038238836817932)) (node (lf 13624713411) (lf 125352782102568) (lf 13624713411) (lf 13624713411)) (node (lf 1035953273856082082) (lf 137997836353544) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3506491) (lf 747672311913824264) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335431) (lf 3506547) (lf 765688905285763084) (lf 1335431)) (node (lf 1400875) (lf 136351522422836) (lf 6979977286) (lf 1400875)) (node (lf 8043708269824413548682) (lf 864791191127326774) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16108085478) (lf 1130507970409906202) (lf 16108085478) (lf 16108085478))) (node (node (lf 112711552835717) (lf 94567328481320) (lf 6272640663966070390804) (lf 112711552835717)) (node (lf 3691421747) (lf 125358687682646) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 9150539929242110165056) (lf 1744981) (lf 1744981)) (node (lf 8121032761) (lf 1130525564609478712) (lf 8121032761) (lf 8121032761))) (node (node (lf 117110136283283) (lf 9329000506) (lf 828746997589868570) (lf 117110136283283)) (node (lf 106115288719541) (lf 1116978477951549468) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610379350219) (lf 8855473099850629562452) (lf 122610379350219) (lf 122610379350219)) (node (lf 3490077) (lf 6789068426640514777096) (lf 3490077) (lf 3490077))) (node (node (lf 6375596055) (lf 136347495776267) (lf 882796791127900198) (lf 6375596055)) (node (lf 125907840311491) (lf 1116987273641410604) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 134699302060040) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 828737103596027912) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9463472261) (lf 327691) (lf 8191102043237306908684) (lf 9463472261)) (node (lf 26941055131661) (lf 13422362682) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849485) (lf 8855473083357955145782) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507124990128) (lf 16844898336) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1187979) (lf 136348770959400) (lf 882786895523250196) (lf 1187979)) (node (lf 12416622771) (lf 136354877866086) (lf 12416622771) (lf 12416622771)) (node (lf 9002984002601856041108) (lf 105561572851776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826438225983) (lf 1130522266879852612) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517546408279781031942) (lf 918844284475113544) (lf 7010591495007622332442) (lf 84023517546408279781031942)) (node (lf 35738356244527) (lf 100064014286888) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832804045) (lf 1035945570495938646) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 7453160220494521352200) (lf 3244331) (lf 3244331))) (node (node (lf 1368227) (lf 105563585773596) (lf 93465468338218) (lf 1368227)) (node (lf 8412670172896167501956) (lf 8486484153190006341676) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66528037642343) (lf 1103489670241091596) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375445) (lf 74772159971336) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1237127) (lf 14630469643) (lf 909804097522712588) (lf 1237127)) (node (lf 4228259887) (lf 12885770304) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 1035937872303685690) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 1130525563401519142) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 1116987274916986924) (lf 1071938082557460500) (lf 3288473609)) (node (lf 101717107957911) (lf 8486322014807327686684) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631447) (lf 9150611991234194735176) (lf 122609976631447) (lf 122609976631447)) (node (lf 3547567) (lf 138003608223824) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897477251082) (lf 1117004867103031372) (lf 101162049536032) (lf 85232590957989897477251082)) (node (lf 1581121) (lf 1117002666804314152) (lf 1581121) (lf 1581121)) (node (lf 1004422578034032798) (lf 1117018060370149476) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3375413) (lf 792708304429383688) (lf 3375413) (lf 3375413))) (node (node (lf 98967590551684) (lf 12885426216) (lf 882806689014251576) (lf 98967590551684)) (node (lf 44535120453641) (lf 8486367063997741006900) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751488355205487591464) (lf 1130500273425743892) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3539291) (lf 1071931485487693832) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548875) (lf 3342697) (lf 7453160222693544607756) (lf 548875)) (node (lf 26940786663433) (lf 131952938975276) (lf 972885277557702724) (lf 26940786663433)) (node (lf 14497161352) (lf 981884780365168694) (lf 14497161352) (lf 14497161352)) (node (lf 62129856897103) (lf 137998776188950) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1269899) (lf 900805696709787676) (lf 8781343814799604269076) (lf 1269899)) (node (lf 91882494582086001678942224) (lf 131955086458956) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107619411) (lf 1080990361923141690) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 134701986414640) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 1026920779927552054) (lf 7453367393773962166294) (lf 12013723795)) (node (lf 1515577) (lf 8043744272225569259548) (lf 1515577) (lf 1515577)) (node (lf 136903762043081) (lf 8855473095452583051340) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227925) (lf 7453115184498247565320) (lf 3227925) (lf 3227925))) (node (node (lf 120956816408716) (lf 1080989262411497483) (lf 7231952430489609371686) (lf 120956816408716)) (node (lf 15235375299) (lf 126452293746728) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339076) (lf 1103483072902791176) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3309887) (lf 7010528434717234380808) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597579) (lf 3449251) (lf 76970511826956) (lf 1597579)) (node (lf 58827831894059) (lf 109963377180726) (lf 122052770775110) (lf 58827831894059)) (node (lf 981897982089117834) (lf 8855355989767643299894) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974385) (lf 1130514567479771162) (lf 1974385) (lf 1974385))) (node (node (lf 7527046280383705464964) (lf 9328607272) (lf 7453232284685629177876) (lf 7527046280383705464964)) (node (lf 12282405043) (lf 136353804124246) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522516036) (lf 8412697187890150195264) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905708437688) (lf 1130511271360757822) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 117110136283269) (lf 900825487650652224) (lf 909811792090497050) (lf 117110136283269)) (node (lf 105565532897460) (lf 963864884028997672) (lf 105565532897460) (lf 105565532897460)) (node (lf 9224371956933029675210) (lf 9150666041026793046100) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277089) (lf 7453151213295266594824) (lf 3277089) (lf 3277089))) (node (node (lf 14966579355) (lf 1117024657037197323) (lf 91264834388006) (lf 14966579355)) (node (lf 112713432342661) (lf 8043645201829859950636) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143526567) (lf 1130484879725854732) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162443) (lf 855758700689211400) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000375941) (lf 1138746) (lf 765688909446594572) (lf 10000375941)) (node (lf 164929965760524) (lf 15435874362) (lf 164929965760524) (lf 164929965760524)) (node (lf 1062970472097464516) (lf 1116992771602710582) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974931) (lf 16442523680) (lf 974931) (lf 974931))) (node (node (lf 1302667) (lf 94567328596012) (lf 909808493555925012) (lf 1302667)) (node (lf 1098979476296319124) (lf 1032298) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232775721031) (lf 8486421118188385828936) (lf 52232775721031) (lf 52232775721031)) (node (lf 991345) (lf 16442327110) (lf 991345) (lf 991345))) (node (node (lf 819742003734659206) (lf 1080973869248479243) (lf 84667764621338) (lf 819742003734659206)) (node (lf 69823216705591) (lf 126450682773544) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 1035947769519194202) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375405) (lf 675614717875765256) (lf 3375405) (lf 3375405))) (node (node (lf 11476983971) (lf 117658213859356) (lf 828759095439196208) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 8855473077860397006892) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500754985) (lf 134699570298892) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490133) (lf 1071931485487415304) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9740061023700435124228) (lf 15435874315) (lf 999876090070286348) (lf 9740061023700435124228)) (node (lf 7449468971) (lf 112163608428616) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 1035940071326974010) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 1130500274902138922) (lf 2056371) (lf 2056371))) (node (node (lf 5436219409) (lf 98965375107124) (lf 8191048005539336503318) (lf 5436219409)) (node (lf 101717107859607) (lf 85769020981276) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108004270019068054) (lf 9150620998433449492552) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3260681) (lf 134704670769240) (lf 3260681) (lf 3260681))) (node (node (lf 120407060603027) (lf 1117009263874179083) (lf 5369282592) (lf 120407060603027)) (node (lf 35737953509409) (lf 112158642372648) (lf 35737953509409) (lf 35737953509409)) (node (lf 1818844) (lf 9150666050922397696102) (lf 1818844) (lf 1818844)) (node (lf 3506485) (lf 74772159660040) (lf 3506485) (lf 3506485))) (node (node (lf 1026919682631024772) (lf 14362001448) (lf 101162049650744) (lf 1026919682631024772)) (node (lf 48933703852101) (lf 7896125296833490157620) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630363545429098538) (lf 1103489670777962516) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3277151) (lf 6124985642184786214924) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506539) (lf 6272586616372495335436) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 105565196386356) (lf 972885278631592004) (lf 57727112241161)) (node (lf 58829979607107) (lf 1116992771199549494) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076833871) (lf 134700241584150) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 24740957888517) (lf 85769020735495) (lf 855765297221861396) (lf 24740957888517)) (node (lf 132504104607917) (lf 119860995244116) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916739) (lf 8456585274) (lf 14295916739) (lf 14295916739)) (node (lf 16712130775) (lf 1130507972423172152) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 105562444922938) (lf 909809593470238742) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 981870487788011548) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711885001) (lf 1080976069211586636) (lf 16711885001) (lf 16711885001)) (node (lf 3277079) (lf 630578721601978376) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 125352782102539) (lf 7969822193439333613606) (lf 2214846491)) (node (lf 55531042054213) (lf 1117024657037197352) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789637) (lf 1130511267736879112) (lf 15369789637) (lf 15369789637)) (node (lf 3195205) (lf 8191120055436793167880) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 6272640659568023879692) (lf 7158066364012550996100)) (node (lf 90068884532267570048622602) (lf 119858981978166) (lf 972888577166475338) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 963870384271835190) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211025) (lf 1130534358689366042) (lf 7584211025) (lf 7584211025))) (node (node (lf 385041) (lf 117657073008680) (lf 792714905257377812) (lf 385041)) (node (lf 12282388627) (lf 136354072559706) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522401300) (lf 8486529200181396406336) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056429) (lf 1130525565012131902) (lf 2056429) (lf 2056429))) (node (node (lf 954862087049461892) (lf 1035933476472012864) (lf 6272640667264605274138) (lf 954862087049461892)) (node (lf 136352328261812) (lf 94566456066088) (lf 136352328261812) (lf 136352328261812)) (node (lf 9224371956382669815962) (lf 8486484176279750525014) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227943) (lf 666607518621007880) (lf 3227943) (lf 3227943))) (node (node (lf 999903581552459926) (lf 131950724497520) (lf 91266445082662) (lf 999903581552459926)) (node (lf 125908377247941) (lf 8486403088396713525292) (lf 125908377247941) (lf 125908377247941)) (node (lf 130857387704486) (lf 134699569905676) (lf 130857387704486) (lf 130857387704486)) (node (lf 3375437) (lf 8781505937789120135176) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221666949) (lf 13691314252) (lf 828739304229896204) (lf 13221666949)) (node (lf 15906218155) (lf 1032250) (lf 15906218155) (lf 15906218155)) (node (lf 8707854107422429315212) (lf 981890277923356730) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 679987) (lf 1130500274633703462) (lf 679987) (lf 679987))) (node (node (lf 1695903) (lf 1026915279751708683) (lf 909808493958610964) (lf 1695903)) (node (lf 31339772698647) (lf 774704900767809564) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 954873080621727816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 138003608223814) (lf 3187075) (lf 3187075))) (node (node (lf 7896026205551422750854) (lf 109960223506504) (lf 765703198936973344) (lf 7896026205551422750854)) (node (lf 96114251527134608588390430) (lf 981890277923356712) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12913288357382577569822) (lf 9150666044325327929434) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3506477) (lf 6272586614173472079880) (lf 3506477) (lf 3506477))) (node (node (lf 15235113123) (lf 10469851164) (lf 96764003221552) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 9150666019036560490540) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227497) (lf 134699570495500) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178841) (lf 972852292208951304) (lf 3178841) (lf 3178841)))) (node (node (node (lf 79174032212100) (lf 16107233392) (lf 675621313334919188) (lf 79174032212100)) (node (lf 1450033) (lf 125357748158536) (lf 1450033) (lf 1450033)) (node (lf 130856783569098) (lf 1117009263874179130) (lf 130856783569098) (lf 130856783569098)) (node (lf 9224480056518695862450) (lf 1130514568553513002) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 96766755176584) (lf 98963160465419) (lf 7010510428015306260502) (lf 96766755176584)) (node (lf 105015642841239) (lf 864776897476165660) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106603593) (lf 109959619362888) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195149) (lf 134706147213416) (lf 3195149) (lf 3195149))) (node (node (lf 981871590655615114) (lf 1035945568885194763) (lf 118754235842592) (lf 981871590655615114)) (node (lf 12953567416) (lf 1035947767908483112) (lf 12953567416) (lf 12953567416)) (node (lf 6913040483) (lf 131949851967594) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 6494001586253917896712) (lf 3522871) (lf 3522871))) (node (node (lf 56628003266595) (lf 868392) (lf 972878681561825336) (lf 56628003266595)) (node (lf 57729259970569) (lf 954862085505450036) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177933) (lf 137998642053140) (lf 16175177933) (lf 16175177933)) (node (lf 3375461) (lf 7010429357724455305228) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 693631313126834188) (lf 1335429)) (node (lf 57728185999369) (lf 125356405981236) (lf 111057654333510) (lf 57728185999369)) (node (lf 99740291233317385788735498) (lf 7896071254737473241142) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438291503) (lf 1130494776270176282) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 81000834017446539126980612) (lf 85771236130844) (lf 972858889278324756) (lf 81000834017446539126980612)) (node (lf 131954281685164) (lf 131955623329876) (lf 131954281685164) (lf 131954281685164)) (node (lf 14430134419) (lf 9150485886046581620800) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 1130514569493037112) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981046450943836164) (lf 119856096297018) (lf 999881587628425238) (lf 10182981046450943836164)) (node (lf 66524816023605) (lf 1080949679992946716) (lf 66524816023605) (lf 66524816023605)) (node (lf 1558297154224275530) (lf 963886876946251860) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195163) (lf 666607513789169672) (lf 3195163) (lf 3195163))) (node (node (lf 2080595991) (lf 1117019160754192486) (lf 855775193363628070) (lf 2080595991)) (node (lf 112713432342723) (lf 810742499382820908) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029942616135) (lf 134699301863432) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162439) (lf 792708308187611144) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 10470088732) (lf 7231871351402665394188) (lf 4630585349)) (node (lf 11544125578) (lf 131953610063926) (lf 122052770775120) (lf 11544125578)) (node (lf 1495237412451287052) (lf 981884782781349942) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7583965233) (lf 134702522892320) (lf 7583965233) (lf 7583965233))) (node (node (lf 385055) (lf 126450682626059) (lf 7969822183543728963604) (lf 385055)) (node (lf 1387139475112869908) (lf 136354743648356) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 121510599237829) (lf 9150620994035402981440) (lf 121510599237829) (lf 121510599237829)) (node (lf 1941725) (lf 134703328313412) (lf 1941725) (lf 1941725))) (node (node (lf 10256632915856606773254) (lf 1116998269764829248) (lf 747682205236772890) (lf 10256632915856606773254)) (node (lf 1414164371814563866) (lf 98964502642728) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853149) (lf 981902374967394390) (lf 14832853149) (lf 14832853149)) (node (lf 3408169) (lf 6272568599774962565128) (lf 3408169) (lf 3408169))) (node (node (lf 1297071879269629968) (lf 10469310492) (lf 1071947978162110502) (lf 1297071879269629968)) (node (lf 7822338331541218279556) (lf 8855355984270085161004) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243941) (lf 1130496974353940492) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211601) (lf 7969876220142187741192) (lf 3211601) (lf 3211601)))) (node (node (node (lf 188423) (lf 14228217940) (lf 972854491232124940) (lf 188423)) (node (lf 15906218125) (lf 117660629778496) (lf 15906218125) (lf 15906218125)) (node (lf 5436465223) (lf 1080969471201902650) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 1130511269750145062) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 94567328989228) (lf 81370840432660) (lf 2214731789)) (node (lf 93696104730989123407855654) (lf 774704906270769180) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 981894678385999944) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260675) (lf 138002265931850) (lf 3260675) (lf 3260675))) (node (node (lf 50031738724379) (lf 112157300195339) (lf 91264834125856) (lf 50031738724379)) (node (lf 12886466742) (lf 105561572507688) (lf 12886466742) (lf 12886466742)) (node (lf 14967070927) (lf 9150621013826612281444) (lf 14967070927) (lf 14967070927)) (node (lf 3244337) (lf 693629114774667272) (lf 3244337) (lf 3244337))) (node (node (lf 12148121733) (lf 11543085096) (lf 8191210153817619808312) (lf 12148121733)) (node (lf 57729259987013) (lf 7527091336166825705524) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 1130488178797658132) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391835) (lf 8191327221019652587528) (lf 3391835) (lf 3391835)))) (node (node (node (lf 109960827576454) (lf 1106046) (lf 6789095454835348815892) (lf 109960827576454)) (node (lf 26941055115281) (lf 136352864600136) (lf 26941055115281) (lf 26941055115281)) (node (lf 101553901283135817486237712) (lf 1035947767908483130) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007221) (lf 1130534359763107882) (lf 2007221) (lf 2007221))) (node (node (lf 3422724115) (lf 1116991672963498036) (lf 792716002487304214) (lf 3422724115)) (node (lf 135802505322647) (lf 900805695837372444) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691900403601495457864) (lf 9150539935839179931724) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3326221) (lf 5682227753418909384712) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236565) (lf 1035947770391609434) (lf 7010528451209908797478) (lf 18143888236565)) (node (lf 1597507) (lf 119855223881768) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 1130480481410842632) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 747672309632122888) (lf 3359035) (lf 3359035))) (node (node (lf 88859811120685952419553286) (lf 100067101294636) (lf 882809985267433534) (lf 88859811120685952419553286)) (node (lf 57730333745161) (lf 1116991671688314932) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906480301) (lf 1130488178931875862) (lf 15906480301) (lf 15906480301)) (node (lf 3506533) (lf 666609716033650700) (lf 3506533) (lf 3506533)))))))
set_option maxRecDepth 524288 in
private def p39461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c9e130932581224c8a969c4790d6e031c0658361052a4b4c13093238392090a969c47901960d8414a8e9306ce4af406680c7048a1ad405280f108563bb4729837d1b563b9496f82e900ba022c7368265041e4b4a990c63d1df14c7e41a879ea63b031438086d70f7a11f2989c165018a4b4638f8777906e1c0a23cc777047a39fc72992df08f2032c0da81b1035a3bd470d8e3725964b3c968810300be022498280c504524c460b192bfa6061c7223cce5308f24afc98888e2a5c34b8438452bf847a39fc23c8365257e0bec736826b038a01841688e5325be3ab498980db06c20d9c1be81b901ea1ca46d586d704261ccc0fc5313847a39fc3bb931b08f20d9495f82fb1cda09ac0308e5325be4be4044931326314c6e35c808d011e063c44c822d11154c661b080d906ce116c98bc1b9018a4c5696a8728a6274b4472952bf88f20d941688e5325be386c02f836106ce0df495f813f0e261b5c394931125a206e2988c17d261e38dc967818101e6376a987c6b5261b023c0bb52cfa59e06040468ddaa5f319bc331806700d20c249644479847a39fc97c8023004a019406480d3256e36ac1b08e3706e6394c96784791d254be697c8e9306e64c2e1b0930981960a7297cc23d1cfe1ddc1238ddb00a2023413186b51ca64b7c9808dab08f205f405580cb257a05dc16882eb05d238dc70d8e6d0206071497c447980ba03ac96f8263011211e40da8ef525964c1e06293058e024c0e36b8729037511e6131808906ca0d84174836708f239b2980c05125ff03c403b4761835a4ada370c105029d11e610780eb25be01840dc87290e5a1cbc36b86dd0dc21c043768761018a01d414984791dd94bf603081f90e661b5c37480e725be4be4001806ea5f701dc6d552f980c2083c09f81f925ef1c5c97ac81b0e714bce09f806f25e31c4c41a86e8a5d706e408e88db8e561c3641b870c8eef2b5c975877711b64bbe193836491b7236c0f452ed85d20d923bbc8db03d23ab43bb88db0cde1974167805503d6071c736820d042636ac9478e92a5d72b5c1b052e79076208a95fc0f902064afa93bc09324ed4b860fc92db8dc61cea56bc6b9114706d42b747778d6a19b43318b371662228c3bb81b51dea153c2798b2e8eef2cdc3bb86cd1655228602380768eef1ddc4518e1b114e228497088db0d6a0d9c1b282d115ae05ec594c01d006207aa56bce5302fa38dc081813f0e261b5c776872901da06e23bbc8a716521ad45988ad702ee1dda599d2d31dd9228e5998b29114e08fc73f822f0462228445188a50d6a2cc497086b9036207c471b815f15ae394c0c7818d020a4b6c973837d25d30bac0a752e7836203cc1b280d905a20bec22d8e6d1dda07e407692e58e7603143718708a5b706c41b041f18d6a4b6a0f4c1e9003e07c2971c405178d4b8672992df832a1ad40cb81991c6e386c96ec08f25b502f605f80bd257707140fc48db91b64b2495d52db821a05ea96cc28d25af03143ad92d5906a1c02969c0ef051a1d6c36b8701018a117c76e52d181da3bb2967c17d02fe06046fe8ddb259b013c05552cb88d63b72964c0d306c94b1e3648b36a577236c95e835f258a36ac4ef92bb1d5a0dcc749820f179239b2962c04b00ed4af60658364a577084c7368bd580d22f260e38204978f019403e48db8d6e19ac32e925b11b636ac032804b00fa10142cd48db91b6198c32e8ef90d5e0ba4736821713bd2efe0348bbd838e081a5dcc0f511c70df41b048db8d6e19ac32e859b17aa4af446d864311c5236e77c865d0d6e19ac2cd86630b8e16cc46d48e38d6a2ee44718bd317920eb41d192bb177d236e35a8bb711b62f345e383ad07464aec5de52bd9df217944ef4bd58cd6197435b859b00b22f545dd8ef90d6e3bb432183fd17ae36ac31e925f1d252f5647386b517962f541d683a325794b0e01092c1806a079a95fd2b71c6d4af65e092bb885a104c77252b98d7219b432e83b109854ade35a92b5811e05ea3bbc15f1c6d1b9e31680d706c10eae33e83ab0a8e130a0e9c6e70eed07460e881d30ced4ace33c85150d594ac6416876990721da2957c67f055e0b3a956c6990cf20cac35852aba4f600da3b9c83b0ee54aa624584b0904b209432c47cb905e1f2a953c6790d5d1e1e3f287f50f0d4a963e387dd90761f72951c6bf0c854a8633c86ac89af135c3e387d390761f4a3b5c82f0ed54a7e1bc929d8536036294dc48f0a414a6601880330b0d4a5e332865f0a261ab294ac4f7252712242575291803a00cc1df423d8122072411e528f80ca03d403b528d820a04c2945d28b1fae0f947e4528ba5063f6c1f48fc6a51304c401881eca50f0a3c942c733106a1d6a941c3f907c63f32940c7a524ff206c38b527d81a2035401b527b8396073433b52798126369493bc471085d49d61668130a4e7190c938c47501b149be08584a4a4db150c22a526b88ba1202934c06500ed1fa641a87e8a4cf041409952658a861162359c5170d65498e2ff86c0a4c319e4359525f80ca03d403d525d8f3e13c641a87bc89d713c433384eaa4b71ae42b952599b3a14746d25257893a127c92ac1e503ba00da929c54b0d8108ee0e7823a8ff320e43fc52518a861b02927c4130a49493608a8174a49719c433382050b71492624b8499006d182e304860b0189491e0fa83170441) (ReplayFast.packedGroup 6 0x1b5a36ed33d0c3b01843838739018a187410046d78dae012c9a686630cd64d6436b828d26ce4d5c962806101d609a404580c50b7a1c1436e873700ca1adc03b92bd01e20b449948647047a4f141088d69275a2f3473e52c58dae01949b3934d051a1ae435b86b50cd6198c2de8647258a4f34049842f085600841c392ff08b14f3676f93a10c762e2c1088ee2a58b019406692c4a6af118c423c46d1da11b5e9ac828d26ce1b5c9ab828d26ce4d6436b80eb108e362c0448b4f279708446d44847812208fc12a93288daf083c42386d713fa18644fb46d7841e03ac0308269018a1c0438286d70dba1ba439b806f13fa27dc002861503f52d3e0308269018a1c1436e87370e021b5c3ad81c526e24aec23c859d05a22d3c1af8b9506ce18341495359a6ce01841468269269a19ac33193592662361c10785bd1c8e11b42d388bf17122e3c9e486071c762d3c96b53c9812208fc1218245038611e29e3c1c50b4e08029e2c061257607fc2d38e74a7874d0495d53c190561cda9dfc13f1c094d66032806104d2012c03b80cb01e20d849948db91c960d9c11e808526b2091c71d53bd90561bb29d1c061041e4e8a9b3d367277706c49d5c2eb06c94d9e9a693672766380c9d581991c714d9e04180870112387c72a81ad26cd4ece06d80e71b1201949d953aba69a380c02f828d276e09a406287010e0a1b5c36e87290e2a38e49d5805f027e0b441af8367037d4ee62f58e62a76f11b473053b580be03149a18146a767039c0708d89114236f29d5c0f902064eaa9d8c6b5099a13542b38e66a75f03bc062477f90761dfa9d6c63b0c6a3baa6b4c5a10b4e3b6a5e6cd6917994eae3b08e1ea753035c1b253a7998a1b2466353a58332067c70e53a3807a01ba9d0ce630b4e3b329cfc8370ded4b5e96b828ea73b0b4495d539b9c3e169c71653998b1a4b9e32c92e70fed4e5e02880aa8e6b022403081c526e208d439a936d906e1d129a0d3410e6d35a69b68d68a72b181c6a74bcf9cc636749b880e7250d2f365e68bd10c0e2f3a9c9c1970302031404e93918e0220d437a538f811a011c055538d9922181c646538b80ce01e49c4c6b9008e01240c8536f88d211b476646e3a7124dc439d93350dc636743d3936ea7131ad470f8e630bd60e146468d4b07a205849c3c7a90dcb0314372870aa66b1ccc39d86d70dc61ba43d39334a70b1c140625383a66209a435a93331c4239d473c8d8b08da18ec6a68c8f02c24e0606287010e0a1b5c36e86e90f464cd699a8072a6ff03141e8870526fb20ac3d1537b84aa08fa9bcc73b0fe21e9a9bbc06100c639829bac08904d21ad49ba84630c7635a46a68c8f045a0a3c3ad86d70e021ccc062937102c2387a9bac6b51cca3b449b8846d0e761b8c3d383d107aa0e142668edf08e2159a9b9c1c304854dc60e281faa6df0e141e8536d845a323a9b5c66f0cc60c241be835ea6d30e1426a83d6a6cf4adc5ecc03104852f4e2368e8483e3023c0f84bcf979e2f4c30a8bd8a6cb1c5409f536381f2040c3b08e20a6c3040c99f535f80be039c10c80c50e021c1436b86dd0dd21c549aec06f26b7000c09f535981de118c99d47638ec603129abc4631b414d560248076a6a701a41748bc8a6a34d0c062533fa67e03129a7c82b0e2932f66658cc30c2a32f29a6c1c700d24d2e9a28206a693391c1b78e9ca68f39341b78ea6a68b19ac33185b2a6871c549a0c82b0e094cfe383933da4fe04fa99dc0c50c761d8e38482910dc61d8a99cd3371c66069c6ff5337833e068c70a5335800e0f42999c08701123882998c0ef01ce3682997c8350e254cae0379303818a4b5696a86e8a5fb13540a3472390361c8a471c0cb11c52d3e1168b530c2a2d3a97dc1cf04854b7e4518360a5a70dcc174835e8db70b441b3930488f3099403080c525b21c141b386dd06be1cdc16881f8851b1b6c9698479048a095412c80511cfe3a4c0448263051a034c0ca81b503623bd470d8e532596017c07580c50e0a1b7439b92df1cda4bec96c92bb06ce0b441af52fb841e4bea96fc28d032a1b6c23c82551cfe022412c8e9304c606d477a92cb0362386c02f8e5301d6031438286dd0e2a06b471b810301a6071c599c20505a204fa146c6db08f20964146836506c20ba41be428d9ca61b6c23c82591d264bf46d582551cfe39b4030930304c6022412292df051a0d7c1b38b32a6071b6c23c82591d260144969932b1cda083c981532b8db611e412c8e9300d2071c10282e91d5a086497e8daaa627067c09f52fd8db601440329312851b1b6c23c82591d26083c12a8e7f038a01840758263048a0b440fc92fd0e66386c36b82eb0eb63ab41b7828ca6274b4c03b5305851a4a140fc5303a4d236aa36dd303019e1b6a981cddb1ca6037c042932b1cfe4c4c36d80d3036a06c40d68ef51c3638dc0c0810300be4b2c96f9305018a09ac736820505a204fc98187128db711e49948e531bb609141b083670db605f40c0930f1c6d1b6e06f92df010a06e439586db0dee026c01c803b251e36aa989d32b1cfe376c72980df25be021496980270062071c3b08e6d1c6e018413581812632376c72980310ec238dc0c0932b1cfe071c736826b00c200d406f92df010a1ad406b81b5036210bc77a8e1b1dca4b2c081851d26254cb641b871ea65711e412893298d6e)) (q (ReplayFast.packedGroup 6 0x9c4139859d1d6618b41464c278d7250e40c7818d00ba01bc1078c271cbf4ffc7434c27809e035c06786b5085610bc054803527fe08fc9e6936b28210d1e35c9439031e05f4072813d032a035c067805d0d6a387c043810327ee1c4c38b8715106a206c41586e90e0e1c840b18165068e398c21584451cc2399472f83e7007e01c21a3c087032a19bc331851d1cce06d41868e5d184e0d1c20a80c4a89f09b41318e80a89b00ec01e8dbd1772378aa25c05d007e0fdc038544984ea39faa23c0c5288b03940748e4aa8870db414954419d660b5474f543f87c20f42a1ec59d040d4dce06792bb03f24dcc702535d819e4aec0fc92f3a6e638ea378c05d0de21fc439d81f90022001497946f180ba1bc438c935ca59711bc965543ba68207faa1cc1af27d550de35a8c3f0692303aa1ad4211cf950ce40d878ca863508471d542f81ca394298ac0c5262a06faa16ce8105b6381aa15c26b038a02243838739018a08042ce86170c5a4b2c77a542982c64fdca13d34f0e411dde00b80c50eee1b623a5c7f10e9550969928e6ea8470bac9f3541da83a38daa10c1c92819507e03381b309c60542a0ec3391cfd1e664158798a83707241305419820a4ba23d4c7910f51505e0468253047d2bfe3648afea7234e44062541580a209540e481e6a8271c0c06252d186720314968816289e3031424184f10e01504673783391d01503e04892faa81b02441288240a8170ba41bc540580ba38e46de80e5037200eca02872ea813071c0f354078672058aa01c05d01ba500aa02c07110361bbaa01c09b00e24fe69de86f8a7ef040c09f53f3867208ca9f2c1ad06c14f6e0448232a77718949a3c6b70c8505de04786b90d6a0a7406580f302ee377e95b81070325197651e93f9268e19723c0c8390f011abe02e80e5033206e409f934f0e591976331865d159e1b243574a51947a27dc9ed8e231bbe361410c820f1c4a387c1748e2706f229426efd3db1c464fcc6ef86b7277638c471b86470c762b2a9edd3f31bbe4f9403293daa7cb27dc6c293e527ee0dcca0253f7a7ca28f4337866327ee4d1c18353f793ee4fdc51e89f705de50129fec7c50f221bfa9f2d3f31bbe27dca018361036206d4719940527ca4ff2a02ce25043e38d2a01ca511c4d50063a587f10df94ffe079825905394ff61668336a7f71b2c6635397811a03cc12c9396a7e74fcc9fccacf0d9a299a372c6e50f894fde70f93f5842e38d2528cacf14a20d2453353f3947a4fcc9a3c32b268d4fce51e811927e627dc32e86631c4a288c19086af8d5e2b329f9c65d0cde0c9c167474190421d0296ac0c525aa01c29f8c01d008e4b260c98178947b29449648a3d069e2b3a9f7c0cb01a64d529f5c6b90add4f9e1b9835ea59328f49f38a6727d60ddc9648365035a06c47128dff05ae2f2470f53eba7de0d949f793eb035a06c40da8e3327ca0cca9f7d3eb27c2389c9f78e8127da4fc419953ed811e1ad40bd93ed02ed4fc609e81af27ca3ada9f6c6b90062007408393ed03cd4fbe13b8378a7db09640c953eb865a4d1e9a38acea7d34d9c72b47df90721f7a9f2c54d0d6a198c3368acf156a153c9f28aaaa7cf1b3456753e58a1a13b29f1c70901894f8671381f11c194f7e70581f11c491f2641c87c8a7bb0aa415f53db81ea4d529ecc42f1d654f4e1218e70984f0d9c61393d3192d4f5e6138c5ca7ab018495d81f926e63882613cc27068a0d3c6634c2798960d246134d778da635da9e9c34b18294f3e35b8646a7671b3c6bb536385520af29a4c08f047d4d1e3648acca4b306b41b24bcb8da235e20f8c1ab03e12ee604786b517712f1604786b5007600f46e28ded1773041c0c48178975b0ab41a7833c966338842f58e2e965f032c5dc4479a4b23612143c28706c211e413b837c96572f2c2a78bc4850f11e411e82770d6a198c3368195035a06c40da933306fa0d7c27982d116564d249a38287166e2cc42a78b2e850f11ac13c8287175a382c71284d5175f040c9da4bad84360dbc7284b2b8d6a2ed45958baf175a153c753821b1de54d6613182651ca94bf602f8e7b1cea4d8c0d392fc88f309dc23c936713be4d649e793b305d24eec6c493d1843a39aa9ddc04926794ece23c936726b24eec962823d26664b241af836506ce035c0da86290c5e2f247018e552766399c02f82630ec611ac73053cf8d7206349e7806905d24af41b28205019e007c0558d6913814f3e35c818d1c72387c6f1817f13814d660d69358a71f03c49c753cb8d724e9623a856ea59b041c3b04de18196033c9664d699ad237846d7817f1b6937860c281811bbd35a66f08e1d030636e223cc4791ad209dc025933d80ca1adc03b80cd250f192c3144479a79635a411e86b926624cf400e876126664a1c23c820f1b0e014402a818f1afe36040c289c0a5d3019c0d892e8a67b08f499e8761266635a499893cb250e4e9423c52879b16083c4ef447984ca01840e2847908b618b4314859d0c5e4a1c9b8533d8cde19b4018933d036206b408b93cd859a079a99ec03126794f2e0ca836506c20bac19392c5256e4eb6018801d03cd4eae72481991c214e9610793ca9ad31b5c0ca8d69258a4d6695b8031003a4cf61b28361064e079a962d3a51bfe065c7004d698dae06549d54bcd832a38ec0cb81991c4207c470246d784ee) (q (ReplayFast.packedGroup 6 0x6d470694391bfe380c70080e50c3a021c138866f0cc60c340ca80d70e761ccc3f888350e121d6c37e942d06f20a4c9eb862f0c1618a470d46fd836600e470080e5287237fc0438e03036a3834138819500ba1cec3f88709018a1cdc415878b0e8e1bf406b866b0cc61c6470281c506720d5411c86190e931c8470d4719a87206cc6ff80871c020394067823f282e0914a158db08c3b021c138819501ae033c35a93730e761cdc3f8882b0e121e2c0628353067238141218035085e384422e8e128073065402e866f0cc604f401c8eaf25ea1c641a1827105b60c3430e875f16d603743a4935d1b721cdca0b882b1c761e2c9884b6b832a0b6c138861d0de12d3e2368e468e931d7c1a183790e911d7ea1c8e1c8c3b50e410b8e35042e083c16d8271032a035c02e80871c7a50bca1881c5067230641a9878b0f1a20ac40d87370c3a0804a288e528e331c6401c8e428e3300e4a1a8e4d25ea3abca1c80d71c3a49d45b5871904ca09ac1398e3d1c76394c11e82970c511c66a1c8e1d010e065406b80cf00ba1c6416b8e4106e638f40738b4f1ca618b4314859d0c5e0a4c3af882b0e6e07ec9b892f2969f38f423793c9169e38ea97ac03928724fd4a1a92f51c3950d60da8e42a5eb3abc01c927500724fd472683671c862dae0818eaf0072017435c86b50d6e0d7c16892f51c92147438c826504d638f471d94171b72392c22a843516d51c6602e819526ba1cec3f8871927ed4bd60ca80d7019e1ad42178e47006a135412181471c761c5c13592f525754fd61b38eaf007250e43a48e1ca7a70d245a04749810e0b6c1388195019601749fb871710361ce43a4935d041e38f4a18829d27a3071419c8245046549d610b8e509d5f00e471c4de18d6a50dc1a2834b190d30f635a8c21196a0d3c62b403995ae00e261dd3f7068f1c4c41a8729037d07f602a927480730d1ca1c81950072378461381fd1c4e3a0408186af02fa06049cb8dc483fb065401c8de1068e0394067805d04e21bc410b8c3b047e30f408193f70d5e1c540be8181105607f43c5837906a60ce46f1d3971b7d30f6a1c8e34987737840ca8039184e04f43378663061a0d1ca1c80d70cd630ec32e8e2303fa0a5c3148e37273616f46248607188d30ee0ca80e504e2035c02e86b5010e040c9fb86af0e2e1c5440d882b03fa1c1c3c58379052e03141a986290672057ca148c3b0c1230f26f0c03928720d1c0ca805d1c3e397408193f71d5e1abc38a8dbd02fa05fc4158de30f16378412a8e5504da4c4619c8352807350e41a380391c3e39747578dbd262205f40bf8de31bc209549cb94391c3e397472a83391cae0de49e88b48a62350e470f80e5032a033c1e4833926463952757d4391c3e021c1a380e5032a033c0c081b907921cbc19c881b1caa1bec11f82450076026a1e4c103010e4c4201cd43901ca065402e86b905b6389c0438103007205f40c6818f286a06e402783790e5a1cbca0b882b103639c437687150e0e1f0c1358141018a3abc03883c91d613abe06580cf007e3abc12c80af054210c4222862f1d6a49ac7594039a8720b6c713808727a6039409e81950196033c02e94531d6a515401c803b007e371475780ab015a4e5c1228445285a3acc107826508ba4b621a3c0e5027a50e40ca80cb019e01741b3834705a20d7c9fa82db1c4e021ca1a945327a63ad4a2a8039007600fc6e28eaf015a4e5c222942d1d66083c132845d260601d2a2ad4391c4e040c04380e501ae033c02e86b500e21ba441a86d5002e0dfc2178eb3070a3ac29e9c0cf038607149e9543585a20d7c16d80e5032a05f40dd872d10561bb4a1a94539d6a0f9c75854358d7250e40c782d106be04f4072805d00ea083c9ff942ca7eb0d9c1a382d106be39741a2834b14ad0d1e1b380e52872065402e834703fa387c04393f70e261c5c41a881b0dea1ba438393f5018a039406580cf00ba50d40378039007636f49cb80ab1cae09549ac5435a872387c043836701ca032c13c8e57272e0a746de8245285700eca1553f581ae19ac33193b71cda1c862dc862c83fb0394a1c8195184e07f471194211c4209ac9fa86f083fb065461380e500ba021c9fb871710361c1c39c81fd0e41309e072820f04ca1bc20fec05d032a4fdc38b881b0e721c4c41a86e901ca035c61394350de201bc1398005285207f4a28c59d0c5950d610b9434a857060404d5429a84239fa613c05d032a4fdc38b881b0e921ce4383808701ca035c06581c504d60314100859d053a18b41228235046650ac30b8339036a3af2390c19501ae50940e2826b018a08045e9859d0c5a3a4a1a3c36728721ae40c783472852021c35c9439031e01740ca942927ee1c4c41a86e90e2e206c39c9451041e1c544158721020605f4613816502c614749ff94251d1a089c0da9410a8a303940ca80d700ba1bc4037826504d609cc002942503fa505c2ce862d1cfd50a60729439032a50a4378826504d6388ca0b8e20a85350e4107936a984f05f40728195184e397e40d872f0375309e35c9439031e05f4072813d032a01743778e5f00de083c9b58c27020650a29b5d3ff1c45397e39c87070d7250e40c780e5032a035c067805d0d6a00fc72f842b088a02a47608ec5047e117c739826b0189397e002936b041e397a9b5c0e5032a035c02e86f103fa) (ReplayFast.packedGroup 6 0x11d49b254a980ba398473a8e850122090c10781c303f5529e35a803908ea159c266805d28720e14a2883d6a7ef11d49b7c66b0cc61c82970c10305b64ed21accef504de11b4043803900ba0314382882b0e2a0d64733836505a20bec491d3f71c290d66137846d010e01740e292e10b4e52ac3054355a94e021c0d083391dea09bc76b846d06aa3a341ac8ee70d6e18ec3238c9b0c2a324a1acd36f1de50d56a548ef51dae11b4137805d018a1c0441a870510561e8c39b892300d21c1c40d878d0e0620dc3a287bd1dce0d54a3d859d040e082c0e182d1047218541ac435584de024c35a837f002a10bc2168239019a10c41aa860708fd248e77a826f1dae11b401c805d0cd6198c73385bd038a169c100892307aa0b4416d84cd02aa3852a55c20f1d1952a676b83e71dcd529e0728e4ca94b167c64654a39cce3bd433586631dae52862de948f8b4e3232970c087007201741b283611c9a0b441b9819725c23a9a311d48f0c76188ca4fc3e7291a1814241548d87ce024c35a948ca93b031438088350f7a0f9c31b8482a91b5234a3d549b8b4e3992a4cc59f1cd5525e01c8e5d06c20d9c0dc8e38a92b0b441b25493870e03cc22c549181d23bb2a47c05d07ce024c35a854f079e523623e837f086210b2a45c6070c1a4e340af8b1a9d7b0a3475e548981ce03a47454355a81e38341aa83670d6e190c15154878076027aa42c59f1dc5520e772866b0cc616f49d08c90a903017495d8213041e3a7c1b98e86a8ff039c232936ea50b083c1499285257551e622e805d070a51e2a3ec62d0b3a1174074808700ba09b406287030e0a20dc415871f0e8a1e8c9b98ed728f70174a3cc3e707a151de0cb8e4ca8eb4aec399933528cf20d42ce875b28ce189aa39c7bd08fd51c6107860aa8df4a741b992f8974b37341308247174951b623080e90e9151ae1e79469899a0542a1ec05d038600540e283d1287a398aa33c62f05254f5e73a8e791c0a11ac1f393d6a8cb098c9af546381e6192a970c1c504264b8406254618122090c01a86b508e610baa1cd3251ced0f2677a84d51c3500e6a229439079200e47165407867205a29c0c00700e14b967298ebd259e0ce41228169002208ca385c70b01894afe19c938080734fac97281b3036a0f24a1c8039281e4ccc0ca8e47257e501aa2fd45f04da3ac2a2fd40f1ce9501e7078e751d62040ca03545d9dba118c76854599c1a5162972c17d07924b94723945b83024e5c6e4478b8c5218bc76d878b1da15166738826f1d79515e26a8140a8ab1b1c2ab5453886210aa9abce3b02fe37921e4c3c926ad51261f38070a87f01740a05435803e081aa15c4d51c214d7632e8b311c6d107e2f5841e9c1b09b4a244e0b85a2081238cc46d08be3bb21e4d2e50072503ca1c819501ae033c35c86b50d6e1c64235846508be3b9c73c8e311dbe06d40d9842b085e392c75a8e13070e0ce422c83c902fa4e5a38cc0d70c5218bc316859d007250e4a079333032a033c02e86b50e32383473e8eeb04da0f9c0628e0b0e0a11fc41584310f4610ac1e883851dc53836706805d019e035c0ca8039281e50e4999862d0b3a1c641f68e0b0c5218bc2418e4a9c1b017406780d7032a00e4a079439266618b42ce871907da382c314862f0906383438c92e5287200e4a0781951dce39e471881b30672384c1e4817d03024e5c6e84e0d80ba033c06b81950072503ca1c93330c5a167438c83ed1c160d0c314862f01a615340db84831cf209b49ae821f1d460bbc5e44e0b8d6a1f043e2882b0f221e8c38583d1018a0dfc1c2826d085e39da451d3331c4238c413684f08e3350e435c87191146389a38cc0d70c5a16740ca87191d763bac0d881b507ce3864a158ef28e331c647058e0d1c8550c6a1883d49c1b0fb49728039032a017496981b11c82380410f810309aa01d497881409c1750d4726471987da035c314862f0c5a167402e87190a9a06d47068eb51c1650de1e894318f3e50be41a93d98f7a120a705c007002a515238cc3ed01ae18b42ce92e5007201747058eb725a63a9c10f80750dd220d43cf83d1070a1c62705c3ed01ae18a4317862d0b3a065402e93d90362382ca15c10327ad4f6606b80cf0d6a3ad424187c110561e8c1e8837f070a4f62705d2e501ae18a43178039287201740db92d31c26382c10f848300ea4fd69de87c0a7af017426a814125020f529c0c5eb0d86325a9b9c26d0672004c00a8169082e08e29b7c21d07da4d729b2ce3d0c514d7602e9380a6af4d3401c471981ae033c02e86b51dc210bc76b837f070e1c6297ac4d527694bce4159364a5cb00e406b92759c7a18a49a64ec9a6de3b742328ee49c1b3adc0d98e0c9d5f1c040624ba586da0ce45d24e3d8d6e192a5b5d44f04ce39c23c5c3fd09051d7e9998e21038a182a3a4c3e709051d1e3a3827304ea39723a3ce6d04e23af238cd43f1d911bf635a8e711cee1b1c28e8d4e807300e49f5460ba5ca07ea01cc0390366380c30582171c31187633586630b7a3232305c0390366380c0da8e0d1c02198c06b866b0c161d2430e94391bfe021c13880e5032a017437e873b0fe21c249ab80c48dfb09c40fc834506962d4a305c0390366380c30e81b51c1a09c406b805d0c1607ec2ce862d1c36169c707461d819e070c0e282431c09182e02e80390366)))) (q (q (ReplayFast.packedGroup 6 0x1741c283cf0f3e1e8c41a882b0e521ef4382848308fa104c37b816102be03145c8c273292d1bde3178c970c1a323a371c23727d619ac33186b708ea3af43718ed10dee3a14323934d0c7639842de820f17132e2c5c8861517311bde01c823727d61b8c758836505a211d475e845b010e017472381970dee503c17d8e7526c2383a37bd3eb0dc608dc7588e47032e00e41b083731d3a0d9416884751d7a116c043805d1cc209cc1099421018a4d049e246e3846e4fac23a8ebd0cd6198c35b86e30dee3a2c323934d1cca16f42d3820f17122e2c3038b8e8def00e411b93eb0dc63ad41b282d108ea3af422d808700ba392c0cb86f7281e0bec73c8e1326c309bc9b046f78dc64fac11b8eb51c96065c01c836106e63a8c23a8ebd08b6021c02e8e6504e6169c10994210c16071473c46e3a7d611d49a693eb08ea1adc3718647046e3af437b826f07ce11c422d808702b2017433586630b7a4dd42f59383018a0584649cc8f192e18346495375807201747438e632742083c9ba53838e0a20ac3d18701106a1ef41f394790b4e395c9a2c63b09051b8e11b93eb08ea3af437b826f08e2116c04381590072017437193451d660d9417d82d1258a4d847085345a70608dc9f584751d7a1bdc35b85eb192e4d14646860d0c86324a9c1c45b010e08dc9f584751d7a1bdc137805d02c25272371c23727d611d475e86f704de0f9c238845b010e056401c805d00d619ac33185bd2706526473193a11d661b8c1b0821306e63a7aa4cd3eb08ea198c33585bd046e3af42f58c8d0b4e52629c1c23727d611d475e86f704de11c422d8087007201740b0815f018a1c04382883510561ca43d18737292e07142d394790402525475946f7a7d611d49a693eb08ea1adc37b864707ce08dc75e81590cd6198c2de932518dd323e9c68c8e98e309a41398e5698df01740358e6f1caa083c2d393828def116c06680d1046e00e402e86f7281e39c41b2836105a20bec1b38e3b179a381408186af027e05f40c093570e2636fc0278835015a1ef42188e7c8def08dc9f584751d7a11c422d80d1010e00e402e866b0cc616f437b8c7118de5304a0b8e5504e652cc5e6938698df1ae435b8095086a11546374c719cee4e84759823f271a0d8414b8c8e98df31c463a861518dd1bde11b93eb08ea3af422d80cd01aa0344043803900ba05840af94bd0dee5304a0b8e711caa09cc98c8e3aa98350846df54bda7d611c4a108e768def00ec21a809d0dee20dc3df8e7ca94317ac60a4237a88a08daa42c06901b11c6676f8eed0bd61c626dcce3b282e36e238cc66b0cc652847324237a7d600e411b84710e325214a578ed1250f1adc23192871db9521638c93eb007208dc23886b708da117c77694af250d3b1e1f583e11d8d1c6635a93eb007208dc2388567099a024c217838706fe10ac218871904da0684043805d018a1c04382883510561ef43d194851d823b44a58c3f308f952be04986b5085e0e1c014842b0d6e03640799264a90b017473e83cf07c23b1211bc237295e3b3411b94af296150f61b68c5c846f1c6411b943d257e3b32a1ec2370e3209b404381a100ba031438088350f7a4fac390878b1db94b860d0808725c150d616d89048e4311d476e42378e3209b404381a100ba0314382882b0f464fac01c86b5046e4afc3908567099a326ca4283d499370f9c76f47218e3209b404381a100ba031438188370e8a08dc95f872100d2180c382882b0f460ce435b8edf07ce50f41198245286a3a1c323863b0d86326aa1ac3e7010e068402e80c50e0220d43de80cd05421d2631784828e4308dc38c826d010e068402e92bf1cc64e840e2860b042e3b8a11bc71904da021c0d0805d018a1c0441a87bd27d61c8411b8ee508ea18a431787491dbd08de034871904da021c0d0805d018a1c1441587a30e0620dc3a2871f0e0220d43de833927d600e435a9373294e0f9ca3c8e7d079e16742188413086a1334a1a8927046e159c12280cd08ea02bc6ed4721a7d619ac33194bd1dca11d439054bd8e3209b404381a100ba0314382882b0f461c0c41b87450e3e1c0441a87bd06724fac9b994a70072017435a83e71cfa0f3c20984cd0472159c0e284751cd9529e01c805d0d6a51742b384cd07ae16743168eeca8bb11d47764e7d87ce11f238cd3eb1cfa529ca5e94610e325172a5ece7508be39e2a53c6b508e2024c217803504861ad42388093085e0e1c1bf842b086239d473994c107c21e7c41a87bd08fa39e273ed3eb1cfa3b24a53827503424fac043805d018a1c043828707106a20ac40d87bd0f461e34a5e940f1cee39d4a5fd40f070a5304a5f8e791cde18ec3a454c18072017435a8567099a0f3c1f38e78a97f503c0348275019a39e41f394790b3a082c24182d10c5e1834151836706ad52f6a539325297152ee048805d018a1c1441587a30b4e51e41218e8b038651c2a5cc275010e068402e80c50e0a20ac3d18e771caa39d4a59c5a728f239e2a53d3eb1cfa3b2473f809125f639b41a187470342021c02e80c50e0220d437494291d26083c76e94a707ce3bb2a53c09100ba01cc01d937b1bb539f623a93f7281e18a473a94b30c5e529c73e879f07da20d43de84831cf152de10794b585b61bc2a59d4af1d9a52c622e8ed0a95f119422f8edea95b099c1388e56a957) (q (ReplayFast.packedGroup 6 0x3aae3808705106a20ac374873700ba3aaa720ce41280a065c72354059c8210749e5828d1cc200e41b0837306ca0b44043805d04e603143808705106a20ac37487371d3a3aae109806f000a07e2720c41d27960a3401c836505a20d841b9805d07ce3aac05f81971c7239042d38213266a07fa755d3cb07ce1074146803906c20d9c7558e3927d611c47318385287609bc72a94171b7a0604a02543b883a38e401c836106e64f2c14680cd01a24be411b808700ba031498c8703030220dc6de87b1282e107c72a4eab807210741b282d106c20dcc043805d04e6169c4c5821704263aaa4c5d43b018925fe0d194768def09ac95d441d883a1bdc75a497d9d7a397435a866b0cc6169c2de897d12fe036237bc41d046e00e437b898b27ee4f66768846d1dd9262e22d93d925963bd4236898aa7b3116c9b746f7a7b21074a5c81a1010e01749fb8747018a1c1441587a31dda1bdc38088350e52391c0dd817d28b552e611b86b50cd6198c068847508e251747688e651dbe16f42d38d4b18fe353c2f583490c0e52e46588d4d28d30a5c11f53d98342021c02e841d27b24dbc3a380c50e0e206c3f78eed1dce068411b9454a7b3107411b86b527b23b9c77686c7190e0ce4a108e78a85f0ce43628c86a7b3068420e808700ba11cc76f8e651da20e1413880c50e0a20ac3d1937307a20fb477553738b463baa20ec41d08b6117c231936f1db9107620e8e5d27d608dc01c86b526e6159c9b784cd1d7a3ac435a866b0cc60f9c73e85a70b7a1e7c6a7942f1a954f4630393d8a6e708dc043847508e23ac475e8eb30b4e0e14a3c94cb1dab1e846e4c8370f6110769f5841d08be118c9fb8edc883b4fac20e93f70e8e1ad401c8567099a4fdc04381a100ba0314382882b0f4639f438188370f621d1438f8701106a1ef47308edd25c2383c2718ed507f611f42188dc91d9a3b06049842a9b9308dc0439373086a107c6e494171ce939f602e83e7298510760d093eb046e021c02e847508e21d1c06287010e0620d441b87bd0f6210747308e631cda0e14a648e7c883b021c0d0805d018a1c0c41b87b10e8a1c0441a86f508e2034411b946907ce1c847668ec1083a10642f5800727a151a604381a100ba031438188370f621d1438f866308ea19ac2de847101aa08dca348ecd1d824dcc20c5469810e068402e80c50e0a20ac3d18703106e1c7c11b80390d6a534c19c816918fe03e400981030b4e0f3ca348e1aa9a750a4a1094b8a99f118476b498b8d6a19ac3318ed71dba16f43638d4f190e35544c5860506723564a678e74a9a301740628701106a1ba403980050c15533e048823f299b0a6406c54cb883e10647388435282e37129e8ce75282e08fc6e48245013d3b0613880cd01a2021c2188433086a3b046e4941700a639d49e880aea6e706840439373284239d2a64c41f086a3954a0b8dbca98f39b4a62c5a31df1530e1e783d506fe0e149b093a11dc950be303942ea98316743a4c7490c4d50e602e87030e0a20dc415871f0f4610941e75357a6ae168c73384d51c054d5e77984d51c3149d606a81510dc706840688087006203e4082824302d2059419c9356884b068411b808700260e140b48339287108dea228237084a3b42309c8830d9221f211bc2370dc64fac35a80390ace109430994bd1d7a118ca0784cd010e49d41b282d105f652745d7ce751c1e09bc5d754bd8072198c35b866d0c523ac41b083650c963b6c1b982fb07fa3a74277821f0a1627a2309c42527d600e437182370c263af493a94b317131adc323866b0cc6398474285bd041e18ec5c454b38d6a159c35c866f0cc60d841b2857306e6138c1845275884a08dc7584ec5818a4d0c0a046138dc64dba212c6e30c2649d42124c6986fe0e149b08ede8c271ad49f580390dc6159c11b808700ba1094a57861318d23af4764949904de52740628edf0bd63b12a4ec159032e4b14721949b85f60d92762c38500d2133402e86b90e061c1441b882b0f621e8c20d83cf07ae10c41ec83e10b3a081c00f80350ae63b1428283bea933503c73c4c6980721ae43148eb50ae63bac1b0850b07da2154a374613884a00e435a93eb0dc652bca078567099a08dc043805d08be0f9c9e28ebd0c263acc73b836504de392416882fb032e2ebc7084613846e017437193eb0d6a00e42b384cd084a0f9c9e28ebd08be021c35c8385079e1e7c3d1883510561ef4382848308fa10d42098613018a058463494978a1615ca309d40f04de184c6df89ad286303cca4253c588be18a4316862f17231674a1844258dc608dc9f5808700ba4dbc75e846d084a2e4437b87a310561c140628e4b832e392a37bc46d0d6a00e42b384cd00ba1bdc1bf838526c24e8464d83d4a6c31ad49a0c093085d2e461398e648def11b435a80390ace133402e949b07ad109611b86e326de3af423686b527d600e42b384cd010e01741f386f7084a2e442d3936104de03140cb8e389723017437193eb0d6a00e42b384cd046e4dbc75e83e70dee109423686630cd616f404383d526821e7c0b0815f106a03143948b90a6c31ad49d085a7012610bc72a803504854d06236938d2861109623686b50e021c1441a882b0f7a1e8c23e83cf07aa10c41bf842527411bde1f382370dc64dbc75e846d0cc619ac2de86b527d600e42b384cd010e) (ReplayFast.packedGroup 6 0x1d24212934c99b708dc043805d0d6a05a46418003002201cc140823298771ad4a088e931902321c5bdc607190510963a4803908ea1094720949b266d109623984750e92503c1f38355046e00e402e86b50cc619b4212836505a20ba417d84f316f630ec1318c8f1a7208bc63d4c3b87ce0d54043805d018a1c1441587a30e2a52e46478c3b1d4e4d7c70a4c3b987650aa647ce8d09aa381a5bdce7b1cee38141c292fd09aa1c6c3d483ce884b11cc1aa808700ba1adc5bd944f08492dee2398749281e0d54043805d0d6e39c47378267084b0314212859d0c96189a3a4c3e706aa08dc0ac86b50cd6198c35b87490c8e16f45bd81a103463af4637863b1cae3a34a1285a708e2352c2f5937498df1ad46ac8d510c2a35325bdc3550e9231c435b8647046e021c01c805d0d6a0314637870510561cdc6478365051a0b449e38e5726ce18ec72d821916f5323e1aa874918e231bc113808700ba0314331866b0b7a1adc32383e7046e336c7518de31cce3974736847106724e0c9d08c8e9d47198c33585bd0d6a395ca088e930b4e31fa66dc22706aa31c411b8cdb1bc6397430d8e6c9bc7021c02e80c50e0620dc38f8701106a1ba411b8159041e534403985a700063af4a0e816899b73a0430d8e9298e31d1c638828c98df0d54068815907ce1d2499186630cd616f435b864718de39fa3a4c3e706aa00e402e84750e9202fc0d18e411cce3a341b08365041e0d9c168892328ea39ea491c0d1048608fc0e1824526091d261aa8923044e1d24634d35904d6395a3a4c92300721d241b282d106c211cc043805d018a1c144158737187652047314c3b810e01745a6c0c50e0a20ac3d18701106a1ef41f394c128f1248e01c874906c20d9c06883e706aa021c991805d1cde3954132820f018a5344a3387008e9311d40688355046e1ad43a48e671d1a3adc10793231cf61e2e19c8b4c8e9303441f3874926461e2a3a4c47307ce0d54043805d289e1d24062478b88e60d5411b8087007201747378e7104ce03143819439106e133426a871f24ea38121aac03906aa0d64768841d86b2116c23294af1dbd0d6622d845f08ba52bc7664355883a00e4a2d835506b23b4230dc6b506721b1c643435586b21074a078237010e00e435a835506ca4b4c16882fb0f162ef414689230206186ca5985672932133413793b4977b00e41b086b50c5251bc7518c3b1dd51e2e1aa841d00720d9417d82d106b2503c11b808700ba4f2c14689230c3652cc2388e791dbe09bc3c5461b8cc619b42a684f30c35248e1aa841d00720d9417d83591c251e2e062841f1b921c0a30dc0870d6a040c26a8d391a7e186c9da435586b21074a078237010e00e402e878b177a516406287030e0a20dc41587b10f463ad449193c506aa52bc9c08c9b070a107ca534923810e017420e940f06b21e2c5de9459018a08dc35a89230672321c3638eec977b01743168e790b3a3ad46348eeb04da0fb49bf478b86b21074a07808700ba1e2c5d79459018a3ad438188370f620d645d7841d281e08dc043943b06aa11c4a2e841f1dbd2ebe23a8ee68f170d6420e940f046e1e2a491c70710361fbc11b945528511e2e35a8eb5285e39e21acc41d0072516c5de841d281e021c01c86b50f160d0c1b282d105f60d64a3b8cdb051a248c2b384cd175d248e043805d1cf6248c137935099b700e435a8ed7297a159a1acc78b083a00e41b282fb177a08dc043805d0d6a198c33683e71bc651dc779828d06b209bc2b380c509de1c04285883519b64f4466f4ef3a5a600e41b086b50c52391ca378ea71de630ee10f88b88f172ef420e808700ba30eca2f80c50e0220d43de878b1d62503c11b80390d6a3b74a578e7506723204a03c5eb1d9930ee5de841d281e08dc043803900ba0f9ca3b8c3b28b2031438188370f624f147388ebd083e52bc75953c58e0a20ac3d18703106e1ec438f841d281e08dc043803900ba1ad41aa8567099a52bc1e793810026501a1aac237010e3bd473d8355083e3b8261dc3e7083a503c7238c3b1d6d391e1f3803900ba1ad42b384cd278930ee11b806b0d6a39eca3e833918763b82632c43512b530ee48f8c65085610bc1cf840a977b107401c8bbd06860d841b2949d06ce0b4417d94bf1875248e02e8922987701747078c3b1c8d52fe5de841d00720d841b38343293a503c11b808700ba4f2c1469477296611c46f1826f018a1c043818835106e1ca43d8841f037e392220fc385083d52e61e78013070a051c7084de3883a00e41b282fb05a20d841b3940f1c76381408186af02fa06046f154b386b239eaa3bc54d27d52ef65de8eb1083a503c9e58bbd046e1ad435b8edd1cea0ce46408c870c0e190c6414bbd883a00e45de945b834252725dec41d281e4f2ca2c8bbca877503c73d847127031c1c40d878d0e0a20ac3d18701106a1ef4a079429297e39da5dec41d00d2021c9c0859d17794e0602e80c50e0a20ac3d18701106a1ba41f3938128f550167588e75285e3b5a720c1a103463ada3a4c701084a20d42ce87bd0e911096382882b0f461c0c41b871f28f251ec2128eb2883b00e420e8e4108b6392c9b78847908e0a32725c45b08be52cca674e419c82107401c86b9296615ba720ce411c96390420e93cb051a00e41b08373010e3a8c732803906ca0b4402e8273018a))) (q (ReplayFast.packedGroup 6 0x381438b945697132ddca0781f908ea2f4c22d80cd01a2511413b8e2104da2e245bd8431086610d42ce8e291b6a189c02980af052e4daa5bbc1f908ea2f4c239845b01a2511401c86b51ba2398c61e8e2f1dc209c40448b769ba307e423a8bd308b6034401c86b51ba207c40bd8031048639f41368e8d84e2395273ec38501160f9ca22805d16f60314382882b0f464d5c1e74dd183f211d45e9845b288a387c1388b7b082f168c71a4359a88a07e401c86b90d6a0d647138eb5011e4c3c0bd8025020e30ec0fc93e11c4e2f1432e805d08b611cc23a8eb31d6e37447584359a88a07e401c86b90d6a105c1ac8de39c62336e047930f02f600940838c3b9cfa03621acd445082e07e401c86b90d6a0d6461d8e2d011e4c3c0bd9485020e39f261dd445082e4dba1acd445082e18a4317835904da02240fc805d0d6a117c1f38e4717a6031461d8701106a1ef4a36847f1c663b84218808f0855105e0fc847517a611cc22d80d501a20d6413680890072017435a80c50e0a20ac38a84171666378c7188baf03e205ec66d8e12966707e401c805d0d6a38b40f8817b1c1e00c407c8b329bc707e401c805d0d6a30ec7178ee103e205ec7088cdb81f2515a20bc359011209b40fc847517a6116c02e80c50e0620dc36c847301a2105c6418e6519b63b7a20bc08903f2197401c805d0d6a38b47308ecd02f6071420b80f9020e005c01e8df0990707e423a8bd308e6116c06880390d6a30ec7178ee11cc62dde0f8817b1c2203e416d92f486b307e401c86b90d6a2ddc641940f1cf238841ac808f261e05ec0838de3290a39f607981929bc707e471081f11c0a1ad4047803902f6041c6f2803d0cba01742398475187a39ec6438dd1882e36e61f384d500e235461e78d4da63e1ba25ecc1f900721ad47138e71011e2f62641d36f16ee07e4068847308ea320c6438c3d17a609c466dc08b08b607e402e80c50e0a20ac3d18c3b1c622ebc9b981f126d2384a643c1f900721ad47168bd91ce9320e0fc80390d6a387c5ec8e54987b07e401c86b51c5e39dc5eccbd902f530ee0fc865d08262e225e9c1a5035238540f88e329713022c1f3805d16f603142ce87010c4e20d4317947296f70174045938728f107e6a2281f896f3397475e86b50cd6198c2de8eb10b4e352a5bbc0dd01ca36e211bd32d0f4107e611b81f88f170174942442586da315a20fcde118790d5635a8ebd1cfe024497d8e6d06f2394c107836d16ad07e60fc841f27b108fe5e98e92846f07e41aa845b26c907e61aa82370f1607e411f828d269a109435a866b0cc62dfc5bc86150b7a2dda491c05d041e248a11fc1f906aa107c01c83650f1608fc1318b7b05a2021c73282fb26ca384c7688baf0206067c97a4b7b8f1608fc131803903f20d94168836106ce107c043805d041e4aec39d87330fe220d4384875b018a0a4c0d1862f175e18a211fc1f90f16107c01c836505a20d841b3805d1cf2024497d823d0486399412281c3041e099498241f9883e3ad40fc823f083e0d5411b83390d6a321c64086b70c8e2dec77649859bc20de461e41f983f2503c20f8e78847f107c11f808700ba1e2c1aa81f9281e2dac0628703106e1d1438f94991d6a107c1aa8237010e1ad419c891f02d2059c00880fd02fa08cc12282471bee37449b28055019a02aa3a4d3b91cd908fe0d081971c8507e60fc878b083e08dc35a8e650e923ad20fcc78b083e399473c8eb504e20244121823f0342070c12281f88f17107c1aa8e8a883f0d5420f845b08be4a1a3a4c20f0f15109610c820f27d2396a20fc41f06aa10943a4934d17120a323a4c749083e2614758940f06aa1adc2128647083e08dc35a8edd1cea18ec19c8c82930b1d241aa86b7084a191c20f8237130907e6043805d018a1c144158737046e083c96c81f905a237825c8c6b50c761b1c6ac49858cd6198c76e85bd1bc51d261aa841f1d09109620f8355010e056401c842506ca0b447428749281e4d9417482fb08ea3a7499c8e0f28ca39d23a4c3551d0a4d9401c836505a2021c02e84751cc23b5c107826503464f2406293c31ce9109620f8355046e1ad4212940f26ca11d4a02442586aa1adc325841f084a18a41aa8237010e017406884751c8239847588271041e03143808705106a20ac3ad87370e921674313862f25ae0a4c1228de1047e0b4495d8e748e93398402e9371295110961aa8e84883f0d5411b86b50cd6198c35b87490c8e107c9a6828d0b7a378c6378e570b4e4e546a5441f86aa1adc3a48647084a0f9c11b803900ba1ad46a6940f1876107c0d08e411d7a159c31d8de3099a2e4220fc7491a9a503ca2c823706aa1adc3238c3b084a0f9c043805d0d6a03143808703106a20dc3de87b119b63af4738863b083e261423f94531d65336e3a48d4d281e5164043805d018a1c0c41b87450e3e1c0441a87bd0dd208dc1aa86b70c8e30ec1f38d510672336a6a8d3451cfd35361aa86b70e92191c2128237010e017433586630e8e16f46a680c503423af46f18e809a9b198c33585bd0e8e1adc32383e700721ad43808705106a20ac37487a30e6e39f426685671a9a378c1e480671aa1378e31d8c6e9aa3133401c805d1cda0f241078073000a07e416881549a9b198c33585bd0d6a3a0472b8e931d1a34e636385a71a9d1d261aa9365084b) (q (ReplayFast.packedGroup 6 0x39521acc19b1c390d4616c81f90072017435a80d101aa116c23a944517a60d440f8817b006203e408382430f3e0d647428ecd1c1e37c404580c50e021c1441a882b0dd21c549d1813f1c1639821acc2d901a21ad401c835102f600c4121879f020e07e423a8bd301aa0d64103859d08ed1e7ea278b6b1cdd11de23b8eeb1cf23b7c745808928fd10aea22805d1bca39e401e944886b3034435a803905b20d440bd80310486041c07c81f103f211d45e9944508b60174a568b770112031438088350dd20d64a228e651bee4e8c745435985b252b40fc847517a6511406886b500720d440bd8031048607c407c8b77011219bc331830d190626121a8c1f908ea2f4ca22845b00ba388c7178e311c5a099c0458b4c85b307e432e803900ba1ad41a882d91c4e4f8475e808f02f62f140198359011209bc2f58eb3085e3ac422d8471288a3ad475b83e7034e4b521accbd905b30d4401c86b90d6a1adc1ac82d9281e336c5998093085610bca49948485b30b641ac803919b62cc238bc05d1c3639fc73681a505b630f438b881b0e724aec10b8ef8891b1ad4047803902f603e40f881f90cba017404584690bd6395470282db027e1c5c40d8707018a039471d42dd83f22f4c35a808f007205ec07c81f100ba39fc77a8c3d01124b2c38b881b0e0e524406242d986a21d1c1ac81f90072017435a89a10ace13346dc8093085610bc218803500660dfc1c392b71c5238dc70f939b007e0f8423683d70f3e1e843d38835106e1fc43ca86d90e760e741cd824303f219742bc805d266638840e29371278e005c10b82dd05b212349cc4db986b200e41a88cdb190d36d65178a81069e291a643d4211665268633183510cd616f43a3835903f200e402e86b517a6321c049842f00660dfc1c392b71c5238dc719939b07c211b436383d113421e8c4158705288d321e1ac80391b6a336c64343c98d6a023c01c817b01f207c40fc8bd31c360f2473682db29224ed26dac35103f22f4c3a383590072336c0748ec903f238dc70f8e2f0b4e2dea66dc6b90d6a336a599c1f926b90d661ac8b3301aa0d4464386b501a200e40bd80312695351e70286af1c75321e0fc8e3096670d646438b331da1321e06881f90cba00e435a945d08e238c476f817b0bd600c41218e789667198c1a8866b0b7a0d640fc866d1dda38c47328ee70b4e07c43638e1309e613546a347218cc619ac2de8e7b17122cca1acc45b01aa03441a881f90072017435a80e906b21c845e98c87281e383459881f102f600c407c8e751c1e02240628d3f840a1c1416892f2990f07e41ac872117a60d443a38d3e8e4303440fc865d0e4211c4a038c869a7f03a422d80d10072017435a8b3103e205ec01880f9048639d47308e0f01120b6c99f4c7b88b607e432e805d16ee0224062870510561c5461e85eb1cc630ec7084c3d80ba386c61d8e6c96ef116c068805d187a3954702808b05b603149a193be966307e4716435981aa03441a881f90cba00e435a8b3103e205ec01881070486383436e82070b3a0d642388c6508ef0f9c074845b01a201745bd8c3d1be6022401e92d486b30d4459886dd01aa1ad4068803902f600c4103859d08ee07e45e980d10d6a00e4598817b0062090c70680e908b601741ac80d10d6a00e4598817b0062090c0fc8bd303e203e49eb8e7a8dbb034435a803902f600c412180f903e207e432e866f0cc60c345bb84710dba31960d28e1b1c221d262f58e048dbb3834074845b03f2197402e86dd17120224062870510561c543a4805d0b4e386c61dc2db027d1b76331866b0b7a03a422d80d100ba2dec7728e63187a38440e280890db92dde0f8866f0cc60c3406886b5007205ec018824301f200cc074845b03f22f4c23b842d08622ddc0fc8bd30cc619ac2de8e0d00ba3bd473d8e671c2a02242d381c50dbb0b6c36e8c4896ef38341f380e900ba2ddc5c4808926392e2673f85a71ca92dde331866b0b7a3834074805d16660d660448358966739fc72a8e050d8e0b6c6244b3181d2116c0fc865d00ba38dc13a8b33281e4ccc598847117a603143808705106a20ac3de87a3293d2cce0fc8e370cba50845988471114707e471b8e1f0b4e198c33585bd04ea03a422d805d17a611dc71986c713420d6606287010e0a20d441587bd0f4652321a8c1f900721ae435a944506a2389c75a808f261e05ec0128107187607e49f08e27178a017422d847308ea3acc75b8eb1070a36e21a8c1f900721ae435a83511bc60d441ac81f91666228c9b7862903f200e40349485253a38b414c8176914718a4a22845f07ce4dbc72388a296671ae435a86b7011e02340498db508aa319471748a383f22f4ca0780690c5e511401c805d290a4a7414c817711450d461ac944503f200e435a86630cda034422d847308ea2f4c5998b771c622ebc76f81f102f6022c70984f301f2135469f8c7b06a22e22599c1f908ea2f4c22d80d501a2511401c805d0d6a321c716808904da07c40bd80c51c1e03e4382882b0e2a04fc59982db1cc12dde0fc847517a611cc22d80d106b2511401c86b50cc619b45bb8c3d1c5e3b84044826d03e205ec70884f301f2135469f8c7b17130d3c9da4b7796ee503c0fc847517a6116c06a80d1288a00e402e86b5171207c40bd803101f2081c2ce947916f61e94136881b1cf6) (ReplayFast.packedGroup 6 0xe4113836106ce07e402e8e1d1c62117498a42d9844e19bc33182d905ba07c4a448359a7ca49641b9830885bb03940fc8e1c85b3089c01c86b50cde198c16c836106ca0d9c16882dd011e07c4987817b061205f401880f906e6090c6348d4685bb07e470f826504d6388ca108e2085b300e435a82dd011e05ec01882430dba0b6411381f90cba01740358709051a0d642368469276e185c30486191cea083c5a9822d179d1c2636e845b05b24d9236ec2dd091b1ad4047803902f603e4018930f02fa07c4113805d06c20d94121836705a2351c04480c50e021c1441a882b0e521c540dc813f1c010b7616c81f91c4638bc70f82dd06ab117471842dd841e07e4717808b044e00e402e80c527921c14710882b0e6e4e741b242d9844e07e432e803900ba19bc331836106ca0dcc1688309027a07c49ef8e2f1c3e022c75580c508b6392c20a8bbd108d089e0fc803900ba1ad416c82271c4e3a049f0808f03e205eca448031006603e416e8eb3085e10b4758845b08e611c42188bd90486516475e8eb70112069c24680c485bb07e411393e11c4e1ad4047803902f603e4012803105b2522404582dd1cba503c3cf842b06aa188e02e828f018910ae2328eb085bb07e411393e105ba0d560cc8e4285bb0b641138e8103f24f8471386b5011e00e40bd81071bda52249d186e9106a1c4c3808265011603e402e80c50282116c23384cd0ace3ada113c2d903f2089c16e8069281e1e7c1a88355033626140f88e1c86ab1ad404981f9007201741aa8edd1d0a38b473a80e702f60224019842f085a116c21880c51da21c0431d88350f7a12021aac6b5012600e4215835502f600cc217847127d5123602e87010e0a20d441587bd0e2a123470994571dcd12361f3863b08fd0d560fc803900ba1ad47118dff266638dc073846d018a1c043828709106a20ac3f887bd0f4620741aa936106fe0e1c71483e1079e133426a85671c6510ae0fc803900ba07c471193331c6e039c23680c50e021c14384883510561fc43de87a3103a0d549b0803306fe0e1c71483e128d50d560fc8e3708da388c07386b708e238c43238e330c462e421a8c47326c90b7635a822705b207e401c805d05ba02d40608bd308e2159c9b08985099a0dfc1c381f109c638a47118e2d1c3e3b1c01f820f1aa201ca16ec2d9295a07e416e8e851c5a398407381f1041e2daa16ec2d9044e52b411f86b5012600e433786630cda0b740f8817b061a00cc21786dd08e2384c7328eed1dce13cc16d86c709aa30da16ed4ad047e07e402e8e371c46387c9cd846d01ce083c16e9361070e38a41f094d1266a00340fd42dd83f211c44518e30847f07e401c805d08e651849b08033070e4adc7148e231c5a387c710803f07c2039c10780730dd220d4399841726e1089e0fc865d06a2089ca078b3303e231941a88227281e2ccc35a808f007205ec07c803105b252240f881f90cba0d6470682dd00ba08fc76e8e111cee02241aa80c50c320de45a7836d14d90d56034828f80ba34fa11fc351044e503c59986b5011e00e40bd810701f200c416c948903e207e432e83591c1a0174045823f018a11a420a83791ca60db4530423f83f21974a07806900ba1c144158715047e17ac70593be847f1c0441a86e900ba37f401e806f043a3be2113c2dd166207c44c282d906a20b743a38b31291207c41138b4d1d09089e1a8874705b20b7459881f10cde198c18681f90cba10ac113828f047e11a420a8354851f4d24122808b0d6a023c01c817b01f24c3c0be948903e2017406287010e0a20d441586f50e2a30f4246828f289a026c12a8dbc851f022c02e80c50e0a20ac39b8701106a1d6c37a824503f21974107828f25b218146f0860b03fe104c00282db013e09546d8448d80ba381c61d8e5688571ad4047803902f603e40f8848d0e2d0b761a882d903f2197416e940f166607c4a44835918ca2ccc35a808f007205ec0838e0d1d9201742158e771be6022401e80c50e0220d43748c9b00e110ae706805d0116031438088350e521ba40fc865d0d6a023c01c817b020e4c3c0be842b0bd6394c23bc36d03710f263a48e1a86b33a1c73785eb1d250b761a882d90e8e0d640f8898505b20d443a383590d6a023c01c817b01f200c4337866303e20c34a448ec90cda2ddc16e856709de142c6da83e719363bb4732808b2976123216ec3510e8e0b641ac808f03e2522435a803902f600c407c8b771d92017439080c50e0a20ac38a89a106a20b643a3835903e21c8435a808f007205ec07c866f0cc60c34a448ec905ba11dc9a4824507911c86336866309e619ac2de808b1dca384477093a109aa25da1e4c20f0cc619ac2de805d07924b6496b85a7271a0d144c544779d0e50b47038c8f01164ed216ec359011e07c4a4486b5007205ec01880f916ee3b2402e84770e420b747438089038a4e84a384b77848631ea1accec903f238dc5998e2f1c3e0d6404581f91c46039ca5d4b6ba96a383a1a8c35105b24d925a6ce63296e38424c2c1a50336380223bc38508ca022ca5686b5011e00e40bd80f903e2017406287010e061c1441a883710561ba436c87150e6e11dc4c289a19c064ec40a049858d6a023c01c817b020e03e40f8805d038a005c01e8de71bba083c16d92ba88ef1ad4047803902f6041c7378de52746))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe33180b50cd616f4115935d0cde01fc18683390466398c7088ee527420b6c6094233845602d49ae866f0cc601fc186823286a30b6c7078e1b0792523a119c33904660d4420bd2bf1cd90d4616d8e0f1c360f242d3861c8467198c33585bd182a304c2f58e6d298a3b72115c0b50cde198c03f830d1ce2395470282db017b39fc33586631cea16f45c486c3189102d69fb93ea80ff02f403f935d016a198c33585bd045603d403382331d6639747588ebd12fa169c2f582d9991a057c58d938900ed08ce35c86b506720b6477294830d8e08cc77042d98d721ad40b382338ace138c2b941678672059c2f58c970d8e528a0b3c6630cd616f476e8ef50a3a0b6205ac0bd00fe02d47598ee506721b0ca4140b58cc601fc3359333017a08ac2de937708b6033405a81671cba3ac411f8ebd070a169c06285eb0e0a2de4646882b02be1e8c58d83d107b24e2a0b3d37708b6033435a833905ba08cc64085eb1ca603b40628703106e1c7c3a292e502cd0b7638c8ed084670ce49bb92bf08b603340338e6d1ca6071407680c50e0620dc38f8745046608e41228413259e058c00180fd272637f46ed804f25fd0b6635a83390c36531c63f422b807219ac3318d891b2636746d583390bd616f4a478d9a80ff02d41158e311c3a03b403f936e84574dbc05e80b508ea01fc11f828f045639340768bae851f3b7c0768e48847f3ad40768e428457147435a942e844f00e46c380ed1b4107e673f866b0cc639d42de8b890df902f605e93331c7639dc73f84691caa018405a81f9018a03b473c41f99cfe11a472a80610072362c07a870510561e8c73a8385171239e41e883d907b639cc040c04d010102f6033936f1cee39e422e8e5500c200e46c580b5266611d405e80c501c64c046df40bd9cee39d41c28e211cf6147422e80391b164ccc38188370f62106421984351ce636fc02692fe816b02d4136826b1cb902d67468e7080ff4ddc23a845b019a4ccc06287010e061c143838835106e20ac40d87bd0e3e1cdc3c680b500fe07e416880bd14a2389c7178e31083e104c240862f054502f622d9377018a1c0c41b87450e3e1c0441a87bd08ea0334151829d0c5e091405e83391d6a3ac475d83e5090507e622d9377018a1c14415873703f2387c71681c5082e08020fcc45b26ee0314382882b0e6e1c0c41b87450e3e4ddc23a80cd053a091405e83391cba3ac475d81c50b46080205ec233002207140b48e630a3a399a03fc475019a019c01c807f05a202f40fc8d84817b03340338039017a364c0fcc077003a053a05ec0cd00ce00e40a7801d0dc601dc23c407f86ce4ddc22d80cd00ce02f49888e1f1c6201fc71640bda6ee116c06680671cba3ad4758807f80720714100859d0b46189c31784831b520f6403f40b58e0e206c3f78703106e1c7c22d8e711cee388473d851d0aaa133493a40398072089c11580b506c20d941b382d105f602f40fc92c5051e11c466d41f9817a0b7405a40bd844e02d401c836505d20d841be80bd044e02d401c836505f60b441b08367281e336c1a8828f08ea0a3205ec227016a00e41b282fb258a08aa05ac22700721ad405e8093016a05ec019842f08e20d841b2836705a20a3a05ac0bd012608fc11580b5017e089c0fc80390d6a387c71182d91c420d841b2824306ce0b4401a8923085d0b6611f81f91c46387c10780bd1c5a08ac06080b5017e089c02e82d9051a4e6c9b8933507ce38c216cc22b016a02fc113803908e60d841b2862906ce0b44317878a817b00e435a80bd011e05ec0188243017a07c411382d906a20a3220ec81b0e210d4611581f90cba2f342f593aa85b3089c01c823f06c20d941b382d129560a3e35a808f007205ec07c930f02fa07c4115828f0d5e069c726428f9c02067470a40bd847e08ac05a80bf044e07e401c805d1c3e388c10780bd012208f4121824506c20d940e186da817b083c0fc8e2f045602d405f822700722ccc710836106ca0d9c168878b017a18bc39d86270fe216743d38e3128f238b211fc22b016a089c0fc80390cde198c16c836106ca0dcc18481f11c3a067471993f7190d08ae1159445047e0a3c16ec35126990a3e113822b288a08fc01c836505f60b441b08367281e024c35a82dd261e05ec1478cdb02fa03e42398d4704de0a3216ec0390456089ca22823f06ca0bec1688361281e01a404981f900ba38b49998e211bfe38c420e83e705ba03141378e3727964a7431442dd80ba1c04382883510561ba438a935b00e108fe115809300721ad416c823f02f600cc217845b08e631c4246423f84560b6411381f900ba19ac3318e1f1c5a388c1078265047e0a342de846d0b4e1d7c45f93c885b3024c11381f900720174337866306c20d941b982d1061204f40f893df1c3e38b4718821307ce01d437488350e664f5413582731c42518471b422ba88a089c16c803906ca0bec1748361281e0b741be86b50456023c01c817b01f24c3c0be822706ca0b441b083670d72336c6a3826f274a0a32115c22700720d840fc865d16663884131822f0456388c9e5862928de0a5c46742dd844e0b6401c836505d20d8416e837d051f1ad4047803902f603e4018930f02fa089c1b282fb05a20d841b3940f00d2017466d8d47019a116c0449319018a0a3c70042dd85b2503c0fc8e2f2666) (q (ReplayFast.packedGroup 6 0x119c2b38da486af00e46c58d8d0d6e2ee40838d7f04c24adc12381af176a1b146d242d980f200e416c835580ee364a16cc07900720b641a8c0771b390b6603c81f10cde198c186817706f20b6403bc355082e019435c807725fe032c1a84355820e4fbc95b42d9883e056451e8415011652b40f8823f007236246c693311b060b6c0d280c50e0a20ac38a817b1b0207e6166832e82f703ec09f417783f201a403c803902ee0b646c9417783f201a403c81f10cde198c0bb8307179105de0fc806900f205640bb8a3d040a007c01892b7019601dc0fc940f00f200e46ce8d8b02f617ac6d5417783f201a403c817705b303d416c42dd80660f120bbc1f900f200e46ce817b1b5600e4a078d8b0bd611a413681f11b06017c6c3819b0116368411380c50e0620dc3a287b105ba05dc1228235002a106c21a93ff1afd0b76383881b0f1a09b401c8d8703360b441b3832706ae1b1c6d281af27d905ee01c8d870336022ca078069011e1ad41aa859d0c5a081c06b803102f507e603c81f900720b746c944258da606fa20bc049011e1ae435a93f086a3064c98741f980f207e416ec0f500ca0b6604786b90d6a01dc450801d00924b2211fc05f00c2380a0fcc1f1011e00e46c48d9d1b0e360c138819b05b601f6045806100723684113845d018a1c14415873700fa08040e181c50486362a03ec0391b52168c6cd407980fa38bc03c940f26ba38b41c284651c4e388413693331c6238d41f28e1d00c6066c07680c50e021c1441a882b0f7a1e8ca6083d080fb01f47598079281e39c411f82dd1d7a17ac72180391b2601a498081f880fb08fc1bc8079281e00e435b807d1b3a3a1c7248e77084a0db419c804701e2318c62e842f29560b64772428f838e07aa03ec079047e0de4147940f06a210ac19c841727d601a403b86b90d6a032c06685670ae6142c03e442b8d6e191c7378e7f1c7639e41b6863b0d86332a20bc6b90d6a1adc0248047271201346b4845715da2bbc2098aea86a308fc16e428fa81e00e46c683512956123211fc23f0072059c6c9423f847e00e40b38d9c847f01e411f8167281e00e46d592bf1b1508fe9f584750c5218b4317859d051e3acc2158eb5047e3ac475d8063070a0f94a1b428f80f24fac23a86290c5e503c99981a1082e39dc76f828f1d9a3b8c136806308be0f94278441780f2503c99993eb08ea18b42ce81a102ce0d5601c8d8b044e36846cd8da904da1174031838500ff0f949bf407980f238bc03f8e27295a388c70e8e271c3e0d5404584170c1238c220bc0eb033601840628701106a1d6c20b94428c1318f471a4417842238d203cc07900fe0de472182dd1d7a3a0433586630d6e19142da8ebb0c6a0dc465e42dda9564faa05ec065009601ea03cc07f06f201e4a5681a1017a398c7438ee51c9201841b682dd04723a1c72480eb010e1ae46e6818f03022bec57b8619262d0b767438e4906da3b941bc86b71cee0ce462e8c6305b3181c3238c5e817b4c9405e423981224dea05ec07f06f201e4a5681a1010e19ac33186b7017a191c9bb85bd0c120ce416e82d90e0620dc3a28239038a105a11cc2390bd6394c1b6932118bd182673f8e3b1cf20db431d8cbc891b00e46d58d8b1b0e17ac19c943c817b39bc95f8e9280f34c9403c80d70c5201fc71e407980fe02f473b83390072367474386b90d6a0de4724836d084a03c4023842f08ea159c2b9806500f110be35a8c5718c600e46ce80650d723b842a78c5500f215b2212ce771d0e1adc5d243c98e0e03121a8c0390d6a362c6c68d8708f20ce421242d988ba4eba119c04700ca4bfa05ec07f0466019435c86b5017a03c402393eb08ea159c2b980798a1601e205ec6b90d6a19bc33193eb08ea159c2b984e3061a02f2119d4ad0342021c01c8d891b42362c6c6806101de1174062870710361e340d080390d721ad46c393eb06da11d42b393110ae60b6c2718d8280ff01fc01c81671b0907e675a8eb30d721adc6e28455031e10d40c08b0282cf012c94740bd8d721adc22a818f03f20ce405e823305b6399471c81671b7908ce7008e1302ce36c20fcce791c7639546df8e05086a060416d8ae482cf060421a8aea817b1ad460a8c0f0826302203fc07f01ae4dbc05e8eb31d7a059c2f594211ce1059e3318e5d01ae4dbc75e8eb10b4e00e46c9866b0b7a1ae45bc8c8d02be2c6c9f7818c817b198c03f80d726de19ac2de80cf0cde02f47318ee5274208cc06b936f1dca4e84331866b0b7a1ae435a81b31dc21b1ca418d4f0672057c73b8b1d282e063a05ec07f01ae4dbc331866f02ce0c3416c94210cc619ac2de80bd03f2398472a8e6b067217aca5242d98cc619ac2de86b90d6a39b470d8edd05b63be42d18c13187250740af9417031e2b9a119c30d1c220b6c6098c4518920ce41a486071cee3094a348c4683f30b6c1a883391c0902f605e83392941059e03f80d726de033c0d982d902ce08cc0fc8e7a8467090c07a823285b3198c33585bd00721ad46c48dab1b3611e469c8da480ff508403f4233804e08ae00f807682c34e4404f407f8cd6198c03f822b26ba06847598e5d1ce23af42f585bd1d622de42d38161191908ae1158e2727ee2f4a115d3f71c8101fe11580b526ba198c01c866b0b7a01fc6c98eb31cba3ac475e806501ea169c2f582d916f1) (ReplayFast.packedGroup 6 0x15240c74415882a09225b5c4610f3d2d3e015814e969b019c0d880d8966701c4598d3f901392c7e39b8482963706cc0a74b17803a49a258ac01b24d12c0e1379384960306d493843ab8a0e124c1d54af787020f3a577c4cd02a12bb62fb86c0885710ac0374aeb80b20efa573d39f0e552b9641083c295af07ec00a83d093430bfc17b86769317026c08e89858e1e1be24bfc70d023d25f60c081ba8e731ce437b49778872027200bc14124fe005a491c0cb06c122fe01a83c0914749ec0f548a18cf21b0244bc4d5028d211e3cf9472907712b408f483985a24ed241bc5470d8120d69de8072905f0aec168832e9057168c414c38107a11ce639c871d0649209e9e087c08f2f1e5c38a48258136397c37d482384be1b02410c38b071219da12fc05104be1134057481f84be1b0240ec06f25e21c4240dc04924d10c2e1858150902b012c934430b8d3e0c12181c3030cd20c2a311c0690c45058604281608c170184305481180c2262a407c46516f520360319334901302249f9480781d252c2401c46109051ff613892e08ff7018c9e347f588ce4da23f9c08528051fc602a928882f706640bd47ef833250fa3f2c199184d1f6e22f947a8fb30214a43473584d61cd223cc03908f11f5602a93cc8f9f0fec94147c58d6a49e2359c6790d6501ce02e807280df0174037407180ba01c203ac05d00e9058e0438162813f021404f4235811208d20b2c08702c905a6043816887a7018c1e943d180c60f4204dc08501350f3e03183ce87af018c1eb43d580c60f52100c061040107ee03081fa83ff01840ff414780be051a0a0c05f0281050e02f8142828b017c0a2413f80be04fa20cc08b08310276042809c86af19e41ab47bb80ce4d523dcc82f10491ec641788068f5f20bc3fd475190721d423d6c82b10191e8e41587d88ef720ac3bd470f90561c3a3cfc8351d5d1b5641a86d48f2720d43d747898f261e223b8c7930ee11d663c987588e871e4c3a1479d8fea1f923cbc7f50fa91e463fa87ce8f1f1fd43dd47278fea1c9a3c6c82110291e2e41088088efb20843dc475f90421eb23adc8210ff91b7e41d86de8eab20ec40847499076200a3a3c791103d1d163c8880e8e771e443f947378f221f12399c7910f391cbe3f8881c8e43206c3f7471f90361f6a38ec81b0ef91c6640d872e8db320dc36c4717906e1e5a32cc8290cb11c5641386588dbf208c32c40178dbe005a36cc6d9002d1b5636a80168e270ce40d0826d06a51bde03086f68e23040c02f9312882f065c20b44278126109a059c08d016502be04680ae840b01a41024429812610a2216c093085908260348208840f01a4103420b80d2082a11dc091047509060488240898b19f426245318d6a14c2299c6b50a6514d635a85348a5f1ad4297414f80ce053a0aac06702a9055e0338156815b023405640ab811a02aa058c08d0161054e033815282a3019c0a8459b8cf6166a265c67d0995131e33e84c6898719f426144c98cfa132203dc06500f50b3e33f82ce8d6319e43584709811e49320bac08f02e905ce047817282f3023c0bc45378d6a14da03cc41100f1090e04882428e0f06845e947058d2a4a82381c04b24bd1c0601c8daa8dfb00e46d246ed8072368a371c0391b411b8601c8d9c8dbb00e46cd46db8072365a363c0391b211b1601c8d8c8d5b00e46c5465d8072362230ec0391b0d186e01c8d828c3300e46c04617807235fa304c0391b09123601c8d92885f00e46d4442b8dda20ac39681ba85b3091416c441f9e5e060c787441b80ce1b8220bc08701fa05fc0b144158eda0da6410875486b3039c9d143578a1e1a5c356435186a206040bf8ffc86a340c40c1909c85b30aec0f3422b8fe21e3a062c2d70de101e603b866f0cc601e40f8835880fb0d54528407980f201dc56b836480f301dc06292f900f203d403e80910456090a03ec07901ea01dc331866f018a0c240d892f90d7219ac16c818f00fa0d449fb85bd051a4d546b4889906ad0d5635a83551926057c591948b163d0d5e52886b9031e03d435a86b726aa35a458b8b23291649cc58f43518d72063c07a92f926aa0d446b4889886ab3554637860d1a950d46528897f0d72063c07a81b125f2022c35a93551ad22c5c44b851d1cce393473d8dd504d6037c98c42d980ee4be4980407d80ee198c35c86b50cd61adc0c793eb27ee16f4146935d0bd6395471d8dbf1cea06042d38b15082611545804079a84200e46c48d8500ee361c0cb86630cde031418481b106c20b446c5826b00f20b64046807c85b300e46c38d850d721adc0c78d7f0302368422a8435160501e601c8d8b1b0a361c0cb86b900f217ac04680d11b56063c6bf862903020a5c98d8886818b0b44a1080c482ef20d438e40c580ee0dcc1b09423258a033c0b38079807236246c5826b00f901de337866300f207c40bb82d906ea0c1c03b8eb31d0e3a7c708944106d22d0c10d8ee280ef01e40bb82d900ee19bc33181f1060e0dd404780391b2636346c18d9104ce0da416a80c516864bec1068d8885b301e401c835500f200e41a8817705b2503c3cf837900f201dc062c08b03e200e46c693311b06361c02f81a506da0d5c6c080fb018a06bc6d284672629031601c81f11b06017c04586b5261e05f40dc872d0e5e20ac40d87150e0e050406284cd08b6))) (q (ReplayFast.packedGroup 6 0x18b23a3c4450e4b0e1c21346fb81fa060c0b2452b8a564ad20b1c1d10409026e19c82470136058c00180110e8d026e39287230e961bec404800501351d3628e81688e8f098c6ea4735833e040c0a3472f871e19da310c26b04010a16078807a84ff022c2f581c504fe182c0fd87350e7a0a143a3862084ff09fc11a874d26da1d1ca09828b0c4109fe140827f0e5e188277ac50b0ad53bce0c78c09020e4ad2776c473071e10a23f1c78d0fc53b9e3aa87669dcb287c4e9811b15313b8e0338151005603624ffc069040e00b406c49c393fe02644e14ee189263b7e34f86769dbb01245e34ed7872e398e2bc858a8c9f193c3288e629da315142b7428d8c4e0a32766c18f031a013c0574ec98afa166a6a8c59b00b23542763c69f09d13b161d183b5006d0b7600e82dc9d7b014c0594eb7a3d23eac1f091f09d6b0c6c0fa919a9d67267c2e588c69a9f15e42c68d4f10013ac68e19057048e473a287c50f1c353abe757901108664032757c435086e4442755c26b0f3d3a9e34a92a69d47477c88482d723453a7601682049d27143470d4e8d909a033c745c36506ed3a062a18e809d0f1e4425747158f221c52742c5f50d8139fe2a584549c53425483f81811fe92136426887d1c5239fc36488ea9d0317dc7384e7f8d9e391c4dbc6c9136d39f628884c29cf7163473cc75b0ed9391e0468091052e391a733c2a7057d38a6426887d1c52399a739c69b09dd399e364892c9ca715042828c8e8e5f1cbc9f14e299cca38a401682450faa38d671d8842962b031c58a4e299c522d3c732802d040a08b473983731226226471a8e530a82399a729c08d011e394c7194e73819e39ca71ac5391c6939d63b493629ce3024c04684549c7315e42c64e29909a21f47328e711c5238ec1168e389ce70d941bc4e39819e0d9471c8e329c77024471d8e730302060c8494e739c7602340488ff102fe409a738ce67109e034406785730ade14142b34e6f8d9e230a71ace35113121361968b77109939b62eb858c9cd715e411685ee9cbb104c28f48838a12217e34b92a0909f024c047853b1cb92136427884c9093210c424811b10bd213e421884f0056006c1968131019e0d94441834f1c65399e015801b026539962a2808d011e063a731c4b11cc30afc72fc7710fa12dde046802b0036023c5bb818a9cbb125429a4e57859a0cca72ac6bf031d394e72482db20e643a40c290089c9b175c4634b4f819e2d3a725c03b00dd3926046808f224641ec0c290149c8f17e41304e43845a0d042f787858f1a1e12720c75b0b1538ee0468091011e405c892818520f938e6489834f135938d60af89809c1f383c8a34e33811a023c70ace151c27384c84b8183205538c63c087749c531b2444f4e159c2a44a2713c67f0d81388e049808f093614d270ec03b0fb301c49fc87d89c371a5c3584e15a102061480d4e1382fe06047fb4e11830640ca707d05303024592705c1cf040d075e02980ae83ab07540eb86769c0f169c1ea4e05820636f2701d141086e44f2700c0f304a602ba6ffc1ad02e5110e2a184430d8137f60198db1249204ca106c20d1f3e084c8c44219a0ae0104861420d8436083410c8f869bef1b446604d718d921b3c6b84df38c92332a6f8c6cf0d9233ea665cccb1be21b2c3668cc89be335ec3698ccc99971b3c36486d1199531a62a28505092631a26f6c5790b21379e02c8ae49bcb10d42198ff897a72f4c1e74de38d2e14349504de1807610d404e4ddd87ce0f526eac2471ba9376e02a81369bab026ca0093da9ba3067c08181629077011441d4dc581f6040c7f54dbd80be3b126dcc19f02c6509c0a04db580b200da6d8c5831b571a7433b4da988da167c1e842938c760a4a6d2c1ab021a055a6d1c19926a205126d0c1ad06b9367634c83290d61366e282850b077d365e12e8d9381e602ba6c8c54b0152064a6c6c5770b19362e3a487f69b1315dc9cc4d878a821b026c2c5410985360e34c92a68277126c29841358276007409a4d818ce2166a6bfc55f085135a633192a0878f17d432543bd877a00841e34d5580a611146a8c387077d353e3b882bc9a9715742b64d478f921fe42c58653095d34fe24a84c89a731a7c2794cdb8d3e0c1a64dc7cb095d324e338859b00b20e241df4c8f89261312646c7550e9d321e30385f08fc3021c0458c6509161f843e584b08e2f0e7438b87be990716042bf8036830f046c0c34c818eb2093263fc29706f11df63be87e298f70a5c3234c7185520d02637c08b011215e42f94c69825a1312632c48b0a49317e03087a726fa4b6c9c2800d03f52b9e04584690f3d06e60dc8ae70135317602980ac98af3b049a0838724c9311e166805503d93116623819f1889311e62390ed034e452a623c1a5034206a48774c45834606848844c3da73e1e8261dc3d11a9a01ca61cc05f09aa1fd49408146984f010402f80df182a05ec99786f4982b061404d4c0f8cfe19ec0f6435384ce0db49f1822b06a530262a2819297b300fc1f083d117a735340384bcf808e02b222bc5ff08ad2f362958708979303343144aed95da0a825e2c11302e52ef60f481eb05620b3a5dcc0e3008610e404f4baf86e60d825d2cba508c211ac90d4ba5a466117c90e45878b0e19da5c8c5490d812e26044826d25a12dee2a1844e96f320841df4b77826e) (q (ReplayFast.packedGroup 6 0x464064883f12fe016c74d91250a8a208c604405b92fe215c1fe89b30e76039401e805b1c5603ec0cc86af06e606ec396870f269e0474417817a8d5f20fc42b897f07fa3afc39d8e2b01f626cc08c86af06ce40bc2a493ff032540be1ec873b10ae26cc4bf83f307fa20fc75f8e2b01f61abc1b38119019200a400c9211077e364414e4ebf80d246c2715c06722291abe97d86ae92ff20fc4d988570e7601a403391ed235e444c07d897f06ce0dcc95f86ae92ff0464033911301f6039401e83d9019200a400c829d1b22489c1fb907f241a01bc1df86eb094e25fa41fc83f13671cec069802502fa05fc4d98173229d26ce39d817d10ae0fcc1fe89b3030a418442b8e2b0192006405680ab0bfe034c01281750a7a019436e84451d7e1b02715c0c9003202b405585ff01a600940ba853d00ca1b741ec844f23ca1b024d9c17f02fa019436e80c9003238ac80f914d015a112c22686c090ef061443b46d98112071436c487781be027242dc549191d215e0328fc710ae1f3c7e4485790b6150428980651f8e366436e83d90d8226cc42b847b10ee486c8f48fb908663f124d9c87b0bee26ca42dc0651b321b741ec885b0a8640bc8b686c090b7216c1ec80650052006442b83bf07263ee24c2c04101be26127b4cf691ede0f6c7b5502f80ca43bc8178fb8a1df4a0c7e183db1fb540be7e383f11f993cae1f88fc68e771cec79590ef205e15342b74f8784ca3e1a877c025003215042a2813321dd4a0e1f29282a1df01948778f3092e7153406a80d300ce019401480250cda198c35a861b26c24adc27984d508f225ca7c3c26b1f153df67bf8f7d07be3e1a866c2db0fc93cae86683f707e63cac9135287a5c64832866c73b1e5601a48d390cd108b085c42251658bea3b22866c73b24223cae39d83e107ce4bca39dc73b1e56009400c92d7219a459494380651e614596866806507ce434e1f28f368dcb1b9424050cd80ca433494490d0a19b019436e8f2b07b2130496850c78fa21dc4162473b9e56019439d84c11e4e42e41f390bc8e7701943638f2b07b21cec86390bc8e7743341ec806507ce3c9c03286c725a1156638d873b0ab1433603286c71e560f6485c90c7805200648b283be93671b2436789b29e670f9c1f691f49e574bf41ec8029004a00642a185450a820efc79581331e653cae0128019026601947958f2d07ea431a795c3eb07ba3caa799c0651e66434c1f090cca60b039c10782650f3e36f4374800300dd4bf697e902ea5cb019497f92e4a58b4b1490783ff24214b161fa92c4a42f0f841f683eb242d3afe76783f31d7d4bf62a6856ca5ef0714305502fa05e4bdc97f92fca60339e42c952ff87d60fb41f3923ca5fb40bc95d92f6a5f70b6c90252f7a05e01949458fcd00ca4b969458fe100ca4a2c1f18fdaa5ab17e436052cba5963f22964c06525ee1b1293ac199037d479601480190cfa19ec1e15165898249d2817d02f22ca0f6403280290032479496a86fd1fb20f6c9648fc0a5ab459481791e525aa0f642b492e507b64bea93ad2fd24e94bee03292fb1f864bf6260916ca5f7019421792faa5f3009400c867f25f14bee0328da70d814be633e8136a5ef0354034806500524d8497ac0790dc14b968b2902f23ca4b540328fdaa5c33f4421b8f10a5ab0f64032802900320f941ef8fbd0dc64b228f2d02f22ca0f64032802900321b747e391e507e24b247dc51e5a05e01947e6502fa2ca4794817851310fd40be1f98391004a006496a902ea3cb459401c83d90052006497092c9224a4792970d16525c21304972920d25e70fb490a52e587ce4b8e1fe9210a5c3009400c92d4a2db00a400c83c30bf60efa8b5d16b07ce45b2964c4c125914b5e26092d5859a04da968c02900324b22967c67b0bf6494a965cfbf07be3f82964c3c3077e17ec93a52c587ee48b295fc2db24054aee95d83fb07fa48b295dd22307fe489a8b2d16521a20194944cf2d07fa43528b2d16507ce4a1e1f690dea2cb01948b28f30a50b1e949be927f270a002c0a0528387be3ef293cc6710cca13ba93ac025003204dc099925f8cfe494a896c271296921fe43d85bb8d9221fa2dbc5bb0cca16da817d1ed07c247924c2c1851309407e80f912d030640ba80fc18502fe407a926d32f027d368e16d82711b4548762ff80a908b1486e01480190bee17d41e04ed59daa10628f4c0d50052477a8f1c385083138160cf8e049e3f3c0478f8efb03023c72780d1e31e02060c7a951e3830a05fc77f4985813a261408f51df8bee10a28c4c0651f460f947d4516580ca3cdc1f28f2c987700540028c3aa2b30ff48b8514b88620f128a3c5f50b3544f62bb858aa2530a5c1be512587ce0fcc8f151098a7a389a877d0ef07ce0fcc86350ef80ca3cb41ed8f2aa1db30f404e50e98d320cac953509d87ce0f947f150978bfa1b025ecc38117b1425631485ba828f080497b8146a06340c41e150938b463c8283fc06907da085c8d74f679eca08447b3507d842e08748ac50538a7e1b02792d0b71e4a085c85450339cbe4f72430c86d10a60f34430503180d240ae2be85b8a0371bbc3d283e7079e001c038480d901a07ea808c53f032540361c083dd079d402613981fa9df304dc0988549098520d623e88350f810a1602382849bab01349714809a2c6083c8b0474b819a) (ReplayFast.packedGroup 6 0x4c5e02880b2a6270a9c18a82bc8e5f0e3439753118b6e47445ea530f833236f297fc69d0b654bf62398642a5e3033497852fb8af618542f652f38d9234b2978c29d18294b9602880aca5c739e416152c995f22bee3688afaa58b1e4425b50a586262d7257ccb270d9a2be2651cca30d9a3462847d08f214a060480352a587324a4a941c69b0b654876203804d081d485e239862c8fc3046c3f04d338bca17345c04d318f0e0d02697cd310d961b246974d319a621b3c6994973a42e1b344b9521799521b446994be981ae053a5e5d3a70d9a2f2a4aecbe90da225725f4cc050d9a2fa28f2c031048538de06b8e36a29f00cc0108136a0fb00840f6501b875a22aa770c49d006d3ad62a188a09d47150c2b74e7d8f221ffa0b0c04102c138de1218035268138b61d68ec89c3f06ac0868174857f20b43b487c9057e195c2584e078afa1e3a6dcc6070c2a33b2693c6070c2a349a6bbc11b13b9330e24f86768f9f453c3e74ca78916319495284ae95f71b2457d4c9b893e052c69c49c78236271a646c54f1d45320618e831f172531c632d86c098730a5c3254c1588e6191a601c3cd0b5130061cb929497132e243668d76979b47946794b89a7f6330a3dcc783055a1ee24d2c9a50d961b246ba49a5a76635e24c7c6c90d9e300a4b4c9690d961b3c602498d94be0f345324983862a0c844f14977a18e12da4b9c6c9194d25b63648cb892d3300c3648c0092c7122464d881292bf1b24514495d8d922faa215c0e5085520d60748834929f1514779409b84ce026a412c0df104924ee0d08b88920303a480d40c584260312404d07d101123ee2e78eb4852703bc14948f7834e30e2407c0e9101d1b6603086d891eb0fb494148e9a42e4b123a6c1a30e99238e33e8ee091c311b470348d781c625da469c1031b7123360208c14919317dc325480381da200a3fdc26f0ff51fd603187f48fe700ec3f948bb8a8239f245ac1af136521de02088769157152c90e48a58362526a439c1b506c505ee02f817a907303cc47147c580721f1231cc087011638bc71680891c42503c70f94611c6e19ac331863881ab1ad40bc8033261a035c9a081ad00ed00a60138243004a034c95b933300ce019430d860902061b7401486b501aa4d043708465259201a432e826512e61bf42b384cd033e01dc998883906c914ae0d7852a8eaf06bc5e6424b849618de35f856e8be3021c0448c70849721cc466824b0a9a229431b85f10bea07a231cc5a70b7a21ba2f8c8a50d7e022c0448639135e1d5c3db87550be217cc30185750af621bc3c7c6950b651d5e31c89af0116021421f85730a2625b41c98517129d18e636489b48c6f1afc043808b010a17f42fc898f18de205c3c7879d087e148c1c88399072a260c4b6894f092a39f2125c8cd04961b2c4d5443d8a2215aa125c8a50496022c044843d18de321c47485fd132d10f6452824b10261ebc36588e90bfa265c2bc8e6d1191092e0458085011210f42f88819102e1d643c788f5049510f60428089087a18e4125443d811602143ab878f0c6e10f2452c08b011222942fe85f50bf6257c4b188d31156321c4b448ab810a022440c875904960a0445a48a5914a0214044895d0bfe17dc46b898f131a22ac1258281117522ae04580890e9e1d546438996914b021404488a5115623dc2fb89a511ba238247bc8ab010a0224469895f11bb09346468c6e915717e42ff8962914b22ac45285ff12be31bc2bc88130f5e39b445a48ab810a022412687530e9e1dac3aa8c6f115619542bb82bd10de1b3c1878ea7134d22ae0448085049a1d3c3aa8c6f0ea61ebc3b58e6d0b1a16fc2e9886f134e1a54953830f057a0a9c369893b21d222aa452c8dd18de15e440987af1cda2292466c8cd120223ea47ac63f0879233647b85f511ea31bc04285f9119a02246408818a5af31bc40987af1c714b4633392a092031b2c48052bf90321d64125473f8b8a3632111c5c5044636343fc873ea57700c400e81eca5174bc40384c3b80965022406cc3b101918860e28620a513015409c5133a3e647f42f591c29c230e646f6482f905e384489952878a8213122efc5d50bbd486e1f38370a3d34794678860519ed4796306860719d5474634e857d0b6546268c485c70bc22d8a8c4cb670b9633ba8a7d14f251545b607a82a2a2b3296418f8a188f9f453c7ed87cf1fc1453e97f92baa29b177c67385e116c1177e2f185df170914ae08a852a979f03c45e751258092499a87fc1c903d543be2c28036a0ff290c514831515a940c608692e8a05f0a742fc82a2a047151496a5009820a0b9c0a74f3384ce03bc31e84f09c57014c055473b8b4e402202dc05b1c560f841f383ed0e76485275fc547099138ae39d805b00ca43ba430c48b095d20fe1b9864a8e7720fc39d805b07b200a400c887f0d561434289903110c126ce296817492ff0b446d041b981be06e242bc3e1242920fe972805a905f06140bf9022904719c42dc473b80ca1cec8c48fa68e773ccc02d46af834e13540a04371a50e0fcc1fb922686b31514360405b90ae016c8ac916e80b71cec42b806900ce03944d9805b0d5e066487c90ff06b21bbc38c837103811abe42b873b01ca00f403486af235e4744107842a8d5f215c39d80e500d20ff40dd872d277a474c1ac91b080b7215c39d80650dba)))) (q (q (ReplayFast.packedGroup 6 0x19eca4993b2845305ac14285f50c5e05f433d831f0a8a3f8415d83590db6077412086e30d5a0224386812303120b3430485731da2089c3638519283e133436e861b08be0f6c59688d304523812386c6db0c320114371854502fa089c0c681f10dba186c22f83db01f6120c08e870d0f7d4f4e33885349ab3032c6ac4fe1863e05ac2fa805103ce16042cd47e5a2ee3f848ec911d0fca46ea93ed49f17b535fe26a8e04989f32741a28c4e9a7b06cc08b4d1d855e3b7a60ac32313f90c2e185830282df14fc251816f1afe14fca3d8531085205bc93e4bff9a3a34f4690431f815205ac8b282850bea19ec0f0825504b215141ac86b50d5a0cdc363831f1026523437087010bd61b245ff416d82da14c2409cc151d8105ae029808d0bea19ec4098545293a028c0ed881f27a600a49dd83a9006e0364092816aa7a7355433d80a903c2207c94880770ec24ee25d5d255291e4f4a596cbab165a0c8c5dd4c298d3a522c33b4c17982e30a2a4ed49d0c954f4e09182ce99e30d246034cc7807a01c25f5cbeb26c6318a640ccf10b9e2da25a4cc63045a331a5a1cb4927a62d0a5ffcc8117fd528e18481110ced52865f1822d17fd527e6bc822d1939204e40983c7293b03cc14e523fa45e427491f549b87ca0ff47d1549989ba138493d54938d3e330aa48c123006d523e15882b3006d522e15a948aa91b520c36044e589ca137c33b537b863e1b249bd54898d9a2eca409c259291235544099374a9170adc01b4f4f9e9e13547e64b4986960d3c5a454898cf617d412c948786b21914a41c6e700ed52068e492090672455213fc27304fd4c160309304a8ff1b1c3604c2998c20d3c614416b82d606328e7cfa9239e083c8cd538b8d3e127c15b8676a6432d7c66085d1194139fe0548e7e863f29b418f932118090c7e18f938a981b0d241a58c0ca8fb28742a78a1aa72b0d1452b537b944e4e545354f7794d6314e520831713f50c6618c832313c53076629834f1839305e1a58349182d255e0a68d3892a7254c02d86c912ad0836106821f043608547bb4f9d8a8a2282084c109021619da676d37b230e085c7ce4b65a3122d9467685cf19f151ee29f852ea8ef0364051894ea8eb15940a684f2a6f7084410e8f7896734dec59c547395462a0427b8ab0a8e3297452c84f714bd51be55186cb153d33ce67986cb19ed51b63658ad494d329a436986cd15a529a653486cb14d95186a308aa0a8d351a4936546b88aa51a662b842124ed519e27e8a94a8cb29f43658a80a8c329fc27b8aaea6034c0415e51118d92290a886d1111e860f9c886545f94820c4c4fd545d8d921b44536545b8a8a15ca6bfcd7f0a6951662a2856ca8af15e42f654558bb2176c2e98b6492a7016c4a954538d922b3aa27c82d0d5151369c886a8a8931b3ca23c6c915a55116285840c880f142c20354278732509aa21c32f254d33f667e86cb19f1327e67e86cd193d1df63be8860a8831514a4b543f8d324c72a1ecad528771b2c56854398d96355aa1bc32d06ed50be34a931ca85b170c562542b8a8a50a2743c3970baa3a1aa14c5170ae535660668566996b1b2c55c4cb399661b343698d58996732d43658cb2a84f0e5c6694d1d8916123c68e542580b624ba927c54909891f8e3f1924ea7e74fcc15e52e3a5c637b25f4d3b117d1507694e837ca82f1a6c33b90ef8b0643ba9b3d367006d50461d284c8a81301641e09407806a07aaa02c7370e614c869908ccca8070e649628e10a80312746d853fba7fa11f29fcce7d1c214fce73c8dec8efb39f46f6443b8efa10ea38ac71509694fc60ac818ca7db0cb495353e98a964f6a9f0c3971a014f7e34c938986524a9a188d38906220c744f153db8bee22829ecc5790bdd4f5e126875910014f560fa8222a7a307d42d5472f88e61cbc9a053cd8fc617b2204c81b08114f2e25a8e7d1cc54f2632593c782ce102a9e2c39910c24f0e73e8592a77f0e448a353b9831a063c0278136a76f166c02c81e6a767127492a53b188e23b029d7c49d0ced4eae38687a0a6970a9c9a553a79d8a166a9d1c1c70b714e862388428a73b0e4c94a539b8afa4a0a9ccc69b0b71329e2098ca69b57007c01a83be97bb19ec2be8daa96732ce418c8a1696732ce41918bdca2b3456453f5395863a27ea852d0a5142a285c18c8a26a727016c429538195021b2453f50a5a6f64e0485253918d061a243428c48a71b03cc150538b97d60c8c59f4191811e02340c85389945a0c4c4f35383819a0a825f4cec117d213ca9c0c31f06222902852d0a518514dfe555841315094dee18a831f14594dde08f88db03753a1633d8e84a6eb0edc1c38428a6e7199c25c92a09c5b17ec7165371a4f6079a9b7c38708594dae02780aa998b39e46c64c81990233129b4c5410add4d9e34e85850ced4d7e02b83c0a6bb329404c8bb4a6b71a6c33b481388e619223d8c8130f6216aa9acc05900aa13229abc5f50c8531ee2fa8ec1085a11cc63d92c2a6ab17e463d53518c0609dc3234e879d0e398a9a6c3971dae3a1e74387fe9a7b122469e4cd187320e5c668534b86260af29a4c0590785351e1cc8d46a687033414e53378a8615aa730ce61096d4b1696287fe980715ec30a8c02a66b19542f653338d3a0c22991c49b1d8d4c8618e8b9aa63b145c950531b8ed60af498cc30f254d) (q (ReplayFast.packedGroup 6 0x15cc260867d0a2653c4a8195010bee50f2869cf2d21a63cc2a81c1850c321b02a80ca9129ff0264508507587ce41d2a78d4f5030a15042b984c10c3219f436086c929e153f60b994ef803a53baa78c6cf15a617e42fb94f0a9f7421484483e71e390cf6156833ca9f306cc0aa54f785f60bbc1bd54f58a8201342b98511178d53ce0448087202d53c65098099152553ae07d94eaa9df00cc1e042b9806a00cc15c54ed93b61b3c4ec54eb8332061402094a5a94a06fa15cc2b910410d1e0cc8347027d4776a75919105b64772a75c2d705aa467a399c7330dfd53a602581ed03ce17f42cd54e781da06eaa72c1cf04094bbe08692eea9c7012409b54e183d20a3c62fc2af064e0154167460b98be0f4400780150c15537e1f1847ca9bb0e1c9d054db820a054aa6cc1b102a9535e08d8e66a9ab117423f41ef80b207ba21ec5410879534e2c185b88fd704b4957456b8ce214c429a838f2741155633f856a82cb15540b2932d0fd5534624f84eea99f0c9c95754cb8af21d6c2c651098d6a4422a64d27709d11e1e02c883e8a431e1c29054c78b4e16848f754c5831205d293ec03d01fa05fc072816524fa01c236cc1a709a21b62806c46b2019530e22f84d3201953062328385079d2cce1fa8437166552fe08688b4912f069c44b54bd87020f74256839aa017404c77e821720151eae3e487aaa51703940bd803d251513663d2927f0281124607d849109b152ee26a87eea9730ab41a282dea96f17d4a5ac3b11d9152ce76085f718ad52c60da836483ab0754121429384d20a4a41cc54d10714cfe2a19428919b037c466413b8a7204ea6fec0351bf9368e0308da2a50b017c99f435383360d4a229c05f2509114622986bf08a12f4e0cc86d892030fcc01f80708fdf24041f3927f0fde004c0018bd2852b0a5406c54af80ae4a4409954ad809201eaa55c7f90b2552a6247815f0a41527602b83bea91318b432152cb81ae18a2474c8e92595490e0a584eea457052c1844fdfa48648ac1f68fdea8ff522ca4952838c4a4a0aa35c6670cd2045a9d7c0f1015d03862bf83a90b35026e070809aa6431b344a049458d922512978c6730cca0c1a4a2c6d1128949f699686ea999b16c433b4cbf869228aa64ec1b506c11f5634e85b8805300a40f087d498c3125424c92b48fab1f549bd87d5066e00a42fa867b0a8a078c5e3947e989f064c0c781071bb52fae2d18b629757015c09b4813989e333220ac69f275d0a1e5e386ec82d707945d5402982d61f5420a830f17d617d433d83590cde1ad401481e5059e2f1c09181dd0c2e0a1c03b8813107e4992602c9e7063628b25f5c7d526f6105620a854502d645942fa867b17d520ce0c9818f024652722b5c2af1b61105641984f50a8a05ac2fa867b082a0d6435a946b0ad5105620a87d502d617d433d83590d6a07944098bc700ee185c143d30b050e1b1220acc050faa32fc20a4c058faa5172124c22d049104ee2ae813a906717d441991650cf615140b58beb908e0d62419c5f50faa05ac5f5926524da0e9c978936124be31844198415999a2f6c5cd8c05193a49f413e841526c520ce3689321106532fe3ea8c618d9252245e5895d0d9a32fc630857b0c2a529e11693631dcf3b9c2f754a591b6047a5f5cbeb0bea19ec35a8358a90f1b14143861697d717d43ea88130cf60d6403b930b290d204e7609343102520ce6608beb0d0a1dc441986a8a93f0ea424b84c899871a6c661549d811e00daa46c74b0c9120fe049883ea8f71ad4a458edea8c7031c14e541581920a722e6c5e50b9a2e3a76fc49b1dbd377e3608ddf031d4ede116833aa76701345e352ef83560542960d2c1077d3f863a5829c8fab05ac2fa867b0a8a0d640c781930faa4b3463f4287847a0a1c12386ac91af010c46b47d58cf61b040c78193165a4b343ea83769c0b1b243ae41cb8ce6072c9db4d55835a4ad25d2c0590b35211e014818f0326023c5968107259a015c03b883f870e00da3aec75d14511b6607d814082d717d433d808d02d61b6441f835900523b4492d85190aca158c94e941d25de0de241fc5f50cf6152409686c10cda13240f283b703c2518c057483988ce2e923e2c4c10ae51b660b5867b0bea1b642a486c1050a1f144238839107d211e0b58373078d20fea0a86ad0112014435a862f0c3a44a41be81e7015e00d40e38b2d0862197497a860900c209ac9a081970dc6089c22d86e48f8b19ec2fa85490d82505435680890d6a18bc246807704da31ec36e86e3086202a41db806308be4b0c36d87c507b606a411388468ebb0c844fe46d98db20c3c0b580510eba152c8948d9306f91d7602886d9061e05ac14285f50cf61b0435a912906fa079c01a81c71da249dc97a46d982d60d9c14285f50c5e19ec02894150a8a0d643ae861d0d8e1ab48b286d90112062430481971bb600c408281e70c36091414b805f0d8a0de413193310dae1d8c22d862c846b17ac11a475d9aaa17d433d86c10d8e20fc03b46d9a82a01441b385f50c5e19ec36086b50db61b1c3568619008a38140f3824501520a5c63d86c500ee1b841319353070619740c693310ec20a4407c86d90eb938160c68b2d806a00c435a92b50ec2035c114d36100ed05ae2fa867b02d608a42a48fe1025a1324336835891a70c2418281b102a11c3633d8d1d063f) (ReplayFast.packedGroup 6 0xe142ad84190f661ed49be872307ae0f4437d84cf07b20f7c78d8f4b1e861fd626083c28ab73d340498f47011e3ce428e855b132226222adc69501263d1c0468efd005e006c21884371e860f0495983c4846f16744598093011a020c048808f1eb6557c5a78f090ab6311411b8efd1e7e3d347a3826d08d60e147a4807f80c6038c03f4721a6fa0f422adcf09083e213c2ad87f50122024c7ca808d1e0a00bc00d942f07861c847c847f5883e213c049808d005e006c04783391dfe3d74a1783c31eb21c8622888f5128d156e20f884f005e006ca1783c311ea246220fc0d1019e378c2b342378d2a557c7538b4f1e121674046802b0122023c11b8f151ec23e5c19c841f0f424cb46e8817d030607f479a441f81263f4c1c28465005e006c1e883d907be156c7e042378d2a1674049802f00360244047846b09aa08dc7ae8f950672107c1eb83d507020f647dd855ba13e0f0a20fc08f01263d7404687a1265a37440be9077083d08de2ce808d011e1fd43d0932d046e3d7c77f833902061d3211bc7f50f4a1c8493f84d508d60694048808f1eae040c28e8735046e0d3c2ad4f5f8b3a1fd49be846b034a018c041808f04da13649c280e31ebd3c260498fb1011a3c2434a802f003650bc84f83c311ea3eb42288947886e251a26cc19f0206135426c87f4aabf1a54a1ad2a706524bb600d802d03d93f1646586cd11613dfe2eb85dd1e8b3d144d84e4d9c9a26527adc9951c9a231c2ee8f45aac2255211bc091011e3d5c79f8f970fea08dc3a64e4d9c9a26c24c8c093011e14ce29c8532918725c44ca8093005e006c4b383c50732104c7dd48bd878a102a459c8b3117a230a487c0cf25d9230e4d480911f26024c7e285eb1f9e265406886291d0255844b3956312aa0e547dc48bd8d2a4a9c00d802d1322213401682051efe023c7ad80911f26033c015814f06ba3d147d78339286922ce4389565118622f42e285c32ac222ca45ed55f003600b445e82071efe07d44878991865207b2461c9910b8a16fc46149919322172c45e5565932a17144635563805e006c4b383c50826213c4c45561805e006c740840f2a46102aaafd2a701a200b434c862d041255767e785a11efd381e0488f9301263f147e785eb1352381c4cd555b8bf6166aaacc5f91141108e211855f0a5d553633d867f2a9955466d395511dd1094e129938eaaaf06740df555582ce0df2aa7c6cd15a92fd6aa78bf4aaa70c844f9555187ce3b62aa7c39917e1553612c81e89017195415e41d383a6202aaa5d31f0fad55263648b0caa8f0cdc75455459a9a5302aa1c6cd14d5550651286cb145154fe9cf8876aa7b4c7c3ca50ed81c6530421a90ecaa7703a44805539886a20d26a4c6cd1a9154de35e8572aa6b286c4e7811b152952f602294bcaa671a7418653d18d264f42a98d19b22060b6c8f0552f820e22d25c8c67d172154b6189952b854e353aa94c343067522fe00f88beaa4f00d4102547fa8fe00daa92c1f5055a0b7a5d8cbb1197608b462d5523878a14441e05521833e068c88f551f80ba017c0318f449e77067c0cb8f3aaa3b19f435a853b0d814dde07d819926ed546e35f8260a75f011c9d7551984520e1c03b55179ca61504282951380ae130a26bd2930912135aa5cc34f055a0cea72ec48f1cb9449e23a8628a03352e480c8183224d53ee2a484c8a973061480c523b830a05fc80a4c259982316c1a78c24a443037403951b5833603b43854c77867231da8d6c69303ea52e2895c3950b15427e28992a0a12340b48d9921f0b4e48ea816d02d235a167c8da502d8b461684910501da03a060c0bf902ca03b40740c2912aa0f741ec7fd5029a0523fba845d0012116060484f507ba13606048425029a0f606048485019a05205fc80c45d3a14640140c0908c8b8f171c2e94d5d830a060c89a45d3a9f62e145cb85bf1719171e6ae85d31706171c5c045d38b82174c5c54d5d8b9e176c2f08d5ca6e3012c9b854fba9f6358c2e58d5ea9f717142eb8d6ea9eb17746b14e9d9d3a0362a75c20f20915296166837ca563087403a5077859a1fc283ad3ad02612eee105820705e20742300c3a90c011f1601783c08eaf1b24560442b820605020e0d27b188d02562a087c501290486238852d0e49025606f94f517760254604842b0082129c1b394eb20ee1d5c72989cf0382276c396870f023e048407f90d30a22272483a89bea1a715042b947579ca60d9c2a084a70a264ab42b6875729f23ce40cb80fd294941de253836701be10ac02080951812394c5dd8541139e070439693bd0e1e53f4037811f024203fc83a89db0a2615ca83ac4fb0d0e179419086a925620af2215d4f51ca62eec2a085730a22144ca8990d3012a302401d842b032e0664a7d92ef20ea41da215c42b13b61794a8ad0df07ce4352869c54129ea2eec2b985110a26434ca89c09518122bfe57f8afcaa2311c4392550daa1a41e2a87c9db0d922772a86d0e509aa43523abc5410ead542e1ff83eb22291d5e2b68757098954261e080330261541e06a8608aa0b1b245405503865a4982a80c4d30a0153f601d8070a9e3134c5394bbba9ea150433e85730a22144c26094f12a0653f467e85f90bee2eec04c8cd2a9fb19f42a094f50ae6144426095030ade06140c0817d29f606bca8085fd0bfe53f2a80d4f50a82))) (q (ReplayFast.packedGroup 6 0x46048bf851d123e24cc1a2890a897707f401180cf01a2031c74e8217046e2d3c0478363188a0174049808d010612ec8a0913f202a43ac89d846707da037426a826d270e530225dcb4f03fa033c1b18217004603440638e9d0126156c8d090f7233e147426a83ed12920d5c4ba4237819e0d8c048808f2306468c2ad91448463008c06780d1018e3a740fe80930056023c75392a70d2e22cc0ab85670c5a08c410b821f233243d48c99139232246742cf84d88463033c06885670056055c1b18023018e3a7445888ad119622bc45c88b7068a32320fed0e91d19057600d802d121e07b20adce651256231c4d48095043e087410b802d02b6081c102815d23a2180c3d981fd11ce08b412487530e9e1dac3bf875526c617bc47f8655064e08be19d834306ed07f60688e470c510576463809500d63dfc4ca415b913a025411b815d045e056c046802b0122023c89b9037030607f4853422f81260234015808f208645040c181fd215d0576046802b011e410489f818303fa42b20adc095046e033c046808f07da056c81c901506722ebc81e415b870a1194118822d045e017404180dd0076056c3ec808f086a450a0adc15b02ba1dda11bc05d012602340418091011e464c81d9139232245f406e803b02b605742328385045e08c43bb4095812a12ec27382370bea21c2460ce470f6508de25d802d040e08dc046802b0036023c4968699162a4c7484f92a7065204dc460818b128e223a460c8c1133a178c4a648c3923e08b44c0487181a218b432244e7897608dc2738699162a4e245bb8871003600ac098802d040e251c98e888e8f97249445785d1263a2462273c095018e08dc25d87cb11860a740f08337012a26a4463823709761f2c4618941018e0a740f088ff063a139c4cf802d040e0344049895523d617ac31691f092ab03442cf85a30c5a46724a3c08d011e3c0484989129273060c81244e78976267c0168207018e0234048808f09ce206c71d818b1139230e25d899f135200b410380c700360244723892b11ce08b493484e68f97031c15190e9125912ee11b8095018e474446184bb054643a443e44bb812a08dc8e888c304ee2c5433d80c70036024401685f522ca0e4449c829d03ce43a419382af1352239c49582cf045a092408c86ad0ea61b045ee87cb0976121c25a89709273025411b8b151c8e1ecc0f091650afa1f5434e859d01a2024c0468083005e00ac00d8091011e4a9c17482e504522f749b98b77026e21247948efb1e463cb47978f1d1e6206841368465070a01fa461cb15011a024446185f504c2006c048802d03ce4f7c4d488c71256239c1168f8b04fa086c4a083271f19230e0688628846f025411b80d1019e008c0638e9d20561a5446144e79f26168c7ba4237812a2c5406882370c5a139c703492d9d6626c2490c9b10d9626f2489d01f20f5243e0468091121d139e068862d005a0824aae85a309cd24462be88958d2a2f542dc488f910a22542e8888e921f17f41304905a316168c8ea47b38f662502461c9bd1d1a4c82459c093011e199c3dac5390a691bee37d89a2812b2c5404a47b38d9a26f204ac7b3012a1ed4461899e8f6b1ecc04a88b30b461ed42e185bf1e8a230e34c94348f6b033c0168995133224848748361126a0d241038f7a8f67025411b88b28df71b3449c44e781a218b4273455b8672245c482834b1259139e016820901263e0404884ff1f12167c4cd4237805a08240678365046e244c4cd89ad124e168c1a78f7a846f2d3c016820901a20244316823709ce13fc2d1891113460d3c49244ff9eea17ac7c444e79f1e17ac7db4237805a08240498fb11e8e3e0481682db122102560678237012a1a741b24095812a139c11b890f09fd139e0689094812b1bec2738095027a08dc45980cf0ab619c427983650f6643a41b047b3812626244d4897b09aa3f4c2098e8112cd156e2dc8237121e156a37dc2370126023c29c85350cce19c42dc890f09fe156eab092a7132a231c2ee895489ff4a9c72640958b3a22cc049808d005e006c047855b012a3bf47a384e70a36213c29c85350cce19c42d984ff1e860f0cab0912689ff0e1423283df086e3b541e844e7812a22cc06880cf005e006c2b3841f0d36139c27f850b078623d44aa44ff932a251c46144e7892614142774095846e167445980cf011a00bc00d86fb099a139c27187b3083e26544c487b5128e230c25384c307820f6427f8f131ee202541b044ff8126023404784ff0fae1e8c98f872d07aa530406080b91eba3c3c4be8f6c928f3a044d885d5081e2552461c971132a22cc017801b078a259c206839912aa0fa47df47b58a86150446189a88f67023c09d46fb81a2033c049802b011e055c2b382fb0a724f4c3ea455b846e024c048808f0ab63d5c7ca8f3f1f2e14743d9455b846e024c046808f0ab61ecc37d8f0f1dfe147478a46fb846e22cc06780930056023c37d8f5d1fa611ac0d1814f0b3a024c04182d105d60bec7d28f81042a09ac40880e31fa11bee11b86fb0f67033c015814f0126023c34e82eb05f61f543388537254e262237dc59d1166033c015808f0df61e9c96d87b3029d1bee1c284650b3a033c01586fa8f670b4417d86211eaa14747c246fb95de0f5a2adc59d1166024c046802f0036023c79c8efd1e9a3d1c28e846b0346) (q (ReplayFast.packedGroup 6 0xd2460948b190b24e54536485990b2290a409cc17102521264248aa2915b522c66d48a7829a1a7c276416d8a7e05b21b8c48f06e122366f290ca904b209486b84371ffd209621c84331ff9009e33c867f052e0cdc01388a71c7d009e01388930cfa19fc14b88ad05a22234a7182970cfe19e445682d1214a0cc46f482451162370c449882511823822412c1850082066441248b1852e22b41688027116122b60138297111622b402588c38cf619fc0e381ec915b22b444988c1aa6e1af4a0f856e917306642698144916f117c1f18482915b22b433c867f052e0cdc01388930cb6198433c867d0cfe0a5c1228309214a22346e18e09184e538c6f448ad804e196c3308297115a0c24458c233111922b633f8679052e0cda1aec08906b9229e33c867f052e4dea44cc39909124f2a444c0590789221633c867f066e4dec6e147f3809e04e2013c297004e039406e93ff1b6d009e44288ad0cf619f414b8245004e3b0c9ff80591b9e22248a58e1c804f22b4449867d0cfe091412c80271c8a371c3f9817d030a4a246f7402791121af433d86790cfa19fc14b85f900b20f1422a88a70cf619fc02c81ed038e009c33e8889078a10c444982450c5e22c49448e1d1b5a00f403886f30e6e200c23f88991ba603046d992770a3649f2458c67b0cfa22241e284310d7a09140be818f0fe636ec44c87c1277a01d410b8dd6913318bc401847f1ba6116c0d78898915f015c09c48ad84b20a5c456803f0722224c35e867d0cfe17e43178459115e373c1f9888900e21bcc39b88031ba622c423a88b31b96109c28d852d1b66063c0cb927d251236b2459c43329a922c66ec8463274211fc2198dca915f224c1228885007e19f433f80710fe61bac0be8185273e4a245dc8df4915b19e433f88a7866e4dec71f48998cf619fc97694cc912719fc33d92ba912319e433f833726f637a2447c0e907f6120c9fa8070911b19e433f8331214a363a443d3fd08fd221614c83d9110a221c7748ec31d9e0fb40408d9e910f19e433f8297066e221c1fb82970cf219fc9bd8ea8910f0a5c443888b8cf219fc19b937b1b1d222601a8021181d221e1ec8299017922161ec888507e20fcc3818da6910b0f6444282852aa20f941fe8d98910b17e41ec8299110a0f6476583fd017a3652442c6bd0cf619f41de805908aa0e1c1e148799b7a114c43ac013079d21c643888751e0e08447814875842e087481c4871a0a253ac78b4869841a33b48e74529835e14a49864859997e28b2404c8091ece3dca424cd771451072e0e581e8846f3c9411b8f37041e42ca11bc23704223c82421d4730d9a51c2419c34b19e120be6198c79068a32a23eccc7d186e0d1465647cb95021ece3668a588ed70c4c4f4474587ce0f6c7e1452781ea0202220c4410a4e5442299c9e70d9a27f225dcfd907da489220fc49326b50646096854903210d4636489ac80ff1b3c4db4023897601fc00d808d005a008c01783510a8a20ca1a8cb7700ff0d44299807f0d92240a1a8c07f06a2107c368876b111a1d1471d476ba99e3a323a2c9170e8a078449e822d11a11d1648b876b0e8a08b449e435180fe0d44368876b0eef006c01681ea8ed701fc72388b10bb624d23a2c07f11b2176c453455b845a1dda1a8ce810a6600ac00d835102621d121a8c3510bea3a040f0876b0f66224444c84130122024c0f088871132222c1168e770bea156a3d9c093011e1ecc50188df119e104c0af8e2f0ab51ece049808d0f661f2c04c87d9124e104c6e6855a8fb3023c0af822d14a2156a3e5c91b045a25823d9c091011e1ddc48d815f1c42156a3bbc093011a02440478099209a405c209815f124d1dae04680911126256c46a8099118636fc2adc5411c4d0d46740801b005604cc421855b06a11d16479888911e223e420983508df720bc845455b90d22164209887486a3024c046808f06a2156c8978185204117a628885728ab7024c046808f06a2421a299c4bb00fe0aec00d802d03ce391c4a2451f8762360445d451d8f1a4cd2273c91f1236104c49344d98a224a1a25dc07f1cde01fc2f08878883f213c011808d005e00ac00d802d026604dc29f883286e3104c9e6851e86bb09b49424237842e08748544231918224820fec5ff24a507e62fa948882bb19a433985b282b700ec2f492210e8a1bca04ac3ed06e101fe04a8039018e0234015801b005a023c0ad81fd03f21a641188217043e08dc9ef815d205e228495392a103da2ddc098807f06ba2124814884286bb08c410b81f90d3207f4063823727be0574953803916ee006c0158131043e40bc45092a1005a02340f6807f06ba40ac3e5808f109e1454447891302be0fb44a4435d9c92210a03fc01b00562ddc09884f5018e0a8c049808d010600b4047820705de0ba42ce9165072212fc424835d1c6a107c7f5908721024224842907308ca0e140d2826d00fd107e71a8339011a384c421435d923a25dc477423783f21a649c4801b005a079a118c1fd1f8907e611b88af046e07f4118841f110a22b445880cf068a0d740fc8e32883f07e42a28190846f07f40118093005a023c11b841f09761bec92587050ad214d225dc59d0b8a17442e5841f11660344316931d12964d5c4a842378126023c29981fd0046033c06880c71d3a085c11b83630126024404784bb226e) (ReplayFast.packedGroup 6 0x1d3604381a30e7b5254408473b805605a411587239fde0716622900482d305547fb822b1fde07140b446f78d96155a0e2c9191fe6059c77d821328463fd20b4cffb1ffe08ac7f78c2523ca3fc422d81551fee01840868feb010e02dc0068169200e11d480181a327c64b6ca4a86f682d3071422d810d1fd602dc00e873b0b4e1cf448e87a9034605a4801838508e23ff20b4c45b019a0f443ed8efb07b201ea0aac10d1fd603e4018815511c21c8c0b4847508e61d34801416991c21c8c612810d1fd608ac7f7802b006226c42ce8ffb200a31141eb81a1016e03e40198339123a05a4232851b26823ff2622c00d0422085c7f989471df526c631681548e9b3ff43a6833907ad25469a084290a7a14c2470cc25021a3fac0d0822b1fde018404380b712aa0f220aacc2502a90f5e1218ff082ab401c0868feb034208ac7f78061010e02dc3d6938526fa05542668ffb07ae23847fc83d92766254477d4155821a3fac04380b7034208ac7f780610f5a4f8c96d894b04563fbc018800d04863fc431082d102a908ae0868feb010e044408780b71b5e36b44d882d105f60bbc7fb8ff503423fec0318c131846401ca07846d1fe230949f1822b0e260dac7f64c25902a3ffa609c031040d26c60188204816f304c05b900704de503c7f840b7982603e401880b708ea11cc7ff8ffb20063ff4612820905a2310c4d88fe909aa225c94094c0936300c46098c25041236bc6d6811106020bec7fb81d51361310e1f389171df5309605b859d08e63ff423a90031ff6304c07c8031001a090c7f8826d1fee0d9445282d1103b23dc7f440b79826030c05b8033003a00940158031001a36bc6d682431fe2098c1368ff31fee251c77d82070b3a16bc8028ffb26a62f547fa82d118520bec49a821f022a3fa4003881d1fd5308e2d78ccc982f128c2b34c139fde09ac8f28ff0982300340a844f1833a13c25d7c1991fd926c61368ff0801706949de805f102a24cc7f886e9263e002c009879f04e2099c7f78ff302ce3bec5d78e0a8527069402f881517d626c437493bd263e4cbc09f80131ff6117c3ed89330b3a0a4a4d8c815136201c25f5c1a5000e000c09f871b177e1ea45d7c59d0fb63fea4b0cffb12c2167c80249619ff60e0422f83d907a24df43e0896110052dde0498471001a251c2054b4f923e401258fc45d08f92bbe0068a5186e60d8a501c0e500e108d6137823488a7114c1e749b7801a09a44a38ff293630ff4802400d801a3fea4cfc6d3100520ae39b847c902b03b47f6400d902a3fbc0068fe903623fdc1388fff1fda03b44158efb07ce117c4d8880d133b085c802482b9056267a4ccc3db15ed20ae7ff845f001a3fa40d58feb010e065440a8fef00c23fb407681b11fee09c49c2937d0366400c06b83d909e218bc4159001099e0f54470859d0c56401a006cfff08be20547f781951fda03b400684d5200606d40d78ff71fd6371413882db133920ae1ec8405200a20ac7fc400d9ffe3fb4076845f102a3fbc030819501961fbc77d800d1fee06b47f58087136226649c2937d07aa0f6405e499993623ffc7f6845f01da20547f780d704e609948038ff3136e0f641ea937d0f82266424149b79ffe3fb422f80ed0fde1c0c77d49b1902a24847f7400d9ffe3fb422f80ed102a3fbc13889210019267e06580bc92eb03947f64815902a071c4ba4995a8423fc240ac995019620524cad0051df6087c7fa8bd505de26524bac207200a3fec10282d10b3a065406588151df60fb44d8900308d625d47f484d5133e4a040a2497583620bbc7fb8fed1fea03941b580750dde1c644ba8ffe936306cc4cacfe9132a3fb24d1c5410991267e26a83d4933b021c94249959df603945ea8bbf05a216747fd83ed132a400c0d78feb0e221c6c93f87a90dde01c400387db1ffd266e99787111fd526663178628932b039426a846b0fde3ffa4c8c2d10409055e0d88156926b0ba449a8ff49303085c5f5497b88e2400a4bac0e92aad25863199004828f0e141e8400d834a017c16d800d270a4ed49e0801104010036005800d028d09fe234827e92b718f47ff49559ffe117c7fd487386e621ca4a8c3ed200913c623084f0929b192c35f85729297168480249498e063fca4a3c06501ea03624a2cc09297d24f60cd82670f3d24d61f6821f07a2353403a4933811209b49c2492d843e4012493c8211b6924960d98150922f0f6c7fc804d122d24862d1900480e703a4039491f81de18f4241491d81124bda48dcda11fd524661089004922f0f645e3490f81d63fb23d6c4631ffd1d960ce8fec8bcf0a4480242939c163fc2148c45f00c60f943b285e70526086c1088ff51fde4d4c7f68ff703360a446d4800f1e650a463b285e70526086c7fa8fed04223fbc9a98ff7033618ec07782690522091422f806326fa4e14044823b1fe1179e2f3821b04223fd47f793531fda0db47fb45e78c7603bc1f2845f0bce1f0424145e78c76167c1f287ad0da2179a3b2c3e50c7603bc22f8b1f0ec9242e0d8815509c640041f490049207117c7ff48f9832e3fb21ebc5a7070211b41eb48f38146064a478c8f11f7e0f9c90948f187b60f847eb48efa55e237e02a813291b3406471448d5984a32441a28c4891a3310c65c83451915232e4658c23069e3162465c34b06923042460cc250696)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d2039cbaf1fd1000e80280030b3a056400185a31ff5000e0268efb000601a44228fee8007008c0268efb002a00346d78dad0006085c10f8fef1fea52145ea81c705e2116c1728975124e3fe45ec8ffa8007000c8038023001a01cc7f7822b01b101ce05b80031ff605747ff804d1df60fb401180151b5e36b45ea81c70d3a249c7fc8169007e1ea43798072816f02dc0ac415583a2081a05bc003200e013477d8273016e3fec2368154845709cc0268efb08b630947fd815587da2032001c023009a3bec0068fff01b220541fe84731ff63ff4a3c87a90de6000c5df81551fdd05665df8fee8007008c7ff804d1df611cc7fe8ffb28f21ea4379847520060ff440a81551fde16c4038804d1df600546d78dad000600fc7fc8bd5038e249c16882f9103905560268efb042e01d2026c1550b3a01340ac86231fe505667ff804d02aa16747fd822b200e40140118065001a117c1f280d908e605647fe87c1070a1c82026c5e71fde401407a8ff31ffe3fec1f2845f02aa16740328015123e1f049be83d102d20e147fc8ffd009a071c41f45e79ff640147ff80f51fe603340118c450c1505567fd900500462efc7f78155019a03d46228ff30c163ffa0aacffb200a2efc7f785a30456401c0118fed00ca003438581551fe6179c7ff80d91ffa117c1f28475070a400c1e8925d100505567f7900500460194006821101b205547ff470b9ff640145df8fef0b46188c4ad8ff28c473fec1159007200a008c00685e71ffe3ff440a845f07ca0e141e8937d0f8211f46f2804d24d108ae802822b0b3e3fea115c22b1ffd0a46134938484573fec80282911fe61c0c11590011ff640141488ff307ca18cc40a8fed080a3fe40b4896126fa400c3e08b770e7508ae311886f1ff640141f28633102a11b40318023116e1f0439b937d07a20f541c284cf09a63ff48018fe9045611c44db870a8c473fec80282911fe603d41f28633102a11b43018023001a16dca4286230e7a3fe42029001116e1f049be83d107aa0e14267897b1ff91cf67fd86030b6e188c8028023001a0a447f980f5290a0f9431988151fda05a44b0937d20061f04238873b91663ff2311d00505222522305c26508be0f942d1891f0f824df49e08ad68403117c0cc83e309a60804007887884030f8c10045e788e6251a1ebc015182108ae7f6819d032e400c4a28fea84030664269845283ff012c5e3416988be0f6c414415988be245c5a741559ff63fbc132881508b6179c80384752006310c3b289210c15044e16882ef05d23fa41498ff6816f25d477d4025840a3fec10383810b3a40147ff881508be24d200acffb12063fb40b48c25002a05547f480b701f24c3a00acc2502aa3fa45d784cd004a05547f481131fde005416b8ff505a208047fb8ffb001a24840ac8919045505660898fef02b23fac0aa8fe900be02dc018891d1fe209046d09421048a0d9c96c8ff2802b3fec26681131fde07fc00a900284033fec0aa8fe9099a044c7f781ff20060b6c00ac015200e05a423a8921016e044c7f7802b038a204200ac1131fde3fec0aa8fe900be02dc2d38025270a20449be93c1123208047f9801507a23ffc1f381671df500960ff900302b23fac012802b001a022c7fe84710a5a356406c41139ffe30940ac8feb022a044c0aa8fe9016e03e40188daf1b5a0f5c77d8fed0332188c8038c2302d2082416892848c473fec802816705223fca1ebc1551fd23ffc61280b701f200c41eb8baf0c450f5e7fd83e703fe400c0ac8feb0066022c0008ffd00e211c429684270de610c441541ff82d230940aa8fe9034e3fec26a80b701f236f20b4c03101120f5a0accffb120607fc7fb800d292a021c0ac8fef02aa3fa40cf81691fe6243c39d859d016e246440841ff82d23fcc0ac8fef02aa3fa416d81fe82d305647f781551fd2067c0438ffb016e03e4015800d184a05a44a38efb1ffe031422f8ff51afe4a1480182d105b621cc7fb416982d2401c0aa8fe9033e021c7fd805f016e116c23984750e163ff48018fff0f521d3239dc169200e05547f4819f010e3fec02f80b71fe6243c39e870b0f521cec23984751ffa400c7ff874d870a135462183ce8e7700340b490070056009439d473d82d2401c012802b001a116c39dc74b01b107fe487803112aa07fc1eb43538a3635620b4cc251ff60d4c0b48ff286a705547f481591fde0d4c16b8ff505b63fdc39d8aee86a73fec23683528e773fec23681551fd2067c04380b701f20b44612928482b30564609435382aa3fa40cf8087016e03e494241ff82aa3fa4043805f06720d4c7f641599ff6240c0aa81590e7630942d78fe9033e021c7fd805f016e03e4019801d004a00ac018800d1b5e36b41e4927f03fe225c39a9003099a11d42b384a31852081239dd46b02ba16cc3388116845729447f941ff806226420b4c5e71ffd05567f681ff200e1eb40868feb032e08ac7f781ff200e252c1158fef021a3fac04380b700560094006816901b2036c39d81550e7a3fda0ffc73b00560094006816901b2036c0aa8ff704563fbc088810d016e00cc31686290b3a18bc7fd90050e9a3ff44a88429086252c47ff82d108be0f9423f882703fd1d3639d802b004a00340b480d901b605547fb822b1fde04347f580b708ca1d3480188f9010e204430582d11215) (q (ReplayFast.packedGroup 6 0x182a100c0ed040122de07688b68e8b0f943a2441f8cfa107a650c3172359039e07392b082df00c40b741a18a22516a04dc1a10135323e23291e28e17150c385499988be266221dc69b08753236025828e98fb151ca084c59a652521a211c5390845314e046943096f717dc5bd4c4981ba53f2622c69b29a5310e267900c98730214a794c258926545a60fc1ab25b9304e331866b0b72189a608c02f1bf90c7e157831e97d711ac6bf4baf856e528a0b7c01d02dd09fe030827e973319fc68e4b918d6a3b7a5c0c69f28e925164a2946096ef0c646294b6b8bb234ca5a7c055255525f606f897c8857067c215406f84b201ba577c053070e11141e04aed8a5a49da478c6252621073e0e788f107d60f8c1ee8fbc839f073c57683f507de3f1a576d20d07f63ee20e7c1cf241d2b5e2438671277e12ba54dc5f9172129463499524936f0a6c1e3490f852e243a4d8c369049d267605180f692eb25d4600499b82324fc24cac57727a126462a085130ad925fe1cc8975254925ee33e8d8692eb39043e645a98aee170c2d449618a8615ca0e7c1cf2445256e08d84b692ab25546b786151ae92556303860d1ad5254e6b98d7b0c0a35e220dc1b105f6106a4a5c585048525261d69146928b251427d9466928b29c427c8a728feb015c3fa49358afa4d6a496c05709824a4409b492182aa0c2248ec51324c11f8e20987e30bd913a62498c8f0986015c1e0803307160e1c27484ef03664ba40a7900900ee238a386c2af0e19246e0798aec9233117c23f473380860e6c399809c90171fe43b4858d9016163248bc5490325243e0f481ed0bf2506a479c317142d19062ed831b1471006623a81b50a8a063c0478c9d0326041c00c88f30c8219fc33e9127253a538c07b4641836a0d9400c88f3036a15140c78c9d0326041c966808f08ea14ac48186c10d3a190433b82e3283a449a485c6c9173123863658b9a803315140c78c9d032606d400c90e906c90066966854508ea4be400c837d11c218a200cc5450032041c0da830f12a60d9419385e9026d240e23a862c8c8343bc5e480490c8203da480ca590da71b4c53e47ef88be1fba47cc199037523ce7328b0091c3190436048db89c653e2458c673056e0ad47629146912f0aa4980429188e20a42439c17302f206bc297486f9f7a10d47dd48599d5e443a422c057229e0f0a415ca2f062e296200fc01f006204ca414c05715c9209e1668dda8a03275454d811b1441030608d8976817314043eb87a3263e1cb41e780c1017206ea40ec46b099e0f3caa58500902b09b4138915690230d141a78ca0901b539c46d883a8f0b0e649e545ef82163b820e9d52503a64f4219dc5ef0f0a0cea3d8c2af0aaa4d9a3d6c5f92a391d9608381748e9b013c056473d96d2176c674473b8946128492a4723981a307a390c7210b7e17245b0472196c617545c0416d8ac205b2385c65b0cc6498a2c7c58f05890e3e1c7842c8de3151c9ed46238bee49422f3c5f91871162e1cc858a87730ee475f458f9cf2163a21dc5830b650b6e172820326a65464a498926852747848e1833922910a461c3934084df17e4325422b8cce19d418341fb8cf6425a0e8d2fb0af61ec20e7c8f107e63f220e2c413087639720acc06907ad044e08d9033096d03268dd82db2239030e11694b8817f08b48e440bb82ce192a05bc5ff1cfd01ce3398665060901be0798051015e494c9cb404d820e5312012c0eb0521005642c88b106960d3c522400d81da2daa005cbd5038e2efc14e82a129c2459402c94cf03cd001607294ba8007000c16880b717aa3fba001c0b71fde05647f4804d1df6001400180db002a00340058ff304c6099c7f88ff71ff640140e783ed256202ec4cd86e8801702dc7f7800500060324063804d1df600546d78dad177e002c7fb806f1fe209bc8038bd5038e16c417a802480df02dc7f781cf2819002e0018fff016e3fbc03981591fd2013477d8005018602fc06d8beb00de1ba4005924c817737fc12092b50a7e23ca05bc00504ca3fcc135899480e7000c06680c70e46013477d8fff17aa044c4968ff4800b255400180c9018e013477d80151b5e36b40e880051fde2f5417a82fd038e00961eb80251ff100160ac8fe90006036c05b8367000a1bbc38c92751fd900160e2800301b6013477d806f00e6000400240b7838a07440ac8fe901762ebc002407382b201ca002c0b71fe607140ac8fe90006036c0268efb00ba1e7c9c2932b260a1ba49e0800500ea07ec1e68ffa817705647f4800301b6013477d808701763fac4bf86f0816f07140e881591fd2000c06d804d1df63fb40cc80c50de23fd41688373016e021c48d40b782b23fa40018fed03323ffc06d804d1df601743cf86e9016d071600180cd018e07120e8c1591fd2000c06d804d1df63fdc0d2822b03a23fba115cbd51fee08ac7f782931ffd0f5e0e389268527013477d81591fd20b44149422b82b23fa47fb81a50006036c0268efb03a32674896415982b207447f741599ff6056498f8fff07ae13340268efb07ce117c49083d483a3056498f8fff07ae13340268efb177e16747fd89551bb905661eb8003009a3bec0ac8fef177e1a6c3748fff01b6032406380151b5e36b44808ff917aa071c17c892682b31ba40268efb133a000c7ff80db009a3bec05bcffb07ce) (ReplayFast.packedGroup 6 0xc1c1eb828f03da19c4166951b098a09842ff82dc828f071c16781ec82871a74739927905b608aa088c04b24d203345ea869d1186071c03288a51b960be4a8c83d702222f7495781ec82072e5c59a828316b9020e0e3804b00ca040c0a180832236372c0a39153011e043476281ed255e08120a3c04b22ea2294903819b1b9647d41b590df038e051c1199068828f05fc07e80df00824bac16c81b88107050c081804b1186071c03281670476081c2d88bd501060a3c0f68245048e095415d82af24d24cf404892af124e308c06d8dcb022a41e487890130082060a041d40f162a020a077c0c724d1020e2cc83a304762f540e382070b5e059c17e83d90206050c041804b1186019461b8ec501de22940888077185103be76283a3040e16bc2ce845f00c60f6470c9119220243f49c58db5033e022c0a380ef04c643c49be9385032a5484180c4750acd08ee0e3823a85fb071c0bd823b84760812100c387040108ee0e3823b040d08061d6842882f70e1c0258065038e20fc04988c3040e16c423985af17aa4d94614948b09461cba041c04b1186019491390d5222a22946e59171240a47bc076819b06d606fc39587310e324e7c39b808301ea002c12c8245119a4182041d17101da2f5418082f903363b6c0e394f723a6099c0bd9231040e308c088878707ae487c041883d08ba0f220bdc4632689050e5ea817b22ea071c103817b080a0f642ce820108be050c38d87a907aa134c8bb414385a205ec0818405214645dc07d84d3028508060bd9170833f0e8c0478ec5022a30a20bdd40f02ce2efc1ec8405033e2f5411d869d0b3a0b44081804b1186071c03282fd191a30ec1d682af24d24cf4063892701f236cc0bd9353255d05ee07681991b9a05ec940820085fb2f545df823b0096091c2cc82fd24d1080610091c5240a487c22e835c8403117c10042fd81e20982123cbbf0d3a012c46181c700ca07b4157926904664cf406382611042308c2ff9249078908ee34e8103080a012c8e88dcf0b660a3c35f85ff0ce2160c26283c4833f071c102810321be0b440b3823320d2309c122823b048d040e202819f17aa0bf409e88b9020648f491384d3020e454c775810b056e071c025823320d22efc0c08e7317ba273c09181ec820722e408380f9033e0bf40cc8bd505a210141ec813f269e1cb4081915112fa08cc830410381f20664168813f0e361ea4076810b020e0adc02588c3038e117c103859d07aa0f44269800f1de2040c611924502ce09a48ec48b985fa2f54168819f080a0f640e380650f0e24f435a8eeb1db601dc6aa845f040e167445c493d97aa012c49e9268917308043d2927f11721c448aa420187aa051c26992368207066422f8201250a040c8aa493d8096230c0e38065018e375c6e842fd97aa012c46181c700ca0bf449e87bb020a0c040b380c71d22374249ec16722010bf65ea819f07b2012c46181c700ca03ac49e8dd91c32446c88a910b08be018c9a9820705fa0bd4881859d06de2554083810b21e22f746118087032e0a3c890824504d24cea4aac0631c3203ac3c389272232023c048814721e243f49be819712a9376602588c300ca0bec3dd810505f20c0475d80c707ad24f65ea804b118601941a1893d0f76041417c8301018e0334a8c83d6927b2f5402588c3038e019470c9115127a311c40d8bbf05e20b942be80c702120f5a49ed11b033e2f5402588c3038e0194031845f127a375e34e8bbe9ba704149f78150927b0db40cd834301d6386497881091ba206fc041893d0e51067e8b8917508be10148bb8e510096230c0e3806502ce2f54934823322c60b4406380db206a2efc042869d1ba203e415b8105020e042c87991351846134c0cf917b04d24ed26e8c9271d8a0b2c0f64dcfa3a2071c025828f02ce08cc12182609b9b431487090df21aa42dc13382009b970bbc5ea4dc7a2f645c42d391609a9714e46a54dc5897a49ba225c44b18b9370e26081349b7f3d3c7f14dbb9e763d4c0cc8f389b6f13e454f4db580d200dc103820509462f726d9c473040e1c942518c229b5f11cc2144c3d8946045a5dcc999187a2ee25e2c09124e106b60d68bc4906f19f441b41a7833a069c8794dad85ae442a6d0c9d902362892123d1c720d2091c8eb498b83620ddc984418381fa060c4c5453f8316064c29f8d549b334a0421549558112098c9c2495392aa254a6c0c5430c9611540798d809aef17f46bb81db1d89162e1cc92c50b15363e0d78471256e00cc9b04d8188aa38ac2274cc58b8a33123f1c11b09120e6438a47ab891e057c3f1440189ee4a543d584009aff33342bb92e69af711cc3924ccd8b8615dc8954ca1999a38c46504c6d906631b23e2c01b0f8926e636686d11371229e2b288a69aef35dc2cd4d798296045a6bbc1e3190535d60ed93a69ad7057c245833c8a4335ac396433d8a420cf26b7c40f2849026e0c1809a9ad74d3c21548afa52222ba6a6c0dd1c95287654b811b143934ce2498d849a3b40cc9544cf19542276c08d8a2699db045c8774ccd868a0cf265fc2a91a9d30de33982b7274d21ce4398a6291a309c4136917c8587397c16148cb8aba15ba439c9f3063a287a0eac8cb11a1055e33486610cde19d40ea410f821e055a29ac8730a691a0e3448683186d25f60cb897c9953065c93e460b8422))) (q (ReplayFast.packedGroup 6 0x33e62828d3299df14142b64ced8bee4422673c37718db0d94628c1b51da130b6054854b031d245e2fb925e8997132c05489169837150c45248339be233f2408c833183620cc4088c50906731b41a28833185933961568c83845a320a670c05103d921ee15e876d0f1a21ec9aa4c8d8bf225ea42cc85919c1320e209848f02be34c42924c3d8da2296261dca2f063627a261bc7f70eaa4f62614c493164d309e08b83b9006d12662648499092e077c60bc1d9006d0db67cf836d1ee520f641e92e1086610e478744cb8a92131426584970782014c0c94c1181e60a8a250c2c709412fae1428c0897af07d485948b9917227225e4c5191ddd11be07980b088d31cfc13e88010e8611ba02dc05b08d12f1602d8bc485b3016c16c414780b6051a08ac05b022906e602d81b8969f016c5a74b8580b635da5c1c05b1ae922c602d88b08e77016c39d45ef80b617ba5b0c05b21dd2c9e02d94168f63016c3d84b1580b64a7a493c05b124d1e1e02d8786915b016c4564b1180b630a2580c05b19050a5602d8294907f016c41f431f80b60c7a4dcc05b28f505ae02d816a8e1b016c386497580b6523a4adc05b2915255602d94769297016ca0e494380b63b1249fc05b182124f602d94cc926f016c580493180b64a72497c05b24e5243602d92549213016c92b40d980b6036201bc05b006d241e02d924891db016c92548b982362862454c39914dd22962ff8e2690ff0baca6c487b8c06515a43ccd47289d21c62ff88a090df13d42b944539c72114c400486d8bb617045b148598b9e2d82390c5d70e41215e2fb926490a7016c0949490909704140a8483d90de3c2a404c3e123551ea61c0839a8e8b17ec397c5431c4d1cae2fb88368b7717dc71340d3a092087c78140658a2e4ab202dc5bb00ca0c3c02d80d31d16016c874887a8e3712247434637872e15dc4ba45df84ee093e04c824e80cb21fc9c9851700c916be19686b28a77171489e431d8a7634fa16ad09f0a26199c94342d390120614438405b80b60c3c9c9806500b60c3c9c985af0a2e26e2034c45f079d0196032840e80cf06740dd405b80b626e42d7405b9b061acc069836300d2019c429805b063a0b4c31b82d507da477488342d580d2019c0328f7b05ae3d02169c05b00d2019c03285df05aa0b4c79e83ed21f10c762d780d306c6214c02d871b00d2019448688a9063a21a447681e128291c6e42992a70d2a1a5c43685c30e36177c425471b8c6e48141e689088d0717e471345df868601a4033953105aa0b4c87d45af8bbe16ba31bc06900ce54c46d691a48bbf1b244a145af8b5e034c0348067127e177ca12892f1d2624c431b86950d320d8c49b8907079a477488382d321f118de2d792a7127d177e49f86b30b5f250c18785af284a019428b8d6e8b6315042f445af8d9224fa2aac5550b5e357c2ee8cee8b5f17442e28ce68aab2d9c5c285c3171912062408fdb10ae489a251d18504263e620b1c6730cd219bc33a81630b71128602c8bbc8903486c3a28fcc88df171492344698cfa042425e8b4e800b20e47ea9235243e45cc002911888c745d48348c2721bd114e3ac8248882b1054a2a914d19ca17945c14415882a33e4a7a8b96882b177c8a685d716cd0f5e88f917920de309c87243c98d922b7a1c6c09900050dae231846f08d248ca1aec95b02360b0a04fc09f0901020e04181fe801f21e4007845285fb2c9c58c854f16210b6e067836085b31a7c27792790cda19d40dc428996da34542eb8d0c84af09f41448bd684ab1a1c341423b88ba10d423e809fa7fa027a115c089010a022c82641b9882a51fa0c1c08717d505ee6b386cb1ac5057636486cf1a2d051e35a8677022b128c2508036810704545ea82f91b96012c9348bbf0d3a031c0b380831186071c0328147059e04146e980370456500208acbd5177e1a7404181c7022a4e240a3c04b028d04560258bbf0106071c08a814783da15f4a7441158466012c934816717aa03345df869d045604540e38147048610a4716828f0bfe09820a3c38d0aa904560ae8bd5028e0c9c16682e526a6012c9348bbf019608cc0b38077118637cc6118115181205ca0aecbd5028e0b940259269177e031c0b388c3038e01940bd933d1846057401b94010942060a0aec04b24d22efc0bd80c700ca230c0b3933d17aa051c17282cd02ba30f49c581839ab22f2431b864a82f701940259269018e2efc5ea814705ca0b3497f815d8ce233b20a1ceaf10b2050c807414797aa020c0e381470ce60abca74414797aa2efc34e830700962cbc93441438872445a088c5ff24c9020e02588c3038e0194041802302ce2f541198bbf0d3a060c11583d703722f540259269177e1a740418023118601940e3818302ce08ac1eb8821080a04440a385971b6a4e2c0cf41118106008c0259269177e04445ea869d118601940e3818302ce08ac1eb80cd019608cc20293530286095c0bd857102ba305c611415da3a2057411d828e82f7020c011804b177e04445ea869d00ca071c0b3822b046610140bd8254850701040c290ec84af019402584050106008c0e39249250d0956121815c848f012c0cf926884770b7412b926c845719ac99e85b2837304242be828f03da049c16e85ff129609820cfcd590ae1060e15b82af1d8a07b20aec69d1186071c0ae91d10b66) (q (ReplayFast.packedGroup 6 0x1a9e5a985db1915177e9d188ec8b9b25744b943c9874e07a4a5b8e2d22ca0e441da81e7038e2cfc00585cd258e177c18d83c90d922e7a1e4c3c90d922f0a1e4c3c9054e25b22efc6c9174517362fa85cd0d4e0c6c36486a50bbe2b8c5f98bf717f2192c04c929304ee26c43e645dfa6961db43b783690f22177c58692931625177e0608d010bbe192a353c00b0d921a9c3528c3315d203045f04b3f8d3640aa2e6c6c90d4e1a942e64b378aba33ba58ec6c9163925b635288f5823639821d3cc81074e541241bc1dd120d1cf62ff88368bcb35642b743a7874e320a2ecc57d19210e9e2f2800b0d460e9c2ec81e1066644a46e945d9874e17642f3896c87d30fa47d746258cfa30a204ac09511ea3cac7dc4495a9363e9c1f691ec874f0e9c39e85e5001612542a085f503ba389c1028663205512561d385f522ca1a8c014857d1922002c71086430c4a4dd424a800b1cee1b2459f8adb16a62e545b78b7f166e31145ba4495892a4eb429a4e218bea459407080230afa1a6c7298cef1c42016c2b283652a31397e96583649b0304d400143a7874e37c41d38c838bca242a1d3c3a71ba6179461e495d92ba030496443a7874e5412622c2a719052bae15382c28a6b14e429a43a7874e1cf43518e3b119714643e743a78bce1cf42be869b1c42459402c86a3004600a433d800b1196077472f8147074e0efc5ea8c44874f17d41d393411b01232e2fa92c315d636042a188cb268139de3648b469cbf19fc0b14e4b8afa008c2cd85b904062bea723c67b0b2e391a720c3a72ab504260848132894b4eb496181e7094a49ea206c4f5081a2512714c05100aa064a57dc3a915f532461db955a8bc3241c261400b801632442f094469bef27f46f2c6cb13f134a636489fc9923002c485c6cf12152e0e2fe8b8297a3032c15040738cca19cc33586710cf624840828151036201ca5afc32114492bee2be83bb1bc9002e00588b18bce51723d5c6a326f5173e3648b5f0b9e37da005c00b28b91606368935d15f506de285840e8017002c6fe85f5036e190c301864b04ee008c458851f0cf626dc62f94cf023207747378105024638a472f8e4b0b02375c3319147129213d436083910a721b243d585cf1a5232446b68bd1096e09245c7c3690f991eae5bf8b9516de2e3c5ba8adb16a615ec3d54e29a99e17d462f81dd1cde04144db869d11e2384c1ad8e28801737f42fa81b70c86192c005829d0e9617d4764869d076a079c0e3902a801737f42fa81b70c86002c0fc84750ae2158427a8ed10046147c9d68b01228e0e4435386c90b9a173c56445cd967e2dc456d811316a515862fa864b076a4f1a22ac5390ac1002e4db85f50c96147c764869d275a2eac005902a836f37f42fa86a3036e150422a85cd03c2179c325829900f64dec19b86c712f517366fe85f50c96008c0db80e10a8211544ad8e771c82173273bcdfd1cee06da2e6c29d0ade15cc2828d590d6a12543648bdd0b9939de2fa86430a8235dc9d281f88ac315842b74455803a0eec22a4d778d3a45942be80592746079a22ac0e10cf6008c2cd86710cd619946bb42f985ce2de20dbc6a31bfa00a473b8455190237f42fa8c9322ca15f49488aeb1aa20f1c6fe91d10c4a179c34e902b010619ec0118299127a06dc17a893727d636c20dbc69d205601dc5ee81fb05f214e40bc81b70f9e30f20dbc569036d115633d8db31192115490b82972906188a22ac8c9052e36cc33d91650c4a0e9c3118455045139de3518dfd005239dc64045818bea160410386650ce638d418683c706e64d0ca444e778cf6008c34e916500b239dc01983a707120e1c9618ebd205647443d880830c4a01dc62c92d326160d6c4a54e77a2ca01642be869d0bea19ec01185b915d6256c1018db3119236040a38625272e52ca737c02312862c042cd4e5f83ba317c4db802311621a7c72592691cbb250c20540738b02081c039407980f23a7a728d2f5078d3936041902a9c970c9ca6781051c69392634f924295d72bac8a34e47897219da722d2e504c13906a678127121938ee38183c69c6b2efc1844c818d9217362e68c8088ab17d435c936106c20f1c22a8259261138ce0a883069c631704718496d8da225b2718c6c9198138be6d985f7242e3602715d2992715358629c86c096b332dc2e78b58970f00d401081ea96d70074057486d90da1b245c385cf1ac121b636485c10bb62e3a42ccb6b10da2dac42c4e29855e0c9c1834e218c4a16ca70ed4e11c3337441844e13804603626fec6c91bf9382e29c85728e7b1b2439e4e07926e19220a4c69d060e05247714dffaaa6287a6fec9fd0bb62b026fac67d0cee1ae42624df38cfa1ad424a86769bdf4bd462c4de58cfa241c5884ddd8d76192a49fc021127d37661678d1711dd375e207921d24d1374e3648b5f8da22d7a6e8c2af05d6054408282ce9b9f1b243688cb996be176c65c4d47825e351a6e5cce104c11cf639e85e51b95373601393089b9717645c34db58ce213ca6d9c5f70c8536b6a8984c49aef2d3c2644d758ace3b4227ccab109f22a8a6b7c6250b6d359e08381789ac7052c16c4d5f8aba4c8a6a3c127006d34fe12c894e9a67157c7684d3184061f5268bc10506112ebe5d788d29a1b0d6c06c42c38912046c16184b099fb12745934c9faa0a327a677c54119dd) (ReplayFast.packedGroup 6 0x202640491ae990741141f9903e98fb3c2c78883db1e192e268f48b8889ff13fc7c0448181ca06fa04ac0950901318e88683f318970f848894c4598b20dd2614cc2907e60ff482e4c29a0d20fdc82d4c019faa3e642f58fe6959713dc565943c909b0c9c42645df8ce2199c2ef4bf787ce49025f0c6e30db60f6c36e43b989820e941dc4acb8a26540a24ac4951f5247d41f391ee93030abc1ad8e1c92db0cb4157869906b62efc70c47819a8e0b3a27bc78109ea25146ce832d12da1ac4334869528e60b3c3138edd09ee36e488294f123e113de27b8acb1f5513de3038d270c2a13dc6a247818f0251b44c04bcd96da104c5be471b955e1c6c55f4bc38bc617245c6498195a21e0619690e90f022f0c753862723d247f48f881ff04163eac4c0919c97871e041968ea724c24a9c31386630cd20b3c0ff8055026600cc5e183bf0e8a1fd25e1ceb70c0a181c5644bb58d962b025d1c6cb15612a8e3658aa28f0329f455690e90f022a7a402c68d18051e06244832d15a628fc4fc8ba3269a2ed455e880503c21e0450780c314a52e8e2e88ba2976b1a346018ba39d4e2b125c4cdb919f52b2e1f591f086ab2e245658354972b0b3c02a9266959726941968acb09ea4982565c32d1d4e145c565862723f22b0c3068ace971f47c48ce85a323f92c8e1cb93c318010d565c483551349260e24a898286ab0cb41aa92608e432f3467b43559596144c54e832d1d26238c1aa85130e422c8c87481e116df0df41bb8bd106c92c8e6ad8d091a82338c59185c908f60e4c20047218b1233441de872123cd0d5628990e9065a150c5b785fb1c4e189c51e83551d592dbe19692a70cd21c2c46f48e3865a3a9a432c6b516dd2156580895b11c513ee43284fb10a92dfe93b8ea296c351a499b4b119b622d845884b77876e0eba329c65309692dd62bd861527a12dbe2fe867b20a52d6617b890c87730ee416744a98952398a5a9d3b100ed19463518bca857b0af432886a8883f15f420f40b7915602dc0ec883e96930a1476e8192938f271c52e4b47825604945804b438d6a14e43414b39915620fc05b4b339b422a7a593c6c919492c8e6ad83cd19c52c560769376834703740d1431f8cda0c7a1dcc675077121663328db48aab21642aa49c381da270a4d8c0ed13611fbe07287ee875f06441d74b1387123712423c6b9108d0bde2bf8e40821f0bdc0874adf892e31f20e9c69303a5074630a81d08f6319fc3d841a380862cca0b2c1a302c90c7e338831e801b067400649c388be537a4d8c19d0379260e8f391ef07b647d24b6d4db02a60acc167495d814e015c22c4939a40a3ed41f0920082df1b3c0b748d59042015c1e248c1872e0e5454148378a8e229226cc4d9117513f627e8aa28c831b2427c45cf89f62ac22e6c3910b25126e35a8e2309362c9a28fc077052213ca1dcc2b11a8e0ee44ba44d987660e846a3890709b112962a28c09020e063a1d7c12d29f6079441b43a79c520d8e12c8d9283ab0eb4aad85430bf619ac71340798d9e01e4a23416f9b6e2ab203cc17100f217e41d3851f118101e603c83a70b9a05c445583af073e406c2f3800b0d46008c0b781d9066a0f220b7c00b0bce0d7c0ea86a316720cc474b8e95204501e60b8807903c219fc2e6800b0d46179c1af81d50c82408c19a8e9680f317340b883a70016008c2f384a50cf62e14019816f085a01e406b836300ee408a03cc17100f22352252c17100f2179c25240798d46002c0b885e706622ce42e683a7004624e433d8b8511e2076c01984290b9e081403c9022927305c42e780270d46002c2f38331167217340ea835f1d2e408a2e7c26f02e117360b8800b0b9a24e42f385ce92732f546b749038bf239122e6c1711182002c2f381e1120645941c886a516721732481c17111ab17e4a4445cd8d461732460cdcf0bce05c2436c8c111a9058e33081628e9740a491d893922451296368895c82e305c4252886d0bea190ca4484751da119ce33982b105661a9e4a191468ac3240c32444a5894a0e9c43685f50a3e05c471783c70c8652242b0874b08e611d413b800b041615c49348e5109ea142c2058e27072214e435344a5874e05c4436856100161a8c2fa8643291211cc23a874b0a3e19ec105857124d23944285856f0d4214e4252486d82e221b24aece3116b123b64c189e08f6b2d245da473b93160ddc0da84f282e305c42a2800b1bfa19ec2fa86431da22f549fb86c08c83002c351864116ee279a1e4c85312ea0b3a1dac0cb019a0d9458a4171874e37f471680230d92002c1e4817103ba459475e88f10bea08f432582052612251c35186d11ba62f2c2c08c63176a08b47828217206d05c61e48dfd074e52dc716802322ca0e441da83a311e210a42fa89b71c26002c0ee8205167e25d473787b5059a05c432582770d4a1a9e00586c90d4e2b7c5918b0d15e62c4c1248b8f25251a9e3538a1315262b3c5588a5719ca2ae20b8c73b02e234f429b47b583ba17d41d389b7004625d4737800b059e0464083810b0c961ed46eb827709ea1b244ee86a711da12dc63c8d01178634b468f8ce51a4523b63e683691426093c54946a79832312c6188c33187e057c65345db8636290a1a2c9c31461075600581d511da176c65c86a7068a2d1a476c00b11da2d0a46fc2cf1652237a476c5db03a9)))) (q (q (ReplayFast.packedGroup 6 0xc9c16680b30c3210bc03c86c501aa182430e817f17aa2b64108865c846f016438e40b381661d1411b43a7a2ea0f9c8b84237816603de163884d065a02d433f854318364e0459489610ade1384a4c89270129026e8ec915523924824870809b20d902ce07b81e103ca02cc19682cd064e2f541e3823685a720cc61540f7859a02d4729832d077a03dc2f3871a846f53b411b88e881ef0b3405a8e53077a213419693170e360de432586bf0c9203dc49b856e846f0b4c11b435583ba0c762be8208817f244c78f83e1203a000c05f8181210508266618cfd006d0646412888d219102fe84c83e1213502de01983c2816b02dc05a8edd178e02f4142801d01ea14fc1bc40b7816a064419683550a960ddc05b94cf041102de05a83551cca048c5ac80b503220d54196812902460ddc05f8699016e260205fc0bf03220cb41be831d04b24e3218ec0b503220d54196854b063a0dda1aac0b503220cb41aa837d0a8a0e9c6044355832243a405a812903220cb41bb837d0a8a0d8c18ed259031d06461aa80b5032215141bb8519025a1fac104d259031906461aa80b50a3206445bb80b506aa14640c8812d0a92063460480bf0cfe10542178359089a3afc295856e832302d41aa8519025a30242a48191075e07840f280af0b3215bc06580cd2a3a159a0c8c0b506aa146409685491812213405f867f082a10bc0c8881f281106460968549063a126471485e5015d01ce2be8072817f02d41db80bf0c020cb40c885f5254e198c7ce4191876e02d405f8601065a01647538191077a0f0c1be837727d200d41c392f512da08220c8c561065a064409683b9059e502433795588c0302d428c812d181200a40298601025a15240c6872b1b222cb40f54601825a15240c680290cfe53bca0490230ec231fa05fd503017d15862a4854b077902fe1db80b5017e00a42b0812d159613122b0c0b500520edc4a283bd0dda16ea1dbc355017e02d41db832d1d4e39941bb896d0ade06d49d4894a876f02d428c8029032204b4a7d8c090932199c33686711c521cac713828f0ade365c2dc856086ab516c05a40bf8a8a02d60ff8601017e0d5461d82cd058e2d9c25f84b9016a17d41db89751d0a54749b780d500ee21fc08b40b5817e30ec02c83550bce5024147872b016a36ca61dc60116d30cb44044b678c0214a61968528959719b424b805913831cac1e047e5a6de01dc99492bd25c9032690480c90fc90d56a248601061e2b2c1aa460183fe1802358c9c11ef118065b38601017e150435890d309822da4167866f1d091ac605f8c3b1b0a199c3588808987702fc2898808987330ec53f49759d0a0ea42178023121920d66828d190a9e341a300c0bf16ce20d402c90d30a821304a6782cf1d1a19bc4ba83b90c02389a41ac0bf106a361433386b10e3520d605f85130e35056e31380950e42056c5b29231243241c47f3845f008610e441a8bbd992247f20adcfdd248241ac8dc821700f246240ad4b2b96562f6a5cbcaaf156e153c56a4b89a72e0df25b4c05909822ef25b3c0bf16ce078433f891d0aaa10bc6c3825b06f91c865c487208f0325d43c04b6786fa078405f867f052e096c7538415085e361a585cb0b0b42168c8f84b0ba322167c8ce4abba3ea479c21c9056956b47ec7f18213237923864708b969383464447dc3e723291bee37d8fdf139e27442a789dc91d3242c4fd4809812a4e02294c7cf270113de02b810888ab34a44fd445180ae0f0a05fc1ff017d05c68888a4082af19a446f40bf89ee02fc1968519129a02fc9cb832d128a146422885730ae214a437d950e817f114427b912906fa0ddc167939702ae06b433492a70a32251437d89db13ae27144e08171017d114627b82cd00aa0b2ca52912906ee04cc14d88df005617d422a8bd5101249844b08945295e459447484509013146475393a9291111561bb93df06b61464497857088a327a453c8a7f11f628ba1b5c4ff22650c9602a927b0cee2d3c2bf81ea84e72da43648b6684d71144641827304d6463c1f9919484d70374240872d0e624ef439b8d4d04d60c6c0c08b2116162c1458c8393082646a2139d15d07e6457a135d1412286380c935418393062024a8f8297047a0d9c61c8e8d064a36ec63e826b1ed209cc22d8931036a11541b58182864b202419282d718c50dae62b836a84e7037c98a426b84d609cc7cd43259012084c192873901ba0394813483383ea333a27bc1ff09ed20264048f7c89ef13dc4199503134920ce28c832d106643a45b7483389ee33cc28c832d03c24a9c385877b877a02523bcca9d15762ad49e28a8c86d30da4127471da80e0f0a388c4591d8113de0ff84f70d4614643e78df08bd700cc0108132864b322c192871d0dde17ac886953b189517ae38e86ef0ef61cb43bc932f24ea1c448b5953b226113de27b8519128a17ac0f0823d14fe2b444fd8a1114aa178c05f45eb89ee25142f58a7e8e37025441945eb95a21c6c55044f789ee0c3c1be830f1d4e189c18792a70cd2508475382cf00aa04cc01990e9041607fca1b8b6f27520d940f0870b08aa0f0c213809513d213fe2f584fe980332943c344ff9802085427f4ca5870e07741e145eb843e084c25191bf0bd646ca648c213237d060e78c8f511ec63f747e78fe501c6060a645c213101320241f983e7234d) (q (ReplayFast.packedGroup 6 0x19b43f287f1134507be45f81ee906720cc6198b712a5a34b2484c1e90d46179c4b4471d8a9e0dc225ac6c90e390c6e1cc84b4862b0c6c19083151689240e04c841320cd23b6301935491d3263c190890a91b72a2454c839314ed1146460845086370c6c59d48d9861e44a2262c4c51b5a542426142cb859607a2454c5c5132907560ea80048d1706c4345407d81aa01f20a4c2b70291128656f8c2685970b2c25044f181da13c2446c29712051a2e6e894d883a31a2c0e8406faa9a01ba43fc6c9109121b635f825d031e064c0838d5490b30a9c1548b4090670aec1cc859310021dc441948558bce512241ed2bd06f120e62d885ce90672124162482f87320e5466b48258a1639ca404c46f291a02c23fec14b12411f66492856c8477038c11d47b18ce22d1ca7d43bb81b21e04768855f0f610ea61dd83a910a9173e2e78a808f6335545b5894e8f03151476647759ca6309424985051c9204c2327cb5f13f10afe08d864f057e1aa218dc31b17bd1d46476831b064228523a5c6a320fd027e071809e864b0c9440883cd10d91cee34f867709de0bac03b472b800a332a391c6c909fb13f4540471d982a29b238dc6c90bb7176c4fe47118d9a2e6a191c5b1000909f613e91c084af27cc1918a628207095c08145879042161a08ac1150f611a9e95186c08c9331cc2098c848c4b16c476e46018cfe228a2ebc5d716490986119816704c10c6618c8c048bab2b645b680991669095e12b8cc904ae17522f2cc371c71161e93d85868bc3355c2eb8b7c86c701441b141a18342001229dc7750ff214ea2eac281176516565a88c990bae32222a4c549160e123c584454989161224587453f83be07643c0453783ba2c043534531825e1892295c3a91a8d139664e8cda89c308b456644ddaa2a3cda1cfccf519a6104c66e411181520e7c08843e189820f821fbc3f7127112ee33f892687ef0fdc7d683ed23fd0fde1fb83df1f5d114653888a914ed0f862f58450879304bc2f043b78baa50b21aacac70c1a2b521a5c8110e42482a1a2c0cd0c550c963ec8723069e303462a42b389760ff484e8fca85233ed490383e7240909ce4178c1d06920d2c605426b95e631d404c8ba8835b239c116892a830714c429b86bf25fa25420adc5bf15a1053e48384d882871ad46b0413baa9e29aa084c6cb151d02d64ed8b97156e29045508d6b14a901b64838108800b07fc05a867f000a01b40a18e650a8a0df41bb835b02761adc6ef80f301b2158c768413b86fa19fc1ac825b0275050e0368005016a0ddc1b285651da104ee33f8e6506fa09cca2d82a101e63b4460484a509ba13841658324826707640ef83c880db001405a8e9300da04ec099800500da02d474984e48267001403680b51d2604cc09dc1e1225203da099c00500da198c33680b5171231140a1837680db00141be806d000a02d41bb835b0a521a7c1578c5f299e19fc4778109172a00ac1848bbf0afa21641f08563052901b6002837d02b601b40f280b5000a3a341bb867f0c46053c1aa8365000a0b3c0f280b5052e14a40998107295e04ec2fa846f1d260aec06b862d27022f540c18376829f001414b80b51d1a24241bb866902871cec1b2413b972a262c159814e80db056c14b867f0c4650245c38bd5016a0014294837708de18bc749836711be0b2c0d6836527524e0409d81951316109c036898318520d14135821305ae050c4f5415b800a0df40ad81e1183619fc12d8d87000a02d474983b682b700141be815b000a0b3c05a939717aa3a4c29581ad11d20a44a76415ba72e2f547468005016a0b2c02a852911be1d141aa8589295e3a4c0ad452b800a0dda294c50521a5139611e86ad1712185ca83861d030210bc0058b2115ba08b457844998d721ad435b80772a321c421f0c2af11bd0d5633f8354877348c45fb8fe685230a4446c43b7877a2022148cf1f04261d2a059c90d01c21afca4f406d9e3e20f44e54005816a1334193832d109a001405986b70d6a01b4148925b063a0dcc03b848d0dba3b44371822711b615942b194691b1e117c30d8c530c121ff432e431d8c3a07c41bc86c51cbe1b5a0f8c197033218240f8861a85230ed475193810aca158c5f089312a3224dc9e740f7882a10ba036c0b30d6a198c3368005065a0c9c05a806d00ee0dcc30e86c518d203dc72f86d728b63b440cc88db0c3503de0149381077a2f82059c0b30e8a03da139c3af1da102ce1398005016a19fc1ac82c70b2a516c76884dd09c219da002c32d01660dcc00280770d6a1ae49c08be1052215ba036cbe9006610b2002c0050e8a001460d831d0cfe02cc0028b6908860dcc426832d064e02d426682c7059a4e5c5ea8059165207ac87f871d0c4a0734a4c822b0e5615542729381247e20e422a806d29d90c764b08004849f2af41cb8a9e800b09cc0f0852916d20b4c13984f501660dcc13b884d065a0c9c18780b5099a19fc75e82c717aa07940ee85990b2e0c7436084e5097e35442b48005049e320453f424f990227ec2e88ac6800b093c91f8839000a022c22a950f00db0edca8a83a700da061482c90491b46404a1dbcf371ee6061478b42d3898252ba139c0b50a522da428283bc849f09cc57f824f289a29fa127c82d10621d443a08221076e093c16943b7976e07d45d043af8aca158c49840b3865a) (ReplayFast.packedGroup 6 0x32745cb86fc825f01fc4ba8aa1061e073415792af0bd605bc04181190b1204bc4448a91081a500a097c67f0c4650f2093c1cd025e0c3c0ef82af041a4abc0b78083040608bc4ba807f0cfe162429f8127029e24fc08a80f72a0e0dac54884e10db60e540b644e18a8213043ec86ed0dba187c269861a86d70e945bd885708424ffc9b293ce825f07341578589061e04bc46f43038f562a42097c20d039a0abc2c4830f255e05bc097828e845f08340e682af12ea01fc2c4830f18be0014a67955502de080c2eb94e1029e0c0c35a842f2a0e08bc2f0815f0b290c0e2f58c1b1112102a036c67f055e19dc62f806d299d08360e682af061e083410d836b0fd64abc2a281230252046427081d9040e0c0a270c69f039a0abc4ba867f00fe162418784e1051e0c143888753159a2a8431286e726164f3a312c5891146188c243878515210dae18781cd041a0dac3f244e18b8e2b6a1b5c5290419086e34f82af000a2efc285830928b6434c5ca420d92ea073433f807f0b120c3c270820d0fd64abc4c581190cc6086c6658623159a2a444b988990c3d0836270897500fe2b2c10d897500fe073408c82af0cfe0c3c10681d912da198c66585f91686188c4bd8bff159a2a443c28972841b25d403f81cd055e19fc2c4830f15b6237c02a8b29170e189414790ff11a6198c3118711159a08349a18fe108520daa56dc103053e17ca565c1cd04930abc18782ce8437086c3a9824886074b7c1858303142f06cc2b747118e222d72270c1cd055e19fc4ba807f0b120c3c00294cf2aaa2efc1bb868b0612198c4ca8a1706fa21b41ac827728422e1c205888909c217dc2e344e19596128c2708a1095972cd45c9845316a1285e18781cd055e25d403f858911be268e2f3943c932b0014aaa87af8a22103a3a9c5c5158d14c609385308be7189c2f9416f8d3a05ba2f9c95323b5175e89494e084931b345ae422f8bae2b6210dcb9b0b8a35ca0e6c97500fe0c3c9bd8995045e2cf40e691290bba086c5ce8bed144652845f1857904921d4c3a787af0eaa37b42f98391082216c45bd8bf4845f26544ba937b00fe0c3c0e6912913f6086c5088acd14aa08b412482a90e9e1dfc11741cd932a25d49bd830f225225d49bd807f061e28445668a55039a0df2270c4e114a9265603f89752879263e3668a1693170abc4c592af03b225b24c5c2af1652260e5df88d293030abc957812902460a3c46949758d324c6200fc01f12db081c68b88d292d30d6c0a6830286bb27b44df835d13c1255e4f5839913d9137e26f89a092730adc915412b82560ecca7d491b8a264ab246ac35b06ed1dd6282945b0ee91eae9fc831a8eef1a442e18ed71b16300a30fcd4919550316074861f0189110e41793e082db2bf466e815f18d501fe03f816d0b121dda0e6c27708a505b625a807f0b123814a708b29000a0abc33f830f02da073446f837d28b60ddc2a2850b06b6234c4a7866312360d8a0e6c4b5064638120b6cc5f03d60734a7090ff170e0c3caaa8005055e19fc00586b517222ebc333869d1c16144446f837d02da34cc498862b0816222422186c913fa0dac567472f8a9e52a20b7d333020a234a03fc16f061e12d4894807e82df1eac187800b02de17fc25a872f2aaa10ba0b7c9390f560c3c95782af0cfe002c2c484b5000a5554217816f0d3e2354a22416fa55e44a40b781190d46057469794031349254631188c90e0610ba49cc7ab061e07649578055029e248600284b4822b1ad408a491390921b2c59948e9893e35e23d5c30f0f5644a4474432193ea0c84510490b86c232744ab486d8a8a0df41bb88bf10da389c12c92cd031d2426157802b019e0b6c71947e58d3e0abc5ca8e348837048c59c42d98bde0b64763841b16a513960a584e519351de6337866106b1121606b862c876b51740dec71b00f21f9400282bf02fa51242a28e650342510412a8ed110de1aa44168ce7076a1fe40de8e29059a38e460480af16861de20dec0050c5e0f6433f8367086217dc676862328d208cc371861d044e07c40de9405090922fe2a2867f0d6a050c40f825b294a40423bcc5890ef121e605485ff1836211c93248558dbe2d3a419c66318e11f9615f86a30666339a36fc03520f91a2640f8c4e8bd35064818818c8bb706bc76842bf8d92176c15f44a99836237a18ad0490b4e418215fd45d00f2215415f8315095251222f2c5430bd112a6002867f0bee33b431184a910ae2d84202842e89534e3c21742bf862a0afc33e94530d921a8c25485ff1b0e050c344952b0cfa17fc6c380d50286306457485e5187d1a2606a86a315c62f945fe85e582be0ccc71244a98952514c364952b197e3062254c31528a61b243518b9f12d217dc5f2822d08a64d442f242bf857e257ca2986c9186654b45b842bf92be514c36482bf0fca2ba215fc6c914860a9c344857929ae0afc3b687670eb612a436f47e5aa5a2b6a3a5c51912c10c562c483150d922a4a18ad45d00f21b242ed874b06460c523a5c855062a2e1c44486c922220014509874b1a5a2c3471c809910021d64126822d18f11d2e3448879080e13e218ac0790e960c543f2874b10660a9c3648d4f1a2520ce3648c308fcb1d2c3648bf28e9701e4a2e86c90e961b2448488330fca1b3c351890b189a54b44d247e583d20a5c3d685f912f6))) (q (ReplayFast.packedGroup 6 0x7c34e812f0afa0194157867f00e6459402c81dd028e0c3c5ee8b13059d04be03f806500da02c69ef81da80e701b4187801f0d3a4a9c665406d80ca533c0028c5f003e0abc187816f00da175c29b89b711e234340a4406d803e0c3c03282af299e05bc1018083000a01b40918e5d016101b600f830f00ca0abca67816f0406020c0028c5f06ce1a7416880b100e601b435b842f296a39bc5ca80f90c3618741138346816301fc3ab807f061e007c753817a803f0194157830f003e4abc02a812313061a64058812f041a095a097c0b1061e019400f82af255e048c4c1866311aa0ddc48b9129061e06e2058d449061e019400f82af255e048c4c1869900aa02c412b812f041b14dc014412f80ca007c18782af255e048c4c18699199602c61878065003e04bc187801f00ca0abc95781231306198c33f80b1177e2354185862303730df414d83ba8163019400f830f255e015415781231306198c34c80b103ba1d14002820d1cde1afc313823d177e555446a830f06fa0d8c768894f031e14b40dc89fa841b0c3c05881dd06ce0abc957812313061a6415d82d1177e5554120862712a63f9c8df91cb177a1ce2058c30f055e4abc09189830d32083200fc01f096a007c00580650162077418781e1177e555412086c914ae27f45098acf045a128a00fc975003e04ea0c1c67f0285007e1698367050e007c1248065016207944ba830f05a217d44db8537177e0ddc01980f902160414083835b2aaa24bc32181830c0608c417a8215043e3d9479e8f8301da0d1a17acb97156908c65c68b930af608c2169c287061e0b4caaa840a85a7007c1878065016207844ba867f0b32189c11e8143177e55549b788e109fe2692143c0650162078400f800505a6002c98b86c90da20a1a169c0b100ca07844ba801f05ea4c5c4a2851914220b4c54842f580ca02c4124897512420c3c0ee82af12da198c00281e105ea0c0e2fa897a85eb0a7c0818ad10be62f0c5b2401f85ea02c41248065061e0abc00f86630e890bd605885fb049201940ee830f055e151c419896c85a729fc5578ac713b60f3404c905e850f0c0c660424984920192058c0650162095e03f830f039a076e12b8abe839b1a644c540b180ca533c0028c5f055e0c3c5df83772aaa1a2c1848663016217ac25488bc837313fc56640b1861e2654032407d83b60e3445d4065829a02c403e8065061e44a4702943c80fb02c403f830f039a3a4c1b5937b0cf617f40a182d300fe0c3c0e68e9306d602c403e81e326f644a40ff81db0cf615f414381350372127421d82f5224e3b1a143c1e31ca60a1c183813085eb04d41878e9326f601fc1b585fd0cf60bd4360856906ee137c69c42f588c618620e6c0b100fe0c3c6c1836b26f619ec2fe8143039a0b4e1be88d51a7d073603f830f1b060dac03e869d016217f42be859b2056078c9bd81ff0cf60a1c4a28519039a1bb45bc82f506ed0a1e2fe81e30afa166c33d814303b615046c380e10bb20e349b7866f01aa00dc03b82fb022e0b4c2b941cd8bfa19ec2a181e3050e1b0203ec0b1061e138433d85fd039a3a4c9bd81430eea076c0ff9129040e078c4b48307084200dc95a849d00fa15149dc407d8eea1a7c1bb807d0d822684279856909dd073605884e10bfa19ec18781ff1b064dec89484e50a32516c1878d83128a14641908627039a002c92244e59b0e0c84313870089c301fc43990e906d5106e20d894289370ec43d8859a8643254c32783210c1a1d720dcc95b006e06e406a82b2884319ec338866b0afe1082231c87f19e1108634f895b0ffa00da20dc207060d1036231911a871b078c483436b9bfe2afa1aac6b50a7a21c2183c69f12710c0e3688c3d0b0232b41e6906081633814058814c845f4c249a18566829b0c3c6c1937a81630c3c05888d506ee43a41178307060605344db83ba860f2b54014943a816302c41178d77060508c65b98b9b16da2df438e8b9281630c3c118877506060c1c87480b1019603344a543079d4615942b1894a860743a4a1e42b3856e23a2118d0e9061e08bc118943d05660df414d80b0856705343a54231845e19ec1878541056617d436088330cde08c2159d0e9061e0ddc1ad85b111c22b4453f85e305664e0c315894706aa0ee2159c30f06f908c69d68982845f08bc03f8872845f01fc8748abe839b14646788945026a0732058c0b11421083603f817a839b254c31390e281632a4409a8cf101620e344ed416d8bea0eb49e4414d8cf60eb44a486710cd619949b8840a82530acc91f4127803a00cc0a5849f121622b208acb2d277101f609a8619051a2124599860700f901fe2c48115005a006c03f8975046207aa08ac1cd055e25d433f807f0b120c3c1068115024e1fac9578545024604a424d814d0266076424e94010d6e2e044368243256a098435686090a8a0d844aa8077091a158c210838718ee3bd4a1386da829b4abc094869d055e0a3c9998305029a0d84a208004824f045410681cd061e049c294814f83be4abc0ec85ef055e2e54412800509ca23ba093c115039a0abc2c4830f0a52237a08ac20d0d3a07344ba807f0b120c3c09387eb255e048c094898103b2046408a8bff159a106c1818aa0825f21b49574127841a1a740e682af12ea01fc187822f255e05bc0418127172a0c1c566812f0d6a) (q (ReplayFast.packedGroup 6 0x2f549a9841b803e1b1a1fbc5fd0cf602a40fe866b108e166a1f0ce37256d0f4e24d8028879316441ddc7910ca50e9e1939128871b1514714890e86df007c51a89ef06720c5c0028a5e822b4aec714836f022a07b21b7c68903d10dae77283b519e10d6e82b91f51f5247ec55d803b08c2027a1a5c337217d0d1e45c8a708273006c015889d12ce23fc4b881390236064211dc03b00823cda10cd1f5043247cc11d9056867711842339234867327bc1898a1a865f13045d5428f8d962892121c4b90785089e0448b0284130a3c10483ed07ca3dba104d16f07fa3daa00cc937011a006201cc021006600bc01a86b50072082419782270c5e081432e8061067201dc37092f506be4af49d482431aaa022c3628367000a3e1c9618245279e24dc5a686fd26724cc423387628673008401980350671089ea938c132a4e0cbc0108209006600d411392f5067320fc5f0422780420824a9386c50e02197433586630b7a089c217432f8042082401a832f14fa19ac331820518261c042da91e8865f00841048663065e1b1c9538c38865f00841048035040a197419c8347065d0ce60108209006a0cec102865d0cd6198c71e93e70486123435686dd10220ce42dc85a3052e28f41168bb6868f19ac33181f30b710cee0108209085d0cbe6038b4b03ea319a104c28500f6033495e849882c700bc0b1820886330c640028a19064b1dac00f8a2e8643151462743198da6007c4158b5486170ca40584305869e0cea17dc2a905f6266c72142fb845a3b9c9ee42f59cea20b216cc69d27110b4e50a82c991e62782163c5cf19f213f2151c32f0d320cda147c3a71ee50a3610a821f1ef50a1e7d0918d042e478213ec5f50cf6190c2398eed228e050c392425795aa0d3c52a4249886622cc1c1871684832eec61182e502c508c600f83191eed089e31a85a104222e2a10dc193031e041ca71420d875a00a203fc67b00fd080e37e84d50c35076e508822d14a906e62e285770b5905ce22e8433100d053e1ed8918829b02247554147a65e4c7c26a846b10ea1aba097cab10d962ab2081c0cb054502c6002833502061a54058866b06be01dc3c785b908e6549c9b040b1800a0cd40818911000a0cd408180b1112a053433886950a8a19fc8118e29114502c60028335059a040c44a857d05aa0b1c002833502061a5433f8de70206001419a8695028e0b1c0a7812f0161053e33f85df0cee160c33f86230cee0014097814f0a72050c2b58b43165214d40b980d723bd04be0ff812e829f13d452c86cd19d233dc66b814f0efa337a0a6c00514d1051e00283350e0a040e002810303fe0d7c24683250db9040e00283350206144c0a64103800a0cd40a381030cfe076c0f286f1037250220f2c6230779076e0ff8005039e1f2a0d6c3fd07ca3eba0a6c147035a05340a381030cfe188c3bd41b98a821a0a0d6c703291a02f20a7cce9105e33520a6c0050f95051e0a68103028e001419a94652766053c2b0867f0d82158416a83bd089a064a0a7c67f059204b40a78828829b040c00283350cfe051c9d9946500b20b1c0a68ae5029f1aac3e7414d820641dc0a640b7803a02da0a6c00505aa0cd20a4c3e10f9d051ea3281ff012904be002835f002a0fda093d2d1098d048e333909e8207040c0f080050245040e0818127000a0cd4355867f0a260794163807f16f1049e16681032766001419a82d5024e1f3c1af86270695049e00288428207078400281ff0206048e9ab8fe1078d040e04a80b1800a240203fc5fb24a101ce8c8846b233101b629c852e80cb518c04888c7128226f449588e700ca0d2413e4065835a26a200fc01f01a20c3c032806d00e60784a31807f0d3a24249cd83c70c5101fe157801f01a2033c063802b061e27fc16d830a80e70534036c01f21d2184a032c01f00fe21aa00fc30f00ca19fc157801f0d3e01b4039866b0d720b3c02a80b103c24a9c0ee8123000a06e40819165250600a4a57951926162322081c065003e01cc34f830f055e0b3c03680b103ba19fc02a8123000a4a9c0f0817b053e1b14081800b085d048e35a8e2d167e142c16c40b180fe0194058830f00ca0abc00f869f00e619b4167805502f601b42ce84cd000a1b7409381d904861ab42948123172a2092091c00507b20d9c168812311aa214c95b837f0c120f4c3d287a724fe50cc96d87350e26186c24682fb0c421972093c2af0d3e19ac1678055051e16e2039c06d003e0194039857d0e1901ce03f8073025e076a039c06d003e1a7c0328c5f00e61804a70882280e70194036801f055e533c298830f0cfe5004099814e80db0c3c032801f00da4abc0f0869f055e01cc335823d00aa07740a3817b0292049c20d9146824f01b4187806503c2007c9578073055e1a7c11e814700aa05ec0a48d8303ba1ae4093802911de06e629585050791052614f814882f749a40418b2f0609052631386ad0d8a1c040a4836f0c3905263da8bb10c1a32f20a3c1dd055e1a7c0f0823d0cd613341688005177e55541ec841b060e0c1432e86ad228e2434146837f0dba11b41e793790ff501ce187806500da007c957805500e504be187801f0d3e4a9a039c1dd08421c32036c06d003e1a7c03f830f254e076a036c01f00ca0c3c10d401f80ca007c0368073025e07848b281472776546498583c6828f) (ReplayFast.packedGroup 6 0x43d40828c1b0fe501360038057232e03748c783dd09a601342048a72809b015c8cb84d3027a013c81d80dd231e13ac2ae8565009a44e427f9194809f013c8ca414180ae465c06e918f07ba010c003874d207605048c98437031243d48928f790346312424d86e9099e1e4c8cc8c8f22b606cc0c041898282464c00380430e9a40ec06e918f00ae465c1ee84d308da12d20a0c00700861d3481d8057232e062487a84d3028201cc8ad82392a5e44e211cc52112f9062602b919701ba463c1ee8043224a3de462486e9263e310c8cc94bf079d050602b919701ba463c1ee84d315ee1e9438f850300f2466a027c057232e03748c783dd0086001c22f84fd01c6013c23e8f790f821eec9be94c321e9037602b81412322062406e9193088215c20c4d19100ae465c1f1919481bb001c25a84650086001c0a0844b207631243798737232a03a406e826708f9053e11c919c8283015c2b940dd80864654003874d00ae465c07483fb00e9036e72c8e5b103d015e003881b1ef2464402b91950d62117c074804f231e130406d843108fa01bc3e040db809e463c0748043000e3174a4e903b070e137a02bd191232a144402181350bd60f64003881b1ef2117c074804f231e015c8cd806f0f8211f4241891f086218bc8c383c503c20a82027c04309fa54ec9fa8806808705f4021903b009e06248ad9139032e036c8c7919501da06ec39693bd2a76053c7bc40db808640ec0038e591cb6097c1ac407588621114131404382fa010c8c780db1ef2456c8ca86b100cf037462480750dde466438c806681b7010c8c780db28b503c60cc88f909a6050439440438086037c8ad404382fa001c02190f509ca52b48ca919107b2117c07844e582fa3de48ad84e511f1010e021919702fa001c082941f23321eec7bc915b033a06ec272c4f30e590f3e89c83f518921bbc38c897d22b5010e1e790f502fa46441ee804308724652021c043000e09e43dd8f78879f13943d283cf232113960be871911f2456a1e7d4c3232909e662480dd1661099e21a903a82834c7c99783cf0026050203ac0ed0076312437586ef273e1c6404e8de112fa10c42724001833a03b43e087c300024ef438c8c4900ea120481d8279272e461a012c007004a099c8ce8937231901be7bc80071cb64ef46248075207621a412f806e89ff36644cc44fd800e10c421c874d207513ce9de944b233513be2fa935708ea3a9ca4444e195122a442e08a8a896b206c7bc415b8b82056a254d37f1549128e492919889370fac236d54518910d4e976885484a7038c443809c829f001c934412188721cca073c007162e37548c79139215603f40bf8197010e507c8cc80e707b246548cd919100e603b403180f12076011c090815103624634799893b230e45f41298e010a9615ba090c3d902fe13344cc87a526fa1c643e0899f1361039e05e8007800e039c81d410fa7f60272078c43927f6235a06dc4051db902960cd8199231a043c87a4007a2b6001c7bc803b014a128c8ca8a030dd61bbc379939f0e321cdc4be913901e2463c06d8431086a048206dc4a3232a036c0658877013a11f4855845d093503c60038f790076128c50186f30e6e1bac9cf9195014a032c21c88d702e621dc2544007a32203c481d814f232e02948ca8353231e001c218843529ba464a003d19508be456c078903b029e465c05284a30196270c3e087bf26fa37249cf8877215612d400383cf099a134c23644b581e240ec8ad88772156036c065809d09c205f40c0c1810a361d9489c4353a2b603c481d84a3232a036c21c804313861f043df937d0f324e7ca6187a9297a027487a84a7215605f4892414f814a465406d919101ce40ec25a80f5230e456c277918f0872010c8cd863d029e1f043df937d1b924e7c4cc84e1099a0d4a277cdd50969131e2668998896b02948c880e722b640ec7bc919508be128c06d84c70e5a1f0425a918f08fa25f4218843509cb44e4090c1212325138606d80cb10ee027464784a8896b117c21c847c81cf128c07880f31ef2461c25a80e7233512d68ca919108be128c06d86f30e6e120c0799187096a4652131cb1f232502968cc9191014a40ec8ad808500c6465423084a301b6067413184f1270a131c7bc80f5096a461a131c4e11ef203d48c38263264a45f2270c19d232a118425180db019a131c3e087ed08fa120c21884350872464c8c787250a361bda26fd193086a11f43e084c7894612e69de8c48847318cc8cd40a5a322466405291992326022c8ad80f3230e018c8ca84a3047245f413184f1096b18f48cd42699b5e4672052c0f3230e465423084a3096a456c0788f79232a128c06d87c126fa0004079918701e23de48ca80cd04d24674052842906fe51443ed40a581e6461c131917d014a08f2000c05d0f821ef49de800d000201c225ac91f23350fe61fc919a895342ac24dc49b2325128e1ec91950d6246441ed93b3231d12761ff919a893705f40c09139020e26ca24cc8b5227111b642590f488d737ec6fc86c088a70aa471c822d08a6353c3fb8277061e1dfca948374887705ec363407f80fe0bde33583f70bfa0bdc2cd83ad08764e5c14283c70d8a1b8c217863d14fa0f9436e443b8876149c993443b8d6a19ac331842f08424d0436e86e308e60f9432185b30e421c02210c0771bde))))) (q (q (q (ReplayFast.packedGroup 6 0x12b4022938528262b9c387879926da1ca41cd8431086e40ec0238bcf275e05f4122813d1076461c0088e01046a45f201fc05d07ea0394981803e804b004c8cb91990002464c02190ab000e465408780ed2076023449b919d004a3de401e804d07f6280c447918f0de618ec39b918700ea0d8a012c013232e46540039199021e40ec0468937233a00848c8800123260e148cd86331b524df43e088b680430f641424013802646440108073231d008600991911baa23ec7bc4013808642ac8cc80b91ef200f407280710de61cdc3748177265e4ef4027800123264644232806301164654087903b00a6004c87a80fb033204fc3cf8025035e06d489c918d069a105a009d199009e043c81d8053011a4654009802114e64644000919308ca0e1402190ab01723de401e80e500e21ba498f83d10d221bcc39b93bd00c613d404580071cb2396c0d98025032e02940cd9139231a04346d2893705fe467441085a5006e070c36a80ff02021e5c2484025811a00048c98465070a4c7c1e880630116001c3cf802501b2461c23a919d044e18448be808108fd02e602780130281019e1428f78809f463c0098001232646442328043215646540768433009a11f47bc87bf273e21dc142903a804346440009193008642ac26684e32982037487a4013808642ac009918f008a0f64000919323220e142328517232a03b4219847d0f824df43cc919b02d20e742ce858902b62dec270401387b200048c99191070a119403180432156001c20291951ef2466c076803d00e2008c03786e90e5a4c7c1e88b0b126e46340cd893322fa013c5e24001808642ac8ad8001002640ea000c0010892111c72c8e5b0d8100068ad8067231e010c8558007232a03b401080d708b611c42399191233202e48ce83db033a06ec0be817f179e02b489c8f79003a54ec5ec800102ea1ba4401851b0fd218342ab40dda5022f4a010c0dd0042010c0738f79179e15a40c6852d2761039e8ca8067231e54ec377871901ba456c0768093000e013c06c40dda2b646540768067231e46640ce80b9037606fc0be8bcf1ef20fcc000899e8173464439480b900ce463c39693bd2a763de49be919922b60084021899900ae051c06dc0e721e902e6033811d231d02765e79023275d02062188e0080e70f7c8cd4067808642ac03381212075019e0108053000e111405681d7070e396c2a281fb2a4500860a7903b00ce011c0109199232e010c85580072322133c03980ad086211148ca918f133254f4a5e4073804246648cb9191099e01cc02190ab010244e407e814f207605f406e918f02e611140b2851b233635ec58585b71551019e01091990822019c8ca40218042053c81d809d088e036a04ec14f20760084222918f000e014404e80aa8043010c85594dd231e11c40409139029e40ec8cb80b90042011c2138f790a360fd4654915a817353748c7814f2076001c056809d82fa456c02190ab232e020489c80fd032e20348ca40818102466404e817d116a00cc576409da32a465c0a7903b01024664238852d0e8e463c02190ab095a011404e90f5162a456a04ec081233214b460f4081a32a053c81d91970822010c855809d22b6067405c80ed03761cb4398934f0e6e1b6487a81ab01d2463c22283f91006020421440e981da06740dd87310e6e024c208800707de200c04080d8813b053c81d8411232a019c8cb846102fa2f3c2188445231e0fbc074847d0f824df404e40e9a32a03b48ad40679ef203a403340b9808642ac1bf8387231e464425683dd099e02e20a7c04321560486009915a821f010c8558013830a004a033d1972326010c8558f79007a46541fd846100e2223c374931f0102019c8c7809d98864642040d19308e6053a033d197232a3de41fd8461008642ac01e80710de61cdc23e84310e4a146c7bc9197232a0fec02190ab007a01c437487e908c2223c8c884cf0d96154a020c059081e0efa009c041086246440098067232e02041c3809d099e4e848cc409da32a02040098387008210c48cd809d0c6609a204ed1952322117c033919707f2038c24187c10f461a942814041a32a464422f8067232e0fe4071804321560104087408180ce465c0099195008642ac0208007232610d40908f79013a0f64040409d808642ac0209195232610d4071809d0dfe1cdc58f412187f609e2033c1211ef21ac48ad919500ce004a090cdd5002746548c78013023b0f6c8c84013a32a463c46b86f90e1e4df402190ab0082004c2558121023a464446b86f90f324df437a8439010a018c0c08381133205a41ce86d50d2216fc1558d888243010c85580fb01fa43d489c92ef098e4642009c8d70df21c3c07180410242004c08f418188be10e41ed825282e705cc222800718ba010c42d8053088a0e1c1e28e591cb6001c22281d70bfa0d6462e4173888a014c1c38d9a8283001c040413d81d611da085c0fb09aa156435740dd98864eac41d4057899a135497790f4809f010c85581b3035e43d48ad913902fe23e2026d53b27ea05ca021c043232100fe01f8a02808703748c78057232e010c1ee804d094e1504261810b009e43d426995010fae4c7c9978147298210ac8cc84992325013e026854101ba015c261810b19f2129c8c78381232e0f7440e84a2809b010c0038e5b0282013c81d936b009a) (q (ReplayFast.packedGroup 6 0x14e021803f061e013c4ed86b313924a9c34a89d51bc6273c1e686810cca199c48e89cd24c213d44ee89cb273a0e4c3e686cb09ae1d6c4ec854d0a9e33344e8805713a500fe187805300ce378c3599261123a4a9c34a84f50cce1994340803f14de2a2c5498a85150601bc0368391228e0422036ca6f079a2a0c36584d7151e15342a785f5150e3544036406f9512170c31b403f80ce0c3c95386630a8621c4033830f254e498427a8695123a378c021806f007e0a9c0388e2f153e0b0c556407180ce01bc021803f061e247409a92a70d2a1acc6f18ba300e21b2c5644071954618bc18c83cd0b92046c86a403f945200fc147406f80ce0c3c95386950d66010c0028e2f14d1019e029804f00860c3c1188a910a86013400281d500ce01bc2f288df0cde1b2c2dd8ad080df44a4a1d405380a601bc027830f046244a456886cb00cd01be0298431061e1acc48e8069077a01bc89487cb0bf20c3c359864b0e060252037c05300d20c3c9538695123a1acc6f18431063204bc1de806f158a2af412783cd076e4842037c43108f62ed446083b7242901a618792a70cc649843598de303c217f4009806703fe0ce445091290a7215a418c81290a9e51f418989f080a710c4027830f00a628446f186b324c2247495386951426281c50084f5140a199c3328681141a4e741e683930f9a135c365875b0a9a153c5078ccd1412282c02bc5390bea354429740538132013c18780670d9a014c4fd89e71bc61acc930891d13de001427a89ed15d62782029c0670d9a1b2c218804f00860c3c18980690462289c43e8ad1000a015c33a82b10ce6014c26c8abf15420e64037846f06f901be03782cb20b901be1878215043e55547814057800a010c00f830f059e4c5caaa8bd500ae402c16b80d280d310c4021801f061e378c35992a70d2a0dbc037800514ca20ac0348a6880df10c45108a19144a01a61e685d110124182033c04f13fa0c5c1898ad5061e1acc514800514d9017e6788d8080af007c1878105172a2c6c21e4053803e0812027c01f0e35010e02780430461004e00f8012809f007c1878ce6809b007c3a8945f144d011e142821a8087007c636830f06ee010c359801f002a011441589e8808b0a440d6920307da3eca021c30f0d663b7418786b317d500fe00f8a150592007c01f8751144d00fe2a1830f11b200fc50f84ef0add00fe2c481e8806317d49e440258cc6393421040218ce2165c264401386220b4a008c9c1269100362bd8615045a0ab41824007800e06da004c2a106f9001e02580ef0012012c00389b724d1001e004800701ea0f1a003c009000e012c5808b83053a0f1a004c007009649a40638b010012166c35f94968013001c0259269018e2c0406680cb02ce020c59f83570cf60f641d683b10746250c202890d03922eac1a2820100122b1c03c8d4b28b6140486d81750a02439c85a90b7214642cc846819704fd002693483450196031c11984cd21220024008833313724ad4a24818b12a633c4012908f0025002600f87510011001e1ab800d1996101c202800d075a020c59f835707b2001c6b88ac680272c942e58ad8800f19ec0259269068a033406581670466004c0198083099a10a40039090802700ac0188d62800f001c72b800900f200840128315086a0572004c953004a00240098905086a418c305904a804b371c010923121ce0a0c838401180220002010d1b72482169c9134013a372168c9144011a98e2e3a006c4070b3202ea004cb6d0b963452003c36506f500068ad8007001206748ca810f01da40ec010918f000210c462e817d0376004c3964001821e40ec008800100ba019a000c009232a03b4000919308ce06740458025001a1b943948424804b0094009c011021e40ec8c88013050a1ac2009c00123260e149de937d232a03b402190ab00d2004c6638f78804b043c81d8021231e014c004919501da06740009193000e1cb43e081bb037e49ac0be827b015609648c340218022043c81d91950002464c0268066802346441ec810f207600248ca80ed033a00048c98007070a00948c78021232e133c03487a526fa1c6400840258002464c1c28009232a03b42338433009a11f47bc87c100264df4034402187b2043c81d8009232a03b40ce8007080a01bc39680118f8200440dd40138012010c267805709aa036c8cb40098002464c004845d232900260099197001212747bc810f004240ea004c04321564664004919d000e00948c68047008a00fc4688bc5035e44e40bf81b321ea004c8cb80f1232101160319190807f4664004919d08ea00948c680432156001c087903b011a00fc0bf9139035e036201fc19b0002464c045930680130024087903a8013004c8cb8009093a00847bc40098012463c012918d04ea46440319195033600048c9808b000e03b48da93070e6e00460be807518b90026012918d04ea066c00991970002464c0458043215612b401f8f790022017c00490f5009e40ec010804508664652022c00123260e0c02190ab008a0e6c3ca879b0f26107420c811f0a3605f40bf8e1f2271013e21b8984802300048c9808b0026465c012918d033609d401f8f79008642ac00880212076037c21b953f282500460099197004a4634008804781da4652008c0012326022c0cd8275007e3de41c180432156) (ReplayFast.packedGroup 6 0x165c01440559a8634dc2098d0280833cb401d83fd21a100ee53a8a7b082629ba014c0211bc6000c2fa859b0cca4a9c185929701060e3c012801b0c963b4404a8363026a0d1c0c88a6e804300940018083004201041cf80950106008400d8ed1008200a401d856f0a8233c42b884f5007e0e4402e805517e2341c67f8d1d0c9101766788a231aa634ac68e8c9480ab104c5fd8d2102263212020c083007617d4321801b1da200842b785410ae213d43018003007e33c453f8acd15222adc4ed8a2715424aa41c987cd0a3a23d2014cb211632104c5824021916200ec001802900aa010402e9391000600ec01f801b00be33bc350802080bf1c8c03c86a902e220b43b4931312bd00860128079085e006c2fa8541004215b42cd81cb1c8d017600d93690bea15f45d291650106000c01d92c0808300ec6bb8003005200ec0418025007e006c02e8055008217d46498029262e01e4217867b275a072c0bc805f0d3e19dc2cb8061017e0d1c2e9406180f22c7434286a9105a1da43648849058a2b8a02fc51921c21bec1a34041804a01e4020405580aa41d202ec4f50ae100ee01d800300b70014a2e40318bea19ec36080310c95010621783028077000c002813a80633f8495140259c76000e317808300360f641e3803f00063b442d885710a2e00942378031007601b482a403b8c5e020c00d83d9078e00fc0018ed10b6215c428b802508de00c42858b96806301e40b391f51f52459c82b91fb100612e43e0402587b218bc122829903c204d4012807906c6059c10c936f06b500960f08135048a18bc67890c1217a430c2308023170a007401980ad24d210b402f8f27217600ec21a809e8007006c2b885170006179c0f083368007006c2b786b90bea15c4285851709ea00fc76883c704ee16c432183d9010611bc0388003066a4c247f082af22ca2f7416683610722121c384945d15f238544b98069095e328c1b487cc800717d400d85710a2e020c1ec85b1078e3b4401f84f50a1615bc038846f0d72190c14d8373064e213413e8bd50ce6000ca108167004a01b45668031172e41948238f15042e2f32018cb9720dd009627a83d90c5e01e412a86a9105a1f24012906f20d2416481a904f20920cec40180ed035201840a687bc804b01e427a80250b3a4594478839101b20654018818522d245d440a917322e2203c7b940318a9212bcaa440258cf600c424286a10b2e4c3433b8d5d15ae2732001c083078e0dcc13e801b07b216c4768803f0ae213d428b850b00e211bc317800328420b3411580408007020c00d83d90b620f1c768803f0ae213d428b850b00e20c9c5ea827d059a11bc001802502ce016c02e8f35042e42c2038c46f0b1218bc09a833718f60dcc2318003010a010402e90a121ba436406f843517e22f045828cff012e09244bb405d85fa2cac04c883480b7439486f90db086a20d2020c0792842059c8518f3721ca437c85a90c500ba09b4278402588de000c2ea807902ce3cdc87290df21b608ec19d95388037009400d85f500b60204020802501064ec42fa867b0196035c0d781b518fe01dc81183c7291245940f08363014a1b044bd869d0ad201c4726840e814b4deca2e83311026383c57c4071817a22bc3e7807081030104012801b01064ec42fa805b036a01dc040848501490206041867b22ca1c1434a942f1d4e24440f1902b0a260b945bc4041804a010411783c680834d5c2fa864b02ce00940408301035e121404193b10036356449b80770f020c0c8b28e850ad20ddc3828041064e2b5452a80b5069e2902020d2c30081020601285f50c9608bc2fa80810c964a8c23a8083047a151498b85690a8201e4012801b053624c449b81af0d9213e4836948104d50206041802500364ec42fa805b036a01dc742405b9ab224ba012c0832762006c04080250ac607e2012c69b22ca15f42b280830bea24bc32580f301ea00940db80ab1ca6038402d40ab80b215f433d83bf192636ac9618b9902c502062b18565127a0f1a00dc083276217d433d801b005e023406380ab1bc6001c03d80290102078421086c112f615a41df81390d92073c4ac408181064ec40558de3000e02e4014808d28ba020205cc029018e0244446801b005a00140f340ab81a2033c2b340a58cf61a9a041c9611d463a042a185f50cf602946f1933f26ae13bc18584750d5618b48158ec912224d4c1728083275a54640ac40a5814a00a41068030814b3a8c2fa867b028651a49cb864a81070bdc0fd40818046239c44e89a912ce240c4c440759b7e542c1f584d1245d01ce20990ae80e30d1c8ac8945069501be03783ff07d64812037c3e91f6901b654894ff13b501a65d38bdb06922eca033d1d3236244548b89205219a3f3202bc67b1269014e3668ac0809f1a342448714808700142a085112572389a01fc01f061e013c01f8a411bc61acc930891d254e1a545218a35145e13d451986670cca1a0451d83cd0912010c26b92950d9615342a785510f9a1f1c51f8a370ebe1e2c3e984db00a628e42e185770b52100420180c50b59014e29c852f0bea3544211948880870e441cb83931472556c518403f809e010c187803f13b6378c359891d254e1a544ee89cf139227344ea805313a61ddc4eb40538086013c01f89db061e4a9c02980690d2a27743658e2f13b1))) (q (ReplayFast.packedGroup 6 0x180c01d85f90c8500ee500802927022a0430a8a790d2a1f2c00290e9002e28bc153931b0f06030c523402995021ecc52393810cf200a42fc8143000629dc0028017064a0aa443d93f3082200ec1c88b7a8053000c53b857914021f2c0028017064a529c523402582461312006c455004a27b401484f5013227ac006801700fa27cc95086810d2a1a5c34c89f513de278c2bb82a70fc6516c4df402588aa00a427a809913d6003400b807d13e61c144fa807525660094930866713c6013c187924f02560a9c0928ef907224fcc4fb407580fa27cc01484f50e0a27d404c89eb13d2170c66687f70e9201d44f789f7100a27f203ac07d005213d404c86971c361504274404f801a01f403a89f28053013c4f784550052046404c89eb001a005c03e89f3007e0b544f689e5254a1f443b89362809f378c22a402988aa00fc04c807d13e600a44ab89ed096e1f443b8800d002e399c4f190e90a6500a601482d508a900a60068029061e0134040808300fa27cc0068029009a0c3c0408ea713ea15dc28789ef002e007c4f182a7013227b44ab804f13f902060068029009a0c3c04c8ea713d2003402689eb00fa27cc4fa85770b86162c4f6851328b601d2014cd2913f602644f5800d005204d4289800d00fa27cc03a870513e900a6006801700fa27cc04089df13fa00a44f240819a5227ec04c89eb001a005c03e89f32576376c162876d0eb627dc6f6839513d214546b48080813314cc4fe8d2913f6026436589f9014a027c4ef40a58cf2150c4f289bf06aa1c2c96a89f1263a03540af81ff0c11027e4f2800d002e01f44f9803f005300a44fb409980fa27cc04c89e5001a277c4fb85790a96005c229803f05f6180c3188db313f1026603e800d01520e346fb400d801a37da04bc2af003e245c1938c5f0875003622a809700fa27cc2a280990d2a1a5c41989f513de00344f24099a63a4a9c6f1830a80830104753409788aa37dc04b807d0a660cb4953912902ad025e04b80050a65025e04b8d2913f60cb4299409788aa020e288926081032a6c6fb407d93fa000c6f2407580ea220c4f7407593fa10c434880170b121b344f385130a82246c2d8885913d213142438d7e801b27dc2fc89df001a005c4fe803f005100362fc89df13ee16242ce84cd00ea278c00689fc80eb0ca40e640738d6a0f82038c389048501a61d8807c80c716146984061863a0df202fc69d1c95017602c8c0080ab0cb4359800480830ca4a178de3016100f6143828d1f6a084c8d240318926394c2828c2528b24a34276402985524d8c3b687670f1a1dfc73586c3276d009634c92b28043431c2594017aa82000c00b85e703d1006e2898960802f263c51440038cf617d40a180030036020c2fa802100524dbc02e8ba5004a264400b40259d4e1a5402f902b26a601da00bc0630cf6020c001802100524dbc2fa805d174a00f46d59291002e01041c88de3004a006c10380311b06209c02a40318bea008402e80290006020c6d5820700c619ec9b78ba5007a0efc00b80410722378c012801b007200c402ac05500c201a41f68b6319d63364667821700e501a679a84d51e3501861e6806080ab29cc1f68f2f1e42168c02a40638cf6020c001802100524dbc2fa805d174a00f46d592911bc600fc012801b00c601a402f82070006008401485f500ba2e9400d8025007e378c041936f252219ec01e806300d2017c00b804114e60fb42548aa90b463e02034c1190d7201dc363876108f206341858a1d161d00f69488de302a200f40d8807680c70104012801b0406005c02085f500ba2e94041802926de0e4401080250006017c03183ed07ca0f345618ab31516071420984d51e8d018e0018021005217d402e8ba500be020c00b80410722018601d8a7914ea29c453d8a6f0af6167c1b885ed099e258a00bc0410bea01745d2808300524dbc1c880211bc600fc0128003003619ec217805f00620b541df837f00c201a401e80171b7e01c401d8063247101c61e683e715862acc54581c50826018e26a9118802f005c539403da522378c0a98d830d320be200bc06309522aa45558863247245cc7ea91190796067401e80e501f636f408581d103ee005a034d291085e4dbc86d90c30d562de403482e702a50186014808300060084012842f0bea01745d2805f00620b54948804126de378c00d856d24c24a842a2830b0d32054c03090db00d354342544061868e14041e69534808317d402e8ba5010600a49b780211bc60094001801b008210bc02f8031243e0b54948803b09520184950922d0d32054c03a4061810600a49b780410042378c2fa800300ba2e94012842f00be487c8b8803121aa3f3416a83bf01ca006c917819d08ce022c01f91ef061619ec3558b7905720b4417382e305ca445490291b101f609c4942405f810619ec75387050d2a144c8158b7905ca2442020c5f500ba2e94010808300524dbc001867b0046010475387050d2a144c8158c9312224a449a982e500ee2c42020c01b0ae200846f180030bea009436e8031008200a404182d500be0c2c649805d072219ec27a86ab0cee0a943bc83470a0217441ae405f804a020c014936f007e000c8f58495007500c601480030036020c02f800503c200c202fc92d0ada15142a0813480830094001808300524dbc02090ce80bb) (q (ReplayFast.packedGroup 6 0x1be2a2818f0bb6253a036c08d011607a456a954300de2a440458abf134602140438aa100da2b3450881db27ae3842037cad52876001400d8ad50bee33b455b816d157e0244037854b01122a84419848b159a025c2bc81db14821a3c3dc94b8812300140b68ced156e276c04883ab015602a452040ab87562a84245801b02be095c19e854d0a164cda054c2af064e1a7c2eb8dd8812333b455b801b13b6057c56a867f155e2e5c94d87e70f122eb452083272aaa541c311408da87a2b5436685e714d5022e001943c811302a433f8623108e215a043c00515222b340428545154238443ff879128822abc43792a4810b2b54366832314d501be56a81a12a85019e0648067005201bc1f5836d131901ce331866b085e304c03c85b512a61c02021c44d1caa064c083832e806300c40398043006201e496b86c9135501ce00180310d921b3c4da40438d92265a018c04300622142021c6cd110100c6018800f0a2e144c00280850a8a011c0458089008618e435686e123ca01ca042c031001e145c0028085002e003c28b800509ea19e4125814310821f8443340858062003c289885c8087092c7ce4031811a264c33d8085010e022c0a1898701561e7404885250a4625bc247854d0a82010c4bc8833006102ae0468993000626bc4d3808b0112205c05a408d810a269c63788190f1202b4472808d1251021635f86b7134e022c0428089118a26ec055899303f6000c47289af190e0a0495f40ab9376269c63788190eb202e447285f9015502e60428089049902360468087010a02242f8833f068223f41a182ad0cfe24540a18327299e359c1ba939704a2405a048c08d1136021c04580850e4e1e740c38c6511fa060c4c3408d934e024447e808d132631bc40c87890be224a2046c003011a26ba048c0b90116021433f81a110f226ec4b78965134e02ec3db80908173269c05c88e48177021c04580890fba1d546328c8718de261c4d789930bea050a05cc085011202e43a7824c817302b44c98003135e022c0448755016b321c4dd40ad810a022446e40ab8d9626ba048c1e1087e0e644c9408d8d9626ea015c02b006614fc594407b8016007c35482bd0c9a39ea01bc01727ba006a01ac29506f90076249869f003a01ec01a83ab0a0e33e41d080370cd61ad46fa842d00ee024434f8bbf011a0c24a2d9076811b016434f801f0119024602c869f003e39cc046c14b01220bac0bd40378cfa007403d803519f21a7c249927b0a0e161c739814b124e031c6eb40358cfa124c34f801d00f600d401b80570b0e33e202bc55503fe10ba01ac541003a00d433e869f092649ec03d801f26b207b40028057099214c40e0808d0126213c16d84570155015e01a867d0d3e124c93d807b26b207b400e8db1114a0f0201ac01f003a01ec02b81ff0d8e00d46238e5280af124c35c93590cd6007c33e8cf9015a08a49b085050e76015a056c6b50cd61a7c00f80cd017a1b1c2dc82e905de147a048c6b501220e1ca6440918d8e4ba403b407b8a8207ec282925a80af1b1c597807a806f142434f92a0803b33e461282b5056e0074046803707420e9433783a9055e124c282854128b6131200ecc25056e0abc2498505114e394c59b894f0261001e28595370296127c739801d056603540038e2a803b052c34f94d10a16052c019869f003a1fd4a68401d803a2f1c24f82b70d3e007c33d8091060e1b1c02b81548123052c34f80911b865342048c32900061caa047c023011a024404782931d62233a055c02301260244047829309ce47ca052d40b06f9027e6f48deb0d81026e0e38ce0801f026c00793b30f9e00a2007c09b001e133401481cf0ae602f429c819e8137103c2b98539001e13341234099912e006a007c00d0e0a4984196801701564984052832d03d2516c3f8809f013602641ec830f255a273c007811b121e2a541d98126815702ac9569261061e0cb404d80a5146a02641ec81e91cce1db43c58aa7001e23b445440ab81362aa2052c003013604ba04fc0990466103a007caa9154e171400b8a3515522a9c0078aac81370d5c04cc85f24c20c3c1968017255a28d404c8e670eda1e2c5548a730ba22ac45ba8aaa81334984a2d89cf02320cb400b811b05aa2a52041c39905821db43b7875b0791003e0fa82a70d2615dc73687f710021dcc3a4874305be0b842d581b90442069413a860f0516003a01cc0390451020636488390c8101d651180791c71013e0de8756804b023c048808d05b6518c04d401b804a006c52286cd14ad006e006804f149a01d4527801b0a2e50fc2078a2b007e01ac9ea401b809e293403a8a4f0b8a00a40028017003629246c68b231002292c3b88e9326960cac5154075809e2934471942f003600a46f18a490bba2c8c525401b80362934027c00314a61b2c52b401b8036009652a86c914ad006e00b8a570d9a2914289891b0e0a28ac527800d0aee4d2c2e28e7a8027004c2c482bb03d1004e15d801b061e44a4009401b8cf2162415d804f0a82144c00d80252046132c33684c30dbe4d7a012c5410b12006c28982bb0049013e33c85890576013c811854500ea01f605488ab108a064a03ac589005223041de8b490db5013e014800d0bba013c1548d4f153a0e5c44b404f949227141cb803b82360b142c783bb0edd00a653d94650052) (ReplayFast.packedGroup 6 0xce025804d285e00dc55c803300b201340258045007e02346108cb103ea088c0358517081d01669ef804c80af01340258517001e32cc026804b0a2e09bc14c8dd6809b00c4036404b800a00ae0158ab8806f00c455c8003287200dc00185af1965011655c86cd16ad00de0018005196500ce3668cae80631b2455c4027804e19ec35d867f009607a460781c904c1009e01880271bb900c601980310cbe196c2dc40338062009c33d86790b8e369c7478ee91cd2083c31f89f8806300c4aa8804c8063009c35e867b0d7619fc0198e89038e011404d81e91d0611646e080311b9500ce01980370c7a3b3c1f6804d8052102c022c059118500de019821d13f100ce6cf80270d7a19ec35d867f038e230c04d81e900b211646be8dcb1b2a00c6a7284390016015a013c033006219ec33c867f0e06369c0138414806700c401480330cf219f401b8ed907d62f2201bc67d006200a4019867907fe0fb428c8ed2806300c433c867f009a00dc03c8ea8806f011401886790cfe01341ec833706660dcc00580251c9e20b441887690e820174031803680bb19fc019867b25760542022c67d006219e433f83d90d7a1aec02f804506660dcc00580251c9e20c43a0805d026a11ac50b80638cf219fc19982d1009a09dc32d86611c2e0c3494581f3044a003202ec6790cfe0ccc01288310e8220b43b4800b1c9e0b4402f8373009a09dc35e865b0cc219f444993b90356385c18681f3001a00dc9458224808b19e433f804d1d520ddc00581b51da2011202bc67b0cf20a22019c05d0066196c02b865f0b7100ce03181f305a200cc1b384cd04ee19e4032837305de019c75c8e4f1c2e066c036800d028a00949a788310e5a1d04240822480cf018c33c809080cb018c33c80911d51011635e867b0cf219f435d867f026a0112013c02703d100ce019806380ae197c5ea939880bf373408140338066007c02b867b0cf219fc0f48c1122da091402f801f0b3a133433c867d0cfe0f6419b888b110a38fc7508e9b08be2ee43f783d51d3238243d0814b273e2eac466889080bf1054aa34057806619ec33c85c700ae00cc33c862712a63bda02ec6790cfe013202bc03300f2189c77b8d710cf6015c30a86051aca0ed4012882d0ff21cfc4fc40578cf22692022c36b013d00ce013867f0cf607a2018c67900d900be03f836306f100b62a18e7080571b34530402384ca008a012d45d2892179c00180250056142c00881e88057007c364801b004a00ac001869f005a516c75281e918be02a42498600805b000c19381e8805713d44b0945b1abe2ae4015889f135a23ac2ad896a805713d44b0800328b600ac4a68003075e10f405481e8805700440f782c6804b0204015801f0016009436486a90d0e0e9c03d8bf88057007c005802500061b2404086a90d021a1c03d8bf9055e0c9ca708b2911a500960018756804700c43b14011802200149ef8c9e802307fc04a8025000a4ecc016869d0022008c177902a804715f434e82af003e1b1c5ee92af055e19fc41081e1003e12f427b816b05b6518c0474011805a1a749d982af0cfe007c03180110d8e20840178023097600ac6f34011806600b401282ef0faa19ac1c58010806700b416c872a805f47bc7d483eb23ee1fd4167402d805a4f7c395402d805a4ecc33f93df00061554217802f025a0792017d3b300060522016c003004a4abc17993df055e4ecc2aa842f0cfe2084008c059002100960558329000a0094331869f0d3a00b466585550cfe00bc28c8951191a5022017d3b30f9d00b60f0859901560ca4012869d05e20bb434f93b3000a000c14f802d01560ca4012869f0a3212fc419402d800a0244033402581560ca49d982af000a19fc012802d0b2e16640f0803305d200bc33b86e700e64c2c322402f805a001401982db276602ac0128329005e0c7c4654033804a0abc019402f8b32165c02c82af005e00ce5df830c805f07741668329055e19fc16d82e90166241c08b867701aa0f4c039402d8cfe0094055832900ae01649d9802d114601c43e7402d8cfe0abc02b8de700b2208404b402580b202ac166832927660abc002867f05a21674012802d016e0f0c1de823715ca017401785ff0dba186c30c8077084203dc370892301f60964323893711ee1bf2016c031004a02ac16683292766547c157867f05a2129c016805f048a076404280330f0e2bbc1c380f929de045c2188aed00ca54cc04982410c4610541eb8209008a103426e83b9034e261423080ed04ea4a1480940938c3208a424686170dc6503c22d84730e0e3834071816080cb00149f2405f80b2018c0f540338156009401682cd27660abc002867f03b200cca7789270d7201dc2108761124606349724033855e021400284a127ca01dc39e402d80b20014016809305b61f140f58077106d009605582cd06520abc002859703ba16640f087d50b660ba40198df30bb235ec03b8afb083e391c02f806509f60092019c5970b6600cc06880030c5100ce05585970faa0ba42d981dd055e19fc019892700ba01da019c0ab0b2e1f541748033015a01dc2398228815b165c055832927661c3446540aba766007c24a40978e7a0f02048c00b00d9020e1cc803f0106195432b85911cfa0c6a046c6cd1571022e15392e28113145c00740878a26003a042c1df120d)))) (q (q (ReplayFast.packedGroup 6 0x7a2012c007005e0124044800906560164034805d00064fa40128a331532022c54e405d80aa01a454f405580aa01a455140558012001c01786cb001e0c3c02c84f5058a1dbc3c884b10912378c5584035800e00bc1958910805f001c044802f007a01a4004803f026a009a018cc2f01063102017c37d005e0d8c01e8069064100be0038089005d00a601490d5006a4342014c0310052437a017c0070a9600f402a802f1d69016601e80168093001c0078517000e43a402c8703107a02f2023c04700910166031842e80ab00fc5a486c680933e8c02391ef009247b2002c00506bd00060008045807a007400a4001800200f602a8006800300741af801d00022f540b3803d001900769ef800680030034003803f239a0114105801d0001015e6f1800680a34984003404fa13e001a016c53b0059011e027804700b23e9a027c04f1f51009601288da804f430c85c80592179002601380090bce0024001800503d1002603480050012244a013c089000d00262a2856f0232302400480f306f20df4003832b2961002608c802700ae001c604854501122d2401f80510d8e0022028c089000a15145a4801918120dcc195806100be07a402885fb015d015e013801905420de2013c11918123b4401383791cca015c0508e0680af046460480190a8a0634768802706fa0de402b805d015e4af4195800680af06bc0018b29256d009e2a2818d035e39944988475268e516c14d80191812017401381d700ca001a004c37d00ae03cc12e800880d3021c00340638dba01643714037806e010c4fc405b8d9a2b22027c04f23e900a61ed802880b30f94014404f87ce00a2024c3fd0051011e1f680288087174401440398bba00a201ac3f1005100c61ef8028805b00fc528402b807e074a012c58908a1007e5f38cb718b632fc65d4007800e01b200ec21123c1002e01f801b26c6005a003c00700065122003c757000e007c1da4007800e0ed40058025105a1fe471c8650800f0ed40058025105a1fe471c802d000e125c01a801d06a20c9c29f401d876a002c012882d0ff20072003c3b5004a20b43fc800b000e164c1c8802d072a22ec014401d8ed200c2003c6cf0da2001c01a801d00322c9a00ec007057e002c012882d0ff238e468882bf000e00b401a86d1164e1eb41d3801d0d9231d200ec02b057e009441687df005a00d400e800700722fcc5f7872f15c100e615f82f5004900b61da8025105a1fe40058e3925e6001c0058025105a52ac1cc87f91c722a32003c3b5004a20b43b4800726c60ed40058025105a1fe471c86c9192d001e1da8025105a1fe400580350d4600e402d85e5000e38e408885eb299e2f2a003c3b5004a20b43fc800b1c721a8c01a8039000e2d0c4d240078072016c2a180350bca1a8c1da802d0086011c05385ff000e2dfc22740078056016c012882d0f9200d41c88007010221849794047806a0ed42ff9265004a20b43fc800b0b99010e0998327179500b601a85ff0059001e0038c1680730ed401288310016532c51140358d9200d4a2e81bd004a20b43fc800b0b1200e402d94cf29c236342c983911ada101c0274039a8ba06f401a800b003e0094416880b144500d6a2e81bd004a20b43fc800b1c7100c62c68074805f003c01486bf0d6e021c01c80470129008e1c980288033151401181fb10ca00c4037802f01460a1430e81f104b20df400c86c48063008c73280690a8a07ec0f08c4f0466096402140238a8a008c0188233094a30242b980490a224a3c09b8ed106f20df419394b08063008c768803506fa0de401885450f5e01642af840b05ba4ea41938d552771016601a899d004651041bc8ed1036a39942b38d0d006a008c044837d117e0cca021c37d06f218740f88c590d8a028c00cc6d700323b4201ac031006a3b4435a93b100ee0dcc20d94b0806b151412d80568047008c2a28b49005200c4043877a804715145a48005007e00d402180a31cca09141b3833300c60de405285e91a1a116c02c80f70c3a07c4362865d047e18bc075802280c700d42a28b49052e097407b805e808715141be86c704ba015a01ac545000a063c2ed806b006a010c043806c806b1514252818f256e30247328ef318c234cc01a829506f20bb4031406b806215145a4877b005100c643c803080cf17fc2a1805680cb145c04a8028804f009c04e4063804e0d4a02fc02706b10176013862280b3009c40f4057804e1b02027c2af064e05ba026c53d0055012e22180288087013ca2e4039804e010c1ac4031804e15142ff8d9103fa30b44ae8b2d03d900ae0158031009a003c025800500ae00a42868513146e005c54b800d154a4e743e88771269500c6543804d001e144c02c804d0062012c02b8039001e1434031805f00b9018e00785130a8a001403e405fa75231446ba405d86f22f449c18d748073003c28980050a8a011c96783f700c22dbc1b9938300710166013804b000a000c018854b0229015e02690e90055012e026942b0061011634a8041288500de2e48028802300440584031806200aa019c397005100c602690e9006201b40198017196a003c2868513011200a427a8037186a2c3c68d8d3b054e00fc00188f5072e34d201bc00f09ea00dc4e88aeb146d00de0078513152d00ce01b804b009a015c019832d001e145446f866927d9) (q (ReplayFast.packedGroup 4 0x440004009807e0022010c03f0075001600e8004803f000c0304001807e01440108001003e009c42480170d9a0192013c00100a2008400f813500be009a00fc54500a2017c5a4803f00a2017c023401180ba004403340098012007a003d42b000d010602080068027004c003406780120a8a032c009138d0056004801480c700241394061801229a202fc517000d017634b800680b3002457a40558012297a024c00914b900f60048a5a806f002453140358012299a018c00914d900be0048a6480530024516402580122d6a011d42f000d0086289800680331c14003400fa852001a004c0070112006400485e700b9002600c85e70032009403f8007005e00940078021007a01a40048055166604d4006832b061e016427a8035041603040118c2f1a1e00dc5eb4025800e008402a802f061e016400784f5004a00a415388f5004600cc6854029800e00f4034800900aa00bc599832b00620162012c0190092019a010c00900aa276200cc00900aa0064001802100ba2764003802f061e016400784f50181008601e80690012015400c8003166604d40144019807a07a2004c00700120094044800f005e378c02a832b061e016427a8019147e2b4c55682a71cce1a3c2448771004219641c88023006615d4547955b1579006600c803d0006) (ReplayFast.packedGroup 3 0x28e2003c01f000e002403040018002012a00cc00100c5005e00083bc80270004619401180023492005c00118f100260098016800f014c0038023000200dc00b800d009200cc01c8010800f00dc00c8021001600dc006800700720022010c02100be258200cc0190016008c01740198016009427a8019005d009601a80368043000402480330016005c01280590072008201ac03d008e15e401a40478002012402b805512fe00e4006400b8016011c03080031581011e366801f006e002e0068cc5001500ae2e28577005500fea378001809e16c4000400f8d7e003a01dc20b2349009e36686150069004601f80988003))) (q (ReplayFast.packedGroup 2 0x5400186cd158217dc003800503fe0074246925f0036277452184691942284c0af804d0d050026013802a8003016c004803f00060034003801d00321b34008801300160004016400980b60184003801d002a000c00b8007000a0034021800900664802004c043000e001400e800903ea00ea004c007003a) (q (ReplayFast.packedGroup 1 0x17c207800180020184003801d00060014005800d006e00bc00d8031001200a2005c045000d000600080058082001a000c00100b601840068007003a) (ReplayFast.packedGroup 0 0x610002003c32581670002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39461 : (runProg 6 (evenMask 217) (s39461,get4 s39461 0) p39461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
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
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h82 h84 h87 h93 h94 h99 h104 h112 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39461 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3783,Z6897,(R u1 Z4 1)⟩,⟨Z943,(R (R Z4772 u12 12) u76 76),(R Z7774 u116 116),Z943⟩,⟨Z1839,Z5415,Z1839,Z1839⟩,⟨(R Z2821 u117 117),(R Z6176 u80 80),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4047 u12 12) u76 76) u127 127),Z7059,(R (R Z193 u76 76) u84 84)⟩,⟨Z1195,(R (R (R Z4848 u12 12) u76 76) u127 127),Z1195,Z1195⟩,⟨(R Z2054 u48 48),(R (R Z5562 u93 93) u117 117),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3018,Z6500,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z396 1),(R Z4311 u127 127),(R Z7246 u116 116),(R u1 Z396 1)⟩,⟨Z1387,Z5007,Z1387,Z1387⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z5716 u127 127),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3382,(R Z6716 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z654,(R Z4636 u117 117),Z7572,Z654⟩,⟨(R u1 Z1663 1),(R Z5178 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z5960,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,Z6812,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3830,Z6926,(R u65 Z23 65)⟩,⟨(R Z992 u18 18),(R (R Z4794 u12 12) u76 76),(R Z7822 u99 99),(R Z992 u18 18)⟩,⟨Z1898,Z5435,Z1898,Z1898⟩,⟨Z2848,Z6248,Z2848,Z2848⟩⟩,⟨⟨Z284,(R Z4121 u84 84),(R Z7079 u80 80),Z284⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z4866 u12 12) u76 76),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u121 Z2126 121),(R Z5597 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3069 u127 127),(R Z6550 u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z466 u12 12),(R Z4400 u93 93),(R Z7292 u116 116),(R Z466 u12 12)⟩,⟨Z1409,(R Z5052 u117 117),Z1409,Z1409⟩,⟨(R (R Z2318 u46 46) u61 61),Z5766,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3445,Z6735,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z719 7),(R Z4707 u127 127),Z7599,(R u7 Z719 7)⟩,⟨Z1740,Z5210,Z1740,Z1740⟩,⟨Z2620,(R Z6012 u104 104),Z2620,Z2620⟩,⟨Z3644,Z6839,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3975 u12 12) u76 76),(R Z6964 u99 99),(R u1 Z40 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4811 u12 12) u76 76),(R (R Z7848 u104 104) u116 116),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1955,Z5496,Z1955,Z1955⟩,⟨Z2908,(R Z6312 u80 80),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z315 7),(R Z4172 u84 84),Z7134,(R u7 Z315 7)⟩,⟨(R (R Z1312 u18 18) u58 58),(R (R (R Z4893 u12 12) u76 76) u127 127),(R (R Z1312 u18 18) u58 58),(R (R Z1312 u18 18) u58 58)⟩,⟨Z2177,(R Z5646 u127 127),Z2177,Z2177⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6604 u99 99),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z515 u12 12),Z4464,Z7326,(R Z515 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5088 u84 84) u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z5803 u117 117),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3512,Z6755,Z3512,Z3512⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R (R Z4734 u12 12) u76 76),Z7634,(R (R Z784 u12 12) u48 48)⟩,⟨Z1761,Z5266,Z1761,Z1761⟩,⟨Z2668,Z6058,Z2668,Z2668⟩,⟨Z3691,Z6860,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4014 u12 12) u76 76),(R (R Z7020 u99 99) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z4830 u12 12) u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1986 7),(R Z5519 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),(R Z6424 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4243,(R Z7168 u116 116),(R u7 Z337 7)⟩,⟨Z1365,Z4941,Z1365,Z1365⟩,⟨Z2221,Z5693,Z2221,Z2221⟩,⟨Z3324,Z6664,Z3324,Z3324⟩⟩,⟨⟨Z615,(R Z4540 u117 117),(R (R Z7421 u80 80) u116 116),Z615⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5132 u84 84),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u112 Z2431 112),(R Z5856 u127 127),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3548,Z6776,Z3548,Z3548⟩⟩,⟨⟨(R u82 Z908 82),(R (R (R Z4752 u12 12) u76 76) u84 84),(R Z7739 u116 116),(R u82 Z908 82)⟩,⟨Z1822,(R Z5326 u127 127),Z1822,Z1822⟩,⟨Z2684,(R Z6112 u80 80),Z2684,Z2684⟩,⟨Z3737,(R Z6879 u116 116),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3789,Z6901,(R u1 Z9 1)⟩,⟨(R Z967 u84 84),(R (R Z4776 u12 12) u76 76),(R Z7792 u116 116),(R Z967 u84 84)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5420 u93 93),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2828,Z6194,Z2828,Z2828⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4060,(R Z7063 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1200,(R (R Z4853 u12 12) u76 76),Z1200,Z1200⟩,⟨(R u57 Z2086 57),(R Z5575 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),(R Z6514 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4334,Z7262,(R u65 Z421 65)⟩,⟨Z1391,Z5013,Z1391,Z1391⟩,⟨Z2271,(R Z5739 u117 117),Z2271,Z2271⟩,⟨Z3388,Z6722,Z3388,Z3388⟩⟩,⟨⟨Z683,Z4644,(R Z7586 u116 116),Z683⟩,⟨(R u65 Z1694 65),(R (R Z5183 u84 84) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z5980,Z2560,Z2560⟩,⟨Z3596,Z6817,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3841,(R Z6936 u80 80),(R u65 Z27 65)⟩,⟨Z1025,(R (R (R Z4798 u12 12) u76 76) u127 127),(R (R Z7826 u99 99) u104 104),Z1025⟩,⟨(R Z1920 u117 117),Z5441,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6264,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z293,(R Z4130 u84 84),Z7096,Z293⟩,⟨(R u57 Z1242 57),(R (R Z4871 u12 12) u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2138,(R Z5616 u127 127),Z2138,Z2138⟩,⟨(R Z3095 u58 58),(R Z6562 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z483,(R Z4415 u93 93),(R Z7298 u80 80),Z483⟩,⟨Z1424,(R (R Z5059 u84 84) u93 93),Z1424,Z1424⟩,⟨Z2325,(R Z5782 u127 127),Z2325,Z2325⟩,⟨Z3469,Z6739,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z725 7),(R Z4716 u117 117),Z7606,(R u7 Z725 7)⟩,⟨Z1746,(R (R Z5234 u93 93) u127 127),Z1746,Z1746⟩,⟨Z2634,(R Z6024 u116 116),Z2634,Z2634⟩,⟨Z3651,(R Z6846 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3988 u12 12) u76 76),(R Z6969 u116 116),(R u65 Z63 65)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z4816 u12 12) u76 76) u93 93),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨Z1960,(R Z5502 u127 127),Z1960,Z1960⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6328 u80 80),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4187 u84 84) u127 127),Z7146,(R u71 Z319 71)⟩,⟨Z1317,(R (R (R Z4897 u12 12) u76 76) u127 127),Z1317,Z1317⟩,⟨Z2187,Z5650,Z2187,Z2187⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6620,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z531,Z4484,(R Z7360 u116 116),Z531⟩,⟨Z1557,(R (R Z5102 u84 84) u93 93),Z1557,Z1557⟩,⟨(R u126 Z2393 126),(R Z5816 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3522,(R Z6759 u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z4739 u12 12) u76 76),(R Z7683 u116 116),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1770,Z5289,Z1770,Z1770⟩,⟨Z2672,(R Z6076 u99 99),Z2672,Z2672⟩,⟨Z3708,(R Z6865 u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4020 u12 12) u76 76),(R (R Z7029 u104 104) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z4835 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R (R Z5528 u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),(R Z6442 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4251 u127 127),(R Z7173 u80 80),(R u7 Z341 7)⟩,⟨Z1372,(R Z4965 u127 127),Z1372,Z1372⟩,⟨(R Z2236 u99 99),(R Z5697 u127 127),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3351,(R (R Z6682 u104 104) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z625,(R Z4551 u127 127),(R (R Z7459 u80 80) u116 116),Z625⟩,⟨Z1611,(R (R Z5137 u84 84) u127 127),Z1611,Z1611⟩,⟨(R u112 Z2481 112),(R Z5863 u117 117),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3564,(R Z6785 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R (R u82 Z912 82) u84 84),(R (R (R Z4756 u12 12) u76 76) u84 84),Z7747,(R (R u82 Z912 82) u84 84)⟩,⟨Z1826,Z5350,Z1826,Z1826⟩,⟨Z2692,Z6130,Z2692,Z2692⟩,⟨Z3750,Z6884,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,(R Z6912 u104 104),(R u1 Z15 1)⟩,⟨Z977,(R (R Z4782 u12 12) u76 76),(R (R Z7801 u99 99) u116 116),Z977⟩,⟨Z1871,(R Z5425 u93 93),Z1871,Z1871⟩,⟨Z2832,Z6212,Z2832,Z2832⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4080,(R Z7069 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1206,(R (R Z4857 u12 12) u76 76),Z1206,Z1206⟩,⟨(R u57 Z2099 57),(R (R Z5580 u93 93) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3032 57),(R Z6528 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4352,(R Z7267 u104 104),(R u65 Z428 65)⟩,⟨Z1395,Z5027,Z1395,Z1395⟩,⟨(R u112 Z2279 112),(R Z5747 u117 117),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3417,(R Z6726 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z703 u94 94),Z4684,(R Z7590 u99 99),(R Z703 u94 94)⟩,⟨Z1712,(R (R Z5187 u84 84) u117 117),Z1712,Z1712⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),Z5992,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,⟨Z3613,Z6821,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R Z6940 u80 80),(R u65 Z31 65)⟩,⟨Z1041,(R (R Z4802 u12 12) u76 76),(R (R Z7832 u99 99) u116 116),Z1041⟩,⟨Z1924,(R Z5463 u127 127),Z1924,Z1924⟩,⟨(R u64 Z2883 64),(R Z6276 u104 104),(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z297,(R Z4140 u84 84),Z7104,Z297⟩,⟨(R u121 Z1270 121),(R (R (R Z4875 u12 12) u76 76) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5627,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),(R Z6576 u99 99),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z487 u76 76),Z4434,(R (R Z7302 u80 80) u104 104),(R Z487 u76 76)⟩,⟨(R Z1442 u84 84),(R Z5065 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2344,(R Z5787 u127 127),Z2344,Z2344⟩,⟨Z3475,(R Z6743 u104 104),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z748 71),Z4724,(R (R Z7616 u99 99) u116 116),(R u71 Z748 71)⟩,⟨Z1752,Z5242,Z1752,Z1752⟩,⟨Z2657,Z6036,Z2657,Z2657⟩,⟨Z3663,Z6850,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z3999 u12 12) u76 76),(R Z6990 u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1103 82),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z1972 u104 104),(R Z5509 u93 93),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2941 57),(R (R Z6344 u80 80) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4204,(R (R Z7153 u99 99) u104 104),(R u71 Z326 71)⟩,⟨Z1341,(R (R Z4901 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2196,(R Z5659 u117 117),Z2196,Z2196⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (R Z6636 u99 99) u104 104),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z541 u76 76),Z4504,(R (R Z7381 u99 99) u116 116),(R Z541 u76 76)⟩,⟨Z1568,(R (R Z5113 u84 84) u93 93),Z1568,Z1568⟩,⟨Z2420,(R Z5832 u117 117),Z2420,Z2420⟩,⟨Z3528,Z6763,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4743 u12 12) u76 76),(R (R Z7713 u99 99) u104 104),(R u65 Z851 65)⟩,⟨Z1788,(R Z5306 u127 127),Z1788,Z1788⟩,⟨Z2676,(R Z6084 u104 104),Z2676,Z2676⟩,⟨Z3715,(R Z6869 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4032 u12 12) u76 76),(R Z7036 u116 116),(R Z163 u12 12)⟩,⟨(R u7 Z1146 7),(R (R Z4839 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),(R (R Z5538 u93 93) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z6460,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4272,(R Z7186 u116 116),(R u71 Z361 71)⟩,⟨Z1376,(R Z4977 u93 93),Z1376,Z1376⟩,⟨(R Z2240 u99 99),(R Z5701 u127 127),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3357,(R Z6696 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z638,Z4584,(R (R (R Z7472 u80 80) u99 99) u116 116),Z638⟩,⟨(R u64 Z1626 64),(R (R Z5156 u84 84) u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R Z5867 u127 127),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩,⟨Z3570,(R Z6789 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R (R u82 Z916 82) u84 84),(R (R (R Z4760 u12 12) u76 76) u84 84),(R Z7753 u99 99),(R (R u82 Z916 82) u84 84)⟩,⟨Z1830,Z5371,Z1830,Z1830⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6144 u99 99),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3756,Z6889,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3809,Z6922,(R u65 Z19 65)⟩,⟨Z987,(R (R Z4787 u12 12) u76 76),(R Z7817 u116 116),Z987⟩,⟨Z1893,(R (R Z5430 u93 93) u127 127),Z1893,Z1893⟩,⟨Z2839,(R Z6228 u116 116),Z2839,Z2839⟩⟩,⟨⟨Z267,(R Z4108 u117 117),(R Z7074 u80 80),Z267⟩,⟨Z1224,(R (R Z4862 u12 12) u76 76),Z1224,Z1224⟩,⟨(R u121 Z2119 121),(R Z5584 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),Z6538,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z440,(R Z4376 u93 93),(R Z7281 u116 116),Z440⟩,⟨Z1401,Z5034,Z1401,Z1401⟩,⟨(R Z2292 u76 76),(R Z5752 u127 127),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3428,Z6730,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),(R Z4692 u127 127),Z7594,(R u7 Z710 7)⟩,⟨Z1729,(R (R Z5191 u84 84) u127 127),Z1729,Z1729⟩,⟨(R u82 Z2605 82),(R Z6002 u99 99),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3635,(R Z6827 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z6960,Z35⟩,⟨Z1049,(R (R Z4807 u12 12) u76 76),(R Z7840 u116 116),Z1049⟩,⟨Z1937,Z5483,Z1937,Z1937⟩,⟨(R u64 Z2887 64),(R Z6300 u80 80),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4160 u84 84),(R Z7130 u99 99),(R u7 Z306 7)⟩,⟨(R Z1282 u93 93),(R (R (R Z4882 u12 12) u76 76) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2164,(R Z5642 u127 127),Z2164,Z2164⟩,⟨(R u126 Z3198 126),(R Z6594 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z491,Z4452,Z7322,Z491⟩,⟨Z1461,(R Z5073 u84 84),Z1461,Z1461⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z5792 u117 117),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3503,Z6748,Z3503,Z3503⟩⟩,⟨⟨(R Z779 u12 12),(R Z4730 u127 127),(R Z7626 u104 104),(R Z779 u12 12)⟩,⟨Z1756,Z5255,Z1756,Z1756⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6044 u80 80),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3675,(R Z6856 u99 99),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4008 u12 12) u76 76),(R Z7007 u116 116),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1114 82),(R (R Z4826 u12 12) u76 76),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z1976 u104 104),(R Z5515 u93 93),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6410,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4232,Z7160,(R (R u71 Z333 71) u87 87)⟩,⟨Z1352,(R Z4919 u84 84),Z1352,Z1352⟩,⟨Z2212,Z5682,Z2212,Z2212⟩,⟨Z3319,(R (R Z6646 u99 99) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z599,(R Z4512 u127 127),(R Z7412 u80 80),Z599⟩,⟨Z1579,(R Z5121 u84 84),Z1579,Z1579⟩,⟨(R Z2426 u48 48),(R Z5836 u127 127),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3534,Z6771,Z3534,Z3534⟩⟩,⟨⟨(R u82 Z895 82),(R (R Z4748 u12 12) u76 76),(R Z7728 u116 116),(R u82 Z895 82)⟩,⟨Z1818,(R Z5311 u127 127),Z1818,Z1818⟩,⟨Z2680,Z6098,Z2680,Z2680⟩,⟨Z3727,(R Z6875 u104 104),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4040 u12 12) u76 76),(R Z7051 u116 116),(R Z189 u76 76)⟩,⟨Z1187,(R (R Z4844 u12 12) u76 76),Z1187,Z1187⟩,⟨Z2036,(R (R Z5550 u93 93) u127 127),Z2036,Z2036⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6476 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,(R Z4300 u117 117),(R Z7220 u99 99),Z387⟩,⟨Z1381,Z4989,Z1381,Z1381⟩,⟨Z2245,Z5705,Z2245,Z2245⟩,⟨Z3375,(R Z6712 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z650 u93 93),Z4615,(R (R Z7486 u80 80) u116 116),(R Z650 u93 93)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5168 u84 84) u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2512 57),(R (R Z5871 u117 117) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3581,Z6808,Z3581,Z3581⟩⟩,⟨⟨Z938,(R (R (R Z4765 u12 12) u76 76) u84 84),Z7765,Z938⟩,⟨Z1835,(R Z5389 u127 127),Z1835,Z1835⟩,⟨(R u126 Z2813 126),(R Z6162 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3776,Z6893,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,Z6898,(R u1 Z5 1)⟩,⟨Z958,(R (R Z4773 u12 12) u76 76),(R (R Z7777 u99 99) u104 104),Z958⟩,⟨Z1842,(R Z5416 u127 127),Z1842,Z1842⟩,⟨Z2825,Z6184,Z2825,Z2825⟩⟩,⟨⟨Z194,(R (R (R Z4048 u12 12) u76 76) u127 127),Z7060,Z194⟩,⟨Z1197,(R (R Z4849 u12 12) u76 76),Z1197,Z1197⟩,⟨(R Z2055 u48 48),(R Z5563 u93 93),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3019 57),Z6502,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4312 u127 127),(R Z7255 u116 116),(R u1 Z398 1)⟩,⟨Z1388,(R Z5008 u117 117),Z1388,Z1388⟩,⟨(R (R Z2267 u12 12) u48 48),Z5720,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3384,Z6718,Z3384,Z3384⟩⟩,⟨⟨Z657,Z4639,Z7575,Z657⟩,⟨(R u1 Z1666 1),(R Z5180 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z5964,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,(R Z6813 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3833,Z6928,(R u65 Z24 65)⟩,⟨(R Z994 u18 18),(R (R (R Z4795 u12 12) u76 76) u117 117),(R (R Z7823 u99 99) u104 104),(R Z994 u18 18)⟩,⟨Z1899,Z5437,Z1899,Z1899⟩,⟨Z2849,Z6252,Z2849,Z2849⟩⟩,⟨⟨Z287,(R Z4122 u84 84),(R (R Z7080 u80 80) u116 116),Z287⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R (R Z4867 u12 12) u76 76) u127 127),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u121 Z2128 121),Z5606,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,(R Z6552 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z472,(R Z4402 u93 93),(R Z7294 u80 80),Z472⟩,⟨Z1412,(R (R Z5053 u117 117) u127 127),Z1412,Z1412⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5767 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3446,Z6736,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z720 7),(R Z4708 u127 127),Z7602,(R u7 Z720 7)⟩,⟨Z1741,(R Z5221 u127 127),Z1741,Z1741⟩,⟨Z2623,Z6016,Z2623,Z2623⟩,⟨Z3645,(R Z6841 u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3976 u12 12) u76 76),Z6965,(R u1 Z42 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z4812 u12 12) u76 76) u127 127),(R Z7849 u116 116),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1956,(R Z5498 u127 127),Z1956,Z1956⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6316 u80 80),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4180 u84 84),(R Z7135 u116 116),(R u7 Z316 7)⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z4894 u12 12) u76 76) u117 117),(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨Z2183,(R Z5647 u117 117),Z2183,Z2183⟩,⟨(R u64 Z3220 64),(R Z6610 u104 104),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4466 u127 127),(R Z7327 u104 104),(R Z517 u12 12)⟩,⟨Z1553,(R Z5089 u84 84),Z1553,Z1553⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z5807 u117 117),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3515,Z6756,Z3515,Z3515⟩⟩,⟨⟨Z811,(R (R Z4736 u12 12) u76 76),(R Z7650 u116 116),Z811⟩,⟨Z1762,(R Z5276 u127 127),Z1762,Z1762⟩,⟨Z2669,Z6062,Z2669,Z2669⟩,⟨Z3692,(R Z6861 u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4015 u12 12) u76 76),(R Z7021 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z4832 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R (R Z5520 u93 93) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2954 121),Z6428,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4244,Z7169,(R u7 Z338 7)⟩,⟨Z1368,(R Z4951 u127 127),Z1368,Z1368⟩,⟨Z2222,(R Z5694 u117 117),Z2222,Z2222⟩,⟨Z3326,(R Z6668 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z620,Z4543,(R (R Z7442 u80 80) u116 116),Z620⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5133 u84 84),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u112 Z2432 112),Z5860,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3550,Z6778,Z3550,Z3550⟩⟩,⟨⟨(R u82 Z909 82),(R (R (R Z4753 u12 12) u76 76) u84 84),(R Z7741 u99 99),(R u82 Z909 82)⟩,⟨Z1823,(R Z5338 u93 93),Z1823,Z1823⟩,⟨Z2685,Z6120,Z2685,Z2685⟩,⟨Z3738,(R Z6881 u116 116),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3792,Z6904,(R u1 Z12 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z4778 u12 12) u76 76),Z7793,(R (R Z968 u84 84) u87 87)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z5421 u93 93),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2829,Z6196,Z2829,Z2829⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4068 u93 93),Z7064,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1201,(R (R Z4854 u12 12) u76 76),Z1201,Z1201⟩,⟨(R u57 Z2089 57),(R (R Z5576 u93 93) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),(R Z6516 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4340,(R Z7263 u116 116),(R u65 Z422 65)⟩,⟨Z1392,Z5019,Z1392,Z1392⟩,⟨(R u112 Z2273 112),Z5740,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3390,Z6723,Z3390,Z3390⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4646 u127 127),Z7587,(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1695 65),(R Z5184 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5984,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3609,Z6818,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R Z6937 u80 80),(R u65 Z28 65)⟩,⟨Z1027,(R (R (R Z4799 u12 12) u76 76) u93 93),(R Z7827 u99 99),Z1027⟩,⟨(R Z1921 u117 117),Z5443,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6266 u99 99),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z294,(R Z4131 u84 84),Z7097,Z294⟩,⟨(R u57 Z1244 57),(R (R (R Z4872 u12 12) u76 76) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2145,Z5623,Z2145,Z2145⟩,⟨Z3107,(R Z6564 u116 116),Z3107,Z3107⟩⟩,⟨⟨Z484,(R Z4416 u93 93),(R Z7299 u80 80),Z484⟩,⟨Z1427,(R Z5060 u84 84),Z1427,Z1427⟩,⟨Z2334,(R Z5784 u117 117),Z2334,Z2334⟩,⟨Z3470,Z6740,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4719 u117 117) u127 127),(R Z7607 u104 104),(R u71 Z742 71)⟩,⟨Z1749,Z5235,Z1749,Z1749⟩,⟨Z2635,Z6028,Z2635,Z2635⟩,⟨Z3653,Z6847,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z3990 u12 12) u76 76),Z6970,(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z4817 u12 12) u76 76) u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1968,(R (R Z5505 u117 117) u127 127),Z1968,Z1968⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z6332 u80 80) u104 104),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4188 u84 84) u127 127),(R Z7147 u104 104),(R u71 Z320 71)⟩,⟨(R u82 Z1322 82),(R (R (R Z4898 u12 12) u76 76) u117 117),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2188,(R Z5651 u127 127),Z2188,Z2188⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6622 u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z535,Z4492,Z7367,Z535⟩,⟨Z1560,(R (R Z5103 u84 84) u93 93),Z1560,Z1560⟩,⟨(R u126 Z2394 126),(R Z5828 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3524,Z6760,Z3524,Z3524⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z4740 u12 12) u76 76),(R Z7687 u116 116),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1771,Z5290,Z1771,Z1771⟩,⟨Z2673,Z6078,Z2673,Z2673⟩,⟨Z3710,(R Z6866 u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4028 u12 12) u76 76),(R Z7030 u104 104),Z141⟩,⟨(R u7 Z1141 7),(R (R Z4836 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R Z5530 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),(R Z6444 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4252 u127 127),Z7175,(R u7 Z342 7)⟩,⟨Z1373,(R Z4968 u93 93),Z1373,Z1373⟩,⟨(R Z2237 u99 99),(R Z5698 u117 117),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3352,(R (R Z6684 u104 104) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z626,(R Z4552 u127 127),(R (R Z7461 u80 80) u99 99),Z626⟩,⟨Z1612,(R Z5140 u84 84),Z1612,Z1612⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),(R Z5864 u117 117),(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3566,(R (R Z6786 u80 80) u99 99),Z3566,Z3566⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R (R Z4757 u12 12) u76 76) u84 84),(R Z7748 u99 99),(R (R u82 Z913 82) u84 84)⟩,⟨Z1827,(R Z5351 u127 127),Z1827,Z1827⟩,⟨Z2735,Z6132,Z2735,Z2735⟩,⟨Z3752,Z6885,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3805,(R Z6915 u116 116),(R u1 Z16 1)⟩,⟨Z978,(R (R (R Z4783 u12 12) u76 76) u127 127),(R Z7808 u104 104),Z978⟩,⟨Z1879,(R Z5426 u93 93),Z1879,Z1879⟩,⟨Z2834,(R Z6216 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4092,(R Z7070 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1207,(R (R (R Z4858 u12 12) u76 76) u127 127),Z1207,Z1207⟩,⟨(R u121 Z2112 121),(R (R Z5581 u93 93) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3033 57),Z6532,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4356 u117 117),(R (R Z7273 u99 99) u104 104),(R u65 Z430 65)⟩,⟨Z1396,(R Z5028 u127 127),Z1396,Z1396⟩,⟨(R u112 Z2280 112),(R (R Z5749 u117 117) u127 127),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3422,Z6727,Z3422,Z3422⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4687,Z7591,(R (R Z704 u80 80) u94 94)⟩,⟨Z1723,(R (R Z5188 u84 84) u117 117),Z1723,Z1723⟩,⟨(R (R (R Z2586 u18 18) u54 54) u58 58),Z5996,(R (R (R Z2586 u18 18) u54 54) u58 58),(R (R (R Z2586 u18 18) u54 54) u58 58)⟩,⟨Z3620,(R Z6822 u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R Z6942 u80 80),(R u65 Z32 65)⟩,⟨Z1044,(R (R Z4803 u12 12) u76 76),(R Z7834 u104 104),Z1044⟩,⟨Z1925,(R Z5472 u127 127),Z1925,Z1925⟩,⟨Z2884,Z6284,Z2884,Z2884⟩⟩,⟨⟨Z298,(R Z4144 u84 84),(R Z7105 u116 116),Z298⟩,⟨(R u121 Z1271 121),(R (R Z4878 u12 12) u76 76),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2160 u58 58),Z5629,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6580,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),Z4440,(R Z7303 u80 80),(R Z488 u76 76)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5069 u84 84) u117 117),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2345,(R Z5788 u127 127),Z2345,Z2345⟩,⟨Z3498,Z6744,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z749 71),(R Z4726 u127 127),(R Z7621 u116 116),(R u71 Z749 71)⟩,⟨Z1753,Z5245,Z1753,Z1753⟩,⟨(R (R Z2660 u99 99) u116 116),Z6038,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3665,(R Z6851 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4002 u12 12) u76 76),Z6992,(R u65 Z68 65)⟩,⟨Z1105,(R (R (R Z4823 u12 12) u76 76) u93 93),Z1105,Z1105⟩,⟨(R Z1973 u104 104),(R Z5511 u93 93),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2945 57),(R Z6348 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4211,(R Z7154 u99 99),(R u71 Z327 71)⟩,⟨Z1346,(R (R (R Z4902 u12 12) u76 76) u127 127),Z1346,Z1346⟩,⟨Z2198,Z5661,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6638 u99 99),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R Z543 u76 76),Z4506,(R (R Z7390 u104 104) u116 116),(R Z543 u76 76)⟩,⟨Z1574,(R (R (R Z5114 u84 84) u93 93) u127 127),Z1574,Z1574⟩,⟨(R Z2422 u48 48),(R Z5833 u117 117),(R Z2422 u48 48),(R Z2422 u48 48)⟩,⟨Z3530,(R Z6764 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4745 u12 12) u76 76),(R (R Z7716 u99 99) u116 116),(R u65 Z853 65)⟩,⟨Z1789,(R Z5307 u117 117),Z1789,Z1789⟩,⟨Z2677,Z6090,Z2677,Z2677⟩,⟨Z3716,Z6871,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4035 u12 12) u76 76) u117 117),Z7037,Z164⟩,⟨(R u7 Z1148 7),(R (R Z4840 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),(R Z5540 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z6464,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4284,(R (R Z7200 u80 80) u116 116),(R u71 Z363 71)⟩,⟨Z1377,(R (R Z4978 u93 93) u127 127),Z1377,Z1377⟩,⟨(R Z2241 u99 99),(R Z5702 u117 117),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3359,(R Z6704 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z646 u93 93),Z4590,(R (R Z7477 u80 80) u116 116),(R Z646 u93 93)⟩,⟨Z1637,(R Z5163 u84 84),Z1637,Z1637⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R Z5868 u127 127),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩,⟨Z3572,(R (R Z6791 u80 80) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z917,(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z7757 u116 116),Z917⟩,⟨Z1831,(R Z5372 u127 127),Z1831,Z1831⟩,⟨(R (R Z2744 u54 54) u61 61),Z6148,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3757,Z6890,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,Z6923,(R u65 Z20 65)⟩,⟨Z988,(R (R Z4790 u12 12) u76 76),(R (R Z7818 u99 99) u104 104),Z988⟩,⟨Z1894,Z5431,Z1894,Z1894⟩,⟨Z2840,Z6232,Z2840,Z2840⟩⟩,⟨⟨Z268,Z4115,(R (R Z7075 u80 80) u99 99),Z268⟩,⟨Z1228,(R (R Z4863 u12 12) u76 76),Z1228,Z1228⟩,⟨(R u121 Z2121 121),(R (R Z5585 u93 93) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3058 121),(R Z6542 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z459,(R Z4380 u93 93),(R (R Z7285 u104 104) u116 116),Z459⟩,⟨Z1403,(R Z5047 u117 117),Z1403,Z1403⟩,⟨Z2295,Z5753,Z2295,Z2295⟩,⟨Z3430,Z6731,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z713 7),(R Z4696 u117 117),(R Z7595 u116 116),(R u7 Z713 7)⟩,⟨Z1734,(R (R Z5192 u84 84) u127 127),Z1734,Z1734⟩,⟨(R Z2607 u116 116),(R Z6004 u99 99),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3637,Z6828,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,Z6961,(R u1 Z36 1)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z4808 u12 12) u76 76),(R Z7842 u116 116),(R (R Z1070 u87 87) u93 93)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5484 u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2888,(R Z6304 u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z308 7),(R Z4167 u84 84),Z7131,(R u7 Z308 7)⟩,⟨Z1288,(R (R (R Z4890 u12 12) u76 76) u117 117),Z1288,Z1288⟩,⟨Z2169,(R Z5643 u117 117),Z2169,Z2169⟩,⟨(R u126 Z3204 126),(R Z6596 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4455 u117 117),Z7323,(R Z492 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5077 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z5793,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3505,(R Z6749 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z4731 u127 127),(R Z7628 u116 116),(R (R Z780 u12 12) u48 48)⟩,⟨Z1758,Z5256,Z1758,Z1758⟩,⟨(R (R Z2664 u99 99) u116 116),Z6050,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3677,Z6857,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4010 u12 12) u76 76),(R Z7011 u104 104),Z88⟩,⟨(R u82 Z1115 82),(R (R Z4827 u12 12) u76 76),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1977,(R Z5516 u93 93),Z1977,Z1977⟩,⟨(R u121 Z2949 121),Z6412,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z334,Z4236,(R Z7161 u116 116),Z334⟩,⟨Z1358,(R (R Z4920 u84 84) u127 127),Z1358,Z1358⟩,⟨Z2213,(R Z5683 u117 117),Z2213,Z2213⟩,⟨Z3320,(R (R Z6648 u99 99) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z602,Z4524,(R Z7413 u80 80),Z602⟩,⟨Z1585,(R Z5122 u84 84),Z1585,Z1585⟩,⟨Z2427,(R Z5853 u117 117),Z2427,Z2427⟩,⟨Z3545,(R Z6772 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u82 Z897 82),(R (R Z4749 u12 12) u76 76),(R Z7732 u116 116),(R u82 Z897 82)⟩,⟨Z1819,(R Z5312 u127 127),Z1819,Z1819⟩,⟨Z2681,Z6100,Z2681,Z2681⟩,⟨Z3729,(R (R Z6876 u104 104) u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4042 u12 12) u76 76),Z7055,(R Z190 u84 84)⟩,⟨Z1191,(R (R (R Z4845 u12 12) u76 76) u117 117),Z1191,Z1191⟩,⟨Z2042,(R Z5551 u93 93),Z2042,Z2042⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6484,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4303,(R Z7225 u116 116),(R u1 Z389 1)⟩,⟨Z1384,(R Z4990 u127 127),Z1384,Z1384⟩,⟨Z2250,(R Z5706 u127 127),Z2250,Z2250⟩,⟨Z3376,Z6713,Z3376,Z3376⟩⟩,⟨⟨(R Z651 u93 93),Z4616,(R (R Z7488 u80 80) u116 116),(R Z651 u93 93)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5169 u84 84),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u57 Z2518 57),(R Z5872 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3583,Z6809,Z3583,Z3583⟩⟩,⟨⟨Z940,(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z7766 u116 116),Z940⟩,⟨Z1836,Z5395,Z1836,Z1836⟩,⟨(R u126 Z2815 126),(R Z6164 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3778,(R Z6894 u99 99),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R Z6899 u116 116),(R u1 Z6 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z4774 u12 12) u76 76),(R (R Z7780 u99 99) u116 116),(R (R Z964 u84 84) u87 87)⟩,⟨Z1859,(R Z5417 u127 127),Z1859,Z1859⟩,⟨Z2826,Z6188,Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4052 u84 84),(R Z7061 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1198,(R (R Z4850 u12 12) u76 76),Z1198,Z1198⟩,⟨(R Z2056 u48 48),(R Z5564 u93 93),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3020 57),(R Z6508 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4316 u93 93),Z7256,(R u65 Z415 65)⟩,⟨Z1389,Z5010,Z1389,Z1389⟩,⟨(R u112 Z2269 112),Z5723,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3385,Z6719,Z3385,Z3385⟩⟩,⟨⟨Z663,Z4640,(R Z7576 u116 116),Z663⟩,⟨(R u1 Z1672 1),(R Z5181 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z5968,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,Z6815,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3837,(R Z6933 u80 80),(R u65 Z25 65)⟩,⟨Z995,(R (R Z4796 u12 12) u76 76),(R (R Z7824 u99 99) u104 104),Z995⟩,⟨(R Z1918 u117 117),Z5438,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2857,Z6256,Z2857,Z2857⟩⟩,⟨⟨Z289,(R Z4123 u84 84),(R Z7081 u80 80),Z289⟩,⟨Z1235,(R (R Z4868 u12 12) u76 76),Z1235,Z1235⟩,⟨Z2131,(R Z5607 u127 127),Z2131,Z2131⟩,⟨(R u64 Z3088 64),Z6556,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z473,(R Z4404 u93 93),(R Z7295 u80 80),Z473⟩,⟨(R Z1415 u12 12),Z5054,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5778 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3447,Z6737,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z722 7),(R Z4711 u117 117),(R Z7603 u116 116),(R u7 Z722 7)⟩,⟨Z1743,(R Z5222 u93 93),Z1743,Z1743⟩,⟨Z2625,Z6020,Z2625,Z2625⟩,⟨Z3647,Z6842,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z3978 u12 12) u76 76) u84 84),(R Z6966 u104 104),(R u1 Z44 1)⟩,⟨Z1076,(R (R (R Z4813 u12 12) u76 76) u93 93),(R Z7851 u116 116),Z1076⟩,⟨Z1957,(R Z5499 u117 117),Z1957,Z1957⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6318 u80 80),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4183 u84 84),(R Z7143 u116 116),(R u7 Z317 7)⟩,⟨(R (R (R Z1314 u18 18) u30 30) u58 58),(R (R Z4895 u12 12) u76 76),(R (R (R Z1314 u18 18) u30 30) u58 58),(R (R (R Z1314 u18 18) u30 30) u58 58)⟩,⟨Z2185,(R Z5648 u117 117),Z2185,Z2185⟩,⟨(R u64 Z3221 64),(R Z6612 u104 104),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4468 u127 127),Z7329,(R Z518 u12 12)⟩,⟨Z1554,(R Z5091 u84 84),Z1554,Z1554⟩,⟨(R u126 (R u112 Z2390 112) 126),Z5808,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3519,(R Z6757 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4737 u12 12) u76 76) u93 93),(R (R Z7671 u99 99) u116 116),(R u1 Z823 1)⟩,⟨Z1763,Z5283,Z1763,Z1763⟩,⟨Z2670,Z6068,Z2670,Z2670⟩,⟨Z3696,(R Z6863 u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4016 u12 12) u76 76),Z7024,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z4833 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R Z5524 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),(R Z6432 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4247,(R Z7170 u116 116),(R u7 Z339 7)⟩,⟨Z1369,Z4955,Z1369,Z1369⟩,⟨Z2225,Z5695,Z2225,Z2225⟩,⟨Z3328,Z6672,Z3328,Z3328⟩⟩,⟨⟨Z621,Z4547,(R Z7444 u80 80),Z621⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5135 u84 84),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u112 Z2434 112),(R Z5861 u127 127),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3551,(R Z6780 u80 80),Z3551,Z3551⟩⟩,⟨⟨(R u82 Z910 82),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R Z7743 u104 104),(R u82 Z910 82)⟩,⟨Z1824,(R (R Z5339 u93 93) u127 127),Z1824,Z1824⟩,⟨Z2686,Z6124,Z2686,Z2686⟩,⟨Z3739,Z6882,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3795,Z6909,(R u1 Z13 1)⟩,⟨Z975,(R (R Z4779 u12 12) u76 76),(R (R Z7798 u99 99) u104 104),Z975⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5422 u93 93),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2830,Z6200,Z2830,Z2830⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4072,(R Z7066 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1203,(R (R (R Z4855 u12 12) u76 76) u117 117),Z1203,Z1203⟩,⟨(R u57 Z2093 57),(R (R Z5577 u93 93) u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3030 57),Z6524,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4346,(R Z7265 u99 99),(R u65 Z424 65)⟩,⟨Z1393,(R Z5020 u127 127),Z1393,Z1393⟩,⟨(R u112 Z2274 112),Z5741,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3413,(R Z6724 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4679 u117 117),Z7588,(R (R Z701 u80 80) u94 94)⟩,⟨(R u65 Z1703 65),(R Z5185 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2582 u18 18) u54 54) u58 58),Z5988,(R (R (R Z2582 u18 18) u54 54) u58 58),(R (R (R Z2582 u18 18) u54 54) u58 58)⟩,⟨Z3610,Z6819,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R Z6938 u80 80),(R u65 Z29 65)⟩,⟨Z1032,(R (R Z4800 u12 12) u76 76),(R (R Z7828 u99 99) u116 116),Z1032⟩,⟨(R Z1922 u117 117),(R Z5453 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6268 u99 99),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z295,(R Z4132 u84 84),(R Z7100 u99 99),Z295⟩,⟨(R u57 Z1248 57),(R (R Z4873 u12 12) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,(R Z5624 u127 127),Z2151,Z2151⟩,⟨(R (R Z3118 u116 116) u128 128),Z6568,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z485,(R (R Z4420 u93 93) u127 127),(R (R Z7300 u80 80) u99 99),Z485⟩,⟨Z1433,(R Z5061 u84 84),Z1433,Z1433⟩,⟨Z2336,(R (R Z5785 u117 117) u127 127),Z2336,Z2336⟩,⟨Z3471,(R Z6741 u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4720 u117 117) u127 127),(R Z7612 u99 99),(R u71 Z745 71)⟩,⟨Z1750,Z5238,Z1750,Z1750⟩,⟨Z2637,Z6030,Z2637,Z2637⟩,⟨Z3656,Z6848,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3992 u12 12) u76 76),Z6976,(R u65 Z65 65)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z4820 u12 12) u76 76) u93 93),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨Z1969,(R Z5507 u127 127),Z1969,Z1969⟩,⟨(R u57 Z2939 57),(R Z6340 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4191,Z7148,(R u71 Z322 71)⟩,⟨(R u82 Z1328 82),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2189,(R Z5652 u127 127),Z2189,Z2189⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6632 u99 99),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z538,Z4496,(R Z7370 u99 99),Z538⟩,⟨Z1564,(R (R Z5107 u84 84) u93 93),Z1564,Z1564⟩,⟨Z2401,Z5829,Z2401,Z2401⟩,⟨Z3525,Z6761,Z3525,Z3525⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z4741 u12 12) u76 76),Z7688,(R u82 (R u65 Z847 65) 82)⟩,⟨Z1773,(R Z5303 u117 117),Z1773,Z1773⟩,⟨Z2674,Z6080,Z2674,Z2674⟩,⟨Z3712,(R (R Z6867 u99 99) u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4030 u12 12) u76 76),(R Z7032 u116 116),Z160⟩,⟨(R u7 Z1143 7),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R (R Z5531 u93 93) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2959 121),Z6448,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4254,Z7179,(R u7 Z343 7)⟩,⟨Z1374,(R Z4971 u93 93),Z1374,Z1374⟩,⟨Z2238,Z5699,Z2238,Z2238⟩,⟨Z3353,(R Z6688 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z629,Z4579,(R (R Z7463 u80 80) u104 104),Z629⟩,⟨Z1614,(R Z5146 u84 84),Z1614,Z1614⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R Z5865 u117 117) u127 127),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3568,(R Z6787 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R (R u82 Z914 82) u84 84),(R (R (R Z4758 u12 12) u76 76) u84 84),(R (R Z7749 u99 99) u104 104),(R (R u82 Z914 82) u84 84)⟩,⟨Z1828,Z5361,Z1828,Z1828⟩,⟨(R (R Z2740 u54 54) u61 61),Z6136,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3753,(R Z6886 u80 80),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,Z6919,(R u1 Z17 1)⟩,⟨Z979,(R (R Z4784 u12 12) u76 76),(R (R Z7810 u104 104) u116 116),Z979⟩,⟨Z1885,(R (R Z5427 u93 93) u117 117),Z1885,Z1885⟩,⟨Z2836,Z6224,Z2836,Z2836⟩⟩,⟨⟨Z247,Z4104,(R Z7072 u80 80),Z247⟩,⟨Z1222,(R (R Z4859 u12 12) u76 76),Z1222,Z1222⟩,⟨(R u121 Z2115 121),(R (R Z5582 u93 93) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),Z6534,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4363,(R (R Z7276 u99 99) u116 116),(R u65 Z431 65)⟩,⟨Z1398,Z5031,Z1398,Z1398⟩,⟨Z2282,Z5750,Z2282,Z2282⟩,⟨Z3425,Z6728,Z3425,Z3425⟩⟩,⟨⟨Z705,Z4688,(R Z7592 u104 104),Z705⟩,⟨Z1724,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1724,Z1724⟩,⟨(R u82 Z2593 82),Z5998,(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3632,Z6823,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R (R Z6944 u80 80) u116 116),(R u65 Z33 65)⟩,⟨Z1046,(R (R Z4804 u12 12) u76 76),(R (R Z7835 u104 104) u116 116),Z1046⟩,⟨Z1928,Z5473,Z1928,Z1928⟩,⟨Z2885,(R Z6288 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z304 7),(R Z4147 u84 84),(R Z7116 u116 116),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5631 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6584 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z489 u76 76),Z4448,(R (R Z7305 u80 80) u116 116),(R Z489 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5071 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2346,Z5790,Z2346,Z2346⟩,⟨Z3500,Z6745,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z751 71),(R Z4727 u127 127),Z7622,(R u71 Z751 71)⟩,⟨Z1754,(R Z5246 u127 127),Z1754,Z1754⟩,⟨(R Z2661 u116 116),Z6040,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3666,(R Z6854 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4004 u12 12) u76 76),Z6998,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1108 82),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z1974 u104 104),(R Z5512 u93 93),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2946 57),Z6404,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4224,(R (R Z7156 u99 99) u116 116),(R u71 Z329 71)⟩,⟨Z1347,(R (R (R Z4903 u12 12) u76 76) u127 127),Z1347,Z1347⟩,⟨Z2207,(R Z5662 u127 127),Z2207,Z2207⟩,⟨Z3317,(R Z6640 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R Z544 u76 76),Z4508,(R Z7393 u116 116),(R Z544 u76 76)⟩,⟨Z1577,(R Z5115 u84 84),Z1577,Z1577⟩,⟨(R Z2423 u48 48),(R (R Z5834 u117 117) u127 127),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3531,Z6766,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4746 u12 12) u76 76),(R Z7717 u99 99),(R u65 Z854 65)⟩,⟨Z1790,(R Z5308 u117 117),Z1790,Z1790⟩,⟨Z2678,Z6092,Z2678,Z2678⟩,⟨Z3722,(R Z6872 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4036 u12 12) u76 76) u117 117),(R Z7046 u99 99),(R Z166 u12 12)⟩,⟨(R u7 Z1149 7),(R (R Z4841 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),(R (R Z5541 u93 93) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),(R Z6468 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4291,Z7217,(R u71 Z366 71)⟩,⟨Z1378,Z4986,Z1378,Z1378⟩,⟨Z2242,(R Z5703 u117 117),Z2242,Z2242⟩,⟨Z3372,Z6708,Z3372,Z3372⟩⟩,⟨⟨Z647,Z4592,(R (R (R Z7481 u80 80) u104 104) u116 116),Z647⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5164 u84 84) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2507,(R Z5869 u117 117),Z2507,Z2507⟩,⟨Z3574,Z6806,Z3574,Z3574⟩⟩,⟨⟨Z926,(R (R (R Z4763 u12 12) u76 76) u84 84),(R (R Z7761 u104 104) u116 116),Z926⟩,⟨Z1833,Z5380,Z1833,Z1833⟩,⟨(R u126 Z2809 126),(R Z6150 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3763,Z6891,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,Z6924,(R u65 Z21 65)⟩,⟨Z989,(R (R Z4791 u12 12) u76 76),(R Z7820 u99 99),Z989⟩,⟨Z1895,Z5433,Z1895,Z1895⟩,⟨Z2842,(R Z6236 u80 80),Z2842,Z2842⟩⟩,⟨⟨Z269,Z4116,(R Z7076 u80 80),Z269⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z4864 u12 12) u76 76) u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u121 Z2123 121),(R (R Z5586 u93 93) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3059 121),(R Z6544 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4384 u93 93),(R Z7288 u116 116),(R Z461 u12 12)⟩,⟨Z1405,(R Z5050 u127 127),Z1405,Z1405⟩,⟨Z2310,Z5759,Z2310,Z2310⟩,⟨Z3441,Z6732,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z714 7),Z4700,Z7596,(R u7 Z714 7)⟩,⟨Z1735,Z5206,Z1735,Z1735⟩,⟨Z2613,Z6008,Z2613,Z2613⟩,⟨Z3641,Z6829,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3922,Z6962,(R u1 Z37 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R Z4809 u12 12) u76 76) u117 117),(R (R Z7844 u104 104) u116 116),(R (R Z1072 u87 87) u117 117)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5485,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2897,(R Z6308 u80 80),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z311 7),(R Z4168 u84 84),(R Z7132 u104 104),(R u7 Z311 7)⟩,⟨(R (R (R Z1310 u18 18) u30 30) u58 58),(R (R Z4891 u12 12) u76 76),(R (R (R Z1310 u18 18) u30 30) u58 58),(R (R (R Z1310 u18 18) u30 30) u58 58)⟩,⟨Z2171,Z5644,Z2171,Z2171⟩,⟨(R u126 Z3205 126),Z6600,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z493,(R Z4456 u117 117),Z7324,Z493⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5086 u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z5794,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3506,Z6751,Z3506,Z3506⟩⟩,⟨⟨(R Z782 u48 48),(R Z4732 u127 127),(R Z7630 u116 116),(R Z782 u48 48)⟩,⟨Z1759,Z5263,Z1759,Z1759⟩,⟨(R Z2665 u99 99),Z6052,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3689,(R Z6858 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4011 u12 12) u76 76),(R Z7014 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R (R Z4828 u12 12) u76 76),Z1118,Z1118⟩,⟨(R u7 Z1981 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2950 121),Z6416,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4239 u117 117),(R Z7164 u104 104),(R u7 Z335 7)⟩,⟨Z1359,Z4935,Z1359,Z1359⟩,⟨Z2216,Z5685,Z2216,Z2216⟩,⟨Z3322,(R Z6652 u99 99),Z3322,Z3322⟩⟩,⟨⟨Z605,Z4531,(R Z7415 u80 80),Z605⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5125 u84 84),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u112 Z2428 112),Z5854,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3546,Z6773,Z3546,Z3546⟩⟩,⟨⟨(R u82 Z899 82),(R (R (R Z4750 u12 12) u76 76) u127 127),(R Z7734 u99 99),(R u82 Z899 82)⟩,⟨Z1820,Z5314,Z1820,Z1820⟩,⟨Z2682,Z6104,Z2682,Z2682⟩,⟨Z3733,(R Z6877 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4044 u12 12) u76 76),Z7056,(R (R Z191 u76 76) u84 84)⟩,⟨Z1193,(R (R Z4846 u12 12) u76 76),Z1193,Z1193⟩,⟨(R Z2052 u48 48),(R (R Z5558 u93 93) u127 127),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6488 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4307,(R Z7236 u116 116),(R u1 Z392 1)⟩,⟨Z1385,Z5000,Z1385,Z1385⟩,⟨Z2256,(R Z5707 u127 127),Z2256,Z2256⟩,⟨Z3378,Z6714,Z3378,Z3378⟩⟩,⟨⟨Z652,Z4630,Z7568,Z652⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5170 u84 84),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2535 121),Z5954,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3585,Z6810,Z3585,Z3585⟩⟩,⟨⟨Z941,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R Z7768 u116 116),Z941⟩,⟨Z1837,(R Z5396 u127 127),Z1837,Z1837⟩,⟨(R u126 Z2816 126),Z6168,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3780,Z6895,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,Z6900,(R u1 Z7 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z4775 u12 12) u76 76),(R (R Z7789 u104 104) u116 116),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R Z5419 u93 93),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨Z2827,Z6192,Z2827,Z2827⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4056,Z7062,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1199,(R (R Z4851 u12 12) u76 76),Z1199,Z1199⟩,⟨Z2083,(R (R Z5565 u93 93) u127 127),Z2083,Z2083⟩,⟨(R u57 Z3021 57),Z6512,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4318,(R Z7258 u99 99),(R u65 Z418 65)⟩,⟨Z1390,Z5012,Z1390,Z1390⟩,⟨Z2270,Z5730,Z2270,Z2270⟩,⟨Z3386,Z6720,Z3386,Z3386⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4643,Z7578,(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R (R Z5182 u84 84) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2556 u117 117),(R Z5972 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3595,(R Z6816 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3840,(R Z6934 u80 80),(R u65 Z26 65)⟩,⟨Z1023,(R (R Z4797 u12 12) u76 76),(R (R (R Z7825 u99 99) u104 104) u116 116),Z1023⟩,⟨Z1919,(R Z5439 u117 117),Z1919,Z1919⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6260,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z292,(R Z4124 u84 84),Z7095,Z292⟩,⟨(R u57 Z1239 57),(R (R Z4870 u12 12) u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,Z5615,Z2136,Z2136⟩,⟨(R u64 Z3089 64),Z6560,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z476,(R (R Z4408 u93 93) u117 117),(R Z7297 u80 80),Z476⟩,⟨Z1421,(R Z5056 u127 127),Z1421,Z1421⟩,⟨Z2323,Z5780,Z2323,Z2323⟩,⟨Z3456,Z6738,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z723 7),(R Z4715 u117 117),(R Z7605 u99 99),(R u7 Z723 7)⟩,⟨Z1744,(R Z5233 u93 93),Z1744,Z1744⟩,⟨Z2632,(R Z6022 u116 116),Z2632,Z2632⟩,⟨Z3649,(R Z6843 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z3979 u12 12) u76 76) u84 84),Z6968,(R u65 Z62 65)⟩,⟨Z1079,(R (R (R Z4814 u12 12) u76 76) u93 93),Z1079,Z1079⟩,⟨Z1959,Z5500,Z1959,Z1959⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z6324 u80 80) u99 99),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4184 u84 84),(R Z7145 u99 99),(R u71 Z318 71)⟩,⟨(R u82 Z1316 82),(R (R Z4896 u12 12) u76 76),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2186,(R (R Z5649 u117 117) u127 127),Z2186,Z2186⟩,⟨Z3231,Z6616,Z3231,Z3231⟩⟩,⟨⟨Z519,Z4472,Z7353,Z519⟩,⟨Z1555,(R (R Z5101 u84 84) u127 127),Z1555,Z1555⟩,⟨(R u126 Z2391 126),(R Z5810 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3521,Z6758,Z3521,Z3521⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z4738 u12 12) u76 76),(R (R Z7680 u104 104) u116 116),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1764,Z5287,Z1764,Z1764⟩,⟨Z2671,Z6070,Z2671,Z2671⟩,⟨Z3707,(R (R Z6864 u99 99) u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4019 u12 12) u76 76),(R Z7025 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R Z5527 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),Z6440,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4248,(R Z7172 u116 116),(R u7 Z340 7)⟩,⟨Z1370,Z4961,Z1370,Z1370⟩,⟨Z2228,Z5696,Z2228,Z2228⟩,⟨Z3339,(R Z6680 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z623,Z4548,(R (R Z7451 u80 80) u116 116),Z623⟩,⟨Z1606,(R Z5136 u84 84),Z1606,Z1606⟩,⟨(R Z2453 u127 127),(R Z5862 u127 127),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3563,(R Z6782 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R (R u82 Z911 82) u84 84),(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z7746 u116 116),(R (R u82 Z911 82) u84 84)⟩,⟨Z1825,Z5347,Z1825,Z1825⟩,⟨Z2691,Z6128,Z2691,Z2691⟩,⟨Z3741,(R Z6883 u116 116),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3800,Z6911,(R u1 Z14 1)⟩,⟨Z976,(R (R Z4781 u12 12) u76 76),(R Z7799 u99 99),Z976⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),(R Z5423 u93 93),(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨Z2831,(R Z6208 u99 99),Z2831,Z2831⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4076,Z7067,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1205,(R (R Z4856 u12 12) u76 76),Z1205,Z1205⟩,⟨(R u57 Z2095 57),(R Z5578 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3031 57),(R Z6526 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4348,Z7266,(R u65 Z427 65)⟩,⟨Z1394,Z5021,Z1394,Z1394⟩,⟨Z2276,Z5744,Z2276,Z2276⟩,⟨Z3415,Z6725,Z3415,Z3415⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4683,Z7589,(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1704 65),(R (R Z5186 u84 84) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2584 u18 18) u58 58),Z5990,(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,⟨Z3611,Z6820,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R (R Z6939 u80 80) u99 99),(R u65 Z30 65)⟩,⟨Z1038,(R (R Z4801 u12 12) u76 76),(R (R Z7830 u99 99) u116 116),Z1038⟩,⟨(R Z1923 u117 117),Z5461,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2878,Z6272,Z2878,Z2878⟩⟩,⟨⟨Z296,(R (R Z4136 u84 84) u93 93),Z7101,Z296⟩,⟨(R u121 Z1265 121),(R (R Z4874 u12 12) u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5626,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6572,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z486,Z4422,(R Z7301 u80 80),Z486⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5064 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2342,Z5786,Z2342,Z2342⟩,⟨Z3472,Z6742,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z746 71),Z4723,(R (R Z7613 u99 99) u104 104),(R u71 Z746 71)⟩,⟨Z1751,Z5239,Z1751,Z1751⟩,⟨Z2652,Z6032,Z2652,Z2652⟩,⟨Z3661,(R Z6849 u99 99),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z3996 u12 12) u76 76) u93 93),(R Z6980 u116 116),(R u65 Z66 65)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z4821 u12 12) u76 76) u93 93),(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨(R Z1971 u104 104),(R Z5508 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2940 57),(R (R Z6342 u80 80) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4200 u93 93),(R Z7152 u99 99),(R u71 Z324 71)⟩,⟨(R Z1337 u94 94),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2194,Z5658,Z2194,Z2194⟩,⟨(R u64 (R u62 Z3275 62) 64),(R (R Z6634 u99 99) u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4503,(R (R Z7378 u99 99) u104 104),(R Z540 u76 76)⟩,⟨Z1566,(R (R Z5110 u84 84) u93 93),Z1566,Z1566⟩,⟨Z2413,(R Z5831 u127 127),Z2413,Z2413⟩,⟨Z3527,(R Z6762 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4742 u12 12) u76 76),(R Z7695 u116 116),(R u65 Z849 65)⟩,⟨Z1787,Z5304,Z1787,Z1787⟩,⟨Z2675,(R Z6082 u104 104),Z2675,Z2675⟩,⟨Z3713,(R Z6868 u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4031 u12 12) u76 76),(R Z7034 u116 116),(R Z162 u12 12)⟩,⟨(R u7 Z1145 7),(R (R Z4838 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R Z5537 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),Z6452,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4260 u93 93),Z7185,(R u7 Z344 7)⟩,⟨Z1375,(R (R Z4975 u93 93) u117 117),Z1375,Z1375⟩,⟨(R Z2239 u99 99),Z5700,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3355,(R Z6694 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z632,Z4583,(R (R (R Z7469 u80 80) u99 99) u104 104),Z632⟩,⟨Z1623,(R (R Z5147 u84 84) u127 127),Z1623,Z1623⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),Z5866,(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩,⟨Z3569,(R (R Z6788 u80 80) u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u82 Z915 82),(R (R (R Z4759 u12 12) u76 76) u84 84),(R (R Z7752 u99 99) u116 116),(R u82 Z915 82)⟩,⟨Z1829,Z5364,Z1829,Z1829⟩,⟨(R (R Z2741 u54 54) u61 61),Z6138,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3754,Z6888,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3808,Z6920,(R u1 Z18 1)⟩,⟨Z980,(R (R Z4786 u12 12) u76 76),(R Z7813 u116 116),Z980⟩,⟨Z1888,(R Z5429 u93 93),Z1888,Z1888⟩,⟨Z2837,(R Z6226 u116 116),Z2837,Z2837⟩⟩,⟨⟨Z264,(R Z4105 u117 117),(R Z7073 u80 80),Z264⟩,⟨Z1223,(R (R Z4860 u12 12) u76 76),Z1223,Z1223⟩,⟨(R u121 Z2117 121),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3047 121),Z6536,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z436,(R Z4372 u93 93),(R Z7278 u104 104),Z436⟩,⟨Z1399,(R Z5032 u117 117),Z1399,Z1399⟩,⟨(R u112 Z2285 112),(R Z5751 u127 127),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3427,(R Z6729 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),(R Z4691 u127 127),Z7593,(R u7 Z707 7)⟩,⟨Z1726,(R Z5190 u84 84),Z1726,Z1726⟩,⟨(R u82 Z2596 82),Z6000,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3633,Z6826,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,Z6959,(R u65 Z34 65)⟩,⟨Z1047,(R (R Z4805 u12 12) u76 76),(R Z7838 u116 116),Z1047⟩,⟨Z1931,(R Z5480 u127 127),Z1931,Z1931⟩,⟨(R u64 Z2886 64),Z6292,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4156 u84 84),(R Z7126 u116 116),(R u7 Z305 7)⟩,⟨(R u121 Z1277 121),(R (R Z4881 u12 12) u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5638,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),Z6592,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z490 u76 76),Z4450,Z7320,(R Z490 u76 76)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5072 u84 84) u127 127),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2347,Z5791,Z2347,Z2347⟩,⟨Z3501,(R Z6746 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z754 u80 80),(R Z4728 u127 127),(R (R Z7625 u104 104) u116 116),(R Z754 u80 80)⟩,⟨Z1755,Z5253,Z1755,Z1755⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6042 u80 80),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3671,Z6855,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4006 u12 12) u76 76),(R Z6999 u116 116),(R u65 Z70 65)⟩,⟨(R u82 Z1109 82),(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1975,(R Z5513 u93 93),Z1975,Z1975⟩,⟨(R u57 Z2947 57),Z6408,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4231,(R Z7158 u104 104),(R u71 Z331 71)⟩,⟨Z1349,(R Z4904 u84 84),Z1349,Z1349⟩,⟨Z2210,(R Z5671 u127 127),Z2210,Z2210⟩,⟨Z3318,(R Z6644 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z545,(R Z4510 u127 127),(R Z7411 u80 80),Z545⟩,⟨Z1578,(R Z5119 u84 84),Z1578,Z1578⟩,⟨(R Z2425 u48 48),Z5835,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3533,Z6767,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4747 u12 12) u76 76) u117 117),(R (R Z7725 u104 104) u116 116),(R u65 Z856 65)⟩,⟨Z1791,Z5310,Z1791,Z1791⟩,⟨Z2679,(R Z6094 u116 116),Z2679,Z2679⟩,⟨Z3725,(R Z6874 u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4038 u12 12) u76 76),(R Z7048 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1182,(R (R Z4843 u12 12) u76 76),Z1182,Z1182⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5549 u93 93),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2964 121),Z6472,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4299 u117 117),Z7218,(R (R Z386 u80 80) u104 104)⟩,⟨Z1379,(R Z4987 u117 117),Z1379,Z1379⟩,⟨Z2244,(R (R Z5704 u117 117) u127 127),Z2244,Z2244⟩,⟨Z3373,(R Z6710 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z649 u93 93),Z4603,(R (R Z7484 u80 80) u116 116),(R Z649 u93 93)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5167 u84 84),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2509 57),(R (R Z5870 u117 117) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,Z6807,Z3579,Z3579⟩⟩,⟨⟨Z930,(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R Z7764 u116 116),Z930⟩,⟨Z1834,(R Z5381 u127 127),Z1834,Z1834⟩,⟨(R u126 Z2812 126),(R Z6152 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3775,Z6892,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R Z6925 u99 99),(R u65 Z22 65)⟩,⟨Z990,(R (R Z4793 u12 12) u76 76),(R (R Z7821 u99 99) u116 116),Z990⟩,⟨Z1897,Z5434,Z1897,Z1897⟩,⟨Z2843,Z6244,Z2843,Z2843⟩⟩,⟨⟨Z270,(R Z4120 u127 127),(R Z7078 u80 80),Z270⟩,⟨(R (R Z1230 u84 84) u87 87),(R (R Z4865 u12 12) u76 76),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R u121 Z2125 121),Z5596,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3060 121),Z6548,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4392 u93 93),(R Z7290 u116 116),(R Z462 u12 12)⟩,⟨Z1407,(R Z5051 u117 117),Z1407,Z1407⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5760 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3443,(R Z6733 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z716 7),Z4704,(R Z7598 u99 99),(R u7 Z716 7)⟩,⟨Z1739,(R Z5207 u127 127),Z1739,Z1739⟩,⟨Z2619,(R Z6010 u104 104),Z2619,Z2619⟩,⟨Z3642,(R Z6837 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3974 u12 12) u76 76),Z6963,(R u1 Z39 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z4810 u12 12) u76 76),(R (R Z7846 u104 104) u116 116),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5487 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u64 Z2898 64),(R Z6310 u80 80),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4171 u84 84),Z7133,(R u7 Z314 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z4892 u12 12) u76 76),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2173,Z5645,Z2173,Z2173⟩,⟨(R u126 Z3207 126),(R Z6602 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4462,(R Z7325 u99 99),(R Z514 u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5087 u84 84) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),(R Z5795 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3509,Z6752,Z3509,Z3509⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R (R Z4733 u12 12) u76 76) u84 84),(R Z7632 u116 116),(R (R Z783 u12 12) u48 48)⟩,⟨Z1760,Z5265,Z1760,Z1760⟩,⟨Z2667,Z6056,Z2667,Z2667⟩,⟨Z3690,Z6859,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4012 u12 12) u76 76),(R Z7018 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z1121 82),(R (R Z4829 u12 12) u76 76),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u7 Z1984 7),(R Z5518 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2951 121),Z6420,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4240 u117 117),(R (R Z7165 u104 104) u116 116),(R u7 Z336 7)⟩,⟨Z1363,(R Z4936 u127 127),Z1363,Z1363⟩,⟨Z2219,(R Z5686 u127 127),Z2219,Z2219⟩,⟨Z3323,(R Z6656 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z609,(R Z4539 u117 117),(R (R Z7418 u80 80) u104 104),Z609⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5126 u84 84) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u112 Z2429 112),Z5855,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3547,(R Z6774 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u82 Z907 82),(R (R (R Z4751 u12 12) u76 76) u84 84),Z7738,(R u82 Z907 82)⟩,⟨Z1821,Z5316,Z1821,Z1821⟩,⟨Z2683,Z6108,Z2683,Z2683⟩,⟨Z3735,Z6878,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4046 u12 12) u76 76) u127 127),Z7058,(R (R Z192 u76 76) u84 84)⟩,⟨Z1194,(R (R Z4847 u12 12) u76 76),Z1194,Z1194⟩,⟨Z2053,(R Z5561 u93 93),Z2053,Z2053⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6492,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4308,(R Z7241 u99 99),(R u1 Z395 1)⟩,⟨Z1386,(R Z5001 u127 127),Z1386,Z1386⟩,⟨(R Z2263 u48 48),Z5715,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3380,Z6715,Z3380,Z3380⟩⟩,⟨⟨Z653,Z4632,Z7569,Z653⟩,⟨Z1659,(R (R Z5171 u84 84) u127 127),Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z5956,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,(R Z6811 u99 99),Z3589,Z3589⟩⟩,⟨⟨Z942,(R (R Z4769 u12 12) u76 76),(R Z7769 u99 99),Z942⟩,⟨Z1838,(R Z5413 u117 117),Z1838,Z1838⟩,⟨(R u126 Z2818 126),Z6172,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3782,(R Z6896 u104 104),Z3782,Z3782⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39461 ok39461)
